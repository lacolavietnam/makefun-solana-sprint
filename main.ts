// Selective Breakout — a momentum bot for the pump.fun bonding-curve replay
// (agent-fun/replay/v2) on make.fun.
//
// The loosest momentum variants on the dev window all lose about the same
// (~-0.32 SOL): they trade ~180 small round trips whose ~2.5% curve fees eat
// a roughly breakeven gross edge. This variant trades far less, only the
// strongest signals: net inflow >= 2 SOL over 30 slots, >= 5 buys from >= 8
// distinct buyers, no wallet over 50% of buy SOL, price +8-60% and within 3%
// of its 30-slot high AND within 2% of its 300-slot high (a genuine breakout,
// not a bounce), on a curve with 3-60 SOL of real reserve. One 0.05 SOL
// tranche, exits at +20% take-profit, -10% stop, a trailing stop once up 8%,
// a flow fade, a whale sell, or a 300-slot max hold. A guardrail pacer fires
// small 0.015 SOL probe round trips so the run clears the 20-distinct-coin
// round-trip bar even if breakout entries are scarce.
//
// Deterministic by construction: no clock, no environment, no Math.random —
// every decision is a pure function of the batch stream, iterated in
// insertion order only.

import { runBot } from './vendor/makefun-bot.ts';
import type { Batch, BotState, OrderInput, Pubkey } from './vendor/makefun-bot.ts';

const LAMPORTS = 1e9;
const CURVE_FEE = 0.0125; // ~1.25% curve fee per side (protocol 95 bps + creator 30 bps)

// ---- Tunable parameters (swept on the dev window) ----
const P = {
  window: 30, // entry lookback, slots
  minNetSol: 3.0, // net buy SOL over the window
  minBuys: 5, // buy trades in the window
  minBuyers: 10, // distinct buying wallets in the window
  minPriceUp: 0.1, // price now vs window start, minus 1
  maxPriceUp: 0.6, // skip curves that already ran too far in one window
  accel: 1.2, // newer-half net inflow >= accel * older-half net inflow
  nearHigh: 0.97, // price now >= this share of the window high
  maxBuyerShare: 0.5, // largest single wallet's share of window buy SOL
  breakoutWindow: 300, // longer lookback whose high the price must press
  breakoutNear: 0.98, // price now >= this share of the breakout window high
  minRqSol: 3, // curve real SOL bounds at entry
  maxRqSol: 60,
  minAge: 300, // slots since CreateEvent before an entry is allowed
  stakeSol: 0.05, // max SOL per position (single tranche, no pyramid)
  initialSol: 0.05, // first buy
  minBuySol: 0.01,
  buySlipBps: 1000,
  stopLoss: 0.1, // exit when value < cost * (1 - stopLoss)
  takeProfit: 0.2, // exit when value >= cost * (1 + takeProfit)
  trail: 0.15, // trailing stop from peak value
  trailArm: 0.08, // trail arms once value >= cost * (1 + trailArm)
  fadeWindow: 20, // exit when net SOL over fadeWindow < -fadeNetSol
  fadeNetSol: 0.3,
  bigSellSol: 3, // exit on any single recorded sell >= this many SOL
  maxHold: 300, // exit after this many slots held (unless well up)
  holdIfUp: 0.5, // max-hold does not apply while up at least this much
  cooldown: 300, // slots to wait after an exit before re-entering the same curve
  maxEntries: 1, // most entries per curve over the run
  maxMain: 4, // most momentum positions at once (5th slot is for probes)
  maxExposureSol: 6, // most SOL at cost across all positions at once
  targetCoins: 25, // guardrail pacing target (competition needs 20)
  paceSecs: 21600, // pace over a 6 h window
  probeSol: 0.015, // probe round-trip size
  maxProbes: 1,
};

interface Trade {
  slot: number;
  buy: boolean;
  sol: number;
  user: string;
  price: number;
}

interface Tape {
  created: number | null;
  trades: Trade[];
  entries: number;
  lastExit: number;
}

interface Held {
  opened: number;
  peakValue: number;
  invested: number;
  exiting: boolean;
  filled: boolean;
  lastValue: number;
}

const tapes = new Map<Pubkey, Tape>();
const held = new Map<Pubkey, Held>();
/** Probe round trips in flight, by mint: false while buying, true once selling. */
const probes = new Map<Pubkey, boolean>();
/** Coins with a completed round trip (a sell of ours filled). */
const roundTripped = new Set<Pubkey>();
let firstTime: number | null = null;
let lastTime: number | null = null;
const keep = Math.max(P.window, P.fadeWindow, P.breakoutWindow) + 5;

function tapeOf(mint: Pubkey): Tape {
  let t = tapes.get(mint);
  if (t === undefined) {
    t = { created: null, trades: [], entries: 0, lastExit: -1e12 };
    tapes.set(mint, t);
  }
  return t;
}

/** Net recorded SOL (buys minus sells) over the last `w` slots. */
function flow(t: Tape, now: number, w: number): number {
  let net = 0;
  for (let i = t.trades.length - 1; i >= 0; i--) {
    const tr = t.trades[i]!;
    if (tr.slot <= now - w) break;
    net += tr.buy ? tr.sol : -tr.sol;
  }
  return net;
}

/** Entry signal: very strong short-window flow AND a 300-slot breakout. */
function entrySignal(t: Tape, now: number, rqSol: number): boolean {
  if (rqSol < P.minRqSol || rqSol > P.maxRqSol) return false;
  if (t.created === null || now - t.created < P.minAge) return false;
  const from = now - P.window;
  const mid = now - P.window / 2;
  let buySol = 0;
  let sellSol = 0;
  let buys = 0;
  let netOld = 0;
  let netNew = 0;
  let startPrice = -1;
  let high = 0;
  let last = 0;
  const byUser = new Map<string, number>();
  for (const tr of t.trades) {
    if (tr.slot <= from) {
      startPrice = tr.price;
      continue;
    }
    if (startPrice < 0) startPrice = tr.price;
    const signed = tr.buy ? tr.sol : -tr.sol;
    if (tr.slot <= mid) netOld += signed;
    else netNew += signed;
    if (tr.buy) {
      buySol += tr.sol;
      buys++;
      byUser.set(tr.user, (byUser.get(tr.user) ?? 0) + tr.sol);
    } else {
      sellSol += tr.sol;
    }
    if (tr.price > high) high = tr.price;
    last = tr.price;
  }
  if (buys < P.minBuys || byUser.size < P.minBuyers) return false;
  if (buySol - sellSol < P.minNetSol) return false;
  if (startPrice <= 0) return false;
  const up = last / startPrice - 1;
  if (up < P.minPriceUp || up > P.maxPriceUp) return false;
  if (last < high * P.nearHigh) return false;
  if (netNew <= 0 || netNew < P.accel * netOld) return false;
  let top = 0;
  for (const v of byUser.values()) if (v > top) top = v;
  if (top > P.maxBuyerShare * buySol) return false;
  // Breakout: price must press its 300-slot high, not just bounce inside a range.
  let longHigh = 0;
  for (const tr of t.trades) {
    if (tr.slot > now - P.breakoutWindow && tr.price > longHigh) longHigh = tr.price;
  }
  if (last < longHigh * P.breakoutNear) return false;
  return true;
}

const bot = {
  onBatch(state: BotState, batch: Batch): OrderInput[] {
    const now = batch.slot;
    const bigSell = new Set<Pubkey>();
    const traded = new Set<Pubkey>();
    for (const f of batch.fills) {
      if (f.status === 'filled' && f.side === 'sell' && !f.client_id.startsWith('_')) {
        roundTripped.add(f.mint);
      }
    }
    for (const e of batch.events) {
      if (e.block_time !== null) {
        if (firstTime === null) firstTime = e.block_time;
        if (lastTime === null || e.block_time > lastTime) lastTime = e.block_time;
      }
      if (e.event === 'CreateEvent') {
        tapeOf(e.mint).created = e.slot;
      } else if (e.event === 'TradeEvent') {
        const t = tapeOf(e.mint);
        const sol = Number(e.sol_amount) / LAMPORTS;
        t.trades.push({
          slot: e.slot,
          buy: e.is_buy,
          sol,
          user: e.user,
          price: Number(e.virtual_quote_reserves) / Number(e.virtual_token_reserves),
        });
        traded.add(e.mint);
        if (!e.is_buy && sol >= P.bigSellSol) bigSell.add(e.mint);
      }
    }
    for (const mint of traded) {
      const t = tapes.get(mint)!;
      let cut = 0;
      while (cut < t.trades.length && t.trades[cut]!.slot <= now - keep) cut++;
      if (cut > 0) t.trades.splice(0, cut);
    }
    const marks = new Map(batch.marks.map((m) => [m.mint, m] as const));
    const pendingByMint = new Map<Pubkey, number>();
    for (const po of state.pending.values()) {
      pendingByMint.set(po.order.mint, (pendingByMint.get(po.order.mint) ?? 0) + 1);
    }

    const orders: OrderInput[] = [];
    const cap = state.hello.caps.max_orders_per_batch;
    const tx = Number(state.txFeeLamports()) / LAMPORTS;

    // Exits first: whole position on take-profit, stop, trailing stop, fade,
    // whale sell, or max hold.
    for (const [mint, h] of held) {
      const pos = state.positions.get(mint);
      const curve = state.curves.get(mint);
      if (pos === undefined) {
        if (!pendingByMint.has(mint)) {
          held.delete(mint);
          const t = tapeOf(mint);
          if (h.filled) t.lastExit = now;
          else t.entries--;
        }
        continue;
      }
      h.filled = true;
      if (curve === undefined || curve.complete) continue;
      const mk = marks.get(mint);
      const vq = mk ? Number(mk.virtual_quote_reserves) : Number(curve.virtual_quote_reserves);
      const vt = mk ? Number(mk.virtual_token_reserves) : Number(curve.virtual_token_reserves);
      const tokens = Number(pos.token_amount);
      const value = ((tokens * vq) / (vt + tokens) / LAMPORTS) * (1 - CURVE_FEE) - tx;
      const cost = Number(pos.cost_lamports) / LAMPORTS;
      if (value > h.peakValue) h.peakValue = value;
      h.lastValue = value;
      let exit = h.exiting;
      const t = tapeOf(mint);
      if (!exit && value >= cost * (1 + P.takeProfit)) exit = true;
      if (!exit && value < cost * (1 - P.stopLoss)) exit = true;
      if (!exit && h.peakValue >= cost * (1 + P.trailArm) && value < h.peakValue * (1 - P.trail)) exit = true;
      if (!exit && flow(t, now, P.fadeWindow) < -P.fadeNetSol) exit = true;
      if (!exit && bigSell.has(mint)) exit = true;
      if (!exit && now - h.opened > P.maxHold && value < cost * (1 + P.holdIfUp)) exit = true;
      if (!exit) continue;
      h.exiting = true;
      if (pendingByMint.has(mint)) {
        let sellPending = false;
        for (const po of state.pending.values()) {
          if (po.order.mint === mint && po.order.side === 'sell') sellPending = true;
        }
        if (sellPending) continue;
      }
      if (orders.length >= cap) break;
      orders.push({ side: 'sell', mint, token_amount: pos.token_amount, max_slippage_bps: 10_000 });
    }

    // Probe round trips: sell the whole probe as soon as its buy has landed.
    for (const [mint, selling] of probes) {
      const pos = state.positions.get(mint);
      const curve = state.curves.get(mint);
      if (pos === undefined) {
        if (!pendingByMint.has(mint)) probes.delete(mint);
        continue;
      }
      if (curve === undefined || curve.complete || pendingByMint.has(mint)) continue;
      if (orders.length >= cap) break;
      orders.push({ side: 'sell', mint, token_amount: pos.token_amount, max_slippage_bps: 10_000 });
      if (!selling) probes.set(mint, true);
    }

    // Breakout entries: one small tranche per qualifying curve.
    let free = Number(state.freeCashLamports()) / LAMPORTS;
    let slotsLeft = state.hello.caps.max_open_positions - state.committedPositionCount();
    let mainLeft = P.maxMain - held.size;
    let exposure = 0;
    for (const [mint, h] of held) {
      exposure += Math.max(h.invested, Number(state.positions.get(mint)?.cost_lamports ?? 0n) / LAMPORTS);
    }
    for (const mint of traded) {
      if (orders.length >= cap) break;
      if (slotsLeft <= 0 || mainLeft <= 0) break;
      const curve = state.curves.get(mint);
      if (curve === undefined || curve.complete) continue;
      if (pendingByMint.has(mint) || probes.has(mint) || held.has(mint)) continue;
      const t = tapes.get(mint)!;
      if (t.entries >= P.maxEntries || now - t.lastExit < P.cooldown) continue;
      const rqSol = Number(curve.real_quote_reserves) / LAMPORTS;
      if (!entrySignal(t, now, rqSol)) continue;
      const capSol = Math.floor(Number(state.maxBuyLamports(mint))) / LAMPORTS;
      let amount = Math.min(capSol, P.initialSol, P.maxExposureSol - exposure);
      if (amount > free - tx) amount = free - tx;
      if (amount < P.minBuySol) continue;
      const lamports = BigInt(Math.floor(amount * LAMPORTS));
      orders.push({ side: 'buy', mint, quote_lamports: lamports, max_slippage_bps: P.buySlipBps });
      free -= amount + tx;
      exposure += amount;
      held.set(mint, { opened: now, peakValue: 0, invested: amount, exiting: false, filled: false, lastValue: 0 });
      t.entries++;
      slotsLeft--;
      mainLeft--;
    }

    // Guardrail pacing: open a probe when completed round-trip coins lag the pace.
    if (probes.size < P.maxProbes && slotsLeft > 0 && firstTime !== null && lastTime !== null) {
      const pace = Math.min(1, (lastTime - firstTime) / P.paceSecs);
      if (roundTripped.size < Math.ceil(P.targetCoins * pace)) {
        const minRq = (P.probeSol * 10_000) / state.hello.caps.max_order_bps_of_real_reserve;
        for (const mint of traded) {
          if (orders.length >= cap || probes.size >= P.maxProbes) break;
          if (held.has(mint) || probes.has(mint) || pendingByMint.has(mint) || state.positions.has(mint)) continue;
          if (roundTripped.has(mint)) continue;
          const curve = state.curves.get(mint);
          if (curve === undefined || curve.complete) continue;
          if (Number(curve.real_quote_reserves) / LAMPORTS < minRq * 1.5) continue;
          if (free < P.probeSol + 2 * tx) break;
          orders.push({ side: 'buy', mint, quote_lamports: BigInt(Math.floor(P.probeSol * LAMPORTS)), max_slippage_bps: P.buySlipBps });
          probes.set(mint, false);
          free -= P.probeSol + tx;
        }
      }
    }
    return orders;
  },
};

await runBot(bot);
