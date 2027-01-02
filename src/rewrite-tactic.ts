import { constant, type Expr } from "./expr.js";
import { shape } from "./kernel.js";
import type { Elaborator } from "./elaborator.js";
import { fail } from "./errors.js";
import { rewriteTarget, simpRules } from "./rewrite.js";
import { Parser } from "./parser.js";
import {
  type Goal,
  type State,
  assumption,
  goal,
  initial,
  plug,
  reflexivity,
  solved,
} from "./proof-state.js";

export function rewrite(e: Elaborator, g: Goal, p: Parser, simp: boolean): State {
  let state = initial(g.ctx, g.target);
  let changed = false;
  function apply(proof: Expr, reverse: boolean) {
    const rule = rewriteTarget(
      e,
      g.ctx,
      state.goals[0].target,
      proof,
      reverse,
      simp,
    );
    if (!rule) return false;
    const child = goal(g.ctx, rule.target);
    state = plug(state, { goals: [child], term: rule.transport(child.hole) });
    changed = true;
    return true;
  }
  const only = simp && p.eat("only");
  if (!simp || p.peek() === "[") {
    p.expect("[");
    do {
      const reverse = p.eat("←") || p.eat("<-");
      apply(e.term(p.term(), g.ctx), reverse);
    } while (p.eat(","));
    p.expect("]");
  }
  if (simp && !only) {
    for (let i = 0; i < 64; i++) {
      if (
        reflexivity(e, state.goals[0]) ||
        !simpRules.some((rule) => apply(rule, false))
      )
        break;
    }
  }
  const next = state.goals[0];
  const done =
    reflexivity(e, next) ??
    (simp
      ? (assumption(e, next) ??
        (shape(e.kernel, next.target).name === "True"
          ? constant("True.intro")
          : undefined))
      : undefined);
  if (done) return plug(state, solved(done));
  if (!changed) fail("No simplification applies");
  return state;
}
