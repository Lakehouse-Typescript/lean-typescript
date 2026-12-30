import {
  app,
  call,
  fresh,
  lam,
  local,
  occurs,
  pretty,
  subst,
  transform,
  uniqueName,
  type Context,
  type Expr,
  type Local,
  type Variable,
} from "./expr.js";
import { shape } from "./kernel.js";
import type { Elaborator } from "./elaborator.js";
import { fail } from "./errors.js";
import type { Token } from "./parser.js";

export interface Goal {
  hole: Variable;
  ctx: Context;
  target: Expr;
}
export interface State {
  term: Expr;
  goals: Goal[];
}
export function goal(ctx: Context, target: Expr): Goal {
  return { ctx, target, hole: fresh("?goal") };
}
export function initial(ctx: Context, target: Expr): State {
  const g = goal(ctx, target);
  return { goals: [g], term: g.hole };
}
export function solved(term: Expr): State {
  return { term, goals: [] };
}
// Unlike beta substitution, a hole is solved in the scope of the binders
// already surrounding it. References to those locals must stay bound.
export function fill(term: Expr, hole: Variable, value: Expr): Expr {
  return transform(term, (e) =>
    e.kind === "var" && e.id === hole.id ? value : undefined,
  );
}
export function plug(state: State, step: State): State {
  const [g, ...tail] = state.goals;
  return {
    term: fill(state.term, g.hole, step.term),
    goals: [...step.goals, ...tail],
  };
}
export function describe(g: Goal): string {
  return [
    ...g.ctx.map((l) => l.variable.name + " : " + pretty(l.type, g.ctx)),
    "⊢ " + pretty(g.target, g.ctx),
  ].join("\n");
}
export function named(ctx: Context, hint: string, type: Expr): Local {
  return local(
    uniqueName(
      hint,
      ctx.map((l) => l.variable.name),
    ),
    type,
  );
}

export function intro(e: Elaborator, g: Goal, name?: Token): State {
  const t = e.kernel.whnf(g.target);
  if (t.kind !== "pi") fail("Nothing to introduce\n" + describe(g), name);
  const hint =
    name?.text ?? (t.local.variable.name === "_" ? "h" : t.local.variable.name);
  const l =
    name && hint !== "_"
      ? local(hint, t.local.type)
      : named(g.ctx, hint, t.local.type);
  l.implicit = t.local.implicit;
  const child = goal(
    [...g.ctx, l],
    subst(t.body, t.local.variable, l.variable),
  );
  return { goals: [child], term: lam(l, child.hole) };
}

export function reflexivity(e: Elaborator, g: Goal): Expr | undefined {
  const k = e.kernel;
  const { name, args, level } = shape(k, g.target);
  if (name === "Eq" && k.equal(args[1], args[2], g.ctx))
    return call("Eq.refl", [args[1]], [args[0]], level);
  if (name === "Iff" && k.equal(args[0], args[1], g.ctx))
    return call("Iff.rfl", [], [args[0]]);
  return;
}
export function assumption(e: Elaborator, g: Goal): Expr | undefined {
  const l = g.ctx.findLast((l) => e.kernel.equal(l.type, g.target, g.ctx));
  return l?.value ?? l?.variable;
}
export function contradiction(e: Elaborator, g: Goal): Expr | undefined {
  for (const h of g.ctx) {
    const t = e.kernel.whnf(h.type);
    let absurd: Expr | undefined;
    if (t.kind === "const" && t.name === "False")
      absurd = h.value ?? h.variable;
    else if (
      t.kind === "pi" &&
      !occurs(t.body, t.local.variable) &&
      shape(e.kernel, t.body).name === "False"
    ) {
      const arg =
        assumption(e, { ...g, target: t.local.type }) ??
        reflexivity(e, { ...g, target: t.local.type });
      if (arg) absurd = app(h.value ?? h.variable, arg);
    }
    if (absurd)
      return call(
        "False.elim",
        [absurd],
        [g.target],
        e.kernel.universe(g.target, g.ctx),
      );
  }
  return;
}
