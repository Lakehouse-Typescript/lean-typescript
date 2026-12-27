import { decide } from "./decide.js";
import {
  app,
  arrow,
  call,
  constant,
  fresh,
  lam,
  lit,
  local,
  nat,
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
import { fail, located, type Position } from "./errors.js";
import { rewriteTarget, simpRules } from "./rewrite.js";
import { Parser, type Token } from "./parser.js";

export interface Goal {
  hole: Variable;
  ctx: Context;
  target: Expr;
}
export interface State {
  term: Expr;
  goals: Goal[];
}
function goal(ctx: Context, target: Expr): Goal {
  return { ctx, target, hole: fresh("?goal") };
}
export function initial(ctx: Context, target: Expr): State {
  const g = goal(ctx, target);
  return { goals: [g], term: g.hole };
}
function solved(term: Expr): State {
  return { term, goals: [] };
}
// Unlike beta substitution, a hole is solved in the scope of the binders
// already surrounding it. References to those locals must stay bound.
function fill(term: Expr, hole: Variable, value: Expr): Expr {
  return transform(term, (e) =>
    e.kind === "var" && e.id === hole.id ? value : undefined,
  );
}
function plug(state: State, step: State): State {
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
function named(ctx: Context, hint: string, type: Expr): Local {
  return local(
    uniqueName(
      hint,
      ctx.map((l) => l.variable.name),
    ),
    type,
  );
}

function intro(e: Elaborator, g: Goal, name?: Token): State {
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

function reflexivity(e: Elaborator, g: Goal): Expr | undefined {
  const k = e.kernel;
  const { name, args, level } = shape(k, g.target);
  if (name === "Eq" && k.equal(args[1], args[2], g.ctx))
    return call("Eq.refl", [args[1]], [args[0]], level);
  if (name === "Iff" && k.equal(args[0], args[1], g.ctx))
    return call("Iff.rfl", [], [args[0]]);
  return;
}
function assumption(e: Elaborator, g: Goal): Expr | undefined {
  const l = g.ctx.findLast((l) => e.kernel.equal(l.type, g.target, g.ctx));
  return l?.value ?? l?.variable;
}
function contradiction(e: Elaborator, g: Goal): Expr | undefined {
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
function constructor(e: Elaborator, g: Goal, op: string): State {
  const { name, args, level } = shape(e.kernel, g.target);
  const [a, b] = args;
  if (
    op === "left" ||
    op === "right" ||
    (op === "constructor" && name === "Or")
  ) {
    if (name !== "Or") fail("Expected a disjunction");
    const child = goal(g.ctx, op === "right" ? b : a);
    return {
      goals: [child],
      term: call(op === "right" ? "Or.inr" : "Or.inl", [child.hole], args),
    };
  }
  if (op === "symm") {
    if (name !== "Eq" && name !== "Iff")
      fail("Expected an equality or equivalence");
    const reverse = name === "Eq" ? [a, args[2], b] : [b, a];
    const child = goal(
      g.ctx,
      name === "Eq"
        ? call("Eq", reverse.slice(1), [a], level)
        : call("Iff", reverse),
    );
    return {
      goals: [child],
      term: call(name + ".symm", [child.hole], reverse, level),
    };
  }
  if (name === "True") return solved(constant("True.intro"));
  if (name === "Eq")
    return solved(reflexivity(e, g) ?? fail("Equality is not reflexive"));
  if (name !== "And" && name !== "Iff")
    fail("No matching constructor for " + pretty(g.target, g.ctx));
  const left = goal(g.ctx, name === "And" ? a : arrow(a, b));
  const right = goal(g.ctx, name === "And" ? b : arrow(b, a));
  return {
    goals: [left, right],
    term: call(name + ".intro", [left.hole, right.hole], args),
  };
}

function rewrite(e: Elaborator, g: Goal, p: Parser, simp: boolean): State {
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

interface Branch {
  names: string[];
  tactics: Token[];
  at: Token;
}
function readBranches(p: Parser): Map<string, Branch> {
  const branches = new Map<string, Branch>();
  while (p.eat("|")) {
    const at = p.name();
    if (branches.has(at.text)) fail("Duplicate branch '" + at.text + "'", at);
    const names: string[] = [];
    while (p.peek() !== "=>") names.push(p.name().text);
    p.expect("=>");
    const tactics = p.until(
      (t) => t.text === "|" && (t.line === at.line || t.column <= at.column),
    );
    branches.set(at.text, { names, tactics, at });
  }
  return branches;
}

function eliminate(e: Elaborator, g: Goal, p: Parser, tactic: string): State {
  const k = e.kernel;
  const token = p.name();
  const hyp =
    g.ctx.findLast((l) => l.variable.name === token.text) ??
    fail("Unknown hypothesis '" + token.text + "'", token);
  const h = hyp.value ?? hyp.variable;
  const { name, args, level } = shape(k, hyp.type);
  const [a, b] = args;
  const branches = new Map<string, Branch>();
  let fields: string[] = [];
  if (p.eat("with")) {
    if (tactic === "rcases") {
      if (p.eat("⟨")) {
        fields = [p.name().text];
        p.expect(",");
        fields.push(p.name().text);
        p.expect("⟩");
      } else {
        fields = [p.name().text];
        p.expect("|");
        fields.push(p.name().text);
      }
    } else {
      for (const [label, branch] of readBranches(p))
        branches.set(label, branch);
      if (!branches.size) fail("Expected a case branch", p.at);
    }
  }
  const hasBranches = branches.size > 0;
  const goals: Goal[] = [];
  function branch(
    label: string,
    types: (locals: Local[]) => Expr[],
    target: (locals: Local[]) => Expr,
    defaults: string[],
  ): Expr {
    const data = branches.get(label);
    if (hasBranches && !data) fail("Missing branch '" + label + "'", token);
    branches.delete(label);
    if (data && data.names.length > defaults.length)
      fail("Too many branch names", data.at);
    const locals: Local[] = [];
    for (let i = 0; i < defaults.length; i++) {
      const domain = types(locals)[i];
      const hint = data?.names[i] ?? defaults[i];
      locals.push(named([...g.ctx, ...locals], hint, domain));
    }
    const child = goal([...g.ctx, ...locals], target(locals));
    let term: Expr;
    if (data)
      term = located(data.at, () =>
        proveBy(e, child.ctx, child.target, data.tactics),
      );
    else {
      goals.push(child);
      term = child.hole;
    }
    return locals.reduceRight<Expr>((body, l) => lam(l, body), term);
  }
  const target = () => g.target;
  let term: Expr;
  if (tactic === "induction" || name === "Nat") {
    if (name !== "Nat" || h.kind !== "var")
      fail("Expected a natural number variable for induction", token);
    const x = named(g.ctx, "n", nat);
    const motive = lam(x, subst(g.target, h, x.variable));
    const at = (n: Expr) => subst(g.target, h, n);
    const zero = branch(
      "zero",
      () => [],
      () => at(lit(0n)),
      [],
    );
    const ih = tactic === "induction";
    const step = branch(
      "succ",
      (ls) => [nat, at(ls[0]?.variable ?? x.variable)],
      (ls) => at(call("Nat.succ", [ls[0].variable])),
      ih ? ["n", "ih"] : ["n"],
    );
    let successor = step;
    if (!ih) {
      const prev = local("k", nat);
      successor = lam(
        prev,
        lam(local("_", at(prev.variable)), app(step, prev.variable)),
      );
    }
    term = call(
      "Nat.rec",
      [zero, successor, h],
      [motive],
      k.universe(g.target, g.ctx),
    );
  } else if (name === "And" || name === "Exists") {
    const body = branch(
      "intro",
      (ls) => [a, name === "And" ? b : app(b, ls[0]?.variable ?? h)],
      target,
      fields.length ? fields : ["x", "hx"],
    );
    if (name === "And")
      term = app(
        app(body, call("And.left", [h], args)),
        call("And.right", [h], args),
      );
    else term = call("Exists.elim", [h, body], [...args, g.target], level);
  } else if (name === "Or") {
    const left = branch("inl", () => [a], target, [fields[0] ?? "ha"]);
    const right = branch("inr", () => [b], target, [fields[1] ?? "hb"]);
    term = call("Or.elim", [h, left, right], [a, b, g.target]);
  } else if (name === "False")
    term = call("False.elim", [h], [g.target], k.universe(g.target, g.ctx));
  else fail("Expected And, Or, Exists, False or Nat", token);
  if (branches.size)
    fail("Unknown branch '" + branches.keys().next().value + "'", token);
  return { term, goals };
}

function tactic(e: Elaborator, g: Goal, p: Parser): State {
  const op = p.take();
  const k = e.kernel;
  switch (op.text) {
    case "intro":
    case "intros": {
      let state = initial(g.ctx, g.target);
      if (!p.done) {
        while (!p.done) state = plug(state, intro(e, state.goals[0], p.name()));
      } else {
        do {
          state = plug(state, intro(e, state.goals[0]));
        } while (
          op.text === "intros" &&
          k.whnf(state.goals[0].target).kind === "pi"
        );
      }
      return state;
    }
    case "exact":
      return solved(e.term(p.complete(), g.ctx, g.target));
    case "assumption":
      return solved(
        assumption(e, g) ?? fail("No matching assumption\n" + describe(g)),
      );
    case "rfl":
      return solved(
        reflexivity(e, g) ?? fail("Reflexivity failed\n" + describe(g)),
      );
    case "contradiction":
      return solved(
        contradiction(e, g) ?? fail("No contradiction found\n" + describe(g)),
      );
    case "decide": {
      const evidence = decide(k, g.ctx, g.target);
      if (!evidence?.yes)
        fail(evidence ? "Proposition is false" : "Could not decide this goal");
      return solved(evidence.proof);
    }
    case "trivial": {
      const term =
        assumption(e, g) ??
        reflexivity(e, g) ??
        (shape(k, g.target).name === "True"
          ? constant("True.intro")
          : contradiction(e, g));
      return solved(term ?? fail("Could not close the goal\n" + describe(g)));
    }
    case "constructor":
    case "left":
    case "right":
    case "symm":
      return constructor(e, g, op.text);
    case "apply": {
      const s = p.complete();
      const fn = e.term(s, g.ctx);
      const { term, premises } = e.application(
        fn,
        [],
        g.ctx,
        g.target,
        false,
        true,
      );
      return {
        term,
        goals: premises.map((l) => ({
          ctx: g.ctx,
          hole: l.variable,
          target: l.type,
        })),
      };
    }
    case "rw":
    case "simp":
      return rewrite(e, g, p, op.text === "simp");
    case "cases":
    case "rcases":
    case "induction":
      return eliminate(e, g, p, op.text);
    case "exists": {
      const { name, args, level } = shape(k, g.target);
      if (name !== "Exists") fail("Expected an existential goal");
      const witness = e.term(p.complete(), g.ctx, args[0]);
      const child = goal(g.ctx, k.whnf(app(args[1], witness)));
      return {
        goals: [child],
        term: call("Exists.intro", [witness, child.hole], args, level),
      };
    }
    case "have": {
      const name = p.name();
      const type = p.eat(":") ? e.type(p.term(), g.ctx) : undefined;
      p.expect(":=");
      const value = e.term(p.complete(), g.ctx, type);
      const l = local(name.text, type ?? k.infer(value, g.ctx));
      const child = goal([...g.ctx, l], g.target);
      return { goals: [child], term: app(lam(l, child.hole), value) };
    }
    case "change": {
      const target = e.type(p.complete(), g.ctx);
      if (!k.equal(target, g.target, g.ctx))
        fail("The new target is not definitionally equal to the goal");
      return initial(g.ctx, target);
    }
    case "exfalso": {
      const child = goal(g.ctx, constant("False"));
      return {
        goals: [child],
        term: call(
          "False.elim",
          [child.hole],
          [g.target],
          k.universe(g.target, g.ctx),
        ),
      };
    }
    case "admit":
    case "sorry":
      fail("Incomplete proof", op);
    default:
      fail("Unsupported tactic '" + op.text + "'", op);
  }
}

function runOne(e: Elaborator, g: Goal, tokens: Token[], at: Position): State {
  return located(at, () => {
    const p = new Parser(tokens);
    if (p.eat("·")) return solved(proveBy(e, g.ctx, g.target, p.rest()));
    if (p.eat("(")) {
      const group = p.until(() => false);
      p.expect(")");
      p.finish();
      return execute(e, initial(g.ctx, g.target), group);
    }
    const first = p.until((t) => t.text === "<;>");
    const command = new Parser(first, tokens[0]);
    const step = tactic(e, g, command);
    command.finish();
    if (p.eat("<;>")) return allGoals(e, step, p.rest(), at);
    p.finish();
    return step;
  });
}
function allGoals(
  e: Elaborator,
  state: State,
  tokens: Token[],
  at: Position,
): State {
  if (!tokens.length) fail("Expected a tactic", at);
  let term = state.term;
  const goals: Goal[] = [];
  for (const g of state.goals) {
    const step = runOne(e, g, tokens, tokens[0]);
    term = fill(term, g.hole, step.term);
    goals.push(...step.goals);
  }
  return { term, goals };
}

export function execute(e: Elaborator, state: State, tokens: Token[]): State {
  const p = new Parser(tokens);
  if (p.done) fail("Expected a tactic");
  while (!p.done) {
    const at = p.at;
    const g = state.goals[0] ?? fail("No goals to be solved", at);
    const focus = at.text === "·";
    const branching =
      (at.text === "cases" || at.text === "induction") && p.peek(2) === "with";
    const step = p.until((t, i) => {
      if (t.text === ";" && !focus && !branching) return true;
      if (t.line === at.line || t.column > at.column) return false;
      if (branching && t.text === "|") return false;
      return t.line > tokens[i - 1].line;
    });
    if (!step.length) fail("Expected a tactic", at);
    if (step[0].text === "all_goals")
      state = allGoals(e, state, step.slice(1), at);
    else state = plug(state, runOne(e, g, step, at));
    if (p.eat(";") && p.done) fail("Expected a tactic after ';'", at);
  }
  return state;
}

export function proveBy(
  e: Elaborator,
  ctx: Context,
  target: Expr,
  tokens: Token[],
): Expr {
  const state = execute(e, initial(ctx, target), tokens);
  if (state.goals.length)
    fail(
      "Unsolved goals\n" + state.goals.map(describe).join("\n\n"),
      tokens.at(-1),
    );
  e.kernel.check(state.term, target, ctx);
  return state.term;
}
