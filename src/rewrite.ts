import {
  app,
  call,
  constant,
  lam,
  local,
  occurs,
  pretty,
  subst,
  transform,
  type Context,
  type Expr,
  type Local,
} from "./expr.js";
import type { Elaborator } from "./elaborator.js";
import { shape, type Kernel } from "./kernel.js";
import { fail } from "./errors.js";

function match(
  pattern: Expr,
  value: Expr,
  params: Local[],
  bindings: Map<number, Expr>,
  k: Kernel,
): boolean {
  if (
    pattern.kind === "var" &&
    params.some((l) => l.variable.id === pattern.id)
  ) {
    const bound = bindings.get(pattern.id);
    if (bound) return k.equal(bound, value);
    bindings.set(pattern.id, value);
    return true;
  }
  if (pattern.kind === "app") {
    return (
      value.kind === "app" &&
      match(pattern.fn, value.fn, params, bindings, k) &&
      match(pattern.arg, value.arg, params, bindings, k)
    );
  }
  if (pattern.kind === "const")
    return (
      value.kind === "const" &&
      pattern.name === value.name &&
      pattern.level === value.level
    );
  return k.equal(pattern, value);
}

function instantiate(
  k: Kernel,
  ctx: Context,
  proof: Expr,
  params: Local[],
  pattern: Expr,
  target: Expr,
): Expr | undefined {
  let term: Expr | undefined;
  transform(target, (t) => {
    if (term) return t;
    const bindings = new Map<number, Expr>();
    if (
      !match(pattern, t, params, bindings, k) ||
      bindings.size !== params.length
    )
      return;
    let result = proof;
    for (const l of params) {
      const value = bindings.get(l.variable.id)!;
      // A match beneath a binder may contain variables outside this context.
      let escapes = false;
      transform(value, (v) => {
        if (v.kind === "var" && !ctx.some((c) => c.variable.id === v.id))
          escapes = true;
        return;
      });
      if (escapes) return;
      result = app(result, value, l.implicit);
    }
    term = result;
    return t;
  });
  return term;
}

export interface Rewrite {
  target: Expr;
  transport: (proof: Expr) => Expr;
}

export function rewriteTarget(
  e: Elaborator,
  ctx: Context,
  target: Expr,
  proof: Expr,
  reverse = false,
  optional = false,
): Rewrite | undefined {
  const k = e.kernel;
  let type = k.whnf(k.infer(proof, ctx));
  const params: Local[] = [];
  while (type.kind === "pi") {
    params.push(type.local);
    type = k.whnf(type.body);
  }
  const rule = shape(k, type);
  if (rule.name !== "Eq") fail("Rewrite expects an equality");
  const pattern = rule.args[reverse ? 2 : 1];
  if (params.length) {
    const specialized = instantiate(k, ctx, proof, params, pattern, target);
    if (!specialized) {
      if (optional) return;
      fail("No matching occurrence for " + pretty(proof, ctx));
    }
    proof = specialized;
  }
  const { args, level } = shape(k, k.infer(proof, ctx));
  const [domain, left, right] = args;
  const from = reverse ? right : left,
    to = reverse ? left : right;
  const x = local("x", domain);
  const body = transform(target, (t) =>
    k.equal(t, from) ? x.variable : undefined,
  );
  if (!occurs(body, x.variable)) {
    if (optional) return;
    fail("No occurrence of " + pretty(from, ctx) + " in the goal");
  }
  const motive = lam(x, body);
  const back = reverse ? proof : call("Eq.symm", [proof], args, level);
  k.infer(motive, ctx);
  return {
    target: subst(body, x.variable, to),
    transport: (value) =>
      call("Eq.subst", [back, value], [domain, motive, to, from], level),
  };
}

export const simpRules = [
  "Nat.zero_add",
  "Nat.zero_mul",
  "Nat.one_mul",
  "Nat.mul_one",
  "Nat.add_zero",
  "Nat.mul_zero",
].map((n) => constant(n));
