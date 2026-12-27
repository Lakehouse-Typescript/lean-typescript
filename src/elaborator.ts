import {
  app,
  arrow,
  bool,
  call,
  constant,
  fresh,
  infix,
  lam,
  lit,
  local,
  nat,
  occurs,
  pi,
  pretty,
  prop,
  sort,
  spine,
  subst,
  transform,
  type Context,
  type Expr,
  type Local,
} from "./expr.js";
import { fail, located } from "./errors.js";
import { builtin } from "./prelude.js";
import type { Binder, Syntax, Token } from "./parser.js";
import { shape, type Kernel } from "./kernel.js";
import { decide } from "./decide.js";
import { proveBy } from "./tactics.js";

const operators = new Map<string, string>(
  Object.entries(infix).map(([k, [op]]) => [op, k]),
);
const projections = new Map([
  ["And.1", "And.left"],
  ["And.2", "And.right"],
  ["And.left", "And.left"],
  ["And.right", "And.right"],
  ["Iff.1", "Iff.mp"],
  ["Iff.2", "Iff.mpr"],
  ["Iff.mp", "Iff.mp"],
  ["Iff.mpr", "Iff.mpr"],
  ["Iff.symm", "Iff.symm"],
  ["Eq.symm", "Eq.symm"],
  ["Nat.succ", "Nat.succ"],
]);
const polymorphic = new Set([
  "Eq",
  "rfl",
  "Eq.refl",
  "Eq.symm",
  "Eq.trans",
  "Eq.subst",
  "congrArg",
  "id",
  "False.elim",
  "cond",
  "Exists",
  "Exists.intro",
  "Exists.elim",
]);

// Matching supplies candidates for omitted arguments. The kernel checks the
// resulting ordinary application, including every inferred argument.
class Arguments {
  readonly holes = new Set<number>();
  readonly solutions = new Map<number, Expr>();
  constructor(private kernel: Kernel) {}

  resolve(t: Expr): Expr {
    return transform(t, (e) => {
      if (e.kind !== "var") return;
      const value = this.solutions.get(e.id);
      if (value) return this.resolve(value);
    });
  }
  unresolved(t: Expr) {
    let result = false;
    transform(t, (e) => {
      if (e.kind === "var" && this.holes.has(e.id) && !this.solutions.has(e.id))
        result = true;
      return result ? e : undefined;
    });
    return result;
  }
  match(pattern: Expr, actual: Expr) {
    const p = this.kernel.whnf(this.resolve(pattern));
    const a = this.kernel.whnf(this.resolve(actual));
    if (p.kind === "var" && this.holes.has(p.id)) {
      if (!occurs(a, p)) this.solutions.set(p.id, a);
    } else if (p.kind === "app" && a.kind === "app") {
      this.match(p.fn, a.fn);
      this.match(p.arg, a.arg);
    } else if (
      (p.kind === "pi" && a.kind === "pi") ||
      (p.kind === "lam" && a.kind === "lam")
    ) {
      this.match(p.local.type, a.local.type);
      const v = fresh("_");
      this.match(
        subst(p.body, p.local.variable, v),
        subst(a.body, a.local.variable, v),
      );
    }
  }
}

export interface Application {
  term: Expr;
  premises: Local[];
}

export class Elaborator {
  constructor(
    readonly kernel: Kernel,
    readonly namespace = "",
  ) {}

  private resolve(at: Token, ctx: Context): Expr {
    const name = at.text;
    if (name === "sorry" || name === "admit" || name === "_")
      fail("Incomplete proof or term '" + name + "'", at);
    const l = ctx.findLast((l) => l.variable.name === name);
    if (l) return l.value ?? l.variable;
    const path = this.namespace.split(".").filter(Boolean);
    while (path.length) {
      const key = path.join(".") + "." + name;
      if (this.kernel.declarations.has(key)) return constant(key);
      path.pop();
    }
    if (this.kernel.declarations.has(name) || builtin(name))
      return constant(name);
    const dot = name.lastIndexOf(".");
    if (dot > 0) {
      const base = this.resolve({ ...at, text: name.slice(0, dot) }, ctx);
      return this.project(base, name.slice(dot + 1), ctx);
    }
    fail("Unknown identifier '" + name + "'", at);
  }
  private project(base: Expr, field: string, ctx: Context): Expr {
    const { name, args, level } = shape(
      this.kernel,
      this.kernel.infer(base, ctx),
    );
    const op =
      projections.get(name + "." + field) ??
      fail("Unknown projection '." + field + "' on " + pretty(base, ctx));
    return call(op, [base], args, level);
  }

  application(
    fn: Expr,
    inputs: Syntax[],
    ctx: Context,
    expected?: Expr,
    explicit = false,
    apply = false,
  ): Application {
    const k = this.kernel;
    if (!inputs.length && !apply && (!expected || explicit))
      return { term: fn, premises: [] };
    const state = new Arguments(k);
    const slots: { parameter: Local; input: Syntax | undefined }[] = [];
    let result = k.infer(fn, ctx);
    let index = 0;
    while (true) {
      const t = k.whnf(result);
      if (t.kind !== "pi") break;
      const insert = t.local.implicit && !explicit;
      if (index === inputs.length && !apply && !insert) break;
      if (
        index === inputs.length &&
        apply &&
        expected &&
        !state.unresolved(t) &&
        k.equal(t, expected)
      )
        break;
      const input =
        insert || index >= inputs.length ? undefined : inputs[index++];
      const parameter = local(
        t.local.variable.name,
        t.local.type,
        t.local.implicit,
      );
      state.holes.add(parameter.variable.id);
      slots.push({ parameter, input });
      result = subst(t.body, t.local.variable, parameter.variable);
    }
    if (index < inputs.length) {
      if (!index || !state.unresolved(result))
        fail("Too many arguments for " + pretty(fn, ctx), inputs[index].at);
      // Instantiating a dependent return type can expose more parameters.
      const prefix = this.application(
        fn,
        inputs.slice(0, index),
        ctx,
        undefined,
        explicit,
      ).term;
      return this.application(
        prefix,
        inputs.slice(index),
        ctx,
        expected,
        explicit,
        apply,
      );
    }
    if (expected) state.match(result, expected);
    for (const { parameter, input } of slots) {
      if (!input || (input.kind === "name" && input.at.text === "_")) continue;
      const domain = state.resolve(parameter.type);
      const arg = this.term(
        input,
        ctx,
        state.unresolved(domain) ? undefined : domain,
      );
      state.match(parameter.type, k.infer(arg, ctx));
      state.solutions.set(parameter.variable.id, arg);
    }
    if (expected) state.match(result, expected);
    const premises: Local[] = [];
    let term = fn;
    for (const [i, { parameter, input }] of slots.entries()) {
      const v = parameter.variable;
      const domain = state.resolve(parameter.type);
      let arg = state.resolve(v);
      if (state.unresolved(arg)) {
        if (!apply || parameter.implicit || state.unresolved(domain) || input)
          fail(
            "Cannot infer argument '" + v.name + "' of " + pretty(fn, ctx),
            input?.at,
          );
        premises.push({ ...parameter, type: domain });
        arg = v;
      }
      if (i === 0 && fn.kind === "const" && polymorphic.has(fn.name)) {
        term = constant(fn.name, k.universe(arg, ctx));
      }
      term = app(term, arg, parameter.implicit);
    }
    if (apply && expected) k.check(term, expected, [...ctx, ...premises]);
    return { term, premises };
  }

  private bind(
    binders: Binder[],
    ctx: Context,
    expected?: Expr,
  ): { locals: Local[]; bodyType: Expr | undefined } {
    const locals: Local[] = [];
    for (const binder of binders) {
      const annotation = binder.domain
        ? this.type(binder.domain, [...ctx, ...locals])
        : undefined;
      for (const token of binder.names) {
        const t: Expr | undefined = expected && this.kernel.whnf(expected);
        const domain: Expr =
          annotation ??
          (t?.kind === "pi" ? t.local.type : undefined) ??
          fail("Provide a type for '" + token.text + "'", token);
        const l = local(token.text, domain, binder.implicit);
        locals.push(l);
        expected =
          t?.kind === "pi"
            ? subst(t.body, t.local.variable, l.variable)
            : undefined;
      }
    }
    return { locals, bodyType: expected };
  }
  parameters(binders: Binder[], ctx: Context): Local[] {
    return this.bind(binders, ctx).locals;
  }

  type(s: Syntax, ctx: Context): Expr {
    const e = this.term(s, ctx);
    located(s.at, () => this.kernel.universe(e, ctx));
    return e;
  }

  term(s: Syntax, ctx: Context, expected?: Expr): Expr {
    return located(s.at, () => {
      const result = this.elaborate(s, ctx, expected);
      if (expected) this.kernel.check(result, expected, ctx);
      else this.kernel.infer(result, ctx);
      return result;
    });
  }

  private toBool(term: Expr, ctx: Context): Expr {
    const k = this.kernel;
    const type = k.infer(term, ctx);
    if (k.equal(type, bool)) return term;
    if (!k.equal(type, prop))
      fail("Expected a proposition or a boolean condition");
    const { head, args: original } = spine(term);
    if (head.kind === "const" && head.name === "Not")
      return call("Bool.not", [this.toBool(original[0], ctx)]);
    const { name, args } = shape(k, term);
    if (name === "Nat.le") return call("Nat.ble", args);
    if (name === "Eq" && (k.equal(args[0], nat) || k.equal(args[0], bool)))
      return call(
        k.equal(args[0], nat) ? "Nat.beq" : "Bool.beq",
        args.slice(1),
      );
    if (name === "And" || name === "Or")
      return call(
        name === "And" ? "Bool.and" : "Bool.or",
        args.map((a) => this.toBool(a, ctx)),
      );
    const evidence = decide(k, ctx, term);
    if (!evidence) fail("Cannot decide " + pretty(term, ctx));
    k.check(evidence.proof, evidence.yes ? term : call("Not", [term]), ctx);
    return constant(evidence.yes ? "true" : "false");
  }

  private elaborate(s: Syntax, ctx: Context, expected?: Expr): Expr {
    const k = this.kernel;
    switch (s.kind) {
      case "nat":
        return lit(s.value);
      case "sort":
        return sort(s.level);
      case "name": {
        const fn = this.resolve(s.at, ctx);
        return this.application(fn, [], ctx, expected, s.explicit).term;
      }
      case "ann":
        return this.term(s.expr, ctx, this.type(s.type, ctx));
      case "app": {
        if (
          s.fn.kind === "name" &&
          s.fn.at.text === "decide" &&
          s.args.length === 1
        )
          return this.toBool(this.term(s.args[0], ctx, prop), ctx);
        const fn = this.term(s.fn, ctx);
        return this.application(
          fn,
          s.args,
          ctx,
          expected,
          s.fn.kind === "name" && s.fn.explicit,
        ).term;
      }
      case "let": {
        const type = s.type && this.type(s.type, ctx);
        const value = this.term(s.value, ctx, type);
        const l = { ...local(s.name.text, type ?? k.infer(value, ctx)), value };
        return this.term(s.body, [...ctx, l], expected);
      }
      case "lam":
      case "pi":
      case "exists": {
        const { locals, bodyType } = this.bind(
          s.binders,
          ctx,
          s.kind === "lam" ? expected : undefined,
        );
        const context = [...ctx, ...locals];
        let body =
          s.kind === "pi"
            ? this.type(s.body, context)
            : this.term(s.body, context, s.kind === "exists" ? prop : bodyType);
        for (let i = locals.length - 1; i >= 0; --i) {
          const l = locals[i];
          if (s.kind === "exists")
            body = call(
              "Exists",
              [lam(l, body)],
              [l.type],
              k.universe(l.type, context.slice(0, ctx.length + i)),
            );
          else body = s.kind === "pi" ? pi(l, body) : lam(l, body);
        }
        return body;
      }
      case "op": {
        const [a, b, c] = s.args;
        if (s.op === "→") return arrow(this.type(a, ctx), this.type(b, ctx));
        if (s.op === "¬") return call("Not", [this.term(a, ctx, prop)]);
        if (s.op === "!") return call("Bool.not", [this.term(a, ctx, bool)]);
        if (s.op.startsWith("."))
          return this.project(this.term(a, ctx), s.op.slice(1), ctx);
        if (s.op === "if") {
          const test = this.toBool(this.term(a, ctx), ctx),
            yes = this.term(b, ctx, expected),
            type = k.infer(yes, ctx);
          return call(
            "cond",
            [test, yes, this.term(c, ctx, type)],
            [type],
            k.universe(type, ctx),
          );
        }
        if (s.op === "==" || s.op === "!=") {
          const left = this.term(a, ctx),
            type = k.infer(left, ctx);
          if (!k.equal(type, nat) && !k.equal(type, bool))
            fail("Expected Nat or Bool for boolean equality");
          const test = call(k.equal(type, nat) ? "Nat.beq" : "Bool.beq", [
            left,
            this.term(b, ctx, type),
          ]);
          return s.op === "==" ? test : call("Bool.not", [test]);
        }
        if (s.op === "=" || s.op === "≠") {
          const left = this.term(a, ctx),
            type = k.infer(left, ctx);
          const eq = call(
            "Eq",
            [left, this.term(b, ctx, type)],
            [type],
            k.universe(type, ctx),
          );
          return s.op === "=" ? eq : call("Not", [eq]);
        }
        if (s.op === ">" || s.op === "≥")
          return this.application(
            constant(s.op === ">" ? "Nat.lt" : "Nat.le"),
            [b, a],
            ctx,
            expected,
          ).term;
        const name =
          operators.get(s.op) ?? fail("Unknown operator '" + s.op + "'");
        return this.application(constant(name), s.args, ctx, expected).term;
      }
      case "tuple": {
        if (!expected || s.items.length < 2)
          fail("A constructor needs a target and at least two fields");
        const { name, args, level } = shape(k, expected);
        const [a, b] = args;
        const tail: Syntax =
          s.items.length === 2 ? s.items[1] : { ...s, items: s.items.slice(1) };
        if (name === "Exists") {
          const witness = this.term(s.items[0], ctx, a);
          return call(
            "Exists.intro",
            [witness, this.term(tail, ctx, app(b, witness))],
            args,
            level,
          );
        }
        if (name !== "And" && name !== "Iff")
          fail("Expected And, Iff or Exists, got " + pretty(expected, ctx));
        const first = this.term(
          s.items[0],
          ctx,
          name === "And" ? a : arrow(a, b),
        );
        const second = this.term(tail, ctx, name === "And" ? b : arrow(b, a));
        return call(name + ".intro", [first, second], args);
      }
      case "by": {
        if (!expected) fail("A tactic proof needs an expected type");
        return proveBy(this, ctx, expected, s.tokens);
      }
    }
  }
}
