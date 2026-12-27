import {
  app,
  call,
  constant,
  fresh,
  lit,
  nat,
  pretty,
  sort,
  spine,
  subst,
  type Context,
  type Expr,
} from "./expr.js";
import { builtin, type Declaration } from "./prelude.js";
import { fail } from "./errors.js";

const MAX_BITS = 1_000_000;

function arithmetic(name: string, x: bigint, y: bigint): Expr | undefined {
  switch (name) {
    case "Nat.add":
      return lit(x + y);
    case "Nat.sub":
      return lit(x > y ? x - y : 0n);
    case "Nat.mul":
      if (x.toString(2).length + y.toString(2).length > MAX_BITS)
        fail("Natural number exceeds the size limit");
      return lit(x * y);
    case "Nat.div":
      return lit(y === 0n ? 0n : x / y);
    case "Nat.mod":
      return lit(y === 0n ? x : x % y);
    case "Nat.pow":
      if (x < 2n) return lit(y === 0n ? 1n : x);
      if (BigInt(x.toString(2).length) * y > MAX_BITS)
        fail("Power exceeds the size limit");
      return lit(x ** y);
    case "Nat.ble":
      return constant(x <= y ? "true" : "false");
    case "Nat.beq":
      return constant(x === y ? "true" : "false");
    default:
      return;
  }
}

function predecessor(e: Expr): Expr | undefined {
  if (e.kind === "nat" && e.value > 0n) return lit(e.value - 1n);
  if (e.kind === "app" && e.fn.kind === "const" && e.fn.name === "Nat.succ")
    return e.arg;
  return;
}

export function shape(kernel: Kernel, e: Expr) {
  const { head, args } = spine(kernel.whnf(e));
  return {
    name: head.kind === "const" ? head.name : "",
    level: head.kind === "const" ? head.level : 1,
    args,
  };
}

export class Kernel {
  constructor(
    readonly declarations: ReadonlyMap<string, Declaration>,
    private remaining = 250_000,
  ) {}
  private tick() {
    if (--this.remaining < 0)
      fail("Reduction or type checking exceeded the step limit");
  }
  lookup(name: string, level = 1): Declaration {
    return (
      this.declarations.get(name) ??
      builtin(name, level) ??
      fail("Unknown identifier '" + name + "'")
    );
  }

  private reduce(name: string, level: number, args: Expr[]): Expr | undefined {
    if (name === "Nat.rec" && args.length === 4) {
      const [motive, zero, step, n] = args;
      const value = this.whnf(n);
      if (value.kind === "nat") {
        // Evaluate a numeral one successor at a time to keep the JS stack flat.
        let result = zero;
        for (let i = 0n; i < value.value; i++) {
          this.tick();
          result = this.whnf(app(app(step, lit(i)), result));
        }
        return result;
      }
      const pred = predecessor(value);
      if (pred)
        return app(
          app(step, pred),
          call(name, [zero, step, pred], [motive], level),
        );
    }
    if (name === "Nat.succ" && args.length === 1) {
      const x = this.whnf(args[0]);
      if (x.kind === "nat") return lit(x.value + 1n);
    }
    if (name.startsWith("Nat.") && args.length === 2 && name !== "Nat.rec") {
      const right = this.whnf(args[1]);
      const left = this.whnf(args[0]);
      if (left.kind === "nat" && right.kind === "nat")
        return arithmetic(name, left.value, right.value);
      if (right.kind === "nat" && right.value === 0n) {
        if (name === "Nat.add" || name === "Nat.sub") return left;
        if (name === "Nat.mul") return lit(0n);
        if (name === "Nat.pow") return lit(1n);
      }
      // Keep large open arithmetic expressions compact. Closed expressions
      // were already evaluated with bigint above.
      if (right.kind === "nat" && right.value > 256n) return;
      const pred = predecessor(right);
      if (pred) {
        const smaller = call(name, [left, pred]);
        if (name === "Nat.add") return call("Nat.succ", [smaller]);
        if (name === "Nat.mul") return call("Nat.add", [smaller, left]);
        if (name === "Nat.pow") return call("Nat.mul", [smaller, left]);
      }
    }
    if (name === "cond" || name.startsWith("Bool.")) {
      const cond = name === "cond";
      if (args.length !== (cond ? 4 : name === "Bool.not" ? 1 : 2)) return;
      const test = this.whnf(args[cond ? 1 : 0]);
      if (
        test.kind !== "const" ||
        (test.name !== "true" && test.name !== "false")
      )
        return;
      const yes = test.name === "true";
      if (cond) return yes ? args[2] : args[3];
      if (name === "Bool.not") return constant(yes ? "false" : "true");
      if (name === "Bool.beq")
        return yes ? args[1] : call("Bool.not", [args[1]]);
      if (name === "Bool.and") return yes ? args[1] : test;
      if (name === "Bool.or") return yes ? test : args[1];
    }
    return;
  }

  whnf(term: Expr): Expr {
    let e = term;
    for (;;) {
      this.tick();
      if (e.kind === "const") {
        const decl = this.lookup(e.name, e.level);
        if (decl.kind === "theorem" || !decl.value) return e;
        e = decl.value;
      } else if (e.kind === "app") {
        const fn = this.whnf(e.fn);
        if (fn.kind === "lam") {
          e = subst(fn.body, fn.local.variable, e.arg);
          continue;
        }
        if (fn !== e.fn) e = app(fn, e.arg, e.implicit);
        const { head, args } = spine(e);
        if (head.kind !== "const") return e;
        const result = this.reduce(head.name, head.level, args);
        if (!result) return e;
        e = result;
      } else return e;
    }
  }

  normalize(term: Expr): Expr {
    const e = this.whnf(term);
    switch (e.kind) {
      case "pi":
      case "lam":
        return {
          ...e,
          local: { ...e.local, type: this.normalize(e.local.type) },
          body: this.normalize(e.body),
        };
      case "app":
        return app(this.normalize(e.fn), this.normalize(e.arg), e.implicit);
      default:
        return e;
    }
  }

  equal(x: Expr, y: Expr, context?: Context): boolean {
    this.tick();
    if (x === y) return true;
    const a = this.whnf(x),
      b = this.whnf(y);
    if (a === b) return true;
    if (a.kind === "var" && b.kind === "var" && a.id === b.id) return true;
    if (
      a.kind === "const" &&
      b.kind === "const" &&
      a.name === b.name &&
      a.level === b.level
    )
      return true;
    if (a.kind === "nat" && b.kind === "nat") return a.value === b.value;
    if (a.kind === "sort" && b.kind === "sort") return a.level === b.level;
    if (
      a.kind === "app" &&
      b.kind === "app" &&
      this.equal(a.fn, b.fn, context) &&
      this.equal(a.arg, b.arg, context)
    )
      return true;
    if (
      (a.kind === "pi" && b.kind === "pi") ||
      (a.kind === "lam" && b.kind === "lam")
    ) {
      if (!this.equal(a.local.type, b.local.type, context)) return false;
      const variable = fresh(a.local.variable.name);
      return this.equal(
        subst(a.body, a.local.variable, variable),
        subst(b.body, b.local.variable, variable),
        context && [...context, { ...a.local, variable }],
      );
    }
    if (a.kind === "lam" || b.kind === "lam") {
      const f = a.kind === "lam" ? a : b;
      if (f.kind === "lam") {
        const other = a === f ? b : a;
        return this.equal(
          f.body,
          app(other, f.local.variable),
          context && [...context, f.local],
        );
      }
    }
    // Proof irrelevance is applicable only to already typed terms.
    if (context) {
      const p = this.infer(a, context);
      const s = this.whnf(this.infer(p, context));
      if (s.kind === "sort" && s.level === 0)
        return this.equal(p, this.infer(b, context));
    }
    return false;
  }

  universe(e: Expr, context: Context): number {
    const s = this.whnf(this.infer(e, context));
    if (s.kind !== "sort")
      fail(
        "Expected a type, got " +
          pretty(e, context) +
          " : " +
          pretty(s, context),
      );
    return s.level;
  }

  infer(e: Expr, context: Context): Expr {
    this.tick();
    switch (e.kind) {
      case "sort":
        return sort(e.level + 1);
      case "const":
        return this.lookup(e.name, e.level).type;
      case "nat":
        return nat;
      case "var": {
        const l = context.findLast((l) => l.variable.id === e.id);
        return l?.type ?? fail("Unbound variable '" + e.name + "'");
      }
      case "pi": {
        const domain = this.universe(e.local.type, context);
        const codomain = this.universe(e.body, [...context, e.local]);
        return sort(codomain === 0 ? 0 : Math.max(domain, codomain));
      }
      case "lam": {
        this.universe(e.local.type, context);
        const body = this.infer(e.body, [...context, e.local]);
        return { kind: "pi", local: e.local, body };
      }
      case "app": {
        const fn = this.whnf(this.infer(e.fn, context));
        if (fn.kind !== "pi")
          fail(
            "Expected a function, got " +
              pretty(e.fn, context) +
              " : " +
              pretty(fn, context),
          );
        this.check(e.arg, fn.local.type, context);
        return subst(fn.body, fn.local.variable, e.arg);
      }
    }
  }

  check(e: Expr, expected: Expr, context: Context): void {
    const actual = this.infer(e, context);
    if (!this.equal(actual, expected, context))
      fail(
        "Type mismatch\n  " +
          pretty(e, context) +
          " : " +
          pretty(actual, context) +
          "\nExpected " +
          pretty(expected, context),
      );
  }
}
