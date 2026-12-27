export interface Variable {
  kind: "var";
  id: number;
  name: string;
}
export interface Local {
  variable: Variable;
  value?: Expr;
  type: Expr;
  implicit: boolean;
}
export type Context = readonly Local[];
export type Expr =
  | Variable
  | { kind: "const"; name: string; level: number }
  | { kind: "sort"; level: number }
  | { kind: "nat"; value: bigint }
  | { kind: "app"; fn: Expr; arg: Expr; implicit: boolean }
  | { kind: "lam" | "pi"; local: Local; body: Expr };

let nextId = 0;
export function fresh(name: string): Variable {
  return { kind: "var", name, id: ++nextId };
}
export function local(name: string, type: Expr, implicit = false): Local {
  return { variable: fresh(name), type, implicit };
}
export function constant(name: string, level = 1): Expr {
  return { kind: "const", name, level };
}
export const sort = (level: number): Expr => ({ kind: "sort", level });
export const prop = sort(0);
export const type = sort(1);
export const nat = constant("Nat");
export const bool = constant("Bool");
export const lit = (value: bigint): Expr => ({ kind: "nat", value });
export const app = (fn: Expr, arg: Expr, implicit = false): Expr => ({
  kind: "app",
  fn,
  arg,
  implicit,
});
export const lam = (l: Local, body: Expr): Expr => ({
  kind: "lam",
  local: l,
  body,
});
export const pi = (l: Local, body: Expr): Expr => ({
  kind: "pi",
  local: l,
  body,
});
export function arrow(from: Expr, to: Expr): Expr {
  return pi(local("_", from), to);
}
export function call(
  name: string,
  args: Expr[],
  hidden: Expr[] = [],
  level = 1,
): Expr {
  let result = constant(name, level);
  for (const arg of hidden) result = app(result, arg, true);
  for (const arg of args) result = app(result, arg);
  return result;
}
export function spine(expr: Expr) {
  const args: Expr[] = [];
  const visible: Expr[] = [];
  let head = expr;
  while (head.kind === "app") {
    args.push(head.arg);
    if (!head.implicit) visible.push(head.arg);
    head = head.fn;
  }
  return { head, args: args.reverse(), visible: visible.reverse() };
}

export function occurs(expr: Expr, v: Variable): boolean {
  switch (expr.kind) {
    case "var":
      return expr.id === v.id;
    case "app":
      return occurs(expr.fn, v) || occurs(expr.arg, v);
    case "pi":
    case "lam":
      return (
        occurs(expr.local.type, v) ||
        (v.id !== expr.local.variable.id && occurs(expr.body, v))
      );
    default:
      return false;
  }
}

export function transform(
  expr: Expr,
  replace: (e: Expr) => Expr | undefined,
): Expr {
  const result = replace(expr);
  if (result) return result;
  switch (expr.kind) {
    case "app": {
      const fn = transform(expr.fn, replace),
        arg = transform(expr.arg, replace);
      return fn === expr.fn && arg === expr.arg
        ? expr
        : app(fn, arg, expr.implicit);
    }
    case "pi":
    case "lam": {
      const type = transform(expr.local.type, replace),
        body = transform(expr.body, replace);
      return type === expr.local.type && body === expr.body
        ? expr
        : { ...expr, local: { ...expr.local, type }, body };
    }
    default:
      return expr;
  }
}

// Free variables carry unique identities. Reopen a binder if a shared term
// would otherwise capture one of its own variables during reduction.
export function subst(expr: Expr, v: Variable, value: Expr): Expr {
  return transform(expr, (e) => {
    if (e.kind === "var" && e.id === v.id) return value;
    if (e.kind !== "lam" && e.kind !== "pi") return;
    const bound = e.local.variable;
    if (bound.id === v.id)
      return {
        ...e,
        local: { ...e.local, type: subst(e.local.type, v, value) },
      };
    if (occurs(value, bound) && occurs(e.body, v)) {
      const variable = fresh(bound.name);
      return {
        ...e,
        local: { ...e.local, variable, type: subst(e.local.type, v, value) },
        body: subst(subst(e.body, bound, variable), v, value),
      };
    }
  });
}

export const infix = {
  Iff: ["↔", 20],
  Or: ["∨", 30],
  And: ["∧", 35],
  Eq: ["=", 50],
  "Nat.le": ["≤", 50],
  "Nat.lt": ["<", 50],
  "Nat.add": ["+", 65],
  "Nat.sub": ["-", 65],
  "Nat.mul": ["*", 70],
  "Nat.div": ["/", 70],
  "Nat.mod": ["%", 70],
  "Nat.pow": ["^", 80],
  "Bool.and": ["&&", 35],
  "Bool.or": ["||", 30],
  "Nat.beq": ["==", 50],
} as const;

export function pretty(expr: Expr, context: Context = []): string {
  const names = new Map(context.map((l) => [l.variable.id, l.variable.name]));
  function go(e: Expr, min: number): string {
    const parens = (s: string, p: number) => (p < min ? "(" + s + ")" : s);
    switch (e.kind) {
      case "var":
        return names.get(e.id) ?? e.name;
      case "const":
        return e.name;
      case "sort":
        return e.level === 0
          ? "Prop"
          : e.level === 1
            ? "Type"
            : "Type " + (e.level - 1);
      case "nat":
        return e.value.toString();
      case "pi":
      case "lam": {
        const v = e.local.variable;
        if (e.kind === "pi" && !e.local.implicit && !occurs(e.body, v))
          return parens(go(e.local.type, 26) + " → " + go(e.body, 25), 25);
        const domain = go(e.local.type, 0);
        const name = uniqueName(v.name, names.values());
        names.set(v.id, name);
        const body = go(e.body, 0);
        names.delete(v.id);
        const field = name + " : " + domain;
        const binder = e.local.implicit ? "{" + field + "}" : "(" + field + ")";
        return parens(
          e.kind === "lam"
            ? "fun " + binder + " => " + body
            : "∀ " + binder + ", " + body,
          0,
        );
      }
      case "app": {
        const { head, visible: args } = spine(e);
        if (head.kind === "const") {
          const name = head.name;
          if (
            name === "Exists" &&
            args.length === 1 &&
            args[0].kind === "lam"
          ) {
            const a = args[0],
              v = a.local.variable;
            const binder = uniqueName(v.name, names.values());
            names.set(v.id, binder);
            const out =
              "∃ " +
              binder +
              " : " +
              go(a.local.type, 0) +
              ", " +
              go(a.body, 0);
            names.delete(v.id);
            return parens(out, 0);
          }
          if (name === "Not" && args.length === 1)
            return parens("¬" + go(args[0], 40), 40);
          if (name === "Bool.not" && args.length === 1)
            return parens("!" + go(args[0], 40), 40);
          if (Object.hasOwn(infix, name) && args.length === 2) {
            const [op, p] = infix[name as keyof typeof infix];
            const right = ["∨", "∧", "^"].includes(op);
            return parens(
              go(args[0], p + Number(right || p === 50 || op === "↔")) +
                " " +
                op +
                " " +
                go(args[1], p + Number(!right)),
              p,
            );
          }
        }
        if (!args.length) return go(head, min);
        return parens(
          [go(head, 100), ...args.map((a) => go(a, 101))].join(" "),
          100,
        );
      }
    }
  }
  return go(expr, 0);
}

export function uniqueName(hint: string, names: Iterable<string>): string {
  const used = new Set(names);
  const base = hint === "_" ? "x" : hint;
  if (!used.has(base)) return base;
  let i = 1;
  while (used.has(base + i)) i++;
  return base + i;
}
