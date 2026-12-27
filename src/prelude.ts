import {
  app,
  arrow,
  bool,
  call,
  constant,
  lam,
  lit,
  local,
  nat,
  pi,
  prop,
  sort,
  type,
  type Expr,
} from "./expr.js";

export interface Declaration {
  type: Expr;
  value?: Expr;
  kind: "def" | "theorem" | "builtin";
}

function bind(
  name: string,
  domain: Expr,
  body: (x: Expr) => Expr,
  implicit = true,
): Expr {
  const l = local(name, domain, implicit);
  return pi(l, body(l.variable));
}
const implies = (a: Expr, b: Expr, c: Expr) => arrow(a, arrow(b, c));
const propositions = (build: (a: Expr, b: Expr) => Expr) =>
  bind("a", prop, (a) => bind("b", prop, (b) => build(a, b)));
const pair = (name: string, a: Expr, b: Expr) => call(name, [a, b]);
const and = (a: Expr, b: Expr) => pair("And", a, b);
const or = (a: Expr, b: Expr) => pair("Or", a, b);
const iff = (a: Expr, b: Expr) => pair("Iff", a, b);
const falseType = constant("False");
const unaryBool = arrow(bool, bool);
const binaryNat = implies(nat, nat, nat);
const binaryProp = implies(prop, prop, prop);
const notArg = local("a", prop);

const naturals = (build: (a: Expr, b: Expr) => Expr) =>
  bind("n", nat, (n) => bind("m", nat, (m) => build(n, m)));
const equal = (domain: Expr, x: Expr, y: Expr) => call("Eq", [x, y], [domain]);
const le = (x: Expr, y: Expr) => pair("Nat.le", x, y);
const bleTrue = (x: Expr, y: Expr) =>
  equal(bool, pair("Nat.ble", x, y), constant("true"));
const not = (p: Expr) => call("Not", [p]);
const ltX = local("x", nat),
  ltY = local("y", nat);
const lessThan = lam(
  ltX,
  lam(ltY, le(call("Nat.succ", [ltX.variable]), ltY.variable)),
);

const base = new Map<string, Expr>([
  ["Nat", type],
  ["Nat.zero", nat],
  ["Nat.succ", arrow(nat, nat)],
  ["Nat.add", binaryNat],
  ["Nat.sub", binaryNat],
  ["Nat.mul", binaryNat],
  ["Nat.pow", binaryNat],
  ["Nat.div", binaryNat],
  ["Nat.mod", binaryNat],
  ["Nat.beq", implies(nat, nat, bool)],
  ["Nat.ble", implies(nat, nat, bool)],
  ["Nat.lt", implies(nat, nat, prop)],
  ["Nat.le", implies(nat, nat, prop)],
  ["Nat.le_of_ble_eq_true", naturals((x, y) => arrow(bleTrue(x, y), le(x, y)))],
  [
    "Nat.not_le_of_not_ble_eq_true",
    naturals((x, y) => arrow(not(bleTrue(x, y)), not(le(x, y)))),
  ],
  [
    "Nat.ne_of_beq_eq_false",
    naturals((x, y) =>
      arrow(
        equal(bool, pair("Nat.beq", x, y), constant("false")),
        not(equal(nat, x, y)),
      ),
    ),
  ],
  ["Bool.false_ne_true", not(equal(bool, constant("false"), constant("true")))],
  ["Nat.le.refl", bind("n", nat, (n) => le(n, n))],
  [
    "Nat.le.step",
    naturals((x, y) => arrow(le(x, y), le(x, call("Nat.succ", [y])))),
  ],
  ["Bool", type],
  ["true", bool],
  ["false", bool],
  ["Bool.not", unaryBool],
  ["Bool.beq", arrow(bool, unaryBool)],
  ["Bool.and", arrow(bool, unaryBool)],
  ["Bool.or", arrow(bool, unaryBool)],
  ["True", prop],
  ["True.intro", constant("True")],
  ["trivial", constant("True")],
  ["False", prop],
  ["Not", arrow(prop, prop)],
  ["And", binaryProp],
  ["Or", binaryProp],
  ["Iff", binaryProp],
  ["And.intro", propositions((a, b) => implies(a, b, and(a, b)))],
  ["And.left", propositions((a, b) => arrow(and(a, b), a))],
  ["And.right", propositions((a, b) => arrow(and(a, b), b))],
  ["Or.inl", propositions((a, b) => arrow(a, or(a, b)))],
  ["Or.inr", propositions((a, b) => arrow(b, or(a, b)))],
  [
    "Or.elim",
    propositions((a, b) =>
      bind("c", prop, (c) =>
        arrow(or(a, b), implies(arrow(a, c), arrow(b, c), c)),
      ),
    ),
  ],
  [
    "Iff.intro",
    propositions((a, b) => implies(arrow(a, b), arrow(b, a), iff(a, b))),
  ],
  ["Iff.mp", propositions((a, b) => arrow(iff(a, b), arrow(a, b)))],
  ["Iff.mpr", propositions((a, b) => arrow(iff(a, b), arrow(b, a)))],
  ["Iff.symm", propositions((a, b) => arrow(iff(a, b), iff(b, a)))],
  ["Iff.rfl", bind("a", prop, (a) => iff(a, a))],
  ["absurd", propositions((a, b) => implies(a, arrow(a, falseType), b))],
]);

// The level on a polymorphic constant specializes its kernel signature.
function polymorphic(name: string, level: number): Expr | undefined {
  const poly = (build: (a: Expr) => Expr) => bind("α", sort(level), build);
  const eq = (a: Expr, x: Expr, y: Expr) => call("Eq", [x, y], [a], level);
  const endpoints = (build: (a: Expr, x: Expr, y: Expr) => Expr) =>
    poly((a) => bind("a", a, (x) => bind("b", a, (y) => build(a, x, y))));
  const exists = (a: Expr, p: Expr) => call("Exists", [p], [a], level);
  switch (name) {
    case "id":
      return poly((a) => arrow(a, a));
    case "False.elim":
      return bind("C", sort(level), (c) => arrow(falseType, c));
    case "Eq":
      return poly((a) => implies(a, a, prop));
    case "Eq.refl":
      return poly((a) => bind("a", a, (x) => eq(a, x, x), false));
    case "rfl":
      return poly((a) => bind("a", a, (x) => eq(a, x, x)));
    case "Eq.symm":
      return endpoints((a, x, y) => arrow(eq(a, x, y), eq(a, y, x)));
    case "Eq.trans":
      return endpoints((a, x, y) =>
        bind("c", a, (z) => implies(eq(a, x, y), eq(a, y, z), eq(a, x, z))),
      );
    case "Eq.subst":
      return poly((a) =>
        bind("motive", arrow(a, prop), (p) =>
          bind("a", a, (x) =>
            bind("b", a, (y) => implies(eq(a, x, y), app(p, x), app(p, y))),
          ),
        ),
      );
    case "congrArg":
      return poly((a) =>
        bind("β", sort(level), (b) =>
          bind("a", a, (x) =>
            bind("b", a, (y) =>
              bind(
                "f",
                arrow(a, b),
                (f) => arrow(eq(a, x, y), eq(b, app(f, x), app(f, y))),
                false,
              ),
            ),
          ),
        ),
      );
    case "Exists":
      return poly((a) => arrow(arrow(a, prop), prop));
    case "Exists.intro":
      return poly((a) =>
        bind("p", arrow(a, prop), (p) =>
          bind("w", a, (x) => arrow(app(p, x), exists(a, p)), false),
        ),
      );
    case "Exists.elim":
      return poly((a) =>
        bind("p", arrow(a, prop), (p) =>
          bind("b", prop, (b) =>
            implies(
              exists(a, p),
              bind("w", a, (x) => arrow(app(p, x), b), false),
              b,
            ),
          ),
        ),
      );
    case "Nat.rec":
      return bind("motive", arrow(nat, sort(level)), (m) =>
        implies(
          app(m, lit(0n)),
          bind(
            "n",
            nat,
            (n) => arrow(app(m, n), app(m, call("Nat.succ", [n]))),
            false,
          ),
          bind("n", nat, (n) => app(m, n), false),
        ),
      );
    case "cond":
      return poly((a) => arrow(bool, implies(a, a, a)));
    default:
      return undefined;
  }
}

export function builtin(name: string, level = 1): Declaration | undefined {
  const signature = base.get(name) ?? polymorphic(name, level);
  if (!signature) return;
  const decl: Declaration = { type: signature, kind: "builtin" };
  if (name === "Not")
    decl.value = lam(notArg, arrow(notArg.variable, falseType));
  if (name === "Nat.lt") decl.value = lessThan;
  if (name === "Nat.zero") decl.value = lit(0n);
  if (name === "id") {
    const a = local("α", sort(level), true),
      x = local("x", a.variable);
    decl.value = lam(a, lam(x, x.variable));
  }
  return decl;
}
