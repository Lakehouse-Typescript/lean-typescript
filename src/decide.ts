import {
  app,
  arrow,
  bool,
  call,
  constant,
  lam,
  local,
  nat,
  occurs,
  type Context,
  type Expr,
} from "./expr.js";
import { shape, type Kernel } from "./kernel.js";

interface Decision {
  yes: boolean;
  /** Evidence for the proposition, or a function from it to False. */
  proof: Expr;
}

const yes = (proof: Expr): Decision => ({ yes: true, proof });
const no = (proof: Expr): Decision => ({ yes: false, proof });
const refl = (type: Expr, x: Expr, level = 1) =>
  call("Eq.refl", [x], [type], level);
function lambda(domain: Expr, body: (x: Expr) => Expr) {
  const h = local("h", domain);
  return lam(h, body(h.variable));
}

export function decide(
  k: Kernel,
  ctx: Context,
  target: Expr,
): Decision | undefined {
  const t = k.whnf(target);
  if (t.kind === "pi" && !occurs(t.body, t.local.variable)) {
    const a = t.local.type,
      b = t.body;
    const q = decide(k, ctx, b);
    if (q?.yes) return yes(lambda(a, () => q.proof));
    const p = decide(k, ctx, a);
    if (p && !p.yes)
      return yes(
        lambda(a, (h) => call("False.elim", [app(p.proof, h)], [b], 0)),
      );
    if (p && q) return no(lambda(t, (f) => app(q.proof, app(f, p.proof))));
    return;
  }
  const { name, args, level } = shape(k, target);
  const [a, b, c] = args;
  switch (name) {
    case "True":
      return yes(constant("True.intro"));
    case "False":
      return no(lambda(target, (h) => h));
    case "Eq": {
      if (k.equal(b, c, ctx)) return yes(refl(a, b, level));
      if (
        k.equal(a, nat) &&
        k.whnf(b).kind === "nat" &&
        k.whnf(c).kind === "nat"
      )
        return no(
          call(
            "Nat.ne_of_beq_eq_false",
            [refl(bool, constant("false"))],
            [b, c],
          ),
        );
      if (k.equal(a, bool)) {
        const x = shape(k, b).name,
          y = shape(k, c).name;
        const contradiction = constant("Bool.false_ne_true");
        if (x === "false" && y === "true") return no(contradiction);
        if (x === "true" && y === "false")
          return no(
            lambda(target, (h) =>
              app(contradiction, call("Eq.symm", [h], args)),
            ),
          );
      }
      return;
    }
    case "Nat.le": {
      const test = shape(k, call("Nat.ble", args)).name;
      if (test === "true")
        return yes(
          call("Nat.le_of_ble_eq_true", [refl(bool, constant("true"))], args),
        );
      if (test === "false")
        return no(
          call(
            "Nat.not_le_of_not_ble_eq_true",
            [constant("Bool.false_ne_true")],
            args,
          ),
        );
      if (k.equal(a, b)) return yes(call("Nat.le.refl", [], [a]));
      return;
    }
    case "And":
    case "Iff": {
      const iff = name === "Iff";
      const p = decide(k, ctx, iff ? arrow(a, b) : a);
      const q = decide(k, ctx, iff ? arrow(b, a) : b);
      if (p?.yes && q?.yes)
        return yes(call(name + ".intro", [p.proof, q.proof], args));
      if (p && !p.yes)
        return no(
          lambda(target, (h) =>
            app(p.proof, call(iff ? "Iff.mp" : "And.left", [h], args)),
          ),
        );
      if (q && !q.yes)
        return no(
          lambda(target, (h) =>
            app(q.proof, call(iff ? "Iff.mpr" : "And.right", [h], args)),
          ),
        );
      return;
    }
    case "Or": {
      const p = decide(k, ctx, a);
      if (p?.yes) return yes(call("Or.inl", [p.proof], args));
      const q = decide(k, ctx, b);
      if (q?.yes) return yes(call("Or.inr", [q.proof], args));
      if (p && q)
        return no(
          lambda(target, (h) =>
            call("Or.elim", [h, p.proof, q.proof], [a, b, constant("False")]),
          ),
        );
      return;
    }
    default:
      return;
  }
}
