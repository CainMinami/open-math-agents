-- corrects: mo-92455
import Mathlib

/-!
Cartesian and strictly associative Path Object, https://mathoverflow.net/questions/92455
Credit: @pankajarm
Partial answer, for the representable candidates `P = Map(K, -)` with two marked points `a b : K` as the endpoints
(each such `P` is cartesian; the standard path object is `K = [0,1]`, `a = 0`, `b = 1`). `Concat K a b` is a
concatenation of paths `p, q` with `p b = q a`, starting at `p a`, ending at `q b`, and natural in the space `X`.
`main` proves: (1) if `K` is connected, T1 and `a ≠ b`, then no such concatenation is strictly associative for all
spaces `X`; in particular this holds for `K = [0,1]`, for every natural reparametrised concatenation. (2) Connectedness
is needed: for the two-point discrete space (Qiaochu Yuan's comment, which is not a path object) a strictly associative
one exists. Cartesian functors that are not of the form `Map(K, -)`, and concatenations that are not natural in `X`,
are left open here.
-/

namespace OMA.S_mo_92455_c2

/-- A concatenation on the functor `Map(K, -)` with endpoints `a`, `b`, natural in the space. -/
structure Concat (K : Type) [TopologicalSpace K] (a b : K) where
  op : ∀ (X : Type) [TopologicalSpace X] (p q : C(K, X)), p b = q a → C(K, X)
  left : ∀ (X : Type) [TopologicalSpace X] (p q : C(K, X)) (h : p b = q a), op X p q h a = p a
  right : ∀ (X : Type) [TopologicalSpace X] (p q : C(K, X)) (h : p b = q a), op X p q h b = q b
  natural : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (p q : C(K, X))
    (h : p b = q a), f.comp (op X p q h) = op Y (f.comp p) (f.comp q) (congrArg f h)

/-- Strict associativity: `(p * q) * r = p * (q * r)` for all composable triples in all spaces. -/
def Concat.Assoc {K : Type} [TopologicalSpace K] {a b : K} (c : Concat K a b) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (p q r : C(K, X)) (h : p b = q a) (h' : q b = r a),
    c.op X (c.op X p q h) r ((c.right X p q h).trans h') =
      c.op X p (c.op X q r h') (h.trans (c.left X q r h').symm)

theorem main :
    (∀ (K : Type) [TopologicalSpace K] [ConnectedSpace K] [T1Space K] (a b : K), a ≠ b →
      ∀ c : Concat K a b, ¬ c.Assoc) ∧
    (∀ c : Concat (Set.Icc (0 : ℝ) 1) 0 1, ¬ c.Assoc) ∧
    (∃ c : Concat Bool false true, c.Assoc) := by sorry

end OMA.S_mo_92455_c2
