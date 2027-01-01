-- corrects: mo-360355
import Mathlib

/-!
Critical points of polarized endomorphisms of algebraic varieties, https://mathoverflow.net/questions/360355
Credit: @pankajarm
Background result for X = CPⁿ, the whole space. An endomorphism f of CPⁿ of degree d ≥ 2, n ≥ 1, is given by a lift F:
n+1 homogeneous polynomials of degree d with no common zero except 0. The tangent space of CPⁿ at [v] is ℂ^(n+1)/ℂv, and
the derivative of f at [v] is induced by DF(v); so [v] is critical iff DF(v) sends some w outside ℂv into ℂF(v).
Proved: the critical set is the zero set of one homogeneous polynomial of degree (n+1)(d-1), the degree named in the
question, and it meets every projective line of CPⁿ; in particular it is not empty. So for X = CPⁿ the answer to question 3
(can f : X → X be a local biholomorphism) is no.
Questions 1 and 2, and question 3 for proper subvarieties X (where invariant elliptic curves exist, by Kaufmann's comment),
are not settled here.
-/

namespace OMA.S_mo_360355_c2

/-- The value at `v` of the lift `F`. -/
noncomputable def lift {n : ℕ} (F : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ) (v : Fin (n + 1) → ℂ) :
    Fin (n + 1) → ℂ := fun i => MvPolynomial.eval v (F i)

/-- The derivative `DF(v)` of the lift, applied to `w`. -/
noncomputable def dlift {n : ℕ} (F : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ) (v w : Fin (n + 1) → ℂ) :
    Fin (n + 1) → ℂ := fun i => ∑ j, MvPolynomial.eval v (MvPolynomial.pderiv j (F i)) * w j

/-- The derivative of `[v] ↦ [F v]` from `ℂ^(n+1)/ℂv` to `ℂ^(n+1)/ℂF(v)` is not injective. -/
def IsCritical {n : ℕ} (F : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ) (v : Fin (n + 1) → ℂ) : Prop :=
  ∃ w, w ∉ Submodule.span ℂ {v} ∧ dlift F v w ∈ Submodule.span ℂ {lift F v}

theorem main : ∀ (n d : ℕ), 1 ≤ n → 2 ≤ d → ∀ F : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ,
    (∀ i, (F i).IsHomogeneous d) → (∀ v, v ≠ 0 → lift F v ≠ 0) →
    (∃ J : MvPolynomial (Fin (n + 1)) ℂ, J.IsHomogeneous ((n + 1) * (d - 1)) ∧
      ∀ v, v ≠ 0 → (IsCritical F v ↔ MvPolynomial.eval v J = 0)) ∧
    (∀ a b : Fin (n + 1) → ℂ, LinearIndependent ℂ ![a, b] →
      ∃ v ∈ Submodule.span ℂ {a, b}, v ≠ 0 ∧ IsCritical F v) ∧
    (∃ v, v ≠ 0 ∧ IsCritical F v) := by sorry

end OMA.S_mo_360355_c2
