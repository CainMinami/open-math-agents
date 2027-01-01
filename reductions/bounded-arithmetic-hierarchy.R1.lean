import OMAStatements.S_bounded_arithmetic_hierarchy
import Mathlib

/-!
# Hierarchy monotonicity, sentence invariance, and standard-model soundness for `bounded-arithmetic-hierarchy`

Reduction `bounded-arithmetic-hierarchy.R1` of `OMA.S_bounded_arithmetic_hierarchy.main`.
- `H1`: monotonicity of `BA.theory` in the induction level `r`, valuation invariance of closed
  sentences (`p.scoped 0`), and existence of the standard model on `ℕ` satisfying `BA.basic` and
  all levels `BA.theory r`.
- `H2`: the open Buss bounded-arithmetic hierarchy separation formulated directly via an explicit
  countermodel `(A, M)` of `T_2^j` falsifying a `T_2^i`-theorem `p` at every variable assignment.

Both `main : H1 → H2 → target` and `necessary : H1 → target → H2` are proved.
-/

namespace OMA.R_bounded_arithmetic_hierarchy_R1

open OMA.S_bounded_arithmetic_hierarchy

/-- Monotonicity of `BA.theory`, closed-sentence valuation invariance, and standard-model soundness. -/
def H1 : Prop :=
  (∀ r₁ r₂ p, r₁ ≤ r₂ → BA.theory r₁ p → BA.theory r₂ p) ∧
  (∀ (A : Type) (M : BA.Model A) (p : BA.Fml), p.scoped 0 →
    ∀ v₁ v₂ : ℕ → A, BA.holds M p v₁ ↔ BA.holds M p v₂) ∧
  (∃ M : BA.Model ℕ, BA.basic M ∧ ∀ r p, BA.theory r p → ∀ v : ℕ → ℕ, BA.holds M p v)

/-- Open separation of Buss's bounded arithmetic hierarchy via an explicit countermodel of `T_2^j`. -/
def H2 : Prop :=
  ∃ (i j : ℕ) (p : BA.Fml),
    1 ≤ j ∧ j < i ∧ p.scoped 0 ∧ BA.theory i p ∧
    ∃ (A : Type) (M : BA.Model A), BA.basic M ∧
      (∀ f, BA.Class j true f → ∀ v : ℕ → A, BA.holds M f (BA.push M.zero v) →
        (∀ x, BA.holds M f (BA.push x v) → BA.holds M f (BA.push (M.add x M.one) v)) →
        ∀ x, BA.holds M f (BA.push x v)) ∧
      ∀ v : ℕ → A, ¬ BA.holds M p v

theorem main : H1 → H2 → type_of% @OMA.S_bounded_arithmetic_hierarchy.main := by
  intro _h1 h2
  obtain ⟨i, j, p, hj, hji, hsc, hti, A, M, hbasic, hind, hfalse⟩ := h2
  refine ⟨i, j, p, hj, hji, hsc, hti, ?_⟩
  intro htj
  exact hfalse (fun _ => M.zero) (htj A M hbasic hind (fun _ => M.zero))

theorem necessary (h1 : H1) (h : type_of% @OMA.S_bounded_arithmetic_hierarchy.main) : H2 := by
  obtain ⟨i, j, p, hj, hji, hsc, hti, hntj⟩ := h
  refine ⟨i, j, p, hj, hji, hsc, hti, ?_⟩
  unfold BA.theory at hntj
  push Not at hntj
  obtain ⟨A, M, hbasic, hind, v₀, hnot⟩ := hntj
  refine ⟨A, M, hbasic, hind, fun v hv => hnot ((h1.2.1 A M p hsc v v₀).mp hv)⟩

end OMA.R_bounded_arithmetic_hierarchy_R1
