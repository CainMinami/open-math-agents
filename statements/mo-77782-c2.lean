-- corrects: mo-77782
import Mathlib

/-!
Name/theory for finite-dimensional algebras with a mixed heredity / square-zero stratification,
https://mathoverflow.net/questions/77782
Credit: @pankajarm
This is a partial answer to the "examples beyond the quasi-hereditary case" part: it proves that the dual numbers
k[ε]/(ε²) over any field k are not quasi-hereditary, i.e. admit no chain A = I₀ > I₁ > ⋯ > Iₙ = 0 of two-sided ideals
whose every layer Iᵢ/Iᵢ₊₁ is a heredity ideal of A/Iᵢ₊₁ (Cline–Parshall–Scott, as in the parent file). The chain
A > (ε) > 0 has the mixed form of the question (this is not part of `main`). The question of a name or general theory
is not covered.
-/

namespace OMA.S_mo_77782_c2

/-- Heredity ideal in the sense of Cline–Parshall–Scott. -/
def Heredity {R : Type} [Ring R] (J : Ideal R) : Prop :=
  J.IsTwoSided ∧ J * J = J ∧ Module.Projective R J ∧
    J * Ring.jacobson R * J = ⊥

/-- `A` is quasi-hereditary: a strict chain of two-sided ideals from `⊤` to `⊥` with every layer a heredity ideal. -/
def IsQuasiHereditary (A : Type) [Ring A] : Prop :=
  ∃ (n : ℕ) (I : ℕ → Ideal A) (twoSided : ∀ i, (I i).IsTwoSided),
    I 0 = ⊤ ∧ I n = ⊥ ∧ ∀ i < n, I (i + 1) < I i ∧
      (letI := twoSided (i + 1); Heredity ((I i).map (Ideal.Quotient.mk (I (i + 1)))))

theorem main : ∀ (k : Type) [Field k], ¬ IsQuasiHereditary (DualNumber k) := by sorry

end OMA.S_mo_77782_c2
