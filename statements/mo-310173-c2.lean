-- corrects: mo-310173
import Mathlib

/-!
Efficient Matrix Precomputation, https://mathoverflow.net/questions/310173
Credit: @pankajarm

This is a partial answer, in two parts.
(1) Positive part, for weights that are multiples `w • D` of one fixed diagonal matrix `D`: for
complex `A`, `B` such that `A + t₀ D B` is invertible for at least one `t₀`, one precomputation
gives invertible `P`, `Q` and upper triangular `S`, `T` with `A + w D B = P (S + w T) Q` for every
`w`, so each further system needs only a triangular solve and two matrix-vector products. This is
the idea of Federico Poloni's answer (there with unitary `P`, `Q`, which is not proved here).
(2) Negative part, for arbitrary diagonal weights: over any field and for every `n` there is one
fixed pair `A`, `B` of size `n² + n` such that every `n × n` matrix `M` is encoded by a diagonal
weight `w` with `det (A + w B) = det M`, and solving `(A + w B) z = (0, y)` is the same as solving
`M x = y`. So no precomputation on `A`, `B` can make these systems easier than solving arbitrary
unprepared `n × n` systems. Running times are not formalized, and the exact complexity for general
diagonal weights is not covered.
-/

namespace OMA.S_mo_310173_c2

open Matrix

/-- Index set of size `n² + n`. -/
abbrev Big (n : ℕ) : Type := (Fin n × Fin n) ⊕ Fin n

/-- The diagonal weight that carries the entries of `M` in its first `n²` places. -/
def weight {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) : Big n → K :=
  Sum.elim (fun p => M p.1 p.2) (0 : Fin n → K)

theorem main :
    (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ),
      (∃ t₀ : ℂ, IsUnit (A + diagonal (t₀ • d) * B)) →
      ∃ P Q S T : Matrix (Fin n) (Fin n) ℂ, IsUnit P ∧ IsUnit Q ∧
        S.IsUpperTriangular ∧ T.IsUpperTriangular ∧
        ∀ w : ℂ, A + diagonal (w • d) * B = P * (S + w • T) * Q) ∧
    (∀ (K : Type) [Field K] (n : ℕ), ∃ A B : Matrix (Big n) (Big n) K,
      ∀ M : Matrix (Fin n) (Fin n) K,
        (A + diagonal (weight M) * B).det = M.det ∧
        (∀ (z : Big n → K) (y : Fin n → K),
          (A + diagonal (weight M) * B) *ᵥ z = Sum.elim (0 : Fin n × Fin n → K) y → M *ᵥ (z ∘ Sum.inr) = y) ∧
        (∀ x y : Fin n → K, M *ᵥ x = y →
          ∃ z : Big n → K, z ∘ Sum.inr = x ∧
            (A + diagonal (weight M) * B) *ᵥ z = Sum.elim (0 : Fin n × Fin n → K) y)) := by sorry

end OMA.S_mo_310173_c2
