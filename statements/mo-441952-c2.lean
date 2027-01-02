-- corrects: mo-441952
import Mathlib

open Module Submodule
open scoped InnerProductSpace

namespace OMA.S_mo_441952_c2

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! Full orthogonalization in exact arithmetic. The state caches the last power
and the span of the images seen so far. Each step calls the oracle once.
The residual is the minimum-norm vector in b + span{Ab,...,A^k b}.
The target and the range restriction in the rate are for analysis only. -/

noncomputable def state {n : ℕ} (mv : Vec n → Vec n) (b : Vec n) :
    ℕ → Vec n × Submodule ℝ (Vec n)
  | 0 => (b, ⊥)
  | k + 1 =>
    let s := state mv b k
    let v := mv s.1
    (v, s.2 ⊔ ℝ ∙ v)

noncomputable def residual {n : ℕ} (mv : Vec n → Vec n) (b : Vec n) (k : ℕ) :=
  b - (state mv b k).2.starProjection b

/-! Try coordinate seeds if a generic start fails. For every seed outside
the range, compare against every Krylov correction at equal matvec budget
(including homogeneous CG iterates). No spectral data are needed to run it. -/

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.PosSemidef →
    let T := A.toEuclideanLin
    T.ker ≠ ⊥ →
    (∃ i : Fin n, EuclideanSpace.single i (1 : ℝ) ∉ T.range) ∧
    ∀ b : Vec n, b ∉ T.range →
      ∃ y : Vec n, y ≠ 0 ∧ T y = 0 ∧
        (∀ k : ℕ, residual T b k ≠ 0 ∧
          (∀ w ∈ (state T b k).2, ‖residual T b k - y‖ ≤ ‖b - w - y‖) ∧
          (finrank ℝ T.range ≤ k → residual T b k = y)) ∧
        (∀ t q : ℝ, 0 ≤ q → q < 1 →
          (∀ x ∈ T.range, ‖x - t • T x‖ ≤ q * ‖x‖) →
          ∀ k : ℕ, ‖residual T b k - y‖ ≤ q ^ k * ‖b - y‖) := by
  sorry

end OMA.S_mo_441952_c2
