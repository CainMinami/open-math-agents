-- corrects: mo-192291
import Mathlib

open Matrix
open scoped Kronecker

namespace OMA.S_mo_192291_c2

/-!
The upper bound takes O(nm) arithmetic operations on the two diagonals
and the weights. It can be intersected with Fiedler's interval.
For diagonal factors the products d are exactly the eigenvalues of K.
Fiedler's upper endpoint after multiplication by det W is the maximum
of ∏ (1 + dᵢ wₚ₍ᵢ₎) over pairings (pair largest with largest).
The maximum specifies the benchmark only, never the proposed algorithm.
-/

noncomputable def fiedlerUpper {ι : Type} [Fintype ι] [DecidableEq ι]
    (d w : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Equiv.Perm ι =>
    ∏ i, (1 + d i * w (p i))

theorem main : ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (w : Fin n × Fin m → ℝ),
    A.PosSemidef → B.PosSemidef → (∀ i, 0 < w i) →
    let d := fun i : Fin n × Fin m => A i.1 i.1 * B i.2 i.2
    let U := ∏ i, (1 + d i * w i)
    let D := ((A ⊗ₖ B) * diagonal w + 1).det
    D ≤ U ∧
      (A = diagonal A.diag → B = diagonal B.diag →
        D = U ∧ (∀ i j, d i < d j → w j < w i → U < fiedlerUpper d w)) := by sorry

end OMA.S_mo_192291_c2
