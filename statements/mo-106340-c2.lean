-- corrects: mo-106340
import Mathlib

/-!
Finding lattice vector with entries of low height, https://mathoverflow.net/questions/106340
Credit: @pankajarm
Partial answer: the exhaustive search is finite and correct. For every height bound H only
finitely many vectors of ℚ^n have height at most H, and every lattice `L = B ℤ^(r+1)` with
injective basis matrix `B` has a nonzero vector of minimum height, of height at most that of
the first basis vector. So searching the finite set of vectors of height at most
ht(B e_0) finds a simplest vector. No efficient (polynomial time) algorithm is covered.
-/

namespace OMA.S_mo_106340_c2

open Matrix

/-- `ht(v) = Σ max(|p_i|, q_i)` for `v_i = p_i / q_i` in lowest terms. -/
def height {n : ℕ} (v : Fin n → ℚ) : ℕ :=
  ∑ i, max (v i).num.natAbs (v i).den

def inLattice {n r : ℕ} (B : Matrix (Fin n) (Fin r) ℚ) (v : Fin n → ℚ) : Prop :=
  ∃ z : Fin r → ℤ, B *ᵥ (fun i => (z i : ℚ)) = v

theorem main : ∀ (n r : ℕ) (B : Matrix (Fin n) (Fin (r + 1)) ℚ), Function.Injective B.mulVec →
    (∀ H : ℕ, Set.Finite {v : Fin n → ℚ | height v ≤ H}) ∧
    ∃ v : Fin n → ℚ, v ≠ 0 ∧ inLattice B v ∧ height v ≤ height (B *ᵥ Pi.single 0 1) ∧
      ∀ w : Fin n → ℚ, w ≠ 0 → inLattice B w → height v ≤ height w := by
  sorry

end OMA.S_mo_106340_c2
