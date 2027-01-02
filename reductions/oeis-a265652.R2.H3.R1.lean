import OMAReductions.R_oeis_a265652_R2
import Mathlib

/-! Threshold split of H3 of oeis-a265652.R2 at r = 65545 with explicit witnesses. -/

namespace OMA.R_oeis_a265652_R2_H3_R1

open OMA.S_oeis_a265652 ArithmeticFunction Finset

private theorem block_65496 (r : ℕ) (hlo : 65496 ≤ r) (hhi : r ≤ 65520) :
    r % 26 = 11 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 7 < p ∧ 7 < q ∧ p ≠ q ∧ 32*p + 13*q = r := by
  interval_cases r
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨43, 4933, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_65521 (r : ℕ) (hlo : 65521 ≤ r) (hhi : r ≤ 65545) :
    r % 26 = 11 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 7 < p ∧ 7 < q ∧ p ≠ q ∧ 32*p + 13*q = r := by
  interval_cases r
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨17, 4999, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ r : ℕ, 65495 < r → r ≤ 65545 → r % 26 = 11 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 7 < p ∧ 7 < q ∧ p ≠ q ∧ 32*p + 13*q = r

def H2 : Prop := ∀ r : ℕ, 65545 < r → r % 26 = 11 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 7 < p ∧ 7 < q ∧ p ≠ q ∧ 32*p + 13*q = r

theorem H1_holds : H1 := by
  intro r hlo hhi h0
  rcases Nat.lt_or_ge r 65521 with g65520 | g65520
  · exact block_65496 r (by omega) (by omega) h0
  exact block_65521 r (by omega) (by omega) h0

theorem main : H1 → H2 → OMA.R_oeis_a265652_R2.H3 := by
  intro hA hB r hlo h0
  by_cases hle : r ≤ 65545
  · exact hA r (by omega) hle h0
  · exact hB r (by omega) h0

end OMA.R_oeis_a265652_R2_H3_R1
