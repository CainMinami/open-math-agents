import OMAReductions.R_oeis_a387959_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H4 of oeis-a387959.R1.H2.R1.H2.R1 at d = 56 with explicit witnesses. -/

namespace OMA.R_oeis_a387959_R1_H2_R1_H2_R1_H4_R1

open OMA.S_oeis_a387959 OMA.R_oeis_a387959_R1

private theorem block_7 (d : ℕ) (hlo : 7 ≤ d) (hhi : d ≤ 31) :
    (Even d ∨ d.Prime) → ¬ (2*d-1).Prime → ¬ (2*d+3).Prime → ¬ (4*d-1).Prime → ∃ x y : ℕ, 0 < x ∧ x + 2 ≤ y ∧ y + x + 1 < 4*d ∧ d ∣ x*y ∧ (y-x+1).Prime ∧ (y+x+1).Prime := by
  interval_cases d
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨5, 23, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)

private theorem block_32 (d : ℕ) (hlo : 32 ≤ d) (hhi : d ≤ 56) :
    (Even d ∨ d.Prime) → ¬ (2*d-1).Prime → ¬ (2*d+3).Prime → ¬ (4*d-1).Prime → ∃ x y : ℕ, 0 < x ∧ x + 2 ≤ y ∧ y + x + 1 < 4*d ∧ d ∣ x*y ∧ (y-x+1).Prime ∧ (y+x+1).Prime := by
  interval_cases d
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨2, 44, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact ⟨4, 92, (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done)), (by first | (norm_num; done) | decide +kernel | (simp; done))⟩
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h2 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h1 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0 h1 h2 h3; exact absurd h3 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ d : ℕ, 6 < d → d ≤ 56 → (Even d ∨ d.Prime) → ¬ (2*d-1).Prime → ¬ (2*d+3).Prime → ¬ (4*d-1).Prime → ∃ x y : ℕ, 0 < x ∧ x + 2 ≤ y ∧ y + x + 1 < 4*d ∧ d ∣ x*y ∧ (y-x+1).Prime ∧ (y+x+1).Prime

def H2 : Prop := ∀ d : ℕ, 56 < d → (Even d ∨ d.Prime) → ¬ (2*d-1).Prime → ¬ (2*d+3).Prime → ¬ (4*d-1).Prime → ∃ x y : ℕ, 0 < x ∧ x + 2 ≤ y ∧ y + x + 1 < 4*d ∧ d ∣ x*y ∧ (y-x+1).Prime ∧ (y+x+1).Prime

theorem H1_holds : H1 := by
  intro d hlo hhi h0 h1 h2 h3
  rcases Nat.lt_or_ge d 32 with g31 | g31
  · exact block_7 d (by omega) (by omega) h0 h1 h2 h3
  exact block_32 d (by omega) (by omega) h0 h1 h2 h3

theorem main : H1 → H2 → OMA.R_oeis_a387959_R1_H2_R1_H2_R1.H4 := by
  intro hA hB d hlo h0 h1 h2 h3
  by_cases hle : d ≤ 56
  · exact hA d (by omega) hle h0 h1 h2 h3
  · exact hB d (by omega) h0 h1 h2 h3

end OMA.R_oeis_a387959_R1_H2_R1_H2_R1_H4_R1
