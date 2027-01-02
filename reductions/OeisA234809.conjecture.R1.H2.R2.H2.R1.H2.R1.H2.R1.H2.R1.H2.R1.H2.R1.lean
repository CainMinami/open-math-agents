import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split of H2 of OeisA234809.conjecture.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 950 with explicit witnesses. -/

namespace OMA.R_OeisA234809_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1


private theorem block_801 (m : ℕ) (hlo : 801 ≤ m) (hhi : m ≤ 825) (h0 : (4 * m - 1).Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < max 4001 (m ^ 2 / 2) := by
  interval_cases m
  · exact ⟨5, 1597, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨5, 1621, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨3, 1627, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨17, 1619, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨13, 1637, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩

private theorem block_826 (m : ℕ) (hlo : 826 ≤ m) (hhi : m ≤ 850) (h0 : (4 * m - 1).Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < max 4001 (m ^ 2 / 2) := by
  interval_cases m
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨17, 1637, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨3, 1657, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5, 1657, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨3, 1663, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨3, 1669, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨5, 1669, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨11, 1669, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨17, 1669, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨3, 1693, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)

private theorem block_851 (m : ℕ) (hlo : 851 ≤ m) (hhi : m ≤ 875) (h0 : (4 * m - 1).Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < max 4001 (m ^ 2 / 2) := by
  interval_cases m
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨5, 1699, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨11, 1721, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact ⟨11, 1723, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨5, 1741, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨3, 1747, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩

private theorem block_876 (m : ℕ) (hlo : 876 ≤ m) (hhi : m ≤ 900) (h0 : (4 * m - 1).Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < max 4001 (m ^ 2 / 2) := by
  interval_cases m
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨3, 1753, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨5, 1759, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨11, 1759, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨41, 1733, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨3, 1777, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨3, 1783, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨3, 1789, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)

private theorem block_901 (m : ℕ) (hlo : 901 ≤ m) (hhi : m ≤ 925) (h0 : (4 * m - 1).Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < max 4001 (m ^ 2 / 2) := by
  interval_cases m
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨3, 1801, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨11, 1801, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨5, 1811, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨11, 1811, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨7, 1823, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨5, 1831, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨23, 1823, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)

private theorem block_926 (m : ℕ) (hlo : 926 ≤ m) (hhi : m ≤ 950) (h0 : (4 * m - 1).Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < max 4001 (m ^ 2 / 2) := by
  interval_cases m
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨13, 1847, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨3, 1861, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨3, 1867, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨5, 1879, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact ⟨11, 1879, (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp), (by first | norm_num | decide +kernel | simp)⟩
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)
  · exact absurd h0 (by first | norm_num | decide +kernel)

def H1 : Prop := ∀ m : ℕ, 800 < m → m ≤ 950 → (4 * m - 1).Prime → ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < max 4001 (m ^ 2 / 2)

def H2 : Prop := ∀ m : ℕ, 950 < m → (4 * m - 1).Prime → ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < max 4001 (m ^ 2 / 2)

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  rcases Nat.lt_or_ge m 826 with g825 | g825
  · exact block_801 m (by omega) (by omega) h0
  rcases Nat.lt_or_ge m 851 with g850 | g850
  · exact block_826 m (by omega) (by omega) h0
  rcases Nat.lt_or_ge m 876 with g875 | g875
  · exact block_851 m (by omega) (by omega) h0
  rcases Nat.lt_or_ge m 901 with g900 | g900
  · exact block_876 m (by omega) (by omega) h0
  rcases Nat.lt_or_ge m 926 with g925 | g925
  · exact block_901 m (by omega) (by omega) h0
  exact block_926 m (by omega) (by omega) h0

theorem main : H1 → H2 → OMA.R_OeisA234809_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo h0
  by_cases hle : m ≤ 950
  · exact h1 m (by omega) hle h0
  · exact h2 m (by omega) h0

end OMA.R_OeisA234809_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
