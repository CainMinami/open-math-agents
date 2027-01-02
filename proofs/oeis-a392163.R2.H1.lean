import OMAReductions.R_oeis_a392163_R2
import Mathlib

/-!
The divisibility by a power of the factorial bounds every prime factor.
The reverse divisibility checks only the primes in that bounded range.
-/

open OMA.S_oeis_a392163

namespace ProductTable

lemma check (N m k b : ℕ)
    (hf : N ∣ b.factorial ^ 12)
    (hp : ∀ p : Fin (b + 1), p.val.Prime → p.val ∣ N)
    (hk : 2 ≤ k)
    (hc : ∀ i : Fin k, 1 < m+i.val ∧ ¬ (m+i.val).Prime)
    (he : N = ∏ i ∈ Finset.range k, (m + i)) :
    IsPrimeComplete N ∧ IsConsecutiveCompositeProduct N := by
  refine ⟨?_, m, k, hk, fun i hi => hc ⟨i,hi⟩, he⟩
  intro p q h₁ h₂ hd hle
  have hq := h₂.dvd_of_dvd_pow (dvd_trans hd hf)
  have hqb := (h₂.dvd_factorial).mp hq
  exact hp ⟨p,by omega⟩ h₁

end ProductTable

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a392163_R2.H1 := by
  intro N h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ProductTable.check 72 8 2 3 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 90 9 2 5 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 210 14 2 7 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 240 15 2 5 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 420 20 2 7 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 600 24 2 5 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 720 8 3 5 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 1260 35 2 7 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 3360 14 3 7 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 6480 80 2 5 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 9240 20 3 11 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 15750 125 2 7 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 50400 224 2 7 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 117600 48 3 7 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 147840 384 2 11 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 166320 54 3 11 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 194040 440 2 11 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 291060 539 2 11 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 510510 714 2 17 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 970200 98 3 11 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 2942940 1715 2 13 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 4324320 2079 2 13 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 5762400 2400 2 7 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 9147600 3024 2 11 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 17297280 63 4 13 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 19136250 4374 2 7 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 43243200 350 3 13 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 85765680 440 3 17 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 96049800 9800 2 11 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 153153000 12375 2 17 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 15178363200 123200 2 13 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 37822664880 194480 2 17 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
  · exact ProductTable.check 401392571580 633555 2 19 (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num) (by decide)
