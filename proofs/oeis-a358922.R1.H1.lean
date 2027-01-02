import OMAReductions.R_oeis_a358922_R1
import Mathlib

open OMA.S_oeis_a358922

theorem OMA.solution : OMA.R_oeis_a358922_R1.H1 := by
  unfold OMA.R_oeis_a358922_R1.H1
  intro x hx he hp1 hp2 hp3 hp4 hc1 hc2 hc3 hc4
  have hbound : 48 ≤ 3 * x ^ 2 := by nlinarith
  obtain ⟨k, hk⟩ := he
  have hmul : 3 * x ^ 2 = 6 * (2 * k ^ 2) := by rw [hk]; ring
  have hres : ∀ n : ℕ, 3 < n → n.Prime → n % 6 = 1 ∨ n % 6 = 5 := by
    intro n hn hp
    have h2 : ¬ 2 ∣ n := by
      intro hd
      have := hp.eq_one_or_self_of_dvd 2 hd
      omega
    have h3 : ¬ 3 ∣ n := by
      intro hd
      have := hp.eq_one_or_self_of_dvd 3 hd
      omega
    omega
  unfold a358922Set
  simp only [Set.mem_setOf_eq]
  refine ⟨hp1, 3 * x ^ 2 - 5, 3 * x ^ 2 + 5, 3 * x ^ 2 + 11, ?_, ?_, ?_, ?_⟩
  · unfold IsNextPrime
    refine ⟨hp2, by omega, ?_⟩
    intro c hlo hhi hpc
    have hr := hres c (by omega) hpc
    have heq : c = 3 * x ^ 2 - 7 := by omega
    exact hc1 (heq ▸ hpc)
  · unfold IsNextPrime
    refine ⟨hp3, by omega, ?_⟩
    intro c hlo hhi hpc
    have hr := hres c (by omega) hpc
    have heq : c = 3 * x ^ 2 - 1 ∨ c = 3 * x ^ 2 + 1 := by omega
    rcases heq with heq | heq
    · exact hc2 (heq ▸ hpc)
    · exact hc3 (heq ▸ hpc)
  · unfold IsNextPrime
    refine ⟨hp4, by omega, ?_⟩
    intro c hlo hhi hpc
    have hr := hres c (by omega) hpc
    have heq : c = 3 * x ^ 2 + 7 := by omega
    exact hc4 (heq ▸ hpc)
  · refine ⟨6 * x, ?_⟩
    have h11 : 11 ≤ 3 * x ^ 2 := by omega
    have h5 : 5 ≤ 3 * x ^ 2 := by omega
    have hid : (3 * x ^ 2 - 5) * (3 * x ^ 2 + 11) =
        6 * x * (6 * x) + (3 * x ^ 2 - 11) * (3 * x ^ 2 + 5) := by
      zify [h11, h5]
      ring
    rw [hid, Nat.add_sub_cancel]