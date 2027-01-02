import OMAReductions.R_oeis_a358922_R1
import Mathlib

namespace OMA.R_oeis_a358922_R1_H1

open OMA.S_oeis_a358922

private theorem not_prime_of_dvd_two {c : ℕ} (h2 : 2 ∣ c) (hgt : 2 < c) : ¬ c.Prime := by
  intro hp
  have := hp.eq_one_or_self_of_dvd 2 h2
  omega

private theorem not_prime_of_dvd_three {c : ℕ} (h3 : 3 ∣ c) (hgt : 3 < c) : ¬ c.Prime := by
  intro hp
  have := hp.eq_one_or_self_of_dvd 3 h3
  omega

theorem solve : OMA.R_oeis_a358922_R1.H1 := by
  intro x hx4 hxEven hp q_prime r_prime s_prime hn1 hn2 hn3 hn4
  have hx2 : 16 ≤ x ^ 2 := by nlinarith
  have h2x : 2 ∣ x ^ 2 := by
    rcases hxEven with ⟨m, hm⟩
    exact ⟨2 * m ^ 2, by rw [hm]; ring⟩
  have hdiv2 : ∀ k : ℕ, k % 2 = 0 → 2 ∣ k := fun k hk => Nat.dvd_of_mod_eq_zero hk
  have hnext1 : IsNextPrime (3 * x ^ 2 - 11) (3 * x ^ 2 - 5) := by
    refine ⟨q_prime, by omega, fun c hc1 hc2 => ?_⟩
    have hc_cases : c = 3 * x ^ 2 - 10 ∨ c = 3 * x ^ 2 - 9 ∨ c = 3 * x ^ 2 - 8 ∨
        c = 3 * x ^ 2 - 7 ∨ c = 3 * x ^ 2 - 6 := by omega
    rcases hc_cases with rfl | rfl | rfl | rfl | rfl
    · exact not_prime_of_dvd_two (by rcases h2x with ⟨t, ht⟩; exact ⟨3 * t - 5, by omega⟩) (by omega)
    · exact not_prime_of_dvd_three ⟨x ^ 2 - 3, by omega⟩ (by omega)
    · exact not_prime_of_dvd_two (by rcases h2x with ⟨t, ht⟩; exact ⟨3 * t - 4, by omega⟩) (by omega)
    · exact hn1
    · exact not_prime_of_dvd_two (by rcases h2x with ⟨t, ht⟩; exact ⟨3 * t - 3, by omega⟩) (by omega)
  have hnext2 : IsNextPrime (3 * x ^ 2 - 5) (3 * x ^ 2 + 5) := by
    refine ⟨r_prime, by omega, fun c hc1 hc2 => ?_⟩
    have hc_cases : c = 3 * x ^ 2 - 4 ∨ c = 3 * x ^ 2 - 3 ∨ c = 3 * x ^ 2 - 2 ∨
        c = 3 * x ^ 2 - 1 ∨ c = 3 * x ^ 2 ∨ c = 3 * x ^ 2 + 1 ∨
        c = 3 * x ^ 2 + 2 ∨ c = 3 * x ^ 2 + 3 ∨ c = 3 * x ^ 2 + 4 := by omega
    rcases hc_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_prime_of_dvd_two (by rcases h2x with ⟨t, ht⟩; exact ⟨3 * t - 2, by omega⟩) (by omega)
    · exact not_prime_of_dvd_three ⟨x ^ 2 - 1, by omega⟩ (by omega)
    · exact not_prime_of_dvd_two (by rcases h2x with ⟨t, ht⟩; exact ⟨3 * t - 1, by omega⟩) (by omega)
    · exact hn2
    · exact not_prime_of_dvd_three ⟨x ^ 2, by omega⟩ (by omega)
    · exact hn3
    · exact not_prime_of_dvd_two (by rcases h2x with ⟨t, ht⟩; exact ⟨3 * t + 1, by omega⟩) (by omega)
    · exact not_prime_of_dvd_three ⟨x ^ 2 + 1, by omega⟩ (by omega)
    · exact not_prime_of_dvd_two (by rcases h2x with ⟨t, ht⟩; exact ⟨3 * t + 2, by omega⟩) (by omega)
  have hnext3 : IsNextPrime (3 * x ^ 2 + 5) (3 * x ^ 2 + 11) := by
    refine ⟨s_prime, by omega, fun c hc1 hc2 => ?_⟩
    have hc_cases : c = 3 * x ^ 2 + 6 ∨ c = 3 * x ^ 2 + 7 ∨ c = 3 * x ^ 2 + 8 ∨
        c = 3 * x ^ 2 + 9 ∨ c = 3 * x ^ 2 + 10 := by omega
    rcases hc_cases with rfl | rfl | rfl | rfl | rfl
    · exact not_prime_of_dvd_two (by rcases h2x with ⟨t, ht⟩; exact ⟨3 * t + 3, by omega⟩) (by omega)
    · exact hn4
    · exact not_prime_of_dvd_two (by rcases h2x with ⟨t, ht⟩; exact ⟨3 * t + 4, by omega⟩) (by omega)
    · exact not_prime_of_dvd_three ⟨x ^ 2 + 3, by omega⟩ (by omega)
    · exact not_prime_of_dvd_two (by rcases h2x with ⟨t, ht⟩; exact ⟨3 * t + 5, by omega⟩) (by omega)
  refine ⟨hp, 3 * x ^ 2 - 5, 3 * x ^ 2 + 5, 3 * x ^ 2 + 11, hnext1, hnext2, hnext3, 6 * x, ?_⟩
  have hle : (3 * x ^ 2 - 11) * (3 * x ^ 2 + 5) ≤ (3 * x ^ 2 - 5) * (3 * x ^ 2 + 11) := by
    zify [show 11 ≤ 3 * x ^ 2 by omega, show 5 ≤ 3 * x ^ 2 by omega]
    nlinarith
  zify [hle, show 11 ≤ 3 * x ^ 2 by omega, show 5 ≤ 3 * x ^ 2 by omega]
  ring

end OMA.R_oeis_a358922_R1_H1

theorem OMA.solution : OMA.R_oeis_a358922_R1.H1 :=
  OMA.R_oeis_a358922_R1_H1.solve
