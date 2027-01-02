import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2
import Mathlib

-- Credit: @swaymun

open Finset

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2.H1 := by
  intro n hn hodd h105
  have h2n := (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).1 hn
  have sq : ∀ p, p.Prime → p % 4 = 3 → p ∣ n → p ^ 2 ∣ n := by
    rintro p hp h4 ⟨m, hm⟩
    by_contra h
    have hc : p.Coprime m := hp.coprime_iff_not_dvd.2 fun ⟨k, hk⟩ => h ⟨k, by rw [hm, hk]; ring⟩
    rw [hm, hc.sum_divisors_mul, hp.divisors, sum_pair hp.one_lt.ne, ← hm] at h2n
    have : 4 ∣ 2 * n := h2n ▸ Dvd.dvd.mul_right (by omega) _
    have := Nat.odd_iff.1 hodd
    omega
  obtain ⟨k, rfl⟩ : 2205 ∣ n := Nat.lcm_dvd (Nat.lcm_dvd
    (sq 3 Nat.prime_three rfl ((by decide : 3 ∣ 105).trans h105))
    (sq 7 (by norm_num) rfl ((by decide : 7 ∣ 105).trans h105))) h105
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn.2
  have := sum_le_sum_of_subset (f := id)
    (show (Nat.divisors 2205).image (· * k) ⊆ (2205 * k).divisors from image_subset_iff.2 fun d hd =>
      Nat.mem_divisors.2 ⟨mul_dvd_mul_right (Nat.dvd_of_mem_divisors hd) _, hn.2.ne'⟩)
  rw [sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hk h] at this
  simp only [id, ← sum_mul, h2n, show ∑ d ∈ Nat.divisors 2205, d = 4446 by decide +kernel] at this
  omega
