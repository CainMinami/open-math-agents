import OMAReductions.R_OeisA219023_conjecture_1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- Check one positive summand using two Lucas primality certificates. -/

private theorem lowerPrime : Nat.Prime 196000014050119 := by
  apply lucas_primality _ 3
  · reduce_mod_char
  intro q hq hd
  change q ∣ 2 * 3 * 3 * 3 * 3 * 29 * 241 * 1151 * 150401 at hd
  simp only [hq.dvd_mul, or_assoc, or_self_left,
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 29 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 241 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 1151 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 150401 by norm_num)] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem upperPrime : Nat.Prime 196000041949883 := by
  apply lucas_primality _ 5
  · reduce_mod_char
  intro q hq hd
  change q ∣ 2 * 17 * 67 * 257 * 13327 * 25121 at hd
  simp only [hq.dvd_mul, or_assoc,
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 17 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 67 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 257 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 13327 by norm_num),
    Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 25121 by norm_num)] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem OMA.solution : OMA.R_OeisA219023_conjecture_1_R1_H2_R1.H1 := by
  intro n _ hn
  subst n
  unfold OeisA219023.a
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨50119, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), by norm_num⟩
  · rw [if_pos ⟨lowerPrime, upperPrime⟩]
    exact Nat.zero_lt_one
