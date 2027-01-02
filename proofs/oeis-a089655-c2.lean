import OMAStatements.S_oeis_a089655_c2

open OMA.S_oeis_a089655_c2 Finset

namespace Counterexample409

private def primes (k : ℕ) :=
  (range (2*k+2)).filter fun p => p.Prime ∧ p-1 ∣ 2*k

private theorem correction (k : ℕ) :
    ∃ z : ℤ, ((409 : ℚ)^(2*k)-1) * (bernoulli (2*k) +
      (if 409 ∈ primes k then 1/409 else 0)) = z := by
  let x : ℚ := 409^(2*k)-1
  let s := (primes k).erase 409
  have aux : ∀ p ∈ s, ∃ a : ℤ, x * (1/(p : ℚ)) = a := by
    intro p hp
    obtain ⟨hne, hmem⟩ := mem_erase.mp hp
    obtain ⟨_, hpr, d, hd⟩ := mem_filter.mp hmem
    have h409 : Nat.Prime 409 := by norm_num
    have hc : Nat.Coprime 409 p :=
      (Nat.coprime_primes h409 hpr).mpr (Ne.symm hne)
    have he : 409^(2*k) ≡ 1 [MOD p] := by
      rw [hd, pow_mul]
      simpa using (Nat.ModEq.pow_card_sub_one_eq_one hpr hc).pow d
    obtain ⟨a, ha⟩ := he.symm.dvd
    push_cast at ha
    have hx : x = (p : ℚ) * a := by unfold x; exact_mod_cast ha
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hpr.ne_zero
    exact ⟨a, by rw [hx]; field_simp⟩
  choose! a ha using aux
  have hs : x * (∑ p ∈ s, 1/(p : ℚ)) = ((∑ p ∈ s, a p : ℤ) : ℚ) := by
    rw [mul_sum, Int.cast_sum]
    exact sum_congr rfl ha
  obtain ⟨b, hb⟩ := Bernoulli.vonStaudt_clausen k
  change (b : ℚ) = bernoulli (2*k) + ∑ p ∈ primes k, 1/(p : ℚ) at hb
  have splitSum : (∑ p ∈ primes k, 1/(p : ℚ)) =
      (if 409 ∈ primes k then (1 : ℚ)/409 else 0) + ∑ p ∈ s, 1/(p : ℚ) := by
    by_cases h : 409 ∈ primes k
    · rw [if_pos h]
      simpa [s] using (add_sum_erase (primes k) (fun p => 1/(p : ℚ)) h).symm
    · simp [s, h]
  rw [splitSum] at hb
  refine ⟨((409 : ℤ)^(2*k)-1)*b - ∑ p ∈ s, a p, ?_⟩
  rw [Int.cast_sub, ← hs, Int.cast_mul, hb]
  push_cast
  unfold x
  ring

private theorem early (k : ℕ) (hk : k ≤ 200) : integralAt 409 1 k := by
  have h : 409 ∉ primes k := by
    intro hm
    have hr := mem_range.mp (mem_filter.mp hm).1
    omega
  simpa [integralAt, h] using correction k

private theorem late :
    ∃ b : ℤ, 409 * (((409 : ℚ)^408-1) * bernoulli 408) = 409 * (b : ℚ) + 1 := by
  have h : 409 ∈ primes 204 := by
    apply mem_filter.mpr
    exact ⟨by decide, by norm_num, by decide⟩
  obtain ⟨z, hz⟩ := correction 204
  rw [if_pos h] at hz
  change ((409 : ℚ)^408-1) * (bernoulli 408 + 1/409) = z at hz
  refine ⟨z - 409^407, ?_⟩
  rw [Int.cast_sub, Int.cast_pow, ← hz]
  rw [Int.cast_ofNat, show (409 : ℚ)^408 = 409^407 * 409 from pow_succ _ 407]
  generalize (409 : ℚ)^407 = u
  ring

end Counterexample409

open Counterexample409

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a089655_c2.main) := by
  intro hall
  obtain ⟨A, hA, hAll⟩ := hall 409 (by decide)
  have hpos : 0 < A - 1 := sub_pos.mpr hA.1.1
  let m : ℤ := ⌊1 / (A - 1)⌋
  have hm : (m : ℚ) * (A - 1) = 1 := by
    have lo := (le_div_iff₀ hpos).mp (show (m : ℚ) ≤ 1 / (A - 1) from Int.floor_le _)
    refine le_antisymm lo (le_of_not_gt fun h => ?_)
    have hi := (div_lt_iff₀ hpos).mp
      (show 1 / (A - 1) < (m : ℚ) + 1 from Int.lt_floor_add_one _)
    have hc : 2 - (m : ℚ) * (A - 1) ∈ candidates 409 := by
      refine ⟨by linarith, ?_⟩
      intro k hk hk'
      obtain ⟨a, ha⟩ := hA.1.2 k hk hk'
      obtain ⟨b, hb⟩ := early k hk'
      refine ⟨2*b - m*(a-b), ?_⟩
      push_cast
      rw [← ha, ← hb]
      ring
    linarith [hA.2 hc]
  obtain ⟨a, ha⟩ := hA.1.2 1 (by decide) (by decide)
  norm_num [bernoulli_two] at ha
  let d : ℤ := a - 27880
  have hd : (d : ℚ) = 27880 * (A - 1) := by
    unfold d
    push_cast
    linarith
  have dp : 0 < d := by exact_mod_cast (show (0 : ℚ) < d by rw [hd]; positivity)
  have md : m*d = 27880 := by
    have e : (m : ℚ)*d = 27880 := by rw [hd]; linarith
    exact_mod_cast e
  obtain ⟨b, hb⟩ := late
  obtain ⟨c, hc⟩ := hAll 204 (by decide)
  change A * ((409 : ℚ)^408 - 1) * bernoulli 408 = c at hc
  rw [mul_assoc] at hc
  have eq : (m : ℚ)+1 = 409 * (m*c - (m+1 : ℚ)*b) := by
    rw [← hc]
    have ma : (m : ℚ)*A = m+1 := by linarith
    rw [← mul_assoc, ma]
    generalize ((409 : ℚ)^408 - 1) * bernoulli 408 = t at hb ⊢
    linear_combination -((m : ℚ)+1) * hb
  have dv : (409 : ℤ) ∣ m+1 := ⟨m*c - (m+1)*b, by exact_mod_cast eq⟩
  have mp : 0 < m := pos_of_mul_pos_left (by rw [md]; decide : 0 < m*d) dp.le
  have ml : 408 ≤ m := by omega
  have dl : d ≤ 68 := by nlinarith
  have dd := dvd_mul_of_dvd_left dv d
  rw [add_mul, md, one_mul] at dd
  omega
