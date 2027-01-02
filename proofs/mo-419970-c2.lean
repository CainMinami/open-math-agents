import OMAStatements.S_mo_419970_c2
import Mathlib

open Polynomial

namespace W2e419970

theorem low (k q : ℕ) (hk : 2 ≤ k) (hq : q.Prime) (h : q ≡ 1 [MOD k]) :
    q = k * (q / k) + 1 ∧ 1 ≤ q / k := by
  have h1 : q % k = 1 := by
    rw [h]; exact Nat.mod_eq_of_lt (by omega)
  have h2 := Nat.div_add_mod q k
  rw [h1] at h2
  refine ⟨h2.symm, ?_⟩
  rcases Nat.eq_zero_or_pos (q / k) with h0 | h0
  · rw [h0, mul_zero, zero_add] at h2
    exact absurd h2.symm hq.one_lt.ne'
  · exact h0

theorem up (k : ℕ) (hk : 2 ≤ k) :
    ∃ q : ℕ, q.Prime ∧ q ≡ 1 [MOD k] ∧ q ≤ (k + 1) ^ Nat.totient k := by
  have hk0 : k ≠ 0 := by omega
  set N := (eval (k : ℤ) (cyclotomic k ℤ)).natAbs with hN
  have hgt : 1 < N := by
    have := sub_one_lt_natAbs_cyclotomic_eval (n := k) (q := k) (by omega) (by omega)
    omega
  have hpos : 0 < eval (k : ℤ) (cyclotomic k ℤ) :=
    cyclotomic_pos' k (by exact_mod_cast (show 1 < k by omega))
  have hbound : N ≤ (k + 1) ^ Nat.totient k := by
    have hR := cyclotomic_eval_le_add_one_pow_totient (q := (k : ℝ))
      (by exact_mod_cast (show 1 < k by omega)) k
    have hcast : ((eval (k : ℤ) (cyclotomic k ℤ) : ℤ) : ℝ) = eval (k : ℝ) (cyclotomic k ℝ) := by
      rw [← map_cyclotomic_int k ℝ, eval_map, eval₂_at_natCast]
      simp
    have hN' : (N : ℤ) = eval (k : ℤ) (cyclotomic k ℤ) := by
      rw [hN, Int.natCast_natAbs, abs_of_pos hpos]
    have : (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ Nat.totient k := by
      rw [show (N : ℝ) = ((N : ℤ) : ℝ) by simp, hN', hcast]
      push_cast
      exact hR
    exact_mod_cast this
  set q := Nat.minFac N
  have hprime : Fact q.Prime := ⟨Nat.minFac_prime (ne_of_lt hgt).symm⟩
  have hroot : IsRoot (cyclotomic k (ZMod q)) (Nat.castRingHom (ZMod q) k) := by
    have : ((k : ℤ) : ZMod q) = ↑(Int.castRingHom (ZMod q) k) := by simp
    rw [IsRoot.def, ← map_cyclotomic_int k (ZMod q), eval_map, Nat.coe_castRingHom,
      ← Int.cast_natCast, this, eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply Int.dvd_natAbs.1
    exact mod_cast Nat.minFac_dvd N
  have hpb : ¬q ∣ k :=
    hprime.1.coprime_iff_not_dvd.1 (coprime_of_root_cyclotomic (Nat.pos_of_ne_zero hk0) hroot).symm
  refine ⟨q, hprime.1, ?_, (Nat.minFac_le (by omega)).trans hbound⟩
  have hdiv : orderOf (k : ZMod q) ∣ q - 1 :=
    ZMod.orderOf_dvd_card_sub_one (mt (CharP.cast_eq_zero_iff _ _ _).1 hpb)
  have : NeZero (k : ZMod q) :=
    NeZero.of_not_dvd (ZMod q) fun hpk => hpb hpk
  have hko : k = orderOf (k : ZMod q) := (isRoot_cyclotomic_iff.mp hroot).eq_orderOf
  rw [← hko] at hdiv
  exact ((Nat.modEq_iff_dvd' hprime.1.pos).2 hdiv).symm

end W2e419970

open W2e419970 in
theorem OMA.solution : type_of% @OMA.S_mo_419970_c2.main := by
  refine ⟨fun k hk => ⟨fun q hq h => ?_, up k hk⟩, ?_, ?_⟩
  · obtain ⟨e, h1⟩ := low k q hk hq h
    nlinarith
  · intro p j hp hp2 hj q hq h
    have hpk : 3 ≤ p ^ j := by
      have : 3 ≤ p := by have := hp.two_le; omega
      calc 3 ≤ p := this
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
    obtain ⟨e, h1⟩ := low _ q (by omega) hq h
    have hodd : Odd (p ^ j) := (hp.eq_two_or_odd'.resolve_left hp2).pow
    rcases Nat.lt_or_ge (q / p ^ j) 2 with h2 | h2
    · have h3 : q / p ^ j = 1 := by omega
      rw [h3, mul_one] at e
      have hev : Even q := by rw [e]; exact hodd.add_one
      have := (Nat.Prime.even_iff hq).1 hev
      omega
    · nlinarith
  · intro p j hp hj q hq h
    have hk : 2 ≤ p ^ j := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
    obtain ⟨e, h1⟩ := low _ q hk hq h
    have hlt : p ^ j < q := by nlinarith
    have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    rw [lt_div_iff₀ (mul_pos hj' hlogp), one_mul, ← Real.log_pow]
    apply Real.log_lt_log (pow_pos (by exact_mod_cast hp.pos) j)
    exact_mod_cast hlt
