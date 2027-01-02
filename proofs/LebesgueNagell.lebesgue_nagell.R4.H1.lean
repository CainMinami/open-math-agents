import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R4
import Mathlib

/-
Proof of `LebesgueNagell.lebesgue_nagell.R4.H1`:
Wieferich criterion and `p`-adic Lifting-the-Exponent obstructions for `x ^ 2 - 2 = y ^ p`
for every odd prime `p` and every nontrivial solution (`7 ≤ y`):
1. If `p ∣ x`, then `p ^ 2 ∣ 2 ^ (p - 1) - 1` (Wieferich prime).
2. If `p ∣ (x ^ 2 - 1)`, then `p ^ 2 ∣ (x ^ 2 - 1)`.
3. If `p ^ k ∣ (x ^ 2 - 1)` (`k ≥ 2`), then `p ^ (k - 1) ∣ (y + 1)` and hence
   `((p : ℤ) ^ (k - 1) - 1) ^ 3 + 1 < x ^ 2`.
-/

open OMA.R_LebesgueNagell_lebesgue_nagell_R4

private lemma pow_sub_pow_dvd_sq {p : ℕ} (hp : p.Prime) (a t : ℤ) :
    ((p : ℤ) ^ 2) ∣ ((a + (p : ℤ) * t) ^ p - a ^ p) := by
  rw [add_pow]
  have hmem : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.succ_pos p)
  rw [← Finset.add_sum_erase _ _ hmem]
  have h0 : a ^ 0 * ((p : ℤ) * t) ^ (p - 0) * (p.choose 0 : ℤ) = ((p : ℤ) * t) ^ p := by simp
  have hlast_mem : p ∈ (Finset.range (p + 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨Nat.ne_of_gt hp.pos, Finset.mem_range.mpr (Nat.lt_succ_self p)⟩
  rw [← Finset.add_sum_erase _ _ hlast_mem]
  have hp_term : a ^ p * ((p : ℤ) * t) ^ (p - p) * (p.choose p : ℤ) = a ^ p := by simp
  rw [h0, hp_term]
  have hrearr : ((p : ℤ) * t) ^ p + (a ^ p + ∑ x ∈ ((Finset.range (p + 1)).erase 0).erase p,
      a ^ x * ((p : ℤ) * t) ^ (p - x) * (p.choose x : ℤ)) - a ^ p =
      ((p : ℤ) * t) ^ p + ∑ x ∈ ((Finset.range (p + 1)).erase 0).erase p,
      a ^ x * ((p : ℤ) * t) ^ (p - x) * (p.choose x : ℤ) := by ring
  rw [hrearr]
  apply dvd_add
  · have hp2 : 2 ≤ p := hp.two_le
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hp2
    refine ⟨((r + 2 : ℕ) : ℤ) ^ r * t ^ (r + 2), ?_⟩
    rw [mul_pow, pow_add]
    ring
  · apply Finset.dvd_sum
    intro x hx
    have hx_ne_p : x ≠ p := (Finset.mem_erase.mp hx).1
    have hx_mem1 := (Finset.mem_erase.mp hx).2
    have hx_ne_0 : x ≠ 0 := (Finset.mem_erase.mp hx_mem1).1
    have hx_lt : x < p := by
      have := Finset.mem_range.mp (Finset.mem_erase.mp hx_mem1).2
      omega
    have hchoose : (p : ℤ) ∣ (p.choose x : ℤ) := by
      exact_mod_cast hp.dvd_choose_self hx_ne_0 hx_lt
    have hpow_p : (p : ℤ) ∣ ((p : ℤ) * t) ^ (p - x) := by
      have hpx : 1 ≤ p - x := by omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hpx
      rw [hr, mul_pow, pow_add]
      refine ⟨(p : ℤ) ^ r * t ^ (r + 1), ?_⟩
      ring
    rcases hchoose with ⟨c1, hc1⟩
    rcases hpow_p with ⟨c2, hc2⟩
    refine ⟨a ^ x * c2 * c1, ?_⟩
    rw [hc1, hc2]
    ring

private lemma geom_alt_factor {p : ℕ} (hodd : Odd p) (y : ℤ) :
    y ^ p + 1 = (y + 1) * ∑ j ∈ Finset.range p, (-1 : ℤ) ^ j * y ^ (p - 1 - j) := by
  have h1 := geom_sum₂_mul y (-1 : ℤ) p
  have hneg : (-1 : ℤ) ^ p = -1 := hodd.neg_one_pow
  have hsum : ∑ i ∈ Finset.range p, y ^ i * (-1 : ℤ) ^ (p - 1 - i) =
      ∑ j ∈ Finset.range p, (-1 : ℤ) ^ j * y ^ (p - 1 - j) := by
    rw [← Finset.sum_range_reflect (fun j => (-1 : ℤ) ^ j * y ^ (p - 1 - j)) p]
    apply Finset.sum_congr rfl
    intro i hi
    have hip : i < p := Finset.mem_range.mp hi
    have hsub : p - 1 - (p - 1 - i) = i := by omega
    rw [hsub, mul_comm]
  rw [hsum] at h1
  linear_combination -h1 + hneg

private lemma geom_alt_mod_p_sq {p : ℕ} (hp : p.Prime) (hodd : Odd p) (t : ℤ) :
    ((p : ℤ) ^ 2) ∣
      ((∑ j ∈ Finset.range p, (-1 : ℤ) ^ j * (-1 + (p : ℤ) * t) ^ (p - 1 - j)) - (p : ℤ)) := by
  have hterm : ∀ j ∈ Finset.range p,
      ((p : ℤ) ^ 2) ∣
        ((-1 : ℤ) ^ j * (-1 + (p : ℤ) * t) ^ (p - 1 - j) -
          (1 - ((p - 1 - j : ℕ) : ℤ) * (p : ℤ) * t)) := by
    intro j hj
    have hjp : j < p := Finset.mem_range.mp hj
    set m : ℕ := p - 1 - j
    have hpar : (-1 : ℤ) ^ j * (-1 : ℤ) ^ m = 1 := by
      rw [← pow_add]
      have hev : Even (j + m) := by
        rcases hodd with ⟨k, rfl⟩
        exact ⟨k, by omega⟩
      exact hev.neg_one_pow
    have hbin : ((p : ℤ) ^ 2) ∣ ((-1 + (p : ℤ) * t) ^ m -
        ((-1 : ℤ) ^ m + (m : ℤ) * (-1 : ℤ) ^ (m - 1) * ((p : ℤ) * t))) := by
      clear hpar hjp hj
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ (-1 + (p : ℤ) * t) m, Nat.add_sub_cancel]
        have hstep : (-1 + (p : ℤ) * t) ^ m * (-1 + (p : ℤ) * t) -
            ((-1 : ℤ) ^ (m + 1) + ((m + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ m * ((p : ℤ) * t)) =
            ((-1 + (p : ℤ) * t) ^ m - ((-1 : ℤ) ^ m + (m : ℤ) * (-1 : ℤ) ^ (m - 1) * ((p : ℤ) * t))) *
              (-1 + (p : ℤ) * t) +
            (m : ℤ) * (-1 : ℤ) ^ (m - 1) * t ^ 2 * (p : ℤ) ^ 2 +
            (m : ℤ) * ((-1 : ℤ) ^ m + (-1 : ℤ) ^ (m - 1)) * (p : ℤ) * t := by
          push_cast
          cases m with
          | zero => simp
          | succ m' =>
            simp only [Nat.add_sub_cancel]
            rw [pow_succ (-1 : ℤ) m']
            ring
        have hcancel : (m : ℤ) * ((-1 : ℤ) ^ m + (-1 : ℤ) ^ (m - 1)) = 0 := by
          cases m with
          | zero => simp
          | succ m' =>
            simp only [Nat.add_sub_cancel, pow_succ]
            ring
        rw [hstep, hcancel, zero_mul, zero_mul, add_zero]
        exact dvd_add (dvd_mul_of_dvd_left ih _) ⟨(m : ℤ) * (-1 : ℤ) ^ (m - 1) * t ^ 2, by ring⟩
    rcases hbin with ⟨c, hc⟩
    refine ⟨(-1 : ℤ) ^ j * c, ?_⟩
    have hm_sign : (m : ℤ) * ((-1 : ℤ) ^ j * (-1 : ℤ) ^ (m - 1)) = -(m : ℤ) := by
      by_cases hm0 : m = 0
      · simp [hm0]
      · have h1 : (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m - 1) * (-1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        rw [h1, ← mul_assoc] at hpar
        have h2 : (-1 : ℤ) ^ j * (-1 : ℤ) ^ (m - 1) = -1 := by linarith
        rw [h2]
        ring
    calc (-1 : ℤ) ^ j * (-1 + (p : ℤ) * t) ^ m - (1 - (m : ℤ) * (p : ℤ) * t)
        = (-1 : ℤ) ^ j * ((-1 + (p : ℤ) * t) ^ m -
            ((-1 : ℤ) ^ m + (m : ℤ) * (-1 : ℤ) ^ (m - 1) * ((p : ℤ) * t))) +
          ((-1 : ℤ) ^ j * (-1 : ℤ) ^ m - 1) +
          ((m : ℤ) * ((-1 : ℤ) ^ j * (-1 : ℤ) ^ (m - 1)) + (m : ℤ)) * (p : ℤ) * t := by ring
      _ = (-1 : ℤ) ^ j * ((p : ℤ) ^ 2 * c) := by rw [hc, hpar, hm_sign]; ring
      _ = (p : ℤ) ^ 2 * ((-1 : ℤ) ^ j * c) := by ring
  have hsum_dvd := Finset.dvd_sum hterm
  rw [Finset.sum_sub_distrib] at hsum_dvd
  have hlin : ∑ j ∈ Finset.range p, (1 - ((p - 1 - j : ℕ) : ℤ) * (p : ℤ) * t) =
      (p : ℤ) - (∑ j ∈ Finset.range p, ((p - 1 - j : ℕ) : ℤ)) * (p : ℤ) * t := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Finset.sum_mul, Finset.sum_mul]
  have htri : (p : ℤ) ∣ ∑ j ∈ Finset.range p, ((p - 1 - j : ℕ) : ℤ) := by
    have hrefl : ∑ j ∈ Finset.range p, ((p - 1 - j : ℕ) : ℤ) = ∑ j ∈ Finset.range p, (j : ℤ) := by
      rw [← Finset.sum_range_reflect (fun j => (j : ℤ)) p]
    rw [hrefl]
    have hnat : ∑ j ∈ Finset.range p, j = p * (p - 1) / 2 := by
      simpa [mul_comm] using Finset.sum_range_id p
    have h2 : 2 ∣ (p - 1) := by
      rcases hodd with ⟨k, rfl⟩
      exact ⟨k, by omega⟩
    rcases h2 with ⟨k, hk⟩
    have hval : ∑ j ∈ Finset.range p, (j : ℤ) = (p : ℤ) * (k : ℤ) := by
      have hcast : (∑ j ∈ Finset.range p, (j : ℤ)) = ((∑ j ∈ Finset.range p, j : ℕ) : ℤ) := by
        push_cast; rfl
      rw [hcast, hnat, hk]
      have hdiv : p * (2 * k) / 2 = p * k := by
        rw [show p * (2 * k) = (p * k) * 2 by ring, Nat.mul_div_cancel _ (by norm_num)]
      rw [hdiv]
      push_cast
      rfl
    exact ⟨(k : ℤ), hval⟩
  rw [hlin] at hsum_dvd
  rcases htri with ⟨c, hc⟩
  have h2 : ((p : ℤ) ^ 2) ∣ ((∑ j ∈ Finset.range p, ((p - 1 - j : ℕ) : ℤ)) * (p : ℤ) * t) := by
    rw [hc]
    exact ⟨c * t, by ring⟩
  have hsub := dvd_sub hsum_dvd h2
  have hsimp : (∑ j ∈ Finset.range p, (-1 : ℤ) ^ j * (-1 + (p : ℤ) * t) ^ (p - 1 - j)) -
      ((p : ℤ) - (∑ j ∈ Finset.range p, ((p - 1 - j : ℕ) : ℤ)) * (p : ℤ) * t) -
      (∑ j ∈ Finset.range p, ((p - 1 - j : ℕ) : ℤ)) * (p : ℤ) * t =
      (∑ j ∈ Finset.range p, (-1 : ℤ) ^ j * (-1 + (p : ℤ) * t) ^ (p - 1 - j)) - (p : ℤ) := by ring
  rwa [hsimp] at hsub

theorem OMA.solution : OMA.R_LebesgueNagell_lebesgue_nagell_R4.H1 := by
  intro p hp hodd x y heq hy7 hcases
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := odd_prime_ge_three hp hodd
  rcases hcases with ⟨hpx, hnotW⟩ | ⟨hpx1, hnotp2⟩ | ⟨k, hk2, hpk, hxle⟩
  · -- Case 1: Wieferich obstruction (p ∣ x forces p^2 ∣ 2^(p-1) - 1)
    have hp2x : ((p : ℤ) ^ 2) ∣ x ^ 2 := by
      rcases hpx with ⟨u, rfl⟩
      exact ⟨u ^ 2, by ring⟩
    have hy_mod : (y : ZMod p) = (-2 : ZMod p) := by
      have hflt : (y : ZMod p) ^ p = (y : ZMod p) := ZMod.pow_card (y : ZMod p)
      have heqz : ((x ^ 2 - 2 : ℤ) : ZMod p) = ((y ^ p : ℤ) : ZMod p) := congrArg Int.cast heq
      push_cast at heqz
      have hxz : (x : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mpr hpx
      rw [hxz, zero_pow (by norm_num), zero_sub, hflt] at heqz
      exact heqz.symm
    have hpy2 : (p : ℤ) ∣ (y + 2) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (y + 2) p).mp
      push_cast
      rw [hy_mod]
      ring
    rcases hpy2 with ⟨t, ht⟩
    have hy_eq : y = -2 + (p : ℤ) * t := by linarith
    have hdvd_pow : ((p : ℤ) ^ 2) ∣ (y ^ p - (-2 : ℤ) ^ p) := by
      rw [hy_eq]
      exact pow_sub_pow_dvd_sq hp (-2) t
    have hneg2 : (-2 : ℤ) ^ p = -((2 : ℤ) ^ p) := hodd.neg_pow 2
    rw [← heq, hneg2] at hdvd_pow
    have hsub := dvd_sub hp2x hdvd_pow
    have hdiff : x ^ 2 - (x ^ 2 - 2 - -((2 : ℤ) ^ p)) = 2 - (2 : ℤ) ^ p := by ring
    rw [hdiff] at hsub
    have hpos_dvd : ((p : ℤ) ^ 2) ∣ ((2 : ℤ) ^ p - 2) := by
      have := dvd_neg.mpr hsub
      simpa [neg_sub] using this
    have hfac : (2 : ℤ) ^ p - 2 = 2 * ((2 : ℤ) ^ (p - 1) - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
      ring
    rw [hfac] at hpos_dvd
    have hnat_dvd : p ^ 2 ∣ 2 * (2 ^ (p - 1) - 1) := by
      have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by norm_num)
      have hcast : ((2 * (2 ^ (p - 1) - 1) : ℕ) : ℤ) = 2 * ((2 : ℤ) ^ (p - 1) - 1) := by
        push_cast [Nat.cast_sub h1]
        rfl
      rw [← hcast] at hpos_dvd
      exact_mod_cast hpos_dvd
    have hcop2 : Nat.Coprime (p ^ 2) 2 := by
      apply Nat.Coprime.pow_left
      exact (hp.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
    exact hnotW (hcop2.dvd_of_dvd_mul_left hnat_dvd)
  · -- Case 2: p ∣ (x^2 - 1) forces p^2 ∣ (x^2 - 1)
    have hy_mod : (y : ZMod p) = (-1 : ZMod p) := by
      have hflt : (y : ZMod p) ^ p = (y : ZMod p) := ZMod.pow_card (y : ZMod p)
      have h0 : ((x ^ 2 - 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 - 1) p).mpr hpx1
      have heq1 : y ^ p + 1 = x ^ 2 - 1 := by linarith
      have hz1 : ((y ^ p + 1 : ℤ) : ZMod p) = 0 := by rw [heq1]; exact h0
      push_cast at hz1
      rw [hflt] at hz1
      linear_combination hz1
    have hpy1 : (p : ℤ) ∣ (y + 1) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (y + 1) p).mp
      push_cast
      rw [hy_mod]
      ring
    rcases hpy1 with ⟨t, ht⟩
    have hy_eq : y = -1 + (p : ℤ) * t := by linarith
    have hdvd_pow : ((p : ℤ) ^ 2) ∣ (y ^ p - (-1 : ℤ) ^ p) := by
      rw [hy_eq]
      exact pow_sub_pow_dvd_sq hp (-1) t
    rw [hodd.neg_one_pow, sub_neg_eq_add, show y ^ p + 1 = x ^ 2 - 1 by linarith] at hdvd_pow
    exact hnotp2 hdvd_pow
  · -- Case 3: p-adic LTE size obstruction (p^k ∣ (x^2 - 1) forces p^(k-1) ∣ (y + 1))
    have hpx1 : (p : ℤ) ∣ (x ^ 2 - 1) :=
      dvd_trans (dvd_pow_self (p : ℤ) (by omega : k ≠ 0)) hpk
    have hy_mod : (y : ZMod p) = (-1 : ZMod p) := by
      have hflt : (y : ZMod p) ^ p = (y : ZMod p) := ZMod.pow_card (y : ZMod p)
      have h0 : ((x ^ 2 - 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 - 1) p).mpr hpx1
      have hz1 : ((y ^ p + 1 : ℤ) : ZMod p) = 0 := by
        rw [show y ^ p + 1 = x ^ 2 - 1 by linarith]; exact h0
      push_cast at hz1
      rw [hflt] at hz1
      linear_combination hz1
    have hpy1 : (p : ℤ) ∣ (y + 1) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (y + 1) p).mp
      push_cast
      rw [hy_mod]
      ring
    rcases hpy1 with ⟨t, ht⟩
    have hy_eq : y = -1 + (p : ℤ) * t := by linarith
    set S : ℤ := ∑ j ∈ Finset.range p, (-1 : ℤ) ^ j * y ^ (p - 1 - j)
    have hfac : x ^ 2 - 1 = (y + 1) * S := by
      rw [show x ^ 2 - 1 = y ^ p + 1 by linarith]
      exact geom_alt_factor hodd y
    have hS_mod : ((p : ℤ) ^ 2) ∣ (S - (p : ℤ)) := by
      dsimp only [S]
      rw [hy_eq]
      exact geom_alt_mod_p_sq hp hodd t
    rcases hS_mod with ⟨c, hc⟩
    have hS_eq : S = (p : ℤ) * (1 + (p : ℤ) * c) := by linarith
    rw [hfac, hS_eq] at hpk
    have hpk_split : (p : ℤ) ^ k = (p : ℤ) * (p : ℤ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    rw [hpk_split] at hpk
    have hp_ne0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hpk1 : ((p : ℤ) ^ (k - 1)) ∣ (y + 1) * (1 + (p : ℤ) * c) := by
      rcases hpk with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hmul : (p : ℤ) * ((y + 1) * (1 + (p : ℤ) * c)) = (p : ℤ) * ((p : ℤ) ^ (k - 1) * m) := by
        linarith
      exact mul_left_cancel₀ hp_ne0 hmul
    have hcop : IsCoprime ((p : ℤ) ^ (k - 1)) (1 + (p : ℤ) * c) := by
      apply IsCoprime.pow_left
      exact ⟨-c, 1, by ring⟩
    have hdvd_y1 : ((p : ℤ) ^ (k - 1)) ∣ (y + 1) := hcop.dvd_of_dvd_mul_right hpk1
    have hpk1_le : (p : ℤ) ^ (k - 1) ≤ y + 1 := Int.le_of_dvd (by omega) hdvd_y1
    have hlow_nn : 0 ≤ (p : ℤ) ^ (k - 1) - 1 := by
      have : (1 : ℤ) ≤ (p : ℤ) ^ (k - 1) := one_le_pow₀ (by omega)
      omega
    have hcube : ((p : ℤ) ^ (k - 1) - 1) ^ 3 ≤ y ^ 3 :=
      pow_le_pow_left₀ hlow_nn (by omega) 3
    have hyp_ge : y ^ 3 ≤ y ^ p := pow_le_pow_right₀ (by omega) hp3
    linarith
