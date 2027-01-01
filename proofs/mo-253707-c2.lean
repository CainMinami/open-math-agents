import OMAStatements.S_mo_253707_c2
import Mathlib

namespace P253707

/-- product of the odd primes up to `z` other than `q` -/
def N (q z : ℕ) : ℕ := ∏ l ∈ (Finset.range (z + 1)).filter (fun l => l.Prime ∧ l ≠ 2 ∧ l ≠ q), l

lemma N_coprime {q z r : ℕ} (hr : r.Prime) (h : r = 2 ∨ r = q) : Nat.Coprime r (N q z) := by
  refine Nat.Coprime.prod_right fun l hl => ?_
  simp only [Finset.mem_filter] at hl
  refine (Nat.coprime_primes hr hl.2.1).2 ?_
  rintro rfl
  rcases h with h | h
  · exact hl.2.2.1 h
  · exact hl.2.2.2 h

lemma N_dvd {q z l : ℕ} (hl : l.Prime) (h2 : l ≠ 2) (hq : l ≠ q) (hz : l ≤ z) : l ∣ N q z :=
  Finset.dvd_prod_of_mem (fun l => l) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hl, h2, hq⟩)

lemma not_dvd {N p l : ℕ} (hp : p.Prime) (h : p ≡ 2 [MOD N]) (hl : l.Prime) (hd : l ∣ N) : ¬ l ∣ p - 1 := by
  intro h1
  have h2 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 2)).1
    (((Nat.modEq_iff_dvd' hp.one_lt.le).2 h1).trans (h.of_dvd hd))
  exact hl.one_lt.ne' (Nat.dvd_one.1 (by simpa using h2))

lemma exists_class (q : ℕ) (hq : q.Prime) (z : ℕ) : ∃ M a : ℕ, M ≠ 0 ∧ a.Coprime M ∧
    ∀ p : ℕ, p.Prime → p ≡ a [MOD M] → ¬ IsSquare (q : ZMod p) ∧
      ∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ p - 1 → z < l := by
  have c8 : Nat.Coprime 8 (N q z) := by
    have := (N_coprime (q := q) (z := z) Nat.prime_two (Or.inl rfl)).pow_left 3
    simpa using this
  have hN0 : N q z ≠ 0 := Finset.prod_ne_zero_iff.2 fun l hl => (Finset.mem_filter.1 hl).2.1.ne_zero
  obtain ⟨b, hb1, hb2⟩ := Nat.chineseRemainder c8 5 2
  have hbc : b.Coprime (8 * N q z) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, hb1.gcd_eq]; rfl
    · rw [Nat.Coprime, hb2.gcd_eq]; exact N_coprime Nat.prime_two (Or.inl rfl)
  by_cases h2 : q = 2
  · refine ⟨8 * N q z, b, by positivity, hbc, fun p hp hpb => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    have h8 : p % 8 = 5 := (hpb.of_dvd (Dvd.intro _ rfl)).trans hb1
    refine ⟨?_, fun l hl hl2 hd => ?_⟩
    · subst h2
      have := (ZMod.exists_sq_eq_two_iff (p := p) (by rintro rfl; norm_num at h8)).not.2 (by omega)
      exact_mod_cast this
    · by_contra hz
      exact not_dvd hp ((hpb.of_dvd (Dvd.intro_left _ rfl)).trans hb2) hl
        (N_dvd hl hl2 (h2 ▸ hl2) (by omega)) hd
  · have : Fact q.Prime := ⟨hq⟩
    obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare (F := ZMod q) (by rw [ZMod.ringChar_zmod_n]; exact h2)
    have hcv : ((c.val : ℕ) : ZMod q) = c := ZMod.natCast_zmod_val c
    have cq : Nat.Coprime (8 * N q z) q :=
      Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm h2) |>.pow_left 3)
        (N_coprime hq (Or.inr rfl)).symm
    obtain ⟨a, ha1, ha2⟩ := Nat.chineseRemainder cq b c.val
    refine ⟨8 * N q z * q, a, by have := hq.ne_zero; positivity, ?_, fun p hp hpa => ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · rw [Nat.Coprime, ha1.gcd_eq]; exact hbc
      · rw [Nat.Coprime, ha2.gcd_eq]
        refine ((Nat.Prime.coprime_iff_not_dvd hq).2 fun hd => hc ?_).symm
        rw [← hcv, (ZMod.natCast_eq_zero_iff _ _).2 hd]
        exact IsSquare.zero
    · have hpF : Fact p.Prime := ⟨hp⟩
      have hpb : p ≡ b [MOD 8 * N q z] := (hpa.of_dvd (Dvd.intro _ rfl)).trans ha1
      have h8 : p % 8 = 5 := (hpb.of_dvd (Dvd.intro _ rfl)).trans hb1
      have hpq : (p : ZMod q) = c := by
        rw [← hcv]; exact (ZMod.natCast_eq_natCast_iff _ _ _).2 ((hpa.of_dvd (Dvd.intro_left _ rfl)).trans ha2)
      refine ⟨?_, fun l hl hl2 hd => ?_⟩
      · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := q) (by omega) h2, hpq]
        exact hc
      · by_cases hlq : l = q
        · subst hlq
          exfalso
          have h1 : (p : ZMod l) = 1 := by
            have := (ZMod.natCast_eq_natCast_iff 1 p l).2 ((Nat.modEq_iff_dvd' hp.one_lt.le).2 hd)
            simpa using this.symm
          exact hc (by rw [← hpq, h1]; exact IsSquare.one)
        · by_contra hz
          exact not_dvd hp ((hpb.of_dvd (Dvd.intro_left _ rfl)).trans hb2) hl (N_dvd hl hl2 hlq (by omega)) hd

lemma pow_le_prod (y : ℝ) (hy : 0 ≤ y) : ∀ L : List ℕ, (∀ l ∈ L, y < l) → y ^ L.length ≤ (L.prod : ℝ)
  | [], _ => by simp
  | a :: L, h => by
    have h1 := pow_le_prod y hy L fun l hl => h l (List.mem_cons_of_mem _ hl)
    have h2 := h a List.mem_cons_self
    rw [List.length_cons, pow_succ', List.prod_cons, Nat.cast_mul]
    exact mul_le_mul h2.le h1 (by positivity) (by positivity)

end P253707

open P253707 in
theorem OMA.solution : type_of% @OMA.S_mo_253707_c2.main := by
  intro q hq
  refine ⟨fun z => ?_, fun x ε p hε hp hpx hsq hl => ⟨?_, ?_⟩⟩
  · obtain ⟨M, a, hM, hc, h⟩ := exists_class q hq z
    refine Set.infinite_of_forall_exists_gt fun n => ?_
    obtain ⟨p, hpn, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_modEq n hM hc
    exact ⟨p, ⟨hp, h p hp hpa⟩, hpn⟩
  · have hx1 : 1 < x := lt_of_lt_of_le (by exact_mod_cast hp.one_lt) hpx
    have hp1 : p - 1 ≠ 0 := by have := hp.one_lt; omega
    set L := (p - 1).primeFactorsList.filter (fun l => l ≠ 2) with hL
    have h1 : (x ^ (1 / 4 - ε)) ^ L.length ≤ (L.prod : ℝ) := by
      refine pow_le_prod _ (by positivity) L fun l hm => ?_
      rw [hL, List.mem_filter] at hm
      have := (Nat.mem_primeFactorsList hp1).1 hm.1
      exact hl l this.1 (by simpa using hm.2) this.2
    have h2 : L.prod ≤ p - 1 := by
      refine Nat.le_of_dvd (by omega) ?_
      conv_rhs => rw [← Nat.prod_primeFactorsList hp1]
      exact List.Sublist.prod_dvd_prod List.filter_sublist
    have h3 : (L.prod : ℝ) < x := by
      have : (L.prod : ℝ) < p := by exact_mod_cast (by omega : L.prod < p)
      linarith
    by_contra hlen
    push Not at hlen
    have h4 : x ≤ (x ^ (1 / 4 - ε)) ^ L.length := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      conv_lhs => rw [← Real.rpow_one x]
      refine Real.rpow_le_rpow_of_exponent_le hx1.le ?_
      have h5 : (5 : ℝ) ≤ L.length := by exact_mod_cast hlen
      nlinarith
    linarith
  · have : Fact p.Prime := ⟨hp⟩
    have hp1 := hp.one_lt
    have hq0 : (q : ZMod p) ≠ 0 := fun h => hsq (h ▸ IsSquare.zero)
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hsq (by generalize (q : ZMod 2) = y; revert y; decide)
    constructor
    · intro ho l hl' hl2 hd h1
      have h2 := orderOf_dvd_of_pow_eq_one h1
      rw [ho] at h2
      have h3 : 0 < (p - 1) / l := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hl'.pos
      have := Nat.le_of_dvd h3 h2
      have := Nat.div_lt_self (by omega : 0 < p - 1) hl'.one_lt
      omega
    · intro h
      refine orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one hq0) fun l hl' hd => ?_
      by_cases hl2 : l = 2
      · subst hl2
        intro h1
        apply hsq
        rw [ZMod.euler_criterion p hq0]
        have : p / 2 = (p - 1) / 2 := by
          have := hp.eq_two_or_odd; omega
        rw [this]; exact h1
      · exact h l hl' hl2 hd
