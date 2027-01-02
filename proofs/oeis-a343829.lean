import OMAStatements.S_oeis_a343829
import Mathlib

namespace OMA.P_oeis_a343829

open Finset

variable (p : ℕ) [hp : Fact p.Prime]

lemma norm_prime (q : ℕ) (hq : q.Prime) (h : q ≠ p) : ‖(q:ℚ_[p])‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes hp.out hq).mpr h.symm)

lemma bern_odd (n : ℕ) (hn : Odd n) (h5 : 5 ≤ p) : ‖(bernoulli n : ℚ_[p])‖ ≤ 1 := by
  rcases eq_or_ne n 1 with rfl | h1
  · have := norm_prime p 2 Nat.prime_two (by omega)
    rw [Nat.cast_two] at this
    simp [neg_div, this]
  · simp [bernoulli_eq_zero_of_odd hn (by have := hn.pos; omega)]

lemma bern_even (k : ℕ) : ‖(bernoulli (2 * k) : ℚ_[p])‖ ≤ p ∧
    ((p - 1) ∣ 2 * k → 0 < k → 1 < ‖(bernoulli (2 * k) : ℚ_[p])‖) := by
  obtain ⟨N, hN⟩ := Bernoulli.vonStaudt_clausen k
  have hp1 : (1:ℝ) < p := mod_cast hp.out.one_lt
  set S := (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k)
  have h1 : ‖(N : ℚ_[p]) - ∑ q ∈ S.erase p, 1 / (q:ℚ_[p])‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (Padic.nonarchimedean _ _).trans (max_le (Padic.norm_int_le_one N) ?_)
    rw [norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun q hq => ?_
    rw [mem_erase, mem_filter] at hq
    simp [norm_prime p q hq.2.2.1 hq.1]
  have hB : (bernoulli (2 * k) : ℚ_[p]) = N - ∑ q ∈ S, 1 / (q:ℚ_[p]) := by
    rw [eq_sub_of_add_eq hN.symm]; push_cast; rfl
  by_cases h : p ∈ S
  · have h2 : ‖-(1 / (p:ℚ_[p]))‖ = p := by simp
    have h3 := h1.trans_lt (hp1.trans_eq h2.symm)
    rw [hB, ← sum_erase_add _ _ h, ← sub_sub, sub_eq_add_neg, Padic.add_eq_max_of_ne h3.ne,
      max_eq_right h3.le, h2]
    exact ⟨le_rfl, fun _ _ => hp1⟩
  · rw [erase_eq_of_notMem h, ← hB] at h1
    exact ⟨h1.trans hp1.le, fun hd hk => absurd (mem_filter.mpr ⟨mem_range.mpr
      (by have := Nat.le_of_dvd (by omega) hd; omega), hp.out, hd⟩) h⟩

lemma faul (m : ℕ) (he : Even m) (h5 : 5 ≤ p) :
    ‖((∑ a ∈ range p, (a:ℚ) ^ m : ℚ) : ℚ_[p]) - p * bernoulli m‖ ≤ ((p:ℝ)⁻¹) ^ 2 := by
  have hp0 : (0:ℝ) < p := mod_cast hp.out.pos
  have hp1 : (1:ℝ) ≤ p := mod_cast hp.out.one_lt.le
  rw [sum_range_pow, sum_range_succ, Nat.choose_succ_self_right, Nat.add_sub_cancel_left,
    show bernoulli m * ((m + 1 : ℕ) : ℚ) * (p:ℚ) ^ 1 / ((m:ℚ) + 1) = p * bernoulli m by
      push_cast; field_simp,
    Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, add_sub_cancel_right, Rat.cast_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
  rw [mem_range] at hi
  have h : (m.choose i : ℚ) * (m + 1) = (m + 1).choose i * (m + 1 - i : ℕ) :=
    mod_cast Nat.choose_mul_succ_eq m i
  obtain ⟨k, hk⟩ : ∃ k, m + 1 - i = k := ⟨_, rfl⟩
  have hk0 : k ≠ 0 := by omega
  rw [hk] at h ⊢
  rw [show bernoulli i * ((m + 1).choose i : ℚ) * (p:ℚ) ^ k / ((m:ℚ) + 1)
      = bernoulli i * m.choose i * ((p:ℚ) ^ k / k) by
    have : (k:ℚ) ≠ 0 := mod_cast hk0
    field_simp; linear_combination (-bernoulli i) * h]
  push_cast
  rw [norm_mul, norm_mul]
  have hC : ‖(m.choose i : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
  obtain h3 | rfl : 3 ≤ k ∨ k = 2 := by omega
  · have hB : ‖(bernoulli i : ℚ_[p])‖ ≤ p := by
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
      · exact (bern_even p j).1
      · exact (bern_odd p _ (odd_two_mul_add_one j) h5).trans hp1
    have hv : padicValNat p k + 3 ≤ k := by
      have h1 := (Nat.pow_le_pow_left h5 _).trans
        (Nat.le_of_dvd (by omega : 0 < k) pow_padicValNat_dvd)
      generalize padicValNat p k = v at h1 ⊢
      rcases v with _ | w
      · omega
      · have := Nat.lt_pow_self (n := w) (by norm_num : 1 < 5)
        rw [pow_succ] at h1
        omega
    have h2 : ‖(p:ℚ_[p]) ^ k / k‖ ≤ ((p:ℝ)⁻¹) ^ 3 := by
      rw [norm_div, norm_pow, Padic.norm_p,
        Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hk0), Padic.valuation_natCast,
        zpow_neg, zpow_natCast, ← inv_pow, div_le_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp1) (by omega)
    calc _ ≤ (p:ℝ) * 1 * ((p:ℝ)⁻¹) ^ 3 := by gcongr
      _ = _ := by field_simp
  · have hi' : Odd i := by rw [Nat.even_iff] at he; rw [Nat.odd_iff]; omega
    rw [norm_div, norm_pow, Padic.norm_p, norm_prime p 2 Nat.prime_two (by omega), div_one]
    exact mul_le_of_le_one_left (by positivity)
      (mul_le_one₀ (bern_odd p i hi' h5) (norm_nonneg _) hC)

def T (c n : ℕ) : ℕ := ∑ a ∈ range p, (c * a % p) ^ n * (c * a / p)

lemma perm_sum (c : ℕ) (hc : ¬ p ∣ c) (f : ℕ → ℤ) :
    ∑ a ∈ range p, f (c * a % p) = ∑ a ∈ range p, f a := by
  have hm : Set.MapsTo (fun a => c * a % p) (range p) (range p) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hp.out.pos)
  have hi : Set.InjOn (fun a => c * a % p) (range p) := fun a ha b hb h =>
    (Nat.ModEq.cancel_left_of_coprime (hp.out.coprime_iff_not_dvd.mpr hc) h).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  exact sum_nbij _ hm hi (surjOn_of_injOn_of_card_le _ hm hi le_rfl) fun _ _ => rfl

lemma voronoi (c n : ℕ) (hc : ¬ p ∣ c) :
    (p:ℤ) ^ 2 ∣ ((c:ℤ) ^ (n + 1) - 1) * ∑ a ∈ range p, (a:ℤ) ^ (n + 1)
      - (n + 1) * p * T p c n := by
  have h : (p:ℤ) ^ 2 ∣ ∑ a ∈ range p, (((c:ℤ) * a) ^ (n + 1) - ((c * a % p : ℕ) : ℤ) ^ (n + 1)
      - (n + 1) * p * (((c * a % p) ^ n * (c * a / p) : ℕ) : ℤ)) := by
    refine dvd_sum fun a _ => ?_
    have h := sq_dvd_add_pow_sub_sub ((p:ℤ) * (c * a / p : ℕ)) ((c * a % p : ℕ) : ℤ) (n + 1)
    rw [show ((c * a % p : ℕ) : ℤ) + p * (c * a / p : ℕ) = c * a by
      exact_mod_cast Nat.mod_add_div (c * a) p, Nat.add_sub_cancel] at h
    refine (pow_dvd_pow_of_dvd (dvd_mul_right _ _) 2).trans (h.trans (dvd_of_eq ?_))
    push_cast; ring
  simp only [sum_sub_distrib, mul_pow, ← mul_sum, ← Nat.cast_sum,
    perm_sum p c hc fun a => (a:ℤ) ^ (n + 1)] at h
  rw [sub_mul, one_mul]; exact h

lemma norm_cpow (c m : ℕ) : ‖(c:ℚ_[p]) ^ m - 1‖ ≤ 1 :=
  by simpa using Padic.norm_int_le_one (p := p) ((c:ℤ) ^ m - 1)

lemma comb (c n : ℕ) (he : Even (n + 1)) (h5 : 5 ≤ p) (hc : ¬ p ∣ c) :
    ‖((c:ℚ_[p]) ^ (n + 1) - 1) * bernoulli (n + 1)‖ < 1 ↔ p ∣ (n + 1) * T p c n := by
  have hp0 : (0:ℝ) < p := mod_cast hp.out.pos
  have hV := (Padic.norm_int_le_pow_iff_dvd _ 2).mpr (voronoi p c n hc)
  have hf := mul_le_mul (norm_cpow p c (n + 1)) (faul p (n + 1) he h5) (norm_nonneg _) zero_le_one
  rw [← norm_mul, one_mul, ← norm_neg] at hf
  push_cast at hV hf
  have hX : ‖((c:ℚ_[p]) ^ (n + 1) - 1) * bernoulli (n + 1) - ((n + 1) * T p c n : ℕ)‖
      ≤ (p:ℝ)⁻¹ := by
    refine le_of_mul_le_mul_left (a := ‖(p:ℚ_[p])‖) ?_ (by simpa using hp0)
    rw [← norm_mul, Padic.norm_p, ← sq]
    convert (Padic.nonarchimedean _ _).trans (max_le (hV.trans_eq (by simp)) hf) using 2
    push_cast; ring
  have hX' := hX.trans_lt (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
  have key : ∀ a b : ℚ_[p], ‖a - b‖ < 1 → ‖a‖ < 1 → ‖b‖ < 1 := fun a b h ha => by
    simpa using (Padic.nonarchimedean a (b - a)).trans_lt (max_lt ha (by rwa [norm_sub_rev]))
  rw [← Padic.norm_natCast_lt_one_iff]
  exact ⟨key _ _ hX', key _ _ (by rwa [norm_sub_rev])⟩

lemma num_dvd_iff (q : ℚ) : (p:ℤ) ∣ q.num ↔ ‖(q : ℚ_[p])‖ < 1 := by
  have e : ‖(q.num : ℚ_[p])‖ = ‖(q : ℚ_[p])‖ * ‖(q.den : ℚ_[p])‖ := by
    rw [← norm_mul]; exact congrArg _ (mod_cast (Rat.mul_den_eq_num q).symm)
  rw [← Padic.norm_intCast_lt_one_iff]
  refine ⟨fun h => ?_, fun h => e.trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h
    (IsUltrametricDist.norm_natCast_le_one _ _))⟩
  have hd := q.reduced.coprime_dvd_left (Int.natCast_dvd.mp (Padic.norm_intCast_lt_one_iff.mp h))
  rwa [e, Padic.norm_natCast_eq_one_iff.mpr hd, mul_one] at h

lemma irr (m : ℕ) (he : Even m) (h5 : 5 ≤ p) (hd : ¬ (p - 1) ∣ m) (hpm : ¬ p ∣ m)
    (hB : ‖(bernoulli m : ℚ_[p])‖ < 1) :
    ∃ k : ℕ, 2 ≤ k ∧ k + 3 ≤ p ∧ Even k ∧ (p : ℤ) ∣ (bernoulli k).num := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  obtain ⟨c, hcg⟩ := ZMod.natCast_zmod_surjective (g : ZMod p)
  have hc : ¬ p ∣ c := by rw [← ZMod.natCast_eq_zero_iff, hcg]; exact g.ne_zero
  have hpe : Even (p - 1) := hp.out.even_sub_one (by omega)
  obtain ⟨s, hs⟩ : ∃ s, m % (p - 1) = s + 2 := ⟨m % (p - 1) - 2, by
    obtain ⟨u, hu⟩ := he.mod_even hpe
    have := mt Nat.dvd_of_mod_eq_zero hd
    omega⟩
  have hse : Even (s + 2) := hs ▸ he.mod_even hpe
  have hsr : s + 2 < p - 1 := hs ▸ Nat.mod_lt _ (by omega)
  obtain ⟨t, rfl⟩ : ∃ t, m = s + 1 + t * (p - 1) + 1 :=
    ⟨m / (p - 1), by have := Nat.mod_add_div' m (p - 1); omega⟩
  have h3 := (hp.out.dvd_mul.mp ((comb p c _ he h5 hc).mp (by
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (norm_cpow p c _) (norm_nonneg _) hB))).resolve_left hpm
  have h4 : p ∣ T p c (s + 1) := by
    have key : ∀ x : ZMod p, x ^ (s + 1 + t * (p - 1)) = x ^ (s + 1) := fun x => by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · rw [pow_add, pow_mul', ZMod.pow_card_sub_one_eq_one hx, one_pow, mul_one]
    rw [← ZMod.natCast_eq_zero_iff] at h3 ⊢
    simpa only [T, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, key] using h3
  have h6 := (comb p c (s + 1) hse h5 hc).mpr (h4.mul_left _)
  have h7 : ‖(c:ℚ_[p]) ^ (s + 1 + 1) - 1‖ = 1 := (norm_cpow p c _).eq_of_not_lt fun h => by
    have h' : (p:ℤ) ∣ (c:ℤ) ^ (s + 2) - 1 := Padic.norm_intCast_lt_one_iff.mp (mod_cast h)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
    push_cast at h'
    rw [hcg, sub_eq_zero, ← Units.val_pow_eq_pow_val, Units.val_eq_one,
      ← orderOf_dvd_iff_pow_eq_one, hg] at h'
    exact absurd (Nat.le_of_dvd (by omega) h') (by omega)
  rw [norm_mul, h7, one_mul] at h6
  exact ⟨s + 2, by omega, by rw [Nat.even_iff] at hpe hse; omega, hse, (num_dvd_iff p _).mpr h6⟩

end OMA.P_oeis_a343829

theorem OMA.solution : type_of% @OMA.S_oeis_a343829.main := by
  intro j hj q hq hdvd
  have : Fact q.Prime := ⟨hq⟩
  have hg := Int.natCast_dvd_natCast.mpr hdvd
  have key : ∀ k, 0 < k → (q:ℤ) ∣ (bernoulli (2 * k)).num →
      ‖(bernoulli (2 * k) : ℚ_[q])‖ < 1 ∧ ¬ (q - 1) ∣ 2 * k := fun k hk h => by
    have n := (OMA.P_oeis_a343829.num_dvd_iff q _).mp h
    exact ⟨n, fun h => n.not_gt ((OMA.P_oeis_a343829.bern_even q k).2 h hk)⟩
  obtain ⟨n1, hd1⟩ := key j hj (hg.trans (Int.gcd_dvd_left _ _))
  obtain ⟨n2, hd2⟩ := key (j + 1) j.succ_pos (hg.trans (Int.gcd_dvd_right _ _))
  have h5 := hq.five_le_of_ne_two_of_ne_three (fun h => hd1 (by simp [h])) fun h => hd1 (by simp [h])
  refine ⟨hq, ?_⟩
  by_cases hq1 : q ∣ 2 * j
  · refine OMA.P_oeis_a343829.irr q (2 * (j + 1)) (even_two_mul _) h5 hd2 (fun h => ?_) n2
    have := Nat.le_of_dvd two_pos ((Nat.dvd_add_right hq1).mp h)
    omega
  · exact OMA.P_oeis_a343829.irr q (2 * j) (even_two_mul _) h5 hd1 hq1 n1
