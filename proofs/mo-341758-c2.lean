import OMAStatements.S_mo_341758_c2
import Mathlib

namespace W341758
open Filter Topology OMA.S_mo_341758_c2

lemma count_eq (p n : ℕ) (hp : p.Prime) :
    (count p n : ℝ) = ((p : ℝ) - 1) * (p - 2) + if p ∣ n then 0 else 1 := by
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  simp_rw [← ZMod.natCast_eq_zero_iff]
  unfold count
  generalize (n : ZMod p) = r
  have e : {t : ZMod p × ZMod p × ZMod p //
      t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧ t.1 + t.2.1 + t.2.2 = r} ≃
      {s : ZMod p × ZMod p // s.1 ≠ 0 ∧ s.2 ≠ 0 ∧ s.2 ≠ r - s.1} :=
    { toFun := fun t => ⟨(t.1.1, t.1.2.1), t.2.1, t.2.2.1, fun h => t.2.2.2.1 (by
        have h1 := t.2.2.2.2
        have h2 : t.1.2.1 = r - t.1.1 := h
        linear_combination h1 - h2)⟩
      invFun := fun s => ⟨(s.1.1, s.1.2, r - s.1.1 - s.1.2), s.2.1, s.2.2.1,
        fun h => s.2.2.2 (by
          have h1 : r - s.1.1 - s.1.2 = 0 := h
          linear_combination -h1), by simp⟩
      left_inv := fun t => by
        apply Subtype.ext
        have h1 := t.2.2.2.2
        refine Prod.ext rfl (Prod.ext rfl ?_)
        show r - t.1.1 - t.1.2.1 = t.1.2.2
        linear_combination -h1
      right_inv := fun s => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_prod_type]
  push_cast
  have h1 : ∀ a : ZMod p, (∑ b : ZMod p, if a ≠ 0 ∧ b ≠ 0 ∧ b ≠ r - a then (1 : ℝ) else 0) =
      if a = 0 then 0 else ((p : ℝ) - 2) + if a = r then 1 else 0 := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    · have : ∀ b : ZMod p, (if a ≠ 0 ∧ b ≠ 0 ∧ b ≠ r - a then (1 : ℝ) else 0) =
          1 - (if b = 0 then 1 else 0) - (if b = r - a then 1 else 0)
            + (if b = 0 then (if a = r then 1 else 0) else 0) := by
        intro b
        have h3 : (0 = r - a) ↔ a = r := by rw [eq_comm, sub_eq_zero, eq_comm]
        by_cases hb : b = 0
        · subst hb
          by_cases har : a = r <;> simp [ha, h3, har]
        · by_cases hb2 : b = r - a
          · subst hb2; simp [ha, hb]
          · simp [ha, hb, hb2]
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      simp [ha, ZMod.card]
      ring
  rw [Finset.sum_congr rfl (fun a _ => h1 a)]
  have h2 : ∀ a : ZMod p, (if a = 0 then 0 else ((p : ℝ) - 2) + if a = r then 1 else 0) =
      ((p : ℝ) - 2) + (if a = r then 1 else 0) - (if a = 0 then ((p : ℝ) - 2) else 0)
        - (if a = 0 then (if r = 0 then 1 else 0) else 0) := by
    intro a
    by_cases ha : a = 0
    · subst ha
      simp [eq_comm]
    · simp [ha]
  simp_rw [h2]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp [ZMod.card]
  split_ifs <;> ring

lemma sigma_eq (p n : ℕ) (hp : p.Prime) : sigma p n =
    if p ∣ n then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 + 1 / ((p : ℝ) - 1) ^ 3 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : (p : ℝ) - 1 ≠ 0 := by linarith
  unfold sigma
  rw [count_eq p n hp]
  split_ifs <;> field_simp <;> ring

lemma mult (n : ℕ) : Multipliable (fun p : Nat.Primes => sigma p n) := by
  have h : Summable (fun p : Nat.Primes => sigma p n - 1) := by
    have h4 : Summable (fun p : Nat.Primes => 4 * (1 / ((p : ℕ) : ℝ) ^ 2)) :=
      ((Real.summable_one_div_nat_pow.2 one_lt_two).comp_injective
        (Subtype.val_injective (p := Nat.Prime))).mul_left 4
    refine h4.of_norm_bounded (fun p => ?_)
    have h2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    rw [sigma_eq _ _ p.2, Real.norm_eq_abs]
    generalize ((p : ℕ) : ℝ) = x at *
    have h1 : (1 : ℝ) ≤ x - 1 := by linarith
    have a : 1 / (x - 1) ^ 2 ≤ 4 * (1 / x ^ 2) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have b : 1 / (x - 1) ^ 3 ≤ 1 / (x - 1) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by norm_num))
    have c : 0 ≤ 1 / (x - 1) ^ 2 := by positivity
    have d : 0 ≤ 1 / (x - 1) ^ 3 := one_div_nonneg.2 (pow_nonneg (by linarith) _)
    split_ifs
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  have := Real.multipliable_one_add_of_summable h
  simpa using this

lemma S_even (n : ℕ) (hn : Even n) : S n = 0 := by
  have h2 : sigma (⟨2, Nat.prime_two⟩ : Nat.Primes) n = 0 := by
    rw [sigma_eq _ _ Nat.prime_two, if_pos hn.two_dvd]; norm_num
  have : HasProd (fun p : Nat.Primes => sigma p n) 0 := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop {(⟨2, Nat.prime_two⟩ : Nat.Primes)}] with s hs
    exact (Finset.prod_eq_zero (hs (Finset.mem_singleton_self _)) h2).symm
  exact this.tprod_eq

lemma tele (k : ℕ) : ∏ m ∈ Finset.Ico 3 (k + 3), (1 - 1 / ((m : ℝ) - 1) ^ 2) =
    ((k : ℝ) + 2) / (2 * ((k : ℝ) + 1)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by ring, Finset.prod_Ico_succ_top (by omega), ih]
    push_cast
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    rw [show (k : ℝ) + 3 - 1 = k + 2 by ring]
    field_simp
    ring

lemma fac (m : ℕ) (h : 3 ≤ m) : 0 ≤ 1 - 1 / ((m : ℝ) - 1) ^ 2 ∧ 1 - 1 / ((m : ℝ) - 1) ^ 2 ≤ 1 := by
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast h
  have h1 : (1 : ℝ) ≤ (m - 1) ^ 2 := by nlinarith
  have : 1 / ((m : ℝ) - 1) ^ 2 ≤ 1 := (div_le_one (by linarith)).2 h1
  have : 0 ≤ 1 / ((m : ℝ) - 1) ^ 2 := by positivity
  constructor <;> linarith

lemma half (t : Finset ℕ) (ht : ∀ m ∈ t, 3 ≤ m) :
    1 / 2 ≤ ∏ m ∈ t, (1 - 1 / ((m : ℝ) - 1) ^ 2) := by
  have hsub : t ⊆ Finset.Ico 3 (t.sup id + 3) := by
    intro m hm
    have : m ≤ t.sup id := Finset.le_sup (f := id) hm
    exact Finset.mem_Ico.2 ⟨ht m hm, by omega⟩
  have h1 := Finset.prod_sdiff (f := fun m : ℕ => (1 - 1 / ((m : ℝ) - 1) ^ 2)) hsub
  rw [tele] at h1
  have h2 : ∏ m ∈ Finset.Ico 3 (t.sup id + 3) \ t, (1 - 1 / ((m : ℝ) - 1) ^ 2) ≤ 1 :=
    Finset.prod_le_one
      (fun m hm => (fac m (Finset.mem_Ico.1 (Finset.mem_sdiff.1 hm).1).1).1)
      (fun m hm => (fac m (Finset.mem_Ico.1 (Finset.mem_sdiff.1 hm).1).1).2)
  have h3 : 0 ≤ ∏ m ∈ t, (1 - 1 / ((m : ℝ) - 1) ^ 2) :=
    Finset.prod_nonneg (fun m hm => (fac m (ht m hm)).1)
  have h4 : (1 : ℝ) / 2 ≤ ((t.sup id : ℕ) + 2) / (2 * ((t.sup id : ℕ) + 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  nlinarith [mul_le_mul_of_nonneg_right h2 h3]

lemma S_odd (n : ℕ) (hn : Odd n) : 1 ≤ S n := by
  refine ge_of_tendsto (mult n).hasProd ?_
  filter_upwards [eventually_ge_atTop {(⟨2, Nat.prime_two⟩ : Nat.Primes)}] with s hs
  have h2 : sigma (⟨2, Nat.prime_two⟩ : Nat.Primes) n = 2 := by
    rw [sigma_eq _ _ Nat.prime_two, if_neg (fun h => by
      rcases hn with ⟨k, hk⟩; have : 2 ∣ n := h; omega)]
    norm_num
  rw [← Finset.mul_prod_erase s _ (hs (Finset.mem_singleton_self _)), h2]
  have hge : ∀ p ∈ s.erase (⟨2, Nat.prime_two⟩ : Nat.Primes), 3 ≤ (p : ℕ) := by
    intro p hp
    have h1 := p.2.two_le
    have h3 : (p : ℕ) ≠ 2 := fun h => (Finset.mem_erase.1 hp).1 (Subtype.ext h)
    omega
  have h3 := half ((s.erase (⟨2, Nat.prime_two⟩ : Nat.Primes)).map (⟨fun p : Nat.Primes => (p : ℕ), Subtype.val_injective⟩ : Nat.Primes ↪ ℕ)) (by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hm
    exact hge p hp)
  rw [Finset.prod_map] at h3
  have h4 : ∏ p ∈ s.erase (⟨2, Nat.prime_two⟩ : Nat.Primes), (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) ≤
      ∏ p ∈ s.erase (⟨2, Nat.prime_two⟩ : Nat.Primes), sigma p n := by
    refine Finset.prod_le_prod (fun p hp => (fac _ (hge p hp)).1) (fun p hp => ?_)
    rw [sigma_eq _ _ p.2]
    have h5 : (3 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hge p hp
    have d : 0 ≤ 1 / (((p : ℕ) : ℝ) - 1) ^ 3 := one_div_nonneg.2 (pow_nonneg (by linarith) _)
    split_ifs
    · exact le_rfl
    · linarith [(fac _ (hge p hp)).2]
  have h5 := h3.trans h4
  linarith

lemma rep (n : ℕ) (h : R n ≠ 0) :
    ∃ a b c : ℕ, IsPrimePow a ∧ IsPrimePow b ∧ IsPrimePow c ∧ a + b + c = n := by
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  split_ifs at hc with h1
  · have h2 := mul_ne_zero_iff.1 hc
    have h3 := mul_ne_zero_iff.1 h2.1
    exact ⟨a, b, c, ArithmeticFunction.vonMangoldt_ne_zero_iff.1 h3.1,
      ArithmeticFunction.vonMangoldt_ne_zero_iff.1 h3.2,
      ArithmeticFunction.vonMangoldt_ne_zero_iff.1 h2.2, h1⟩
  · exact absurd rfl hc

end W341758

open W341758 Filter Topology OMA.S_mo_341758_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_341758_c2.main := by
  refine ⟨sigma_eq, mult, S_even, S_odd, fun δ hδ hE => ?_⟩
  obtain ⟨C, hC⟩ := hE (δ / 2) (by positivity)
  have hl : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(δ / 2))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (half_pos hδ)).comp
      tendsto_natCast_atTop_atTop).const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hl.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).and (eventually_ge_atTop 1))
  refine ⟨N, fun n hn ho => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast h2
  have h3 := hC n ho
  have e : (n : ℝ) ^ (2 - δ + δ / 2) = n ^ 2 * (n : ℝ) ^ (-(δ / 2)) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hpos]; congr 1; push_cast; ring
  rw [e] at h3
  have hs := S_odd n ho
  have hsq : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have h4 := (abs_le.1 h3).1
  have h5 : C * ((n : ℝ) ^ 2 * (n : ℝ) ^ (-(δ / 2))) ≤ n ^ 2 * (1 / 4) := by
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h1.le hsq.le
  have h6 : (n : ℝ) ^ 2 / 2 * 1 ≤ n ^ 2 / 2 * S n := mul_le_mul_of_nonneg_left hs (by positivity)
  have h7 : (n : ℝ) ^ 2 / 4 ≤ R n := by linarith
  exact ⟨h7, rep n (by linarith)⟩
