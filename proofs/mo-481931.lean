import OMAStatements.S_mo_481931
import Mathlib

-- Problem: mo-481931 (statement written in this run, statements/mo-481931.lean)
-- Credit: @julianibarz

namespace OMA.Mo481931

open scoped Pointwise

-- If all maximal prime powers dividing N were small, N would divide the lcm
-- of the integers up to that bound. Chebyshev bounds the logarithm of this lcm.
lemma large_prime_power {N : ℕ} (hN : 1 < N) :
    ∃ p : ℕ, p.Prime ∧ Nat.log 2 N ≤ p ^ N.factorization p * 8 := by
  have hk : 0 < Nat.log 2 N := Nat.log_pos one_lt_two hN
  by_contra! h
  set m := Nat.log 2 N / 8 with hm
  have hdvd : N ∣ Nat.lcmUpto m :=
    (Nat.factorization_prime_le_iff_dvd (by omega) (Nat.lcmUpto_ne_zero m)).1 fun p hp => by
      rw [Nat.factorization_lcmUpto m hp]
      have := h p hp
      exact Nat.le_log_of_pow_le hp.one_lt (by omega)
  have h1 := (Nat.pow_log_le_self 2 (by omega : N ≠ 0)).trans (Nat.le_of_dvd (Nat.lcmUpto_pos m) hdvd)
  have h2 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h1)
  rw [Nat.cast_pow, Real.log_pow, ← Chebyshev.psi_eq_log_lcmUpto] at h2
  have h3 := h2.trans (Chebyshev.psi_le_const_mul_self m.cast_nonneg)
  rw [Real.log_four_eq, Nat.cast_ofNat] at h3
  have h4 : (m:ℝ) * 8 ≤ Nat.log 2 N := mod_cast Nat.div_mul_le_self _ 8
  have := Real.log_two_gt_d9
  nlinarith [mul_le_mul_of_nonneg_right h4 (Real.log_nonneg one_le_two),
    mul_nonneg m.cast_nonneg (show (0:ℝ) ≤ 6 * Real.log 2 - 4.1 by linarith),
    mul_pos (show (0:ℝ) < Nat.log 2 N from mod_cast hk) (Real.log_pos one_lt_two)]

-- A maximal disjoint packing covers the group after enlarging A to A / A.
lemma approx_tile {G : Type*} [Group G] [Finite G] {A : Set G} (hA : A.Nonempty)
    (hd : (A / A).ncard ≤ 16 * A.ncard) :
    OMA.S_mo_481931.IsApproxTiling (1 - 16⁻¹) A := by
  obtain ⟨B, hB⟩ := (Set.toFinite {B : Set G | B.PairwiseDisjoint (· • A)}).exists_maximal
    ⟨∅, Set.pairwiseDisjoint_empty⟩
  have hc : B * (A / A) = .univ := Set.eq_univ_of_forall fun x => by
    by_cases h : ∀ b ∈ B, x ≠ b → Disjoint (x • A) (b • A)
    · simpa using Set.mul_mem_mul (hB.mem_of_prop_insert (hB.1.insert h)) hA.one_mem_div
    · push Not at h
      obtain ⟨b, hb, -, h⟩ := h
      rw [Set.not_disjoint_iff_nonempty_inter, Set.smul_inter_nonempty_iff'] at h
      obtain ⟨_, c, ⟨⟨a, ha, rfl⟩, hc⟩, rfl⟩ := h
      exact ⟨b, hb, _, Set.div_mem_div ha hc, (mul_div_assoc ..).symm⟩
  refine ⟨B, hB.1, ?_⟩
  have h : Nat.card G ≤ B.ncard * (A / A).ncard := by
    rw [← Set.ncard_univ, ← hc]
    simp only [← Nat.card_coe_set_eq]
    exact Set.natCard_mul_le
  have hi : Set.InjOn (fun p : G × G => p.1 * p.2) (B ×ˢ A) := Set.pairwiseDisjoint_smul_iff.1 hB.1
  rw [← Set.image_mul_prod, hi.ncard_image, Set.ncard_prod, sub_sub_cancel, inv_mul_eq_div, div_le_iff₀ (by norm_num)]
  exact_mod_cast h.trans ((Nat.mul_le_mul_left _ hd).trans_eq (by ring))

lemma coset_count {k h : ℕ} (hh : 0 < h) (hhk : h ≤ k) :
    ∃ t, k ≤ h * t ∧ h * t ≤ 2 * k ∧ ∀ q, k ≤ h * q → t ≤ q := by
  refine ⟨k ⌈/⌉ h, le_smul_ceilDiv hh, ?_, fun q => (ceilDiv_le_iff_le_smul hh).2⟩
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact (Nat.mul_div_le _ _).trans (by omega)

-- A bounded number of left cosets gives a bounded number of double translates
-- of the subgroup in the difference set.
lemma small_subgroup_tile {G : Type*} [Group G] [Finite G] (H : Subgroup G) {k : ℕ}
    (hkG : k ≤ Nat.card G) (hH : Nat.card H ≤ k) (hD : k ≤ Nat.card H * 8) :
    ∃ A : Set G, A.ncard = k ∧ (A / A).ncard ≤ 16 * k := by
  obtain ⟨t, ht1, ht2, ht3⟩ := coset_count Nat.card_pos hH
  obtain ⟨s, -, hs⟩ := Set.exists_subset_card_eq (s := (.univ : Set (G ⧸ H)))
    ((ht3 H.index (hkG.trans_eq H.card_mul_index.symm)).trans_eq (Set.ncard_univ _).symm)
  let R := Quotient.out '' s
  have hR : (R * (H : Set G)).ncard = Nat.card H * t := by
    rw [← QuotientGroup.preimage_image_mk_eq_mul, ← Nat.card_coe_set_eq, QuotientGroup.card_preimage_mk]
    simp [R, Set.image_image, hs]
  obtain ⟨A, hA, hAk⟩ := Set.exists_subset_card_eq (ht1.trans_eq hR.symm)
  refine ⟨A, hAk, ?_⟩
  have h : A / A ⊆ R * H / R := by
    refine (Set.div_subset_div hA hA).trans_eq ?_
    rw [div_eq_mul_inv, mul_inv_rev, inv_coe_set, ← mul_assoc, mul_assoc R, coe_mul_coe, ← div_eq_mul_inv]
  calc (A / A).ncard ≤ (R * H / R).ncard := Set.ncard_le_ncard h
    _ ≤ (R * (H : Set G)).ncard * R.ncard := by
      simp only [← Nat.card_coe_set_eq]; exact Set.natCard_div_le
    _ ≤ 2 * k * 8 := Nat.mul_le_mul (hR.trans_le ht2) ((Set.ncard_image_le).trans (hs.trans_le (ht3 8 hD)))
    _ = 16 * k := by ring

-- Lift consecutive powers from the quotient. Their quotients are again such powers
-- or inverses of such powers.
lemma cyclic_quotient_tile {G : Type*} [Group G] [Finite G] (H : Subgroup G) [H.Normal] {k : ℕ}
    (hH : Nat.card H ≤ k) (g : G ⧸ H) (hg : k ≤ Nat.card H * orderOf g) :
    ∃ A : Set G, A.ncard = k ∧ (A / A).ncard ≤ 16 * k := by
  obtain ⟨t, ht1, ht2, ht3⟩ := coset_count Nat.card_pos hH
  let f : Fin t → G ⧸ H := fun i => g ^ (i : ℕ)
  have hf : f.Injective := fun i j hij => Fin.ext <|
    pow_injOn_Iio_orderOf (i.2.trans_le (ht3 _ hg)) (j.2.trans_le (ht3 _ hg)) hij
  have hS : (Set.range f).ncard = t := by rw [Set.ncard_range_of_injective hf, Nat.card_fin]
  have hT : ∀ S : Set (G ⧸ H), ((↑) ⁻¹' S : Set G).ncard = Nat.card H * S.ncard := fun S => by
    simp only [← Nat.card_coe_set_eq, QuotientGroup.card_preimage_mk]
  obtain ⟨A, hAf, hA⟩ := Set.exists_subset_card_eq
    (show k ≤ ((↑) ⁻¹' Set.range f : Set G).ncard by rwa [hT, hS])
  refine ⟨A, hA, ?_⟩
  have hr : Set.range f / Set.range f ⊆ Set.range f ∪ (Set.range f)⁻¹ := by
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    obtain h | h := le_total (j : ℕ) i
    · exact .inl ⟨⟨i - j, (Nat.sub_le ..).trans_lt i.2⟩, (pow_sub g h).trans (div_eq_mul_inv ..).symm⟩
    · exact .inr ⟨⟨j - i, (Nat.sub_le ..).trans_lt j.2⟩,
        (pow_sub g h).trans ((div_eq_mul_inv ..).symm.trans (inv_div ..).symm)⟩
  have hsub : A / A ⊆ (↑) ⁻¹' (Set.range f ∪ (Set.range f)⁻¹) :=
    Set.div_subset_iff.2 fun a ha b hb => hr (Set.div_mem_div (s := Set.range f) (t := Set.range f) (hAf ha) (hAf hb))
  refine (Set.ncard_le_ncard hsub).trans ((hT _).trans_le ?_)
  have := Set.ncard_union_le (Set.range f) (Set.range f)⁻¹
  rw [Set.ncard_inv, hS] at this
  exact (Nat.mul_le_mul_left _ this).trans (by rw [mul_add]; omega)

lemma tile_of_prime_power {G : Type*} [Group G] [Finite G] {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hkG : k ≤ Nat.card G) (hD : k ≤ p ^ (Nat.card G).factorization p * 8) :
    ∃ A : Set G, A.ncard = k ∧ (A / A).ncard ≤ 16 * k := by
  have : Fact p.Prime := ⟨hp⟩
  have hdvd := Nat.ordProj_dvd (Nat.card G) p
  by_cases hlarge : p ^ (Nat.card G).factorization p ≤ k
  · obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime p hdvd
    exact small_subgroup_tile H hkG (hH ▸ hlarge) (hH ▸ hD)
  · -- Take a subgroup H of order just below k and an element of order p in N(H) / H.
    replace hdvd : p ^ (Nat.log p k + 1) ∣ Nat.card G :=
      (pow_dvd_pow p (Nat.log_lt_of_lt_pow hk.ne' (not_le.1 hlarge))).trans hdvd
    obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime p
      ((pow_dvd_pow p (Nat.le_succ _)).trans hdvd)
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := _ ⧸ H.subgroupOf (Subgroup.normalizer H))
      p (Sylow.prime_dvd_card_quotient_normalizer hdvd hH)
    have hc : Nat.card (H.subgroupOf (Subgroup.normalizer H)) = p ^ Nat.log p k := by
      rw [← hH]; exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv
    obtain ⟨A, hA, hd⟩ := cyclic_quotient_tile (H.subgroupOf (Subgroup.normalizer H))
      (hc.trans_le (Nat.pow_log_le_self p hk.ne')) g
      (by rw [hc, hg, ← pow_succ]; exact (Nat.lt_pow_succ_log_self hp.one_lt k).le)
    have hi := Subgroup.subtype_injective (Subgroup.normalizer (H : Set G))
    refine ⟨_ '' A, (Set.ncard_image_of_injective _ hi).trans hA, ?_⟩
    rwa [← Set.image_div, Set.ncard_image_of_injective _ hi]

end OMA.Mo481931

theorem OMA.solution : type_of% @OMA.S_mo_481931.main := by
  intro ι G _ _ hG
  have hc : 0 < Real.log (Real.log 3) :=
    Real.log_pos ((Real.lt_log_iff_exp_lt three_pos).2 Real.exp_one_lt_three)
  refine ⟨1 - 16⁻¹, by norm_num, by norm_num, (Real.log (Real.log 3))⁻¹, fun i => ?_⟩
  have hn := hG i
  have hk : 0 < Nat.log 2 (Nat.card (G i)) := Nat.log_pos one_lt_two (by omega)
  obtain ⟨p, hp, hd⟩ := OMA.Mo481931.large_prime_power (N := Nat.card (G i)) (by omega)
  obtain ⟨A, hA, hdiff⟩ := OMA.Mo481931.tile_of_prime_power hp hk (Nat.log_le_self ..) hd
  refine ⟨A, OMA.Mo481931.approx_tile (Set.nonempty_of_ncard_ne_zero (by omega)) (by rwa [hA]), ?_⟩
  rw [hA, ← Real.natFloor_logb_natCast, Nat.cast_ofNat]
  have := Nat.floor_le (Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 (by omega : 1 ≤ Nat.card (G i))))
  have := Nat.lt_floor_add_one (Real.logb 2 (Nat.card (G i)))
  refine (abs_le.2 ⟨by linarith, by linarith⟩ : _ ≤ (1:ℝ)).trans ((one_le_inv_mul₀ hc).2 ?_)
  exact Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log three_pos (mod_cast hn))
