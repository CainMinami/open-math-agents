import OMAStatements.S_power_saving_bk_sets_of_kth_powers

-- Reduction power-saving-bk-sets-of-kth-powers.R1 of Must a B_k-set of k-th powers up to n^k have at most n^{1-c} elements for every k ≥ 3?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_power_saving_bk_sets_of_kth_powers_R1

open scoped BigOperators

private def kEnergy (k : ℕ) (X : Finset ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin k => X) ×ˢ Fintype.piFinset (fun _ : Fin k => X)).filter
    (fun p => ∑ i : Fin k, (p.1 i) ^ k = ∑ i : Fin k, (p.2 i) ^ k)).card

private noncomputable def expSum (k : ℕ) (X : Finset ℕ) (θ : ℝ) : ℂ :=
  ∑ x ∈ X, Complex.exp (2 * Real.pi * Complex.I * ((x ^ k : ℕ) : ℂ) * θ)

private lemma pow_inj_of_pos {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (fun x : ℕ => x ^ k) :=
  Nat.pow_left_injective (by omega)

private lemma isBkSet_subset {k : ℕ} {A B : Finset ℕ} (hBA : B ⊆ A)
    (hA : OMA.S_power_saving_bk_sets_of_kth_powers.IsBkSet k A) :
    OMA.S_power_saving_bk_sets_of_kth_powers.IsBkSet k B :=
  fun a b ha hb hsum => hA a b (fun i => hBA (ha i)) (fun i => hBA (hb i)) hsum

private lemma rootSet_spec {k n : ℕ} (hk : 1 ≤ k) {A : Finset ℕ}
    (hA : A ⊆ OMA.S_power_saving_bk_sets_of_kth_powers.P k n) :
    ∃ X : Finset ℕ, X ⊆ Finset.Icc 1 n ∧ X.image (fun x => x ^ k) = A ∧ X.card = A.card := by
  refine ⟨(Finset.Icc 1 n).filter (fun x => x ^ k ∈ A), Finset.filter_subset _ _, ?_, ?_⟩
  · ext y
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxA⟩, rfl⟩
      exact hxA
    · intro hyA
      have hyP := hA hyA
      simp only [OMA.S_power_saving_bk_sets_of_kth_powers.P, Finset.mem_image] at hyP
      rcases hyP with ⟨x, hxI, rfl⟩
      exact ⟨x, ⟨hxI, hyA⟩, rfl⟩
  · have himg : ((Finset.Icc 1 n).filter (fun x => x ^ k ∈ A)).image (fun x => x ^ k) = A := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hxA⟩, rfl⟩
        exact hxA
      · intro hyA
        have hyP := hA hyA
        simp only [OMA.S_power_saving_bk_sets_of_kth_powers.P, Finset.mem_image] at hyP
        rcases hyP with ⟨x, hxI, rfl⟩
        exact ⟨x, ⟨hxI, hyA⟩, rfl⟩
    conv_rhs => rw [← himg]
    exact (Finset.card_image_of_injective _ (pow_inj_of_pos hk)).symm

private lemma multiset_map_cancel {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {s t : Multiset α}
    (h : s.map f = t.map f) : s = t := by
  ext a
  have hcnt : ∀ u : Multiset α, Multiset.count (f a) (u.map f) = Multiset.count a u := by
    intro u
    rw [Multiset.count_map, Multiset.count_eq_card_filter_eq]
    congr 1
    exact Multiset.filter_congr fun x _ => by simp [hf.eq_iff]
  rw [← hcnt s, ← hcnt t, h]

private lemma isBkSet_scale_div {k d : ℕ} (hd : 1 ≤ d) {X : Finset ℕ}
    (hX : OMA.S_power_saving_bk_sets_of_kth_powers.IsBkSet k (X.image (fun x => x ^ k))) :
    OMA.S_power_saving_bk_sets_of_kth_powers.IsBkSet k
      (((X.filter (fun x => d ∣ x)).image (fun x => x / d)).image (fun u => u ^ k)) := by
  intro a b ha hb hsum
  have hdk_pos : d ^ k ≠ 0 := pow_ne_zero k (by omega)
  have hmem : ∀ {y : ℕ},
      y ∈ ((X.filter (fun x => d ∣ x)).image (fun x => x / d)).image (fun u => u ^ k) →
      d ^ k * y ∈ X.image (fun x => x ^ k) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_filter.mp hx with ⟨hxX, hdx⟩
    refine Finset.mem_image.mpr ⟨x, hxX, ?_⟩
    rw [← mul_pow, Nat.mul_div_cancel' hdx]
  have ha' : ∀ i : Fin k, d ^ k * a i ∈ X.image (fun x => x ^ k) := fun i => hmem (ha i)
  have hb' : ∀ i : Fin k, d ^ k * b i ∈ X.image (fun x => x ^ k) := fun i => hmem (hb i)
  have hsum' : (∑ i : Fin k, d ^ k * a i) = ∑ i : Fin k, d ^ k * b i := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, hsum]
  have hmap := hX (fun i => d ^ k * a i) (fun i => d ^ k * b i) ha' hb' hsum'
  have hmap' : (Multiset.map a Finset.univ.val).map (fun y => d ^ k * y) =
      (Multiset.map b Finset.univ.val).map (fun y => d ^ k * y) := by
    simpa [Multiset.map_map, Function.comp_def] using hmap
  exact multiset_map_cancel (mul_right_injective₀ hdk_pos) hmap'

private lemma exists_perm_of_map_eq {k : ℕ} {a b : Fin k → ℕ}
    (h : Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val) :
    ∃ σ : Equiv.Perm (Fin k), b = a ∘ σ := by
  have hcard : ∀ y : ℕ, Fintype.card {i : Fin k // b i = y} =
      Fintype.card {i : Fin k // a i = y} := by
    intro y
    have h1 : Fintype.card {i : Fin k // b i = y} =
        Multiset.count y (Multiset.map b Finset.univ.val) := by
      rw [Fintype.card_subtype, Multiset.count_map]
      simp [Finset.card_def, Finset.filter_val, eq_comm]
    have h2 : Fintype.card {i : Fin k // a i = y} =
        Multiset.count y (Multiset.map a Finset.univ.val) := by
      rw [Fintype.card_subtype, Multiset.count_map]
      simp [Finset.card_def, Finset.filter_val, eq_comm]
    rw [h1, h2, h]
  let f : ∀ y : ℕ, {i : Fin k // b i = y} ≃ {i : Fin k // a i = y} :=
    fun y => Fintype.equivOfCardEq (hcard y)
  let σ : Equiv.Perm (Fin k) :=
    ((Equiv.sigmaFiberEquiv b).symm.trans (Equiv.sigmaCongrRight f)).trans
      (Equiv.sigmaFiberEquiv a)
  refine ⟨σ, ?_⟩
  funext i
  change b i = a ((f (b i) ⟨i, rfl⟩).1)
  exact (f (b i) ⟨i, rfl⟩).2.symm

private lemma kEnergy_le_factorial_mul_pow {k : ℕ} (hk : 1 ≤ k) {X : Finset ℕ}
    (hX : OMA.S_power_saving_bk_sets_of_kth_powers.IsBkSet k (X.image (fun x => x ^ k))) :
    kEnergy k X ≤ k.factorial * X.card ^ k := by
  classical
  let P := Fintype.piFinset (fun _ : Fin k => X)
  let cover : Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
    P.biUnion (fun a =>
      (Finset.univ : Finset (Equiv.Perm (Fin k))).image (fun σ : Equiv.Perm (Fin k) => (a, a ∘ σ)))
  have hsub :
      (P ×ˢ P).filter (fun p => ∑ i : Fin k, (p.1 i) ^ k = ∑ i : Fin k, (p.2 i) ^ k) ⊆ cover := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpPP, hsum⟩
    rcases Finset.mem_product.mp hpPP with ⟨hp1, hp2⟩
    have ha : ∀ i : Fin k, (p.1 i) ^ k ∈ X.image (fun x => x ^ k) := fun i =>
      Finset.mem_image_of_mem _ ((Fintype.mem_piFinset.mp hp1) i)
    have hb : ∀ i : Fin k, (p.2 i) ^ k ∈ X.image (fun x => x ^ k) := fun i =>
      Finset.mem_image_of_mem _ ((Fintype.mem_piFinset.mp hp2) i)
    have hpow_map := hX (fun i => (p.1 i) ^ k) (fun i => (p.2 i) ^ k) ha hb hsum
    have hmap : Multiset.map p.1 Finset.univ.val = Multiset.map p.2 Finset.univ.val := by
      apply multiset_map_cancel (pow_inj_of_pos hk)
      simpa [Multiset.map_map, Function.comp_def] using hpow_map
    rcases exists_perm_of_map_eq hmap with ⟨σ, hσ⟩
    refine Finset.mem_biUnion.mpr ⟨p.1, hp1, ?_⟩
    refine Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, ?_⟩
    cases p
    simp only at hσ
    simp [hσ]
  have hle : kEnergy k X ≤ cover.card := Finset.card_le_card hsub
  have hcov : cover.card ≤ ∑ _a ∈ P, k.factorial := by
    calc
      cover.card ≤ ∑ a ∈ P,
          ((Finset.univ : Finset (Equiv.Perm (Fin k))).image
            (fun σ : Equiv.Perm (Fin k) => (a, a ∘ σ))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ P, (Finset.univ : Finset (Equiv.Perm (Fin k))).card := by
        gcongr
        exact Finset.card_image_le
      _ = ∑ _a ∈ P, k.factorial := by
        simp [Fintype.card_perm]
  calc
    kEnergy k X ≤ cover.card := hle
    _ ≤ ∑ _a ∈ P, k.factorial := hcov
    _ = P.card * k.factorial := by rw [Finset.sum_const, smul_eq_mul]
    _ = X.card ^ k * k.factorial := by
      rw [Fintype.card_piFinset_const]
    _ = k.factorial * X.card ^ k := mul_comm _ _

private lemma integral_exp_two_pi_I_int (m : ℤ) :
    (∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * θ)) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [if_neg hm]
    set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hmC
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (c * (1 : ℝ)) = 1 := by
      have hmul : c * (1 : ℝ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [c]
        push_cast
        ring
      rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
    have h0 : Complex.exp (c * (0 : ℝ)) = 1 := by simp
    rw [h1, h0, sub_self, zero_div]

private lemma norm_pow_two_mul_eq_re (z : ℂ) (k : ℕ) :
    ‖z‖ ^ (2 * k) = (z ^ k * (starRingEnd ℂ z) ^ k).re := by
  have h1 : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : z ^ k * (starRingEnd ℂ z) ^ k = ((‖z‖ ^ (2 * k) : ℝ) : ℂ) := by
    rw [← mul_pow, h1, ← Complex.ofReal_pow, ← pow_mul]
  rw [h2, Complex.ofReal_re]

private lemma conj_expSum (k : ℕ) (X : Finset ℕ) (θ : ℝ) :
    starRingEnd ℂ (expSum k X θ) =
      ∑ x ∈ X, Complex.exp (-(2 * Real.pi * Complex.I * ((x ^ k : ℕ) : ℂ) * θ)) := by
  unfold expSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

private lemma expSum_pow_mul_conj_pow (k : ℕ) (X : Finset ℕ) (θ : ℝ) :
    expSum k X θ ^ k * (starRingEnd ℂ (expSum k X θ)) ^ k =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin k => X) ×ˢ Fintype.piFinset (fun _ : Fin k => X),
        Complex.exp (2 * Real.pi * Complex.I *
          ((((∑ i : Fin k, (p.1 i) ^ k : ℕ) : ℤ) - ((∑ i : Fin k, (p.2 i) ^ k : ℕ) : ℤ) : ℤ) : ℂ) *
            θ) := by
  rw [conj_expSum]
  unfold expSum
  rw [Finset.sum_pow', Finset.sum_pow', Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Int.cast_sub,
    Nat.cast_sum, Int.cast_sum, Int.cast_natCast]
  ring

private lemma integral_norm_expSum_pow_eq_kEnergy (k : ℕ) (X : Finset ℕ) :
    (∫ θ in (0 : ℝ)..1, ‖expSum k X θ‖ ^ (2 * k)) = (kEnergy k X : ℝ) := by
  have hrew : ∀ θ : ℝ, ‖expSum k X θ‖ ^ (2 * k) =
      Complex.reCLM (expSum k X θ ^ k * (starRingEnd ℂ (expSum k X θ)) ^ k) :=
    fun θ => norm_pow_two_mul_eq_re (expSum k X θ) k
  simp_rw [hrew]
  have hcont_exp : Continuous (fun θ : ℝ => expSum k X θ) := by
    unfold expSum
    refine continuous_finsetSum _ fun x _ => ?_
    exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hcont : Continuous (fun θ : ℝ => expSum k X θ ^ k * (starRingEnd ℂ (expSum k X θ)) ^ k) :=
    (hcont_exp.pow k).mul ((Complex.continuous_conj.comp hcont_exp).pow k)
  rw [Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 1)]
  simp_rw [expSum_pow_mul_conj_pow]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [integral_exp_two_pi_I_int]
    rw [map_sum]
    have hite : ∀ p : (Fin k → ℕ) × (Fin k → ℕ),
        Complex.reCLM
          (if (((∑ i : Fin k, (p.1 i) ^ k : ℕ) : ℤ) - ((∑ i : Fin k, (p.2 i) ^ k : ℕ) : ℤ)) = 0
            then (1 : ℂ) else 0) =
          if ∑ i : Fin k, (p.1 i) ^ k = ∑ i : Fin k, (p.2 i) ^ k then (1 : ℝ) else 0 := by
      intro p
      have heq :
          ((((∑ i : Fin k, (p.1 i) ^ k : ℕ) : ℤ) - ((∑ i : Fin k, (p.2 i) ^ k : ℕ) : ℤ)) = 0) ↔
            (∑ i : Fin k, (p.1 i) ^ k = ∑ i : Fin k, (p.2 i) ^ k) := by
        rw [sub_eq_zero]
        exact Int.ofNat_inj
      by_cases h : ∑ i : Fin k, (p.1 i) ^ k = ∑ i : Fin k, (p.2 i) ^ k
      · rw [if_pos (heq.mpr h), if_pos h]
        simp
      · rw [if_neg (mt heq.mp h), if_neg h]
        simp
    simp_rw [hite, Finset.sum_boole]
    rfl
  · intro p _
    exact (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1

private lemma integral_norm_expSum_pow_le {k : ℕ} (hk : 1 ≤ k) {X : Finset ℕ}
    (hX : OMA.S_power_saving_bk_sets_of_kth_powers.IsBkSet k (X.image (fun x => x ^ k))) :
    (∫ θ in (0 : ℝ)..1, ‖expSum k X θ‖ ^ (2 * k)) ≤ (k.factorial : ℝ) * (X.card : ℝ) ^ k := by
  rw [integral_norm_expSum_pow_eq_kEnergy]
  exact_mod_cast kEnergy_le_factorial_mul_pow hk hX

private lemma dyadic_all_M {k : ℕ} (hk : 1 ≤ k)
    (hdyad : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ,
      ∀ M : ℕ, M₀ ≤ M → ∀ X : Finset ℕ,
        (∀ x ∈ X, M < x ∧ x ≤ 2 * M ∧ Squarefree x ∧ Nat.Coprime x 6) →
        OMA.S_power_saving_bk_sets_of_kth_powers.IsBkSet k (X.image (fun x => x ^ k)) →
        (∫ θ in (0 : ℝ)..1, ‖expSum k X θ‖ ^ (2 * k)) ≤
          (k.factorial : ℝ) * (X.card : ℝ) ^ k →
        (X.card : ℝ) ≤ C * (M : ℝ) ^ (1 - c)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ M : ℕ, 1 ≤ M → ∀ X : Finset ℕ,
        (∀ x ∈ X, M < x ∧ x ≤ 2 * M ∧ Squarefree x ∧ Nat.Coprime x 6) →
        OMA.S_power_saving_bk_sets_of_kth_powers.IsBkSet k (X.image (fun x => x ^ k)) →
        (X.card : ℝ) ≤ C * (M : ℝ) ^ (1 - c) := by
  rcases hdyad with ⟨c₀, hc₀, C₀, hC₀, M₀, hbound⟩
  let c : ℝ := min c₀ (1 / 4)
  have hc_pos : 0 < c := lt_min hc₀ (by norm_num)
  have hc_le_quarter : c ≤ 1 / 4 := min_le_right _ _
  have hc_le_c₀ : c ≤ c₀ := min_le_left _ _
  let C : ℝ := max C₀ (2 * (M₀ : ℝ) + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  refine ⟨c, hc_pos, hc_le_quarter, C, hC_pos, ?_⟩
  intro M hM X hXmem hXbk
  have hM_ge_one : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h1mc_nonneg : 0 ≤ 1 - c := by linarith
  by_cases hbig : M₀ ≤ M
  · have h1 := hbound M hbig X hXmem hXbk (integral_norm_expSum_pow_le hk hXbk)
    have hpow : (M : ℝ) ^ (1 - c₀) ≤ (M : ℝ) ^ (1 - c) :=
      Real.rpow_le_rpow_of_exponent_le hM_ge_one (by linarith)
    calc
      (X.card : ℝ) ≤ C₀ * (M : ℝ) ^ (1 - c₀) := h1
      _ ≤ C₀ * (M : ℝ) ^ (1 - c) :=
        mul_le_mul_of_nonneg_left hpow (le_of_lt hC₀)
      _ ≤ C * (M : ℝ) ^ (1 - c) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
  · have hXsub : X ⊆ Finset.Ioc M (2 * M) := fun x hx =>
      Finset.mem_Ioc.mpr ⟨(hXmem x hx).1, (hXmem x hx).2.1⟩
    have hcard_le : X.card ≤ M := by
      calc
        X.card ≤ (Finset.Ioc M (2 * M)).card := Finset.card_le_card hXsub
        _ = 2 * M - M := Nat.card_Ioc M (2 * M)
        _ = M := by omega
    have hM_lt : (M : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (show M ≤ M₀ by omega)
    have hpow_ge : (1 : ℝ) ≤ (M : ℝ) ^ (1 - c) := Real.one_le_rpow hM_ge_one h1mc_nonneg
    calc
      (X.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcard_le
      _ ≤ 2 * (M₀ : ℝ) + 1 := by linarith
      _ ≤ C := le_max_right _ _
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (M : ℝ) ^ (1 - c) := mul_le_mul_of_nonneg_left hpow_ge (le_of_lt hC_pos)

private lemma full_range_of_dyadic {k : ℕ} {c C₁ : ℝ}
    (hc_pos : 0 < c) (hc_le : c ≤ 1 / 4) (hC₁ : 0 < C₁)
    (hdyad : ∀ M : ℕ, 1 ≤ M → ∀ X : Finset ℕ,
      (∀ x ∈ X, M < x ∧ x ≤ 2 * M ∧ Squarefree x ∧ Nat.Coprime x 6) →
      OMA.S_power_saving_bk_sets_of_kth_powers.IsBkSet k (X.image (fun x => x ^ k)) →
      (X.card : ℝ) ≤ C₁ * (M : ℝ) ^ (1 - c)) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ m : ℕ, 1 ≤ m → ∀ X : Finset ℕ,
        X ⊆ Finset.Icc 1 m →
        (∀ x ∈ X, Squarefree x ∧ Nat.Coprime x 6) →
        OMA.S_power_saving_bk_sets_of_kth_powers.IsBkSet k (X.image (fun x => x ^ k)) →
        (X.card : ℝ) ≤ C₂ * (m : ℝ) ^ (1 - c) := by
  let q : ℝ := (2 : ℝ) ^ (1 - c)
  have h1mc_pos : 0 < 1 - c := by linarith
  have hq_gt : 1 < q := Real.one_lt_rpow (by norm_num) h1mc_pos
  have hq_sub_pos : 0 < q - 1 := sub_pos.mpr hq_gt
  let C₂ : ℝ := 1 + C₁ * (q / (q - 1))
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨C₂, hC₂_pos, ?_⟩
  intro m hm X hXm hXprop hXbk
  let L : ℕ := Nat.log 2 m
  let shell : ℕ → Finset ℕ := fun j => X.filter (fun x => 2 ^ j < x ∧ x ≤ 2 * 2 ^ j)
  have hcover : X ⊆ insert 1 ((Finset.range (L + 1)).biUnion shell) := by
    intro x hx
    have hxI := Finset.mem_Icc.mp (hXm hx)
    by_cases hx1 : x = 1
    · exact Finset.mem_insert.mpr (Or.inl hx1)
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      have hx2 : 2 ≤ x := by omega
      let j : ℕ := Nat.log 2 (x - 1)
      have hj_le : j ≤ L := Nat.log_mono_right (by omega)
      have hj_mem : j ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
      have hpow_le : 2 ^ j ≤ x - 1 := Nat.pow_log_le_self 2 (by omega)
      have hlt_pow : x - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (x - 1)
      have h2j : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      refine Finset.mem_biUnion.mpr ⟨j, hj_mem, Finset.mem_filter.mpr ⟨hx, ?_, ?_⟩⟩
      · omega
      · omega
  have hcard_le : X.card ≤ 1 + ∑ j ∈ Finset.range (L + 1), (shell j).card := by
    calc
      X.card ≤ (insert 1 ((Finset.range (L + 1)).biUnion shell)).card :=
        Finset.card_le_card hcover
      _ ≤ 1 + ((Finset.range (L + 1)).biUnion shell).card := by
        have h := Finset.card_insert_le 1 ((Finset.range (L + 1)).biUnion shell)
        omega
      _ ≤ 1 + ∑ j ∈ Finset.range (L + 1), (shell j).card := by
        gcongr
        exact Finset.card_biUnion_le
  have hshell_bound : ∀ j : ℕ, ((shell j).card : ℝ) ≤ C₁ * q ^ j := by
    intro j
    have hM_pos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
    have hmem : ∀ x ∈ shell j, 2 ^ j < x ∧ x ≤ 2 * 2 ^ j ∧ Squarefree x ∧ Nat.Coprime x 6 := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxX, h1, h2⟩
      exact ⟨h1, h2, (hXprop x hxX).1, (hXprop x hxX).2⟩
    have hbk : OMA.S_power_saving_bk_sets_of_kth_powers.IsBkSet k
        ((shell j).image (fun x => x ^ k)) :=
      isBkSet_subset (Finset.image_subset_image (Finset.filter_subset _ _)) hXbk
    have hstep := hdyad (2 ^ j) hM_pos (shell j) hmem hbk
    have hpow_eq : ((2 ^ j : ℕ) : ℝ) ^ (1 - c) = q ^ j := by
      dsimp only [q]
      push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring_nf
    rw [← hpow_eq]
    exact hstep
  have hsum_le : (∑ j ∈ Finset.range (L + 1), ((shell j).card : ℝ)) ≤
      C₁ * (q / (q - 1)) * (m : ℝ) ^ (1 - c) := by
    have hgeom : (∑ j ∈ Finset.range (L + 1), q ^ j) ≤ (q / (q - 1)) * q ^ L := by
      rw [geom_sum_eq (ne_of_gt hq_gt)]
      have hnum : q ^ (L + 1) - 1 ≤ q ^ (L + 1) := by linarith
      calc
        (q ^ (L + 1) - 1) / (q - 1) ≤ q ^ (L + 1) / (q - 1) :=
          div_le_div_of_nonneg_right hnum (le_of_lt hq_sub_pos)
        _ = (q / (q - 1)) * q ^ L := by
          rw [pow_succ']
          ring
    have hqL_le : q ^ L ≤ (m : ℝ) ^ (1 - c) := by
      have h2L : (2 ^ L : ℕ) ≤ m := Nat.pow_log_le_self 2 (by omega)
      have h2L_real : ((2 ^ L : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2L
      have hqL_eq : q ^ L = ((2 ^ L : ℕ) : ℝ) ^ (1 - c) := by
        dsimp only [q]
        push_cast
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        ring_nf
      rw [hqL_eq]
      exact Real.rpow_le_rpow (by positivity) h2L_real (le_of_lt h1mc_pos)
    calc
      (∑ j ∈ Finset.range (L + 1), ((shell j).card : ℝ)) ≤
          ∑ j ∈ Finset.range (L + 1), C₁ * q ^ j :=
        Finset.sum_le_sum fun j _ => hshell_bound j
      _ = C₁ * ∑ j ∈ Finset.range (L + 1), q ^ j := by rw [← Finset.mul_sum]
      _ ≤ C₁ * ((q / (q - 1)) * q ^ L) :=
        mul_le_mul_of_nonneg_left hgeom (le_of_lt hC₁)
      _ = C₁ * (q / (q - 1)) * q ^ L := by ring
      _ ≤ C₁ * (q / (q - 1)) * (m : ℝ) ^ (1 - c) :=
        mul_le_mul_of_nonneg_left hqL_le (by positivity)
  have hm_pow_ge : (1 : ℝ) ≤ (m : ℝ) ^ (1 - c) :=
    Real.one_le_rpow (by exact_mod_cast hm) (le_of_lt h1mc_pos)
  calc
    (X.card : ℝ) ≤ (1 : ℝ) + ∑ j ∈ Finset.range (L + 1), ((shell j).card : ℝ) := by
      exact_mod_cast hcard_le
    _ ≤ (m : ℝ) ^ (1 - c) + C₁ * (q / (q - 1)) * (m : ℝ) ^ (1 - c) := by linarith
    _ = C₂ * (m : ℝ) ^ (1 - c) := by
      dsimp only [C₂]
      ring

private lemma squarefree_div_gcd_six {x : ℕ} (hsq : Squarefree x) :
    Squarefree (x / Nat.gcd x 6) ∧ Nat.Coprime (x / Nat.gcd x 6) 6 := by
  set d : ℕ := Nat.gcd x 6
  have hdx : d ∣ x := Nat.gcd_dvd_left x 6
  have hmul : d * (x / d) = x := Nat.mul_div_cancel' hdx
  refine ⟨hsq.squarefree_of_dvd ⟨d, by rw [mul_comm, hmul]⟩, ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  rcases Nat.exists_prime_and_dvd hne with ⟨p, hp, hpg⟩
  have hpu : p ∣ x / d := dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hp6 : p ∣ 6 := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hpx : p ∣ x := dvd_trans hpu ⟨d, by rw [mul_comm, hmul]⟩
  have hpd : p ∣ d := Nat.dvd_gcd hpx hp6
  have hpp : p * p ∣ x := by
    rw [← hmul]
    exact mul_dvd_mul hpd hpu
  exact hp.not_isUnit (hsq p hpp)

private lemma gcd_six_mem (x : ℕ) : Nat.gcd x 6 ∈ ({1, 2, 3, 6} : Finset ℕ) := by
  have hdvd : Nat.gcd x 6 ∣ 6 := Nat.gcd_dvd_right x 6
  have hle : Nat.gcd x 6 ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
  have hpos : 0 < Nat.gcd x 6 := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  set d := Nat.gcd x 6
  interval_cases d <;> simp_all

private lemma squarefree_of_coprime6 {k : ℕ} {c C₂ : ℝ} (hC₂ : 0 < C₂)
    (hcop : ∀ m : ℕ, 1 ≤ m → ∀ X : Finset ℕ,
      X ⊆ Finset.Icc 1 m →
      (∀ x ∈ X, Squarefree x ∧ Nat.Coprime x 6) →
      OMA.S_power_saving_bk_sets_of_kth_powers.IsBkSet k (X.image (fun x => x ^ k)) →
      (X.card : ℝ) ≤ C₂ * (m : ℝ) ^ (1 - c)) :
    ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ m : ℕ, 1 ≤ m → ∀ X : Finset ℕ,
        X ⊆ Finset.Icc 1 m →
        (∀ x ∈ X, Squarefree x) →
        OMA.S_power_saving_bk_sets_of_kth_powers.IsBkSet k (X.image (fun x => x ^ k)) →
        (X.card : ℝ) ≤ C₃ * (m : ℝ) ^ (1 - c) := by
  refine ⟨4 * C₂, by positivity, ?_⟩
  intro m hm X hXm hXsq hXbk
  let divs : Finset ℕ := {1, 2, 3, 6}
  let fiber : ℕ → Finset ℕ := fun d => X.filter (fun x => Nat.gcd x 6 = d)
  have hcover : X ⊆ divs.biUnion fiber := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨Nat.gcd x 6, gcd_six_mem x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hcard : X.card ≤ ∑ d ∈ divs, (fiber d).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hfiber_le : ∀ d ∈ divs, ((fiber d).card : ℝ) ≤ C₂ * (m : ℝ) ^ (1 - c) := by
    intro d hd
    have hd_pos : 1 ≤ d := by
      simp only [divs, Finset.mem_insert, Finset.mem_singleton] at hd
      omega
    let Y : Finset ℕ := (fiber d).image (fun x => x / d)
    have hYcard : Y.card = (fiber d).card := by
      refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      have hdx : d ∣ x := hx'.2 ▸ Nat.gcd_dvd_left x 6
      have hdy : d ∣ y := hy'.2 ▸ Nat.gcd_dvd_left y 6
      calc
        x = d * (x / d) := (Nat.mul_div_cancel' hdx).symm
        _ = d * (y / d) := by rw [hxy]
        _ = y := Nat.mul_div_cancel' hdy
    have hYm : Y ⊆ Finset.Icc 1 m := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxX, hgcd⟩
      have hxI := Finset.mem_Icc.mp (hXm hxX)
      have hdx : d ∣ x := hgcd ▸ Nat.gcd_dvd_left x 6
      have hmul : d * (x / d) = x := Nat.mul_div_cancel' hdx
      have hu_pos : 1 ≤ x / d := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hzero => by
        rw [hzero, mul_zero] at hmul
        omega)
      exact Finset.mem_Icc.mpr ⟨hu_pos, (Nat.div_le_self x d).trans hxI.2⟩
    have hYprop : ∀ u ∈ Y, Squarefree u ∧ Nat.Coprime u 6 := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxX, hgcd⟩
      rw [← hgcd]
      exact squarefree_div_gcd_six (hXsq x hxX)
    have hYsub : Y ⊆ (X.filter (fun x => d ∣ x)).image (fun x => x / d) := by
      refine Finset.image_subset_image fun x hx => ?_
      rcases Finset.mem_filter.mp hx with ⟨hxX, hgcd⟩
      exact Finset.mem_filter.mpr ⟨hxX, hgcd ▸ Nat.gcd_dvd_left x 6⟩
    have hYbk : OMA.S_power_saving_bk_sets_of_kth_powers.IsBkSet k
        (Y.image (fun u => u ^ k)) :=
      isBkSet_subset (Finset.image_subset_image hYsub) (isBkSet_scale_div hd_pos hXbk)
    rw [← hYcard]
    exact hcop m hm Y hYm hYprop hYbk
  calc
    (X.card : ℝ) ≤ ∑ d ∈ divs, ((fiber d).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _d ∈ divs, C₂ * (m : ℝ) ^ (1 - c) := Finset.sum_le_sum hfiber_le
    _ = (divs.card : ℝ) * (C₂ * (m : ℝ) ^ (1 - c)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = 4 * C₂ * (m : ℝ) ^ (1 - c) := by
      have hdivs : divs.card = 4 := by decide
      rw [hdivs]
      ring

private lemma all_of_squarefree {k : ℕ} {c C₃ : ℝ}
    (hc_pos : 0 < c) (hc_le : c ≤ 1 / 4) (hC₃ : 0 < C₃)
    (hsq : ∀ m : ℕ, 1 ≤ m → ∀ X : Finset ℕ,
      X ⊆ Finset.Icc 1 m →
      (∀ x ∈ X, Squarefree x) →
      OMA.S_power_saving_bk_sets_of_kth_powers.IsBkSet k (X.image (fun x => x ^ k)) →
      (X.card : ℝ) ≤ C₃ * (m : ℝ) ^ (1 - c)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ∀ X : Finset ℕ,
        X ⊆ Finset.Icc 1 n →
        OMA.S_power_saving_bk_sets_of_kth_powers.IsBkSet k (X.image (fun x => x ^ k)) →
        (X.card : ℝ) ≤ C * (n : ℝ) ^ (1 - c) := by
  let p : ℝ := 2 - 2 * c
  have hp_gt : 1 < p := by dsimp only [p]; linarith
  have hsumm : Summable (fun s : ℕ => ((s : ℝ) ^ p)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hp_gt
  let Z : ℝ := ∑' s : ℕ, ((s : ℝ) ^ p)⁻¹
  have hZ_ge_one : 1 ≤ Z := by
    have hle := hsumm.le_tsum (1 : ℕ) (fun s _ => by positivity)
    simpa using hle
  have hZ_pos : 0 < Z := by linarith
  refine ⟨C₃ * Z, mul_pos hC₃ hZ_pos, ?_⟩
  intro n hn X hXn hXbk
  let Y : ℕ → Finset ℕ := fun s =>
    ((X.filter (fun x => s ^ 2 ∣ x)).image (fun x => x / s ^ 2)).filter Squarefree
  have hcover : X ⊆ (Finset.Icc 1 n).biUnion (fun s => (Y s).image (fun u => s ^ 2 * u)) := by
    intro x hx
    have hxI := Finset.mem_Icc.mp (hXn hx)
    rcases Nat.sq_mul_squarefree x with ⟨u, s, hsu, hu_sq⟩
    have hs_pos : 1 ≤ s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      rw [hs0] at hsu
      simp at hsu
      omega
    have hu_pos : 1 ≤ u := by
      by_contra h0
      have hu0 : u = 0 := by omega
      rw [hu0, mul_zero] at hsu
      omega
    have hs_le : s ≤ n := by
      have h1 : s ≤ s ^ 2 := by nlinarith
      have h2 : s ^ 2 ≤ s ^ 2 * u := Nat.le_mul_of_pos_right _ (by omega)
      omega
    refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨hs_pos, hs_le⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨u, ?_, hsu⟩
    refine Finset.mem_filter.mpr ⟨?_, hu_sq⟩
    refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, ⟨u, hsu.symm⟩⟩, ?_⟩
    rw [← hsu]
    exact Nat.mul_div_right u (by positivity)
  have hcard : X.card ≤ ∑ s ∈ Finset.Icc 1 n, (Y s).card := by
    calc
      X.card ≤ ((Finset.Icc 1 n).biUnion (fun s => (Y s).image (fun u => s ^ 2 * u))).card :=
        Finset.card_le_card hcover
      _ ≤ ∑ s ∈ Finset.Icc 1 n, ((Y s).image (fun u => s ^ 2 * u)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ s ∈ Finset.Icc 1 n, (Y s).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le
  have hY_le : ∀ s ∈ Finset.Icc 1 n,
      ((Y s).card : ℝ) ≤ C₃ * (n : ℝ) ^ (1 - c) * ((s : ℝ) ^ p)⁻¹ := by
    intro s hs
    have hsI := Finset.mem_Icc.mp hs
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    have h1mc_nonneg : 0 ≤ 1 - c := by linarith
    by_cases hm : 1 ≤ n / s ^ 2
    · have hYm : Y s ⊆ Finset.Icc 1 (n / s ^ 2) := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huimg, _⟩
        rcases Finset.mem_image.mp huimg with ⟨x, hx, rfl⟩
        rcases Finset.mem_filter.mp hx with ⟨hxX, hdvd⟩
        have hxI := Finset.mem_Icc.mp (hXn hxX)
        have hmul : s ^ 2 * (x / s ^ 2) = x := Nat.mul_div_cancel' hdvd
        have hu_pos : 1 ≤ x / s ^ 2 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hzero => by
          rw [hzero, mul_zero] at hmul
          omega)
        exact Finset.mem_Icc.mpr ⟨hu_pos, Nat.div_le_div_right hxI.2⟩
      have hYsq : ∀ u ∈ Y s, Squarefree u := fun u hu => (Finset.mem_filter.mp hu).2
      have hYbk : OMA.S_power_saving_bk_sets_of_kth_powers.IsBkSet k
          ((Y s).image (fun u => u ^ k)) := by
        have hs2_pos : 1 ≤ s ^ 2 := by nlinarith [hsI.1]
        exact isBkSet_subset (Finset.image_subset_image (Finset.filter_subset _ _))
          (isBkSet_scale_div hs2_pos hXbk)
      have hstep := hsq (n / s ^ 2) hm (Y s) hYm hYsq hYbk
      have hdiv_le : ((n / s ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) / ((s : ℝ) ^ 2) := by
        have h := Nat.cast_div_le (α := ℝ) (m := n) (n := s ^ 2)
        simpa using h
      have hpow_le : ((n / s ^ 2 : ℕ) : ℝ) ^ (1 - c) ≤
          (n : ℝ) ^ (1 - c) * ((s : ℝ) ^ p)⁻¹ := by
        calc
          ((n / s ^ 2 : ℕ) : ℝ) ^ (1 - c) ≤ ((n : ℝ) / ((s : ℝ) ^ 2)) ^ (1 - c) :=
            Real.rpow_le_rpow (by positivity) hdiv_le h1mc_nonneg
          _ = (n : ℝ) ^ (1 - c) / ((s : ℝ) ^ 2) ^ (1 - c) :=
            Real.div_rpow (by positivity) (by positivity) _
          _ = (n : ℝ) ^ (1 - c) / (s : ℝ) ^ p := by
            congr 1
            rw [← Real.rpow_natCast (s : ℝ) 2, ← Real.rpow_mul (le_of_lt hs_pos)]
            congr 1
            dsimp only [p]
            push_cast
            ring
          _ = (n : ℝ) ^ (1 - c) * ((s : ℝ) ^ p)⁻¹ := div_eq_mul_inv _ _
      calc
        ((Y s).card : ℝ) ≤ C₃ * ((n / s ^ 2 : ℕ) : ℝ) ^ (1 - c) := hstep
        _ ≤ C₃ * ((n : ℝ) ^ (1 - c) * ((s : ℝ) ^ p)⁻¹) :=
          mul_le_mul_of_nonneg_left hpow_le (le_of_lt hC₃)
        _ = C₃ * (n : ℝ) ^ (1 - c) * ((s : ℝ) ^ p)⁻¹ := by ring
    · have hYempty : Y s = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huimg, _⟩
        rcases Finset.mem_image.mp huimg with ⟨x, hx, rfl⟩
        rcases Finset.mem_filter.mp hx with ⟨hxX, hdvd⟩
        have hxI := Finset.mem_Icc.mp (hXn hxX)
        have hmul : s ^ 2 * (x / s ^ 2) = x := Nat.mul_div_cancel' hdvd
        have hu_pos : 1 ≤ x / s ^ 2 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hzero => by
          rw [hzero, mul_zero] at hmul
          omega)
        have hle : x / s ^ 2 ≤ n / s ^ 2 := Nat.div_le_div_right hxI.2
        omega
      rw [hYempty]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  have hsum_le_tsum : (∑ s ∈ Finset.Icc 1 n, ((s : ℝ) ^ p)⁻¹) ≤ Z :=
    hsumm.sum_le_tsum (Finset.Icc 1 n) (fun s _ => by positivity)
  calc
    (X.card : ℝ) ≤ ∑ s ∈ Finset.Icc 1 n, ((Y s).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ s ∈ Finset.Icc 1 n, C₃ * (n : ℝ) ^ (1 - c) * ((s : ℝ) ^ p)⁻¹ :=
      Finset.sum_le_sum hY_le
    _ = C₃ * (n : ℝ) ^ (1 - c) * ∑ s ∈ Finset.Icc 1 n, ((s : ℝ) ^ p)⁻¹ := by
      rw [← Finset.mul_sum]
    _ ≤ C₃ * (n : ℝ) ^ (1 - c) * Z :=
      mul_le_mul_of_nonneg_left hsum_le_tsum (by positivity)
    _ = C₃ * Z * (n : ℝ) ^ (1 - c) := by ring

private lemma reduce_for_k {k : ℕ} (hk : 1 ≤ k)
    (hdyad : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ,
      ∀ M : ℕ, M₀ ≤ M → ∀ X : Finset ℕ,
        (∀ x ∈ X, M < x ∧ x ≤ 2 * M ∧ Squarefree x ∧ Nat.Coprime x 6) →
        OMA.S_power_saving_bk_sets_of_kth_powers.IsBkSet k (X.image (fun x => x ^ k)) →
        (∫ θ in (0 : ℝ)..1,
            ‖∑ x ∈ X, Complex.exp (2 * Real.pi * Complex.I * ((x ^ k : ℕ) : ℂ) * θ)‖ ^ (2 * k)) ≤
          (k.factorial : ℝ) * (X.card : ℝ) ^ k →
        (X.card : ℝ) ≤ C * (M : ℝ) ^ (1 - c)) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ∀ A : Finset ℕ,
        A ⊆ OMA.S_power_saving_bk_sets_of_kth_powers.P k n →
        OMA.S_power_saving_bk_sets_of_kth_powers.IsBkSet k A →
        (A.card : ℝ) ≤ C * (n : ℝ) ^ (1 - c) := by
  rcases dyadic_all_M hk hdyad with ⟨c, hc_pos, hc_le, C₁, hC₁, h1⟩
  rcases full_range_of_dyadic hc_pos hc_le hC₁ h1 with ⟨C₂, hC₂, h2⟩
  rcases squarefree_of_coprime6 hC₂ h2 with ⟨C₃, hC₃, h3⟩
  rcases all_of_squarefree hc_pos hc_le hC₃ h3 with ⟨C, hC, h4⟩
  refine ⟨c, hc_pos, C, hC, ?_⟩
  intro n hn A hAP hAbk
  rcases rootSet_spec hk hAP with ⟨X, hXn, hXimg, hXcard⟩
  rw [← hXcard]
  exact h4 n hn X hXn (hXimg.symm ▸ hAbk)

def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ,
    ∀ M : ℕ, M₀ ≤ M → ∀ X : Finset ℕ,
      (∀ x ∈ X, M < x ∧ x ≤ 2 * M ∧ Squarefree x ∧ Nat.Coprime x 6) →
      OMA.S_power_saving_bk_sets_of_kth_powers.IsBkSet 3 (X.image (fun x => x ^ 3)) →
      (∫ θ in (0 : ℝ)..1,
          ‖∑ x ∈ X, Complex.exp (2 * Real.pi * Complex.I * ((x ^ 3 : ℕ) : ℂ) * θ)‖ ^ (2 * 3)) ≤
        (Nat.factorial 3 : ℝ) * (X.card : ℝ) ^ 3 →
      (X.card : ℝ) ≤ C * (M : ℝ) ^ (1 - c)

def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ,
    ∀ M : ℕ, M₀ ≤ M → ∀ X : Finset ℕ,
      (∀ x ∈ X, M < x ∧ x ≤ 2 * M ∧ Squarefree x ∧ Nat.Coprime x 6) →
      OMA.S_power_saving_bk_sets_of_kth_powers.IsBkSet 4 (X.image (fun x => x ^ 4)) →
      (∫ θ in (0 : ℝ)..1,
          ‖∑ x ∈ X, Complex.exp (2 * Real.pi * Complex.I * ((x ^ 4 : ℕ) : ℂ) * θ)‖ ^ (2 * 4)) ≤
        (Nat.factorial 4 : ℝ) * (X.card : ℝ) ^ 4 →
      (X.card : ℝ) ≤ C * (M : ℝ) ^ (1 - c)

def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ,
      ∀ M : ℕ, M₀ ≤ M → ∀ X : Finset ℕ,
        (∀ x ∈ X, M < x ∧ x ≤ 2 * M ∧ Squarefree x ∧ Nat.Coprime x 6) →
        OMA.S_power_saving_bk_sets_of_kth_powers.IsBkSet k (X.image (fun x => x ^ k)) →
        (∫ θ in (0 : ℝ)..1,
            ‖∑ x ∈ X, Complex.exp (2 * Real.pi * Complex.I * ((x ^ k : ℕ) : ℂ) * θ)‖ ^ (2 * k)) ≤
          (Nat.factorial k : ℝ) * (X.card : ℝ) ^ k →
        (X.card : ℝ) ≤ C * (M : ℝ) ^ (1 - c)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_power_saving_bk_sets_of_kth_powers.main := by
  intro h1 h2 h3 k hk
  by_cases hk3 : k = 3
  · subst hk3
    exact reduce_for_k (by norm_num) h1
  · by_cases hk4 : k = 4
    · subst hk4
      exact reduce_for_k (by norm_num) h2
    · exact reduce_for_k (by omega) (h3 k (by omega))

end OMA.R_power_saving_bk_sets_of_kth_powers_R1
