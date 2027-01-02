import OMAStatements.S_arxiv_1910_02916_c2

open OMA.S_arxiv_1910_02916_c2

namespace OMA.P_arxiv_1910_02916_c2

open scoped BigOperators ENNReal
open MeasureTheory

/-! ### Part 1: Generalized Hölder's inequality (Theorem 4.1) -/

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {q : ℝ} (hq : 0 ≤ q) :
    (∏ j ∈ s, f j) ^ q = ∏ j ∈ s, (f j) ^ q := by
  classical
  induction s using Finset.induction with
  | empty => simp [ENNReal.one_rpow]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ENNReal.mul_rpow_of_nonneg _ _ hq, ih, Finset.prod_insert ha]

private lemma multi_holder {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {ι : Type*} (s : Finset ι) (p : ι → ℝ) (g : ι → α → ℝ≥0∞)
    (hp : ∀ j ∈ s, 1 ≤ p j) (hsum : ∑ j ∈ s, (p j)⁻¹ ≤ 1)
    (hg : ∀ j ∈ s, Measurable (g j)) :
    ∫⁻ x, (∏ j ∈ s, g j x) ∂μ ≤ ∏ j ∈ s, (∫⁻ x, (g j x) ^ p j ∂μ) ^ (p j)⁻¹ := by
  classical
  induction s using Finset.induction generalizing p g with
  | empty => simp
  | @insert a s ha ih =>
    have hp_a : 1 ≤ p a := hp a (Finset.mem_insert_self a s)
    have hinv_a_pos : 0 < (p a)⁻¹ := inv_pos.mpr (by linarith)
    have hsum' : (p a)⁻¹ + ∑ j ∈ s, (p j)⁻¹ ≤ 1 := by
      simpa [Finset.sum_insert ha] using hsum
    have hrest_le : ∑ j ∈ s, (p j)⁻¹ ≤ 1 - (p a)⁻¹ := by linarith
    by_cases hpa1 : p a = 1
    · have hrest0 : ∑ j ∈ s, (p j)⁻¹ = 0 := by
        have hnn : 0 ≤ ∑ j ∈ s, (p j)⁻¹ :=
          Finset.sum_nonneg fun j hj => inv_nonneg.mpr (by linarith [hp j (Finset.mem_insert_of_mem hj)])
        rw [hpa1, inv_one] at hsum'; linarith
      have hs_empty : s = ∅ := by
        by_contra hne
        rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨b, hb⟩
        have hbp : 0 < (p b)⁻¹ := inv_pos.mpr (by linarith [hp b (Finset.mem_insert_of_mem hb)])
        have := Finset.single_le_sum (f := fun j => (p j)⁻¹)
          (fun j hj => inv_nonneg.mpr (by linarith [hp j (Finset.mem_insert_of_mem hj)])) hb
        linarith
      subst hs_empty; simp [hpa1]
    · have hpa_gt1 : 1 < p a := lt_of_le_of_ne hp_a (Ne.symm hpa1)
      let q : ℝ := (1 - (p a)⁻¹)⁻¹
      have hq_pos : 0 < 1 - (p a)⁻¹ := sub_pos.mpr ((inv_lt_one_iff₀.mpr (Or.inr hpa_gt1)))
      have hconj : Real.HolderConjugate (p a) q :=
        Real.holderConjugate_iff.mpr ⟨hpa_gt1, by dsimp [q]; simp⟩
      have hq_ge1 : 1 ≤ q := hconj.symm.lt.le
      have hprod_meas : Measurable fun x => ∏ j ∈ s, g j x :=
        Finset.measurable_prod s fun j hj => hg j (Finset.mem_insert_of_mem hj)
      have hstep1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
        (hg a (Finset.mem_insert_self a s)).aemeasurable hprod_meas.aemeasurable
      have hstep1' : ∫⁻ x, ∏ j ∈ insert a s, g j x ∂μ ≤
          (∫⁻ x, (g a x) ^ p a ∂μ) ^ (p a)⁻¹ *
          (∫⁻ x, (∏ j ∈ s, g j x) ^ q ∂μ) ^ q⁻¹ := by
        simpa [Finset.prod_insert ha, one_div] using hstep1
      have hpow_prod : ∀ x, (∏ j ∈ s, g j x) ^ q = ∏ j ∈ s, (g j x) ^ q := fun x =>
        finset_prod_rpow s (fun j => g j x) (by linarith)
      have hsum_q : ∑ j ∈ s, (p j / q)⁻¹ ≤ 1 := by
        have : ∑ j ∈ s, (p j / q)⁻¹ = q * ∑ j ∈ s, (p j)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [inv_div, div_eq_mul_inv]
        rw [this]
        dsimp [q]
        calc (1 - (p a)⁻¹)⁻¹ * ∑ j ∈ s, (p j)⁻¹
            ≤ (1 - (p a)⁻¹)⁻¹ * (1 - (p a)⁻¹) :=
              mul_le_mul_of_nonneg_left hrest_le (inv_nonneg.mpr hq_pos.le)
          _ = 1 := inv_mul_cancel₀ hq_pos.ne'
      have hp_q : ∀ j ∈ s, 1 ≤ p j / q := fun j hj => by
        have hpos_j : 0 < (p j / q)⁻¹ := by
          have hpj : 1 ≤ p j := hp j (Finset.mem_insert_of_mem hj)
          exact inv_pos.mpr (div_pos (by linarith) (by linarith))
        have hle1 : (p j / q)⁻¹ ≤ 1 :=
          (Finset.single_le_sum (f := fun k => (p k / q)⁻¹) (fun k hk =>
            inv_nonneg.mpr (div_pos (by linarith [hp k (Finset.mem_insert_of_mem hk)])
              (by linarith)).le) hj).trans hsum_q
        have := (inv_le_one_iff₀.mp hle1).resolve_left (not_le.mpr (div_pos
          (by linarith [hp j (Finset.mem_insert_of_mem hj)]) (by linarith)))
        exact this
      have hstep2 := ih (fun j => p j / q) (fun j x => (g j x) ^ q) hp_q hsum_q
        (fun j hj => (hg j (Finset.mem_insert_of_mem hj)).pow_const q)
      have hstep2_eq : ∏ j ∈ s, (∫⁻ x, ((g j x) ^ q) ^ (p j / q) ∂μ) ^ (p j / q)⁻¹ =
          (∏ j ∈ s, (∫⁻ x, (g j x) ^ p j ∂μ) ^ (p j)⁻¹) ^ q := by
        rw [finset_prod_rpow s _ (by linarith : 0 ≤ q)]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hq0 : q ≠ 0 := by linarith
        have h1 : ∀ x, ((g j x) ^ q) ^ (p j / q) = (g j x) ^ p j := fun x => by
          rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq0]
        simp_rw [h1]
        rw [← ENNReal.rpow_mul, inv_div, div_eq_mul_inv, mul_comm q]
      have hbound : (∫⁻ x, (∏ j ∈ s, g j x) ^ q ∂μ) ^ q⁻¹ ≤
          ∏ j ∈ s, (∫⁻ x, (g j x) ^ p j ∂μ) ^ (p j)⁻¹ := by
        simp_rw [hpow_prod]
        calc (∫⁻ x, ∏ j ∈ s, (g j x) ^ q ∂μ) ^ q⁻¹
            ≤ ((∏ j ∈ s, (∫⁻ x, (g j x) ^ p j ∂μ) ^ (p j)⁻¹) ^ q) ^ q⁻¹ := by
              rw [← hstep2_eq]; exact ENNReal.rpow_le_rpow hstep2 (inv_nonneg.mpr (by linarith))
          _ = ∏ j ∈ s, (∫⁻ x, (g j x) ^ p j ∂μ) ^ (p j)⁻¹ := by
              rw [← ENNReal.rpow_mul, mul_inv_cancel₀ (by linarith), ENNReal.rpow_one]
      rw [Finset.prod_insert ha]
      exact hstep1'.trans (by gcongr)

private lemma generalized_holder_aux :
    ∀ (n m : ℕ) (Ω : Fin n → Type) [∀ i, MeasurableSpace (Ω i)]
      (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
      (A : Fin m → Finset (Fin n)) (p : Fin m → ℝ)
      (f : (j : Fin m) → (∀ i : ↥(A j), Ω i.1) → ℝ≥0∞),
      (∀ j, 1 ≤ p j) →
      (∀ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i ∈ A j), (p j)⁻¹ ≤ 1) →
      (∀ j, Measurable (f j)) →
      ∫⁻ x : (∀ i : Fin n, Ω i), ∏ j : Fin m, f j (fun i => x i.1) ∂(Measure.pi μ) ≤
        ∏ j : Fin m,
          (∫⁻ y : (∀ i : ↥(A j), Ω i.1), (f j y) ^ p j
            ∂(Measure.pi fun i => μ i.1)) ^ (p j)⁻¹
  | 0, m, Ω, _, μ, _, A, p, f, hp, _, _ => by
    have hconst : ∀ (j : Fin m) (y₁ y₂ : ∀ i : ↥(A j), Ω i.1), y₁ = y₂ := fun j y₁ y₂ =>
      funext fun i => Fin.elim0 i.1
    have h1 : ∀ (j : Fin m) (y₀ : ∀ i : ↥(A j), Ω i.1),
        ∫⁻ y : (∀ i : ↥(A j), Ω i.1), (f j y) ^ p j ∂(Measure.pi fun i => μ i.1) =
        (f j y₀) ^ p j := fun j y₀ => by
      have : (fun y => (f j y) ^ p j) = fun _ => (f j y₀) ^ p j :=
        funext fun y => by rw [hconst j y y₀]
      rw [this, lintegral_const, measure_univ, mul_one]
    have hx₀ : ∀ i : Fin 0, Ω i := fun i => Fin.elim0 i
    have hL : ∫⁻ x : (∀ i : Fin 0, Ω i), ∏ j : Fin m, f j (fun i => x i.1) ∂(Measure.pi μ) =
        ∏ j : Fin m, f j (fun i => hx₀ i.1) := by
      have : (fun x : ∀ i : Fin 0, Ω i => ∏ j : Fin m, f j (fun i => x i.1)) =
          fun _ => ∏ j : Fin m, f j (fun i => hx₀ i.1) :=
        funext fun x => Finset.prod_congr rfl fun j _ => congrArg (f j) (hconst j _ _)
      rw [this, lintegral_const, measure_univ, mul_one]
    rw [hL]
    refine le_of_eq (Finset.prod_congr rfl fun j _ => ?_)
    rw [h1 j (fun i => hx₀ i.1), ← ENNReal.rpow_mul,
      mul_inv_cancel₀ (by linarith [hp j]), ENNReal.rpow_one]
  | n + 1, m, Ω, _, μ, _, A, p, f, hp, hsum, hf => by
    let Ω' : Fin n → Type := fun i => Ω i.succ
    let μ' : ∀ i : Fin n, Measure (Ω' i) := fun i => μ i.succ
    let A' : Fin m → Finset (Fin n) := fun j =>
      (A j).preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective n h)
    -- Split product measure into coordinate 0 and remaining n coordinates
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove μ 0
    let e := MeasurableEquiv.piFinSuccAbove Ω 0
    have hL : ∫⁻ x : (∀ i : Fin (n + 1), Ω i), ∏ j : Fin m, f j (fun i => x i.1) ∂(Measure.pi μ) =
        ∫⁻ x' : (∀ i : Fin n, Ω' i),
          (∫⁻ x₀ : Ω 0, ∏ j : Fin m, f j (fun i => Fin.cons x₀ x' i.1) ∂(μ 0))
          ∂(Measure.pi μ') := by
      rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
      have hmeas_int : Measurable fun q : Ω 0 × (∀ i : Fin n, Ω' i) =>
          ∏ j : Fin m, f j (fun i => e.symm q i.1) :=
        Finset.measurable_prod Finset.univ fun j _ =>
          (hf j).comp (measurable_pi_lambda _ fun i => (measurable_pi_apply i.1).comp e.symm.measurable)
      change ∫⁻ q : Ω 0 × (∀ i : Fin n, Ω' i),
            ∏ j : Fin m, f j (fun i => e.symm q i.1) ∂((μ 0).prod (Measure.pi μ')) = _
      rw [lintegral_prod_symm _ hmeas_int.aemeasurable]
      refine lintegral_congr fun x' => lintegral_congr fun x₀ => ?_
      refine Finset.prod_congr rfl fun j _ => congrArg (f j) (funext fun i => ?_)
      change Fin.insertNth (α := Ω) 0 x₀ x' i.1 = Fin.cons x₀ x' i.1
      exact Fin.cases (motive := fun k => Fin.insertNth (α := Ω) 0 x₀ x' k = Fin.cons x₀ x' k)
        (Fin.insertNth_apply_same (α := Ω) 0 x₀ x')
        (fun k => Fin.insertNth_apply_succAbove (α := Ω) 0 x₀ x' k) i.1
    -- Partition Fin m into J (contains 0) and Jᶜ (does not contain 0)
    let J : Finset (Fin m) := Finset.univ.filter fun j => (0 : Fin (n + 1)) ∈ A j
    let liftCoord (j : Fin m) (x₀ : Ω 0) (y' : ∀ i : ↥(A' j), Ω' i.1) : ∀ i : ↥(A j), Ω i.1 :=
      fun i => Fin.cases (motive := fun k => k ∈ A j → Ω k)
        (fun _ => x₀)
        (fun k hk => y' ⟨k, Finset.mem_preimage.mpr hk⟩)
        i.1 i.2
    let liftCoord' (j : Fin m) (h0 : (0 : Fin (n + 1)) ∉ A j)
        (y' : ∀ i : ↥(A' j), Ω' i.1) : ∀ i : ↥(A j), Ω i.1 :=
      fun i => Fin.cases (motive := fun k => k ∈ A j → Ω k)
        (fun h => absurd h h0)
        (fun k hk => y' ⟨k, Finset.mem_preimage.mpr hk⟩)
        i.1 i.2
    have hcons_lift : ∀ (x₀ : Ω 0) (x' : ∀ i : Fin n, Ω' i) (j : Fin m),
        (fun i : ↥(A j) => Fin.cons x₀ x' i.1) = liftCoord j x₀ (fun i => x' i.1) := by
      intro x₀ x' j; ext ⟨i, hi⟩
      refine Fin.cases (motive := fun k => ∀ hk : k ∈ A j,
          Fin.cons x₀ x' k = liftCoord j x₀ (fun i => x' i.1) ⟨k, hk⟩)
        (fun _ => rfl) (fun _ _ => rfl) i hi
    have hlift_eq' : ∀ (x₀ : Ω 0) (j : Fin m) (h0 : (0 : Fin (n + 1)) ∉ A j)
        (y' : ∀ i : ↥(A' j), Ω' i.1), liftCoord j x₀ y' = liftCoord' j h0 y' := by
      intro x₀ j h0 y'; ext ⟨i, hi⟩
      refine Fin.cases (motive := fun k => ∀ hk : k ∈ A j,
          liftCoord j x₀ y' ⟨k, hk⟩ = liftCoord' j h0 y' ⟨k, hk⟩)
        (fun h => absurd h h0) (fun _ _ => rfl) i hi
    have hmeas_lift : ∀ j : Fin m,
        Measurable fun q : Ω 0 × (∀ i : ↥(A' j), Ω' i.1) => liftCoord j q.1 q.2 := by
      intro j
      refine measurable_pi_lambda _ fun ⟨i, hi⟩ => ?_
      exact Fin.cases (motive := fun k => ∀ hk : k ∈ A j,
          Measurable fun q : Ω 0 × (∀ i : ↥(A' j), Ω' i.1) => liftCoord j q.1 q.2 ⟨k, hk⟩)
        (fun _ => measurable_fst)
        (fun k hk => (measurable_pi_apply (X := fun i : ↥(A' j) => Ω' i.1)
          ⟨k, Finset.mem_preimage.mpr hk⟩).comp measurable_snd)
        i hi
    let g : (j : Fin m) → (∀ i : ↥(A' j), Ω' i.1) → ℝ≥0∞ := fun j y' =>
      if h0 : (0 : Fin (n + 1)) ∈ A j then
        (∫⁻ x₀ : Ω 0, (f j (liftCoord j x₀ y')) ^ p j ∂(μ 0)) ^ (p j)⁻¹
      else
        f j (liftCoord' j h0 y')
    have hinner : ∀ x' : (∀ i : Fin n, Ω' i),
        ∫⁻ x₀ : Ω 0, ∏ j : Fin m, f j (fun i => Fin.cons x₀ x' i.1) ∂(μ 0) ≤
          ∏ j : Fin m, g j (fun i => x' i.1) := by
      intro x'
      have hsplit : ∀ x₀ : Ω 0,
          (∏ j : Fin m, f j (fun i => Fin.cons x₀ x' i.1)) =
            (∏ j ∈ Jᶜ, g j (fun i => x' i.1)) *
            (∏ j ∈ J, f j (liftCoord j x₀ (fun i => x' i.1))) := fun x₀ => by
        rw [← Finset.prod_compl_mul_prod J (fun j => f j (fun i => Fin.cons x₀ x' i.1))]
        congr 1
        · refine Finset.prod_congr rfl fun j hj => ?_
          have h0 : (0 : Fin (n + 1)) ∉ A j := by
            simp only [Finset.mem_compl, J, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact hj
          simp only [g, h0, ↓reduceDIte, hcons_lift, hlift_eq' x₀ j h0]
        · refine Finset.prod_congr rfl fun j _ => by rw [hcons_lift]
      have hmeas_J : ∀ j ∈ J, Measurable fun x₀ : Ω 0 => f j (liftCoord j x₀ (fun i => x' i.1)) :=
        fun j _ => (hf j).comp ((hmeas_lift j).comp
          (measurable_id.prodMk (measurable_const (a := fun i : ↥(A' j) => x' i.1))))
      have hmeas_prodJ : Measurable fun x₀ : Ω 0 =>
          ∏ j ∈ J, f j (liftCoord j x₀ (fun i => x' i.1)) :=
        Finset.measurable_prod J hmeas_J
      calc ∫⁻ x₀ : Ω 0, ∏ j : Fin m, f j (fun i => Fin.cons x₀ x' i.1) ∂(μ 0)
          = ∫⁻ x₀ : Ω 0, (∏ j ∈ Jᶜ, g j (fun i => x' i.1)) *
              (∏ j ∈ J, f j (liftCoord j x₀ (fun i => x' i.1))) ∂(μ 0) :=
            lintegral_congr hsplit
        _ = (∏ j ∈ Jᶜ, g j (fun i => x' i.1)) *
              ∫⁻ x₀ : Ω 0, ∏ j ∈ J, f j (liftCoord j x₀ (fun i => x' i.1)) ∂(μ 0) :=
            lintegral_const_mul _ hmeas_prodJ
        _ ≤ (∏ j ∈ Jᶜ, g j (fun i => x' i.1)) * ∏ j ∈ J, g j (fun i => x' i.1) := by
            gcongr
            have hmh := multi_holder (μ 0) J p
              (fun j x₀ => f j (liftCoord j x₀ (fun i => x' i.1)))
              (fun j _ => hp j) (by simpa [J] using hsum 0) hmeas_J
            refine hmh.trans (le_of_eq (Finset.prod_congr rfl fun j hj => ?_))
            have h0 : (0 : Fin (n + 1)) ∈ A j := by simpa [J] using hj
            simp only [g, h0, ↓reduceDIte]
        _ = ∏ j : Fin m, g j (fun i => x' i.1) :=
            Finset.prod_compl_mul_prod J (fun j => g j (fun i => x' i.1))
    have hmeas_g : ∀ j : Fin m, Measurable (g j) := by
      intro j
      by_cases h0 : (0 : Fin (n + 1)) ∈ A j
      · have hcomp : Measurable fun q : (∀ i : ↥(A' j), Ω' i.1) × Ω 0 =>
            (f j (liftCoord j q.2 q.1)) ^ p j :=
          ((hf j).comp ((hmeas_lift j).comp measurable_swap)).pow_const (p j)
        have hgi : (g j) = fun y' => (∫⁻ x₀ : Ω 0, (f j (liftCoord j x₀ y')) ^ p j ∂(μ 0)) ^ (p j)⁻¹ :=
          funext fun y' => by simp only [g, h0, ↓reduceDIte]
        rw [hgi]
        exact hcomp.lintegral_prod_right'.pow_const (p j)⁻¹
      · have hgi : (g j) = fun y' => f j (liftCoord' j h0 y') :=
          funext fun y' => by simp only [g, h0, ↓reduceDIte]
        rw [hgi]
        refine (hf j).comp (measurable_pi_lambda _ fun ⟨i, hi⟩ => ?_)
        exact Fin.cases (motive := fun k => ∀ hk : k ∈ A j,
            Measurable fun y' : (∀ i : ↥(A' j), Ω' i.1) => liftCoord' j h0 y' ⟨k, hk⟩)
          (fun h => absurd h h0)
          (fun k hk => measurable_pi_apply (X := fun i : ↥(A' j) => Ω' i.1)
            ⟨k, Finset.mem_preimage.mpr hk⟩)
          i hi
    have hsum' : ∀ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i ∈ A' j), (p j)⁻¹ ≤ 1 := by
      intro i
      have : Finset.univ.filter (fun j => i ∈ A' j) =
          Finset.univ.filter (fun j => i.succ ∈ A j) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, A']; exact Finset.mem_preimage
      rw [this]; exact hsum i.succ
    have hfactor : ∀ j : Fin m,
        ∫⁻ y' : (∀ i : ↥(A' j), Ω' i.1), (g j y') ^ p j ∂(Measure.pi fun i => μ' i.1) =
          ∫⁻ y : (∀ i : ↥(A j), Ω i.1), (f j y) ^ p j ∂(Measure.pi fun i => μ i.1) := by
      intro j
      by_cases h0 : (0 : Fin (n + 1)) ∈ A j
      · have hgp : ∀ y', (g j y') ^ p j =
            ∫⁻ x₀ : Ω 0, (f j (liftCoord j x₀ y')) ^ p j ∂(μ 0) := fun y' => by
          simp only [g, h0, ↓reduceDIte]
          rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by linarith [hp j]), ENNReal.rpow_one]
        simp_rw [hgp]
        have hmeas_q : Measurable fun q : Ω 0 × (∀ i : ↥(A' j), Ω' i.1) =>
            (f j (liftCoord j q.1 q.2)) ^ p j :=
          ((hf j).comp (hmeas_lift j)).pow_const (p j)
        rw [← lintegral_prod_symm _ hmeas_q.aemeasurable]
        let P : ↥(A j) → Prop := fun i => i.1 = 0
        letI : Unique {i : ↥(A j) // P i} :=
          { default := ⟨⟨0, h0⟩, rfl⟩
            uniq := fun ⟨⟨i, hi⟩, hP⟩ => Subtype.ext (Subtype.ext hP) }
        let e1 : ↥(A' j) ≃ {i : ↥(A j) // ¬ P i} :=
          { toFun := fun k => ⟨⟨k.1.succ, Finset.mem_preimage.mp k.2⟩, Fin.succ_ne_zero k.1⟩
            invFun := fun i => ⟨i.1.1.pred i.2, Finset.mem_preimage.mpr (by
              rw [Fin.succ_pred i.1.1 i.2]; exact i.1.2)⟩
            left_inv := fun k => Subtype.ext (by simp)
            right_inv := fun i => Subtype.ext (Subtype.ext (Fin.succ_pred i.1.1 i.2)) }
        let mp1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
          (μ := fun i : ↥(A j) => μ i.1) P
        let mpU := MeasureTheory.measurePreserving_piUnique
          (μ := fun i : {i : ↥(A j) // P i} => μ i.1.1)
        let mpC := MeasureTheory.measurePreserving_piCongrLeft
          (μ := fun i : {i : ↥(A j) // ¬ P i} => μ i.1.1) e1
        let mpAll := (mpU.prod mpC.symm).comp mp1
        let eAll := (MeasurableEquiv.piEquivPiSubtypeProd (fun i : ↥(A j) => Ω i.1) P).trans
          ((MeasurableEquiv.piUnique (fun i : {i : ↥(A j) // P i} => Ω i.1.1)).prodCongr
            (MeasurableEquiv.piCongrLeft (fun i : {i : ↥(A j) // ¬ P i} => Ω i.1.1) e1).symm)
        rw [← mpAll.symm.lintegral_comp_emb eAll.symm.measurableEmbedding]
        refine lintegral_congr fun q => ?_
        congr 2; ext ⟨i, hi⟩
        refine Fin.cases (motive := fun k => ∀ hk : k ∈ A j,
            liftCoord j q.1 q.2 ⟨k, hk⟩ = eAll.symm q ⟨k, hk⟩)
          (fun hk => by
            have hPk : P ⟨0, hk⟩ := rfl
            change q.1 = (Equiv.piEquivPiSubtypeProd P (fun i : ↥(A j) => Ω i.1)).symm
              ((Equiv.piUnique (fun i : {i : ↥(A j) // P i} => Ω i.1.1)).symm q.1,
               Equiv.piCongrLeft (fun i : {i : ↥(A j) // ¬ P i} => Ω i.1.1) e1 q.2) ⟨0, hk⟩
            simp [Equiv.piEquivPiSubtypeProd, hPk, Equiv.piUnique, uniqueElim])
          (fun k hk => by
            have hPk : ¬ P ⟨k.succ, hk⟩ := Fin.succ_ne_zero k
            change q.2 ⟨k, Finset.mem_preimage.mpr hk⟩ =
              (Equiv.piEquivPiSubtypeProd P (fun i : ↥(A j) => Ω i.1)).symm
                ((Equiv.piUnique (fun i : {i : ↥(A j) // P i} => Ω i.1.1)).symm q.1,
                 Equiv.piCongrLeft (fun i : {i : ↥(A j) // ¬ P i} => Ω i.1.1) e1 q.2) ⟨k.succ, hk⟩
            dsimp only [Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk]
            rw [dif_neg hPk]
            exact (Equiv.piCongrLeft_apply_apply (fun i : {i : ↥(A j) // ¬ P i} => Ω i.1.1)
              e1 q.2 ⟨k, Finset.mem_preimage.mpr hk⟩).symm)
          i hi
      · have hgp : ∀ y', (g j y') ^ p j = (f j (liftCoord' j h0 y')) ^ p j := fun y' => by
          simp only [g, h0, ↓reduceDIte]
        simp_rw [hgp]
        let e1 : ↥(A' j) ≃ ↥(A j) :=
          { toFun := fun k => ⟨k.1.succ, Finset.mem_preimage.mp k.2⟩
            invFun := fun i =>
              have hi : i.1 ≠ 0 := fun h => h0 (h ▸ i.2)
              ⟨i.1.pred hi, Finset.mem_preimage.mpr (by rw [Fin.succ_pred i.1 hi]; exact i.2)⟩
            left_inv := fun k => Subtype.ext (by simp)
            right_inv := fun i => Subtype.ext (Fin.succ_pred i.1 (fun h => h0 (h ▸ i.2))) }
        let mpC := MeasureTheory.measurePreserving_piCongrLeft
          (μ := fun i : ↥(A j) => μ i.1) e1
        let eC := MeasurableEquiv.piCongrLeft (fun i : ↥(A j) => Ω i.1) e1
        rw [← mpC.lintegral_comp_emb eC.measurableEmbedding]
        refine lintegral_congr fun y' => ?_
        congr 2; ext ⟨i, hi⟩
        refine Fin.cases (motive := fun k => ∀ hk : k ∈ A j,
            liftCoord' j h0 y' ⟨k, hk⟩ = eC y' ⟨k, hk⟩)
          (fun h => absurd h h0)
          (fun k hk => by
            dsimp only [liftCoord', Fin.cases_succ]
            exact (Equiv.piCongrLeft_apply_apply (fun i : ↥(A j) => Ω i.1)
              e1 y' ⟨k, Finset.mem_preimage.mpr hk⟩).symm)
          i hi
    rw [hL]
    calc ∫⁻ x' : (∀ i : Fin n, Ω' i),
            (∫⁻ x₀ : Ω 0, ∏ j : Fin m, f j (fun i => Fin.cons x₀ x' i.1) ∂(μ 0))
            ∂(Measure.pi μ')
        ≤ ∫⁻ x' : (∀ i : Fin n, Ω' i), ∏ j : Fin m, g j (fun i => x' i.1) ∂(Measure.pi μ') :=
          lintegral_mono hinner
      _ ≤ ∏ j : Fin m, (∫⁻ y' : (∀ i : ↥(A' j), Ω' i.1), (g j y') ^ p j
            ∂(Measure.pi fun i => μ' i.1)) ^ (p j)⁻¹ :=
          generalized_holder_aux n m Ω' μ' A' p g hp hsum' hmeas_g
      _ = ∏ j : Fin m, (∫⁻ y : (∀ i : ↥(A j), Ω i.1), (f j y) ^ p j
            ∂(Measure.pi fun i => μ i.1)) ^ (p j)⁻¹ :=
          Finset.prod_congr rfl fun j _ => by rw [hfactor j]

/-! ### Part 2–3: Bounded-degree and clique Hölder inequalities (Corollaries 4.2 & 4.3) -/

private lemma part2_holder_bounded (n r Δ : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Finset (Finset (Fin n))) (he : ∀ e ∈ H, e.card = r)
    (hΔ : 1 ≤ Δ) (hdeg : maxDeg H ≤ Δ)
    (B : Fin n → Set Ω) (hB : ∀ v, MeasurableSet (B v))
    (U : (Fin r → Ω) → ℝ≥0∞) (hU : Measurable U) :
    ∫⁻ x in Set.univ.pi B,
        ∏ e : ↥H, U (fun k => x ((e.1.orderEmbOfFin (he e.1 e.2)) k))
        ∂(Measure.pi fun _ : Fin n => μ) ≤
      ∏ e : ↥H,
        (∫⁻ y in Set.univ.pi (fun k => B ((e.1.orderEmbOfFin (he e.1 e.2)) k)),
          (U y) ^ (Δ : ℝ) ∂(Measure.pi fun _ : Fin r => μ)) ^ ((Δ : ℝ)⁻¹) := by
  let eH : Fin H.card ≃ ↥H := H.equivFin.symm
  let A : Fin H.card → Finset (Fin n) := fun j => (eH j).1
  let p : Fin H.card → ℝ := fun _ => (Δ : ℝ)
  let f : (j : Fin H.card) → (∀ i : ↥(A j), Ω) → ℝ≥0∞ := fun j y =>
    (Set.univ.pi fun i : ↥(A j) => B i.1).indicator
      (fun y => U (fun k => y ⟨((eH j).1.orderEmbOfFin (he (eH j).1 (eH j).2)) k,
        Finset.orderEmbOfFin_mem _ _ _⟩)) y
  have hB_meas : ∀ j, MeasurableSet (Set.univ.pi fun i : ↥(A j) => B i.1) := fun j =>
    MeasurableSet.univ_pi fun i => hB i.1
  have hB_all : MeasurableSet (Set.univ.pi B) := MeasurableSet.univ_pi hB
  have hmeas_f : ∀ j, Measurable (f j) := fun j =>
    (hU.comp (measurable_pi_lambda _ fun k => measurable_pi_apply _)).indicator (hB_meas j)
  have hsum : ∀ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i ∈ A j), (p j)⁻¹ ≤ 1 := by
    intro i
    have hcard_eq : (Finset.univ.filter (fun j => i ∈ A j)).card =
        (H.filter fun e => i ∈ e).card := by
      refine Finset.card_bij (fun j _ => (eH j).1) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨(eH j).2, (Finset.mem_filter.mp hj).2⟩
      · intro j1 _ j2 _ heq; exact eH.injective (Subtype.ext heq)
      · intro e he'
        refine ⟨eH.symm ⟨e, (Finset.mem_filter.mp he').1⟩, ?_, by simp⟩
        simp [A, (Finset.mem_filter.mp he').2]
    have hle_Δ : (H.filter fun e => i ∈ e).card ≤ Δ :=
      (Finset.le_sup (f := fun v : Fin n => (H.filter fun e => v ∈ e).card)
        (Finset.mem_univ i)).trans hdeg
    simp only [p, Finset.sum_const, nsmul_eq_mul, hcard_eq]
    have hΔ_pos : (0 : ℝ) < Δ := by exact_mod_cast (by omega : 0 < Δ)
    calc ((H.filter fun e => i ∈ e).card : ℝ) * (Δ : ℝ)⁻¹
        ≤ (Δ : ℝ) * (Δ : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hle_Δ) (inv_nonneg.mpr hΔ_pos.le)
      _ = 1 := mul_inv_cancel₀ hΔ_pos.ne'
  have hstep1 : ∫⁻ x in Set.univ.pi B,
        ∏ e : ↥H, U (fun k => x ((e.1.orderEmbOfFin (he e.1 e.2)) k))
        ∂(Measure.pi fun _ : Fin n => μ) ≤
      ∫⁻ x : Fin n → Ω, ∏ j : Fin H.card, f j (fun i => x i.1)
        ∂(Measure.pi fun _ : Fin n => μ) := by
    rw [← lintegral_indicator hB_all]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Set.univ.pi B
    · simp only [Set.indicator_of_mem hx]
      refine le_of_eq ?_
      rw [← eH.prod_comp (fun e : ↥H => U (fun k => x ((e.1.orderEmbOfFin (he e.1 e.2)) k)))]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hxj : (fun i : ↥(A j) => x i.1) ∈ Set.univ.pi (fun i : ↥(A j) => B i.1) :=
        fun i _ => hx i.1 trivial
      simp [f, Set.indicator_of_mem hxj]
    · simp [Set.indicator_of_notMem hx]
  have hstep2 := generalized_holder_aux n H.card (fun _ => Ω) (fun _ => μ) A p f
    (fun _ => by dsimp [p]; exact_mod_cast hΔ) hsum hmeas_f
  have hstep3 : ∏ j : Fin H.card,
        (∫⁻ y : (∀ i : ↥(A j), Ω), (f j y) ^ p j ∂(Measure.pi fun _ : ↥(A j) => μ)) ^ (p j)⁻¹ =
      ∏ e : ↥H,
        (∫⁻ y in Set.univ.pi (fun k => B ((e.1.orderEmbOfFin (he e.1 e.2)) k)),
          (U y) ^ (Δ : ℝ) ∂(Measure.pi fun _ : Fin r => μ)) ^ ((Δ : ℝ)⁻¹) := by
    rw [← eH.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    let iso : Fin r ≃ ↥(A j) := ((eH j).1.orderIsoOfFin (he (eH j).1 (eH j).2)).toEquiv
    have hmp := MeasureTheory.measurePreserving_piCongrLeft
      (μ := fun _ : ↥(A j) => μ) iso
    let eC := MeasurableEquiv.piCongrLeft (fun _ : ↥(A j) => Ω) iso
    have hS : MeasurableSet (Set.univ.pi fun k : Fin r =>
        B (((eH j).1.orderEmbOfFin (he (eH j).1 (eH j).2)) k)) :=
      MeasurableSet.univ_pi fun k => hB _
    rw [← lintegral_indicator hS, ← hmp.lintegral_comp_emb eC.measurableEmbedding]
    refine lintegral_congr fun y => ?_
    have hmem_iff : (eC y ∈ Set.univ.pi fun i : ↥(A j) => B i.1) ↔
        (y ∈ Set.univ.pi fun k : Fin r =>
          B (((eH j).1.orderEmbOfFin (he (eH j).1 (eH j).2)) k)) := by
      constructor
      · intro h k _
        have := h (iso k) trivial
        have h1 : eC y (iso k) = y k :=
          Equiv.piCongrLeft_apply_apply (fun _ : ↥(A j) => Ω) iso y k
        rwa [h1] at this
      · intro h i _
        have := h (iso.symm i) trivial
        have h1 : eC y i = y (iso.symm i) := by
          conv_lhs => rw [← iso.apply_symm_apply i]
          exact Equiv.piCongrLeft_apply_apply (fun _ : ↥(A j) => Ω) iso y (iso.symm i)
        have h2 : ((eH j).1.orderEmbOfFin (he (eH j).1 (eH j).2)) (iso.symm i) = i.1 :=
          congrArg Subtype.val (iso.apply_symm_apply i)
        dsimp only at this ⊢
        rw [h1, ← h2]
        exact this
    have hval_eq : (fun k : Fin r => eC y ⟨((eH j).1.orderEmbOfFin (he (eH j).1 (eH j).2)) k,
        Finset.orderEmbOfFin_mem _ _ _⟩) = y := by
      ext k
      exact Equiv.piCongrLeft_apply_apply (fun _ : ↥(A j) => Ω) iso y k
    by_cases hy : y ∈ Set.univ.pi fun k : Fin r =>
        B (((eH j).1.orderEmbOfFin (he (eH j).1 (eH j).2)) k)
    · dsimp only [f, p]
      rw [Set.indicator_of_mem (hmem_iff.mpr hy), Set.indicator_of_mem hy, hval_eq]
    · dsimp only [f, p]
      rw [Set.indicator_of_notMem (mt hmem_iff.mp hy), Set.indicator_of_notMem hy,
        ENNReal.zero_rpow_of_pos (by exact_mod_cast (by omega : 0 < Δ) : (0 : ℝ) < Δ)]
  exact (hstep1.trans hstep2).trans (le_of_eq hstep3)

private lemma part3_holder_clique (k r : ℕ) (hk : 1 ≤ r) (hrk : r ≤ k)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Set Ω) (hB : MeasurableSet B)
    (U : (Fin r → Ω) → ℝ≥0∞) (hU : Measurable U) :
    ∫⁻ x in Set.univ.pi (fun _ : Fin k => B),
        ∏ e : ↥(completeHyper k r),
          U (fun j => x ((e.1.orderEmbOfFin (Finset.mem_powersetCard.mp e.2).2) j))
        ∂(Measure.pi fun _ : Fin k => μ) ≤
      (∫⁻ y in Set.univ.pi (fun _ : Fin r => B),
        (U y) ^ (((k - 1).choose (r - 1) : ℕ) : ℝ)
        ∂(Measure.pi fun _ : Fin r => μ)) ^ ((k : ℝ) / r) := by
  let Δ : ℕ := (k - 1).choose (r - 1)
  have hΔ : 1 ≤ Δ := Nat.choose_pos (by omega)
  have hdeg : maxDeg (completeHyper k r) ≤ Δ := by
    refine Finset.sup_le fun v _ => le_of_eq ?_
    let rest : Finset (Fin k) := Finset.univ.erase v
    have hbij : (completeHyper k r).filter (fun e => v ∈ e) =
        (rest.powersetCard (r - 1)).image (insert v) := by
      ext e
      simp only [Finset.mem_filter, completeHyper, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hcard, hv⟩
        refine ⟨e.erase v, ⟨Finset.erase_subset_erase v (Finset.subset_univ e), ?_⟩,
          Finset.insert_erase hv⟩
        rw [Finset.card_erase_of_mem hv, hcard]
      · rintro ⟨s, ⟨hssub, hscard⟩, rfl⟩
        have hvs : v ∉ s := fun h => (Finset.mem_erase.mp (hssub h)).1 rfl
        exact ⟨by rw [Finset.card_insert_of_notMem hvs, hscard]; omega, Finset.mem_insert_self v s⟩
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard]; simp [rest, Δ]
    · intro s1 h1 s2 h2 heq
      have hv1 : v ∉ s1 := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp h1).1 h)).1 rfl
      have hv2 : v ∉ s2 := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp h2).1 h)).1 rfl
      calc s1 = (insert v s1).erase v := (Finset.erase_insert hv1).symm
        _ = (insert v s2).erase v := by rw [heq]
        _ = s2 := Finset.erase_insert hv2
  have hbound := part2_holder_bounded k r Δ Ω μ (completeHyper k r)
    (fun e he => (Finset.mem_powersetCard.mp he).2) hΔ hdeg (fun _ => B) (fun _ => hB) U hU
  refine hbound.trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, completeHyper,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  have hC_eq : r * k.choose r = k * Δ := by
    have := Nat.add_one_mul_choose_eq (k - 1) (r - 1)
    rw [show k - 1 + 1 = k by omega, show r - 1 + 1 = r by omega] at this
    linarith [this]
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hΔ_ne : (Δ : ℝ) ≠ 0 := by exact_mod_cast (by omega : Δ ≠ 0)
  have hC_eqR : (r : ℝ) * (k.choose r : ℝ) = (k : ℝ) * (Δ : ℝ) := by exact_mod_cast hC_eq
  field_simp [hr_ne, hΔ_ne]
  linarith [hC_eqR]

/-! ### Part 4–5: Hypergraph density reduction (Lemma 4.9 & Corollary 4.10) -/

private lemma card_remove_hitting {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    (T : Finset (Fin k)) (G : Finset (Finset (Fin k)))
    (hfull : ∀ e ∈ completeHyper k r, (∃ v ∈ T, v ∈ e) → e ∈ G) :
    ∃ R ⊆ G, R.card ≤ (T.card + r - 1) / r ∧ ∀ v ∈ T, ∃ e ∈ R, v ∈ e := by
  have haux : ∀ m : ℕ, ∀ S : Finset (Fin k), S.card ≤ m →
      ∃ R ⊆ completeHyper k r, R.card ≤ (S.card + r - 1) / r ∧
        (∀ e ∈ R, ∃ v ∈ S, v ∈ e) ∧ (∀ v ∈ S, ∃ e ∈ R, v ∈ e) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro S hSm
      by_cases h0 : S = ∅
      · subst h0; exact ⟨∅, by simp, by simp, by simp, by simp⟩
      · by_cases hlt : S.card < r
        · have hdiff_le : r - S.card ≤ Sᶜ.card := by
            have := Finset.card_compl S
            rw [Fintype.card_fin] at this; omega
          rcases Finset.exists_subset_card_eq hdiff_le with ⟨U, hUsub, hUcard⟩
          let e : Finset (Fin k) := S ∪ U
          have hdisj : Disjoint S U := Finset.disjoint_left.mpr fun x hxS hxU =>
            Finset.mem_compl.mp (hUsub hxU) hxS
          have he_card : e.card = r := by rw [Finset.card_union_of_disjoint hdisj, hUcard]; omega
          have he_mem : e ∈ completeHyper k r := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he_card⟩
          rcases Finset.nonempty_iff_ne_empty.mpr h0 with ⟨v₀, hv₀⟩
          have hpos : 1 ≤ (S.card + r - 1) / r := by
            have : r ≤ S.card + r - 1 := by
              have := (Finset.nonempty_iff_ne_empty.mpr h0).card_pos; omega
            exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          refine ⟨{e}, Finset.singleton_subset_iff.mpr he_mem, by simpa using hpos, ?_, ?_⟩
          · intro e' he'; simp only [Finset.mem_singleton] at he'; subst he'
            exact ⟨v₀, hv₀, Finset.mem_union_left U hv₀⟩
          · intro v hv; exact ⟨e, Finset.mem_singleton_self e, Finset.mem_union_left U hv⟩
        · push Not at hlt
          rcases Finset.exists_subset_card_eq hlt with ⟨e, heS, hecard⟩
          let S' : Finset (Fin k) := S \ e
          have hS'_card : S'.card = S.card - r := by
            rw [Finset.card_sdiff_of_subset heS, hecard]
          have hS'_lt : S'.card < m := by omega
          rcases ih S'.card hS'_lt S' le_rfl with ⟨R', hR'sub, hR'card, hR'hit, hR'cov⟩
          refine ⟨insert e R', Finset.insert_subset
            (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hecard⟩) hR'sub, ?_, ?_, ?_⟩
          · have hdiv : (S'.card + r - 1) / r + 1 = (S.card + r - 1) / r := by
              rw [hS'_card, show S.card - r + r - 1 = S.card - 1 by omega,
                show S.card + r - 1 = (S.card - 1) + r by omega,
                Nat.add_div_right _ (by omega)]
            calc (insert e R').card ≤ R'.card + 1 := Finset.card_insert_le _ _
              _ ≤ (S'.card + r - 1) / r + 1 := Nat.add_le_add_right hR'card 1
              _ = (S.card + r - 1) / r := hdiv
          · intro e' he'
            rcases Finset.mem_insert.mp he' with rfl | hmem
            · rcases Finset.card_pos.mp (by rw [hecard]; omega : 0 < e'.card) with ⟨v, hv⟩
              exact ⟨v, heS hv, hv⟩
            · rcases hR'hit e' hmem with ⟨v, hv, hve⟩
              exact ⟨v, (Finset.mem_sdiff.mp hv).1, hve⟩
          · intro v hv
            by_cases hve : v ∈ e
            · exact ⟨e, Finset.mem_insert_self e R', hve⟩
            · rcases hR'cov v (Finset.mem_sdiff.mpr ⟨hv, hve⟩) with ⟨e', he', hve'⟩
              exact ⟨e', Finset.mem_insert_of_mem he', hve'⟩
  rcases haux T.card T le_rfl with ⟨R, hRsub, hRcard, hRhit, hRcov⟩
  exact ⟨R, fun e he => hfull e (hRsub he) (hRhit e he), hRcard, hRcov⟩

private lemma part4_graphtheory2 (k r : ℕ) (hr : 2 ≤ r) (hrk : r < k)
    (G : Finset (Finset (Fin k)))
    (hGsub : G ⊆ completeHyper k r) (hGne : G.Nonempty)
    (hGnc : G ≠ completeHyper k r) (hGns : ¬ isStar k r G) :
    ∃ G' ⊆ G,
      (k - 1).choose (r - 1) * G'.card > ((k - 1).choose (r - 1) - 1) * G.card ∧
      maxDeg G' ≤ (k - 1).choose (r - 1) - 1 := by
  let C : ℕ := (k - 1).choose (r - 1)
  have hdeg_complete : ∀ v : Fin k, ((completeHyper k r).filter fun e => v ∈ e).card = C := by
    intro v
    let rest : Finset (Fin k) := Finset.univ.erase v
    have hbij : (completeHyper k r).filter (fun e => v ∈ e) =
        (rest.powersetCard (r - 1)).image (insert v) := by
      ext e
      simp only [Finset.mem_filter, completeHyper, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hcard, hv⟩
        refine ⟨e.erase v, ⟨Finset.erase_subset_erase v (Finset.subset_univ e), ?_⟩,
          Finset.insert_erase hv⟩
        rw [Finset.card_erase_of_mem hv, hcard]
      · rintro ⟨s, ⟨hssub, hscard⟩, rfl⟩
        have hvs : v ∉ s := fun h => (Finset.mem_erase.mp (hssub h)).1 rfl
        exact ⟨by rw [Finset.card_insert_of_notMem hvs, hscard]; omega, Finset.mem_insert_self v s⟩
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard]; simp [rest, C]
    · intro s1 h1 s2 h2 heq
      have hv1 : v ∉ s1 := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp h1).1 h)).1 rfl
      have hv2 : v ∉ s2 := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp h2).1 h)).1 rfl
      calc s1 = (insert v s1).erase v := (Finset.erase_insert hv1).symm
        _ = (insert v s2).erase v := by rw [heq]
        _ = s2 := Finset.erase_insert hv2
  have hdeg_le_C : ∀ v : Fin k, (G.filter fun e => v ∈ e).card ≤ C := fun v => by
    rw [← hdeg_complete v]
    exact Finset.card_le_card (Finset.filter_subset_filter _ hGsub)
  have hfull_of_deg : ∀ v : Fin k, (G.filter fun e => v ∈ e).card = C →
      ∀ e ∈ completeHyper k r, v ∈ e → e ∈ G := by
    intro v hdeg e he hve
    have heq : G.filter (fun e' => v ∈ e') = (completeHyper k r).filter (fun e' => v ∈ e') :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hGsub)
        (by rw [hdeg, hdeg_complete v])
    exact (Finset.mem_filter.mp (heq.symm ▸ Finset.mem_filter.mpr ⟨he, hve⟩)).1
  have hC_pos : 1 ≤ C := Nat.choose_pos (by omega)
  let T : Finset (Fin k) := Finset.univ.filter fun v => (G.filter fun e => v ∈ e).card = C
  by_cases ht0 : T.card = 0
  · refine ⟨G, Finset.Subset.refl _, ?_, ?_⟩
    · change (C - 1) * G.card < C * G.card
      exact Nat.mul_lt_mul_of_pos_right (by omega : C - 1 < C) hGne.card_pos
    · refine Finset.sup_le fun v _ => ?_
      have hne : (G.filter fun e => v ∈ e).card ≠ C := fun h => by
        have : v ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [Finset.card_eq_zero.mp ht0] at this; exact Finset.notMem_empty v this
      have := hdeg_le_C v; omega
  · by_cases ht1 : T.card = 1
    · rcases Finset.card_eq_one.mp ht1 with ⟨v₀, hv₀⟩
      have hv₀_deg : (G.filter fun e => v₀ ∈ e).card = C := by
        have hv₀_mem : v₀ ∈ T := by rw [hv₀]; exact Finset.mem_singleton_self v₀
        exact (Finset.mem_filter.mp hv₀_mem).2
      have hstar_sub : (completeHyper k r).filter (fun e => v₀ ∈ e) ⊆ G := fun e he =>
        hfull_of_deg v₀ hv₀_deg e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
      have hG_gt_C : C < G.card := by
        have hne_star : (completeHyper k r).filter (fun e => v₀ ∈ e) ≠ G :=
          fun heq => hGns ⟨v₀, heq.symm⟩
        rw [← hdeg_complete v₀]
        exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hstar_sub, hne_star⟩)
      rcases Finset.card_pos.mp (by rw [hv₀_deg]; omega : 0 < (G.filter fun e => v₀ ∈ e).card)
        with ⟨e₀, he₀⟩
      have he₀G : e₀ ∈ G := (Finset.mem_filter.mp he₀).1
      have hv₀e₀ : v₀ ∈ e₀ := (Finset.mem_filter.mp he₀).2
      refine ⟨G.erase e₀, Finset.erase_subset e₀ G, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem he₀G]
        change (C - 1) * G.card < C * (G.card - 1)
        zify [hC_pos, (by omega : 1 ≤ G.card)]; nlinarith
      · refine Finset.sup_le fun v _ => ?_
        by_cases hvv : v = v₀
        · subst hvv
          have : (G.erase e₀).filter (fun e => v ∈ e) = (G.filter fun e => v ∈ e).erase e₀ := by
            ext e; simp [and_comm, and_left_comm]
          rw [this, Finset.card_erase_of_mem he₀, hv₀_deg]
        · have hne : (G.filter fun e => v ∈ e).card ≠ C := fun h => by
            have : v ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            rw [hv₀, Finset.mem_singleton] at this; exact hvv this
          have hle : ((G.erase e₀).filter fun e => v ∈ e).card ≤ (G.filter fun e => v ∈ e).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset e₀ G))
          have := hdeg_le_C v; omega
    · have ht_ge2 : 2 ≤ T.card := by omega
      have hfull_T : ∀ e ∈ completeHyper k r, (∃ v ∈ T, v ∈ e) → e ∈ G := by
        rintro e he ⟨v, hvT, hve⟩
        exact hfull_of_deg v (Finset.mem_filter.mp hvT).2 e he hve
      have ht_le : T.card ≤ k - r := by
        by_contra hgt; push Not at hgt
        apply hGnc
        refine Finset.Subset.antisymm hGsub fun e he => hfull_T e he ?_
        by_contra hdisj; push Not at hdisj
        have hsub_compl : e ⊆ Tᶜ := fun v hv => Finset.mem_compl.mpr fun hvT => hdisj v hvT hv
        have hcard_le := Finset.card_le_card hsub_compl
        rw [(Finset.mem_powersetCard.mp he).2, Finset.card_compl, Fintype.card_fin] at hcard_le
        omega
      rcases card_remove_hitting (by omega) (by omega) T G hfull_T with ⟨R, hRsub, hRcard, hRcov⟩
      let G' : Finset (Finset (Fin k)) := G \ R
      refine ⟨G', Finset.sdiff_subset, ?_, ?_⟩
      · have hG_card_ge : k.choose r - (k - T.card).choose r ≤ G.card := by
          have hmiss : (completeHyper k r \ G) ⊆ (Tᶜ).powersetCard r := by
            intro e he
            have hec := (Finset.mem_sdiff.mp he).1
            have heng := (Finset.mem_sdiff.mp he).2
            refine Finset.mem_powersetCard.mpr ⟨fun v hv => Finset.mem_compl.mpr fun hvT =>
              heng (hfull_T e hec ⟨v, hvT, hv⟩), (Finset.mem_powersetCard.mp hec).2⟩
          have hmiss_le : (completeHyper k r \ G).card ≤ (k - T.card).choose r := by
            have := Finset.card_le_card hmiss
            rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin] at this
            exact this
          have hdiff_eq : (completeHyper k r \ G).card = k.choose r - G.card := by
            rw [Finset.card_sdiff_of_subset hGsub, completeHyper, Finset.card_powersetCard,
              Finset.card_univ, Fintype.card_fin]
          omega
        have hC_eq : r * k.choose r = k * C := by
          have := Nat.add_one_mul_choose_eq (k - 1) (r - 1)
          rw [show k - 1 + 1 = k by omega, show r - 1 + 1 = r by omega] at this
          linarith [this]
        have hC_sub : r * (k - T.card).choose r = (k - T.card - r + 1) * (k - T.card).choose (r - 1) := by
          have h1 := Nat.choose_succ_right_eq (k - T.card) (r - 1)
          rw [show r - 1 + 1 = r by omega] at h1
          have h2 : (k - T.card).choose r * r = (k - T.card).choose (r - 1) * (k - T.card - (r - 1)) := by
            exact h1
          rw [show k - T.card - r + 1 = k - T.card - (r - 1) by omega]
          linarith [h2]
        have hch_lt : (k - T.card).choose (r - 1) < C := by
          have h1 : (k - T.card).choose (r - 1) ≤ (k - 2).choose (r - 1) :=
            Nat.choose_le_choose (r - 1) (by omega)
          have hpascal : C = (k - 2).choose (r - 2) + (k - 2).choose (r - 1) := by
            dsimp only [C]
            rw [show k - 1 = (k - 2) + 1 by omega, show r - 1 = (r - 2) + 1 by omega,
              Nat.choose_succ_succ]
          have hpos : 0 < (k - 2).choose (r - 2) := Nat.choose_pos (by omega)
          omega
        have hmul_lt : r * ((T.card + r - 1) / r) * C < r * G.card := by
          have h1 : r * ((T.card + r - 1) / r) ≤ T.card + r - 1 := Nat.mul_div_le _ _
          have h2 : (k - T.card - r + 1) * (k - T.card).choose (r - 1) < (k - T.card - r + 1) * C :=
            Nat.mul_lt_mul_of_pos_left hch_lt (by omega)
          have h3 : (k - T.card).choose r ≤ k.choose r := Nat.choose_le_choose r (by omega)
          have h4 : r * (k.choose r - (k - T.card).choose r) =
              r * k.choose r - r * (k - T.card).choose r := Nat.mul_sub _ _ _
          have h5 : r * G.card ≥ r * (k.choose r - (k - T.card).choose r) :=
            Nat.mul_le_mul_left r hG_card_ge
          have h6 : (T.card + r - 1) * C + (k - T.card - r + 1) * C = k * C := by
            rw [← Nat.add_mul]; congr 1; omega
          have h7 : r * ((T.card + r - 1) / r) * C ≤ (T.card + r - 1) * C :=
            Nat.mul_le_mul_right C h1
          omega
        have hR_lt : R.card * C < G.card := by
          have h1 : r * (R.card * C) ≤ r * ((T.card + r - 1) / r) * C := by
            calc r * (R.card * C) = r * R.card * C := by ring
              _ ≤ r * ((T.card + r - 1) / r) * C := Nat.mul_le_mul_right C (Nat.mul_le_mul_left r hRcard)
          nlinarith
        have hG'_card : G'.card = G.card - R.card := Finset.card_sdiff_of_subset hRsub
        have hRG : R.card ≤ G.card := Finset.card_le_card hRsub
        change C * G'.card > (C - 1) * G.card
        rw [hG'_card]; zify [hRG, hC_pos] at hR_lt ⊢; nlinarith
      · refine Finset.sup_le fun v _ => ?_
        by_cases hvT : v ∈ T
        · rcases hRcov v hvT with ⟨e, heR, hve⟩
          have heG : e ∈ G := hRsub heR
          have hsub : G'.filter (fun e' => v ∈ e') ⊆ (G.filter fun e' => v ∈ e').erase e := by
            intro e' he'
            have h1 := (Finset.mem_filter.mp he').1
            have h2 := (Finset.mem_filter.mp he').2
            refine Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_sdiff.mp h1).2 (heq ▸ heR),
              Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h1).1, h2⟩⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨heG, hve⟩),
            (Finset.mem_filter.mp hvT).2] at hle
          exact hle
        · have hne : (G.filter fun e => v ∈ e).card ≠ C := fun h =>
            hvT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hle : (G'.filter fun e => v ∈ e).card ≤ (G.filter fun e => v ∈ e).card :=
            Finset.card_le_card (Finset.filter_subset_filter (fun e => v ∈ e)
              (Finset.sdiff_subset : G' ⊆ G))
          have := hdeg_le_C v; change (G'.filter fun e => v ∈ e).card ≤ C - 1; omega

private lemma part5_graphtheory (k r : ℕ) (hr : 3 ≤ r) (hrk : r < k)
    (G : Finset (Finset (Fin k)))
    (hGsub : G ⊆ completeHyper k r) (hGne : G.Nonempty)
    (hGnc : G ≠ completeHyper k r) (hGns : ¬ isStar k r G) :
    ∃ G' ⊆ G,
      (G'.card : ℚ) / max 2 (maxDeg G') > (G.card : ℚ) / (k - 1).choose (r - 1) := by
  rcases part4_graphtheory2 k r (by omega) hrk G hGsub hGne hGnc hGns with ⟨G', hsub, hgt, hdeg⟩
  let C : ℕ := (k - 1).choose (r - 1)
  have hle_choose : ∀ m j : ℕ, 1 ≤ j → j < m → m ≤ m.choose j := by
    intro m
    induction m with
    | zero => intro j hj hlt; omega
    | succ m ih =>
      intro j hj hlt
      by_cases hj1 : j = 1
      · subst hj1; simp
      · by_cases hjm : j = m
        · subst hjm; simp [Nat.choose_succ_self_right]
        · rw [show j = (j - 1) + 1 by omega, Nat.choose_succ_succ]
          have h1 := ih (j - 1) (by omega) (by omega)
          have h2 : 1 ≤ m.choose (j - 1).succ := Nat.choose_pos (by omega)
          omega
  have hC_ge3 : 3 ≤ C := (by omega : 3 ≤ k - 1).trans (hle_choose (k - 1) (r - 1) (by omega) (by omega))
  have hmax_le : max 2 (maxDeg G') ≤ C - 1 := max_le (by omega) hdeg
  have hden1 : (0 : ℚ) < max 2 (maxDeg G') := by positivity
  have hden2 : (0 : ℚ) < C := by exact_mod_cast (by omega : 0 < C)
  refine ⟨G', hsub, ?_⟩
  rw [gt_iff_lt, div_lt_div_iff₀ hden2 hden1]
  have h1 : ((C - 1 : ℕ) : ℚ) * (G.card : ℚ) < (C : ℚ) * (G'.card : ℚ) := by exact_mod_cast hgt
  have h2 : (max 2 (maxDeg G') : ℚ) ≤ ((C - 1 : ℕ) : ℚ) := by exact_mod_cast hmax_le
  have h2' : (G.card : ℚ) * (max 2 (maxDeg G') : ℚ) ≤ ((C - 1 : ℕ) : ℚ) * (G.card : ℚ) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
  rw [mul_comm (G'.card : ℚ) (C : ℚ)]
  exact lt_of_le_of_lt (by simpa only [Nat.cast_max, Nat.cast_ofNat] using h2') h1

end OMA.P_arxiv_1910_02916_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_02916_c2.main :=
  ⟨OMA.P_arxiv_1910_02916_c2.generalized_holder_aux,
   OMA.P_arxiv_1910_02916_c2.part2_holder_bounded,
   OMA.P_arxiv_1910_02916_c2.part3_holder_clique,
   OMA.P_arxiv_1910_02916_c2.part4_graphtheory2,
   OMA.P_arxiv_1910_02916_c2.part5_graphtheory⟩
