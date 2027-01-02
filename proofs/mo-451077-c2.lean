import OMAStatements.S_mo_451077_c2
import Mathlib

namespace P451077
open MeasureTheory Filter Topology OMA.S_mo_451077_c2

lemma det_one_add_sum {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    (1 + M).det = ∑ s : Finset n, (M.submatrix (Subtype.val : s → n) (Subtype.val : s → n)).det := by
  have h : (M + 1).det = ∑ s : Finset n, Matrix.det (s.piecewise M (1 : Matrix n n ℝ)) := by
    simp only [Matrix.det]
    exact (Matrix.detRowAlternating (n := n) (R := ℝ)).map_add_univ M (fun i => (1 : Matrix n n ℝ) i)
  rw [add_comm, h]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact Matrix.det_piecewise_one_eq_submatrix_det M s

/-- absorb the weight `h` in the features -/
noncomputable def psi {S : Type} {d : ℕ} (φ : Fin d → S → ℝ) (h : S → ℝ) (r : Fin d) (x : S) : ℝ :=
  Real.sqrt (h x) * φ r x

lemma kern_psi {S : Type} {d : ℕ} (φ : Fin d → S → ℝ) (h : S → ℝ) (x y : S) :
    kern (psi φ h) x y = Real.sqrt (h x) * (Real.sqrt (h y) * kern φ x y) := by
  simp only [kern, psi, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma weight_det {S : Type} {d : ℕ} (φ : Fin d → S → ℝ) (h : S → ℝ) (h0 : ∀ s, 0 ≤ h s)
    {n : Type} [Fintype n] [DecidableEq n] (x : n → S) (c : ℝ) :
    (∏ i, h (x i)) * (Matrix.of fun i j => kern φ (x i) (x j) / c).det =
      (Matrix.of fun i j => kern (psi φ h) (x i) (x j) / c).det := by
  have e : (Matrix.of fun i j => kern (psi φ h) (x i) (x j) / c) =
      Matrix.of fun i j => Real.sqrt (h (x i)) * (Matrix.of fun i j => Real.sqrt (h (x j)) *
        (Matrix.of fun i j => kern φ (x i) (x j) / c) i j) i j := by
    ext i j; simp only [Matrix.of_apply, kern_psi]; ring
  rw [e, Matrix.det_mul_column, Matrix.det_mul_row, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (Real.mul_self_sqrt (h0 _)).symm

lemma cloud_eq {S : Type} {d : ℕ} (φ : Fin d → S → ℝ) (h : S → ℝ) (h0 : ∀ s, 0 ≤ h s) (m : ℕ) (x : ℕ → S) :
    cloudSum φ h m x = (1 + Matrix.of fun r s : Fin d =>
      (∑ i ∈ Finset.range m, h (x i) * (φ r (x i) * φ s (x i))) / m).det := by
  let P : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun i r => psi φ h r (x i)
  let Q : Matrix (Fin d) (Fin m) ℝ := Matrix.of fun r i => psi φ h r (x i) / m
  have hPQ : P * Q = Matrix.of fun i j : Fin m => kern (psi φ h) (x i) (x j) / m := by
    ext i j
    simp only [P, Q, Matrix.mul_apply, Matrix.of_apply, kern, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hQP : Q * P = Matrix.of fun r s : Fin d =>
      (∑ i ∈ Finset.range m, h (x i) * (φ r (x i) * φ s (x i))) / m := by
    ext r s
    simp only [P, Q, Matrix.mul_apply, Matrix.of_apply, psi, Finset.sum_div]
    rw [← Fin.sum_univ_eq_sum_range (fun i => h (x i) * (φ r (x i) * φ s (x i)) / m)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Real.mul_self_sqrt (h0 (x i))
    calc _ = (Real.sqrt (h (x i)) * Real.sqrt (h (x i))) * (φ r (x i) * φ s (x i)) / m := by ring
      _ = _ := by rw [this]
  rw [← hQP, ← Matrix.det_one_add_mul_comm, hPQ, det_one_add_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.prod_coe_sort A (fun i => h (x i)), weight_det φ h h0 (fun i : A => x i.1)]
  rfl

lemma weight_nonneg {S : Type} {d : ℕ} (φ : Fin d → S → ℝ) {n : Type} [Fintype n] [DecidableEq n]
    (x : n → S) (m : ℕ) : 0 ≤ (Matrix.of fun i j => kern φ (x i) (x j) / (m : ℝ)).det := by
  let P : Matrix n (Fin d) ℝ := Matrix.of fun i r => φ r (x i)
  have : (Matrix.of fun i j => kern φ (x i) (x j) / (m : ℝ)) = (1 / (m : ℝ)) • (P * P.conjTranspose) := by
    ext i j
    simp [P, Matrix.mul_apply, kern, div_eq_inv_mul]
  rw [this]
  exact ((Matrix.posSemidef_self_mul_conjTranspose P).smul (by positivity)).det_nonneg

lemma cloud_bounds {S : Type} {d : ℕ} (φ : Fin d → S → ℝ) (h : S → ℝ) (h0 : ∀ s, 0 ≤ h s ∧ h s ≤ 1)
    (m : ℕ) (x : ℕ → S) :
    1 ≤ cloudSum φ (fun _ => 1) m x ∧ 0 ≤ cloudSum φ h m x ∧
      cloudSum φ h m x ≤ cloudSum φ (fun _ => 1) m x := by
  refine ⟨?_, ?_, ?_⟩
  · unfold cloudSum
    refine le_trans ?_ (Finset.single_le_sum (fun A _ => ?_) (Finset.mem_univ (∅ : Finset (Fin m))))
    · simp
    · exact mul_nonneg (by simp) (weight_nonneg φ (fun i : A => x i.1) m)
  · exact Finset.sum_nonneg fun A _ => mul_nonneg (Finset.prod_nonneg fun i _ => (h0 _).1)
      (weight_nonneg φ (fun i : A => x i.1) m)
  · refine Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_right ?_
      (weight_nonneg φ (fun i : A => x i.1) m)
    simpa using Finset.prod_le_one (s := A) (f := fun i : Fin m => h (x i)) (fun i _ => (h0 _).1) (fun i _ => (h0 _).2)

/-- principal minors, counted through maps `Fin k → Fin d` -/
lemma sum_maps {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    ∑ r : Fin k → Fin d, (G.submatrix r r).det =
      (k.factorial : ℝ) * ∑ s ∈ Finset.univ.powersetCard k,
        (G.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det := by
  classical
  have h1 : ∑ r : Fin k → Fin d, (G.submatrix r r).det =
      ∑ r ∈ Finset.univ.filter (fun r : Fin k → Fin d => Function.Injective r), (G.submatrix r r).det := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
    have hr' : ¬ Function.Injective r := fun h => hr (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hr'
    exact Matrix.det_zero_of_row_eq hne (by ext l; simp [hij])
  rw [h1, Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.powersetCard k) (g := fun r => Finset.univ.image r)]
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hsk : s.card = k := (Finset.mem_powersetCard.1 hs).2
    have hc : Fintype.card (Fin k ≃ s) = k.factorial := by
      rw [Fintype.card_equiv (s.equivFinOfCardEq hsk).symm, Fintype.card_fin]
    have : ∑ e : Fin k ≃ s, (G.submatrix (fun i => (e i : Fin d)) (fun i => (e i : Fin d))).det =
        (k.factorial : ℝ) * (G.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det := by
      rw [← hc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun e _ => ?_
      exact Matrix.det_submatrix_equiv_self e (G.submatrix (Subtype.val : s → Fin d) Subtype.val)
    rw [← this]
    symm
    refine Finset.sum_bij (fun e _ i => (e i : Fin d)) ?_ ?_ ?_ ?_
    · intro e _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Subtype.val_injective.comp e.injective, ?_⟩
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun ha => ⟨e.symm ⟨a, ha⟩, by simp⟩⟩
    · intro e _ e' _ h
      ext i
      exact congrArg Fin.val (congrFun h i)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hm : ∀ i, r i ∈ s := fun i => by
        rw [← hr.2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      refine ⟨Equiv.ofBijective (fun i => (⟨r i, hm i⟩ : s)) ⟨?_, ?_⟩, Finset.mem_univ _, ?_⟩
      · intro i j hij; exact hr.1 (congrArg Subtype.val hij)
      · rintro ⟨a, ha⟩
        rw [← hr.2] at ha
        obtain ⟨i, _, hi⟩ := Finset.mem_image.1 ha
        exact ⟨i, Subtype.ext hi⟩
      · rfl
    · intro e _; rfl
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ hr]; simp⟩

/-- Andreief's identity for one `k` -/
lemma andreief {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ] {d : ℕ}
    (ψ : Fin d → S → ℝ) (hi : ∀ r s, Integrable (fun x => ψ r x * ψ s x) μ) (k : ℕ) :
    ∫ x : Fin k → S, (Matrix.of fun i j => kern ψ (x i) (x j)).det ∂(Measure.pi fun _ => μ) =
      ∑ r : Fin k → Fin d, ((Matrix.of fun a b => ∫ x, ψ a x * ψ b x ∂μ).submatrix r r).det := by
  have e : ∀ x : Fin k → S, (Matrix.of fun i j => kern ψ (x i) (x j)).det =
      ∑ r : Fin k → Fin d, ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i, (ψ (r i) (x i) * ψ (r (σ i)) (x i)) := by
    intro x
    have h := (Matrix.detRowAlternating (n := Fin k) (R := ℝ)).toMultilinearMap.map_sum
      (fun (i : Fin k) (r : Fin d) => fun j => ψ r (x i) * ψ r (x j))
    have h' : (Matrix.of fun i j => kern ψ (x i) (x j)).det =
        ∑ r : Fin k → Fin d, (Matrix.of fun i j => ψ (r i) (x i) * ψ (r i) (x j)).det := by
      refine Eq.trans ?_ h
      change _ = Matrix.det _
      congr 1
      ext i j
      simp [kern, Finset.sum_apply]
    rw [h']
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    simp only [Matrix.of_apply, Finset.prod_mul_distrib]
    rw [mul_comm, mul_comm (∏ i, ψ (r i) (x i)), Equiv.prod_comp σ (fun i => ψ (r i) (x i))]
  have hint : ∀ (r : Fin k → Fin d) (σ : Equiv.Perm (Fin k)), Integrable (fun x : Fin k → S =>
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, (ψ (r i) (x i) * ψ (r (σ i)) (x i))) (Measure.pi fun _ => μ) :=
    fun r σ => (Integrable.fintype_prod (f := fun i y => ψ (r i) y * ψ (r (σ i)) y)
      (μ := fun _ => μ) fun i => hi _ _).const_mul _
  simp_rw [e]
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun σ _ => hint r σ]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum _ fun σ _ => hint r σ, ← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_const_mul, integral_fintype_prod_eq_prod (fun i y => ψ (r i) y * ψ (r (σ i)) y)]
  simp

lemma cont_eq {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ] {d : ℕ}
    (φ : Fin d → S → ℝ) (h : S → ℝ) (h0 : ∀ s, 0 ≤ h s)
    (hi : ∀ r s, Integrable (fun x => h x * (φ r x * φ s x)) μ) :
    contSum μ φ h = (1 + Matrix.of fun r s : Fin d => ∫ x, h x * (φ r x * φ s x) ∂μ).det := by
  have e : ∀ r s x, psi φ h r x * psi φ h s x = h x * (φ r x * φ s x) := by
    intro r s x
    have := Real.mul_self_sqrt (h0 x)
    calc _ = (Real.sqrt (h x) * Real.sqrt (h x)) * (φ r x * φ s x) := by unfold psi; ring
      _ = _ := by rw [this]
  set G : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r s => ∫ x, h x * (φ r x * φ s x) ∂μ with hG
  have hk : ∀ k : ℕ, (∫ x : Fin k → S, (∏ i, h (x i)) * (Matrix.of fun i j => kern φ (x i) (x j)).det
      ∂(Measure.pi fun _ => μ)) / (k.factorial : ℝ) = ∑ s ∈ Finset.univ.powersetCard k,
        (G.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det := by
    intro k
    have h1 : ∀ x : Fin k → S, (∏ i, h (x i)) * (Matrix.of fun i j => kern φ (x i) (x j)).det =
        (Matrix.of fun i j => kern (psi φ h) (x i) (x j)).det := by
      intro x; simpa using weight_det φ h h0 x 1
    simp_rw [h1]
    rw [andreief μ (psi φ h) (fun r s => by simpa only [e] using hi r s)]
    simp_rw [e]
    rw [← hG, sum_maps]
    field_simp
  unfold contSum
  simp_rw [hk]
  rw [tsum_eq_sum (s := Finset.range (d + 1)), det_one_add_sum]
  · rw [← Finset.powerset_univ, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.powerset)
      (t := Finset.range (d + 1)) (g := Finset.card)]
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext s; simp [Finset.mem_powersetCard]
    · intro s _
      have := Finset.card_le_univ s
      simp only [Fintype.card_fin] at this
      simp; omega
  · intro k hk'
    rw [Finset.powersetCard_eq_empty.2, Finset.sum_empty]
    simp only [Finset.mem_range, not_lt] at hk'
    simp; omega

lemma ae_lim {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ] {d : ℕ}
    (φ : Fin d → S → ℝ) (hφ : ∀ r, Measurable (φ r)) (h : S → ℝ) (hm : Measurable h) (h0 : ∀ s, 0 ≤ h s)
    (hi : ∀ r s, Integrable (fun x => h x * (φ r x * φ s x)) μ) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => μ),
      Tendsto (fun m => cloudSum φ h m x) atTop (𝓝 (contSum μ φ h)) := by
  have key : ∀ r s, ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => μ), Tendsto (fun m : ℕ =>
      (∑ i ∈ Finset.range m, h (x i) * (φ r (x i) * φ s (x i))) / m) atTop
      (𝓝 (∫ x, h x * (φ r x * φ s x) ∂μ)) := by
    intro r s
    let f : S → ℝ := fun x => h x * (φ r x * φ s x)
    have hf : Measurable f := by fun_prop
    have mp : ∀ i : ℕ, MeasurePreserving (fun x : ℕ → S => x i) (Measure.infinitePi fun _ => μ) μ :=
      fun i => measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i
    have hmap : ∀ i : ℕ, (Measure.infinitePi fun _ : ℕ => μ).map (fun x : ℕ → S => f (x i)) = μ.map f := by
      intro i
      rw [← (mp i).map_eq, Measure.map_map hf (by fun_prop)]; rw [(mp i).map_eq]; rfl
    have hint : Integrable (fun x : ℕ → S => f (x 0)) (Measure.infinitePi fun _ : ℕ => μ) :=
      (mp 0).integrable_comp_of_integrable (hi r s)
    have := ProbabilityTheory.strong_law_ae_real (μ := Measure.infinitePi fun _ : ℕ => μ)
      (fun (i : ℕ) (x : ℕ → S) => f (x i)) hint
      (fun i j hij => (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => μ)
        (X := fun _ => f) fun _ => hf).indepFun hij)
      (fun i => ⟨(hf.comp (measurable_pi_apply i)).aemeasurable, (hf.comp (measurable_pi_apply 0)).aemeasurable, by rw [hmap i, hmap 0]⟩)
    have hI : ∫ x : ℕ → S, f (x 0) ∂(Measure.infinitePi fun _ : ℕ => μ) = ∫ x, f x ∂μ := by
      rw [← (mp 0).map_eq, integral_map (mp 0).measurable.aemeasurable hf.aestronglyMeasurable, (mp 0).map_eq]
    rw [hI] at this
    exact this
  have key' := ae_all_iff.2 fun r => ae_all_iff.2 fun s => key r s
  filter_upwards [key'] with x hx
  rw [cont_eq μ φ h h0 hi]
  simp_rw [cloud_eq φ h h0]
  have hc : Continuous fun M : Matrix (Fin d) (Fin d) ℝ => (1 + M).det := by fun_prop
  refine (hc.tendsto _).comp (f := fun m : ℕ => Matrix.of fun r s : Fin d =>
      (∑ i ∈ Finset.range m, h (x i) * (φ r (x i) * φ s (x i))) / (m : ℝ)) ?_
  exact tendsto_pi_nhds.2 fun r => tendsto_pi_nhds.2 fun s => hx r s

lemma meas_cloud {S : Type} [MeasurableSpace S] {d : ℕ} (φ : Fin d → S → ℝ) (hφ : ∀ r, Measurable (φ r))
    (h : S → ℝ) (hm : Measurable h) (m : ℕ) : Measurable (cloudSum φ h m) := by
  unfold cloudSum kern
  simp only [Matrix.det_apply', Matrix.of_apply]
  fun_prop

end P451077

open P451077 MeasureTheory Filter Topology OMA.S_mo_451077_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_451077_c2.main := by
  intro S _ μ _ d φ hφ hL h hm h0
  have hprod : ∀ r s, Integrable (fun x => φ r x * φ s x) μ := fun r s => (hL r).integrable_mul (hL s)
  have hi : ∀ r s, Integrable (fun x => h x * (φ r x * φ s x)) μ := fun r s =>
    (hprod r s).bdd_mul (c := 1) hm.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h0 x).1]; exact (h0 x).2)
  have L1 := ae_lim μ φ hφ h hm (fun s => (h0 s).1) hi
  have L2 := ae_lim μ φ hφ (fun _ => 1) measurable_const (fun _ => zero_le_one)
    (fun r s => by simpa using hprod r s)
  have A : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => μ),
      Tendsto (fun m => cloudGF φ h m x) atTop (𝓝 (contGF μ φ h)) := by
    filter_upwards [L1, L2] with x h1 h2
    have : 1 ≤ contSum μ φ (fun _ => 1) :=
      ge_of_tendsto h2 (Eventually.of_forall fun m => (cloud_bounds φ h h0 m x).1)
    exact h1.div h2 (by linarith)
  refine ⟨A, ?_⟩
  have := tendsto_integral_of_dominated_convergence (μ := Measure.infinitePi fun _ : ℕ => μ)
    (F := fun m x => cloudGF φ h m x) (f := fun _ => contGF μ φ h) (fun _ => 1)
    (fun m => ((meas_cloud φ hφ h hm m).div
      (meas_cloud φ hφ (fun _ => 1) measurable_const m)).aestronglyMeasurable)
    (integrable_const _) (fun m => ae_of_all _ fun x => ?_) A
  · simpa using this
  · obtain ⟨a, b, c⟩ := cloud_bounds φ h h0 m x
    rw [cloudGF, Real.norm_of_nonneg (div_nonneg b (by linarith))]
    exact (div_le_one (by linarith)).2 c
