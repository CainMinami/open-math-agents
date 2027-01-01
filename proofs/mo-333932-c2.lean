import OMAStatements.S_mo_333932_c2
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open OMA.S_mo_333932_c2
noncomputable section

namespace PieceProof

private lemma pull (f : ℝ → ℝ) (a b x : ℝ) (ha : a ≠ 0) :
    LocallyLinear (fun y => f (a*y+b)) x ↔ LocallyLinear f (a*x+b) := by
  constructor
  · rintro ⟨m,c,h⟩
    refine ⟨m/a,c-m*b/a,?_⟩
    have ht : Tendsto (fun y : ℝ => (y-b)/a) (𝓝 (a*x+b)) (𝓝 x) := by
      have hh := (show Continuous (fun y : ℝ => (y-b)/a) by fun_prop).tendsto (a*x+b)
      simpa [ha] using hh
    filter_upwards [ht.eventually h] with y hy
    change f (a*((y-b)/a)+b) = _ at hy
    rw [show a*((y-b)/a)+b = y by field_simp; ring] at hy
    rw [hy]
    field_simp
    ring
  · rintro ⟨m,c,h⟩
    refine ⟨m*a,m*b+c,?_⟩
    filter_upwards [((show Continuous (fun y : ℝ => a*y+b) by fun_prop).tendsto x).eventually h]
      with y hy
    rw [hy]
    ring

private lemma counted (φ : ℝ → ℝ) (s : Finset ℝ) (hs : knots φ = ↑s) (l r : ℝ) :
    count φ l r = fun p => 1 + ∑ t ∈ s, (crossing l r t).indicator (1 : ℝ × ℝ → ℝ) p := by
  classical
  funext p
  unfold count pieces
  by_cases ha : p.1 = 0
  · have he : knots (fun x => φ (p.1*x+p.2)) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      exact hx ⟨0,φ p.2, Eventually.of_forall fun y => by simp [ha]⟩
    rw [he]
    simp [crossing,ha,Set.indicator]
  let u := s.filter (fun t => p ∈ crossing l r t)
  let g := fun t : ℝ => (t-p.2)/p.1
  have hi : Function.Injective g := by
    intro a b h
    unfold g at h
    field_simp at h
    linarith
  have he : Ioo l r ∩ knots (fun x => φ (p.1*x+p.2)) = g '' (↑u : Set ℝ) := by
    ext x
    have hx : g (p.1*x+p.2) = x := by simp [g,ha]
    have hk : x ∈ knots (fun x => φ (p.1*x+p.2)) ↔ p.1*x+p.2 ∈ s := by
      change ¬ LocallyLinear _ _ ↔ p.1*x+p.2 ∈ (↑s : Set ℝ)
      rw [pull φ _ _ _ ha, ← hs]
      rfl
    rw [mem_inter_iff,hk]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨_,Finset.mem_filter.mpr ⟨h2,ha,show g _ ∈ Ioo l r from hx.symm ▸ h1⟩,hx⟩
    · rintro ⟨t,ht,hg⟩
      obtain ⟨ht',_,ht''⟩ := Finset.mem_filter.mp ht
      have ht0 := hi (hx.trans hg.symm)
      exact ⟨hg ▸ (show g t ∈ Ioo l r from ht''),ht0.symm ▸ ht'⟩
  rw [he,Set.ncard_image_of_injective _ hi,Set.ncard_coe_finset]
  simp only [Set.indicator,Pi.one_apply,Finset.sum_boole,u]

private lemma meas (l r t : ℝ) : MeasurableSet (crossing l r t) := by
  exact (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
    (measurableSet_Ioo.preimage (show Measurable (fun p : ℝ × ℝ => (t-p.2)/p.1) by fun_prop))

private theorem formula (φ : ℝ → ℝ) (s : Finset ℝ) (hs : knots φ = ↑s)
    (v w : ℝ≥0) (l r : ℝ) :
    Integrable (count φ l r) (law v w) ∧
    mean φ v w l r = 1 + ∑ t ∈ s, (law v w).real (crossing l r t) := by
  let : IsProbabilityMeasure (law v w) := by unfold law; infer_instance
  have h : ∀ t ∈ s, Integrable ((crossing l r t).indicator (1 : ℝ × ℝ → ℝ)) (law v w) :=
    fun t _ => (integrable_const (1 : ℝ)).indicator (meas l r t)
  unfold mean
  rw [counted φ s hs]
  have hsum := integrable_finsetSum s h
  refine ⟨(integrable_const _).add hsum,?_⟩
  rw [integral_add (integrable_const _) hsum, integral_finsetSum s h]
  simp [integral_indicator_one (meas _ _ _)]

private def roof (s : Finset ℝ) (x : ℝ) := ∑ t ∈ s, |x-t|

private lemma away (s : Finset ℝ) (x : ℝ) (h : x ∉ s) :
    LocallyLinear (roof s) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,Eventually.of_forall fun y => by simp [roof]⟩
  | @insert t s ht ih =>
    simp only [Finset.mem_insert,not_or] at h
    obtain ⟨m,c,hc⟩ := ih h.2
    rcases lt_or_gt_of_ne h.1 with hlt | hgt
    · refine ⟨m-1,c+t,?_⟩
      filter_upwards [hc,Iio_mem_nhds hlt] with y hy hy'
      unfold roof at hy ⊢
      rw [Finset.sum_insert ht,hy,abs_of_neg (sub_neg.mpr hy')]
      ring
    · refine ⟨m+1,c-t,?_⟩
      filter_upwards [hc,Ioi_mem_nhds hgt] with y hy hy'
      unfold roof at hy ⊢
      rw [Finset.sum_insert ht,hy,abs_of_pos (sub_pos.mpr hy')]
      ring

private lemma exactKnots (s : Finset ℝ) : knots (roof s) = ↑s := by
  classical
  ext x
  change ¬ LocallyLinear (roof s) x ↔ x ∈ s
  constructor
  · exact fun h => Classical.byContradiction fun h' => h (away s x h')
  intro hx hl
  obtain ⟨m,c,h⟩ := hl
  obtain ⟨a,b,h'⟩ := away (s.erase x) x (Finset.notMem_erase _ _)
  have hh : ∀ᶠ y in 𝓝 x, |y-x| = (m-a)*y + (c-b) := by
    filter_upwards [h,h'] with y hy hy'
    have he : roof (s.erase x) y + |y-x| = roof s y :=
      Finset.sum_erase_add s (fun t => |y-t|) hx
    rw [hy,hy'] at he
    linarith
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp hh
  have hp := hd' (y := x+d/2) (by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos (by linarith : 0 < d/2)]; linarith)
  have hm := hd' (y := x-d/2) (by rw [Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (by linarith : 0 < d/2)]; linarith)
  have hz := hh.self_of_nhds
  rw [sub_self,abs_zero] at hz
  rw [abs_of_pos (by linarith : 0 < x+d/2-x)] at hp
  rw [abs_of_neg (by linarith : x-d/2-x < 0)] at hm
  linarith

private instance prob : IsProbabilityMeasure (law 1 1) := by unfold law; infer_instance

private def box : Set (ℝ × ℝ) := Ioo 3 4 ×ˢ Ioo (-1) 0

private lemma box_pos : 0 < (law 1 1).real box := by
  have hp (a b : ℝ) (h : a < b) : gaussianReal 0 1 (Ioo a b) ≠ 0 := by
    intro hz
    have hh := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0) hz
    exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr h)).ne' hh
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [law,box,Measure.prod_prod]
  exact mul_ne_zero (hp _ _ (by norm_num)) (hp _ _ (by norm_num))

private lemma lower (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (law 1 1).real box ≤ (law 1 1).real (crossing 0 1 t) := by
  refine measureReal_mono ?_
  rintro ⟨a,b⟩ ⟨⟨ha,_⟩,⟨hb,hb'⟩⟩
  change 3 < a at ha
  change -1 < b at hb
  change b < 0 at hb'
  obtain ⟨ht,ht'⟩ := ht
  have ha' : 0 < a := by linarith
  exact ⟨ha'.ne', div_pos (by linarith : 0 < t-b) ha', (div_lt_iff₀ ha').mpr (by change t-b < 1*a; linarith)⟩

private lemma vanish (t : ℝ) :
    Tendsto (fun n : ℕ => (law 1 1).real (crossing n (n+1) t)) atTop (𝓝 0) := by
  let F (n : ℕ) := (crossing n (n+1) t).indicator (1 : ℝ × ℝ → ℝ)
  have h : Tendsto (fun n => ∫ p, F n p ∂law 1 1) atTop
      (𝓝 (∫ _p : ℝ × ℝ, (0 : ℝ) ∂law 1 1)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro n
      exact ((integrable_const (μ := law 1 1) (1 : ℝ)).indicator (meas n (n+1) t)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      apply ae_of_all
      intro p
      by_cases h : p ∈ crossing n (n+1) t <;> simp [F,h]
    · apply ae_of_all
      intro p
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((t-p.2)/p.1))]
        with n hn
      exact (indicator_of_notMem (show p ∉ crossing n (n+1) t from fun h => (not_lt.mpr hn) h.2.1) _).symm
  simpa [F,integral_indicator_one (meas _ _ _)] using h

private lemma far (s : Finset ℝ) :
    Tendsto (fun n : ℕ => mean (roof s) 1 1 n (n+1)) atTop (𝓝 1) := by
  have h := tendsto_finsetSum s (fun t _ => vanish t)
  simp only [Finset.sum_const_zero] at h
  simp_rw [(formula _ s (exactKnots s) 1 1 _ _).2]
  simpa using h.const_add (1 : ℝ)

theorem gap (C : ℝ) (_hC : 1 ≤ C) :
    ∃ (T : ℕ) (φ : ℝ → ℝ) (n : ℕ), 2 ≤ T ∧ Continuous φ ∧
        (knots φ).Finite ∧ (knots φ).ncard + 1 = T ∧
        C * mean φ 1 1 n (n + 1) < mean φ 1 1 0 1 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (C / (law 1 1).real box)
  have hk' := (div_lt_iff₀ box_pos).mp hk
  obtain ⟨s,hs,hcard⟩ := (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).exists_subset_card_eq (k+1)
  have hbig : C * 1 < mean (roof s) 1 1 0 1 := by
    rw [(formula _ s (exactKnots s) 1 1 0 1).2]
    have hb : (∑ _t ∈ s, (law 1 1).real box) ≤
        ∑ t ∈ s, (law 1 1).real (crossing 0 1 t) :=
      Finset.sum_le_sum fun t ht => lower t (hs ht)
    rw [Finset.sum_const,nsmul_eq_mul,hcard] at hb
    push_cast at hb
    linarith [box_pos]
  obtain ⟨n,hn⟩ := (((far s).const_mul C).eventually (gt_mem_nhds hbig)).exists
  refine ⟨s.card+1,roof s,n,by omega,?_,?_,?_,hn⟩
  · unfold roof
    fun_prop
  · rw [exactKnots]
    exact s.finite_toSet
  · simp [exactKnots]

private lemma firstLayer (φ : ℝ → ℝ) (hf : (knots φ).Finite) (l r : ℝ) :
    average φ 1 1 1 l r = mean φ 1 1 l r := by
  have hi := (formula φ hf.toFinset hf.coe_toFinset.symm 1 1 l r).1
  have hp := measurePreserving_eval (fun _ : Fin 1 => law 1 1) (0 : Fin 1)
  have hm : AEStronglyMeasurable (count φ l r)
      (Measure.map (Function.eval (0 : Fin 1)) (Measure.pi (fun _ : Fin 1 => law 1 1))) := by
    rw [hp.map_eq]
    exact hi.aestronglyMeasurable
  have he := integral_map hp.measurable.aemeasurable hm
  rw [hp.map_eq] at he
  unfold mean OMA.S_mo_333932_c2.average
  rw [he]
  have h1 : List.finRange 1 = [0] := by decide
  have hn (p : Fin 1 → ℝ × ℝ) :
      network φ 1 p = fun x => φ ((p 0).1*x+(p 0).2) := by
    funext x
    simp only [network,h1,List.foldl_cons,List.foldl_nil]
  simp only [hn,Function.eval,count]

private theorem impossible : ¬ (∃ K : ℝ, 1 ≤ K ∧ ∃ E, UniformEstimate K E) := by
  rintro ⟨K,hK,E,hE⟩
  obtain ⟨T,φ,n,hT,hφ,hf,hcard,hgap⟩ := gap (K*K) (by nlinarith)
  have h (l : ℝ) := hE T 1 1 1 l (l+1) φ hT le_rfl one_pos one_pos
    (by linarith) hφ hf hcard
  have hnear := (h 0).2
  have hfar := (h n).1
  rw [zero_add,sub_zero,firstLayer φ hf] at hnear
  rw [add_sub_cancel_left,firstLayer φ hf] at hfar
  rw [mul_assoc] at hgap
  exact hgap.not_ge (hnear.trans (mul_le_mul_of_nonneg_left hfar (by linarith)))

end PieceProof

theorem OMA.solution : type_of% @OMA.S_mo_333932_c2.main := by
  exact ⟨fun φ s _ hs v w l r _ => PieceProof.formula φ s hs v w l r, PieceProof.gap, PieceProof.impossible⟩

end
