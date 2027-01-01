import OMAStatements.S_mo_166228_c2

open OMA.S_mo_166228_c2 MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace FourPoints

private theorem noUniform : ¬ ∃ μ : Measure Point, IsProbabilityMeasure μ ∧
    μ.IsAddLeftInvariant := by
  rintro ⟨μ, h, hi⟩
  have htop := measure_univ_of_isAddLeftInvariant μ
  exact (measure_ne_top μ univ) htop

private def A : Set Quad := {q | inside q.1 q.2.1 q.2.2.1 q.2.2.2}

private theorem decomp (a b c d : Point) :
    inside a b c d ↔ ∃ u ∈ segment ℝ c d, a ∈ segment ℝ b u := by
  simp [inside, ← convexJoin_singleton_segment]

/- 用两个闭区间参数描述三角形，再投影掉紧参数空间。 -/
private theorem closedA : IsClosed A := by
  let T := Icc (0:ℝ) 1
  let F : Quad × (T × T) → Point := fun z =>
    (1 - z.2.1.val) • z.1.2.1 + z.2.1.val •
      ((1 - z.2.2.val) • z.1.2.2.1 + z.2.2.val • z.1.2.2.2)
  have h : A = Prod.fst '' {z | F z = z.1.1} := by
    ext ⟨a,b,c,d⟩
    change inside a b c d ↔ _
    rw [decomp]
    simp only [segment_eq_image, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨u, ⟨s, hs, rfl⟩, t, ht, h⟩
      exact ⟨((a,b,c,d),⟨t,ht⟩,⟨s,hs⟩), h, rfl⟩
    · rintro ⟨⟨q, t, s⟩, h, rfl⟩
      exact ⟨_, ⟨s.val,s.property,rfl⟩, t.val, t.property, h⟩
  rw [h]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_eq (by unfold F; fun_prop) (by fun_prop))

private theorem nullPair (μ : Measure Point) (hac : μ ≪ volume) (a b : Point) :
    μ (segment ℝ a b) = 0 := by
  apply hac
  rw [← convexHull_pair]
  refine measure_mono_null (convexHull_subset_affineSpan _) (Measure.addHaar_affineSubspace
    volume _ ?_)
  intro he
  have h := (collinear_pair ℝ a b).finrank_le_one
  rw [← direction_affineSpan, he, AffineSubspace.direction_top, finrank_top] at h
  norm_num [Point, Module.finrank_prod] at h

/- 消去两个相互包含关系中的权重。若两点不同，则第一点在其余两点的线段上。 -/
private theorem overlap {p q r s : Point} (hp : inside p q r s) (hq : inside q p r s) :
    p ∈ ({q} : Set Point) ∪ segment ℝ r s := by
  obtain ⟨u, hu, a,b,ha,hb,hab,hp'⟩ := (decomp ..).mp hp
  obtain ⟨v, hv, c,d,hc,hd,hcd,hq'⟩ := (decomp ..).mp hq
  rcases hb.eq_or_lt with hb' | hb'
  · left
    rw [← hb', add_zero] at hab
    simpa [hab, ← hb'] using hp'.symm
  right
  obtain ⟨w, hw, ew⟩ := (convex_segment r s).exists_mem_add_smul_eq hv hu
    (mul_nonneg ha hd) hb
  have hn : 0 < a*d + b := add_pos_of_nonneg_of_pos (mul_nonneg ha hd) hb'
  have H : (a*d + b) • w = (a*d + b) • p := by
    rw [ew]
    have hv' : a*d + b = 1 - a*c := by nlinarith
    rw [hv', sub_smul, one_smul, eq_sub_iff_add_eq]
    calc
      _ = a • (c • p + d • v) + b • u := by module
      _ = p := by rw [hq', hp']
  rwa [smul_right_injective _ hn.ne' H] at hw

private def rot (q : Quad) : Quad := (q.2.1, q.2.2.1, q.2.2.2, q.1)
private abbrev law (μ : Measure Point) := μ.prod (μ.prod (μ.prod μ))

private theorem cycle (μ : Measure Point) [IsProbabilityMeasure μ] :
    MeasurePreserving rot (law μ) (law μ) := by
  have h₁ := Measure.measurePreserving_swap (μ := μ) (ν := μ.prod (μ.prod μ))
  have h₂ := measurePreserving_prodAssoc μ (μ.prod μ) μ
  have h₃ := measurePreserving_prodAssoc μ μ μ
  exact ((MeasurePreserving.id μ).prod h₃).comp (h₂.comp h₁)

private def B := rot ⁻¹' A
private def C := rot ⁻¹' B
private def D := rot ⁻¹' C

private theorem mA : MeasurableSet A := closedA.measurableSet
private theorem mB : MeasurableSet B := mA.preimage (by unfold rot; fun_prop)
private theorem mC : MeasurableSet C := mB.preimage (by unfold rot; fun_prop)
private theorem mD : MeasurableSet D := mC.preimage (by unfold rot; fun_prop)

private theorem perm1 {a b c d : Point} (h : inside a b c d) : inside a c b d := by
  unfold inside at *
  rwa [insert_comm]
private theorem perm2 {a b c d : Point} (h : inside a b c d) : inside a d b c := by
  unfold inside at *
  rw [insert_comm, pair_comm d c]
  exact h

private theorem negligible (μ : Measure Point) [IsProbabilityMeasure μ] (hac : μ ≪ volume) :
    law μ (A ∩ (B ∪ (C ∪ D))) = 0 := by
  unfold law
  rw [Measure.prod_apply_symm (mA.inter (mB.union (mC.union mD)))]
  suffices H : ∀ t : Point × Point × Point,
      μ ((fun x => (x,t)) ⁻¹' (A ∩ (B ∪ (C ∪ D)))) = 0 by
    simp_rw [H]
    simp
  rintro ⟨b,c,d⟩
  have h0 (x y z : Point) : μ ({x} ∪ segment ℝ y z) = 0 :=
    measure_union_null (by simpa using nullPair μ hac x x) (nullPair μ hac y z)
  refine measure_mono_null ?_ (measure_union_null (h0 b c d)
    (measure_union_null (h0 c b d) (h0 d b c)))
  intro a
  change inside a b c d ∧ (inside b c d a ∨ inside c d a b ∨ inside d a b c) → _
  rintro ⟨ha,hb|hc|hd⟩
  · exact Or.inl (overlap ha (perm2 hb))
  · exact Or.inr (Or.inl (overlap (perm1 ha) (perm2 (perm2 hc))))
  · exact Or.inr (Or.inr (overlap (perm2 ha) hd))

/- 以循环置换归约到同一个事件。固定后三个点，用 Tonelli 定理计算截面测度。 -/
private theorem sylvester (μ : Measure Point) [IsProbabilityMeasure μ] (hac : μ ≪ volume) :
    law μ {q | convexFour q} + 4 * (∫⁻ t : Point × Point × Point,
        μ (convexHull ℝ ({t.1,t.2.1,t.2.2} : Set Point)) ∂μ.prod (μ.prod μ)) = 1 := by
  have first : law μ A = ∫⁻ t : Point × Point × Point,
      μ (convexHull ℝ ({t.1,t.2.1,t.2.2} : Set Point)) ∂μ.prod (μ.prod μ) :=
    Measure.prod_apply_symm mA
  have splitA (T : Set Quad) (ht : T ⊆ B ∪ (C ∪ D)) :
      law μ (A ∪ T) = law μ A + law μ T := by
    have h := measure_union_add_inter' (μ := law μ) mA T
    rw [measure_mono_null (inter_subset_inter_right A ht) (negligible μ hac), add_zero] at h
    exact h
  have hB : law μ B = law μ A := (cycle μ).measure_preimage mA.nullMeasurableSet
  have hBC : law μ (B ∪ C) = law μ A + law μ A := by
    calc
      _ = law μ (A ∪ B) := (cycle μ).measure_preimage (mA.union mB).nullMeasurableSet
      _ = _ := by rw [splitA B subset_union_left, hB]
  have hBCD : law μ (B ∪ (C ∪ D)) = law μ A + (law μ A + law μ A) := by
    calc
      _ = law μ (A ∪ (B ∪ C)) :=
        (cycle μ).measure_preimage (mA.union (mB.union mC)).nullMeasurableSet
      _ = _ := by rw [splitA _ (union_subset_union (Subset.refl B) subset_union_left), hBC]
  have hf : {q | convexFour q} = (A ∪ (B ∪ (C ∪ D)))ᶜ := by
    ext ⟨a,b,c,d⟩
    simp [convexFour, D, C, B, A, rot]
  rw [hf, ← first, add_comm]
  have h := measure_add_measure_compl (μ := law μ) (mA.union (mB.union (mC.union mD)))
  rw [splitA _ (Subset.refl _), hBCD, measure_univ] at h
  convert h using 2
  ring

local instance : MeasurableSpace Order5 := ⊤
local instance : DiscreteMeasurableSpace Order5 := ⟨fun _ => trivial⟩

/- 用两个闭区间参数描述三角形，再投影掉紧参数空间。 -/
private theorem closedAt (a b c d : Fin 5) :
    IsClosed {x : Sample | inside (x a) (x b) (x c) (x d)} :=
  closedA.preimage (f := fun x : Sample => (x a,x b,x c,x d)) (by fun_prop)

private theorem mStep : Measurable (fun z : Sample × Order5 => step z.1 z.2) := by
  classical
  apply measurable_from_prod_countable_left
  rintro (_|⟨a, _|⟨b, _|⟨c, _|⟨d,l⟩⟩⟩⟩)
  all_goals try exact measurable_const
  have keep (a b c d : Fin 5) :
      Measurable (fun x : Sample => if inside (x a) (x b) (x c) (x d)
        then ([] : Order5) else [a]) :=
    Measurable.ite (closedAt a b c d).measurableSet measurable_const measurable_const
  have cat {f g : Sample → Order5} (hf : Measurable f) (hg : Measurable g) :
      Measurable (fun x => f x ++ g x) :=
    (Measurable.of_discrete (f := fun p : Order5 × Order5 => p.1 ++ p.2)).comp (hf.prodMk hg)
  exact cat (cat (cat (cat (keep a b c d) (keep b c d a)) (keep c d a b))
    (keep d a b c)) measurable_const

private def base : Order5 := [0,1,2,3,4]

private def ratio (i : ℕ) (o : Sample → Order5) (x : Sample) : ℝ≥0∞ :=
  (((step x)^[i] (o x)).length : ℝ≥0∞) / 5

private theorem mRatio (i : ℕ) {o : Sample → Order5} (ho : Measurable o) :
    Measurable (ratio i o) := by
  have h : Measurable (fun x : Sample => (step x)^[i] (o x)) := by
    induction i with
    | zero => exact ho
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact mStep.comp (measurable_id.prodMk ih)
  exact (Measurable.of_discrete (f := fun l : Order5 => (l.length : ℝ≥0∞) / 5)).comp h

private theorem stepBound (x : Sample) (l : Order5) : (step x l).length ≤ l.length := by
  rcases l with _|⟨a, _|⟨b, _|⟨c, _|⟨d,l⟩⟩⟩⟩
  all_goals try exact le_rfl
  simp only [step, List.length_append, List.length_cons]
  split_ifs <;> simp only [List.length_nil, List.length_cons] <;> omega

private theorem ratioBound (x : Sample) (i : ℕ) : ratio i (fun _ => base) x ≤ 1 := by
  have h : ((step x)^[i] base).length ≤ 5 := by
    induction i with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (stepBound ..).trans ih
  unfold ratio
  have he : (((step x)^[i] base).length : ℝ≥0∞) ≤ 5 := by exact_mod_cast h
  exact (ENNReal.div_le_div_right he 5).trans (by norm_num)

private def changeGroup (x : Sample) : Prop :=
  convexFour (x 0, x 1, x 2, x 3) ∧
    ¬ inside (x 0) (x 1) (x 2) (x 4) ∧ ¬ inside (x 1) (x 2) (x 4) (x 0) ∧
    ¬ inside (x 2) (x 4) (x 0) (x 1) ∧ inside (x 4) (x 0) (x 1) (x 2)

/- 换组时第一轮只淘汰第五点，此后四个点构成不动点。 -/
private theorem strict (x : Sample) (i : ℕ) (h : changeGroup x) :
    ratio (i+1) reorder x < ratio (i+1) (fun _ => base) x := by
  have hswap : reorder x = [0,1,2,4,3] := if_pos h
  obtain ⟨⟨h0,h1,h2,h3⟩,g0,g1,g2,g4⟩ := h
  have hb : step x base = base := by simp [base, step, h0,h1,h2,h3]
  have ha : step x [0,1,2,3] = [0,1,2,3] := by simp [step,h0,h1,h2,h3]
  have hr : step x (reorder x) = [0,1,2,3] := by simp [hswap,step,g0,g1,g2,g4]
  unfold ratio
  rw [Function.iterate_fixed hb, Function.iterate_succ_apply, hr, Function.iterate_fixed ha]
  apply ENNReal.div_lt_div_right (by norm_num) (by norm_num)
  norm_num [base]

private theorem weak (x : Sample) (i : ℕ) :
    ratio (i+1) reorder x ≤ ratio (i+1) (fun _ => base) x := by
  by_cases h : changeGroup x
  · exact (strict x i h).le
  · have he : reorder x = base := if_neg h
    unfold ratio
    rw [he]

private def area (a b c : Point) := (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

private theorem barycentric {p a b c : Point} (ha : 0 < area p b c)
    (hb : 0 < area a p c) (hc : 0 < area a b p) : inside p a b c := by
  let s : Set Point := convexHull ℝ {a,b,c}
  have cv : Convex ℝ s := convex_convexHull ..
  have ma : a ∈ s := subset_convexHull ℝ _ (by simp)
  have mb : b ∈ s := subset_convexHull ℝ _ (by simp)
  have mc : c ∈ s := subset_convexHull ℝ _ (by simp)
  obtain ⟨u, hu, eu⟩ := cv.exists_mem_add_smul_eq ma mb ha.le hb.le
  obtain ⟨v, hv, ev⟩ := cv.exists_mem_add_smul_eq hu mc (add_pos ha hb).le hc.le
  rw [eu] at ev
  have h : v = p := by
    apply smul_right_injective Point (add_pos (add_pos ha hb) hc).ne'
    dsimp only
    rw [ev]
    ext <;> simp [area] <;> ring
  exact h ▸ hv

private theorem outside {a b c d : Point} (f : Point →ₗ[ℝ] ℝ)
    (hb : f b < f a) (hc : f c < f a) (hd : f d < f a) : ¬ inside a b c d := by
  intro h
  have H : ({b,c,d} : Set Point) ⊆ {p | f p < f a}  := by
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hb
    · exact hc
    · exact hd
  exact lt_irrefl (f a) (convexHull_min H (convex_halfSpace_lt f.isLinear (f a)) h)

private def w : Sample :=
  ![(1/8,1/8), (5/8,1/8), (1/8,5/8), (5/8,5/8), (1/4,1/4)]

private def X := LinearMap.fst ℝ ℝ ℝ
private def Y := LinearMap.snd ℝ ℝ ℝ

/- 前四点组成正方形，第五点严格位于前三点的三角形中。
用严格的线性不等式和有向面积证明这些关系在小扰动下仍成立。 -/
private theorem near : {x | changeGroup x} ∈ 𝓝 w := by
  have out (a b c d : Fin 5) (f : Point →ₗ[ℝ] ℝ)
      (hb : f (w b) < f (w a)) (hc : f (w c) < f (w a)) (hd : f (w d) < f (w a)) :
      ∀ᶠ x : Sample in 𝓝 w, ¬ inside (x a) (x b) (x c) (x d) :=
    (closedAt a b c d).isOpen_compl.mem_nhds (outside f hb hc hd)
  have pos (a b c : Fin 5) (h : 0 < area (w a) (w b) (w c)) :
      ∀ᶠ x : Sample in 𝓝 w, 0 < area (x a) (x b) (x c) :=
    (isOpen_lt continuous_const (show Continuous (fun x : Sample => area (x a) (x b) (x c))
      by unfold area; fun_prop)).mem_nhds h
  have w0 : w 0 = (1/8,1/8) := rfl
  have w1 : w 1 = (5/8,1/8) := rfl
  have w2 : w 2 = (1/8,5/8) := rfl
  have w3 : w 3 = (5/8,5/8) := rfl
  have w4 : w 4 = (1/4,1/4) := rfl
  have h0 := out 0 1 2 3 (-(X+Y)) (by norm_num [w0,w1,w2,w3,w4,X,Y]) (by norm_num [w0,w1,w2,w3,w4,X,Y])
    (by norm_num [w0,w1,w2,w3,w4,X,Y])
  have h1 := out 1 2 3 0 (X-Y) (by norm_num [w0,w1,w2,w3,w4,X,Y]) (by norm_num [w0,w1,w2,w3,w4,X,Y])
    (by norm_num [w0,w1,w2,w3,w4,X,Y])
  have h2 := out 2 3 0 1 (Y-X) (by norm_num [w0,w1,w2,w3,w4,X,Y]) (by norm_num [w0,w1,w2,w3,w4,X,Y])
    (by norm_num [w0,w1,w2,w3,w4,X,Y])
  have h3 := out 3 0 1 2 (X+Y) (by norm_num [w0,w1,w2,w3,w4,X,Y]) (by norm_num [w0,w1,w2,w3,w4,X,Y])
    (by norm_num [w0,w1,w2,w3,w4,X,Y])
  have g0 := out 0 1 2 4 (-(X+Y)) (by norm_num [w0,w1,w2,w3,w4,X,Y]) (by norm_num [w0,w1,w2,w3,w4,X,Y])
    (by norm_num [w0,w1,w2,w3,w4,X,Y])
  have g1 := out 1 2 4 0 (X-Y) (by norm_num [w0,w1,w2,w3,w4,X,Y]) (by norm_num [w0,w1,w2,w3,w4,X,Y])
    (by norm_num [w0,w1,w2,w3,w4,X,Y])
  have g2 := out 2 4 0 1 (Y-X) (by norm_num [w0,w1,w2,w3,w4,X,Y]) (by norm_num [w0,w1,w2,w3,w4,X,Y])
    (by norm_num [w0,w1,w2,w3,w4,X,Y])
  filter_upwards [h0,h1,h2,h3,g0,g1,g2,pos 4 1 2 (by norm_num [w0,w1,w2,w4,area]),
    pos 0 4 2 (by norm_num [w0,w1,w2,w4,area]), pos 0 1 4 (by norm_num [w0,w1,w2,w4,area])]
    with x a b c d e f g u v t
  exact ⟨⟨a,b,c,d⟩,e,f,g,barycentric u v t⟩

private theorem regions (R : Set Point) (hR : R ∈ ({disc,square} : Set (Set Point))) :
    IsOpen R ∧ volume R ≠ ∞ ∧ ∀ i, w i ∈ R := by
  have hfin : volume (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ≠ ∞ :=
    (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  simp only [mem_insert_iff, mem_singleton_iff] at hR
  rcases hR with rfl | rfl
  · refine ⟨isOpen_lt (by fun_prop) continuous_const, measure_ne_top_of_subset ?_ hfin, ?_⟩
    · rintro ⟨a,b⟩ (h : a^2 + b^2 < 1)
      simp only [mem_prod, mem_Icc]
      constructor <;> constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
    · intro i
      fin_cases i <;> norm_num [disc,w]
  · refine ⟨isOpen_Ioo.prod isOpen_Ioo, measure_ne_top_of_subset ?_ hfin, ?_⟩
    · rintro ⟨a,b⟩ ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      simp only [mem_prod, mem_Icc]
      constructor <;> constructor <;> linarith
    · intro i
      fin_cases i <;> norm_num [square,w]

private theorem compareGroups (R : Set Point) (hR : R ∈ ({disc,square} : Set (Set Point)))
    (i : ℕ) : survival R reorder (i+1) < survival R (fun _ => [0,1,2,3,4]) (i+1) := by
  obtain ⟨ho,hf,hw⟩ := regions R hR
  let μ := ProbabilityTheory.cond (volume : Measure Point) R
  have hpos : volume R ≠ 0 := (ho.measure_pos volume ⟨_,hw 0⟩).ne'
  let : IsProbabilityMeasure μ := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hpos hf
  let ν := Measure.pi (fun _ : Fin 5 => μ)
  have hne : ν {x | changeGroup x} ≠ 0 := by
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp near
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (μ := ν) hs))
    unfold ν
    rw [Measure.pi_ball _ _ hr]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    unfold μ
    rw [ProbabilityTheory.cond_apply' Metric.isOpen_ball.measurableSet]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hf) (Measure.measure_pos_of_mem_nhds volume
      (inter_mem (ho.mem_nhds (hw j)) (Metric.ball_mem_nhds _ hr))).ne'
  change (∫⁻ x, ratio (i+1) reorder x ∂ν) < ∫⁻ x, ratio (i+1) (fun _ => base) x ∂ν
  refine lintegral_strict_mono_of_ae_le_of_ae_lt_on
    (mRatio _ measurable_const).aemeasurable ?_ (Eventually.of_forall fun x => weak x i)
    hne (Eventually.of_forall fun x => strict x i)
  have hbound : (∫⁻ x, ratio (i+1) reorder x ∂ν) ≤ ∫⁻ _ : Sample, (1 : ℝ≥0∞) ∂ν :=
    lintegral_mono fun x => (weak x i).trans (ratioBound x _)
  exact ne_of_lt (lt_of_le_of_lt hbound (by simp [ν]))

end FourPoints

theorem OMA.solution : type_of% @OMA.S_mo_166228_c2.main := by
  refine ⟨FourPoints.noUniform, ?_, FourPoints.compareGroups⟩
  intro μ hμ hac
  exact FourPoints.sylvester μ hac

end
