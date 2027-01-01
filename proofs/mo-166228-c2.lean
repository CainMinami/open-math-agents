import OMAStatements.S_mo_166228_c2

noncomputable section
open OMA.S_mo_166228_c2 MeasureTheory Set Filter
open scoped ENNReal Topology

def A : Set Quad := {q | inside q.1 q.2.1 q.2.2.1 q.2.2.2}

theorem decomp (a b c d : Point) :
    inside a b c d ↔ ∃ u ∈ segment ℝ c d, a ∈ segment ℝ b u := by
  simp [inside, ← convexJoin_singleton_segment]

/- 用两个闭区间参数描述三角形，再投影掉紧参数空间。 -/
theorem closedA : IsClosed A := by
  have h : A = Prod.fst '' {z : Quad × (Icc (0:ℝ) 1 × Icc (0:ℝ) 1) |
      (1 - z.2.1.1) • z.1.2.1 + z.2.1.1 • ((1 - z.2.2.1) • z.1.2.2.1 + z.2.2.1 • z.1.2.2.2)
        = z.1.1} := by
    ext ⟨a,b,c,d⟩
    change inside a b c d ↔ _
    simp only [decomp, segment_eq_image, mem_image]
    constructor
    · rintro ⟨u, ⟨s, hs, rfl⟩, t, ht, h⟩
      exact ⟨((a,b,c,d),⟨t,ht⟩,⟨s,hs⟩), h, rfl⟩
    · rintro ⟨⟨q, t, s⟩, h, rfl⟩
      exact ⟨_, ⟨s.1,s.2,rfl⟩, t.1, t.2, h⟩
  exact h ▸ isClosedMap_fst_of_compactSpace _ (isClosed_eq (by fun_prop) (by fun_prop))

theorem nullPair (μ : Measure Point) (hac : μ ≪ volume) (a b : Point) :
    μ (segment ℝ a b) = 0 := by
  apply hac
  rw [← convexHull_pair]
  refine measure_mono_null (convexHull_subset_affineSpan _) (Measure.addHaar_affineSubspace
    volume _ fun he => ?_)
  have h := (collinear_pair ℝ a b).finrank_le_one
  rw [← direction_affineSpan, he, AffineSubspace.direction_top, finrank_top] at h
  simp at h

/- 消去两个相互包含关系中的权重。若两点不同，则第一点在其余两点的线段上。 -/
theorem overlap {p q r s : Point} (hp : inside p q r s) (hq : inside q p r s) :
    p ∈ ({q} : Set Point) ∪ segment ℝ r s := by
  obtain ⟨u, hu, a,b,ha,hb,hab,hp'⟩ := (decomp ..).mp hp
  obtain ⟨v, hv, c,d,hc,hd,hcd,hq'⟩ := (decomp ..).mp hq
  obtain rfl : b = 1 - a := by linarith
  obtain rfl : c = 1 - d := by linarith
  rcases hb.eq_or_lt with h | h
  · obtain rfl : a = 1 := by linarith
    left
    simpa using hp'.symm
  right
  have hn : 0 < a*d + (1-a) := add_pos_of_nonneg_of_pos (mul_nonneg ha hd) h
  obtain ⟨w, hw, ew⟩ := (convex_segment r s).exists_mem_add_smul_eq hv hu (mul_nonneg ha hd) hb
  suffices (a*d + (1-a)) • w = (a*d + (1-a)) • p from smul_right_injective _ hn.ne' this ▸ hw
  rw [ew]
  linear_combination (norm := module) a • hq' + hp'

def rot (q : Quad) : Quad := (q.2.1, q.2.2.1, q.2.2.2, q.1)
abbrev law (μ : Measure Point) := μ.prod (μ.prod (μ.prod μ))

theorem cycle (μ : Measure Point) [IsProbabilityMeasure μ] :
    MeasurePreserving rot (law μ) (law μ) :=
  ((MeasurePreserving.id μ).prod (measurePreserving_prodAssoc μ μ μ)).comp
    ((measurePreserving_prodAssoc μ (μ.prod μ) μ).comp Measure.measurePreserving_swap)

def B := rot ⁻¹' A
def C := rot ⁻¹' B
def D := rot ⁻¹' C

theorem perm1 {a b c d : Point} (h : inside a b c d) : inside a c b d := by
  rwa [inside, insert_comm]
theorem perm2 {a b c d : Point} (h : inside a b c d) : inside a d b c := by
  rwa [inside, insert_comm, pair_comm d c]

local instance : MeasurableSpace Order5 := ⊤
local instance : DiscreteMeasurableSpace Order5 := ⟨fun _ => trivial⟩

/- 用两个闭区间参数描述三角形，再投影掉紧参数空间。 -/
theorem closedAt (a b c d : Fin 5) :
    IsClosed {x : Sample | inside (x a) (x b) (x c) (x d)} :=
  closedA.preimage (f := fun x : Sample => (x a,x b,x c,x d)) (by fun_prop)

theorem mStep : Measurable (fun z : Sample × Order5 => step z.1 z.2) := by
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
    (measurable_of_countable fun p : Order5 × Order5 => p.1 ++ p.2).comp (hf.prodMk hg)
  exact cat (cat (cat (cat (keep a b c d) (keep b c d a)) (keep c d a b))
    (keep d a b c)) measurable_const

def base : Order5 := [0,1,2,3,4]

theorem stepBound (x : Sample) (l : Order5) : (step x l).length ≤ l.length := by
  unfold step
  split
  · split_ifs <;> simp <;> omega
  · rfl

theorem good (i : ℕ) : Measurable (fun x : Sample => (step x)^[i] base) ∧
    ∀ x : Sample, ((step x)^[i] base).length ≤ 5 := by
  induction i with
  | zero => exact ⟨measurable_const, fun _ => le_rfl⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ⟨mStep.comp (measurable_id.prodMk ih.1), fun x => (stepBound ..).trans (ih.2 x)⟩

/- 换组时第一轮只淘汰第五点，此后四个点构成不动点。 -/
theorem strict (x : Sample) (i : ℕ) (h : reorder x ≠ base) :
    ((step x)^[i+1] (reorder x)).length < ((step x)^[i+1] base).length := by
  classical
  obtain ⟨c, -⟩ := ite_ne_right_iff.1 h
  have hs : reorder x = [0,1,2,4,3] := if_pos c
  obtain ⟨⟨h0,h1,h2,h3⟩,g0,g1,g2,g4⟩ := c
  have hb : step x base = base := by simp [base, step, h0,h1,h2,h3]
  have ha : step x [0,1,2,3] = [0,1,2,3] := by simp [step,h0,h1,h2,h3]
  have hr : step x (reorder x) = [0,1,2,3] := by simp [hs,step,g0,g1,g2,g4]
  rw [Function.iterate_fixed hb, Function.iterate_succ_apply, hr, Function.iterate_fixed ha]
  decide

def area (a b c : Point) := (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

theorem barycentric {p a b c : Point} (ha : 0 < area p b c)
    (hb : 0 < area a p c) (hc : 0 < area a b p) : inside p a b c := by
  have h := add_pos (add_pos ha hb) hc
  unfold inside
  convert Finset.univ.centerMass_mem_convexHull (s := {a,b,c}) (z := ![a,b,c])
    (w := ![area p b c, area a p c, area a b p])
    (by simp [Fin.forall_fin_succ, ha.le, hb.le, hc.le]) (by simpa [Fin.sum_univ_three])
    (by simp [Fin.forall_fin_succ])
  rw [Finset.centerMass, eq_inv_smul_iff₀]
  · ext <;> simp [Fin.sum_univ_three, area] <;> ring
  · simpa [Fin.sum_univ_three] using h.ne'

def w : Sample :=
  ![(1/8,1/8), (5/8,1/8), (1/8,5/8), (5/8,5/8), (1/4,1/4)]

def X := LinearMap.fst ℝ ℝ ℝ
def Y := LinearMap.snd ℝ ℝ ℝ

/- 前四点组成正方形，第五点严格位于前三点的三角形中。
用严格的线性不等式和有向面积证明这些关系在小扰动下仍成立。 -/
theorem near : {x | reorder x ≠ base} ∈ 𝓝 w := by
  have out (a b c d : Fin 5) (f : Point →ₗ[ℝ] ℝ)
      (h : {w b, w c, w d} ⊆ f ⁻¹' Iio (f (w a)) := by
        simp [insert_subset_iff,w,X,Y] <;> norm_num) :
      ∀ᶠ x : Sample in 𝓝 w, ¬ inside (x a) (x b) (x c) (x d) :=
    (closedAt a b c d).isOpen_compl.mem_nhds fun h' =>
      lt_irrefl (f (w a)) (convexHull_min h ((convex_Iio _).linear_preimage f) h')
  have pos (a b c : Fin 5) (h : 0 < area (w a) (w b) (w c) := by simp [w,area] <;> norm_num) :
      ∀ᶠ x : Sample in 𝓝 w, 0 < area (x a) (x b) (x c) :=
    (isOpen_lt continuous_const (show Continuous (fun x : Sample => area (x a) (x b) (x c))
      by unfold area; fun_prop)).mem_nhds h
  filter_upwards [out 0 1 2 3 (-(X+Y)), out 1 2 3 0 (X-Y), out 2 3 0 1 (Y-X), out 3 0 1 2 (X+Y),
    out 0 1 2 4 (-(X+Y)), out 1 2 4 0 (X-Y), out 2 4 0 1 (Y-X), pos 4 1 2, pos 0 4 2, pos 0 1 4]
    with x a b c d e f g u v t
  show reorder x ≠ base
  rw [reorder, if_pos ⟨⟨a,b,c,d⟩,e,f,g,barycentric u v t⟩]
  decide

theorem regions (R : Set Point) (hR : R ∈ ({disc,square} : Set (Set Point))) :
    IsOpen R ∧ volume R ≠ ∞ ∧ ∀ i, w i ∈ R := by
  rcases hR with rfl | rfl
  · refine ⟨isOpen_lt (by fun_prop) continuous_const, measure_ne_top_of_subset ?_
      (measure_closedBall_lt_top (x := 0) (r := 1)).ne,
      fun i => by fin_cases i <;> norm_num [disc,w]⟩
    intro p (h : p.1^2+p.2^2 < 1)
    rw [mem_closedBall_zero_iff, norm_prod_le_iff]
    constructor <;>
      exact (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
  · exact ⟨isOpen_Ioo.prod isOpen_Ioo, ((Metric.isBounded_Ioo ..).prod
      (Metric.isBounded_Ioo ..)).measure_lt_top.ne, fun i => by fin_cases i <;> norm_num [square,w]⟩

theorem OMA.solution : type_of% @OMA.S_mo_166228_c2.main := by
  refine ⟨fun ⟨μ, _, _⟩ => measure_ne_top μ univ (measure_univ_of_isAddLeftInvariant μ),
    fun μ _ hac => ?_, fun R hR i => ?_⟩
  /- 以循环置换归约到同一个事件。固定后三个点，用 Tonelli 定理计算截面测度。 -/
  · have mA : MeasurableSet A := closedA.measurableSet
    have mB : MeasurableSet B := mA.preimage (cycle μ).measurable
    have mC : MeasurableSet C := mB.preimage (cycle μ).measurable
    have mD : MeasurableSet D := mC.preimage (cycle μ).measurable
    have null : law μ (A ∩ (B ∪ (C ∪ D))) = 0 := by
      rw [law, Measure.prod_apply_symm (mA.inter (mB.union (mC.union mD)))]
      refine (lintegral_congr fun ⟨b,c,d⟩ => ?_).trans lintegral_zero
      have h0 (x y z : Point) : μ ({x} ∪ segment ℝ y z) = 0 :=
        measure_union_null (by simpa using nullPair μ hac x x) (nullPair μ hac y z)
      refine measure_mono_null ?_ (measure_union_null (h0 b c d)
        (measure_union_null (h0 c b d) (h0 d b c)))
      rintro a ⟨ha,hb|hc|hd⟩
      · exact .inl (overlap ha (perm2 hb))
      · exact .inr (.inl (overlap (perm1 ha) (perm2 (perm2 hc))))
      · exact .inr (.inr (overlap (perm2 ha) hd))
    have sp {T : Set Quad} (hT : MeasurableSet T) (ht : rot ⁻¹' T ⊆ B ∪ (C ∪ D)) :
        law μ (A ∪ rot ⁻¹' T) = law μ A + law μ T := by
      rw [measure_union₀' mA.nullMeasurableSet (measure_mono_null (inter_subset_inter_right A ht)
        null), (cycle μ).measure_preimage hT.nullMeasurableSet]
    have h : law μ (A ∪ (B ∪ (C ∪ D))) = law μ A + (law μ A + (law μ A + law μ A)) :=
      (sp (mA.union (mB.union mC)) subset_rfl).trans <| congrArg (law μ A + ·) <|
        (sp (mA.union mB) (union_subset_union_right B subset_union_left)).trans <|
          congrArg (law μ A + ·) <| sp mA subset_union_left
    have hf : (A ∪ (B ∪ (C ∪ D)))ᶜ = {q | convexFour q} := by
      ext ⟨a,b,c,d⟩
      simp [convexFour, D, C, B, A, rot]
    have m := measure_add_measure_compl (μ := law μ) (mA.union (mB.union (mC.union mD)))
    rw [h, hf, measure_univ] at m
    erw [← Measure.prod_apply_symm mA]
    rw [← m]
    ring
  · obtain ⟨ho,hf,hw⟩ := regions R hR
    let μ := ProbabilityTheory.cond (volume : Measure Point) R
    have : IsProbabilityMeasure μ := ProbabilityTheory.cond_isProbabilityMeasure_of_finite
      (ho.measure_pos volume ⟨_,hw 0⟩).ne' hf
    have hne : Measure.pi (fun _ : Fin 5 => μ) {x | reorder x ≠ base} ≠ 0 := by
      obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp near
      refine mt (measure_mono_null hs) ?_
      rw [Measure.pi_ball _ _ hr]
      refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
      refine (ProbabilityTheory.cond_apply ho.measurableSet _ _).trans_ne ?_
      exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hf) (Measure.measure_pos_of_mem_nhds volume
        (inter_mem (ho.mem_nhds (hw j)) (Metric.ball_mem_nhds _ hr))).ne'
    have le (x : Sample) : ((step x)^[i+1] (reorder x)).length ≤ ((step x)^[i+1] base).length := by
      by_cases h : reorder x = base
      · rw [h]
      · exact (strict x i h).le
    have g := good (i+1)
    refine lintegral_strict_mono_of_ae_le_of_ae_lt_on
      ((measurable_of_countable fun l : Order5 => (l.length : ℝ≥0∞) / 5).comp g.1).aemeasurable
      (ne_top_of_le_ne_top (b := ∫⁻ _, 1 ∂Measure.pi fun _ : Fin 5 => μ) (by simp)
        (lintegral_mono fun x => ENNReal.div_le_of_le_mul ?_))
      (.of_forall fun x => ENNReal.div_le_div_right (Nat.cast_le.2 (le x)) _) hne
      (.of_forall fun x h => ENNReal.div_lt_div_right (by norm_num) (by norm_num)
        (Nat.cast_lt.2 (strict x i h)))
    rw [one_mul]
    exact_mod_cast (le x).trans (g.2 x)

end
