import OMAStatements.S_mo_474203
import Mathlib

noncomputable section
namespace SliceLength
open Set MeasureTheory Metric Filter AffineMap OMA.S_mo_474203 Asymptotics
open scoped NNReal ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Ω S U : Set E} {b x y : E} {k : ℝ}
theorem cost_nn (S : Set E) (f : ℝ → E) (c : ℝ≥0) : 0 ≤ cost S f c :=
  mul_nonneg c.2 ENNReal.toReal_nonneg
theorem route_nn (h : Route Ω S b x k) : 0 ≤ k := by
  induction h with
  | start => rfl
  | step _ f c _ _ _ ih => exact add_nonneg ih (cost_nn _ _ _)
theorem charge_upper (S : Set E) (f : ℝ → E) (c : ℝ≥0) : cost S f c ≤ c :=
  mul_le_of_le_one_right c.2 <| ENNReal.toReal_le_of_le_ofReal zero_le_one <|
    (measure_mono inter_subset_left).trans (by simp)
theorem charge_zero {f : ℝ → E} {c : ℝ≥0} (h : ∀ t ∈ Icc (0:ℝ) 1, f t ∉ S) : cost S f c = 0 := by
  have he : times S f = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ht => h t ht.1 ht.2
  simp [cost,he]
theorem add_leg (h : Route Ω S b x k) (ins : MapsTo (lineMap x y) (Icc (0:ℝ) 1) Ω) :
    Route Ω S b y (k+cost S (lineMap x y) (nndist x y)) := by
  simpa using Route.step h (lineMap x y) (nndist x y) (lipschitzWith_lineMap x y).lipschitzOnWith ins (lineMap_apply_zero _ _)
theorem ell_upper (h : Route Ω S b x k) : ell Ω S b x ≤ k :=
  csInf_le ⟨0,fun _ ha => route_nn ha⟩ h
theorem transfer (hx : x ∈ U) (hy : y ∈ U) (hu : Convex ℝ U) (inc : U ⊆ Ω) :
    ell Ω S b y ≤ ell Ω S b x + cost S (lineMap x y) (nndist x y) := by
  have move {u v : E} (hu' : u ∈ U) (hv' : v ∈ U) {a : ℝ} (ha : Route Ω S b u a) :=
    add_leg ha ((hu.mapsTo_lineMap hu' hv').mono_right inc)
  by_cases hh : {a : ℝ | Route Ω S b x a}.Nonempty
  · apply sub_le_iff_le_add.mp
    exact le_csInf hh fun a ha => sub_le_iff_le_add.mpr (ell_upper (move hx hy ha))
  · have hx' : {a : ℝ | Route Ω S b x a} = ∅ := not_nonempty_iff_eq_empty.mp hh
    have hy' : {a : ℝ | Route Ω S b y a} = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨a,ha⟩
      exact hh ⟨_,move hy hx ha⟩
    simpa [ell,hx',hy'] using cost_nn S (lineMap x y) (nndist x y)
theorem lip_subset (hu : Convex ℝ U) (inc : U ⊆ Ω) : LipschitzOnWith 1 (ell Ω S b) U :=
  LipschitzOnWith.of_le_add fun x hx y hy => by
    rw [dist_comm]; exact (transfer hy hx hu inc).trans (add_le_add_right (charge_upper S _ _) _)
theorem eq_subset (hu : Convex ℝ U) (inc : U ⊆ Ω) (away : ∀ z ∈ U,z ∉ S) (hx : x ∈ U) (hy : y ∈ U) :
    ell Ω S b x = ell Ω S b y := by
  have side {x y} (h1 : x ∈ U) (h2 : y ∈ U) : ell Ω S b y ≤ ell Ω S b x :=
    (transfer h1 h2 hu inc).trans_eq (by rw [charge_zero fun t ht => away _ (hu.lineMap_mem h1 h2 ht),add_zero])
  exact le_antisymm (side hy hx) (side hx hy)
theorem local_parts (n : ℕ) (Ω S : Set (EuclideanSpace ℝ (Fin n))) (b : EuclideanSpace ℝ (Fin n)) (hΩ : IsOpen Ω) :
      (∀ x ∈ Ω, ∃ r > 0, ball x r ⊆ Ω ∧ LipschitzOnWith 1 (ell Ω S b) (ball x r)) ∧
      (∀ x ∈ Ω, ‖fderiv ℝ (ell Ω S b) x‖ ≤ 1) ∧
      (∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ (ell Ω S b) x) ∧
      (∀ x ∈ Ω \ closure S, fderiv ℝ (ell Ω S b) x = 0) := by
  choose r pos inc using fun i : Ω => Metric.isOpen_iff.mp hΩ i.val i.property
  let B (i : Ω) := ball i.val (r i)
  have lip (i : Ω) : LipschitzOnWith 1 (ell Ω S b) (B i) := lip_subset (convex_ball _ _) (inc i)
  refine ⟨fun x hx => ⟨_,pos ⟨x,hx⟩,inc ⟨x,hx⟩,lip ⟨x,hx⟩⟩,?_,?_,?_⟩
  · intro x hx
    exact norm_fderiv_le_of_lipschitzOn ℝ (ball_mem_nhds _ (pos ⟨x,hx⟩)) (lip ⟨x,hx⟩)
  · have cover : (⋃ i, B i) = Ω :=
      (iUnion_subset inc).antisymm fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,mem_ball_self (pos ⟨x,h⟩)⟩
    obtain ⟨T,hT,hU⟩ := TopologicalSpace.isOpen_iUnion_countable B (fun _ => isOpen_ball)
    have hm := congrArg (fun A => volume.restrict A) (hU.trans cover).symm
    rw [hm,ae_restrict_biUnion_iff _ hT]
    intro i _
    filter_upwards [(lip i).ae_differentiableWithinAt (μ := volume) isOpen_ball.measurableSet,
      ae_restrict_mem (μ := volume) (s := B i) isOpen_ball.measurableSet] with x hd hx
    exact hd.differentiableAt (isOpen_ball.mem_nhds hx)
  · intro x hx
    obtain ⟨a,ha,hh⟩ := Metric.isOpen_iff.mp (hΩ.sdiff isClosed_closure) x hx
    have eq : ell Ω S b =ᶠ[𝓝 x] fun _ => ell Ω S b x := by
      filter_upwards [ball_mem_nhds x ha] with y hy
      exact eq_subset (convex_ball x a) (fun _ h => (hh h).1)
        (fun _ h hs => (hh h).2 (subset_closure hs)) hy (mem_ball_self ha)
    simpa using eq.fderiv_eq (𝕜 := ℝ)
def ray (p v : E) (t : ℝ) := p + t • v
theorem ray_cont (p v : E) : Continuous (ray p v) := by unfold ray; fun_prop
def density (S : Set E) (p v : E) (t : ℝ) : ℝ := ((ray p v) ⁻¹' S).indicator (fun _ => (1:ℝ)) t
theorem line_charge (S : Set E) (hs : IsOpen S) (p v : E) (s t : ℝ) :
    cost S (lineMap (ray p v s) (ray p v t)) (nndist (ray p v s) (ray p v t)) =
    ‖v‖ * |∫ w in s..t, density S p v w| := by
  let f : ℝ → E := lineMap (ray p v s) (ray p v t)
  have e : f = fun w => ray p v (s+(t-s)*w) := by
    funext w
    dsimp [f,ray,lineMap_apply_module']
    module
  have i1 : (∫ w in (0:ℝ)..1, density S p v (s+(t-s)*w)) = (volume (times S f)).toReal := by
    rw [show (fun w => density S p v (s+(t-s)*w)) = (f ⁻¹' S).indicator 1 by rw [e]; rfl,
      intervalIntegral.integral_of_le zero_le_one,←integral_Icc_eq_integral_Ioc,
      setIntegral_indicator (hs.preimage (lipschitzWith_lineMap _ _).continuous).measurableSet]
    simp [times,Measure.real,f]
  have eq : (t-s)*(volume (times S f)).toReal = ∫ w in s..t,density S p v w := by
    rw [←i1]; simp
  change dist (ray p v s) (ray p v t) * (volume (times S f)).toReal = _
  rw [←eq,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg,dist_eq_norm]
  simp [ray,← sub_smul,norm_smul,abs_sub_comm]; ring
theorem line_diff_bound {Ω S U : Set E} (hs : IsOpen S) (hc : Convex ℝ U) (inc : U ⊆ Ω)
    (b p v : E) {s t : ℝ} (h₁ : ray p v s ∈ U) (h₂ : ray p v t ∈ U) :
    |ell Ω S b (ray p v t)-ell Ω S b (ray p v s)| ≤ ‖v‖ * |∫ w in s..t,density S p v w| := by
  have H := transfer (b := b) (S := S) h₁ h₂ hc inc
  rw [line_charge _ hs] at H
  have J := transfer (b := b) (S := S) h₂ h₁ hc inc
  rw [line_charge _ hs,intervalIntegral.integral_symm s t,abs_neg] at J
  exact abs_le.mpr ⟨by linarith,by linarith⟩
variable {n : ℕ}
theorem ae_direction (Ω S : Set (EuclideanSpace ℝ (Fin n))) (b v : (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω) (hS : IsOpen S) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ Ω \ S → fderiv ℝ (ell Ω S b) x v = 0 := by
  let F := ell Ω S b
  let good : Set (EuclideanSpace ℝ (Fin n)) := (Ω \ S)ᶜ ∪ {x | fderiv ℝ F x v = 0}
  have mg : MeasurableSet good := (hΩ.measurableSet.diff hS.measurableSet).compl.union
    (measurableSet_eq_fun (measurable_fderiv_apply_const ℝ F v) measurable_const)
  let L := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).toLinearMap
  have G : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ good := by
    apply ae_mem_of_ae_add_linearMap_mem L volume volume mg
    intro p
    have integ : LocallyIntegrable (density S p v) volume :=
      (locallyIntegrable_const (c := (1:ℝ))).indicator (hS.preimage (ray_cont p v)).measurableSet
    filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral integ] with s hs
    change ray p v s ∈ good
    by_cases h : ray p v s ∈ Ω \ S
    · right
      obtain ⟨r,rp,rΩ⟩ := Metric.isOpen_iff.mp hΩ _ h.1
      have hin : ∀ᶠ t in 𝓝 s, ray p v t ∈ ball (ray p v s) r :=
        (ray_cont p v).continuousAt (ball_mem_nhds _ rp)
      have dz : density S p v s = 0 := by
        exact Set.indicator_of_notMem (show s ∉ (ray p v) ⁻¹' S from h.2) _
      have prim := hs s
      rw [dz] at prim
      have hsmall : (fun t => ∫ w in s..t, density S p v w) =o[𝓝 s] fun t => t-s := by simpa using prim.isLittleO
      have hdom : (fun t => F (ray p v t) - F (ray p v s)) =O[𝓝 s]
          (fun t => ∫ w in s..t, density S p v w) := by
        apply isBigO_iff.mpr
        refine ⟨‖v‖,?_⟩
        filter_upwards [hin] with t ht
        exact line_diff_bound hS (convex_ball _ _) rΩ b p v (mem_ball_self rp) ht
      have flat : HasDerivAt (F ∘ ray p v) 0 s := by
        apply HasDerivAt.of_isLittleO
        simpa [Function.comp_def] using hdom.trans_isLittleO hsmall
      by_cases hd : DifferentiableAt ℝ F (ray p v s)
      · have dr : HasDerivAt (ray p v) v s := by
          unfold ray; simpa using ((hasDerivAt_id' s).smul_const v).const_add p
        exact (hd.hasFDerivAt.comp_hasDerivAt s dr).unique flat
      · simp [fderiv_zero_of_not_differentiableAt hd]
    · exact Or.inl h
  filter_upwards [G] with x hx h
  exact hx.resolve_left (fun h' => h' h)
theorem ae_outside (Ω S : Set (EuclideanSpace ℝ (Fin n))) (b : (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω) (hS : IsOpen S) :
    ∀ᵐ x ∂volume.restrict (Ω \ S), fderiv ℝ (ell Ω S b) x = 0 := by
  rw [ae_restrict_iff' (hΩ.measurableSet.diff hS.measurableSet)]
  let B := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hd := ae_all_iff.mpr (fun i : Fin n => ae_direction Ω S b (B i) hΩ hS)
  filter_upwards [hd] with x hx h
  exact ContinuousLinearMap.coe_injective (B.ext fun i => hx i h)
def slit : Set ℂ := ball 0 5 ∩ {z | z.re < 0 ∨ z.im ≠ 0}
def band : Set ℂ := slit ∩ {z | 0 < z.im ∧ 0 < z.re ∧ z.re < 1}
def gauge (z : ℂ) : ℝ := if 0 < z.im then max 0 (min 1 z.re) else 0
theorem slit_open : IsOpen slit := by
  exact isOpen_ball.inter ((isOpen_lt Complex.continuous_re continuous_const).union
    (isOpen_ne_fun Complex.continuous_im continuous_const))
theorem band_open : IsOpen band := by
  exact slit_open.inter ((isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)))
theorem center_mem : (-1:ℂ) ∈ slit := by
  constructor <;> norm_num [mem_ball,dist_zero_right]
theorem slit_star : StarConvex ℝ (-1:ℂ) slit := by
  apply ((convex_ball (0:ℂ) (5:ℝ)).starConvex center_mem.1).inter
  intro z hz a b ha hb hab
  change z.re < 0 ∨ z.im ≠ 0 at hz
  change (a • (-1:ℂ) + b • z).re < 0 ∨ (a • (-1:ℂ) + b • z).im ≠ 0
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,
    Complex.neg_re,Complex.one_re,Complex.neg_im,Complex.one_im,neg_zero,mul_zero,zero_add]
  rcases eq_or_lt_of_le hb with h|h
  · subst b; simp_all
  · rcases hz with hz|hz
    · left; nlinarith [mul_neg_of_pos_of_neg h hz]
    · exact Or.inr (mul_ne_zero h.ne' hz)
theorem gauge_cont : ContinuousOn gauge slit := by
  refine ContinuousOn.if (fun z hz => ?_) (by fun_prop) (by fun_prop)
  rw [Complex.frontier_setOfPred_lt_im] at hz
  have left : z.re < 0 := hz.1.2.resolve_right (fun h => h hz.2)
  simp [min_eq_right (by linarith : z.re ≤ 1),max_eq_left left.le]
theorem gauge_range (z : ℂ) : 0 ≤ gauge z ∧ gauge z ≤ 1 := by
  unfold gauge; split_ifs <;> simp
theorem middle {u : ℝ} {z : ℂ} (hz : z ∈ slit) (he : gauge z = u) (hp : 0<u) (hu : u<1) :
    z ∈ band ∧ z.re = u := by
  unfold gauge at he
  split_ifs at he with hy
  · have : z.re = u := by grind
    exact ⟨⟨hz,hy,this ▸ hp,this ▸ hu⟩,this⟩
  · linarith
theorem leg_lower (f : ℝ → ℂ) (c : ℝ≥0) (lip : LipschitzOnWith c f (Icc 0 1))
    (ins : MapsTo f (Icc 0 1) slit) : |gauge (f 1)-gauge (f 0)| ≤ cost band f c := by
  let lo := min (gauge (f 0)) (gauge (f 1))
  let hi := max (gauge (f 0)) (gauge (f 1))
  have hsub : Ioo lo hi ⊆ (fun t => (f t).re) '' times band f := by
    intro u hu
    have h := intermediate_value_uIcc (f := gauge ∘ f) (a := (0:ℝ)) (b := 1)
      (by simpa [uIcc_of_le] using gauge_cont.comp lip.continuousOn ins)
    obtain ⟨t,ht,eq⟩ := h ⟨hu.1.le,hu.2.le⟩
    rw [uIcc_of_le zero_le_one] at ht
    obtain ⟨hs,hr⟩ := middle (ins ht) eq ((le_min (gauge_range _).1 (gauge_range _).1).trans_lt hu.1)
      (hu.2.trans_le (max_le (gauge_range _).2 (gauge_range _).2))
    exact ⟨t,⟨ht,hs⟩,hr⟩
  have L := (Complex.reCLM.lipschitz.comp_lipschitzOnWith lip).mono (inter_subset_left : times band f ⊆ _)
  rw [Complex.reCLM_nnnorm,one_mul] at L
  have meas := L.hausdorffMeasure_image_le (d := 1) (by norm_num)
  simp only [hausdorffMeasure_real,ENNReal.rpow_one] at meas
  have B := (measure_mono (μ := (volume : Measure ℝ)) hsub).trans meas
  have fin : volume (times band f) ≠ ⊤ := ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono inter_subset_left)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top fin) B
  rw [Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_max)),ENNReal.toReal_mul] at h
  simpa [lo,hi,cost,max_sub_min_eq_abs,abs_sub_comm] using h
theorem lower (b x : ℂ) (k : ℝ) (h : Route slit band b x k) : gauge x-gauge b ≤ k := by
  induction h with
  | start => simp
  | step prev f c lip ins hs ih =>
    have v := (le_abs_self _).trans (leg_lower f c lip ins)
    rw [hs] at v
    linarith
def sidePt (t : ℝ) : ℂ := ⟨2,t⟩
theorem side_mem {e : ℝ} (hp : 0<e) (he : e≤1) : sidePt e ∈ slit ∧ sidePt (-e) ∈ slit := by
  have key (t : ℝ) (h : |t| = e) : sidePt t ∈ slit := by
    refine ⟨mem_ball_zero_iff.mpr <| (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_,
      Or.inr (abs_pos.mp (h ▸ hp))⟩
    change |(2:ℝ)|+|t|<5
    rw [abs_two]; linarith
  exact ⟨key _ (abs_of_pos hp),key _ (by rw [abs_neg,abs_of_pos hp])⟩
theorem can_reach {b x : ℂ} (hb : b ∈ slit) (hx : x ∈ slit) : ∃ k, Route slit band b x k := by
  have back : MapsTo (lineMap b (-1:ℂ)) (Icc (0:ℝ) 1) slit := fun t ht =>
    slit_star.segment_subset hb (segment_symm ℝ b (-1:ℂ) ▸ lineMap_mem_segment _ _ _ ht)
  have forward : MapsTo (lineMap (-1:ℂ) x) (Icc (0:ℝ) 1) slit :=
    fun t ht => slit_star.segment_subset hx (lineMap_mem_segment _ _ _ ht)
  exact ⟨_,add_leg (add_leg (.start hb) back) forward⟩
theorem base_mem : sidePt (-1) ∈ slit := (side_mem one_pos le_rfl).2
theorem zero_lower {e : ℝ} (hp : 0<e) (he : e≤1) :
    ell slit band (sidePt (-1)) (sidePt (-e)) = 0 := by
  let x := sidePt (-1); let y := sidePt (-e)
  have hy : y ∈ slit := (side_mem hp he).2
  have below (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (lineMap x y t).im < 0 := by
    simp only [lineMap_apply_module,Complex.add_im,Complex.smul_im,smul_eq_mul]
    change (1-t)*(-1)+t*(-e)<0
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 he)]
  have ins : MapsTo (lineMap x y) (Icc (0:ℝ) 1) slit := fun t ht =>
    ⟨(convex_ball (0:ℂ) (5:ℝ)).lineMap_mem base_mem.1 hy.1 ht, Or.inr (below t ht).ne⟩
  have h0 : cost band (lineMap x y) (nndist x y) = 0 :=
    charge_zero (fun t ht h => (below t ht).not_gt h.2.1)
  have h : Route slit band x y 0 := by simpa [h0] using add_leg (b := x) (S := band) (.start base_mem) ins
  exact le_antisymm (ell_upper h) (le_csInf ⟨0,h⟩ fun _ h' => route_nn h')
theorem one_upper {e : ℝ} (hp : 0<e) (he : e≤1) : 1 ≤ ell slit band (sidePt (-1)) (sidePt e) := by
  apply le_csInf (can_reach base_mem (side_mem hp he).1)
  intro v hv
  have h := lower _ _ _ hv
  norm_num [gauge,sidePt,hp] at h
  exact h
theorem counter : ∃ (Ω S : Set ℂ) (b : ℂ), IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
      IsOpen S ∧ S ⊆ Ω ∧ b ∈ Ω \ S ∧ ∀ C : ℝ≥0, ¬ LipschitzOnWith C (ell Ω S b) Ω := by
  refine ⟨slit,band,sidePt (-1),slit_open,isBounded_ball.subset inter_subset_left,
    (slit_star.isPathConnected center_mem).isConnected,band_open,inter_subset_left,
    ⟨base_mem,fun h => absurd h.2.1 (by norm_num [sidePt])⟩,?_⟩
  intro C h
  let e : ℝ := 1/(4*(C+1))
  have hp : 0<e := by dsimp [e]; positivity
  have he : e≤1 := by dsimp [e]; apply (div_le_iff₀ (by positivity)).mpr; linarith [C.2]
  have hs := h.dist_le_mul (sidePt e) (side_mem hp he).1 (sidePt (-e)) (side_mem hp he).2
  have hd : dist (sidePt e) (sidePt (-e)) = 2*e := by
    rw [Complex.dist_of_re_eq (by rfl),Real.dist_eq]
    change |e- -e|=2*e
    rw [abs_of_nonneg (by linarith)]; ring
  rw [hd,zero_lower hp he,Real.dist_eq,sub_zero,abs_of_nonneg (by linarith [one_upper hp he])] at hs
  have ep : e*(4*((C:ℝ)+1))=1 := by dsimp [e]; field_simp
  nlinarith [one_upper hp he]
end SliceLength
end

theorem OMA.solution : type_of% @OMA.S_mo_474203.main := by
  refine ⟨?_,SliceLength.counter⟩
  intro n Ω S b hΩ hS _ _
  obtain ⟨hl,hg,ha,hz⟩ := SliceLength.local_parts n Ω S b hΩ
  exact ⟨hl,hg,ha,SliceLength.ae_outside Ω S b hΩ hS,hz⟩
