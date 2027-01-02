import OMAStatements.S_mo_157299_c2

namespace OMA.S_mo_157299_c2
open Set Filter Topology Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}
  {p : Flow F} {a b x y : E} {r : ℝ}

private lemma timeCont (p : Flow F) (x : E) : Continuous (fun t => p.run t x) :=
  p.cont.comp (continuous_id.prodMk continuous_const)

private lemma shiftB (h : x ∈ Basin p b) (t : ℝ) : p.run t x ∈ Basin p b := by
  unfold Basin at *
  simp only [mem_ofPred_eq] at *
  simpa only [Function.comp_def, id_eq, p.add_time] using
    h.comp (tendsto_atTop_add_const_right atTop t tendsto_id)

private def Trapped (p : Flow F) (a : E) (r : ℝ) (x : E) :=
  ∀ s : ℝ, s ≤ 0 → p.run s x ∈ closedBall a r

private lemma atZero (h : Trapped p a r x) : x ∈ closedBall a r := by
  simpa only [p.zero_time] using h 0 le_rfl

private lemma shiftT (h : Trapped p a r x) {t : ℝ} (ht : t ≤ 0) :
    Trapped p a r (p.run t x) := by
  intro s hs
  rw [← p.add_time]
  exact h _ (add_nonpos hs ht)

private lemma gain (C : Cone p a b r) (hx : Trapped p a r x) (hy : Trapped p a r y)
    {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0) :
    C.Q (p.run s x) (p.run s y) + min (t-s) 1 * C.c * dist (p.run s x) (p.run s y) ^ 2 ≤
      C.Q (p.run t x) (p.run t y) := by
  have g := C.growth (p.run s x) (p.run s y) (t-s) (sub_nonneg.mpr hst)
    (by intro u hu; rw [← p.add_time]; exact hx _ (by linarith [hu.2]))
    (by intro u hu; rw [← p.add_time]; exact hy _ (by linarith [hu.2]))
  rwa [← p.add_time, ← p.add_time, sub_add_cancel] at g

private lemma qmono (C : Cone p a b r) (hx : Trapped p a r x) (hy : Trapped p a r y)
    {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0) :
    C.Q (p.run s x) (p.run s y) ≤ C.Q (p.run t x) (p.run t y) := by
  have hc := C.pos
  have hd := sub_nonneg.mpr hst
  exact le_trans (le_add_of_nonneg_right (by positivity)) (gain C hx hy hst ht)

private lemma backward (C : Cone p a b r) (ha : ∀ t, p.run t a = a)
    (hx : Trapped p a r x) : Tendsto (fun t => p.run t x) atBot (𝓝 a) := by
  have hy : Trapped p a r a := by
    intro s _
    rw [ha]
    exact mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp (atZero hx)))
  let q := fun t => C.Q (p.run t x) (p.run t a)
  let S := q '' Iic 0
  have bd : BddBelow S := by
    refine ⟨-(2*r)^2, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact C.lower _ (hx t ht) _ (hy t ht)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hc := C.pos
  obtain ⟨_, ⟨t, ht, rfl⟩, hq⟩ := exists_lt_of_csInf_lt
    (show S.Nonempty from ⟨q 0, 0, mem_Iic.mpr le_rfl, rfl⟩)
    (show sInf S < sInf S + C.c * ε ^ 2 from lt_add_of_pos_right _ (by positivity))
  change t ≤ 0 at ht
  filter_upwards [eventually_le_atBot (t-1)] with s hs
  have h := gain C hx hy (show s ≤ t by linarith) ht
  rw [min_eq_right (by linarith : (1 : ℝ) ≤ t-s), one_mul] at h
  have lo := csInf_le bd (show q s ∈ S from ⟨s, show s ≤ 0 by linarith, rfl⟩)
  change q s + C.c * dist (p.run s x) (p.run s a) ^ 2 ≤ q t at h
  rw [ha] at h
  by_contra! hh
  have hsq := pow_le_pow_left₀ he.le hh 2
  linarith [mul_le_mul_of_nonneg_left hsq hc.le]

private lemma conePair (C : Cone p a b r) (hx : Trapped p a r x) (hy : Trapped p a r y)
    (lx : Tendsto (fun t => p.run t x) atBot (𝓝 a))
    (ly : Tendsto (fun t => p.run t y) atBot (𝓝 a)) :
    0 ≤ C.Q x y := by
  have ha : a ∈ closedBall a r :=
    mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp (atZero hx)))
  rw [← C.diag a ha]
  apply le_of_tendsto (C.cq.continuousAt.tendsto.comp (lx.prodMk_nhds ly))
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  simpa only [Function.comp_apply, p.zero_time] using! qmono C hx hy ht le_rfl

private lemma exitPoint (C : Cone p a b r) (ha : ∀ t, p.run t a = a)
    (hf : a ∈ frontier (Basin p b)) (hr : 0 < r) (hb : r < dist b a)
    (N : ℝ) (hN : 0 ≤ N) :
    ∃ x ∈ sphere a r, 0 ≤ C.u x ∧ ∀ s ∈ Icc (-N) 0, p.run s x ∈ closedBall a r := by
  obtain ⟨U,V,_,ov,hu,hv,hw⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := N)) (isCompact_singleton (x := a))
    (isOpen_ball.preimage p.cont : IsOpen ((fun z : ℝ × E => p.run z.1 z.2) ⁻¹' ball a r))
    (by
      rintro ⟨s,z⟩ ⟨_,hz⟩
      change z = a at hz
      change p.run s z ∈ ball a r
      rw [hz, ha]
      exact mem_ball_self hr)
  obtain ⟨z,hz,hB⟩ := _root_.mem_closure_iff.mp hf.1 V ov (hv (mem_singleton a))
  have inside : ∀ s ∈ Icc 0 N, dist (p.run s z) a < r :=
    fun s hs => hw (show (s,z) ∈ U ×ˢ V from ⟨hu hs,hz⟩)
  change Tendsto (fun t => p.run t z) atTop (𝓝 b) at hB
  obtain ⟨T,hT,hout⟩ := ((eventually_ge_atTop N).and
    (hB.eventually ((isOpen_lt continuous_const
      (continuous_id.dist continuous_const)).mem_nhds
      (show b ∈ {w : E | r < dist (id w) a} from hb)))).exists
  change r < dist (p.run T z) a at hout
  let d := fun t => dist (p.run t z) a
  have cd : Continuous d := (timeCont p z).dist continuous_const
  have hi : d 0 < r := inside 0 ⟨le_rfl,hN⟩
  obtain ⟨t,⟨⟨ht,htT⟩,he⟩,hl⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq cd (continuous_const (y := r))) :
      IsCompact (Icc 0 T ∩ {s | d s = r})).exists_isLeast
      (by
        obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc (hN.trans hT) cd.continuousOn
          (show r ∈ Icc (d 0) (d T) from ⟨hi.le,hout.le⟩)
        exact ⟨s,hs,hs'⟩)
  change d t = r at he
  have nt : N ≤ t := le_of_not_gt fun h => (inside t ⟨ht,h.le⟩).ne he
  have sp : p.run t z ∈ sphere a r := mem_sphere.mpr he
  refine ⟨_,sp,C.side _ (sphere_subset_closedBall sp) (shiftB (p := p) (b := b) hB t), ?_⟩
  intro s hs
  rw [← p.add_time, mem_closedBall]
  by_contra! ho
  obtain ⟨v,hv',he'⟩ := intermediate_value_Icc
    (show 0 ≤ s+t by linarith [hs.1]) cd.continuousOn
    (show r ∈ Icc (d 0) (d (s+t)) from ⟨hi.le,ho.le⟩)
  have vt : v ≤ t := by linarith [hv'.2,hs.2]
  have tv : t ≤ v := hl ⟨⟨hv'.1,vt.trans htT⟩,he'⟩
  have eq : s+t = t := by linarith [hs.2,hv'.2]
  rw [eq] at ho
  exact ho.ne he.symm

private lemma trappedPoint [ProperSpace E] (C : Cone p a b r) (ha : ∀ t, p.run t a = a)
    (hf : a ∈ frontier (Basin p b)) (hr : 0 < r) (hb : r < dist b a) :
    ∃ x ∈ sphere a r, 0 ≤ C.u x ∧ Trapped p a r x := by
  let K := fun n : ℕ => sphere a r ∩ {x | 0 ≤ C.u x} ∩
    ⋂ s ∈ Icc (-(n : ℝ)) 0, (p.run s) ⁻¹' closedBall a r
  have cl : ∀ n, IsClosed (K n) := by
    intro n
    exact (isClosed_sphere.inter (isClosed_le continuous_const C.cu)).inter
      (isClosed_iInter fun s => isClosed_iInter fun _ =>
        isClosed_closedBall.preimage (p.cont.comp (continuous_const.prodMk continuous_id)))
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (by
      rintro n z ⟨hz,ht⟩
      refine ⟨hz,mem_iInter₂.mpr fun s hs => mem_iInter₂.mp ht s ⟨?_,hs.2⟩⟩
      push_cast
      linarith [hs.1])
    (by
      intro n
      obtain ⟨z,hz,hu,ht⟩ := exitPoint C ha hf hr hb n (by positivity)
      exact ⟨z,⟨hz,hu⟩,mem_iInter₂.mpr ht⟩)
    ((isCompact_sphere a r).of_isClosed_subset (cl 0) fun _ h => h.1.1) cl
  have h := mem_iInter.mp hx
  refine ⟨x,(h 0).1.1,(h 0).1.2,?_⟩
  intro s hs
  obtain ⟨n,hn⟩ := exists_nat_ge (-s)
  exact mem_iInter₂.mp (h n).2 s ⟨by linarith,hs⟩

private lemma trappedFixed (ha : ∀ t, p.run t a = a) (hr : 0 < r) :
    Trapped p a r a := by
  intro s _
  rw [ha]
  exact mem_closedBall_self hr.le

private lemma projectPos (C : Cone p a b r) (ha : ∀ t, p.run t a = a)
    (hr : 0 < r) (hb : r < dist b a) (hx : Trapped p a r x) (hB : x ∈ Basin p b) :
    0 < C.u x := by
  apply lt_of_le_of_ne (C.side x (atZero hx) hB)
  intro he
  have h := trappedFixed ha hr
  have eq := C.separate x (atZero hx) a (atZero h)
    (conePair C hx h (backward C ha hx) (backward C ha h)) (he.symm.trans C.ua.symm)
  subst x
  change Tendsto (fun t => p.run t a) atTop (𝓝 b) at hB
  simp only [ha] at hB
  have hba : b = a := tendsto_nhds_unique hB tendsto_const_nhds
  rw [hba,dist_self] at hb
  exact (hr.trans hb).false

private lemma meet (C : Cone p a b r) (ha : ∀ t, p.run t a = a)
    (hx : Trapped p a r x) (hy : Trapped p a r y)
    (hpos : 0 < C.u y) (hle : C.u y ≤ C.u x) : ∃ t, p.run t x = y := by
  have lim := (C.cu.tendsto a).comp (backward C ha hx)
  rw [C.ua] at lim
  obtain ⟨s,hs,hu⟩ := ((eventually_le_atBot (0 : ℝ)).and
    (lim.eventually (gt_mem_nhds hpos))).exists
  have hc : Continuous (fun t => C.u (p.run t x)) := C.cu.comp (timeCont p x)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hs hc.continuousOn
    (show C.u y ∈ Icc (C.u (p.run s x)) (C.u (p.run 0 x)) from
      ⟨le_of_lt hu, by rwa [p.zero_time]⟩)
  have hz := shiftT hx ht.2
  exact ⟨t,C.separate _ (atZero hz) _ (atZero hy)
    (conePair C hz hy (backward C ha hz) (backward C ha hy)) he⟩

private lemma uniqueOrbit (C : Cone p a b r) (ha : ∀ t, p.run t a = a)
    (hr : 0 < r) (hb : r < dist b a) (hx : Trapped p a r x) (hB : x ∈ Basin p b)
    (hy : Connect p a b y) : ∃ t, p.run t x = y := by
  obtain ⟨T,hT⟩ := eventually_atBot.mp (hy.1.eventually (closedBall_mem_nhds a hr))
  have hz : Trapped p a r (p.run T y) := by
    intro s hs
    rw [← p.add_time]
    exact hT _ (by linarith)
  rcases le_total (C.u (p.run T y)) (C.u x) with h|h
  · obtain ⟨t,ht⟩ := meet C ha hx hz (projectPos C ha hr hb hz (shiftB hy.2 T)) h
    refine ⟨-T+t, ?_⟩
    rw [p.add_time,ht,← p.add_time,neg_add_cancel,p.zero_time]
  · obtain ⟨t,ht⟩ := meet C ha hz hx (projectPos C ha hr hb hx hB) h
    refine ⟨-(t+T), ?_⟩
    rw [← p.add_time] at ht
    rw [← ht,← p.add_time,neg_add_cancel,p.zero_time]

end OMA.S_mo_157299_c2

open OMA.S_mo_157299_c2 Set Filter Topology Metric

theorem OMA.solution : type_of% @OMA.S_mo_157299_c2.main := by
  intro E instE instR instDim F p a b ha _ _ _ hf r hr hb C
  let := FiniteDimensional.proper_real E
  obtain ⟨x,hx,hu,ht⟩ := trappedPoint C ha hf hr hb
  have h := trappedFixed ha hr
  have lim := backward C ha ht
  have hB := C.cap x hx (conePair C ht h lim (backward C ha h)) hu
  refine ⟨?_,x,⟨lim,hB⟩,fun y hy => uniqueOrbit C ha hr hb ht hB hy⟩
  intro stable
  obtain ⟨V,hV,hstay⟩ := stable (ball a r) (ball_mem_nhds a hr)
  obtain ⟨s,hs,hsv⟩ := ((eventually_le_atBot (0 : ℝ)).and (lim.eventually hV)).exists
  have hin := hstay (-s) (neg_nonneg.mpr hs) (mem_image_of_mem _ hsv)
  rw [← p.add_time,neg_add_cancel,p.zero_time] at hin
  exact (mem_ball.mp hin).ne (mem_sphere.mp hx)
