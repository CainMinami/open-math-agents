import OMAStatements.S_mo_201745_c2

open MeasureTheory Set OMA.S_mo_201745_c2 TopologicalSpace
open scoped ENNReal NNReal

namespace Transport
variable {n : ℕ} {a b d : Mass n} {t : Bool}

lemma indexMove {ι : Type} [Countable ι] [Infinite ι] {r : ℝ} (hr : 0 < r)
    (c : ι → Space n) (p q : ι → Mass n) (hp : Measure.sum p = a)
    (hq : Measure.sum q = b) (h : ∀ i, packet t r (c i) (p i) (q i)) : move t a b := by
  let e : ℕ ≃ ι := Classical.choice inferInstance
  exact ⟨r, hr, c ∘ e, p ∘ e, q ∘ e, (Measure.sum_comp_equiv e p).trans hp,
    (Measure.sum_comp_equiv e q).trans hq, fun i => h (e i)⟩

lemma reflMove (t : Bool) (a : Mass n) [SigmaFinite a] : move t a a := by
  let c := denseSeq (Space n)
  let B := fun i => Metric.ball (c i) 1
  have hm : ∀ i, MeasurableSet (disjointed B i) :=
    MeasurableSet.disjointed (fun _ => measurableSet_ball)
  have hu : ⋃ i, disjointed B i = univ := by
    rw [iUnion_disjointed]
    exact eq_univ_of_forall fun x => mem_iUnion.mpr
      (Metric.denseRange_iff.mp (denseRange_denseSeq (Space n)) x 1 one_pos)
  let p := fun i j => (sfiniteSeq a i).restrict (disjointed B j)
  have hp : Measure.sum (fun z : ℕ × ℕ => p z.1 z.2) = a := by
    rw [← Measure.sum_sum p]
    unfold p
    simp_rw [← Measure.restrict_iUnion (disjoint_disjointed B) hm, hu, Measure.restrict_univ]
    exact sum_sfiniteSeq a
  refine indexMove one_pos (fun z : ℕ × ℕ => c z.2) _ _ hp hp ?_
  rintro ⟨i,j⟩
  have h : near (p i j) (c j) 1 := by
    filter_upwards [ae_restrict_mem (μ := sfiniteSeq a i) (hm j)] with x hx
    exact (Metric.mem_ball.mp (disjointed_subset B j hx)).le
  exact ⟨measure_lt_top (p i j) _, rfl, h, h, fun _ => rfl⟩

lemma reverseMove (h : move t a b) : move t b a := by
  obtain ⟨r,hr,c,p,q,hp,hq,H⟩ := h
  refine ⟨r,hr,c,q,p,hq,hp,fun i => ?_⟩
  obtain ⟨hf,he,hx,hy,hm⟩ := H i
  exact ⟨he ▸ hf, he.symm, hy, hx, fun ht => (hm ht).symm⟩

lemma ordinary (h : move true a b) : move false a b := by
  obtain ⟨r,hr,c,p,q,hp,hq,H⟩ := h
  refine ⟨r,hr,c,p,q,hp,hq,fun i => ?_⟩
  obtain ⟨hf,he,hx,hy,_⟩ := H i
  exact ⟨hf,he,hx,hy,by simp⟩

lemma enlarge {r s : ℝ} {c : Space n} (h : packet t r c a b) (hrs : r ≤ s) :
    packet t s c a b := by
  obtain ⟨hf,he,hx,hy,hm⟩ := h
  exact ⟨hf,he,hx.mono fun _ h' => h'.trans hrs,hy.mono fun _ h' => h'.trans hrs,hm⟩

lemma plusMove {f : Mass n} (h : move t a b) (g : move t d f) :
    move t (a + d) (b + f) := by
  obtain ⟨r,hr,c,p,q,hp,hq,H⟩ := h
  obtain ⟨s,_,e,u,v,hu,hv,G⟩ := g
  have join (x y : ℕ → Mass n) :
      Measure.sum (fun z : Bool × ℕ => (cond z.1 x y) z.2) = Measure.sum x + Measure.sum y := by
    rw [← Measure.sum_sum (fun i : Bool => cond i x y), Measure.sum_bool]
    rfl
  refine indexMove (hr.trans_le (le_max_left r s))
    (fun z : Bool × ℕ => (cond z.1 c e) z.2)
    (fun z => (cond z.1 p u) z.2) (fun z => (cond z.1 q v) z.2)
    (by rw [join,hp,hu]) (by rw [join,hq,hv]) ?_
  rintro ⟨_ | _,i⟩
  · exact enlarge (G i) (le_max_right _ _)
  · exact enlarge (H i) (le_max_left _ _)

lemma scaleNear {c : Space n} {r : ℝ} (h : near a c r) (w : ℝ≥0∞) : near (w • a) c r := by
  unfold near at *
  rw [ae_iff, Measure.smul_apply, ae_iff.mp h, smul_zero]

lemma scaleMove (h : move t a b) (w : ℝ≥0) : move t (w • a) (w • b) := by
  obtain ⟨r,hr,c,p,q,hp,hq,H⟩ := h
  have hs (x : ℕ → Mass n) : Measure.sum (fun i => w • x i) = w • Measure.sum x := by
    ext1 s hs
    simp only [Measure.sum_apply _ hs, Measure.coe_nnreal_smul_apply, ENNReal.tsum_mul_left]
  refine ⟨r,hr,c,fun i => w • p i, fun i => w • q i, by rw [hs,hp], by rw [hs,hq],fun i => ?_⟩
  obtain ⟨hf,he,hx,hy,hm⟩ := H i
  refine ⟨?_,?_,scaleNear hx w,scaleNear hy w,fun ht => ?_⟩
  · rw [Measure.coe_nnreal_smul_apply]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hf
  · rw [Measure.smul_apply, Measure.smul_apply, he]
  · simp only [moment, integral_smul_nnreal_measure, show (∫ x, x ∂p i) = ∫ x, x ∂q i from hm ht]

/- A common refinement of the two decompositions of the middle measure.
The product of the two densities is symmetric. -/
lemma refineMiddle (q u : ℕ → Mass n) [SigmaFinite b]
    (hq : Measure.sum q = b) (hu : Measure.sum u = b) :
    ∃ z : ℕ → ℕ → Mass n, (∀ i, Measure.sum (z i) = q i) ∧
      (∀ j, Measure.sum (fun i => z i j) = u j) := by
  have lq (i) : q i ≤ b := (Measure.le_sum q i).trans hq.le
  have lu (j) : u j ≤ b := (Measure.le_sum u j).trans hu.le
  have sq (i) : SigmaFinite (q i) := Measure.sigmaFinite_of_le b (lq i)
  have su (i) : SigmaFinite (u i) := Measure.sigmaFinite_of_le b (lu i)
  have Q (i) := Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (lq i))
  have U (i) := Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (lu i))
  let z := fun i j => (u j).withDensity ((q i).rnDeriv b)
  refine ⟨z,fun i => ?_,fun j => ?_⟩
  · unfold z
    rw [← withDensity_sum, hu, Q]
  · have swap (i) : z i j = (q i).withDensity ((u j).rnDeriv b) := by
      have e := withDensity_mul b (Measure.measurable_rnDeriv (u j) b)
        (Measure.measurable_rnDeriv (q i) b)
      rw [U, mul_comm, withDensity_mul b (Measure.measurable_rnDeriv (q i) b)
        (Measure.measurable_rnDeriv (u j) b), Q] at e
      exact e.symm
    simp_rw [swap]
    rw [← withDensity_sum,hq,U]

noncomputable def piece (p z : Mass n) := (z univ / p univ) • p

lemma pieceMass (hf : a univ < ∞) (hl : d univ ≤ a univ) : piece a d univ = d univ := by
  unfold piece
  rw [Measure.smul_apply, smul_eq_mul]
  by_cases h : a univ = 0
  · rw [h, mul_zero, (nonpos_iff_eq_zero.mp (hl.trans h.le))]
  exact ENNReal.div_mul_cancel h hf.ne

lemma pieceSum (p : Mass n) (z : ℕ → Mass n) (hf : p univ < ∞)
    (hs : Measure.sum z univ = p univ) : Measure.sum (fun i => piece p (z i)) = p := by
  by_cases h : p univ = 0
  · rw [Measure.measure_univ_eq_zero.mp h]
    simp [piece]
  ext1 s hm
  rw [Measure.sum_apply _ hm]
  rw [Measure.sum_apply _ MeasurableSet.univ] at hs
  simp only [piece, Measure.smul_apply, smul_eq_mul, ENNReal.tsum_mul_right]
  simp only [div_eq_mul_inv, ENNReal.tsum_mul_right, hs]
  rw [← div_eq_mul_inv,ENNReal.div_self h hf.ne,one_mul]

lemma glue [SigmaFinite b] (h : move false a b) (g : move false b d) : move false a d := by
  obtain ⟨r,hr,c,p,q,hp,hq,H⟩ := h
  obtain ⟨s,hs,e,u,v,hu,hv,G⟩ := g
  obtain ⟨z,hz,hz'⟩ := refineMiddle q u hq hu
  let P := fun i j => piece (p i) (z i j)
  let V := fun i j => piece (v j) (z i j)
  have hf (j) : v j univ < ∞ := (G j).2.1 ▸ (G j).1
  have sp (i) : Measure.sum (P i) = p i :=
    pieceSum _ _ (H i).1 (by rw [hz,(H i).2.1])
  have sv (j) : Measure.sum (fun i => V i j) = v j :=
    pieceSum _ (fun i => z i j) (hf j) (by rw [hz',(G j).2.1])
  refine indexMove (show 0 < r + s + s by positivity) (fun w : ℕ × ℕ => c w.1)
    (fun w => P w.1 w.2) (fun w => V w.1 w.2) ?_ ?_ ?_
  · rw [← Measure.sum_sum P]
    simp_rw [sp,hp]
  · rw [← Measure.sum_sum V,Measure.sum_comm V]
    simp_rw [sv,hv]
  rintro ⟨i,j⟩
  change packet false _ (c i) (P i j) (V i j)
  have lq : z i j ≤ q i := (Measure.le_sum (z i) j).trans (hz i).le
  have lu : z i j ≤ u j := (Measure.le_sum (fun i => z i j) i).trans (hz' j).le
  have lp : z i j univ ≤ p i univ := (Measure.le_iff'.mp lq univ).trans (H i).2.1.ge
  have lv : z i j univ ≤ v j univ := (Measure.le_iff'.mp lu univ).trans (G j).2.1.le
  have mp : P i j univ = z i j univ := pieceMass (H i).1 lp
  have mv : V i j univ = z i j univ := pieceMass (hf j) lv
  refine ⟨mp.trans_lt (lp.trans_lt (H i).1),mp.trans mv.symm,?_,?_,by simp⟩
  · exact (scaleNear (H i).2.2.1 _).mono fun _ h' => h'.trans (by linarith)
  · by_cases hz0 : z i j = 0
    · simp [V,piece,hz0,near]
    have := ae_neBot.mpr hz0
    have xq : near (z i j) (c i) r := ae_mono lq (H i).2.2.2.1
    have xu : near (z i j) (e j) s := ae_mono lu (G j).2.2.1
    obtain ⟨x,hx,hy⟩ := (xq.and xu).exists
    apply (scaleNear (G j).2.2.2.1 _).mono
    intro y h
    linarith [dist_triangle y (e j) x,dist_triangle y x (c i),dist_comm x (e j)]

lemma manyMove (h : move t a b) (k : ℕ) : move t (k • a) (k • b) := by
  simpa only [Nat.cast_smul_eq_nsmul] using scaleMove h (k : ℝ≥0)

lemma manySF (a : Mass n) [SigmaFinite a] (k : ℕ) : SigmaFinite (k • a) := by
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
  infer_instance

/- Sum the internal measures into one reserve. The ordinary comparisons
come from gluing along the original path in each direction. -/
lemma collect [SigmaFinite a] (h : Relation.ReflTransGen step a b) :
    move false a b ∧ certificate a b := by
  induction h with
  | refl =>
    refine ⟨reflMove _ _,a,1,inferInstance,one_pos,?_,?_,reflMove _ _⟩ <;>
      rw [one_smul] <;> exact reflMove _ _
  | @tail b d _ s ih =>
    obtain ⟨hb,hd,m⟩ := s
    obtain ⟨hab,ρ,k,hρ,hk,u,v,w⟩ := ih
    have hbd := ordinary m
    have : SigmaFinite (k • b) := manySF b k
    refine ⟨glue hab hbd,ρ + b,k+1,inferInstance,by omega,?_,?_,?_⟩
    · rw [succ_nsmul]
      exact plusMove u hab
    · rw [succ_nsmul]
      exact plusMove (glue (manyMove (reverseMove hbd) k) v) (reverseMove hbd)
    · convert plusMove w m using 1 <;> ac_rfl

/- When ordinary transport forgets the first moment, two additional
copies of each source packet can pay for the missing moment. We separate
the two correcting atoms within each of the two sequences so that neither
sum places infinite mass at a point. -/
lemma separate [Nontrivial (Space n)] (c z : ℕ → Space n) :
    ∃ x : ℕ → Space n, Function.Injective x ∧ Function.Injective (fun i => z i - x i) ∧
      ∀ i, dist (x i) (c i) < 1 := by
  classical
  have pick (i : ℕ) (f : ∀ j, j < i → Space n) :
      ∃ u : Space n, dist u (c i) < 1 ∧ ∀ j (hj : j < i),
        u ≠ f j hj ∧ z i - u ≠ z j - f j hj := by
    let F := fun j : Fin i => f j j.isLt
    let G := fun j : Fin i => z i - (z j - F j)
    have inf : (Metric.ball (c i) 1).Infinite :=
      infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ one_pos)
    obtain ⟨u,hu,h⟩ := inf.exists_notMem_finset
      ((Finset.univ.image F) ∪ (Finset.univ.image G))
    refine ⟨u,hu,fun j hj => ⟨fun he => h (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨⟨j,hj⟩,Finset.mem_univ _,he.symm⟩)),fun he => ?_⟩⟩
    apply h
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨⟨j,hj⟩,Finset.mem_univ _,?_⟩
    change z i - (z j - f j hj) = u
    rw [← he,sub_sub_cancel]
  let next := fun i f => (pick i f).choose
  let x := fun i => Nat.strongRecOn (motive := fun _ => Space n) i next
  have spec (i) : dist (x i) (c i) < 1 ∧ ∀ j < i, x i ≠ x j ∧ z i - x i ≠ z j - x j := by
    have hx : x i = next i (fun j _ => x j) := Nat.strongRecOn_eq next i
    rw [hx]
    exact (pick i (fun j _ => x j)).choose_spec
  refine ⟨x,?_,?_,fun i => (spec i).1⟩
  · intro i j hij
    rcases lt_trichotomy i j with h|h|h
    · exact ((spec j).2 i h).1 hij.symm |>.elim
    · exact h
    · exact ((spec i).2 j h).1 hij |>.elim
  · intro i j hij
    rcases lt_trichotomy i j with h|h|h
    · exact ((spec j).2 i h).2 hij.symm |>.elim
    · exact h
    · exact ((spec i).2 j h).2 hij |>.elim

lemma atomsSF {x : ℕ → Space n} (hx : Function.Injective x)
    {w : ℕ → ℝ≥0∞} (hw : ∀ i, w i < ∞) :
    SigmaFinite (Measure.sum fun i => w i • Measure.dirac (x i)) := by
  apply Measure.sigmaFinite_of_countable
    ((countable_range (fun i => ({x i} : Set (Space n)))).insert (range x)ᶜ)
  · rintro s (rfl | ⟨i,rfl⟩)
    · have h (i) : x i ∈ range x := mem_range_self _
      simp [Measure.sum_apply_of_countable,Measure.dirac_apply,h]
    · rw [Measure.sum_apply_of_countable,tsum_eq_single i]
      · simpa [Measure.dirac_apply] using hw i
      · intro j hj
        simp [hx.ne hj]
  · rw [sUnion_insert,sUnion_range]
    ext y
    simp

lemma integrableNear {c : Space n} {r : ℝ} (hf : a univ < ∞) (h : near a c r) :
    Integrable (fun x => x) a := by
  have : IsFiniteMeasure a := ⟨hf⟩
  apply Integrable.of_bound measurable_id.aestronglyMeasurable (r + ‖c‖)
  filter_upwards [h] with x hx
  rw [id_eq,← dist_zero_right x,← dist_zero_right c]
  exact (dist_triangle x c 0).trans (add_le_add_left hx _)

lemma centre {c : Space n} {r : ℝ} (hr : 0 < r) (hf : a univ < ∞) (h : near a c r) :
    ∃ x, dist x c ≤ r ∧ moment a = (a univ).toReal • x := by
  by_cases hz : a univ = 0
  · refine ⟨c,by simpa using hr.le,?_⟩
    rw [Measure.measure_univ_eq_zero.mp hz]
    simp [moment]
  have : IsFiniteMeasure a := ⟨hf⟩
  let m := (a univ).toReal
  have hm : 0 < m := ENNReal.toReal_pos hz hf.ne
  let x := m⁻¹ • moment a
  have he : moment a = m • x := (smul_inv_smul₀ hm.ne' _).symm
  refine ⟨x,?_,he⟩
  have h' : ‖∫ y, y - c ∂a‖ ≤ r * m :=
    norm_integral_le_of_norm_le_const (h.mono fun y hy => by rwa [← dist_eq_norm])
  rw [integral_sub (integrableNear hf h) (integrable_const c),integral_const] at h'
  change ‖moment a - m • c‖ ≤ r * m at h'
  rw [he,← smul_sub,norm_smul,Real.norm_of_nonneg hm.le,mul_comm r] at h'
  rw [dist_eq_norm]
  exact le_of_mul_le_mul_left h' hm

lemma addNear {c : Space n} {r : ℝ} (h : near a c r) (g : near b c r) :
    near (a+b) c r := ae_add_measure_iff.mpr ⟨h,g⟩

lemma tripleMoment {c : Space n} {r : ℝ}
    (ha : a univ < ∞) (hb : b univ < ∞) (hd : d univ < ∞)
    (u : near a c r) (v : near b c r) (w : near d c r) :
    moment (a + (b + d)) = moment a + (moment b + moment d) := by
  have hbd : (b + d) univ < ∞ := ENNReal.add_lt_top.mpr ⟨hb,hd⟩
  unfold moment
  rw [integral_add_measure (integrableNear ha u) (integrableNear hbd (addNear v w)),
    integral_add_measure (integrableNear hb v) (integrableNear hd w)]

noncomputable def atom (m : ℝ≥0∞) (x : Space n) : Mass n := m • Measure.dirac x

lemma atomMass (m : ℝ≥0∞) (x : Space n) : atom m x univ = m := by
  simp [atom]

lemma atomMoment (m : ℝ≥0∞) (x : Space n) : moment (atom m x) = m.toReal • x := by
  rw [moment,atom,integral_smul_measure,integral_dirac]

lemma atomNear {x c : Space n} {r : ℝ} (h : dist x c ≤ r) (m : ℝ≥0∞) :
    near (atom m x) c r := by
  apply scaleNear
  unfold near
  rw [ae_dirac_eq]
  exact h

lemma correctPacket {r : ℝ} {c f g x y : Space n} (hr : 0 < r)
    (h : packet false r c a b)
    (hf : dist f c ≤ r) (ef : moment a = (a univ).toReal • f)
    (hg : dist g c ≤ r) (eg : moment b = (b univ).toReal • g)
    (hx : dist x c < 1) (hy : y = f + f + f - g - x) :
    packet true (4*r + 1) c (a + (a+a)) (b + (atom (a univ) x + atom (a univ) y)) := by
  have dy : dist y c ≤ 4*r + 1 := by
    rw [dist_eq_norm,hy,show f + f + f - g - x - c =
      (f-c) + (f-c) + (f-c) - (g-c) - (x-c) by abel]
    rw [dist_eq_norm] at hf hg hx
    linarith [norm_add_le (f-c) (f-c),norm_add_le (f-c+(f-c)) (f-c),
      norm_sub_le (f-c+(f-c)+(f-c)) (g-c),norm_sub_le (f-c+(f-c)+(f-c)-(g-c)) (x-c)]
  obtain ⟨ha,he,u,v,_⟩ := enlarge h (show r ≤ 4*r+1 by linarith)
  have hb : b univ < ∞ := he ▸ ha
  have nx := atomNear (show dist x c ≤ 4*r + 1 by linarith) (a univ)
  have ny := atomNear dy (a univ)
  have ax : atom (a univ) x univ < ∞ := by rwa [atomMass]
  have ay : atom (a univ) y univ < ∞ := by rwa [atomMass]
  refine ⟨ENNReal.add_lt_top.mpr ⟨ha,ENNReal.add_lt_top.mpr ⟨ha,ha⟩⟩,?_,
    addNear u (addNear u u),addNear v (addNear nx ny),fun _ => ?_⟩
  · simp only [Measure.add_apply,atomMass,he]
  · rw [tripleMoment ha ha ha u u u,tripleMoment hb ax ay v nx ny,
      atomMoment,atomMoment,ef,eg,← he,hy]
    simp only [smul_sub,smul_add]
    abel

lemma reserve [SigmaFinite a] (h : move false a b) :
    ∃ u : Mass n, SigmaFinite u ∧ move true (a + (a+a)) (b + u) := by
  obtain ⟨r,hr,c,p,q,hp,hq,H⟩ := h
  rcases subsingleton_or_nontrivial (Space n) with h0 | hn
  · have m : move true a b := by
      refine ⟨r,hr,c,p,q,hp,hq,fun i => ?_⟩
      obtain ⟨hf,he,hx,hy,_⟩ := H i
      exact ⟨hf,he,hx,hy,fun _ => Subsingleton.elim _ _⟩
    exact ⟨a+a,inferInstance,plusMove m (reflMove _ _)⟩
  have hf (i) := (H i).1
  have hqf (i) : q i univ < ∞ := (H i).2.1 ▸ hf i
  choose f df ef using fun i => centre hr (hf i) (H i).2.2.1
  choose g dg eg using fun i => centre hr (hqf i) (H i).2.2.2.1
  let z := fun i => f i + f i + f i - g i
  obtain ⟨x,hx,hy,dx⟩ := separate c z
  let y := fun i => z i - x i
  let X := fun i => atom (p i univ) (x i)
  let Y := fun i => atom (p i univ) (y i)
  have sx : SigmaFinite (Measure.sum X) := atomsSF hx hf
  have sy : SigmaFinite (Measure.sum Y) := atomsSF hy hf
  refine ⟨Measure.sum X + Measure.sum Y,inferInstance,4*r+1,by positivity,c,
    fun i => p i + (p i+p i),fun i => q i + (X i + Y i),?_,?_,?_⟩
  · rw [← Measure.sum_add_sum,← Measure.sum_add_sum,hp]
  · rw [← Measure.sum_add_sum,← Measure.sum_add_sum,hq]
  · exact fun i => correctPacket hr (H i) (df i) (ef i) (dg i) (eg i) (dx i) rfl

abbrev Path (a b : Mass n) := Relation.ReflTransGen step a b

lemma single [SigmaFinite a] [SigmaFinite b] (h : move true a b) : Path a b :=
  .single ⟨inferInstance,inferInstance,h⟩

lemma reversePath (h : Path a b) : Path b a := by
  induction h with
  | refl => exact .refl
  | tail _ s ih =>
    obtain ⟨ha,hb,h⟩ := s
    exact (single (reverseMove h)).trans ih

lemma pad (h : Path a b) (d : Mass n) [SigmaFinite d] : Path (a+d) (b+d) := by
  induction h with
  | refl => exact .refl
  | tail _ s ih =>
    obtain ⟨ha,hb,h⟩ := s
    exact ih.trans (single (plusMove h (reflMove _ _)))

lemma dilate (h : Path a b) (r : ℝ≥0) : Path (r • a) (r • b) := by
  induction h with
  | refl => exact .refl
  | tail _ s ih =>
    obtain ⟨ha,hb,h⟩ := s
    exact ih.trans (single (scaleMove h r))

lemma cancelCopies {k : ℕ} (hk : 0 < k) (h : Path (k • a) (k • b)) : Path a b := by
  have hn : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0,← Nat.cast_smul_eq_nsmul ℝ≥0] at h
  simpa only [inv_smul_smul₀ hn] using dilate h (k : ℝ≥0)⁻¹

lemma iterateWith [SigmaFinite a] [SigmaFinite b]
    (h : Path (a + d) (b + d)) (l : ℕ) : Path (l • a + d) (l • b + d) := by
  induction l with
  | zero => simp only [zero_smul]; exact .refl
  | succ l ih =>
    have : SigmaFinite (l • b) := manySF b l
    rw [succ_nsmul,succ_nsmul]
    apply Relation.ReflTransGen.trans (b := (l • b + d) + a)
    · rw [add_right_comm (l • a) a d]
      exact pad ih a
    · convert pad h (l • b) using 1 <;> ac_rfl

/- Borrow the reserve from a block of 3k copies, perform the stabilized
move and then undo the borrowing. The same block can be reused. -/
lemma borrow [SigmaFinite a] [SigmaFinite b] [SigmaFinite d] {k : ℕ}
    (ha : move false (k • a) d) (hm : move true (a+d) (b+d)) :
    Path (a + (k+k+k) • a) (b + (k+k+k) • a) := by
  have : SigmaFinite (k • a) := manySF a k
  obtain ⟨u,hu,m⟩ := reserve ha
  rw [add_smul,add_smul,add_assoc (k • a)]
  have h := single m
  have first : Path (a + (k • a + (k • a + k • a))) ((a+d)+u) := by
    convert pad h a using 1 <;> ac_rfl
  have last : Path ((b+d)+u) (b + (k • a + (k • a + k • a))) := by
    convert pad (reversePath h) b using 1 <;> ac_rfl
  exact first.trans ((pad (single hm) u).trans last)

lemma realize [SigmaFinite a] [SigmaFinite b] (h : certificate a b) : Path a b := by
  obtain ⟨d,k,hd,hk,u,v,m⟩ := h
  let l := k+k+k
  have left := iterateWith (borrow u m) l
  have right := iterateWith (borrow v (reverseMove m)) l
  apply cancelCopies (k := l+l) (by unfold l; omega)
  rw [add_smul l l a,add_smul l l b]
  apply left.trans
  rw [add_comm (l • b) (l • a)]
  exact reversePath right

/- Over a finite piece, adding the positive difference gives the lattice
supremum. A common exhaustion extends the identity to σ-finite measures. -/
lemma joinFinite (a b : Mass n) [IsFiniteMeasure a] [IsFiniteMeasure b] :
    a + (b - a) = a ⊔ b := by
  rw [add_comm]
  apply le_antisymm
  · have h : b - a ≤ (a ⊔ b) - a :=
      Measure.sub_le_of_le_add (by rw [Measure.sub_add_cancel_of_le le_sup_left]; exact le_sup_right)
    exact (add_le_add_left h a).trans_eq (Measure.sub_add_cancel_of_le le_sup_left)
  · exact sup_le (Measure.le_add_left le_rfl) (Measure.sub_le_iff_le_add.mp le_rfl)

lemma common (a b : Mass n) [SigmaFinite a] [SigmaFinite b] :
    a + (b - a) = b + (a - b) := by
  apply Measure.ext_of_iUnion_eq_univ (iUnion_spanningSets (a+b))
  intro i
  let s := spanningSets (a+b) i
  have hm := measurableSet_spanningSets (a+b) i
  have hf : a s + b s < ∞ := measure_spanningSets_lt_top (a+b) i
  have fa : IsFiniteMeasure (a.restrict s) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (ENNReal.add_lt_top.mp hf).1⟩
  have fb : IsFiniteMeasure (b.restrict s) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (ENNReal.add_lt_top.mp hf).2⟩
  rw [Measure.restrict_add,Measure.restrict_add,
    Measure.restrict_sub_eq_restrict_sub_restrict hm,
    Measure.restrict_sub_eq_restrict_sub_restrict hm,
    joinFinite,joinFinite,sup_comm]

lemma tvAdd (a b : Mass n) : tv a (a+b) ≤ b univ := by
  rw [tv,Measure.sub_eq_zero_of_le (Measure.le_add_right le_rfl),
    Measure.coe_zero,Pi.zero_apply,zero_add]
  exact Measure.le_iff'.mp (Measure.sub_le_of_le_add (add_comm a b).le) univ

end Transport

open Transport in
theorem OMA.solution : type_of% @OMA.S_mo_201745_c2.main := by
  intro n μ ν hμ hν
  constructor
  · intro h ε hε
    obtain ⟨a,b,ha,hb,p,e⟩ := h ε hε
    let α := (a - μ) + (ν - b)
    let β := (b - ν) + (μ - a)
    have f : SigmaFinite (μ - a) := Measure.sigmaFinite_of_le μ Measure.sub_le
    have g : SigmaFinite (ν - b) := Measure.sigmaFinite_of_le ν Measure.sub_le
    have h₁ : μ + α = a + ((μ - a) + (ν - b)) := by
      unfold α
      rw [← add_assoc,common μ a,add_assoc]
    have h₂ : ν + β = b + ((μ - a) + (ν - b)) := by
      unfold β
      rw [← add_assoc,common ν b,add_assoc,add_comm (ν-b)]
    refine ⟨α,β,?_,?_⟩
    · simp only [α,β,Measure.add_apply]
      unfold tv at e
      exact lt_of_eq_of_lt (by ac_rfl) e
    · rw [h₁,h₂]
      exact (collect (pad p ((μ - a) + (ν - b)))).2
  · intro h ε hε
    obtain ⟨α,β,e,c⟩ := h ε hε
    have f := ENNReal.add_lt_top.mp (e.trans_le le_top)
    have fa : IsFiniteMeasure α := ⟨f.1⟩
    have fb : IsFiniteMeasure β := ⟨f.2⟩
    exact ⟨μ+α,ν+β,inferInstance,inferInstance,realize c,
      (add_le_add (tvAdd μ α) (tvAdd ν β)).trans_lt e⟩

