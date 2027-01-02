import OMAStatements.S_mo_315051_c2

open OMA.S_mo_315051_c2 Set MeasureTheory TopologicalSpace Filter PiNat Function
open scoped Topology ENNReal Pointwise

namespace JordanComparison

abbrev B := ℕ → ℕ

/- 对角化。用可数基编码 B × B 的闭集，再投影到第一坐标。 -/
theorem diagonal : ∃ s : Set B, AnalyticSet s ∧ ¬ MeasurableSet s := by
  classical
  obtain ⟨b, hb, _, hbase⟩ := exists_countable_basis (B × B)
  obtain ⟨u, hu, _⟩ := hbase.exists_subset_of_mem_open
    (mem_univ (0 : B × B)) isOpen_univ
  obtain ⟨U, rfl⟩ := hb.exists_eq_range ⟨u, hu⟩
  let C : Set (B × B) := ⋂ n : ℕ, {z : B × B | z.1 n = 0} ∪ (U n)ᶜ
  have hC : IsClosed C := by
    apply isClosed_iInter
    intro n
    exact (isClosed_eq (by fun_prop) continuous_const).union
      (hbase.isOpen (mem_range_self n)).isClosed_compl
  let s := Prod.fst '' C
  refine ⟨s, hC.analyticSet.image_of_continuous continuous_fst, fun hs => ?_⟩
  have hne : sᶜ ≠ ∅ := by
    intro he
    have hfull : s = univ := by exact compl_injective (by simpa using he)
    let a : B := fun _ => 1
    obtain ⟨⟨x,y⟩, hxy, rfl'⟩ := (show a ∈ s by rw [hfull]; trivial)
    simp only at rfl'
    subst x
    obtain ⟨w, ⟨j, rfl⟩, hw, -⟩ := hbase.exists_subset_of_mem_open
      (mem_univ (a,y)) isOpen_univ
    exact (mem_iInter.mp hxy j).elim (by simp [a]) (fun h => h hw)
  have ha := hs.compl.analyticSet
  rw [AnalyticSet] at ha
  obtain ⟨f, hf, hr⟩ := ha.resolve_left hne
  let G : Set (B × B) := {z | z.1 = f z.2}
  have hG : IsClosed G := isClosed_eq continuous_fst (hf.comp continuous_snd)
  let a : B := fun n => if U n ⊆ Gᶜ then 1 else 0
  have heq (y : B) : (a,y) ∈ C ↔ a = f y := by
    change (a,y) ∈ C ↔ (a,y) ∈ G
    constructor
    · intro h
      by_contra hn
      obtain ⟨v, ⟨n, rfl⟩, hv, hv'⟩ :=
        hbase.exists_subset_of_mem_open hn hG.isOpen_compl
      exact (mem_iInter.mp h n).elim (by simp [a, hv']) (fun h' => h' hv)
    · intro h
      apply mem_iInter.mpr
      intro n
      by_cases hn : U n ⊆ Gᶜ
      · exact Or.inr (fun hh => hn hh h)
      · exact Or.inl (by simp [a, hn])
  have absurdEq : a ∈ s ↔ a ∈ sᶜ := by
    rw [← hr]
    constructor
    · rintro ⟨⟨x,y⟩, h, hx⟩
      change x = a at hx
      subst x
      exact ⟨y, ((heq y).mp h).symm⟩
    · rintro ⟨y, hy⟩
      exact ⟨(a,y), (heq y).mpr hy.symm, rfl⟩
  exact iff_not_self absurdEq

/- 按已选的有限前缀决定下一项。 -/
noncomputable def path {α : Type} (g : List α → α) (n : ℕ) : α :=
  g (Nat.rec ([] : List α) (fun _ l => g l :: l) n)

theorem path_eq {α : Type} (g : List α → α) (n : ℕ) :
    path g n = g (res (path g) n) := by
  have h : res (path g) n = Nat.rec ([] : List α) (fun _ l => g l :: l) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [res_succ, ih]; rfl
  rw [h]; rfl

/- 每个柱集的像取可测包。除去一个共同的零测集后，
每个包中的点都能沿子包无限延伸，连续性确定其原像。 -/
theorem universal {s : Set ℝ} (hs : AnalyticSet s) : universallyMeasurable s := by
  classical
  intro μ hμ
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact nullMeasurableSet_empty
  let A := fun l : List ℕ => f '' {x : B | res x l.length = l}
  let H := fun l => toMeasurable μ (A l) ∩ closure (A l)
  have hm (l) : MeasurableSet (H l) :=
    (measurableSet_toMeasurable _ _).inter isClosed_closure.measurableSet
  have hi (l) : A l ⊆ H l :=
    subset_inter (subset_toMeasurable _ _) subset_closure
  have he : ∀ᵐ y ∂μ, ∀ l : List ℕ, y ∈ H l → ∃ i, y ∈ H (i :: l) := by
    apply ae_all_iff.mpr
    intro l
    let V := ⋃ i, H (i :: l)
    have hv : A l ⊆ V := by
      rintro _ ⟨x, hx, rfl⟩
      exact mem_iUnion.mpr ⟨x l.length, hi _ ⟨x, by
        change res x l.length = l at hx
        simp [hx], rfl⟩⟩
    have hz : μ (toMeasurable μ (A l) ∩ Vᶜ) = 0 := by
      rw [Measure.measure_toMeasurable_inter (MeasurableSet.iUnion
        (fun i => hm (i :: l))).compl (measure_ne_top _ _),
        show A l ∩ Vᶜ = ∅ from disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_left hv), measure_empty]
    filter_upwards [ae_iff.mpr (show μ {y | ¬ y ∉ toMeasurable μ (A l) ∩ Vᶜ} = 0 by
      simp only [not_not]; exact hz)] with y hy hy'
    exact mem_iUnion.mp (show y ∈ V from by_contra fun hn => hy ⟨hy'.1, hn⟩)
  apply (hm []).nullMeasurableSet.congr
  filter_upwards [he] with y hy
  apply propext
  constructor
  · intro h
    choose! g hg using hy
    let x := path g
    have hi' (n : ℕ) : y ∈ H (res x n) := by
      induction n with
      | zero => exact h
      | succ n ih =>
        rw [res_succ, show x n = _ from path_eq g n]
        exact hg _ ih
    refine ⟨x, ?_⟩
    by_contra hn
    obtain ⟨u, v, hu, hv, hxu, hyv, hd⟩ := t2_separation hn
    obtain ⟨n, hn'⟩ := exists_disjoint_cylinder (hu.isClosed_compl.preimage hf)
      (x := x) (by simpa using hxu)
    obtain ⟨_, hz, w, hw, rfl⟩ := mem_closure_iff.mp (hi' n).2 v hv hyv
    have hw' : w ∈ cylinder x n := by
      rw [cylinder_eq_res]
      simpa using hw
    exact disjoint_left.mp hn' (fun h' => disjoint_left.mp hd h' hz) hw'
  · rintro ⟨x, rfl⟩
    exact hi [] ⟨x, rfl, rfl⟩

/- 生成过程的每一步在可数个闭零测集之外都与一个 Borel 集相同。 -/
def Approx (s : Set ℝ) : Prop :=
  ∃ (t : Set ℝ) (F : ℕ → Set ℝ), MeasurableSet t ∧
    (∀ n, IsClosed (F n) ∧ volume (F n) = 0) ∧
    ∀ x, (∀ n, x ∉ F n) → (x ∈ s ↔ x ∈ t)

theorem approx {s : Set ℝ} (hs : inSigmaJordan s) : Approx s := by
  refine MeasurableSpace.generateFrom_induction jordan (fun t _ => Approx t)
    ?_ ?_ ?_ ?_ s hs
  · intro t ht _
    refine ⟨interior t, fun _ => frontier t, isOpen_interior.measurableSet,
      fun _ => ⟨isClosed_frontier, ht.2⟩, fun x hx => ⟨?_, fun h => interior_subset h⟩⟩
    exact fun h => by_contra fun hn => hx 0 ⟨subset_closure h, hn⟩
  · exact ⟨∅, fun _ => ∅, MeasurableSet.empty,
      fun _ => ⟨isClosed_empty, measure_empty⟩, fun _ _ => Iff.rfl⟩
  · rintro t _ ⟨u, F, hu, hF, he⟩
    exact ⟨uᶜ, F, hu.compl, hF, fun x hx => not_congr (he x hx)⟩
  · intro t _ h
    unfold Approx at h
    choose u F hu hF he using h
    refine ⟨⋃ i, u i, fun n => F n.unpair.1 n.unpair.2,
      MeasurableSet.iUnion hu, fun _ => hF _ _, fun x hx => ?_⟩
    simp only [mem_iUnion]
    exact exists_congr fun i => he i x fun j => by simpa using hx (Nat.pair i j)

abbrev Piece := {s : Set ℝ // IsCompact s ∧ 0 < volume s}

/- 第一个数字为编码，另外两个数字选择支集上的中心及半径。 -/
def digit (n : ℕ) := n.unpair.1

noncomputable def rad (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity

theorem rad_lim : Tendsto rad atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/- 每个父集保留支集上的可数稠密点列。子集避开全部保留点，
使得以后仍能在每个保留点的任意邻域内选出正测度的新子集。 -/
theorem splitPiece (K : Piece) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : ℕ → Piece, (∀ i, (P i).1 ⊆ K.1 ∧
      Metric.ediam (P i).1 ≤ ENNReal.ofReal ε) ∧
      Pairwise (fun i j => Disjoint (P i).1 (P j).1) ∧
      ∀ (F : Set ℝ), IsClosed F → volume F = 0 → ∀ a : ℕ,
        ∃ i, digit i = a ∧ (P i).1 ⊆ Fᶜ := by
  classical
  let μ := (volume : Measure ℝ).restrict K.1
  have pos : 0 < μ univ := by simpa [μ] using K.2.2
  have : Nonempty μ.support :=
    (Measure.nonempty_inter_support_of_pos pos).mono inter_subset_right |>.to_subtype
  obtain ⟨d, hd⟩ := exists_dense_seq μ.support
  let c := fun i => (d i : ℝ)
  let D := range c
  have hD : D.Countable := countable_range c
  let W := {s : Set ℝ // IsClosed s ∧ Disjoint s D}
  let center := fun n : ℕ => c n.unpair.2.unpair.1
  let r := fun n : ℕ => min (ε / 2) (rad n.unpair.2.unpair.2)
  have aux (n : ℕ) (w : W) :
      ∃ p : Piece, p.1 ⊆ K.1 ∧ p.1 ⊆ Metric.ball (center n) (r n) ∧
        Disjoint p.1 D ∧ Disjoint p.1 w.1 := by
    let U := Metric.ball (center n) (r n) ∩ w.1ᶜ
    have ho : IsOpen U := Metric.isOpen_ball.inter w.2.1.isOpen_compl
    have hu : center n ∈ U := ⟨Metric.mem_ball_self
      (lt_min (half_pos hε) (rad_pos _)),
      fun h => disjoint_left.mp w.2.2 h (mem_range_self _)⟩
    have hp := (Measure.mem_support_iff_forall _).mp
      (show center n ∈ μ.support from (d _).2) U (ho.mem_nhds hu)
    rw [show μ = volume.restrict K.1 from rfl, Measure.restrict_apply ho.measurableSet] at hp
    have hpos : 0 < volume ((U ∩ K.1) \ D) := by
      rw [measure_sdiff_null (hD.measure_zero volume)]
      exact hp
    obtain ⟨p, hp', hc, hv⟩ :=
      ((ho.measurableSet.inter K.2.1.measurableSet).diff hD.measurableSet).exists_lt_isCompact hpos
    exact ⟨⟨p, hc, hv⟩, fun x hx => (hp' hx).1.2, fun x hx => (hp' hx).1.1.1,
      disjoint_left.mpr fun x hx => (hp' hx).2,
      disjoint_left.mpr fun x hx => (hp' hx).1.1.2⟩
  choose p hK hb hD' hw using aux
  let acc : ℕ → W := Nat.rec ⟨∅, isClosed_empty, by simp⟩
    (fun n w => ⟨w.1 ∪ (p n w).1, w.2.1.union (p n w).2.1.isClosed,
      disjoint_union_left.mpr ⟨w.2.2, hD' n w⟩⟩)
  let P := fun n => p n (acc n)
  have step (n) : (acc (n+1)).1 = (acc n).1 ∪ (P n).1 := rfl
  have mono : Monotone fun n => (acc n).1 :=
    monotone_nat_of_le_succ fun n => by rw [step]; exact subset_union_left
  have dis (i j : ℕ) (h : i < j) : Disjoint (P i).1 (P j).1 := by
    have sub : (P i).1 ⊆ (acc (i+1)).1 := by rw [step]; exact subset_union_right
    exact (hw j (acc j)).symm.mono_left (sub.trans (mono h))
  refine ⟨P, fun i => ⟨hK _ _, ?_⟩, fun i j h => ?_, ?_⟩
  · apply Metric.ediam_le_of_forall_dist_le
    intro x hx y hy
    have h1 := lt_of_lt_of_le (Metric.mem_ball.mp (hb i (acc i) hx)) (min_le_left _ _)
    have h2 := lt_of_lt_of_le (Metric.mem_ball.mp (hb i (acc i) hy)) (min_le_left _ _)
    linarith [dist_triangle_right x y (center i)]
  · rcases lt_or_gt_of_ne h with h'|h'
    · exact dis i j h'
    · exact (dis j i h').symm
  · intro F hc hz a
    have hf : 0 < μ Fᶜ := by
      have hn : μ F = 0 := by
        rw [show μ = volume.restrict K.1 from rfl, Measure.restrict_apply hc.measurableSet]
        exact measure_mono_null inter_subset_left hz
      rw [show Fᶜ = univ \ F by ext; simp, measure_sdiff_null hn]
      exact pos
    obtain ⟨x,hx,hxs⟩ := Measure.nonempty_inter_support_of_pos hf
    obtain ⟨j,hj⟩ := hd.exists_mem_open (hc.isOpen_compl.preimage continuous_subtype_val)
      ⟨⟨x,hxs⟩, hx⟩
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds
      (show c j ∈ Fᶜ from hj))
    obtain ⟨k,hk⟩ := (rad_lim.eventually (gt_mem_nhds hδ)).exists
    refine ⟨Nat.pair a (Nat.pair j k), by simp [digit], (hb _ _).trans ?_⟩
    simp only [center, r, Nat.unpair_pair]
    exact (Metric.ball_subset_ball ((min_le_right _ _).trans hk.le)).trans hsub

/- 决策只读有限前缀和当前输入位，因此分支随输入连续变化。 -/
theorem liftDigits (next : List ℕ → ℕ → ℕ) :
    ∃ g : B → B, Continuous g ∧
      ∀ (x : B) (n : ℕ), g x n = next (res (g x) n) (x n) := by
  let g : B → B := fun x => path fun l => next l (x l.length)
  have eq (x : B) (n : ℕ) : g x n = next (res (g x) n) (x n) := by
    simpa only [res_length] using path_eq (fun l => next l (x l.length)) n
  have same (x y : B) (n : ℕ) (h : y ∈ cylinder x n) :
      res (g y) n = res (g x) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h' := ih (cylinder_anti x (Nat.le_succ n) h)
      rw [res_succ, res_succ, eq y n, eq x n, h', mem_cylinder_iff.mp h n (Nat.lt_succ_self _)]
  refine ⟨g, continuous_pi fun n => continuous_iff_continuousAt.mpr fun x => ?_, eq⟩
  apply (continuousAt_const (y := g x n)).congr
  filter_upwards [(isOpen_cylinder (fun _ => ℕ) x (n+1)).mem_nhds (self_mem_cylinder _ _)] with y hy
  exact (res_eq_res.mp (same x y _ hy) (Nat.lt_succ_self n)).symm

/- 连续单射 e 先于例外集列 F 固定。给定 F 后，在第 n 层选择
既保留输入的第 n 位又避开 F n 的子集，得到连续映射 g。 -/
theorem coding :
    ∃ e : B → ℝ, Continuous e ∧ Injective e ∧
      ∀ F : ℕ → Set ℝ, (∀ n, IsClosed (F n) ∧ volume (F n) = 0) →
      ∃ g : B → B, Continuous g ∧ (∀ x n, digit (g x n) = x n) ∧
        ∀ x n, e (g x) ∉ F n := by
  classical
  choose P hP hd ha using fun (K : Piece) (n : ℕ) => splitPiece K (rad n) (rad_pos n)
  let root : Piece := ⟨Icc 0 1, isCompact_Icc, by simp⟩
  let T : List ℕ → Piece := List.rec root (fun i l p => P p l.length i)
  let A : List ℕ → Set ℝ := fun l => (T l).1
  have step (i l) : A (i :: l) = (P (T l) l.length i).1 := rfl
  have anti : CantorScheme.Antitone A := fun l i => (hP (T l) l.length i).1
  have closed : CantorScheme.ClosureAntitone A :=
    anti.closureAntitone fun l => (T l).2.1.isClosed
  have dis : CantorScheme.Disjoint A := fun l => hd (T l) l.length
  have diam : CantorScheme.VanishingDiam A := by
    intro x
    rw [← tendsto_add_atTop_iff_nat 1]
    have h := ENNReal.tendsto_ofReal rad_lim
    rw [ENNReal.ofReal_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) fun n => ?_
    change Metric.ediam (A (res x (n+1))) ≤ ENNReal.ofReal (rad n)
    rw [res_succ, step, res_length]
    exact (hP _ _ _).2
  have total : (CantorScheme.inducedMap A).1 = univ :=
    closed.map_of_vanishingDiam diam fun l => nonempty_of_measure_ne_zero (T l).2.2.ne'
  let inc : B → (CantorScheme.inducedMap A).1 := fun x => ⟨x, by rw [total]; trivial⟩
  let e := (CantorScheme.inducedMap A).2 ∘ inc
  refine ⟨e, diam.map_continuous.comp (continuous_id.subtype_mk _),
    dis.map_injective.comp (show Injective inc from fun _ _ h => congrArg Subtype.val h), ?_⟩
  intro F hF
  choose nxt hn he using fun (l : List ℕ) (a : ℕ) =>
    ha (T l) l.length (F l.length) (hF _).1 (hF _).2 a
  obtain ⟨g, hg, ge⟩ := liftDigits nxt
  refine ⟨g, hg, fun x n => by rw [ge]; exact hn _ _, fun x n => ?_⟩
  have hm : e (g x) ∈ A (res (g x) (n+1)) := CantorScheme.map_mem (inc (g x)) (n+1)
  rw [res_succ, ge, step] at hm
  simpa only [res_length, mem_compl_iff] using he (res (g x) n) (x n) hm

/- 若像集属于 σ(J)，沿 e ∘ g 拉回它的 Borel 近似集，
就精确得到最初的解析非 Borel 集，矛盾。 -/
theorem outside : ∃ s : Set ℝ, AnalyticSet s ∧ ¬ inSigmaJordan s := by
  obtain ⟨s, hs, hns⟩ := diagonal
  obtain ⟨e, he, inj, avoid⟩ := coding
  let decode : B → B := fun x n => digit (x n)
  have hc : Continuous decode :=
    continuous_pi fun n => (continuous_of_discreteTopology (f := digit)).comp (continuous_apply n)
  refine ⟨e '' (decode ⁻¹' s), (hs.preimage hc).image_of_continuous he, fun hj => ?_⟩
  obtain ⟨t, F, ht, hF, h⟩ := approx hj
  obtain ⟨g, hg, hdec, hgF⟩ := avoid F hF
  have eq : s = (e ∘ g) ⁻¹' t := by
    ext x
    change x ∈ s ↔ e (g x) ∈ t
    rw [← h _ (hgF x), inj.mem_set_image, mem_preimage,
      show decode (g x) = x from funext (hdec x)]
  exact hns (eq.symm ▸ ht.preimage (he.comp hg).measurable)

/- Vitali 代表集。若可测，Steinhaus 定理会给出两个相差非零有理数的代表。 -/
theorem vitali : ∃ s : Set ℝ, ¬ NullMeasurableSet s volume := by
  let R : Setoid ℝ :=
    { r := fun x y => ∃ q : ℚ, x + (q : ℝ) = y
      iseqv := {
        refl := fun _ => ⟨0, by simp⟩
        symm := by
          rintro x y ⟨q,rfl⟩
          exact ⟨-q, by simp⟩
        trans := by
          rintro x y z ⟨q,rfl⟩ ⟨r,rfl⟩
          exact ⟨q+r, by simp [add_assoc]⟩ } }
  let f : ℝ → ℝ := fun x => (Quotient.mk R x).out
  have eq (x : ℝ) : Quotient.mk R (f x) = Quotient.mk R x := Quotient.out_eq _
  refine ⟨range f, fun hm => ?_⟩
  have hp : 0 < volume (range f) := by
    by_contra! hn
    let V : ℚ → Set ℝ := fun q => (fun x : ℝ => x + (q : ℝ)) ⁻¹' range f
    have cover : (univ : Set ℝ) ⊆ ⋃ q, V q := by
      intro x _
      obtain ⟨q,hq⟩ : ∃ q : ℚ, x + (q : ℝ) = f x := Quotient.exact (eq x).symm
      exact mem_iUnion.mpr ⟨q, show x + (q : ℝ) ∈ range f by rw [hq]; exact mem_range_self _⟩
    have hz (q : ℚ) : volume (V q) = 0 :=
      (measure_preimage_add_right volume (q : ℝ) (range f)).trans (le_bot_iff.mp hn)
    have hzero := measure_mono_null cover (measure_iUnion_null hz)
    rw [Real.volume_univ] at hzero
    exact ENNReal.top_ne_zero hzero
  obtain ⟨t, ht, hmt, he⟩ := hm.exists_measurable_subset_ae_eq
  have hpt : 0 < volume t := (measure_congr he).symm ▸ hp
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (Measure.sub_mem_nhds_zero_of_addHaar_pos volume t hmt hpt)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hδ
  obtain ⟨x,hx,y,hy,hxy⟩ := Set.mem_sub.mp
    (hball (show (q : ℝ) ∈ Metric.ball 0 δ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq]
      exact hq'))
  obtain ⟨u,rfl⟩ := ht hx
  obtain ⟨v,rfl⟩ := ht hy
  have h : Quotient.mk R (f v) = Quotient.mk R (f u) :=
    Quotient.sound (show ∃ r : ℚ, f v + (r : ℝ) = f u from ⟨q, by linarith⟩)
  rw [eq, eq] at h
  have hf : f v = f u := congrArg Quotient.out h
  linarith

theorem cantor_null : volume cantorSet = 0 := by
  let V := (fun x : ℝ => x * 3) ⁻¹' cantorSet
  let W := (fun x : ℝ => x * 3) ⁻¹' ((fun x : ℝ => x + (-2)) ⁻¹' cantorSet)
  have hs : cantorSet ⊆ V ∪ W := by
    intro x hx
    rw [cantorSet_eq_union_halves] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · left
      change y / 3 * 3 ∈ cantorSet
      rwa [div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    · right
      change (2+y) / 3 * 3 + (-2) ∈ cantorSet
      rwa [show (2+y) / 3 * 3 + (-2) = y by ring]
  have h := (measure_mono (μ := volume) hs).trans (measure_union_le V W)
  unfold V W at h
  rw [Real.volume_preimage_mul_right (by norm_num : (3 : ℝ) ≠ 0),
    Real.volume_preimage_mul_right (by norm_num : (3 : ℝ) ≠ 0),
    measure_preimage_add_right] at h
  have hf := isCompact_cantorSet.measure_lt_top (μ := volume)
  have fin : ENNReal.ofReal |(3 : ℝ)⁻¹| * volume cantorSet ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.ne
  have b := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin, fin⟩) h
  rw [ENNReal.toReal_add fin fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 3⁻¹)] at b
  have h0 : (volume cantorSet).toReal = 0 := by linarith [ENNReal.toReal_nonneg (a := volume cantorSet)]
  exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right hf.ne

/- 把代表集嵌入 Cantor 集。若像普遍可测，沿有限推前测度拉回即得矛盾。 -/
theorem inside : ∃ t : Set ℝ, inSigmaJordan t ∧ ¬ universallyMeasurable t := by
  obtain ⟨s, hs⟩ := vitali
  let e : ℝ ≃ᵐ (ℕ → Bool) := PolishSpace.measurableEquivNatBoolOfNotCountable not_countable
  let f : ℝ → ℝ := fun x => (cantorSetHomeomorphNatToBool.symm (e x) : ℝ)
  have hf : Measurable f := (continuous_subtype_val.comp
    cantorSetHomeomorphNatToBool.symm.continuous).measurable.comp e.measurable
  have inj : Injective f := Subtype.val_injective.comp
    (cantorSetHomeomorphNatToBool.symm.injective.comp e.injective)
  have sub : f '' s ⊆ cantorSet := by
    rintro _ ⟨x, _, rfl⟩
    exact (cantorSetHomeomorphNatToBool.symm (e x)).property
  refine ⟨f '' s, MeasurableSpace.measurableSet_generateFrom
    (show f '' s ∈ jordan from ⟨isCompact_cantorSet.isBounded.subset sub,
      measure_mono_null (frontier_subset_closure.trans
        (closure_minimal sub isClosed_cantorSet)) cantor_null⟩), fun h => ?_⟩
  let μ := (volume : Measure ℝ).toFinite
  have h' := (h (μ.map f) inferInstance).preimage (hf.quasiMeasurePreserving μ)
  rw [Set.preimage_image_eq _ inj] at h'
  exact hs (h'.mono_ac (absolutelyContinuous_toFinite _))

end JordanComparison

theorem OMA.solution : type_of% @OMA.S_mo_315051_c2.main := by
  obtain ⟨s, hs, hj⟩ := JordanComparison.outside
  obtain ⟨t, ht, hu⟩ := JordanComparison.inside
  exact ⟨⟨s, hs, JordanComparison.universal hs, hj⟩,
    ⟨t, ht, fun ha => hu (JordanComparison.universal ha), hu⟩⟩
