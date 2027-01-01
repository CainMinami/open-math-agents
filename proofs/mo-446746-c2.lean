import OMAStatements.S_mo_446746_c2

open Set Filter Topology MeasureTheory ProbabilityTheory OMA.S_mo_446746_c2

private theorem avg_mono {n : ℕ} {f g : ℕ → ℝ} (h : ∀ i ∈ Finset.range n, f i ≤ g i) :
    avg n f ≤ avg n g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

private theorem grid {T : Type} [MetricSpace T] {L : ℝ → ℝ} (hl : MonotoneOn L (Ioi 0))
    (n : ℕ) (e : ℕ → T → ℝ) (hc : ∀ i < n, Continuous (e i))
    (hp : ∀ i < n, ∀ t, 0 < e i t)
    (hr : ∀ x > 0, ContinuousWithinAt L (Ici x) x)
    (G : ℕ → Finset T) (hne : ∀ k, (G k).Nonempty)
    (hd : ∀ t, ∃ g : ℕ → T, (∀ k, g k ∈ G k) ∧ Tendsto g atTop (𝓝 t)) :
    ∃ u : ℕ → T, (∀ k, u k ∈ G k ∧ ∀ v ∈ G k, fit n e L (u k) ≤ fit n e L v) ∧
      ∀ t, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, fit n e L (u k) < fit n e L t + ε := by
  choose u hu hmin using fun k => (G k).exists_min_image (fit n e L) (hne k)
  refine ⟨u, fun k => ⟨hu k, hmin k⟩, ?_⟩
  intro t ε hε
  obtain ⟨g, hg, ht⟩ := hd t
  let F := fun i k => L (max (e i (g k)) (e i t))
  have hF : Tendsto (fun k => avg n (fun i => F i k)) atTop (𝓝 (fit n e L t)) := by
    unfold fit avg
    apply tendsto_const_nhds.mul
    apply tendsto_finsetSum
    intro i hi
    have h := Finset.mem_range.mp hi
    apply (hr _ (hp i h t)).tendsto.comp (f := fun k => max (e i (g k)) (e i t))
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun k => le_max_right (e i (g k)) (e i t)⟩
    simpa only [Function.comp_def, max_self] using
      (((hc i h).tendsto t).comp ht).max (tendsto_const_nhds (x := e i t))
  filter_upwards [hF.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with k hk
  refine lt_of_le_of_lt ((hmin k _ (hg k)).trans (avg_mono ?_)) hk
  intro i hi
  have h := hp i (Finset.mem_range.mp hi) (g k)
  exact hl h (lt_of_lt_of_le h (le_max_left _ _)) (le_max_left _ _)

private theorem measLoss {Z : Type} [MeasurableSpace Z] {L : ℝ → ℝ}
    (hc : ContinuousOn L (Ioi 0)) {g : Z → ℝ} (hg : Measurable g) (hp : ∀ z, 0 < g z) :
    Measurable (fun z => L (g z)) := by
  exact (continuousOn_iff_continuous_domRestrict.mp hc).measurable.comp
    (show Measurable (fun z => (⟨g z, hp z⟩ : Ioi (0 : ℝ))) from hg.subtype_mk)

variable {Ω Z T : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MetricSpace T]
  {P : Measure Ω} {X : ℕ → Ω → Z} {L : ℝ → ℝ} {e : Z → T → ℝ} {m : Z → ℝ}

private theorem lowerApprox (hl : MonotoneOn L (Ioi 0)) (hc : ContinuousOn L (Ioi 0))
    (hx : AEMeasurable (X 0) P) (he : ∀ t, Measurable (fun z => e z t))
    (heq : ∀ t, ∀ δ : ℝ, 0 < δ → ∀ᶠ v in 𝓝 t, ∀ z, |e z v - e z t| < δ)
    (hm : Measurable m) (hp : ∀ z t, 0 < m z ∧ m z ≤ e z t)
    (hi : Integrable (fun w => L (m (X 0 w))) P)
    (t : T) (ht : Integrable (fun w => L (e (X 0 w) t)) P)
    (a : ℝ) (ha : a < risk P X e L t) :
    ∃ b : Z → ℝ, Measurable b ∧ Integrable (fun w => b (X 0 w)) P ∧
      a < (∫ w, b (X 0 w) ∂P) ∧ ∀ᶠ v in 𝓝 t, ∀ z, b z ≤ L (e z v) := by
  let d := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hd (n) : 0 < d n := by unfold d; positivity
  let r := fun n z => max (m z) (e z t - d n)
  have rp (n z) : 0 < r n z := lt_of_lt_of_le (hp z t).1 (le_max_left _ _)
  have rm (n) : Measurable (fun z => L (r n z)) :=
    measLoss hc (hm.max ((he t).sub measurable_const)) (rp n)
  let F := fun n w => L (r n (X 0 w))
  have hF (n) : AEStronglyMeasurable (F n) P :=
    ((rm n).comp_aemeasurable hx).aestronglyMeasurable
  let B := fun w => ‖L (m (X 0 w))‖ + ‖L (e (X 0 w) t)‖
  have hB : Integrable B P := hi.norm.add ht.norm
  have hb (n) : ∀ᵐ w ∂P, ‖F n w‖ ≤ B w := by
    apply Eventually.of_forall
    intro w
    let z := X 0 w
    have h₁ : L (m z) ≤ L (r n z) := hl (hp z t).1 (rp n z) (le_max_left _ _)
    have h₂ : L (r n z) ≤ L (e z t) :=
      hl (rp n z) ((hp z t).1.trans_le (hp z t).2)
        (max_le (hp z t).2 (sub_le_self _ (hd n).le))
    change ‖L (r n z)‖ ≤ ‖L (m z)‖ + ‖L (e z t)‖
    simp only [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [neg_le_abs (L (m z)), abs_nonneg (L (e z t))],
      by linarith [le_abs_self (L (e z t)), abs_nonneg (L (m z))]⟩
  have hlim : Tendsto (fun n => ∫ w, F n w ∂P) atTop (𝓝 (risk P X e L t)) := by
    apply tendsto_integral_of_dominated_convergence B hF hB hb
    apply Eventually.of_forall
    intro w
    let z := X 0 w
    have h : Tendsto (fun n => r n z) atTop (𝓝 (e z t)) := by
      have hd0 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [sub_zero, max_eq_right (hp z t).2] using
        (tendsto_const_nhds (x := m z)).max ((tendsto_const_nhds (x := e z t)).sub hd0)
    exact (hc _ ((hp z t).1.trans_le (hp z t).2)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall fun n => rp n z⟩)
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds ha)).exists
  refine ⟨_, rm n, hB.mono' (hF n) (hb n), hn, ?_⟩
  filter_upwards [heq t (d n) (hd n)] with v hv
  intro z
  exact hl (rp n z) ((hp z v).1.trans_le (hp z v).2)
    (max_le (hp z v).2 (by linarith [(abs_lt.mp (hv z)).1]))

private theorem law [IsProbabilityMeasure P]
    (hind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    {b : Z → ℝ} (hm : Measurable b) (hi : Integrable (fun w => b (X 0 w)) P) :
    ∀ᵐ w ∂P, Tendsto (fun n => avg n (fun i => b (X i w))) atTop
      (𝓝 (∫ w, b (X 0 w) ∂P)) := by
  exact strong_law_ae (fun i => b ∘ X i) hi
    (fun i j hij => (hind i j hij).comp hm hm) (fun i => (hid i).comp hm)

theorem OMA.solution : type_of% @OMA.S_mo_446746_c2.main := by
  intro L hl
  constructor
  · intro T inst n _ e
    exact grid hl n e
  intro Ω Z T mΩ mZ mt ct P prob X hind hid e he heq hc hi m hm hp hmi t₀ hmin
  have law₀ := law hind hid (measLoss hc (he t₀)
    (fun z => (hp z t₀).1.trans_le (hp z t₀).2)) (hi t₀)
  let A := fun w n => fit n (fun i => e (X i w)) L
  have away (k : ℕ) : ∀ᵐ w ∂P, ∀ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) →
      ∀ᶠ n in atTop, ∀ v, 1 / ((k : ℝ) + 1) ≤ dist v t₀ → A w n t₀ + η n < A w n v := by
    let S := {v | 1 / ((k : ℝ) + 1) ≤ dist v t₀}
    have hs : IsCompact S := (isClosed_le continuous_const
      (continuous_id.dist (continuous_const (y := t₀)))).isCompact
    have gap (v : S) : (v : T) ≠ t₀ := by
      intro hv
      have hv' : 1 / ((k : ℝ) + 1) ≤ dist (v : T) t₀ := v.property
      rw [hv, dist_self] at hv'
      exact (not_lt.mpr hv') (by positivity)
    choose b mb ib gb nb using fun v : S =>
      lowerApprox hl hc (hid 0).aemeasurable_fst he heq hm hp hmi v (hi v)
        _ (hmin v (gap v))
    let U := fun v : S => {x : T | ∀ z, b v z ≤ L (e z x)}
    obtain ⟨s, cover⟩ := hs.elim_nhds_subcover' (fun x hx => U ⟨x,hx⟩)
      (fun x hx => nb ⟨x,hx⟩)
    have laws : ∀ᵐ w ∂P, ∀ v : ↥s, Tendsto
        (fun n => avg n (fun i => b v.val (X i w))) atTop
        (𝓝 (∫ w, b v.val (X 0 w) ∂P)) :=
      ae_all_iff.mpr fun v => law hind hid (mb v.val) (ib v.val)
    filter_upwards [law₀, laws] with w hw hw'
    intro η hη
    have hw₀ : Tendsto (fun n => A w n t₀ + η n) atTop (𝓝 (risk P X e L t₀)) := by
      simpa only [A, fit, risk, add_zero] using hw.add hη
    have hall := eventually_all.mpr (fun v : ↥s => hw₀.eventually_lt (hw' v) (gb v.val))
    filter_upwards [hall] with n hn
    intro x hx
    obtain ⟨v,hv,hxv⟩ := mem_iUnion₂.mp (cover (show x ∈ S from hx))
    exact (hn ⟨v,hv⟩).trans_le (avg_mono (fun i _ => hxv (X i w)))
  filter_upwards [ae_all_iff.mpr away] with w hw
  intro u η hη hu
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hw k η hη, hu] with n hn hnu
  exact lt_trans (lt_of_not_ge fun h => (hn (u n) h).not_ge (hnu t₀)) hk
