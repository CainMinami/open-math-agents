import OMAStatements.S_mo_439179_c2

open Set Metric Topology
open scoped ENNReal

namespace OMA.S_mo_439179_c2

variable {X : Type} [MetricSpace X]

private lemma center (i : Disc X) : i.1 ∈ region i :=
  mem_ball_self i.2.property

private lemma costUnion {s u : Set X} {f : X → ℝ}
    (hs : NullCost s f) (hu : NullCost u f) : NullCost (s ∪ u) f := by
  classical
  intro ε hε
  obtain ⟨D, hD, d⟩ := hs (ε/2) (half_pos hε)
  obtain ⟨E, hE, e⟩ := hu (ε/2) (half_pos hε)
  refine ⟨D ∪ E, ?_, ?_⟩
  · rintro x (hx|hx)
    · obtain ⟨i, hi, hi'⟩ := hD x hx
      exact ⟨i, Finset.mem_union_left _ hi, hi'⟩
    · obtain ⟨i, hi, hi'⟩ := hE x hx
      exact ⟨i, Finset.mem_union_right _ hi, hi'⟩
  · intro t ht
    have hd := d t fun i hi => ht i (Finset.mem_union_left _ hi)
    have he := e t fun i hi => ht i (Finset.mem_union_right _ hi)
    have hn : 0 ≤ ∑ i ∈ D ∩ E, diam (region i) ^ f (t i) :=
      Finset.sum_nonneg fun _ _ => Real.rpow_nonneg diam_nonneg _
    linarith [Finset.sum_union_inter (s₁ := D) (s₂ := E) (f := fun i => diam (region i) ^ f (t i))]


private lemma costMono {s u : Set X} {f : X → ℝ} (h : s ⊆ u)
    (hu : NullCost u f) : NullCost s f := by
  intro ε hε
  obtain ⟨D, hD, hd⟩ := hu ε hε
  exact ⟨D, fun x hx => hD x (h hx), hd⟩

private lemma patch {s : Set X} (hs : IsCompact s) {f : X → ℝ}
    (h : ∀ x ∈ s, ∃ U ∈ 𝓝 x, NullCost U f) : NullCost s f := by
  refine hs.induction_on (p := fun t => NullCost t f) ?_
    (fun _ _ => costMono) (fun _ _ => costUnion) ?_
  · intro ε hε
    exact ⟨∅, by simp, by intro t _; simpa using hε.le⟩
  · intro x hx
    obtain ⟨U, hU, hu⟩ := h x hx
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, hu⟩

private lemma smallerPower {d a b : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (ha : 0 < a) (hab : a ≤ b) : d ^ b ≤ d ^ a := by
  rcases hd.eq_or_lt with h|h
  · rw [← h, Real.zero_rpow ha.ne', Real.zero_rpow (ha.trans_le hab).ne']
  exact Real.rpow_le_rpow_of_exponent_ge h hd' hab

private lemma freeze {f : X → ℝ} {s : Set X} {a : ℝ}
    (hf : ∀ x, 0 < f x) (hn : NullCost univ f)
    (h : ∀ x ∈ s, f x ≤ a) : Small s a := by
  classical
  intro ε hε
  obtain ⟨D, hD, hd⟩ := hn (min ε (1/2)) (by positivity)
  let P := fun i : Disc X => ∃ x ∈ s, x ∈ region i
  have pick (i : Disc X) : ∃ x ∈ region i, P i → x ∈ s := by
    by_cases hi : P i
    · obtain ⟨x,hx,hx'⟩ := hi
      exact ⟨x,hx',fun _ => hx⟩
    exact ⟨i.1, center i, fun hp => (hi hp).elim⟩
  choose t ht ht' using pick
  have bound := hd t (fun i _ => ht i)
  refine ⟨D.filter P, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hi'⟩ := hD x trivial
    exact ⟨i, Finset.mem_filter.mpr ⟨hi,x,hx,hi'⟩, hi'⟩
  · intro u _
    apply le_trans _ (bound.trans (min_le_left _ _))
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset P D) (fun _ _ _ => Real.rpow_nonneg diam_nonneg _))
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
    apply smallerPower diam_nonneg _ (hf _) (h _ (ht' i hp))
    by_contra! hi'
    have h1 := Real.one_le_rpow hi'.le (hf (t i)).le
    have h2 := Finset.single_le_sum (f := fun j => diam (region j) ^ f (t j))
      (fun _ _ => Real.rpow_nonneg diam_nonneg _) hi
    linarith [bound.trans (min_le_right _ _)]

private lemma raiseLocal {s : Set X} {a : ℝ} (ha : 0 < a) (hs : Small s a)
    {g : X → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ x ∈ s, ∀ y, dist y x < δ → a ≤ g y) : NullCost s g := by
  classical
  intro ε hε
  let r := min δ 1
  have hr : 0 < r := lt_min hδ zero_lt_one
  have hp := Real.rpow_pos_of_pos hr a
  obtain ⟨D,hD,hd⟩ := hs (min ε (r ^ a / 2)) (by positivity)
  have bound : ∑ i ∈ D, diam (region i) ^ a ≤ min ε (r ^ a / 2) :=
    hd Prod.fst (fun i _ => center i)
  let P := fun i : Disc X => ∃ x ∈ s, x ∈ region i
  refine ⟨D.filter P, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,hi,hi'⟩ := hD x hx
    exact ⟨i, Finset.mem_filter.mpr ⟨hi,x,hx,hi'⟩, hi'⟩
  · intro t ht
    apply le_trans _ (bound.trans (min_le_left _ _))
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset P D) (fun _ _ _ => Real.rpow_nonneg diam_nonneg _))
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hdi,x,hx,hxi⟩ := Finset.mem_filter.mp hi
    have hsmall : diam (region i) < r := by
      by_contra! hh
      have hl := Real.rpow_le_rpow hr.le hh ha.le
      have hu := Finset.single_le_sum (f := fun j => diam (region j) ^ a)
        (fun _ _ => Real.rpow_nonneg diam_nonneg _) hdi
      linarith [bound.trans (min_le_right _ _)]
    have ht' := dist_le_diam_of_mem isBounded_ball (ht i hi) hxi
    exact smallerPower diam_nonneg (hsmall.le.trans (min_le_right _ _)) ha
      (hg x hx _ ((ht'.trans_lt hsmall).trans_le (min_le_left _ _)))

private lemma below {x : X} {b : ℝ} (hb : 0 < b)
    (hx : dimension x < ENNReal.ofReal b) : x ∈ thin X b := by
  unfold dimension at hx
  obtain ⟨f,h⟩ := iInf_lt_iff.mp hx
  obtain ⟨⟨hc,hp,hn⟩,hf⟩ := iInf_lt_iff.mp h
  exact ⟨{y | f y < b}, isOpen_lt hc continuous_const,
    (ENNReal.ofReal_lt_ofReal_iff hb).mp hf,
    freeze hp hn (fun _ hy => le_of_lt hy)⟩

private lemma upper (H : ∃ A : ℝ, 0 < A ∧ Small (univ : Set X) A)
    {a : ℝ} (ha : 0 < a) {x : X} (hx : x ∈ thin X a) :
    dimension x ≤ ENNReal.ofReal a := by
  obtain ⟨A,hA,hall⟩ := H
  obtain ⟨U,hU,hxU,hu⟩ := hx
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  let g := fun y => a + A / (r/2) * dist y x
  have hg (y : X) : a ≤ g y := le_add_of_nonneg_right (by positivity)
  have hn : NullCost univ g := by
    have hcost := raiseLocal ha hu zero_lt_one (g := g) (fun _ _ y _ => hg y)
    let S := {y | r ≤ dist y x}
    have hS : Small S A := costMono (subset_univ S) hall
    have hcost' : NullCost S g := by
      refine raiseLocal hA hS (half_pos hr) ?_
      intro z hz y hy
      change r ≤ dist z x at hz
      have hdist : r/2 ≤ dist y x := by
        linarith [dist_triangle z y x, dist_comm z y]
      have hm := mul_le_mul_of_nonneg_left hdist (show 0 ≤ A / (r/2) by positivity)
      rw [div_mul_cancel₀ _ (half_pos hr).ne'] at hm
      unfold g
      linarith
    apply costMono _ (costUnion hcost hcost')
    intro y _
    rcases lt_or_ge (dist y x) r with hy|hy
    · exact Or.inl (hrU hy)
    exact Or.inr hy
  have hc : Continuous g := by unfold g; fun_prop
  have hp : ∀ y, 0 < g y := fun y => ha.trans_le (hg y)
  unfold dimension
  refine iInf₂_le_of_le g ⟨hc,hp,hn⟩ ?_
  simp [g]

private lemma betweenReal {u v : ℝ≥0∞} (h : u < v) :
    ∃ a : ℝ, 0 < a ∧ u < ENNReal.ofReal a ∧ ENNReal.ofReal a < v := by
  obtain ⟨a,_,ha,hb⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  exact ⟨a, ENNReal.ofReal_pos.mp (bot_le.trans_lt ha), ha, hb⟩

private lemma globalSmall [CompactSpace X] {a : ℝ} (ha : 0 < a)
    (h : ∀ x : X, dimension x < ENNReal.ofReal a) : Small (univ : Set X) a := by
  apply patch isCompact_univ
  intro x _
  obtain ⟨U,hU,hx,hu⟩ := below ha (h x)
  exact ⟨U,hU.mem_nhds hx,hu⟩

private lemma openThin (X : Type) [MetricSpace X] (a : ℝ) : IsOpen (thin X a) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨U,hU,hx,hu⟩
  exact ⟨U, fun _ hy => ⟨U,hU,hy,hu⟩, hU, hx⟩

private lemma allThin {a : ℝ} (h : Small (univ : Set X) a) (x : X) : x ∈ thin X a :=
  ⟨univ,isOpen_univ,trivial,h⟩

end OMA.S_mo_439179_c2

open OMA.S_mo_439179_c2

theorem OMA.solution : type_of% @OMA.S_mo_439179_c2.main := by
  intro X inst compact
  constructor
  · intro h x
    unfold dimension
    refine iInf_eq_top.mpr fun f => iInf_eq_top.mpr ?_
    rintro ⟨hc,hp,hn⟩
    obtain ⟨A,hA⟩ := isCompact_univ.bddAbove_image hc.continuousOn
    have hb (y : X) : f y ≤ A := hA (mem_image_of_mem f (mem_univ y))
    exact (h ⟨A,(hp x).trans_le (hb x),freeze hp hn (fun y _ => hb y)⟩).elim
  intro H
  refine ⟨?_,?_,?_⟩
  · constructor
    · intro hc a b ha hab
      have hs : closure (thin X a) ⊆ {x : X | dimension x ≤ ENNReal.ofReal a} :=
        closure_minimal (fun _ hx => upper H ha hx) (isClosed_le hc continuous_const)
      intro x hx
      exact below (ha.trans hab) (lt_of_le_of_lt (hs hx)
        ((ENNReal.ofReal_lt_ofReal_iff (ha.trans hab)).mpr hab))
    · intro h
      apply continuous_iff_continuousAt.mpr
      intro x
      apply tendsto_order.mpr
      constructor
      · intro c hc
        obtain ⟨a,ha,hca,hax⟩ := betweenReal hc
        obtain ⟨b,hb,hab,hbx⟩ := betweenReal hax
        have hx : x ∈ (closure (thin X a))ᶜ := by
          intro hx'
          exact hbx.not_ge (upper H hb (h a b ha
            ((ENNReal.ofReal_lt_ofReal_iff hb).mp hab) hx'))
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        exact hca.trans_le (le_of_not_gt fun hy' => hy (subset_closure (below ha hy')))
      · intro c hc
        obtain ⟨a,ha,hxa,hac⟩ := betweenReal hc
        filter_upwards [(openThin X a).mem_nhds (below ha hxa)] with y hy
        exact (upper H ha hy).trans_lt hac
  · constructor
    · rintro ⟨c,hc⟩ a b ha hab ⟨x,hx⟩
      apply globalSmall (ha.trans hab)
      intro y
      rw [hc y, ← hc x]
      exact (upper H ha hx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (ha.trans hab)).mpr hab)
    · intro h
      have hle (x y : X) : dimension x ≤ dimension y := by
        by_contra! hxy
        obtain ⟨a,ha,hya,hax⟩ := betweenReal hxy
        obtain ⟨b,hb,hab,hbx⟩ := betweenReal hax
        have hs := h a b ha ((ENNReal.ofReal_lt_ofReal_iff hb).mp hab) ⟨y,below ha hya⟩
        exact hbx.not_ge (upper H hb (allThin hs x))
      exact ⟨⨆ y : X, dimension y, fun x =>
        le_antisymm (le_iSup dimension x) (iSup_le fun y => hle y x)⟩
  · constructor
    · intro h
      constructor
      · intro a ha hlt
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hlt.not_ge ((h x).symm.le.trans (upper H ha hx))
      · intro a hlt
        apply globalSmall (ENNReal.ofReal_pos.mp (bot_le.trans_lt hlt))
        exact fun x => (h x).trans_lt hlt
    · rintro ⟨lo,hi⟩ x
      apply le_antisymm
      · by_contra! hx
        obtain ⟨a,ha,hda,hax⟩ := betweenReal hx
        exact hax.not_ge (upper H ha (allThin (hi a hda) x))
      · by_contra! hx
        obtain ⟨a,ha,hxa,had⟩ := betweenReal hx
        have hm := below ha hxa
        rw [lo a ha had] at hm
        exact hm
