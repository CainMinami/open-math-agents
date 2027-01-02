import OMAStatements.S_mo_100776_c2

open scoped unitInterval Topology
open Polynomial Filter Set OMA.S_mo_100776_c2

namespace RootTracking

private theorem lowerBound {n : ℕ} (p : Polynomial ℂ) (hd : p.natDegree = n)
    (z : ℂ) {ε : ℝ} (hε : 0 < ε) (hb : ∀ w ∈ p.roots, ε ≤ ‖z - w‖) :
    ‖p.leadingCoeff‖ * ε ^ n ≤ ‖p.eval z‖ := by
  have hs := IsAlgClosed.splits p
  have hh := Multiset.prod_map_le_prod_map₀ (fun _ : ℂ => ε) (fun w => ‖z - w‖)
    (fun _ _ => hε.le) hb
  rw [Multiset.map_const', Multiset.prod_replicate, ← hs.natDegree_eq_card_roots,
    hd] at hh
  rw [hs.eval_eq_prod_roots, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  convert hh using 1
  exact (p.roots.prod_hom' (NormedField.toMulRingNorm ℂ) (fun w => z - w)).symm

private theorem nearby {T : Type} [TopologicalSpace T] {n : ℕ} (p : T → Polynomial ℂ)
    (hn : ∀ t, p t ≠ 0) (hd : ∀ t, (p t).natDegree = n)
    (cc : ∀ k, Continuous fun t => (p t).coeff k)
    (x : T) (z : ℂ) (hz : (p x).eval z = 0)
    (V : Set ℂ) (hV : V ∈ 𝓝 z) :
    ∀ᶠ t in 𝓝 x, ∃ w ∈ V, (p t).eval w = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  have hc : Continuous (fun t => (p t).eval z) := by
    simp_rw [eval_eq_sum_range, hd]
    exact continuous_finsetSum _ fun k _ => (cc k).mul continuous_const
  have hl : Continuous (fun t => (p t).leadingCoeff) := by
    simp_rw [← coeff_natDegree, hd]
    exact cc n
  have hlt : ‖(p x).eval z‖ < ‖(p x).leadingCoeff‖ * ε ^ n := by
    rw [show (p x).eval z = 0 from hz, norm_zero]
    exact mul_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr (hn x))) (pow_pos hε _)
  filter_upwards [(isOpen_lt hc.norm (hl.norm.mul (continuous_const
      (y := ε ^ n)))).mem_nhds hlt] with t ht
  change ‖(p t).eval z‖ < ‖(p t).leadingCoeff‖ * ε ^ n at ht
  by_contra! h
  have hb : ∀ w ∈ (p t).roots, ε ≤ ‖z - w‖ := by
    intro w hw
    by_contra! hw'
    apply h w (hball _)
    · exact (mem_roots (hn t)).mp hw
    · rwa [Metric.mem_ball, dist_comm, dist_eq_norm]
  exact ht.not_ge (lowerBound (p t) (hd t) z hε hb)

variable {n : ℕ}

/-- 每个初始根的开 Voronoi 区域中仍有根，由此得到局部连续编号。 -/
private theorem chart (a : I → Fin n → ℂ) (ha : ∀ t, Function.Injective (a t))
    (near : ∀ x i (V : Set ℂ), V ∈ 𝓝 (a x i) → ∀ᶠ t in 𝓝 x, ∃ j, a t j ∈ V)
    (x : I) :
    ∃ (U : Set I) (b : I → Equiv.Perm (Fin n)), x ∈ U ∧ IsOpen U ∧
      ∀ i, ContinuousOn (fun t => a t (b t i)) U := by
  classical
  let V (i : Fin n) := {z : ℂ | ∀ j, i ≠ j → dist z (a x i) < dist z (a x j)}
  have vo : ∀ i, IsOpen (V i) := by
    intro i
    simp only [V, ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  have vd : ∀ i j z, z ∈ V i → z ∈ V j → i = j := by
    intro i j z hi hj
    by_contra hij
    exact (hi j hij).not_ge (hj i (Ne.symm hij)).le
  have hm : ∀ᶠ t in 𝓝 x, ∀ i, ∃ j, a t j ∈ V i := by
    refine eventually_all.mpr fun i => near x i _ ((vo i).mem_nhds ?_)
    intro j hij
    rw [dist_self]
    exact dist_pos.mpr ((ha x).ne hij)
  obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp hm
  have sel : ∀ t, ∃ e : Equiv.Perm (Fin n), t ∈ U → ∀ i, a t (e i) ∈ V i := by
    intro t
    by_cases ht : t ∈ U
    · have h : ∀ i, ∃ j, a t j ∈ V i := hu ht
      choose g hg using h
      have inj : Function.Injective g := by
        intro i j hij
        exact vd i j _ (hg i) (hij.symm ▸ hg j : a t (g i) ∈ V j)
      exact ⟨Equiv.ofBijective g ⟨inj, Finite.injective_iff_surjective.mp inj⟩, fun _ => hg⟩
    · exact ⟨1, fun h => (ht h).elim⟩
  choose b hb using sel
  refine ⟨U, b, hx, ho, fun i t ht => ContinuousAt.continuousWithinAt ?_⟩
  refine tendsto_def.mpr fun W hw => ?_
  filter_upwards [ho.mem_nhds ht, near t (b t i) (W ∩ V i)
    (inter_mem hw ((vo i).mem_nhds (hb t ht i)))] with s hs h
  obtain ⟨j, hj, hj'⟩ := h
  obtain ⟨k, rfl⟩ := (b s).surjective j
  have hk := vd k i _ (hb s hs k) hj'
  subst k
  exact hj

/-- 沿有限细分逐段对齐根的编号。 -/
private theorem track (a : I → Fin n → ℂ) (ha : ∀ t, Function.Injective (a t))
    (near : ∀ x i (V : Set ℂ), V ∈ 𝓝 (a x i) → ∀ᶠ t in 𝓝 x, ∃ j, a t j ∈ V) :
    ∃ b : I → Equiv.Perm (Fin n), ∀ i, Continuous fun t => a t (b t i) := by
  classical
  choose U b hx ho hc using chart a ha near
  obtain ⟨t, ht, hm, ⟨N, hN⟩, hs⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval ho
      (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  suffices ∀ k : ℕ, ∃ d : I → Equiv.Perm (Fin n),
      ∀ i, ContinuousOn (fun x => a x (d x i)) (Icc 0 (t k)) by
    obtain ⟨d, hd⟩ := this N
    refine ⟨d, fun i => continuousOn_univ.mp ((hd i).mono ?_)⟩
    rw [hN N le_rfl]
    exact fun _ _ => ⟨bot_le, le_top⟩
  intro k
  induction k with
  | zero =>
    rw [ht, Icc_self]
    exact ⟨fun _ => 1, fun _ => continuousOn_singleton _ _⟩
  | succ k ih =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨y, hy⟩ := hs k
    let e := (d (t k)).trans (b y (t k)).symm
    refine ⟨fun x => if x ≤ t k then d x else e.trans (b y x), fun i => ?_⟩
    have eq : (fun x => a x ((if x ≤ t k then d x else e.trans (b y x)) i)) =
        fun x => if x ≤ t k then a x (d x i) else a x (b y x (e i)) := by
      funext x
      split <;> rfl
    rw [eq]
    refine ContinuousOn.if (fun x h => ?_) ((hd i).mono ?_) ((hc y (e i)).mono ?_)
    · cases frontier_Iic_subset _ h.2
      simp [e]
    · intro x h
      rw [closure_le_eq continuous_id' continuous_const] at h
      exact ⟨h.1.1, h.2⟩
    · intro x h
      simp only [not_le] at h
      exact hy ⟨closure_lt_subset_le continuous_const continuous_subtype_val h.2, h.1.2⟩

private theorem fine (r : I → Fin n → ℂ) (hr : ∀ i, Continuous fun t => r t i)
    (hi : ∀ t, Function.Injective (r t)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ →
      ∀ i j, i ≠ j → dist (r s i) (r t i) < dist (r s i) (r t j) := by
  let W := {p : I × I | ∀ i j, i ≠ j →
    dist (r p.1 i) (r p.2 i) < dist (r p.1 i) (r p.2 j)}
  have ho : IsOpen W := by
    simp only [W, ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => ?_
    exact isOpen_lt (((hr i).comp continuous_fst).dist ((hr i).comp continuous_snd))
      (((hr i).comp continuous_fst).dist ((hr j).comp continuous_snd))
  have hc : IsCompact (range (fun t : I => (t,t))) :=
    isCompact_range (continuous_id.prodMk continuous_id)
  have hsub : range (fun t : I => (t,t)) ⊆ W := by
    rintro _ ⟨t, rfl⟩ i j hij
    rw [dist_self]
    exact dist_pos.mpr ((hi t).ne hij)
  obtain ⟨δ, hd, h⟩ := hc.exists_thickening_subset_open ho hsub
  refine ⟨δ, hd, fun s t hst => h (a := (s,t)) (Metric.mem_thickening_iff.mpr
    ⟨(t,t), ⟨t, rfl⟩, ?_⟩)⟩
  simpa [Prod.dist_eq, hd] using max_lt hst hd

/-- 每条轨迹都落在一个连通分支中。循环标签通过商映射诱导连续的离散值函数，
从而区分不同循环所在的分支。 -/
private theorem count {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (g : I × Fin n → Y) (hg : Continuous g) (hs : Function.Surjective g)
    (p : Equiv.Perm (Fin n)) (he : ∀ i, g (1,i) = g (0,p i))
    (hf : ∀ u v, g u = g v → p.SameCycle u.2 v.2) :
    Nat.card (ConnectedComponents Y) = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid p)) := by
  let S := Equiv.Perm.SameCycle.setoid p
  let Q := Quotient S
  let : TopologicalSpace Q := ⊥
  let : DiscreteTopology Q := ⟨rfl⟩
  let label : Y → Q := fun y => Quotient.mk S (Function.surjInv hs y).2
  have hl : ∀ u, label (g u) = Quotient.mk S u.2 := by
    intro u
    exact Quotient.sound (hf _ _ (Function.surjInv_eq hs (g u)))
  have hcont : Continuous label := by
    rw [(hg.isClosedMap.isQuotientMap hg hs).continuous_iff]
    have eq : label ∘ g = (fun i => Quotient.mk S i) ∘ Prod.snd := funext hl
    rw [eq]
    exact (continuous_of_discreteTopology (f := fun i => (Quotient.mk S i : Q))).comp
      continuous_snd
  let c := fun i => ConnectedComponents.mk (g (0,i))
  have strand : ∀ t i, ConnectedComponents.mk (g (t,i)) = c i := by
    intro t i
    have hc : Continuous fun s : I => g (s,i) := hg.comp (continuous_id.prodMk continuous_const)
    exact congrArg hc.connectedComponentsMap
      (Subsingleton.elim (ConnectedComponents.mk t) (ConnectedComponents.mk (0 : I)))
  have step : ∀ i, c (p i) = c i := by
    intro i
    change ConnectedComponents.mk (g (0,p i)) = _
    rw [← he, strand]
  have cycle : ∀ i j, S.r i j → c i = c j := by
    intro i j hij
    obtain ⟨m, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := p) hij
    clear hij
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, step]
      exact ih
  let d : Q → ConnectedComponents Y := Quotient.lift c cycle
  apply Nat.card_congr (show ConnectedComponents Y ≃ Q from
    ⟨hcont.connectedComponentsLift, d, ?_, ?_⟩)
  · intro y
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe y
    obtain ⟨⟨t,i⟩, rfl⟩ := hs z
    rw [hcont.connectedComponentsLift_apply_coe, hl]
    exact (strand t i).symm
  · intro y
    obtain ⟨i, rfl⟩ := Quotient.exists_rep y
    exact hl (0,i)

private theorem compactBraid {f : Polynomial (Polynomial ℂ)} {q : I → ℂ}
    (hq : Continuous q)
    (r : I → Fin n → ℂ) (hc : ∀ i, Continuous fun t => r t i)
    (hr : ∀ t, Function.Injective (r t) ∧
      ∀ z, (fiberPoly f (q t)).eval z = 0 ↔ ∃ i, r t i = z)
    : CompactSpace (Braid f q) := by
  let g : I × Fin n → Braid f q := fun u =>
    ⟨(q u.1, r u.1 u.2), ⟨u.1, rfl⟩, ((hr u.1).2 _).mpr ⟨u.2, rfl⟩⟩
  have hg : Continuous g := by
    refine continuous_prod_of_discrete_right.mpr fun i => ?_
    exact (hq.prodMk (hc i)).subtype_mk _
  have sur : Function.Surjective g := by
    rintro ⟨⟨w,z⟩, ⟨t, ht⟩, hz⟩
    change q t = w at ht
    subst w
    obtain ⟨i, hi⟩ := ((hr t).2 z).mp hz
    exact ⟨(t,i), Subtype.ext (Prod.ext rfl hi)⟩
  exact ⟨sur.range_eq ▸ isCompact_range hg⟩

private theorem braidCount (f : Polynomial (Polynomial ℂ)) (q : I → ℂ)
    (hq : Continuous q) (h01 : q 0 = q 1)
    (hs : ∀ s t, q s = q t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (r : I → Fin n → ℂ) (hc : ∀ i, Continuous fun t => r t i)
    (hr : ∀ t, Function.Injective (r t) ∧
      ∀ z, (fiberPoly f (q t)).eval z = 0 ↔ ∃ i, r t i = z)
    (p : Equiv.Perm (Fin n)) (hp : ∀ i, r 1 i = r 0 (p i)) :
    Nat.card (ConnectedComponents (Braid f q)) =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid p)) := by
  let g : I × Fin n → Braid f q := fun u =>
    ⟨(q u.1, r u.1 u.2), ⟨u.1, rfl⟩, ((hr u.1).2 _).mpr ⟨u.2, rfl⟩⟩
  have hg : Continuous g := by
    refine continuous_prod_of_discrete_right.mpr fun i => ?_
    exact (hq.prodMk (hc i)).subtype_mk _
  have sur : Function.Surjective g := by
    rintro ⟨⟨w,z⟩, ⟨t, ht⟩, hz⟩
    change q t = w at ht
    subst w
    obtain ⟨i, hi⟩ := ((hr t).2 z).mp hz
    exact ⟨(t,i), Subtype.ext (Prod.ext rfl hi)⟩
  refine count g hg sur p (fun i => Subtype.ext (Prod.ext h01.symm (hp i))) ?_
  rintro ⟨s,i⟩ ⟨t,j⟩ h
  have ht : q s = q t := congrArg (fun u => u.val.1) h
  have hz : r s i = r t j := congrArg (fun u => u.val.2) h
  change p.SameCycle i j
  rcases hs s t ht with hst | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · subst t
    exact ((hr s).1 hz).sameCycle p
  · rw [hp] at hz
    exact Equiv.Perm.SameCycle.of_apply_right (((hr 0).1 hz).sameCycle p)
  · rw [hp] at hz
    exact Equiv.Perm.SameCycle.of_apply_left (((hr 0).1 hz).sameCycle p)

private theorem strands {f : Polynomial (Polynomial ℂ)} {q : I → ℂ}
    (hq : Continuous q) (h : Regular f q n) :
    ∃ r : I → Fin n → ℂ, (∀ i, Continuous fun t => r t i) ∧
      ∀ t, Function.Injective (r t) ∧
        ∀ z, (fiberPoly f (q t)).eval z = 0 ↔ ∃ i, r t i = z := by
  classical
  let e := fun t => Classical.choice (h t).2.2
  let a := fun t i => (e t i).val
  have ha : ∀ t, Function.Injective (a t) :=
    fun t _ _ hij => (e t).injective (Subtype.ext hij)
  have near : ∀ x i (V : Set ℂ), V ∈ 𝓝 (a x i) → ∀ᶠ t in 𝓝 x, ∃ j, a t j ∈ V := by
    intro x i V hv
    have cc : ∀ k, Continuous fun t => (fiberPoly f (q t)).coeff k := by
      intro k
      simp only [fiberPoly, coeff_map]
      exact (f.coeff k).continuous.comp hq
    filter_upwards [nearby (fun t => fiberPoly f (q t)) (fun t => (h t).1) (fun t => (h t).2.1) cc
      x (a x i) (e x i).property V hv] with t ht
    obtain ⟨w, hw, hz⟩ := ht
    obtain ⟨j,hj⟩ := (e t).surjective ⟨w,hz⟩
    exact ⟨j, (show a t j = w from congrArg Subtype.val hj).symm ▸ hw⟩
  obtain ⟨b, hb⟩ := track a ha near
  let r := fun t i => a t (b t i)
  have hr : ∀ t, Function.Injective (r t) ∧
      ∀ z, (fiberPoly f (q t)).eval z = 0 ↔ ∃ i, r t i = z := by
    intro t
    refine ⟨(ha t).comp (b t).injective, fun z => ⟨fun hz => ?_, ?_⟩⟩
    · obtain ⟨i, hi⟩ := ((b t).trans (e t)).surjective ⟨z,hz⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    · rintro ⟨i,rfl⟩
      exact (e t (b t i)).property
  exact ⟨r,hb,hr⟩

/-- 紧 Hausdorff 空间之间双向唯一配对的闭关系是同胚的图像。 -/
private theorem matchClosed {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [T2Space A] [T2Space B]
    (R : A → B → Prop) (hc : IsClosed {p : A × B | R p.1 p.2})
    (h₁ : ∀ a, ∃! b, R a b) (h₂ : ∀ b, ∃! a, R a b) :
    Nonempty (A ≃ₜ B) := by
  let G := {p : A × B // R p.1 p.2}
  have : CompactSpace G := isCompact_iff_compactSpace.mp hc.isCompact
  let l := fun p : G => p.val.1
  let r := fun p : G => p.val.2
  have hl : Function.Bijective l := by
    constructor
    · rintro ⟨⟨a,b⟩,h⟩ ⟨⟨a',b'⟩,h'⟩ he
      change a = a' at he
      subst a'
      exact Subtype.ext (Prod.ext rfl ((h₁ a).unique h h'))
    · intro a
      obtain ⟨b,hb,_⟩ := h₁ a
      exact ⟨⟨(a,b),hb⟩, rfl⟩
  have hr : Function.Bijective r := by
    constructor
    · rintro ⟨⟨a,b⟩,h⟩ ⟨⟨a',b'⟩,h'⟩ he
      change b = b' at he
      subst b'
      exact Subtype.ext (Prod.ext ((h₂ b).unique h h') rfl)
    · intro b
      obtain ⟨a,ha,_⟩ := h₂ b
      exact ⟨⟨(a,b),ha⟩, rfl⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective l hl)
    continuous_subtype_val.fst
  let d := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective r hr)
    continuous_subtype_val.snd
  exact ⟨e.symm.trans d⟩

private theorem closeBraids {f g : Polynomial (Polynomial ℂ)} {q : I → ℂ}
    (hq : Continuous q) (hg : Regular g q n)
    (r : I → Fin n → ℂ) (hc : ∀ i, Continuous fun t => r t i)
    (hr : ∀ t, Function.Injective (r t) ∧
      ∀ z, (fiberPoly f (q t)).eval z = 0 ↔ ∃ i, r t i = z)
    (ε : ℝ) (sep : ∀ t i j, i ≠ j → ε + ε < dist (r t i) (r t j))
    (near : ∀ t i, ∃ z, (fiberPoly g (q t)).eval z = 0 ∧ dist (r t i) z < ε) :
    Nonempty (Braid f q ≃ₜ Braid g q) := by
  obtain ⟨w,hwc,hw⟩ := strands hq hg
  have : CompactSpace (Braid f q) := compactBraid hq r hc hr
  have : CompactSpace (Braid g q) := compactBraid hq w hwc hw
  have hm : ∀ t i, ∃ j, dist (r t i) (w t j) < ε := by
    intro t i
    obtain ⟨z,hz,h⟩ := near t i
    obtain ⟨j,rfl⟩ := ((hw t).2 _).mp hz
    exact ⟨j,h⟩
  choose m h using hm
  have uniq : ∀ t i j, dist (r t i) (w t (m t j)) ≤ ε → i = j := by
    intro t i j hij
    by_contra hne
    apply (sep t i j hne).not_ge
    exact (dist_triangle_right _ _ (w t (m t j))).trans (add_le_add hij (h t j).le)
  have onto : ∀ t, Function.Surjective (m t) := by
    intro t
    apply Finite.injective_iff_surjective.mp
    intro i j hij
    apply uniq t i j
    rw [← hij]
    exact (h t i).le
  let R := fun (a : Braid f q) (b : Braid g q) =>
    a.val.1 = b.val.1 ∧ dist a.val.2 b.val.2 ≤ ε
  refine matchClosed R ?_ ?_ ?_
  · have a : Continuous fun x : Braid f q × Braid g q => x.1.val :=
      continuous_subtype_val.comp continuous_fst
    have b : Continuous fun x : Braid f q × Braid g q => x.2.val :=
      continuous_subtype_val.comp continuous_snd
    exact (isClosed_eq a.fst b.fst).inter (isClosed_le (a.snd.dist b.snd) continuous_const)
  · rintro ⟨⟨x,z⟩,⟨t,ht⟩,hz⟩
    change q t = x at ht
    subst x
    obtain ⟨i,hi⟩ := ((hr t).2 z).mp hz
    subst z
    refine ⟨⟨(q t,w t (m t i)), ⟨t,rfl⟩, ((hw t).2 _).mpr ⟨_,rfl⟩⟩,
      ⟨rfl,(h t i).le⟩, ?_⟩
    rintro ⟨⟨x,z⟩,_,hz⟩ ⟨hx,hd⟩
    change q t = x at hx
    subst x
    obtain ⟨k,hk⟩ := ((hw t).2 z).mp hz
    obtain ⟨j,rfl⟩ := onto t k
    subst z
    have he := uniq t i j hd
    subst j
    rfl
  · rintro ⟨⟨x,z⟩,⟨t,ht⟩,hz⟩
    change q t = x at ht
    subst x
    obtain ⟨k,hk⟩ := ((hw t).2 z).mp hz
    obtain ⟨j,rfl⟩ := onto t k
    subst z
    refine ⟨⟨(q t,r t j), ⟨t,rfl⟩, ((hr t).2 _).mpr ⟨_,rfl⟩⟩,
      ⟨rfl,(h t j).le⟩, ?_⟩
    rintro ⟨⟨x,z⟩,_,hz⟩ ⟨hx,hd⟩
    change x = q t at hx
    subst x
    obtain ⟨i,hi⟩ := ((hr t).2 z).mp hz
    subst z
    have he := uniq t i j hd
    subst i
    rfl

private theorem separated (r : I → Fin n → ℂ) (hc : ∀ i, Continuous fun t => r t i)
    (hi : ∀ t, Function.Injective (r t)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t i j, i ≠ j → ε + ε < dist (r t i) (r t j) := by
  have h : ∀ᶠ ε : ℝ in 𝓝 0, ∀ t ∈ (univ : Set I), ∀ i j,
      i ≠ j → ε + ε < dist (r t i) (r t j) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ =>
      eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have hcont : Continuous fun p : ℝ × I => dist (r p.2 i) (r p.2 j) :=
      ((hc i).comp continuous_snd).dist ((hc j).comp continuous_snd)
    have hh : ∀ᶠ p : ℝ × I in 𝓝 (0,t), p.1 + p.1 < dist (r p.2 i) (r p.2 j) :=
      (isOpen_lt (continuous_fst.add continuous_fst) hcont).mem_nhds
        (by simpa using dist_pos.mpr ((hi t).ne hij))
    exact hh.mono fun _ hp _ => hp
  obtain ⟨ε, hε, hε'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))
    (a := 0)).and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨ε,hε,fun t => hε' t (mem_univ t)⟩

private theorem stable {q : I → ℂ} (hq : Continuous q)
    (F : I → Polynomial (Polynomial ℂ))
    (cc : ∀ k : ℕ, Continuous fun x : I × I => ((F x.1).coeff k).eval (q x.2))
    (h : ∀ u, Regular (F u) q n) (u : I) :
    ∀ᶠ v in 𝓝 u, Nonempty (Braid (F u) q ≃ₜ Braid (F v) q) := by
  obtain ⟨r,hc,hr⟩ := strands hq (h u)
  obtain ⟨ε,hε,sep⟩ := separated r hc (fun t => (hr t).1)
  let p := fun x : I × I => fiberPoly (F x.1) (q x.2)
  have c : ∀ k, Continuous fun x => (p x).coeff k := by
    intro k
    simp only [p, fiberPoly, coeff_map]
    exact cc k
  have he : ∀ᶠ v in 𝓝 u, ∀ t ∈ (univ : Set I), ∀ i,
      ∃ z, (p (v,t)).eval z = 0 ∧ dist (r t i) z < ε := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ =>
      eventually_all.mpr fun i => ?_
    have hhalf := half_pos hε
    have hz : (p (u,t)).eval (r t i) = 0 := ((hr t).2 _).mpr ⟨i,rfl⟩
    have hnear := nearby p (fun x => (h x.1 x.2).1) (fun x => (h x.1 x.2).2.1)
      c (u,t) (r t i) hz _ (Metric.ball_mem_nhds _ hhalf)
    have hvar : ∀ᶠ x : I × I in 𝓝 (u,t), dist (r x.2 i) (r t i) < ε / 2 :=
      ((hc i).comp continuous_snd).continuousAt (Metric.ball_mem_nhds _ hhalf)
    filter_upwards [hnear,hvar] with x hx hd
    obtain ⟨z,hz',heq⟩ := hx
    refine ⟨z,heq, (dist_triangle_right _ _ (r t i)).trans_lt ?_⟩
    exact (add_lt_add hd (Metric.mem_ball.mp hz')).trans_eq (add_halves ε)
  exact he.mono fun v hv =>
    closeBraids hq (h v) r hc hr ε sep (fun t => hv t (mem_univ t))

private theorem powerEstimate {R : ℝ} (hR : 1 ≤ R) {x y : ℂ} (hx : ‖x‖ ≤ R)
    (hy : ‖y‖ ≤ R) (k : ℕ) :
    ‖x ^ k - y ^ k‖ ≤ ((k : ℝ) * R ^ k) * dist x y := by
  have h0 : 0 ≤ R := zero_le_one.trans hR
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, show x ^ k * x - y ^ k * y =
      (x ^ k - y ^ k) * x + y ^ k * (x - y) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_pow, show ‖x - y‖ = dist x y by rw [dist_eq_norm]]
    have hpow : ‖y‖ ^ k ≤ R ^ (k+1) :=
      (pow_le_pow_left₀ (norm_nonneg _) hy k).trans (pow_le_pow_right₀ hR k.le_succ)
    refine (add_le_add (mul_le_mul ih hx (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right hpow (dist_nonneg (x := x) (y := y)))).trans_eq ?_
    rw [Nat.cast_succ, pow_succ]
    ring

private theorem coeffEstimate (p : Polynomial ℂ) {R : ℝ} (hR : 1 ≤ R)
    {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖p.eval x - p.eval y‖ ≤ coeffBound p R * dist x y := by
  simp only [eval_eq_sum, Polynomial.sum_def, ← Finset.sum_sub_distrib, coeffBound,
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_sub, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (powerEstimate hR hx hy k) (norm_nonneg _)

private theorem timeEstimate (f : Polynomial (Polynomial ℂ)) {R M : ℝ} (hR : 1 ≤ R)
    {x y z : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ M) :
    ‖(fiberPoly f x).eval z - (fiberPoly f y).eval z‖ ≤ timeBound f R M * dist x y := by
  have h0 : 0 ≤ R := zero_le_one.trans hR
  simp only [fiberPoly, eval_map, eval₂_eq_sum, Polynomial.sum_def, ← Finset.sum_sub_distrib,
    timeBound, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, norm_mul, norm_pow, mul_right_comm]
  exact mul_le_mul (coeffEstimate (f.coeff i) hR hx hy)
    (pow_le_pow_left₀ (norm_nonneg _) hz i) (by positivity)
    (by unfold coeffBound; positivity)

private theorem certified {f : Polynomial (Polynomial ℂ)} {q : I → ℂ}
    (hq : Continuous q) (h : Regular f q f.natDegree)
    (r : I → Fin f.natDegree → ℂ) (hc : ∀ i, Continuous fun t => r t i)
    (hr : ∀ t, Function.Injective (r t) ∧
      ∀ z, (fiberPoly f (q t)).eval z = 0 ↔ ∃ i, r t i = z)
    (R L : ℝ) (hR : 1 ≤ R) (hL : 0 ≤ L) (hb : ∀ s, ‖q s‖ ≤ R)
    (hl : ∀ s t, dist (q s) (q t) ≤ L * dist s t) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → StepOK f q R L s t) ∧
    (∀ s t, StepOK f q R L s t →
      ∀ i j, i ≠ j → dist (r s i) (r t i) < dist (r s i) (r t j)) := by
  constructor
  · obtain ⟨ε,hε,sep⟩ := separated r hc (fun t => (hr t).1)
    have hlead : Continuous fun s => (fiberPoly f (q s)).leadingCoeff := by
      simp_rw [← coeff_natDegree, show ∀ s, (fiberPoly f (q s)).natDegree = f.natDegree from
        fun s => (h s).2.1]
      simp only [fiberPoly, coeff_map]
      exact (f.coeff f.natDegree).continuous.comp hq
    let W := {p : I × I | ∀ i,
      timeBound f R (‖r p.1 i‖ + ε) * (L * dist p.1 p.2) <
        ‖(fiberPoly f (q p.1)).leadingCoeff‖ * ε ^ f.natDegree}
    have ho : IsOpen W := by
      simp only [W, ofPred_forall]
      refine isOpen_iInter_of_finite fun i => ?_
      have c : Continuous fun x : I × I => timeBound f R (‖r x.1 i‖ + ε) := by
        unfold timeBound
        exact continuous_finsetSum _ fun k _ =>
          continuous_const.mul ((((hc i).comp continuous_fst).norm.add continuous_const).pow _)
      exact isOpen_lt (c.mul (continuous_const.mul (continuous_fst.dist continuous_snd)))
        ((hlead.comp continuous_fst).norm.mul continuous_const)
    have hd : IsCompact (range fun t : I => (t,t)) :=
      isCompact_range (continuous_id.prodMk continuous_id)
    have sub : (range fun t : I => (t,t)) ⊆ W := by
      rintro _ ⟨t,rfl⟩ i
      simp only [dist_self, mul_zero]
      exact mul_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr (h t).1)) (pow_pos hε _)
    obtain ⟨δ,hδ,hh⟩ := hd.exists_thickening_subset_open ho sub
    refine ⟨δ,hδ,fun s t hst => ⟨ε,hε,fun z hz => ?_⟩⟩
    obtain ⟨i,rfl⟩ := ((hr s).2 _).mp hz
    constructor
    · intro w hw hne
      obtain ⟨j,rfl⟩ := ((hr s).2 _).mp hw
      exact sep s i j (fun e => hne (congrArg (r s) e))
    · exact hh (a := (s,t)) (Metric.mem_thickening_iff.mpr
        ⟨(t,t), ⟨t,rfl⟩, by simpa [Prod.dist_eq] using max_lt hst hδ⟩) i
  · rintro s t ⟨ε,hε,test⟩
    have root : ∀ x i, (fiberPoly f (q x)).eval (r x i) = 0 :=
      fun x i => ((hr x).2 _).mpr ⟨i,rfl⟩
    have stay : ∀ i, dist (r s i) (r t i) < ε := by
      intro i
      by_contra! hfar
      have cont : Continuous fun u => dist (r s i) (r u i) := continuous_const.dist (hc i)
      obtain ⟨u,hu,he⟩ := intermediate_value_uIcc (a := s) (b := t) cont.continuousOn
        (Icc_subset_uIcc (show ε ∈ Icc (dist (r s i) (r s i)) (dist (r s i) (r t i))
          from ⟨by simpa using hε.le,hfar⟩))
      change dist (r s i) (r u i) = ε at he
      obtain ⟨sep,small⟩ := test _ (root s i)
      have low := lowerBound _ (h s).2.1 (r u i) hε
      have hlow : ‖(fiberPoly f (q s)).leadingCoeff‖ * ε ^ f.natDegree ≤
          ‖(fiberPoly f (q s)).eval (r u i)‖ := by
        apply low
        intro w hw
        rw [← dist_eq_norm]
        by_cases heq : r s i = w
        · rw [← heq,dist_comm,he]
        have ha := sep w ((mem_roots (h s).1).mp hw) heq
        have ht := dist_triangle (r s i) (r u i) w
        linarith
      have hm : ‖r u i‖ ≤ ‖r s i‖ + ε := by
        rw [← he, dist_comm, dist_eq_norm]
        linarith [norm_sub_norm_le (r u i) (r s i)]
      have hh := timeEstimate f hR (hb s) (hb u) hm
      rw [root u i, sub_zero] at hh
      have hdist : dist s u ≤ dist s t := by
        apply Real.dist_left_le_of_mem_uIcc (x := (s : ℝ)) (y := (u : ℝ)) (z := (t : ℝ))
        exact hu
      refine small.not_ge (hlow.trans (hh.trans (mul_le_mul_of_nonneg_left
        ((hl s u).trans (mul_le_mul_of_nonneg_left hdist hL)) ?_)))
      have h0 : 0 ≤ R := zero_le_one.trans hR
      unfold timeBound coeffBound
      positivity
    intro i j hij
    have hs := (test _ (root s i)).1 _ (root s j) ((hr s).1.ne hij)
    have ht := dist_triangle_right (r s i) (r s j) (r t j)
    linarith [stay i, stay j]

end RootTracking

open RootTracking

theorem OMA.solution : type_of% @OMA.S_mo_100776_c2.main := by
  intro f q hq h01 hs h
  refine ⟨?_, ?_⟩
  · obtain ⟨r,hb,hr⟩ := strands hq h
    have matchEnd : ∀ i, ∃ j, r 1 i = r 0 j := by
      intro i
      have hz := ((hr 1).2 (r 1 i)).mpr ⟨i,rfl⟩
      rw [← h01] at hz
      obtain ⟨j,hj⟩ := ((hr 0).2 _).mp hz
      exact ⟨j,hj.symm⟩
    choose m hm using matchEnd
    have hinj : Function.Injective m := by
      intro i j hij
      apply (hr 1).1
      rw [hm, hm, hij]
    let p := Equiv.ofBijective m ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    exact ⟨r, p, hb, hr, hm, fine r hb (fun t => (hr t).1),
      certified hq h r hb hr, braidCount f q hq h01 hs r hb hr p hm⟩
  · intro F h0 cc reg
    let S := {u : I | Nonempty (Braid f q ≃ₜ Braid (F u) q)}
    have ho : IsOpen S := by
      refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
      obtain ⟨e⟩ := hu
      filter_upwards [stable hq F cc reg u] with v hv
      obtain ⟨d⟩ := hv
      exact ⟨e.trans d⟩
    have hc : IsOpen Sᶜ := by
      refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
      filter_upwards [stable hq F cc reg u] with v hv
      obtain ⟨d⟩ := hv
      rintro ⟨e⟩
      exact hu ⟨e.trans d.symm⟩
    have hS : IsClopen S := ⟨isOpen_compl_iff.mp hc,ho⟩
    have hmem : (0 : I) ∈ S := by
      change Nonempty (Braid f q ≃ₜ Braid (F 0) q)
      rw [h0]
      exact ⟨Homeomorph.refl _⟩
    change (1 : I) ∈ S
    rw [hS.eq_univ ⟨0,hmem⟩]
    exact mem_univ _
