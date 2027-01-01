import OMAReductions.R_ramsey_vertex_deletion_ratio_log_bound_R1

/-!
A component reduction of the splitting test in R1
=================================================

Work in the red disjoint sum. After packing whole blue components we lose
at most the order of the target across both sides together. For any missing
component C the largest red-C-free sets on the two sides have total order
less than r(C). Orient the sum by the smaller of these two capacities.
On that side every k-set contains a red C, where 2k ≤ r(C)+1.

Write D for the rest of the target. A vertex of red degree at least k+|D|
has no red D among its neighbours. Restricting to half the first host now
either gives the degree bound or removes C entirely from the forbidden
cone on that side. In the latter case an old neighbourhood also supplies
an off-diagonal Ramsey witness. Only one connected component has to be
embedded, even when the original target is disconnected.

Theorem twoStars gives an unconditional bound for a pair of red stars.
If a connected graph Z contains every component separately, the sum of
the two degrees need only reach r(Z) + 3 times the number of vertices
outside a largest component. Theorem transfer shows why the high-degree
branch of the reduction requires incomparable connected graphs.

The last theorem proves sufficiency. The converse is proved separately.
-/

namespace OMA.R_ramsey_vertex_deletion_ratio_log_bound_R1_H2_R1

open Finset SimpleGraph
open OMA.S_ramsey_vertex_deletion_ratio_log_bound
open OMA.R_ramsey_vertex_deletion_ratio_log_bound_R1.ZRam

variable {V W U X Y : Type}

theorem blueMap {P : SimpleGraph W} {Q : SimpleGraph U} (e : P ↪g Q) :
    ∃ f : Pᶜ.Copy Qᶜ, ∀ x, f x = e x := by
  refine ⟨⟨⟨e, ?_⟩, e.injective⟩, fun _ => rfl⟩
  intro x y h
  exact (Q.compl_adj _ _).mpr ⟨e.injective.ne h.ne,
    fun h' => ((P.compl_adj _ _).mp h).2 (e.map_rel_iff.mp h')⟩

theorem blueMono {C : SimpleGraph V} {P : SimpleGraph W} {Q : SimpleGraph U}
    (e : P ↪g Q) (h : C ⊑ Pᶜ) : C ⊑ Qᶜ :=
  h.trans ⟨(blueMap e).choose⟩

theorem splitSum {J : SimpleGraph V} {P : SimpleGraph W} {Q : SimpleGraph U}
    (h : J ⊑ (P ⊕g Q)ᶜ) :
    ∃ s : Set V, J.induce s ⊑ Pᶜ ∧ J.induce sᶜ ⊑ Qᶜ := by
  let e := h.some
  let s := {x | (e x).isLeft = true}
  let f : s → W := fun x => (e x).getLeft x.property
  let g : ↥sᶜ → U := fun x => (e x).getRight
    (Sum.isLeft_eq_false.mp (Bool.eq_false_iff.mpr x.property))
  have hf : ∀ x : s, Sum.inl (f x) = e x := fun _ => Sum.inl_getLeft _ _
  have hg : ∀ x : ↥sᶜ, Sum.inr (g x) = e x := fun _ => Sum.inr_getRight _ _
  have fi : Function.Injective f := fun x y he => Subtype.ext (e.injective
    ((hf x).symm.trans ((congrArg Sum.inl he).trans (hf y))))
  have gi : Function.Injective g := fun x y he => Subtype.ext (e.injective
    ((hg x).symm.trans ((congrArg Sum.inr he).trans (hg y))))
  refine ⟨s, ⟨⟨⟨f, ?_⟩, fi⟩⟩, ⟨⟨⟨g, ?_⟩, gi⟩⟩⟩
  · intro x y a
    refine (P.compl_adj _ _).mpr ⟨fi.ne a.ne, ?_⟩
    have b := (((P ⊕g Q).compl_adj _ _).mp (e.toHom.map_adj
      (show J.Adj x.val y.val from a))).2
    change ¬(P ⊕g Q).Adj (e x) (e y) at b
    rw [← hf x, ← hf y] at b
    exact b
  · intro x y a
    refine (Q.compl_adj _ _).mpr ⟨gi.ne a.ne, ?_⟩
    have b := (((P ⊕g Q).compl_adj _ _).mp (e.toHom.map_adj
      (show J.Adj x.val y.val from a))).2
    change ¬(P ⊕g Q).Adj (e x) (e y) at b
    rw [← hg x, ← hg y] at b
    exact b

theorem combineSplit {J : SimpleGraph V} {P : SimpleGraph W} {Q : SimpleGraph U}
    {s : Set V} (a : J.induce s ⊑ Pᶜ) (b : J.induce sᶜ ⊑ Qᶜ) :
    J ⊑ (P ⊕g Q)ᶜ := by
  classical
  let e := a.some
  let f := b.some
  let g : V → W ⊕ U := fun x =>
    if hx : x ∈ s then Sum.inl (e ⟨x,hx⟩) else Sum.inr (f ⟨x,hx⟩)
  have gi : Function.Injective g := by
    intro x y he
    unfold g at he
    split at he <;> split at he
    · exact congrArg Subtype.val (e.injective (Sum.inl.inj he))
    · contradiction
    · contradiction
    · exact congrArg Subtype.val (f.injective (Sum.inr.inj he))
  refine ⟨⟨⟨g, ?_⟩,gi⟩⟩
  intro x y h
  refine ((P ⊕g Q).compl_adj _ _).mpr ⟨gi.ne h.ne, ?_⟩
  unfold g
  split <;> split
  · exact ((P.compl_adj _ _).mp (e.toHom.map_adj
      (show (J.induce s).Adj ⟨x,by assumption⟩ ⟨y,by assumption⟩ from h))).2
  · simp [sum_adj]
  · simp [sum_adj]
  · exact ((Q.compl_adj _ _).mp (f.toHom.map_adj
      (show (J.induce sᶜ).Adj ⟨x,by exact (by assumption : x ∉ s)⟩
        ⟨y,by exact (by assumption : y ∉ s)⟩ from h))).2

theorem oneSide {C : SimpleGraph V} {P : SimpleGraph W} {Q : SimpleGraph U}
    (hc : C.Connected) (h : C ⊑ P ⊕g Q) : C ⊑ P ∨ C ⊑ Q := by
  let e := h.some
  have same : ∀ x y, C.Adj x y → (e x).isLeft = (e y).isLeft := by
    intro x y hxy
    have ha : (P ⊕g Q).Adj (e x) (e y) := e.toHom.map_adj hxy
    revert ha
    cases e x <;> cases e y <;> simp [sum_adj]
  obtain ⟨x⟩ := hc.nonempty
  have fixedSide (y : V) : (e y).isLeft = (e x).isLeft := by
    have hr := (reachable_iff_reflTransGen x y).mp (hc.preconnected x y)
    induction hr with
    | refl => rfl
    | tail _ ha ih => exact (same _ _ ha).symm.trans ih
  cases hx : (e x).isLeft
  · let f : V → U := fun y => (e y).getRight
      (Sum.isLeft_eq_false.mp ((fixedSide y).trans hx))
    have hf : ∀ y, Sum.inr (f y) = e y := fun _ => Sum.inr_getRight _ _
    refine Or.inr ⟨⟨⟨f, ?_⟩, fun i j he => e.injective
      ((hf i).symm.trans ((congrArg Sum.inr he).trans (hf j)))⟩⟩
    intro i j hij
    change (P ⊕g Q).Adj (.inr (f i)) (.inr (f j))
    rw [hf, hf]
    exact e.toHom.map_adj hij
  · let f : V → W := fun y => (e y).getLeft ((fixedSide y).trans hx)
    have hf : ∀ y, Sum.inl (f y) = e y := fun _ => Sum.inl_getLeft _ _
    refine Or.inl ⟨⟨⟨f, ?_⟩, fun i j he => e.injective
      ((hf i).symm.trans ((congrArg Sum.inl he).trans (hf j)))⟩⟩
    intro i j hij
    change (P ⊕g Q).Adj (.inl (f i)) (.inl (f j))
    rw [hf, hf]
    exact e.toHom.map_adj hij

/-- The two images are disjoint. No crossing edges need to be checked because
the first domain is a whole component. The second domain may overlap it. -/
theorem patchComponent {J : SimpleGraph V} (c : J.ConnectedComponent)
    {P : SimpleGraph W} {s : Set V} (e : c.toSimpleGraph.Copy P)
    (f : (J.induce s).Copy P) (hd : ∀ i j, e i ≠ f j)
    {t : Set V} (ht : ∀ x ∈ t, x ∉ c.supp → x ∈ s) :
    ∃ g : (J.induce t).Copy P, ∀ x, (∃ i, g x = e i) ∨ ∃ j, g x = f j := by
  classical
  let g : t → W := fun x => if h : x.val ∈ c.supp then e ⟨x,h⟩
    else f ⟨x,ht _ x.property h⟩
  have gi : Function.Injective g := by
    intro x y h
    unfold g at h
    split at h <;> split at h
    · exact Subtype.ext (congrArg (fun i : ↥c => i.val) (e.injective h))
    · exact (hd _ _ h).elim
    · exact (hd _ _ h.symm).elim
    · exact Subtype.ext (congrArg (fun i : s => i.val) (f.injective h))
  have ge : ∀ x y, (J.induce t).Adj x y → P.Adj (g x) (g y) := by
    intro x y h
    have ha := c.mem_supp_congr_adj (show J.Adj x.val y.val from h)
    unfold g
    split <;> split
    · exact e.toHom.map_adj (show c.toSimpleGraph.Adj ⟨x,by assumption⟩
        ⟨y,by assumption⟩ from h)
    · exact False.elim (by tauto)
    · exact False.elim (by tauto)
    · exact f.toHom.map_adj (show (J.induce s).Adj
        ⟨x,ht _ x.property (by assumption)⟩ ⟨y,ht _ y.property (by assumption)⟩ from h)
  refine ⟨⟨⟨g,fun h => ge _ _ h⟩,gi⟩,?_⟩
  intro x
  change (∃ i, g x = e i) ∨ ∃ j, g x = f j
  unfold g
  split
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr ⟨_,rfl⟩

theorem fromUniv {J : SimpleGraph V} {P : SimpleGraph W}
    (f : (J.induce Set.univ).Copy P) : ∃ g : J.Copy P, ∀ i, ∃ j, g i = f j :=
  ⟨⟨⟨fun i => f ⟨i,trivial⟩,fun {x y} h => f.toHom.map_adj
    (show (J.induce Set.univ).Adj ⟨x,trivial⟩ ⟨y,trivial⟩ from h)⟩,
    fun _ _ he => congrArg Subtype.val (f.injective he)⟩, fun _ => ⟨_,rfl⟩⟩

/-- Maximum partial packing. Even if the maximum domain cuts through a
component, one can discard that portion and replace it by the whole component. -/
theorem pack [Fintype V] {J : SimpleGraph V} {B : SimpleGraph W} (h : ¬ J ⊑ B) :
    ∃ (c : J.ConnectedComponent) (T : Finset W), T.card < Fintype.card V ∧
      ∀ e : c.toSimpleGraph.Copy B, ¬ ∀ i, e i ∉ T := by
  classical
  let K := univ.filter (fun s : Finset V => J.induce (s : Set V) ⊑ B)
  have hz : ∅ ∈ K := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [coe_empty]
    exact IsContained.of_isEmpty
  obtain ⟨s,hs,hm⟩ := exists_max_image K Finset.card ⟨_,hz⟩
  obtain ⟨f⟩ := (mem_filter.mp hs).2
  have hn : s ≠ univ := by
    intro he
    rw [he,coe_univ] at f
    exact h ⟨(fromUniv f).choose⟩
  obtain ⟨x,hx⟩ : ∃ x, x ∉ s := by
    by_contra! hh
    exact hn (eq_univ_iff_forall.mpr hh)
  let c := J.connectedComponentMk x
  let T := univ.map f.toEmbedding
  have ht : T.card < Fintype.card V := by
    unfold T
    rw [card_map, card_univ]
    change Fintype.card ↥s < Fintype.card V
    rw [Fintype.card_coe]
    exact card_lt_univ_of_notMem hx
  refine ⟨c,T,ht,?_⟩
  intro e he
  have hd : ∀ i j, e i ≠ f j := by
    intro i j hij
    exact he i (mem_map.mpr ⟨j,mem_univ _,hij.symm⟩)
  obtain ⟨g,_⟩ := patchComponent c e f hd (t := (↑(insert x s) : Set V)) (by
    intro y hy hcy
    rcases mem_insert.mp hy with rfl|hys
    · exact (hcy rfl).elim
    · exact hys)
  have hu := hm (insert x s) (mem_filter.mpr ⟨mem_univ _,⟨g⟩⟩)
  rw [card_insert_of_notMem hx] at hu
  omega

theorem trimSum [Fintype V] [Fintype W] [Fintype U] {J : SimpleGraph V}
    {P : SimpleGraph W} {Q : SimpleGraph U} (h : ¬ J ⊑ (P ⊕g Q)ᶜ) :
    ∃ (c : J.ConnectedComponent) (A : Finset W) (B : Finset U),
      Fintype.card W + Fintype.card U < A.card + B.card + Fintype.card V ∧
      ¬ c.toSimpleGraph ⊑ (P.induce (↑A : Set W) ⊕g Q.induce (↑B : Set U))ᶜ := by
  classical
  obtain ⟨c,T,ht,hf⟩ := pack h
  let A := T.toLeftᶜ
  let B := T.toRightᶜ
  refine ⟨c,A,B,?_,?_⟩
  · unfold A B
    rw [card_compl, card_compl]
    have := card_toLeft_add_card_toRight (u := T)
    omega
  rintro ⟨e⟩
  let j : (P.induce (↑A : Set W) ⊕g Q.induce (↑B : Set U)) ↪g (P ⊕g Q) :=
    (Embedding.induce _).sum (Embedding.induce _)
  obtain ⟨f,hj⟩ := blueMap j
  apply hf (f.comp e)
  intro i
  change f (e i) ∉ T
  rw [hj]
  cases e i with
  | inl a => exact fun ha => mem_compl.mp a.property (mem_toLeft.mpr ha)
  | inr b => exact fun hb => mem_compl.mp b.property (mem_toRight.mpr hb)

theorem capacity [Fintype W] {C : SimpleGraph V} (hc : C.Connected) (P : SimpleGraph W) :
    ∃ A : Finset W, (¬ C ⊑ P.induce (↑A : Set W)) ∧
      ∀ B : Finset W, A.card < B.card → C ⊑ P.induce (↑B : Set W) := by
  classical
  let K := univ.filter (fun a : Finset W => ¬ C ⊑ P.induce (↑a : Set W))
  have hz : ∅ ∈ K := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro ⟨f⟩
    obtain ⟨x⟩ := hc.nonempty
    exact notMem_empty _ (f x).property
  obtain ⟨A,ha,hm⟩ := exists_max_image K Finset.card ⟨_,hz⟩
  refine ⟨A,(mem_filter.mp ha).2,?_⟩
  intro B hb
  by_contra hn
  exact hb.not_ge (hm B (mem_filter.mpr ⟨mem_univ _,hn⟩))

/-- A capacity inequality at the Ramsey scale of the individual component. -/
theorem capacities [Fintype V] {C : SimpleGraph V} (hc : C.Connected)
    {P : SimpleGraph W} {Q : SimpleGraph U} (h : ¬ C ⊑ (P ⊕g Q)ᶜ)
    {A : Finset W} {B : Finset U}
    (ha : ¬ C ⊑ P.induce (↑A : Set W)) (hb : ¬ C ⊑ Q.induce (↑B : Set U)) :
    A.card + B.card < ramseyNumber C := by
  classical
  by_contra! he
  let R := P.induce (↑A : Set W) ⊕g Q.induce (↑B : Set U)
  have hs : ramseyNumber C ≤ Fintype.card (↥A ⊕ ↥B) := by
    rwa [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
  rcases on_host C R hs with hr|hr
  · exact (oneSide hc hr).elim ha hb
  exact h (blueMono ((Embedding.induce _).sum (Embedding.induce _)) hr)

theorem inheritRed {C : SimpleGraph V} {P : SimpleGraph W} {k : ℕ}
    (h : ∀ A : Finset W, k ≤ A.card → C ⊑ P.induce (↑A : Set W)) (S : Finset W) :
    ∀ A : Finset ↥S, k ≤ A.card →
      C ⊑ (P.induce (↑S : Set W)).induce (↑A : Set ↥S) := by
  classical
  intro A ha
  let e := Function.Embedding.subtype (· ∈ S)
  let T := A.map e
  obtain ⟨f⟩ := h T (by rwa [show T = A.map e from rfl, card_map])
  have aux : ∀ v, ∃ a : ↥A, a.val.val = (f v).val := by
    intro v
    obtain ⟨a,ha',he⟩ := mem_map.mp (f v).property
    exact ⟨⟨a,ha'⟩,he⟩
  choose g hg using aux
  refine ⟨⟨⟨g,?_⟩,?_⟩⟩
  · intro x y hxy
    change P.Adj (g x).val.val (g y).val.val
    rw [hg, hg]
    exact f.toHom.map_adj hxy
  · intro x y he
    apply f.injective
    apply Subtype.ext
    change (f x).val = (f y).val
    change g x = g y at he
    rw [← hg,← hg,he]

theorem maximalComponent [Fintype V] {J : SimpleGraph V} (u : J.ConnectedComponent) :
    ∃ c : J.ConnectedComponent, u.toSimpleGraph ⊑ c.toSimpleGraph ∧
      ∀ d : J.ConnectedComponent, c.toSimpleGraph ⊑ d.toSimpleGraph →
        d.toSimpleGraph ⊑ c.toSimpleGraph := by
  classical
  let _ := Fintype.ofFinite J.ConnectedComponent
  let K := univ.filter (fun c : J.ConnectedComponent => u.toSimpleGraph ⊑ c.toSimpleGraph)
  let below := fun c : J.ConnectedComponent =>
    univ.filter (fun d : J.ConnectedComponent => d.toSimpleGraph ⊑ c.toSimpleGraph)
  have hu : u ∈ K := mem_filter.mpr ⟨mem_univ _,IsContained.rfl⟩
  obtain ⟨c,hc,hm⟩ := exists_max_image K (fun i => (below i).card) ⟨u,hu⟩
  have huc := (mem_filter.mp hc).2
  refine ⟨c,huc,?_⟩
  intro d hd
  have hsub : below c ⊆ below d := fun i hi =>
    mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hi).2).trans hd⟩
  have he := eq_of_subset_of_card_le hsub
    (hm d (mem_filter.mpr ⟨mem_univ _,huc.trans hd⟩))
  have hh : d ∈ below c := he.symm ▸ (show d ∈ below d from
    mem_filter.mpr ⟨mem_univ _,IsContained.rfl⟩)
  exact (mem_filter.mp hh).2

theorem withinComponent {J : SimpleGraph V} {H : SimpleGraph W}
    (hc : H.Connected) (h : H ⊑ J) : ∃ d : J.ConnectedComponent, H ⊑ d.toSimpleGraph := by
  obtain ⟨x⟩ := hc.nonempty
  let e := h.some
  let d := J.connectedComponentMk (e x)
  have he : ∀ y, e y ∈ d.supp :=
    fun y => ConnectedComponent.sound ((hc.preconnected y x).map e.toHom)
  refine ⟨d,⟨⟨⟨fun y => ⟨e y,he y⟩,fun a => e.toHom.map_adj a⟩,?_⟩⟩⟩
  intro i j hij
  exact e.injective (congrArg (fun a : ↥d => a.val) hij)

/-- A red neighbourhood with room left after paying for the other
components has to omit their entire union. -/
theorem excludeRest [Fintype V] {J : SimpleGraph V} (c : J.ConnectedComponent)
    {P : SimpleGraph W} {k : ℕ}
    (hr : ∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i))
    (hc : ∀ A : Finset W, k ≤ A.card → c.toSimpleGraph ⊑ P.induce (↑A : Set W))
    {A : Finset W} {z : W} (hz : ∀ x ∈ A, P.Adj z x)
    (ha : k + Nat.card ↥c.suppᶜ ≤ A.card) :
    ¬ J.induce c.suppᶜ ⊑ P.induce (↑A : Set W) := by
  classical
  rintro ⟨f⟩
  let D := univ.map f.toEmbedding
  have hd : D.card = Nat.card ↥c.suppᶜ := by
    unfold D
    rw [card_map,card_univ,Nat.card_eq_fintype_card]
  let I := Function.Embedding.subtype (· ∈ A)
  let B := A \ D.map I
  have hb : k ≤ B.card := by
    apply le_trans _ (le_card_sdiff _ _)
    rw [card_map,hd]
    omega
  obtain ⟨u⟩ := hc B hb
  let e := (Copy.induce P (↑B : Set W)).comp u
  let g := (Copy.induce P (↑A : Set W)).comp f
  have hne : ∀ i j, e i ≠ g j := by
    intro i j hij
    have hh : (f j).val ∈ D.map I :=
      mem_map.mpr ⟨f j,mem_map.mpr ⟨j,mem_univ _,rfl⟩,rfl⟩
    exact (mem_sdiff.mp (u i).property).2
      (show (u i).val ∈ D.map I from (show (u i).val = (f j).val from hij).symm ▸ hh)
  obtain ⟨p,hp⟩ := patchComponent c e g hne (t := Set.univ) (fun _ _ h => h)
  obtain ⟨q,hq⟩ := fromUniv p
  apply hr q z
  intro x
  obtain ⟨i,hi⟩ := hq x
  rw [hi]
  rcases hp i with ⟨j,hj⟩|⟨j,hj⟩
  · rw [hj]
    exact hz _ (mem_sdiff.mp (u j).property).1
  · rw [hj]
    exact hz _ (f j).property

theorem freeCover [Fintype V] [Fintype W] {J : SimpleGraph V} {Z : SimpleGraph X}
    (c : J.ConnectedComponent) (hz : ∀ v : J.ConnectedComponent, v.toSimpleGraph ⊑ Z)
    {P : SimpleGraph W} (hn : ¬ J ⊑ P) :
    ∃ A : Finset W, Fintype.card W ≤ A.card + Nat.card ↥c.suppᶜ ∧
      ¬ Z ⊑ P.induce (↑A : Set W) := by
  classical
  let D := J.induce c.suppᶜ
  rw [Nat.card_eq_fintype_card]
  by_cases hd : D ⊑ P
  · let f := hd.some
    let T := univ.map f.toEmbedding
    refine ⟨Tᶜ,?_,?_⟩
    · unfold T
      rw [card_compl,card_map,card_univ]
      omega
    intro h
    obtain ⟨e⟩ := (hz c).trans h
    have hne : ∀ i j, ((Copy.induce P (↑Tᶜ : Set W)).comp e) i ≠ f j := by
      intro i j he
      exact mem_compl.mp (e i).property (mem_map.mpr ⟨j,mem_univ _,he.symm⟩)
    obtain ⟨g,_⟩ := patchComponent c _ f hne (t := Set.univ) (fun _ _ h => h)
    exact hn ⟨(fromUniv g).choose⟩
  · obtain ⟨u,T,ht,hc⟩ := pack hd
    obtain ⟨v,hv⟩ := withinComponent u.connected_toSimpleGraph
      (show u.toSimpleGraph ⊑ J from ⟨(Copy.induce J c.suppᶜ).comp (Copy.induce _ u.supp)⟩)
    refine ⟨Tᶜ,by rw [card_compl]; omega,?_⟩
    intro h
    obtain ⟨f⟩ := hv.trans ((hz v).trans h)
    exact hc ((Copy.induce P _).comp f) (fun i => mem_compl.mp (f i).property)

/-- Three applications of packing. The first two trim the red hosts
independently. The third trims the blue sum. No size window is required. -/
theorem coverBound [Fintype V] [Fintype W] [Fintype U] [Fintype X]
    {J : SimpleGraph V} {Z : SimpleGraph X} (c : J.ConnectedComponent) (hc : Z.Connected)
    (hz : ∀ v : J.ConnectedComponent, v.toSimpleGraph ⊑ Z)
    {P : SimpleGraph W} {Q : SimpleGraph U} (hp : ¬ J ⊑ P) (hq : ¬ J ⊑ Q)
    (hs : ramseyNumber Z + 3*Nat.card ↥c.suppᶜ ≤ Fintype.card W + Fintype.card U) :
    J ⊑ (P ⊕g Q)ᶜ := by
  classical
  obtain ⟨A,htA,hA⟩ := freeCover c hz hp
  obtain ⟨B,htB,hB⟩ := freeCover c hz hq
  let R := P.induce (↑A : Set W) ⊕g Q.induce (↑B : Set U)
  have hred : ¬ Z ⊑ R := fun h => (oneSide hc h).elim hA hB
  apply blueMono (show R ↪g (P ⊕g Q) from (Embedding.induce _).sum (Embedding.induce _))
  by_contra h
  obtain ⟨T,ht,hT⟩ := freeCover c hz h
  have he : Fintype.card (↥A ⊕ ↥B) = A.card + B.card := by
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
  change Fintype.card (↥A ⊕ ↥B) ≤ T.card + Nat.card ↥c.suppᶜ at ht
  rw [he] at ht
  have hm : ramseyNumber Z ≤ Fintype.card ↥T := by rw [Fintype.card_coe]; omega
  rcases on_host Z (Rᶜ.induce (↑T : Set (↥A ⊕ ↥B))) hm with ha|ha
  · exact hT ha
  · exact blue_restrict (P := Rᶜ) (by rwa [compl_compl]) T ha

/-- In a pair of cone-free hosts, two red stars suffice as soon as their
degrees sum to r(Z) + 3|J−c|, for any connected Z containing each
individual component. In particular Z may be a greatest component. -/
theorem twoStars [Fintype V] [Fintype X] {J : SimpleGraph V} {Z : SimpleGraph X}
    (c : J.ConnectedComponent) (hc : Z.Connected) (hz : ∀ c : J.ConnectedComponent, c.toSimpleGraph ⊑ Z)
    {P : SimpleGraph W} {Q : SimpleGraph U}
    (hp : ∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i))
    (hq : ∀ e : J.Copy Q, ∀ z, ¬ ∀ i, Q.Adj z (e i))
    {x : W} {y : U} {A : Finset W} {B : Finset U}
    (hx : ∀ i ∈ A, P.Adj x i) (hy : ∀ i ∈ B, Q.Adj y i)
    (hs : ramseyNumber Z + 3*Nat.card ↥c.suppᶜ ≤ A.card + B.card) :
    ∃ s : Set V, J.induce s ⊑ Pᶜ ∧ J.induce sᶜ ⊑ Qᶜ := by
  classical
  have ha : ¬ J ⊑ P.induce (↑A : Set W) := fun e =>
    hp ((Copy.induce P _).comp e.some) x (fun i => hx _ (e.some i).property)
  have hb : ¬ J ⊑ Q.induce (↑B : Set U) := fun e =>
    hq ((Copy.induce Q _).comp e.some) y (fun i => hy _ (e.some i).property)
  have h := coverBound c hc hz ha hb (by
    change ramseyNumber Z + 3*Nat.card ↥c.suppᶜ ≤ Fintype.card ↥A + Fintype.card ↥B
    rwa [Fintype.card_coe,Fintype.card_coe])
  exact splitSum (blueMono ((Embedding.induce _).sum (Embedding.induce _)) h)

/-- A minimal obstruction forces a high degree in the host, without a
diagonal Ramsey assumption on that host. -/
theorem degreeCost [Fintype V] [Fintype W] [Nonempty W] {C : SimpleGraph V}
    {P : SimpleGraph W} (h : ¬ C ⊑ Pᶜ) {b d : ℕ} (hc : ramseyNumber C < 2^(162*b))
    (hd : ∀ z, ∀ A : Finset W, (∀ y ∈ A, P.Adj z y) → A.card ≤ d) :
    Fintype.card W < Fintype.card V + 324*b*d := by
  classical
  obtain ⟨s,hs,_,hm,he⟩ := critical_set h
  obtain ⟨x,hx,hdeg⟩ := induced_small C hc s hs
  obtain ⟨f,hf⟩ := hm (s.erase x) (card_lt_card (erase_ssubset hx))
  let N : V → Finset W := fun i => univ.filter (P.Adj (f i))
  let T := s.filter (C.Adj x)
  have hn : ∀ i ∈ T, (N i).card ≤ d :=
    fun i _ => hd (f i) _ (fun _ hy => (mem_filter.mp hy).2)
  have sub : univ ⊆ (s.erase x).image f ∪ T.biUnion N := by
    intro y _
    by_cases hy : y ∈ (s.erase x).image f
    · exact mem_union_left _ hy
    have hne : ∀ i ∈ s.erase x, y ≠ f i :=
      fun i hi eq => hy (mem_image.mpr ⟨i,hi,eq.symm⟩)
    obtain ⟨i,hi,ha,hb⟩ := he x hx f hf y hne
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,ha⟩,
      mem_filter.mpr ⟨mem_univ _,hb.symm⟩⟩)
  have h1 := card_le_card sub
  rw [card_univ] at h1
  have h2 := (card_image_le (s := s.erase x) (f := f)).trans_lt
    ((card_lt_card (erase_ssubset hx)).trans_le (card_le_univ s))
  have h3 := (card_biUnion_le_card_mul T N d hn).trans
    (Nat.mul_le_mul_right d (show T.card ≤ 324*b by unfold T; omega))
  exact (h1.trans (card_union_le _ _)).trans_lt (Nat.add_lt_add_of_lt_of_le h2 h3)

theorem largeStar [Fintype V] [Fintype W] {C : SimpleGraph V} {P : SimpleGraph W}
    (h : ¬ C ⊑ Pᶜ) {b M : ℕ} (hc : ramseyNumber C < 2^(162*b))
    (hs : Fintype.card V + M ≤ Fintype.card W) :
    ∃ (z : W) (A : Finset W), (∀ y ∈ A, P.Adj z y) ∧ M < 324*b*A.card ∧
      ∀ w, ∀ T : Finset W, (∀ y ∈ T, P.Adj w y) → T.card ≤ A.card := by
  classical
  have h0 : Nonempty V := by
    by_contra! hV
    exact h IsContained.of_isEmpty
  have h1 := Fintype.card_pos (α := V)
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  let N := fun z => univ.filter (P.Adj z)
  obtain ⟨z,_,hz⟩ := exists_max_image univ (fun x => (N x).card) univ_nonempty
  have ht := degreeCost h hc (d := (N z).card) (by
    intro u A ha
    apply le_trans _ (hz u (mem_univ _))
    exact card_le_card (fun y hy => mem_filter.mpr ⟨mem_univ _,ha y hy⟩))
  refine ⟨z,N z,fun _ hy => (mem_filter.mp hy).2,by omega,?_⟩
  intro u A ha
  apply le_trans _ (hz u (mem_univ _))
  exact card_le_card (fun y hy => mem_filter.mpr ⟨mem_univ _, ha y hy⟩)

theorem fibreCost [Fintype V] {b R : ℕ} (hb : 4 ≤ b) (hn : Fintype.card V ≤ 2^b)
    (hr : 2^(128*b) ≤ R) : 324*b*Fintype.card (V × (Fin b × Bool)) ≤ R := by
  have hb' := Nat.lt_two_pow_self (n := b)
  have hm : Fintype.card (V × (Fin b × Bool)) ≤ 2^(3*b) := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    apply (Nat.mul_le_mul hn (Nat.mul_le_mul hb'.le (show 2 ≤ 2^b by omega))).trans
    rw [← pow_add,← pow_add,show b+(b+b)=3*b by omega]
  apply (Nat.mul_le_mul (Nat.mul_le_mul (show 324 ≤ 2^9 by decide) hb'.le) hm).trans
  rw [← pow_add,← pow_add]
  exact (Nat.pow_le_pow_right (by decide) (by omega : 9+b+3*b ≤ 128*b)).trans hr

theorem intoStar {V W : Type} {D : SimpleGraph V} {P : SimpleGraph W}
    {z : W} {A : Finset W} (ha : ∀ y, P.Adj z y → y ∈ A)
    (hb : ¬ D ⊑ P.induce (↑A : Set W)) :
    ∀ e : D.Copy P, ¬ ∀ i, P.Adj z (e i) := by
  intro e he
  apply hb
  refine ⟨⟨⟨fun i => ⟨e i,ha _ (he i)⟩,fun h => e.toHom.map_adj h⟩,?_⟩⟩
  intro i j hij
  exact e.injective (congrArg (fun x : ↥A => x.val) hij)

/-- Packing the remainder inside the old maximum neighbourhood exposes
a second connected graph. It cannot be contained in the first component.
Any common supergraph gives a red threshold on the opposite side. -/
theorem transfer [Fintype V] [Fintype W] {J : SimpleGraph V} (c : J.ConnectedComponent)
    {P : SimpleGraph W} {Q : SimpleGraph U} {k : ℕ}
    (h : ¬ c.toSimpleGraph ⊑ (P ⊕g Q)ᶜ)
    (hp : ∀ A : Finset W, k ≤ A.card → c.toSimpleGraph ⊑ P.induce (↑A : Set W))
    (hn : ¬ J.induce c.suppᶜ ⊑ P) (hk : k + Nat.card ↥c.suppᶜ ≤ Fintype.card W) :
    ∃ (u : (J.induce c.suppᶜ).ConnectedComponent) (T : Finset W),
      Fintype.card W < T.card + Nat.card ↥c.suppᶜ ∧
      (¬ u.toSimpleGraph ⊑ P.induce (↑T : Set W)) ∧
      (¬ u.toSimpleGraph ⊑ c.toSimpleGraph) ∧
      ∀ (Y : Type) [Fintype Y] (Z : SimpleGraph Y),
        c.toSimpleGraph ⊑ Z → u.toSimpleGraph ⊑ Z →
        ∀ A : Finset U, ramseyNumber Z ≤ T.card + A.card →
          u.toSimpleGraph ⊑ Q.induce (↑A : Set U) := by
  classical
  obtain ⟨u,L,hl,hu⟩ := pack hn
  have ht : Fintype.card W < Lᶜ.card + Nat.card ↥c.suppᶜ := by
    rw [Nat.card_eq_fintype_card,card_compl]
    omega
  have ha : ¬ u.toSimpleGraph ⊑ P.induce (↑Lᶜ : Set W) := by
    rintro ⟨f⟩
    exact hu ((Copy.induce P _).comp f) (fun i => mem_compl.mp (f i).property)
  refine ⟨u,Lᶜ,ht,ha,fun he => ha (he.trans (hp Lᶜ (by omega))),?_⟩
  intro Y iy Z hC hU A hs
  let R := P.induce (↑Lᶜ : Set W) ⊕g Q.induce (↑A : Set U)
  have hh : ramseyNumber Z ≤ Fintype.card (↥(Lᶜ) ⊕ ↥A) := by
    rwa [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
  rcases on_host Z R hh with red|blue
  · exact (oneSide u.connected_toSimpleGraph (hU.trans red)).resolve_left ha
  · exact (h (blueMono ((Embedding.induce _).sum (Embedding.induce _))
      (hC.trans blue))).elim

/-- Even if the second host is huge, each deleted vertex must have enough
neighbours to cover the first host alone. -/
theorem obstruction [Fintype V] [Fintype W] [Nonempty W] {C : SimpleGraph V}
    {P : SimpleGraph W} {Q : SimpleGraph U} (h : ¬ C ⊑ (P ⊕g Q)ᶜ)
    {K B : ℕ} (hs : Fintype.card V + B ≤ Fintype.card W)
    (hd : ∀ z, ∀ A : Finset W, (∀ y ∈ A, P.Adj z y) → A.card ≤ K) :
    ∃ s : Finset V, s.Nonempty ∧
      (∀ t : Finset V, t.card < s.card → C.induce (↑t : Set V) ⊑ (P ⊕g Q)ᶜ) ∧
      (∀ x ∈ s, B < Nat.card {y : ↥s // C.Adj x y.val} * K) ∧
      ¬ C.induce (↑s : Set V) ⊑ (P ⊕g Q)ᶜ := by
  classical
  obtain ⟨s,hs',hn,hm,he⟩ := critical_set h
  refine ⟨s,hs',?_,?_,?_⟩
  · intro t ht
    obtain ⟨f,hf,hg⟩ := hm t ht
    exact ⟨⟨⟨fun i => f i.val,fun {i j} a => hg _ i.property _ j.property a⟩,
      fun i j eq => Subtype.ext (hf i.property j.property eq)⟩⟩
  · intro x hx
    obtain ⟨f,hf⟩ := hm (s.erase x) (card_lt_card (erase_ssubset hx))
    let N := fun i => univ.filter (fun z : W => (P ⊕g Q).Adj (f i) (.inl z))
    let T := s.filter (C.Adj x)
    have hu : ∀ i ∈ T, (N i).card ≤ K := by
      intro i _
      unfold N
      cases f i with
      | inl v => exact hd v _ (fun _ hy => (mem_filter.mp hy).2)
      | inr v => simp [sum_adj]
    have hh : univ ⊆ ((s.erase x).image f).toLeft ∪ T.biUnion N := by
      intro y _
      by_cases hy : Sum.inl y ∈ (s.erase x).image f
      · exact mem_union_left _ (mem_toLeft.mpr hy)
      have hne : ∀ i ∈ s.erase x, Sum.inl y ≠ f i :=
        fun i hi eq => hy (mem_image.mpr ⟨i,hi,eq.symm⟩)
      obtain ⟨i,hi,ha,hb⟩ := he x hx f hf (.inl y) hne
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,ha⟩,
        mem_filter.mpr ⟨mem_univ _,hb.symm⟩⟩)
    have h1 := (card_le_card hh).trans (card_union_le _ _)
    rw [card_univ] at h1
    have h2 := (card_image_le (s := s.erase x) (f := f)).trans_lt
      ((card_lt_card (erase_ssubset hx)).trans_le (card_le_univ s))
    have h3 := card_toLeft_add_card_toRight (u := (s.erase x).image f)
    have h4 := card_biUnion_le_card_mul T N K hu
    have ht : Nat.card {y : ↥s // C.Adj x y.val} = T.card := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun y => ⟨y.val.val,mem_filter.mpr ⟨y.val.property,y.property⟩⟩,
         fun i => ⟨⟨i.val,(mem_filter.mp i.property).1⟩,(mem_filter.mp i.property).2⟩,
         fun _ => rfl,fun _ => rfl⟩
    rw [ht]
    omega
  · rintro ⟨e⟩
    apply hn
    let g := Function.extend (fun i : ↥s => i.val) (fun i => e i) (fun _ => Classical.arbitrary (W ⊕ U))
    have hg (i : ↥s) : g i.val = e i :=
      Function.Injective.extend_apply Subtype.val_injective _ _ _
    refine ⟨g,?_,?_⟩
    · intro i hi j hj eq
      rw [hg ⟨i,hi⟩,hg ⟨j,hj⟩] at eq
      exact congrArg Subtype.val (e.injective eq)
    · intro i hi j hj a
      rw [hg ⟨i,hi⟩,hg ⟨j,hj⟩]
      exact e.toHom.map_adj (show (C.induce (↑s : Set V)).Adj ⟨i,hi⟩ ⟨j,hj⟩ from a)

/-- Low degrees. The first side forces a red C in every k-set, even
though each red degree is less than k plus the order of the remainder.
Only a minimal obstruction with the indicated minimum degree is tested. -/
def H1 : Prop :=
  ∃ a : ℕ, ∀ (V : Type) [Fintype V] (b : ℕ) (J : SimpleGraph (V × (Fin b × Bool))),
    8 ≤ Fintype.card V → 4 ≤ b → b ≤ Fintype.card V → Fintype.card V ≤ 2^b →
    2^(128*b) ≤ ramseyNumber J → ramseyNumber J ≤ 2^(161*b) →
    (∀ i j : V × (Fin b × Bool), i.1 = j.1 → i.2.2 ≠ j.2.2 → J.Adj i j) →
    let M := (Nat.log 2 (Fintype.card V)+1) * ramseyNumber J
    ∀ (c : J.ConnectedComponent) (k : ℕ),
    let C := c.toSimpleGraph
    (∀ v : J.ConnectedComponent, C ⊑ v.toSimpleGraph → v.toSimpleGraph ⊑ C) →
    let K := k + Nat.card ↥c.suppᶜ
    2*k ≤ ramseyNumber C + 1 → a*M < 324*b*k →
    ∀ (W U : Type) [Fintype W] [Fintype U] (P : SimpleGraph W) (Q : SimpleGraph U),
    a*M < Fintype.card W → a*M < Fintype.card U →
    (∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) →
    (∀ e : J.Copy Q, ∀ z, ¬ ∀ i, Q.Adj z (e i)) →
    (∀ A : Finset W, k ≤ A.card → C ⊑ P.induce (↑A : Set W)) →
    (∀ A : Finset U, ramseyNumber C + 1 ≤ k + A.card → C ⊑ Q.induce (↑A : Set U)) →
    (∀ z, ∀ A : Finset W, (∀ y ∈ A, P.Adj z y) → A.card < K) →
    ∀ s : Finset ↥c, s.Nonempty →
    (∀ t : Finset ↥c, t.card < s.card → C.induce (↑t : Set ↥c) ⊑ (P ⊕g Q)ᶜ) →
    (∀ x ∈ s, a*M < Nat.card {y : ↥s // C.Adj x y.val} * (K-1)) →
    C.induce (↑s : Set ↥c) ⊑ (P ⊕g Q)ᶜ

/-- High degrees. Only the complement D of the chosen component is
forbidden below a red apex in P. There is a large colouring avoiding
red D and blue C. A component of D incomparable with C gives a further
red threshold in Q. This test never arises for connected J. -/
def H2 : Prop :=
  ∃ a : ℕ, ∀ (V : Type) [Fintype V] (b : ℕ) (J : SimpleGraph (V × (Fin b × Bool))),
    8 ≤ Fintype.card V → 4 ≤ b → b ≤ Fintype.card V → Fintype.card V ≤ 2^b →
    2^(128*b) ≤ ramseyNumber J → ramseyNumber J ≤ 2^(161*b) →
    (∀ i j : V × (Fin b × Bool), i.1 = j.1 → i.2.2 ≠ j.2.2 → J.Adj i j) →
    let M := (Nat.log 2 (Fintype.card V)+1) * ramseyNumber J
    ∀ (c : J.ConnectedComponent) (k : ℕ),
    let C := c.toSimpleGraph
    (∀ v : J.ConnectedComponent, C ⊑ v.toSimpleGraph → v.toSimpleGraph ⊑ C) →
    let D := J.induce c.suppᶜ
    0 < k → 2*k ≤ ramseyNumber C + 1 →
    ∀ (W U : Type) [Fintype W] [Fintype U] (P : SimpleGraph W) (Q : SimpleGraph U),
    a*M < Fintype.card W → a*M < Fintype.card U →
    (∀ e : D.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i)) →
    (∀ e : J.Copy Q, ∀ z, ¬ ∀ i, Q.Adj z (e i)) →
    (∀ A : Finset W, k ≤ A.card → C ⊑ P.induce (↑A : Set W)) →
    (∀ A : Finset U, ramseyNumber C + 1 ≤ k + A.card → C ⊑ Q.induce (↑A : Set U)) →
    ∀ (X : Type) [Fintype X] (E : SimpleGraph X),
    let K := Fintype.card X
    (¬ D ⊑ E) → (¬ C ⊑ Eᶜ) → k + Nat.card ↥c.suppᶜ ≤ K → a*M < 324*b*K →
    (∀ A : Finset X, k ≤ A.card → C ⊑ E.induce (↑A : Set X)) →
    ∀ (u : D.ConnectedComponent) (T : Finset X),
    K < T.card + Nat.card ↥c.suppᶜ → (¬ u.toSimpleGraph ⊑ E.induce (↑T : Set X)) →
    (¬ u.toSimpleGraph ⊑ C) → (¬ C ⊑ u.toSimpleGraph) →
    (∀ (Y : Type) [Fintype Y] (Z : SimpleGraph Y), C ⊑ Z → u.toSimpleGraph ⊑ Z →
      ∀ A : Finset U, ramseyNumber Z ≤ T.card + A.card → u.toSimpleGraph ⊑ Q.induce (↑A : Set U)) →
    (∀ z, ∀ A : Finset W, (∀ y ∈ A, P.Adj z y) → A.card ≤ K) →
    ∀ s : Finset ↥c, s.Nonempty →
    (∀ t : Finset ↥c, t.card < s.card → C.induce (↑t : Set ↥c) ⊑ (P ⊕g Q)ᶜ) →
    (∀ x ∈ s, a*M < Nat.card {y : ↥s // C.Adj x y.val} * K) →
    C.induce (↑s : Set ↥c) ⊑ (P ⊕g Q)ᶜ

theorem subsetStar {P : SimpleGraph W} {S : Finset W} {z : ↥S} {A : Finset ↥S}
    (h : ∀ y ∈ A, (P.induce (↑S : Set W)).Adj z y) :
    ∃ T : Finset W, T.card = A.card ∧ ∀ y ∈ T, P.Adj z.val y := by
  let e := Function.Embedding.subtype (· ∈ S)
  refine ⟨A.map e,card_map e,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  exact h x hx

theorem halfHost [Fintype V] [Fintype W] {J : SimpleGraph V} (c : J.ConnectedComponent)
    {P : SimpleGraph W} {Q : SimpleGraph U} {k b B : ℕ}
    (hr : ∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i))
    (hc : ∀ A : Finset W, k ≤ A.card → c.toSimpleGraph ⊑ P.induce (↑A : Set W))
    (hb : ¬ c.toSimpleGraph ⊑ (P ⊕g Q)ᶜ)
    (hw : 2 * (Fintype.card V + B + 324*b*Fintype.card V) < Fintype.card W)
    (hu : ramseyNumber c.toSimpleGraph < 2^(162*b)) :
    let d := k + Nat.card ↥c.suppᶜ
    let D := J.induce c.suppᶜ
    ∃ S : Finset W, Fintype.card V + B < S.card ∧
      let P' := P.induce (↑S : Set W)
      ((B < 324*b*k ∧ ∀ z, ∀ A : Finset ↥S, (∀ y ∈ A, P'.Adj z y) → A.card < d) ∨
       ((∀ e : D.Copy P', ∀ z, ¬ ∀ i, P'.Adj z (e i)) ∧
         ∃ T : Finset W, (¬ D ⊑ P.induce (↑T : Set W)) ∧
          (¬ c.toSimpleGraph ⊑ (P.induce (↑T : Set W))ᶜ) ∧ d ≤ T.card ∧ B < 324*b*T.card ∧
          ∀ z, ∀ A : Finset ↥S, (∀ y ∈ A, P'.Adj z y) → A.card ≤ T.card)) := by
  classical
  intro d D
  let N := fun z => univ.filter (P.Adj z)
  let H := univ.filter (fun z => d ≤ (N z).card)
  let L := univ.filter (fun z => ¬ d ≤ (N z).card)
  have hsum : H.card + L.card = Fintype.card W :=
    (card_filter_add_card_filter_not (s := univ) (fun z => d ≤ (N z).card)).trans card_univ
  have hV : Fintype.card ↥c ≤ Fintype.card V :=
    Fintype.card_le_of_injective (fun x : ↥c => x.val) Subtype.val_injective
  have hNo : ¬ c.toSimpleGraph ⊑ Pᶜ := fun h => hb (blueMono Embedding.sumInl h)
  have hN (z) : ∀ x ∈ N z, P.Adj z x := fun _ hx => (mem_filter.mp hx).2
  by_cases hh : Fintype.card V + B + 324*b*Fintype.card V < H.card
  · refine ⟨H,by omega,Or.inr ⟨?_,?_⟩⟩
    · intro e z he
      have hz := (mem_filter.mp z.property).2
      have hex := excludeRest c hr hc (hN z.val) hz
      apply intoStar (fun y hy => mem_filter.mpr ⟨mem_univ y,hy⟩) hex
        ((Copy.induce P _).comp e)
      exact fun i => he i
    · obtain ⟨z,T,ht,hbig,hmax⟩ := largeStar hNo hu (M := B) (by omega)
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < H.card by omega)
      have he : d ≤ T.card := ((mem_filter.mp hx).2).trans (hmax x _ (hN x))
      refine ⟨T,excludeRest c hr hc ht he,blue_restrict hNo T,he,hbig,?_⟩
      intro w A ha
      obtain ⟨Y,hY,hy⟩ := subsetStar ha
      exact hY ▸ hmax w.val Y hy
  · have hl : Fintype.card V + B + 324*b*Fintype.card V < L.card := by omega
    have cap : ∀ z, ∀ A : Finset ↥L, (∀ y ∈ A, (P.induce (↑L : Set W)).Adj z y) →
        A.card < d := by
      intro z A ha
      obtain ⟨Y,hY,hy⟩ := subsetStar ha
      have hy' : Y ⊆ N z.val := fun y h => mem_filter.mpr ⟨mem_univ _,hy y h⟩
      rw [← hY]
      exact (card_le_card hy').trans_lt (lt_of_not_ge (mem_filter.mp z.property).2)
    refine ⟨L,by omega,Or.inl ⟨?_,cap⟩⟩
    have : Nonempty ↥L := (card_pos.mp (show 0 < L.card by omega)).to_subtype
    have hm := degreeCost (blue_restrict hNo L) hu (d := d)
      (fun z A ha => (cap z A ha).le)
    have hd : Nat.card ↥c.suppᶜ ≤ Fintype.card V := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective (fun x : ↥c.suppᶜ => x.val) Subtype.val_injective
    have hmul := Nat.mul_le_mul_left (324*b) hd
    unfold d at hm
    have hL : Fintype.card ↥(↑L : Set W) = L.card := Fintype.card_coe L
    rw [hL,mul_add] at hm
    omega

/-- The smaller capacity determines the orientation. All that the caller
has to check is a pair of hosts with the stated red saturation. -/
theorem orient [Fintype V] [Fintype W] [Fintype U] {J : SimpleGraph V}
    (c : J.ConnectedComponent) {P : SimpleGraph W} {Q : SimpleGraph U}
    (hp : ∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i))
    (hq : ∀ e : J.Copy Q, ∀ z, ¬ ∀ i, Q.Adj z (e i))
    {B : ℕ} (hw : B < Fintype.card W) (hu : B < Fintype.card U)
    (hn : ¬ c.toSimpleGraph ⊑ (P ⊕g Q)ᶜ) :
    ∃ (X Y : Type) (_iX : Fintype X) (_iY : Fintype Y)
      (F : SimpleGraph X) (G : SimpleGraph Y) (k : ℕ),
      B < Fintype.card X ∧ B < Fintype.card Y ∧
      (∀ e : J.Copy F, ∀ z, ¬ ∀ i, F.Adj z (e i)) ∧
      (∀ e : J.Copy G, ∀ z, ¬ ∀ i, G.Adj z (e i)) ∧
      (¬ c.toSimpleGraph ⊑ (F ⊕g G)ᶜ) ∧ 0 < k ∧ 2*k ≤ ramseyNumber c.toSimpleGraph + 1 ∧
      (∀ A : Finset X, k ≤ A.card → c.toSimpleGraph ⊑ F.induce (↑A : Set X)) ∧
      (∀ A : Finset Y, ramseyNumber c.toSimpleGraph + 1 ≤ k + A.card →
        c.toSimpleGraph ⊑ G.induce (↑A : Set Y)) := by
  classical
  obtain ⟨A,ha,ha'⟩ := capacity c.connected_toSimpleGraph P
  obtain ⟨D,hd,hd'⟩ := capacity c.connected_toSimpleGraph Q
  have hh := capacities c.connected_toSimpleGraph hn ha hd
  by_cases h : A.card ≤ D.card
  · exact ⟨W,U,_,_,P,Q,A.card+1,hw,hu,hp,hq,hn,by omega,by omega,
      ha',fun S hs => hd' S (by omega)⟩
  · have he : ¬ c.toSimpleGraph ⊑ (Q ⊕g P)ᶜ :=
      fun hh => hn (blueMono Iso.sumComm.toEmbedding hh)
    exact ⟨U,W,_,_,Q,P,D.card+1,hu,hw,hq,hp,he,by omega,by omega,
      hd',fun S hs => ha' S (by omega)⟩

theorem necessity (h : OMA.R_ramsey_vertex_deletion_ratio_log_bound_R1.H2) :
    H1 ∧ H2 := by
  obtain ⟨a,ha⟩ := h
  constructor
  · refine ⟨a,?_⟩
    intro V iv b J hn hb hu hs hl hr hf M c k C _ K _ _ W U iw iu P Q hw hv hp hq
      _ _ _ s _ _ _
    unfold M at hw hv
    rw [← mul_assoc] at hw hv
    obtain ⟨t,ht,ht'⟩ := ha V b J hn hb hu hs hl hr hf W U P Q hp hq hw hv
    have he := combineSplit ht ht'
    exact ⟨(he.some.comp (Copy.induce J c.supp)).comp (Copy.induce C _)⟩
  · refine ⟨a,?_⟩
    intro V iv b J hn hb hu hs hl hr hf M c k C _ D _ _ W U iw iu P Q hw hv hp hq
      _ _ X ix E K _ _ _ _ _ u T _ _ _ _ _ _ s _ _ _
    have hp' : ∀ e : J.Copy P, ∀ z, ¬ ∀ i, P.Adj z (e i) :=
      fun e z he => hp (e.comp (Copy.induce J c.suppᶜ)) z (fun i => he i.val)
    unfold M at hw hv
    rw [← mul_assoc] at hw hv
    obtain ⟨t,ht,ht'⟩ := ha V b J hn hb hu hs hl hr hf W U P Q hp' hq hw hv
    have he := combineSplit ht ht'
    exact ⟨(he.some.comp (Copy.induce J c.supp)).comp (Copy.induce C _)⟩

theorem main : H1 → H2 → OMA.R_ramsey_vertex_deletion_ratio_log_bound_R1.H2 := by
  classical
  rintro ⟨a,ha⟩ ⟨d,hd⟩
  refine ⟨2*(a+d+2)+1,?_⟩
  intro V iv b J hn hb hu hs hl hr hf B W U iw iu P Q hp hq hw hv
  let Z := V × (Fin b × Bool)
  let M := (Nat.log 2 (Fintype.card V)+1)*ramseyNumber J
  let L := (a+d)*M
  have be : B = 2*(L+2*M) + M := by unfold B L M; ring
  have hm : ramseyNumber J ≤ M := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hZ : Fintype.card Z ≤ M := (lower J).trans hm
  have hcost : 324*b*Fintype.card Z ≤ M := (fibreCost hb hs hl).trans hm
  have haL : a*M ≤ L := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hdL : d*M ≤ L := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  apply splitSum
  by_contra h
  obtain ⟨c₀,A,T,ht,he₀⟩ := trimSum h
  obtain ⟨c,hc,hmax⟩ := maximalComponent c₀
  have he : ¬ c.toSimpleGraph ⊑ (P.induce (↑A : Set W) ⊕g Q.induce (↑T : Set U))ᶜ :=
    fun h => he₀ (hc.trans h)
  have hw' : 2*(L+2*M) < Fintype.card ↥A := by
    rw [Fintype.card_coe]
    have := card_le_univ T
    change Fintype.card W + Fintype.card U < A.card + T.card + Fintype.card Z at ht
    omega
  have hv' : 2*(L+2*M) < Fintype.card ↥T := by
    rw [Fintype.card_coe]
    have := card_le_univ A
    change Fintype.card W + Fintype.card U < A.card + T.card + Fintype.card Z at ht
    omega
  obtain ⟨X,Y,ix,iy,F,G,k,hx,hy,hf',hg,hno,hk,hk',hF,hG⟩ :=
    orient c (star_restrict hp A) (star_restrict hq T) hw' hv' he
  have hrc : ramseyNumber c.toSimpleGraph < 2^(162*b) :=
    ((subgraph_le (show c.toSimpleGraph ⊑ J from ⟨Copy.induce J c.supp⟩)).trans hr).trans_lt
      (Nat.pow_lt_pow_right (by decide) (by omega))
  have hX : 2*(Fintype.card Z + L + 324*b*Fintype.card Z) < Fintype.card X := by omega
  obtain ⟨S,hS,hcase⟩ := halfHost c hf' hF hno hX hrc
  let F' := F.induce (↑S : Set X)
  have hno' : ¬ c.toSimpleGraph ⊑ (F' ⊕g G)ᶜ :=
    fun hh => hno (blueMono ((Embedding.induce _).sum Embedding.refl) hh)
  have hsmall : Fintype.card ↥c ≤ Fintype.card Z :=
    Fintype.card_le_of_injective (fun x : ↥c => x.val) Subtype.val_injective
  have hsize : Fintype.card ↥c + L < Fintype.card ↥S := by
    rw [Fintype.card_coe]
    change Fintype.card Z + L < S.card at hS
    omega
  have : Nonempty ↥S := Fintype.card_pos_iff.mp (by omega)
  have hLS : L < Fintype.card ↥S := by omega
  have hLY : L < Fintype.card Y := by omega
  rcases hcase with ⟨hle,hcap⟩|⟨hrest,T',hneg,hneg',hcard,hbig,hcap⟩
  · obtain ⟨s,hne,hprev,hdeg,hbad⟩ := obstruction hno' hsize.le
      (fun z A ha => Nat.le_sub_one_of_lt (hcap z A ha))
    exact hbad (ha V b J hn hb hu hs hl hr hf c k hmax hk' (haL.trans_lt hle)
      ↥S Y F' G (haL.trans_lt hLS) (haL.trans_lt hLY) (star_restrict hf' S) hg (inheritRed hF S) hG
      hcap s hne hprev (fun x h => haL.trans_lt (hdeg x h)))
  · obtain ⟨s,hne,hprev,hdeg,hbad⟩ := obstruction hno' hsize.le hcap
    have hT : ¬ c.toSimpleGraph ⊑ (F.induce (↑T' : Set X) ⊕g G)ᶜ :=
      fun hh => hno (blueMono ((Embedding.induce _).sum Embedding.refl) hh)
    obtain ⟨u,T₁,ht₁,ht₂,ht₃,ht₄⟩ := transfer c hT (inheritRed hF T') hneg
      (show k + Nat.card ↥c.suppᶜ ≤ Fintype.card ↥T' by rw [Fintype.card_coe]; exact hcard)
    have huJ : u.toSimpleGraph ⊑ J :=
      ⟨(Copy.induce J c.suppᶜ).comp (Copy.induce _ u.supp)⟩
    obtain ⟨v,hv'⟩ := withinComponent u.connected_toSimpleGraph huJ
    have hinc : ¬ c.toSimpleGraph ⊑ u.toSimpleGraph :=
      fun h => ht₃ (hv'.trans (hmax v (h.trans hv')))
    exact hbad (hd V b J hn hb hu hs hl hr hf c k hmax hk hk'
      ↥S Y F' G (hdL.trans_lt hLS) (hdL.trans_lt hLY) hrest hg (inheritRed hF S) hG
      ↥T' (F.induce (↑T' : Set X)) hneg hneg' (by rw [Fintype.card_coe]; exact hcard)
      (by rw [Fintype.card_coe]; exact hdL.trans_lt hbig)
      (inheritRed hF T') u T₁ ht₁ ht₂ ht₃ hinc ht₄
      (by rw [Fintype.card_coe]; exact hcap)
      s hne hprev (fun x h => by rw [Fintype.card_coe]; exact hdL.trans_lt (hdeg x h)))

end OMA.R_ramsey_vertex_deletion_ratio_log_bound_R1_H2_R1
