import OMAStatements.S_mo_439724_c2

open Set Filter Topology OMA.S_mo_439724_c2
namespace OrderedImage

variable {X Y I : Type} [TopologicalSpace Y]

section Forward
variable [LinearOrder X] [TopologicalSpace X] [OrderTopology X]

private lemma convexOpen {x : X} {s : Set X} (hs : IsOpen s) (hx : x ∈ s) :
    ∃ t ⊆ s, IsOpen t ∧ x ∈ t ∧ OrdConnected t := by
  rw [isOpen_iff_generate_intervals] at hs
  induction hs generalizing x with
  | basic s h =>
    obtain ⟨a, rfl | rfl⟩ := h
    · exact ⟨_, Subset.rfl, isOpen_Ioi, hx, ordConnected_Ioi⟩
    · exact ⟨_, Subset.rfl, isOpen_Iio, hx, ordConnected_Iio⟩
  | univ => exact ⟨_, Subset.rfl, isOpen_univ, hx, ordConnected_univ⟩
  | inter s t _ _ ih jh =>
    obtain ⟨u, hu, ou, xu, cu⟩ := ih hx.1
    obtain ⟨v, hv, ov, xv, cv⟩ := jh hx.2
    exact ⟨_, inter_subset_inter hu hv, ou.inter ov, ⟨xu,xv⟩, cu.inter cv⟩
  | sUnion S _ ih =>
    obtain ⟨s, hsS, hxs⟩ := hx
    obtain ⟨u, hu, h⟩ := ih s hsS hxs
    exact ⟨u, hu.trans (subset_sUnion_of_mem hsS), h⟩

omit [TopologicalSpace Y] in
private lemma traces (g : Y → X) :
    OrderedFilterBasis (fun i : ↥(closure (range g)) => comap g (𝓝 i.val)) := by
  let D := ↥(closure (range g))
  let p := fun i : D => comap g (𝓝 i.val)
  have hit (i : D) {s : Set Y} (hs : s ∈ p i) {u : Set X} (hu : u ∈ 𝓝 i.val) :
      ∃ y ∈ s, g y ∈ u := by
    obtain ⟨v, hv, hvs⟩ := mem_comap.mp hs
    obtain ⟨_, ⟨hy, hz⟩, y, rfl⟩ := mem_closure_iff_nhds.mp i.property _ (inter_mem hv hu)
    exact ⟨y, hvs hy, hz⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact comap_neBot_iff.mpr fun u hu => by
      obtain ⟨y, _, hy⟩ := hit i univ_mem hu
      exact ⟨y, hy⟩
  · intro i j hij
    obtain ⟨u, v, ou, ov, hi, hj, hd⟩ := t2_separation (show i.val ≠ j.val from
      fun h => hij (Subtype.ext h))
    refine ⟨g ⁻¹' u, mem_comap.mpr ⟨u, ou.mem_nhds hi, Subset.rfl⟩, fun h => ?_⟩
    obtain ⟨y, hy, hz⟩ := hit j h (ov.mem_nhds hj)
    exact disjoint_left.mp hd hy hz
  · intro i s hs
    obtain ⟨u, hu, hus⟩ := mem_comap.mp hs
    obtain ⟨v, hv, ov, hvi⟩ := mem_nhds_iff.mp hu
    obtain ⟨w, hw, ow, hwi, cw⟩ := convexOpen ov hvi
    refine ⟨g ⁻¹' w, mem_comap.mpr ⟨w, ow.mem_nhds hwi, Subset.rfl⟩,
      fun y hy => hus (hv (hw hy)), ⟨?_⟩⟩
    intro a ha b hb k hk
    rcases hk.1.eq_or_lt with rfl | hak
    · exact ha
    rcases hk.2.eq_or_lt with rfl | hkb
    · exact hb
    obtain ⟨y, hy, hyk⟩ := hit a ha (isOpen_Iio.mem_nhds (show a.val ∈ Iio k.val from hak))
    obtain ⟨z, hz, hkz⟩ := hit b hb (isOpen_Ioi.mem_nhds (show b.val ∈ Ioi k.val from hkb))
    have hk' : k.val ∈ w := cw.out (show g y ∈ w from hy) (show g z ∈ w from hz)
      ⟨le_of_lt hyk, le_of_lt hkz⟩
    exact mem_comap.mpr ⟨w, ow.mem_nhds hk', Subset.rfl⟩

end Forward

section Extension
variable [LinearOrder I] (p : I → Filter Y)

def LeftGap (i : I) : Prop := ∃ s ∈ p i, ∀ j < i, s ∉ p j
def RightGap (i : I) : Prop := ∃ s ∈ p i, ∀ j > i, s ∉ p j

/-- 只在有单侧缺口的方向添加整数副本。 -/
structure Point where
  idx : I
  num : ℤ
  neg : num < 0 → LeftGap p idx
  pos : 0 < num → RightGap p idx

noncomputable instance : LinearOrder (Point p) :=
  LinearOrder.lift' (fun a => toLex (a.idx, a.num)) (by
    rintro ⟨i,n,_,_⟩ ⟨j,m,_,_⟩ h
    have e : (i,n) = (j,m) := congrArg ofLex h
    cases e
    rfl)

noncomputable instance : TopologicalSpace (Point p) := Preorder.topology _
instance : OrderTopology (Point p) := ⟨rfl⟩

variable {p}
def center (p : I → Filter Y) (i : I) : Point p := ⟨i,0,by simp,by simp⟩

omit [TopologicalSpace Y] in
private lemma cmp (a b : Point p) :
    a < b ↔ a.idx < b.idx ∨ a.idx = b.idx ∧ a.num < b.num :=
  Prod.Lex.toLex_lt_toLex (x := (a.idx,a.num)) (y := (b.idx,b.num))

omit [TopologicalSpace Y] in
private lemma thick (a : Point p) {s : Set Y} (hs : s ∈ p a.idx)
    (hc : OrdConnected {j | s ∈ p j}) :
    {b : Point p | s ∈ p b.idx} ∈ 𝓝 a := by
  have low : {b : Point p | b.idx ≤ a.idx → s ∈ p b.idx} ∈ 𝓝 a := by
    by_cases h : ∃ j < a.idx, s ∈ p j
    · obtain ⟨j,hj,hjs⟩ := h
      have ha : center p j < a := (cmp _ _).mpr (.inl hj)
      refine mem_of_superset (isOpen_Ioi.mem_nhds ha) ?_
      intro b hb hba
      have hjb : j ≤ b.idx := ((cmp _ _).mp hb).elim le_of_lt (fun e => e.1.le)
      exact hc.out (x := j) hjs (y := a.idx) hs ⟨hjb,hba⟩
    · have gap : LeftGap p a.idx := ⟨s,hs,fun j hj hj' => h ⟨j,hj,hj'⟩⟩
      let c : Point p := ⟨a.idx,a.num - 1,fun _ => gap,fun h => a.pos (by omega)⟩
      have ha : c < a := (cmp _ _).mpr (.inr ⟨rfl,by dsimp [c]; omega⟩)
      refine mem_of_superset (isOpen_Ioi.mem_nhds ha) ?_
      intro b hb hba
      have hab : a.idx ≤ b.idx := ((cmp c b).mp hb).elim le_of_lt (fun e => e.1.le)
      exact (le_antisymm hab hba) ▸ hs
  have high : {b : Point p | a.idx ≤ b.idx → s ∈ p b.idx} ∈ 𝓝 a := by
    by_cases h : ∃ j > a.idx, s ∈ p j
    · obtain ⟨j,hj,hjs⟩ := h
      have ha : a < center p j := (cmp _ _).mpr (.inl hj)
      refine mem_of_superset (isOpen_Iio.mem_nhds ha) ?_
      intro b hb hab
      have hbj : b.idx ≤ j := ((cmp _ _).mp hb).elim le_of_lt (fun e => e.1.le)
      exact hc.out (x := a.idx) hs (y := j) hjs ⟨hab,hbj⟩
    · have gap : RightGap p a.idx := ⟨s,hs,fun j hj hj' => h ⟨j,hj,hj'⟩⟩
      let c : Point p := ⟨a.idx,a.num + 1,fun h => a.neg (by omega),fun _ => gap⟩
      have ha : a < c := (cmp _ _).mpr (.inr ⟨rfl,by dsimp [c]; omega⟩)
      refine mem_of_superset (isOpen_Iio.mem_nhds ha) ?_
      intro b hb hab
      have hba : b.idx ≤ a.idx := ((cmp b c).mp hb).elim le_of_lt (fun e => e.1.le)
      exact (le_antisymm hab hba) ▸ hs
  exact mem_of_superset (inter_mem low high) fun b h => (le_total b.idx a.idx).elim h.1 h.2

/- 中心点的每个邻域都包含由某个滤子成员确定的其余整块。 -/
omit [TopologicalSpace Y] in
private lemma localBlocks (hp : OrderedFilterBasis p) (i : I) {U : Set (Point p)}
    (ho : IsOpen U) (hi : center p i ∈ U) :
    ∃ s ∈ p i, ∀ b : Point p, s ∈ p b.idx → b.idx ≠ i → b ∈ U := by
  rw [isOpen_iff_generate_intervals] at ho
  induction ho with
  | basic U h =>
    obtain ⟨a,rfl | rfl⟩ := h
    · rcases (cmp a (center p i)).mp hi with hlt | ⟨he,hn⟩
      · change a.idx < i at hlt
        obtain ⟨s,hs,hn⟩ := hp.2.1 i a.idx hlt.ne'
        obtain ⟨t,ht,hts,hc⟩ := hp.2.2 i s hs
        refine ⟨t,ht,fun b hb _ => (cmp _ _).mpr (.inl (lt_of_not_ge fun hba => ?_))⟩
        exact hn (mem_of_superset (show t ∈ p a.idx from
          hc.out (x := b.idx) hb (y := i) ht ⟨hba,hlt.le⟩) hts)
      · change a.idx = i at he
        have gap : LeftGap p i := he ▸ a.neg hn
        obtain ⟨s,hs,hh⟩ := gap
        refine ⟨s,hs,fun b hb hbi => (cmp _ _).mpr (.inl ?_)⟩
        rw [he]
        exact lt_of_le_of_ne (le_of_not_gt fun h => hh _ h hb) hbi.symm
    · rcases (cmp (center p i) a).mp hi with hlt | ⟨he,hn⟩
      · change i < a.idx at hlt
        obtain ⟨s,hs,hn⟩ := hp.2.1 i a.idx hlt.ne
        obtain ⟨t,ht,hts,hc⟩ := hp.2.2 i s hs
        refine ⟨t,ht,fun b hb _ => (cmp _ _).mpr (.inl (lt_of_not_ge fun hab => ?_))⟩
        exact hn (mem_of_superset (show t ∈ p a.idx from
          hc.out (x := i) ht (y := b.idx) hb ⟨hlt.le,hab⟩) hts)
      · change i = a.idx at he
        have gap : RightGap p i := he.symm ▸ a.pos hn
        obtain ⟨s,hs,hh⟩ := gap
        refine ⟨s,hs,fun b hb hbi => (cmp _ _).mpr (.inl ?_)⟩
        rw [← he]
        exact lt_of_le_of_ne (le_of_not_gt fun h => hh _ h hb) hbi
  | univ => exact ⟨_,univ_mem,fun _ _ _ => trivial⟩
  | inter s t _ _ ih jh =>
    obtain ⟨u,hu,fu⟩ := ih hi.1
    obtain ⟨v,hv,fv⟩ := jh hi.2
    exact ⟨_,inter_mem hu hv,fun b hb h =>
      ⟨fu b (mem_of_superset hb inter_subset_left) h,
       fv b (mem_of_superset hb inter_subset_right) h⟩⟩
  | sUnion S _ ih =>
    obtain ⟨s,hs,h⟩ := hi
    obtain ⟨t,ht,f⟩ := ih s hs h
    exact ⟨t,ht,fun b hb hbi => subset_sUnion_of_mem hs (f b hb hbi)⟩

omit [TopologicalSpace Y] in
private lemma traceOpen (hp : OrderedFilterBasis p) (d : Y → I)
    (hd : ∀ i, ∀ s ∈ p i, {y | s ∈ p (d y)} ∈ p i) {U : Set (Point p)} (ho : IsOpen U)
    {i : I} (hi : center p i ∈ U) :
    (fun y => center p (d y)) ⁻¹' U ∈ p i := by
  obtain ⟨s,hs,h⟩ := localBlocks hp i ho hi
  refine mem_of_superset (hd i s hs) fun y hy => ?_
  change center p (d y) ∈ U
  by_cases he : d y = i
  · rwa [he]
  · exact h (center p (d y)) hy he


omit [TopologicalSpace Y] in
private lemma saturation (hp : OrderedFilterBasis p) {B : Set (Point p)} (hb : IsClosed B) :
    IsClosed {a : Point p | ∃ b ∈ B, b.idx = a.idx} := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro a ha
  have h : center p a.idx ∈ Bᶜ := fun h => ha ⟨_,h,rfl⟩
  obtain ⟨s,hs,hh⟩ := localBlocks hp a.idx hb.isOpen_compl h
  obtain ⟨t,ht,hts,hc⟩ := hp.2.2 a.idx s hs
  refine mem_of_superset (thick a ht hc) ?_
  rintro c htc ⟨b,hb',he⟩
  by_cases e : b.idx = a.idx
  · exact ha ⟨b,hb',e⟩
  · exact hh b (mem_of_superset (by rw [he]; exact htc : t ∈ p b.idx) hts) e hb'

private lemma build [T4Space Y] (pts : ∃ d : Y → I, ∀ i, ∀ s ∈ p i, {y | s ∈ p (d y)} ∈ p i)
    (hp : OrderedFilterBasis p) (l : I → Y) (hl : ∀ i, p i ≤ 𝓝 (l i))
    (hc : ∀ (A : Set Y) (y : Y), y ∈ closure A ↔
          ∃ i, l i = y ∧ ∀ s ∈ p i, (s ∩ A).Nonempty) :
    Continuous (fun a : Point p => l a.idx) ∧
    IsClosedMap (fun a : Point p => l a.idx) ∧
    Function.Surjective (fun a : Point p => l a.idx) := by
  let f := fun a : Point p => l a.idx
  have cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro a
    rw [continuousAt_def]
    intro A hA
    obtain ⟨s,ha,os,hs⟩ := exists_mem_nhds_isClosed_subset hA
    obtain ⟨t,ht,hts,ct⟩ := hp.2.2 a.idx s (hl _ ha)
    refine mem_of_superset (thick a ht ct) ?_
    intro b hb
    apply hs
    by_contra h
    have := hp.1 b.idx
    have hn : sᶜ ∈ p b.idx := hl _ (os.isOpen_compl.mem_nhds h)
    obtain ⟨y,hy,hny⟩ := Filter.nonempty_of_mem (inter_mem (show t ∈ p b.idx from hb) hn)
    exact hny (hts hy)
  refine ⟨cont, ?_, ?_⟩
  · intro B hb
    apply isClosed_of_closure_subset
    intro y hy
    by_contra h
    have hd : Disjoint (f ⁻¹' {y}) {a : Point p | ∃ b ∈ B, b.idx = a.idx} := by
      rw [disjoint_left]
      rintro a ha ⟨b,hb',he⟩
      exact h ⟨b,hb',show l b.idx = y by rw [he]; exact ha⟩
    obtain ⟨U,V,ou,ov,hu,hv,dis⟩ :=
      normal_separation (isClosed_singleton.preimage cont) (saturation hp hb) hd
    obtain ⟨d,hd'⟩ := pts
    let S := (fun z => center p (d z)) ⁻¹' U
    have sub : f '' B ⊆ closure Sᶜ := by
      rintro _ ⟨b,hb',rfl⟩
      have hv' : center p b.idx ∈ V := hv ⟨b,hb',rfl⟩
      have hn : Sᶜ ∈ p b.idx := mem_of_superset (traceOpen hp d hd' ov hv')
        fun _ hz hz' => disjoint_left.mp dis hz' hz
      have := hp.1 b.idx
      exact mem_closure_iff_nhds.mpr fun t ht => Filter.nonempty_of_mem (inter_mem (hl _ ht) hn)
    obtain ⟨i,hi,hmesh⟩ := (hc Sᶜ y).mp (closure_minimal sub isClosed_closure hy)
    have hu' : center p i ∈ U := hu hi
    obtain ⟨z,hz,hz'⟩ := hmesh S (traceOpen hp d hd' ou hu')
    exact hz' hz
  · intro y
    obtain ⟨i,hi,_⟩ := (hc {y} y).mp (subset_closure (mem_singleton y))
    exact ⟨center p i,hi⟩

end Extension
end OrderedImage

open OrderedImage

theorem OMA.solution : type_of% @OMA.S_mo_439724_c2.main := by
  intro Y τ
  constructor
  · rintro ⟨X,ord,top,ot,f,hf,hcl,hon⟩
    obtain ⟨g,hg⟩ := hon.hasRightInverse
    let D := ↥(closure (range g))
    let p := fun i : D => comap g (𝓝 i.val)
    let l := fun i : D => f i.val
    have hl : ∀ i, p i ≤ 𝓝 (l i) := by
      intro i
      rw [le_def]
      intro s hs
      refine mem_comap.mpr ⟨f ⁻¹' s, (continuousAt_def.mp (hf.continuousAt)) s hs, ?_⟩
      intro y hy
      change f (g y) ∈ s at hy
      rwa [hg y] at hy
    refine ⟨D,inferInstance,p,l,?_,?_,traces g,hl,?_⟩
    · have : T1Space Y := by
        constructor
        intro y
        simpa only [image_singleton,hg y] using hcl {g y} isClosed_singleton
      have : NormalSpace Y := by
        constructor
        intro A B hA hB hdis
        obtain ⟨U,V,ou,ov,hu,hv,duv⟩ := normal_separation (hA.preimage hf)
          (hB.preimage hf) (hdis.preimage f)
        refine ⟨_,_,(hcl _ ou.isClosed_compl).isOpen_compl,
          (hcl _ ov.isClosed_compl).isOpen_compl,?_,?_,?_⟩
        · rintro _ hy ⟨x,hx,rfl⟩
          exact hx (hu hy)
        · rintro _ hy ⟨x,hx,rfl⟩
          exact hx (hv hy)
        · rw [disjoint_left]
          intro y hy hz
          exact disjoint_left.mp duv
            (show g y ∈ U from Classical.byContradiction fun h => hy ⟨_,h,hg y⟩)
            (show g y ∈ V from Classical.byContradiction fun h => hz ⟨_,h,hg y⟩)
      exact T4Space.mk
    · refine ⟨fun y => ⟨g y,subset_closure (mem_range_self y)⟩,?_⟩
      intro i s hs
      obtain ⟨u,hu,hus⟩ := mem_comap.mp hs
      obtain ⟨v,hv,ov,hvi⟩ := mem_nhds_iff.mp hu
      exact mem_comap.mpr ⟨v,ov.mem_nhds hvi,fun y hy =>
        mem_comap.mpr ⟨u,mem_of_superset (ov.mem_nhds hy) hv,hus⟩⟩
    · intro A y
      constructor
      · intro hy
        have eq : f '' (g '' A) = A := by
          rw [image_image]
          rw [show (fun x => f (g x)) = id from funext hg, image_id]
        rw [← eq,hcl.closure_image_eq_of_continuous hf] at hy
        obtain ⟨x,hx,rfl⟩ := hy
        refine ⟨⟨x,closure_mono (image_subset_range _ _) hx⟩,rfl,?_⟩
        intro s hs
        obtain ⟨u,hu,hus⟩ := mem_comap.mp hs
        obtain ⟨_,hu',z,hz,rfl⟩ := mem_closure_iff_nhds.mp hx u hu
        exact ⟨z,hus hu',hz⟩
      · rintro ⟨i,rfl,hi⟩
        exact mem_closure_iff_nhds.mpr fun s hs => hi s (hl i hs)
  · rintro ⟨I,ord,p,l,t4,pts,hp,hl,hc⟩
    exact ⟨Point p,inferInstance,inferInstance,inferInstance,_,build pts hp l hl hc⟩
