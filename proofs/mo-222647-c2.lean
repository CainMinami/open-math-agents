import OMAStatements.S_mo_222647_c2

open OMA.S_mo_222647_c2 TopologicalSpace
open scoped ContDiff Manifold Topology

private theorem glue {n m : ℕ} {U : Set (E n)} {f : U → E m} (k : ℕ∞)
    (h : ∀ x : U, ∃ Ω : Set (E n), IsOpen Ω ∧ x.val ∈ Ω ∧
      ∃ F : E n → E m, ContDiffOn ℝ k F Ω ∧ ∀ y : U, y.val ∈ Ω → F y = f y) :
    ∃ W : Set (E n), IsOpen W ∧ U ⊆ W ∧
      ∃ G : E n → E m, ContDiffOn ℝ k G W ∧ ∀ y : U, G y = f y := by
  classical
  choose Ω ho hx F hd he using h
  let W : Opens (E n) := ⟨⋃ i, Ω i, isOpen_iUnion ho⟩
  have sub : U ⊆ (W : Set (E n)) := fun x h => Set.mem_iUnion.mpr ⟨⟨x,h⟩, hx _⟩
  let t : W → Set (E m) := fun x => {z | ∀ h : x.val ∈ U, z = f ⟨x.val,h⟩}
  have cv : ∀ x, Convex ℝ (t x) := by
    intro x a ha b hb r s _ _ hrs h
    rw [ha h, hb h, ← add_smul, hrs, one_smul]
  have loc : ∀ x : W, ∃ V ∈ 𝓝 x, ∃ g : W → E m,
      ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E m) k g V ∧ ∀ y ∈ V, g y ∈ t y := by
    intro x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show x.val ∈ ⋃ i, Ω i from x.property)
    refine ⟨Subtype.val ⁻¹' Ω i, (ho i).preimage continuous_subtype_val |>.mem_nhds hi,
      fun y => F i y, ?_, fun y hy h => he i ⟨y.val,h⟩ hy⟩
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    exact (contMDiffAt_subtype_iff (U := W) (f := F i)).mpr
      ((hd i).contDiffAt ((ho i).mem_nhds hy)).contMDiffAt
  let _ : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, E n) cv loc
  let G : E n → E m := fun x => if h : x ∈ W then g ⟨x,h⟩ else 0
  have eq : (fun x : W => G x) = g := by
    funext x
    simp [G, x.property]
  refine ⟨W, W.isOpen, sub, G, ?_, fun y => (congrFun eq ⟨y,sub y.property⟩).trans
    (hg _ y.property)⟩
  apply ContMDiffOn.contDiffOn
  intro x h
  apply ContMDiffAt.contMDiffWithinAt
  apply (contMDiffAt_subtype_iff (U := W) (f := G) (x := ⟨x,h⟩)).mp
  rw [eq]
  exact g.contMDiff _

private theorem smooth {n m : ℕ} {U : Set (E n)} {f : U → E m}
    (h : IsSmooth U f) : HasNbhdSmoothExt U f :=
  glue (f := f) ⊤ (fun x => h x x.property)

theorem OMA.solution : type_of% @OMA.S_mo_222647_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨n,m,U,f,_,_,_,h,hn⟩
    apply hn
    obtain ⟨W,ho,hs,G,hd,he⟩ := glue (f := f) 0 (fun x => by
      obtain ⟨V,hv,hx,F,hF,he⟩ := h x x.property
      exact ⟨V,hv,hx,F,contDiffOn_zero.mpr hF,he⟩)
    exact ⟨W,ho,hs,G,hd.continuousOn,he⟩
  · rintro ⟨_,_,_,_,h,hn⟩
    exact hn (smooth h)
  · rintro ⟨_,_,_,_,h,hn,_⟩
    exact hn (smooth h)
