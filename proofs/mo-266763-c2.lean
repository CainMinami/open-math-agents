import OMAStatements.S_mo_266763_c2

open OMA.S_mo_266763_c2
open scoped Manifold ContDiff Topology

theorem OMA.solution : type_of% @OMA.S_mo_266763_c2.main := by
  classical
  intro k V B _ _ _ _ _ _ _ m
  have constant (c : Grass k m) : SmoothField V (Set.univ : Set B) (fun _ => c) :=
    fun L _ _ => contMDiffAt_const (c := L c)
  have criterion (x : B) : Function.Bijective
      (fun f : {f : B → Grass k m // SmoothField V Set.univ f} => f.val x) ↔
      ∀ f : B → Grass k m, SmoothField V Set.univ f → ∀ y, f y = f x := by
    constructor
    · intro h f hf y
      have e := h.1 (a₁ := ⟨f, hf⟩) (a₂ := ⟨_, constant (f x)⟩) rfl
      exact congrFun (congrArg Subtype.val e) y
    · intro h
      refine ⟨?_, fun c => ⟨⟨_, constant c⟩, rfl⟩⟩
      intro f g e
      exact Subtype.ext (funext fun y =>
        (h f.val f.property y).trans (e.trans (h g.val g.property y).symm))
  refine ⟨?_, ?_, criterion, fun h x => (criterion x).2 fun f _ y =>
    congrArg f (h.elim y x)⟩
  · intro ι _ b U _ f
    constructor
    · intro hf
      refine ⟨fun i => b.coord i ∘ f, ⟨fun i => hf (b.coord i), fun x => b.sum_repr (f x)⟩, ?_⟩
      intro a ha
      funext i x
      change a i x = b.coord i (f x)
      rw [← ha.2 x, map_sum]
      simp [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    · rintro ⟨a, ⟨ha, he⟩, _⟩ L x hx
      have eq : L ∘ f = fun y => ∑ i, a i y * L (b i) := by
        funext y
        simp only [Function.comp_apply, ← he y, map_sum, map_smul, smul_eq_mul]
      rw [eq]
      exact ContMDiffAt.sum (f := fun i y => a i y * L (b i))
        fun i _ => (ha i x hx).mul contMDiffAt_const
  · intro ι U ho f hf hc
    let g := fun x : B => if h : ∃ i, x ∈ U i then f h.choose x else 0
    have hg (i : ι) : Set.EqOn g (f i) (U i) := by
      intro x hx
      have h : ∃ j, x ∈ U j := ⟨i, hx⟩
      unfold g
      rw [dif_pos h]
      exact hc _ i ⟨h.choose_spec, hx⟩
    refine ⟨g, ?_, hg, ?_⟩
    · intro L x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      apply (hf i L x hi).congr_of_eventuallyEq
      filter_upwards [(ho i).mem_nhds hi] with y hy
      exact congrArg L (hg i hy)
    · intro h hh x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact (hh i hi).trans (hg i hi).symm
