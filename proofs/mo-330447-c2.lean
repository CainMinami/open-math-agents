import OMAStatements.S_mo_330447_c2

open OMA.S_mo_330447_c2

variable {R : Type} [Ring R] {G : Set (ModuleCat.{0} R)}

private theorem image_le (A : G) {M : ModuleCat.{0} R} (f : A.val →ₗ[R] M) :
    LinearMap.range f ≤ Trace G M :=
  le_iSup_of_le A (le_iSup_of_le f le_rfl)

theorem OMA.solution : type_of% @OMA.S_mo_330447_c2.main := by
  intro R inst τ
  constructor
  · intro h
    let s : Choices R := fun i =>
      ⟨τ (ModuleCat.of R (R ⧸ i.val)), h.2.2 _ i.property⟩
    let P : Set (ModuleCat.{0} R) := {M | τ M = ⊤}
    refine ⟨s, P, ?_⟩
    funext M
    apply le_antisymm
    · let A : Generators s P := ⟨ModuleCat.of R (τ M), Or.inl (h.2.1 M)⟩
      intro x hx
      exact image_le A (M := M) (τ M).subtype ⟨⟨x, hx⟩, rfl⟩
    · apply iSup_le
      intro A
      have ha : τ A.val = ⊤ := by
        rcases A with ⟨B, hb | ⟨i, rfl⟩⟩
        · exact hb
        · exact h.2.1 (ModuleCat.of R (R ⧸ i.val))
      apply iSup_le
      intro f
      rintro _ ⟨x, rfl⟩
      exact h.1 (M := A.val) (N := M) f ⟨x, by rw [ha]; trivial, rfl⟩
  · rintro ⟨s, P, rfl⟩
    let G := Generators s P
    refine ⟨?_, ?_, ?_⟩
    · intro M N f
      apply (Submodule.map_le_iff_le_comap).mpr
      apply iSup_le
      intro A
      apply iSup_le
      intro g
      rintro _ ⟨x, rfl⟩
      exact image_le A (M := N) (f.comp g) ⟨x, rfl⟩
    · intro M
      let T := Trace G M
      let B := ModuleCat.of R T
      have ht : T ≤ (Trace G B).map T.subtype := by
        apply iSup_le
        intro A
        apply iSup_le
        intro f
        rintro _ ⟨x, rfl⟩
        let g : A.val →ₗ[R] B := f.codRestrict T (fun y => image_le A (M := M) f ⟨y, rfl⟩)
        exact ⟨g x, image_le A (M := B) g ⟨x, rfl⟩, rfl⟩
      apply top_unique
      intro x _
      obtain ⟨y, hy, he⟩ := ht x.property
      exact (show y = x from Subtype.ext he) ▸ hy
    · intro M hM
      obtain ⟨x, hx⟩ := exists_ne (0 : M)
      let f : R →ₗ[R] M := (LinearMap.id : R →ₗ[R] R).smulRight x
      have hf : f 1 ≠ 0 := by simpa [f] using hx
      let e := f.quotKerEquivRange
      have hn : Nontrivial (R ⧸ LinearMap.ker f) := by
        have : Nontrivial (LinearMap.range f) :=
          ⟨⟨⟨f 1, 1, rfl⟩, 0, fun h => hf (congrArg Subtype.val h)⟩⟩
        exact e.symm.injective.nontrivial
      let i : CyclicIndex R := ⟨LinearMap.ker f, hn⟩
      let S := (s i).val
      let A : G := ⟨ModuleCat.of R S, Or.inr ⟨i, rfl⟩⟩
      let g : A.val →ₗ[R] M := (LinearMap.range f).subtype.comp (e.toLinearMap.comp S.subtype)
      have hg : Function.Injective g :=
        (LinearMap.range f).subtype_injective.comp (e.injective.comp S.subtype_injective)
      intro hz
      apply (s i).property
      apply bot_unique
      intro y hy
      have hm : g ⟨y, hy⟩ ∈ Trace (Generators s P) M :=
        image_le A (M := M) g ⟨⟨y, hy⟩, rfl⟩
      rw [hz, Submodule.mem_bot] at hm
      have he : (⟨y, hy⟩ : S) = 0 := hg (hm.trans (map_zero g).symm)
      rw [Submodule.mem_bot]
      exact congrArg Subtype.val he
