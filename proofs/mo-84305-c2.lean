import OMAStatements.S_mo_84305_c2

open OMA.S_mo_84305_c2

private theorem represent {V : Type} (P : Setoid V) :
    ∃ f : V → V, ∀ x y, f x = f y ↔ P.r x y := by
  let q := Quotient.mk P
  refine ⟨fun x => (q x).out, fun x y => ?_⟩
  constructor
  · intro h
    have he : q x = q y := by
      rw [← Quotient.out_eq (q x), ← Quotient.out_eq (q y)]
      exact congrArg q h
    exact Quotient.exact he
  · intro h
    exact congrArg Quotient.out (show q x = q y from Quotient.sound h)

private theorem cost_eq {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (P : Setoid V) [DecidableRel P.r] (f : V → V)
    (h : ∀ x y, f x = f y ↔ P.r x y) : cost E f = loss E P.r := by
  unfold cost loss
  congr 1 <;> apply congrArg Finset.card <;> ext e <;> simp only [Finset.mem_filter, h]

theorem OMA.solution : type_of% @OMA.S_mo_84305_c2.main := by
  intro V _ _ E
  let S := Finset.univ.image (cost E)
  have hs : S.Nonempty := ⟨cost E id, Finset.mem_image_of_mem _ (Finset.mem_univ id)⟩
  have mem (f : V → V) : f ∈ cluster E ↔ cost E f = S.min' hs := by
    simp only [cluster, Finset.mem_filter, Finset.mem_univ, true_and, S]
  obtain ⟨g, _, hg⟩ := Finset.mem_image.mp (Finset.min'_mem S hs)
  refine ⟨⟨g, (mem g).mpr hg⟩, ?_⟩
  intro P inst
  constructor
  · rintro ⟨f, hf, h⟩ Q instQ
    obtain ⟨k, hk⟩ := represent Q
    rw [← cost_eq E P f h, ← cost_eq E Q k hk, (mem f).mp hf]
    exact Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  · intro opt
    obtain ⟨f, hf⟩ := represent P
    refine ⟨f, (mem f).mpr (le_antisymm ?_ ?_), hf⟩
    · rw [cost_eq E P f hf, ← hg]
      let _ : DecidableRel (Setoid.ker g).r := fun x y => decEq (g x) (g y)
      exact opt (Setoid.ker g)
    · exact Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ f))
