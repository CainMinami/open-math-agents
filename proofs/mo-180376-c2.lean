import OMAStatements.S_mo_180376_c2

open OMA.S_mo_180376_c2

theorem OMA.solution : type_of% @OMA.S_mo_180376_c2.main := by
  intro A B _ _ _
  have swap (p q : A × B) : op p q = op q p := by
    simp only [op, add_comm, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨{ act := fun x b => b • x
              unit := fun x => one_smul B x
              comp := fun x b c => by rw [mul_comm, mul_smul]
              zero := fun b => smul_zero b
              add := fun x y b => smul_add b x y
              commute := fun x b c => by rw [← mul_smul, mul_comm, mul_smul] },
            fun _ _ => rfl, rfl⟩
  · intro r
    constructor
    · intro h x b
      simpa only [twoSided, smul_zero, r.zero, add_zero, zero_add] using
        congrArg Prod.fst (h (x, 1) (0, b))
    · intro h p q
      simpa only [twoSided, h, op] using swap p q
  · have left (p : A × B) : op (0, 1) p = p := by simp [op]
    let P : CommMonoid (A × B) :=
      { one := (0, 1)
        mul := op
        one_mul := left
        mul_one := fun p => (swap _ _).trans (left p)
        mul_comm := swap
        mul_assoc := by
          intro p q s
          change op (op p q) s = op p (op q s)
          simp only [op, smul_add, ← mul_smul, mul_assoc, add_assoc]
          simp only [mul_comm] }
    refine ⟨P, rfl, rfl, ?_⟩
    intro X _ f d
    constructor
    · rintro ⟨e, law⟩
      refine ⟨{ toFun := fun x => (d x, f x)
                map_one' := Prod.ext e (map_one f)
                map_mul' := fun x y => Prod.ext (law x y) (map_mul f x y) },
              ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
      intro g hg
      exact MonoidHom.ext fun x => Prod.ext (hg.2 x) (hg.1 x)
    · rintro ⟨h, ⟨hf, hd⟩, _⟩
      constructor
      · rw [← hd, map_one]
        rfl
      · intro x y
        rw [← hd, map_mul, ← hf, ← hf, ← hd, ← hd]
        rfl
