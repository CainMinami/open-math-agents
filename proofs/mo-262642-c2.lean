import OMAStatements.S_mo_262642_c2

open CategoryTheory OMA.S_mo_262642_c2

theorem OMA.solution : type_of% @OMA.S_mo_262642_c2.main := by
  intro C inst
  have packed (A B X Y : C) (f : A ⟶ B) (g : X ⟶ Y) :
      pack f = pack g ↔ A = X ∧ B = Y ∧ HEq f g := by
    constructor
    · intro h
      obtain rfl : A = X := congrArg Sigma.fst h
      obtain rfl : B = Y := congrArg (fun u : Total C => u.2.1) h
      exact ⟨rfl, rfl, (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2⟩
    · rintro ⟨rfl, rfl, h⟩
      rw [eq_of_heq h]
  refine ⟨packed, ?_, ?_, ?_, ?_, ?_⟩
  · intro T A B f g
    constructor
    · intro h x
      obtain ⟨y, hy, he⟩ := h (pack x) ⟨rfl, rfl⟩
      obtain rfl : y = x := eq_of_heq ((packed _ _ _ _ _ _).mp hy).2.2
      exact eq_of_heq ((packed _ _ _ _ _ _).mp he).2.2
    · rintro h ⟨U, V, x⟩ ht
      change U = T ∧ V = A at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨x, rfl, by rw [h x]⟩
  · intro A B X Y i j
    constructor
    · rintro ⟨e⟩
      exact ⟨i.symm ≪≫ e ≪≫ j⟩
    · rintro ⟨e⟩
      exact ⟨i ≪≫ e ≪≫ j.symm⟩
  · constructor
    · intro h A B i
      exact (h (Iso.refl A) i).mp rfl
    · intro h A B X Y i j
      rw [h A X i, h B Y j]
  · refine { essSurj := ⟨?_⟩ }
    intro A
    exact ⟨(⟨A, false⟩ : C × Bool), ⟨Iso.refl A⟩⟩
  · intro A
    let X : Copies C := (A, false)
    let Y : Copies C := (A, true)
    have i : X ≅ Y := InducedCategory.isoMk (Iso.refl A)
    have ne : X ≠ Y := by
      intro h
      have bad : false = true := congrArg (Prod.snd : C × Bool → Bool) h
      cases bad
    refine ⟨X, Y, rfl, rfl, ⟨i⟩, ne, ?_⟩
    rintro ⟨R, hr, he⟩
    exact ne ((he X Y).mp ((hr (Iso.refl X) i).mp ((he X X).mpr rfl)))
