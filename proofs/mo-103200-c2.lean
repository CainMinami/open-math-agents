import OMAStatements.S_mo_103200_c2

open CategoryTheory MonoidalCategory OMA.S_mo_103200_c2

private theorem descentAtPoint (C : Type) [Category.{0} C] : IsStackAtPoint C := by
  intro U I V f cover
  rw [GrothendieckTopology.bot_covering] at cover
  have hid : Sieve.ofArrows V f (𝟙 U) := by rw [cover]; trivial
  obtain ⟨W, _, g, hg, _⟩ := hid
  obtain ⟨i, _⟩ := Presieve.ofArrows_surj f g hg
  constructor
  · intro X Y a ha
    exact ⟨a i, ha i, fun b hb => hb i⟩
  · intro X e he
    exact ⟨X i, e i, he i⟩

private instance : SymmetricCategory (Discrete ℕ) where
  braiding X Y := Discrete.eqToIso (Nat.add_comm X.as Y.as)
  braiding_naturality_right := by intros; exact Subsingleton.elim _ _
  braiding_naturality_left := by intros; exact Subsingleton.elim _ _
  hexagon_forward := by intros; exact Subsingleton.elim _ _
  hexagon_reverse := by intros; exact Subsingleton.elim _ _
  symmetry := by intros; exact Subsingleton.elim _ _

theorem OMA.solution : type_of% @OMA.S_mo_103200_c2.main := by
  refine ⟨Discrete ℕ, inferInstance, inferInstance, inferInstance,
    descentAtPoint _, fun f => by infer_instance, ?_⟩
  intro h
  obtain ⟨Y, ⟨e⟩⟩ := h.2.2.1 (Discrete.mk 1)
  have he : 1 + Y.as = 0 := Discrete.eq_of_hom e.hom
  omega
