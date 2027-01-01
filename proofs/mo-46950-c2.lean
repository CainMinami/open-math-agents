import OMAStatements.S_mo_46950_c2

open OMA.S_mo_46950_c2 MonoidAlgebra

private noncomputable def recover (R G : Type) [Ring R] [Nontrivial R] [Group G] :
    ↥(normalized (augmentation R G) weight) ≃* G := by
  have h : {x : MonoidAlgebra R G | augmentation R G x = 1 ∧ weight x = 1} =
      (↑(MonoidHom.mrange (of R G)) : Set (MonoidAlgebra R G)) := by
    ext x
    change (_ ∧ _) ↔ ∃ g, of R G g = x
    constructor
    · rintro ⟨ha, hw⟩
      obtain ⟨g, b, _, hb⟩ := Finsupp.card_support_eq_one'.mp hw
      have hx : x = single g b := coeff_injective hb
      subst x
      have : b = 1 := by simpa [augmentation] using ha
      subst b
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      change augmentation R G (single g 1) = 1 ∧ weight (single g (1 : R)) = 1
      exact ⟨by simp [augmentation], Finsupp.card_support_eq_one'.mpr ⟨g, 1, one_ne_zero, rfl⟩⟩
  unfold normalized
  rw [h, Submonoid.closure_eq]
  exact (MulEquiv.ofBijective (of R G).mrangeRestrict
    ⟨fun _ _ he => of_injective (congrArg Subtype.val he),
      (of R G).mrangeRestrict_surjective⟩).symm

private theorem trivialRing (R : Type) [Ring R] [Subsingleton R] (M : Type) [Monoid M] :
    Subsingleton (MonoidAlgebra R M) :=
  ⟨fun _ _ => coeff_injective (Finsupp.ext fun _ => Subsingleton.elim _ _)⟩

theorem OMA.solution : type_of% @OMA.S_mo_46950_c2.main := by
  intro R I _ _ G _
  unfold rebuild
  cases subsingleton_or_nontrivial R with
  | inr h =>
    exact ⟨mapDomainRingEquiv R (MulEquiv.piCongrRight fun i => recover R (G i))⟩
  | inl h =>
    let _ : ∀ (M : Type) [Monoid M], Subsingleton (MonoidAlgebra R M) := trivialRing R
    exact ⟨{ toFun := fun _ => 0
             invFun := fun _ => 0
             left_inv := fun _ => Subsingleton.elim _ _
             right_inv := fun _ => Subsingleton.elim _ _
             map_add' := fun _ _ => Subsingleton.elim _ _
             map_mul' := fun _ _ => Subsingleton.elim _ _ }⟩
