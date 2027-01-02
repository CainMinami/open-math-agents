import FormalConjectures.Wikipedia.InverseGalois

namespace OMA.R_InverseGalois_inverse_galois_problem_R4

/-- Base case of the Inverse Galois Problem: every finite group of order `1` (in `Type 0`)
is realizable as a Galois group over `ℚ`. -/
def H1 : Prop :=
  ∀ (G : Type) [Fintype G] [Group G], Fintype.card G = 1 → InverseGalois.IsRealizable ℚ G

/-- The Inverse Galois Problem for nontrivial finite groups (in `Type 0`, order at least `2`). -/
def H2 : Prop :=
  ∀ (G : Type) [Fintype G] [Group G], 2 ≤ Fintype.card G → InverseGalois.IsRealizable ℚ G

theorem main : H1 → H2 → type_of% @InverseGalois.inverse_galois_problem := by
  intro h1 h2 G _ _
  classical
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  let φ : G →* Equiv.Perm (Fin (Fintype.card G)) :=
    { toFun := fun g => (e.symm.trans (Equiv.mulLeft g)).trans e
      map_one' := by
        ext i
        simp
      map_mul' := fun g₁ g₂ => by
        ext i
        simp [mul_assoc] }
  have hφ_inj : Function.Injective φ := by
    intro g₁ g₂ h
    have h1' := Equiv.congr_fun h (e 1)
    have h2' : e (g₁ * 1) = e (g₂ * 1) := by simpa [φ] using h1'
    simpa using e.injective h2'
  let eH : G ≃* φ.range := MulEquiv.ofBijective φ.rangeRestrict
    ⟨fun a b hab => hφ_inj (congrArg Subtype.val hab), φ.rangeRestrict_surjective⟩
  have hcard : Fintype.card φ.range = Fintype.card G :=
    Fintype.card_congr eH.toEquiv.symm
  have hpos : 1 ≤ Fintype.card φ.range := by
    rw [hcard]
    exact Fintype.card_pos_iff.mpr ⟨1⟩
  have hrealH : InverseGalois.IsRealizable ℚ φ.range := by
    by_cases hle1 : Fintype.card φ.range = 1
    · exact h1 φ.range hle1
    · exact h2 φ.range (by omega)
  obtain ⟨r⟩ := hrealH.exists_realization
  exact ⟨⟨{
    L := r.L
    to_field := r.to_field
    to_algebra := r.to_algebra
    to_isGalois := r.to_isGalois
    iso := eH.trans r.iso
  }⟩⟩

end OMA.R_InverseGalois_inverse_galois_problem_R4
