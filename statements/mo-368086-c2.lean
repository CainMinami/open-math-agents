-- corrects: mo-368086
import Mathlib


namespace OMA.S_mo_368086_c2

abbrev Inner (H : Type) [Group H] : Subgroup (MulAut H) :=
  (MulAut.conj (G := H)).range

instance innerNormal (H : Type) [Group H] : (Inner H).Normal where
  conj_mem _ := by
    rintro ⟨h, rfl⟩ a
    refine ⟨a h, ?_⟩
    apply MulEquiv.ext
    intro x
    simp [MulAut.mul_apply, MulAut.inv_apply]

abbrev Outer (H : Type) [Group H] := MulAut H ⧸ Inner H

def abelianized (H : Type) [Group H] : MulAut H →* MulAut (Abelianization H) where
  toFun a := a.abelianizationCongr
  map_one' := by
    change (MulEquiv.refl H).abelianizationCongr = MulEquiv.refl (Abelianization H)
    exact abelianizationCongr_refl
  map_mul' a b := by
    apply MulEquiv.ext
    intro x
    refine QuotientGroup.induction_on x ?_
    intro h
    change Abelianization.of (a (b h)) = Abelianization.of (a (b h))
    rfl

def outerAction (H : Type) [Group H] : Outer H →* MulAut (Abelianization H) :=
  QuotientGroup.lift (Inner H) (abelianized H) (by
    rintro _ ⟨h, rfl⟩
    change abelianized H (MulAut.conj h) = 1
    apply MulEquiv.ext
    intro x
    refine QuotientGroup.induction_on x ?_
    intro y
    change Abelianization.of (h * y * h⁻¹) = Abelianization.of y
    simp [mul_assoc])

/-!
MathOverflow 368086, curious math guy. For any fixed transversal s of the
commutator subgroup D, test the action using only automorphisms of D and
choices of representatives t of the prescribed cosets. The first two laws
transport conjugation and the factor set of s. The last law checks a common
inner discrepancy on D and on the transversal for each pair of elements of G.
For finite groups these are finite searches and equality tests.
-/

abbrev D (H : Type) [Group H] := (Abelianization.of : H →* Abelianization H).ker

theorem main :
    ∀ (G H : Type) [Group G] [Group H] (_ : ∃ x y : H, x * y ≠ y * x)
      (ρ : G →* MulAut (Abelianization H))
      (s : Abelianization H → H) (_ : ∀ a, Abelianization.of (s a) = a),
      (∃ φ : G →* Outer H, (outerAction H).comp φ = ρ) ↔
      ∃ (u : G → MulAut (D H)) (t : G → Abelianization H → H),
        (∀ g a, Abelianization.of (t g a) = ρ g a) ∧
        (∀ g a (d e : D H), s a * d.val = e.val * s a →
          t g a * (u g d).val = (u g e).val * t g a) ∧
        (∀ g a b (d : D H), s a * s b = d.val * s (a * b) →
          t g a * t g b = (u g d).val * t g (a * b)) ∧
        ∀ g h, ∃ z : H,
          (∀ d, (u g (u h d)).val = z * (u (g * h) d).val * z⁻¹) ∧
          (∀ a (d : D H), t h a = d.val * s (ρ h a) →
            (u g d).val * t g (ρ h a) = z * t (g * h) a * z⁻¹) := by
  sorry

end OMA.S_mo_368086_c2
