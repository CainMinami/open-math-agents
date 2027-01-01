-- corrects: mo-219896
import Mathlib

/-!
# Computing first homology on a small generating set
https://mathoverflow.net/questions/219896

For H = G and H = G/N, enumerate cycles supported on a generating set
of size at most log_p |H|. Identify two such cycles exactly when their
difference is in the image of the second bar differential. Addition of
representatives then computes the group law. For |G| = p^5 and |N| = p^r
this requires at most five and 5-r coefficient positions respectively.
-/

namespace OMA.S_mo_219896_c2

variable {G : Type} [Group G]

/-- Conjugation by G on the abelianization of N, viewed as a ℤ-linear representation. -/
def conjRep (N : Subgroup G) [N.Normal] :
    Representation ℤ G (Additive (Abelianization N)) where
  toFun g :=
    (Abelianization.map (MulAut.conjNormal (H := N) g).toMonoidHom).toAdditive.toIntLinearMap
  map_one' := by
    ext a
    change Additive.ofMul (Abelianization.map (MulAut.conjNormal (H := N) 1).toMonoidHom a.toMul) = a
    rw [map_one]
    change Additive.ofMul (Abelianization.map (MonoidHom.id N) a.toMul) = a
    simp
  map_mul' g h := by
    ext a
    change Additive.ofMul
        (Abelianization.map (MulAut.conjNormal (H := N) (g * h)).toMonoidHom a.toMul) =
      Additive.ofMul
        (Abelianization.map (MulAut.conjNormal (H := N) g).toMonoidHom
          (Abelianization.map (MulAut.conjNormal (H := N) h).toMonoidHom a.toMul))
    rw [map_mul, Abelianization.map_map_apply]
    rfl

/-- The same coefficient action factored through G ⧸ N, since inner automorphisms
of N act trivially on its abelianization. -/
def quotientConjRep (N : Subgroup G) [N.Normal] :
    Representation ℤ (G ⧸ N) (Additive (Abelianization N)) :=
  QuotientGroup.lift N (conjRep N) (by
    intro g hg
    change conjRep N g = 1
    ext a
    change Additive.ofMul
      (Abelianization.map (MulAut.conjNormal (H := N) g).toMonoidHom a.toMul) = a
    let n : N := ⟨g, hg⟩
    change Additive.ofMul
      (Abelianization.map (MulAut.conjNormal (H := N) (n : G)).toMonoidHom a.toMul) = a
    rw [MulAut.conjNormal_val]
    have ha : ∀ x : Abelianization N,
        Abelianization.map (MulAut.conj n).toMonoidHom x = x := by
      rintro ⟨x⟩
      change Abelianization.map (MulAut.conj n).toMonoidHom (Abelianization.of x) =
        Abelianization.of x
      rw [Abelianization.map_of]
      change Abelianization.of (n * x * n⁻¹) = Abelianization.of x
      simp [mul_comm (Abelianization.of n), mul_assoc]
    rw [ha]
    rfl)

open groupHomology

/-- A finite description of H₁ by representatives and relations, with an order bound. -/
def smallPresentation {H : Type} [Group H] (p : ℕ) (A : Rep ℤ H) : Prop :=
  Finite (H1 A) ∧
  Nat.card (H1 A) ≤ Nat.card A ^ Nat.log p (Nat.card H) ∧
  ∃ S : Finset H, S.card ≤ Nat.log p (Nat.card H) ∧
    Subgroup.closure (S : Set H) = ⊤ ∧
    (∀ z : H1 A, ∃ x : cycles₁ A, (∀ g ∉ S, x.val g = 0) ∧ H1π A x = z) ∧
    (∀ x y : cycles₁ A, H1π A x = H1π A y ↔
      ∃ b : H × H →₀ A, d₂₁ A b = x.val - y.val)

theorem main :
    ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → IsPGroup p G →
    ∀ (N : Subgroup G) [N.Normal],
      smallPresentation p (Rep.of (conjRep N)) ∧
      smallPresentation p (Rep.of (quotientConjRep N)) := by sorry

end OMA.S_mo_219896_c2
