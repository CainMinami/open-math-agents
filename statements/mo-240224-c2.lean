-- corrects: mo-240224
import Mathlib

/-!
# Non-multiplicative Euler–Poincaré characteristics
https://mathoverflow.net/questions/240224

Count the closed points of degree < 3 over the two-element field. This is
the size of the low-degree set in B. Poonen, *Bertini theorems over finite
fields*, §2.1, Lemma 2.2, with cutoff 3. We count scheme points themselves,
each once, by testing whether they are images of a point over the quadratic
extension. No choice of an additive map out of a motivic measure is needed.

We use the presentation of the additive group of K₀(Var) by separated
finite type schemes with scissors for arbitrary closed subschemes. This
also presents the reduced version since cutting out the reduction leaves
the empty scheme, whose class is zero. Multiplication on generators is
fiber product. Its failure is tested on the square of the quadratic point.

As a further distinction, even an additive functional on the full product
of integer point-count targets cannot produce this invariant. This is an
integral assertion. Over the rationals the count can also be computed as
the mean of the two rational-point counts over the base and its quadratic
extension. A ban on every conceivable factorization would be impossible
since any additive invariant factors through the identity of K₀.
-/

namespace OMA.S_mo_240224_c2
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

abbrev E := GaloisField 2 2
abbrev base := Spec (.of (ZMod 2))
abbrev T := Spec (.of E)

structure Variety where
  X : Scheme.{0}
  p : X ⟶ base
  [sep : IsSeparated p]
  [qc : QuasiCompact p]
  [ft : LocallyOfFiniteType p]

def pt : Variety where
  X := base
  p := 𝟙 base

def quad : Variety where
  X := T
  p := Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) E))
  ft := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance

def product (A B : Variety) : Variety := by
  have hAs := A.sep
  have hAq := A.qc
  have hAt := A.ft
  have hBs := B.sep
  have hBq := B.qc
  have hBt := B.ft
  exact { X := pullback A.p B.p, p := pullback.fst A.p B.p ≫ A.p }

def relations : Set (FreeAbelianGroup Variety) :=
  {r | (∃ (A B : Variety) (i : A.X ⟶ B.X), IsIso i ∧ i ≫ B.p = A.p ∧
        r = FreeAbelianGroup.of A - FreeAbelianGroup.of B) ∨
    (∃ (A Z U : Variety) (i : Z.X ⟶ A.X) (j : U.X ⟶ A.X),
        IsClosedImmersion i ∧ IsOpenImmersion j ∧ i ≫ A.p = Z.p ∧ j ≫ A.p = U.p ∧
        Set.range j = (Set.range i)ᶜ ∧
        r = FreeAbelianGroup.of A - (FreeAbelianGroup.of Z + FreeAbelianGroup.of U))}

abbrev K₀ := FreeAbelianGroup Variety ⧸ AddSubgroup.closure relations

def cl (A : Variety) : K₀ := QuotientAddGroup.mk (FreeAbelianGroup.of A)

def low (X : Scheme.{0}) : Set X := Set.range (fun f : T ⟶ X => f default)

def pointCounts (A : Variety) (n : ℕ) : ℤ :=
  Nat.card (Spec (.of (GaloisField 2 (n + 1))) ⟶ A.X)

theorem main :
    ∃ χ : K₀ →+ ℤ,
      (∀ A : Variety, (low A.X).Finite ∧ χ (cl A) = ((low A.X).ncard : ℤ)) ∧
      χ (cl pt) = 1 ∧ χ (cl quad) = 1 ∧
      χ (cl (product quad quad)) ≠ χ (cl quad) * χ (cl quad) ∧
      (¬ ∃ (μ : K₀ →+ ℤ) (g : ℤ →+ ℤ), μ (cl pt) = 1 ∧
        (∀ A B, μ (cl (product A B)) = μ (cl A) * μ (cl B)) ∧
        χ = g.comp μ) ∧
      ¬ ∃ g : (ℕ → ℤ) →+ ℤ, ∀ A : Variety, χ (cl A) = g (pointCounts A) := by sorry

end
end OMA.S_mo_240224_c2
