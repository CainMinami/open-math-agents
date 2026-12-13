import Mathlib

/-!
# Semicontinuity for restrictions of torsion-free sheaves

Source: https://mathoverflow.net/questions/312562
Credit: @SirMacke

We work in one fixed universe with a smooth integral projective variety over a field. A linear system of
effective divisors is given by a basis of sections of an invertible sheaf.
The Cartier condition is imposed after field extension, so every projective
parameter gives a divisor. It implies linear independence. Base points and
fixed components are allowed.

Both assertions are local on the parameter space. We use the standard affine
chart where the first coefficient is one. Quantifying over ordered bases
includes every chart, by reordering. The incidence subscheme is specified by
its ideal, so the fibers retain their scheme structure. The first assertion
uses global sections on each fiber over its own residue field. The second
tests flatness of the pulled back sheaf on affine opens.
-/

namespace OMA.S_mo_312562

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} {n : ℕ}

noncomputable abbrev projectiveSpace (k : Type u) [Field k] (m : ℕ) : Scheme.{u} :=
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) :=
    MvPolynomial.gradedAlgebra
  Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)

noncomputable def projection (k : Type u) [Field k] (m : ℕ) :
    projectiveSpace k m ⟶ Spec (.of k) := by
  let A := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k
  letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
  let c : k →+* A 0 := (GradedRing.projZeroRingHom' A).comp MvPolynomial.C
  exact Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom c)

def projective (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (m : ℕ) (j : X ⟶ projectiveSpace k m), IsClosedImmersion j ∧ j ≫ projection k m = f

def torsionFree (E : X.Modules) : Prop :=
  ∀ (U : X.Opens) (a : Γ(X, U)) (v : Γ(E, U)), a ≠ 0 → a • v = 0 → v = 0

/-- On an affine open trivializing the line bundle, write the sections in one frame. -/
def coordinates (L : X.Modules) (s : Fin (n+1) → Γ(L, ⊤)) (U : X.Opens)
    (b : Fin (n+1) → Γ(X, U)) : Prop :=
  ∃ e : Γ(L, U), Function.Bijective (fun r : Γ(X, U) => r • e) ∧
    ∀ i, L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (s i) = b i • e

/-- No nonzero linear combination vanishes identically on a component
after scalar extension. Use the non-zero-divisor test in each trivialization. -/
def divisors (f : X ⟶ Spec (.of k)) (U : X.Opens) (b : Fin (n+1) → Γ(X, U)) : Prop :=
  ∀ (K : Type u) [Field K] (g : Spec (.of K) ⟶ Spec (.of k))
      (c : Fin (n+1) → K), c ≠ 0 →
    let p := pullback.fst f g
    let q := pullback.snd f g
    let W := p ⁻¹ᵁ U
    let a : Γ(pullback f g, W) := ∑ i,
      q.appLE ⊤ W (by exact le_top) ((Scheme.ΓSpecIso (.of K)).inv (c i)) * p.app U (b i)
    Function.Injective (fun r : Γ(pullback f g, W) => a * r)

noncomputable abbrev chart (k : Type u) [Field k] (n : ℕ) :=
  Spec (CommRingCat.of (MvPolynomial (Fin n) k))

noncomputable def base (k : Type u) [Field k] (n : ℕ) : chart k n ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom MvPolynomial.C)

/-- Local equation s₀ + ∑ Tᵢ sᵢ₊₁ on X times the coefficient chart. -/
noncomputable def equation (f : X ⟶ Spec (.of k)) (U : X.Opens)
    (b : Fin (n+1) → Γ(X, U)) :
    Γ(pullback f (base k n), pullback.fst f (base k n) ⁻¹ᵁ U) :=
  let p := pullback.fst f (base k n)
  let q := pullback.snd f (base k n)
  p.app U (b 0) + ∑ i : Fin n,
    q.appLE ⊤ (p ⁻¹ᵁ U) (by exact le_top)
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) k))).inv (MvPolynomial.X i)) *
    p.app U (b i.succ)

def incidence (f : X ⟶ Spec (.of k)) (L : X.Modules) (s : Fin (n+1) → Γ(L, ⊤))
    {Z : Scheme.{u}} (j : Z ⟶ pullback f (base k n)) : Prop :=
  IsClosedImmersion j ∧ L.IsQuasicoherent ∧
  ∀ x : X, ∃ (U : X.Opens) (b : Fin (n+1) → Γ(X, U)),
    x ∈ U ∧ IsAffineOpen U ∧ coordinates L s U b ∧ divisors f U b ∧
    RingHom.ker (j.app (pullback.fst f (base k n) ⁻¹ᵁ U)).hom =
      Ideal.span {equation f U b}

def flatOver {B Z : Scheme.{u}} (q : Z ⟶ B) (F : Z.Modules) : Prop :=
  ∀ (U : Z.Opens) (V : B.Opens) (h : U ≤ q ⁻¹ᵁ V), IsAffineOpen U → IsAffineOpen V →
    letI := Module.compHom Γ(F, U) (q.appLE V U h).hom
    Module.Flat Γ(B, V) Γ(F, U)

noncomputable def hZero {B Z : Scheme.{u}} (q : Z ⟶ B) (F : Z.Modules) (y : B) : ℕ :=
  let G := (Scheme.Modules.pullback (q.fiberι y)).obj F
  let r := (Scheme.ΓSpecIso (B.residueField y)).inv ≫ (q.fiberToSpecResidueField y).appTop
  letI := Module.compHom Γ(G, ⊤) r.hom
  Module.finrank (B.residueField y) Γ(G, ⊤)

theorem main :
    ∀ (k : Type) [Field k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)),
      IsIntegral X → Smooth f → projective f →
      ∀ (E : X.Modules), E.IsQuasicoherent →
      (∀ U : X.Opens, IsAffineOpen U → Module.Finite Γ(X, U) Γ(E, U)) → torsionFree E →
      ∀ (n : ℕ) (L : X.Modules) (s : Fin (n+1) → Γ(L, ⊤))
        (Z : Scheme.{0}) (j : Z ⟶ pullback f (base k n)), incidence f L s j →
        let p := j ≫ pullback.fst f (base k n)
        let q := j ≫ pullback.snd f (base k n)
        let F := (Scheme.Modules.pullback p).obj E
        UpperSemicontinuous (hZero q F) ∧ flatOver q F := by
  sorry

end OMA.S_mo_312562
