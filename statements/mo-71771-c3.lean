-- corrects: mo-71771-c2
import Mathlib

/-! # Explicit algebraic variety descriptions of GL(2, ℂ)/S₃, SL(2, ℂ)/A₃, and GL(n, ℂ)/Γ, SL(n, ℂ)/Γ

Source: https://mathoverflow.net/questions/71771

The previous edition `mo-71771-c2` only proved the general background fact that the
right-invariant subalgebra of a finite subgroup of `GL(n, ℂ)` yields a finite affine
quotient separating cosets, without treating `S₃`, `SL(n, ℂ)`, explicit defining equations,
or an explicit algebraic identification of the quotient variety `GL(2, ℂ)/S₃`.

This corrected statement retains the general affine quotient theorem for both `GL(n, ℂ)/Γ`
(adapted from `mo-71771-c2`) and `SL(n, ℂ)/Γ`, and provides the complete explicit
algebraic variety identification for the target examples:
1. A faithful 2-dimensional representation `S₃ ↪ GL(2, ℂ)` (the standard representation)
   exists, and for every faithful embedding `ρ : S₃ ↪ GL(2, ℂ)`, the invariant ring
   `ℂ[GL(2, ℂ)]^{ρ(S₃)}` is isomorphic as a `ℂ`-algebra to
   `ℂ[X₀, X₁, X₂, X₃, T] / (T · D(X₀, X₁, X₂, X₃) - 1)`,
   where `D(X₀, X₁, X₂, X₃) = (X₀X₃ - X₁X₂)² - 4(X₀X₂ - X₁²)(X₁X₃ - X₂²)` is the reduced
   discriminant of the binary cubic `X₀s³ + 3X₁s²t + 3X₂st² + X₃t³`. Equivalently,
   `GL(2, ℂ)/S₃` is isomorphic as an affine algebraic variety to the principal open subset
   `𝔸⁴_ℂ \ {D = 0}` of non-degenerate binary cubics, and the induced regular map
   `GL(2, ℂ) → {x ∈ ℂ⁴ | D(x) ≠ 0}` is surjective with fibers equal to the right
   `ρ(S₃)`-cosets.
2. `S₃` admits no faithful embedding into `SL(2, ℂ)`.
3. For the determinant-one subgroup `A₃ = S₃ ∩ SL(2, ℂ)`: a faithful embedding
   `A₃ ↪ SL(2, ℂ)` exists, and for every faithful embedding `ρ : A₃ ↪ SL(2, ℂ)`, the
   invariant ring `ℂ[SL(2, ℂ)]^{ρ(A₃)}` is isomorphic as a `ℂ`-algebra to
   `ℂ[X₀, X₁, X₂, X₃] / (D(X₀, X₁, X₂, X₃) - 1)`, identifying `SL(2, ℂ)/A₃` with the
   affine hypersurface `{x ∈ ℂ⁴ | D(x) = 1}`, with the induced regular map surjective and
   having fibers equal to the right `ρ(A₃)`-cosets.
-/

namespace OMA.S_mo_71771_c3
noncomputable section

abbrev GLC (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℂ
abbrev SLC (n : ℕ) := Matrix.SpecialLinearGroup (Fin n) ℂ

def entryGL {n : ℕ} (i j : Fin n) (x : GLC n) : ℂ := x.val i j
def entrySL {n : ℕ} (i j : Fin n) (x : SLC n) : ℂ := x.val i j

def generatorsGL (n : ℕ) : Set (GLC n → ℂ) :=
  Set.range (fun p : Fin n × Fin n => entryGL p.1 p.2) ∪
  Set.range (fun p : Fin n × Fin n => fun x : GLC n => entryGL p.1 p.2 x⁻¹)

def generatorsSL (n : ℕ) : Set (SLC n → ℂ) :=
  Set.range (fun p : Fin n × Fin n => entrySL p.1 p.2)

def regularGL (n : ℕ) : Subalgebra ℂ (GLC n → ℂ) :=
  Algebra.adjoin ℂ (generatorsGL n)

def regularSL (n : ℕ) : Subalgebra ℂ (SLC n → ℂ) :=
  Algebra.adjoin ℂ (generatorsSL n)

def invariantsGL {n : ℕ} (H : Subgroup (GLC n)) : Subalgebra ℂ (regularGL n) where
  carrier := {f | ∀ (x : GLC n) (h : H), f.val (x * h.val) = f.val x}
  algebraMap_mem' _ _ _ := rfl
  add_mem' := fun hf hg x h => congrArg₂ (· + ·) (hf x h) (hg x h)
  mul_mem' := fun hf hg x h => congrArg₂ (· * ·) (hf x h) (hg x h)

def invariantsSL {n : ℕ} (H : Subgroup (SLC n)) : Subalgebra ℂ (regularSL n) where
  carrier := {f | ∀ (x : SLC n) (h : H), f.val (x * h.val) = f.val x}
  algebraMap_mem' _ _ _ := rfl
  add_mem' := fun hf hg x h => congrArg₂ (· + ·) (hf x h) (hg x h)
  mul_mem' := fun hf hg x h => congrArg₂ (· * ·) (hf x h) (hg x h)

/-- Reduced discriminant of the binary cubic `X₀s³ + 3X₁s²t + 3X₂st² + X₃t³`. -/
def discPoly : MvPolynomial (Fin 4) ℂ :=
  (MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2) ^ 2 -
    4 * (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2) *
      (MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 2 ^ 2)

def discEval (x : Fin 4 → ℂ) : ℂ := MvPolynomial.eval x discPoly

def discPoly5 : MvPolynomial (Fin 5) ℂ :=
  MvPolynomial.rename Fin.castSucc discPoly

/-- Coordinate ring of the principal open variety `𝔸⁴_ℂ \ {D = 0}` of non-degenerate binary cubics. -/
abbrev BinaryCubicOpenRing :=
  MvPolynomial (Fin 5) ℂ ⧸
    Ideal.span ({MvPolynomial.X 4 * discPoly5 - 1} : Set (MvPolynomial (Fin 5) ℂ))

/-- Coordinate ring of the unit-discriminant hypersurface `{D = 1} ⊂ 𝔸⁴_ℂ`. -/
abbrev BinaryCubicUnitDiscRing :=
  MvPolynomial (Fin 4) ℂ ⧸
    Ideal.span ({discPoly - 1} : Set (MvPolynomial (Fin 4) ℂ))

theorem main :
    (∃ ρ : Equiv.Perm (Fin 3) →* GLC 2, Function.Injective ρ) ∧
    (∀ ρ : Equiv.Perm (Fin 3) →* GLC 2, Function.Injective ρ →
      ∃ e : BinaryCubicOpenRing ≃ₐ[ℂ] invariantsGL ρ.range,
        let Φ : GLC 2 → Fin 4 → ℂ := fun g i =>
          (e (Ideal.Quotient.mk _ (MvPolynomial.X i.castSucc))).val.val g
        (∀ g : GLC 2, discEval (Φ g) ≠ 0) ∧
        (∀ x : Fin 4 → ℂ, discEval x ≠ 0 → ∃ g : GLC 2, Φ g = x) ∧
        (∀ g₁ g₂ : GLC 2, Φ g₁ = Φ g₂ ↔ ∃ σ : Equiv.Perm (Fin 3), g₂ = g₁ * ρ σ)) ∧
    (¬ ∃ ρ : Equiv.Perm (Fin 3) →* SLC 2, Function.Injective ρ) ∧
    (∃ ρ : alternatingGroup (Fin 3) →* SLC 2, Function.Injective ρ) ∧
    (∀ ρ : alternatingGroup (Fin 3) →* SLC 2, Function.Injective ρ →
      ∃ e : BinaryCubicUnitDiscRing ≃ₐ[ℂ] invariantsSL ρ.range,
        let Φ : SLC 2 → Fin 4 → ℂ := fun g i =>
          (e (Ideal.Quotient.mk _ (MvPolynomial.X i))).val.val g
        (∀ g : SLC 2, discEval (Φ g) = 1) ∧
        (∀ x : Fin 4 → ℂ, discEval x = 1 → ∃ g : SLC 2, Φ g = x) ∧
        (∀ g₁ g₂ : SLC 2, Φ g₁ = Φ g₂ ↔ ∃ σ : alternatingGroup (Fin 3), g₂ = g₁ * ρ σ)) ∧
    (∀ (n : ℕ) (H : Subgroup (GLC n)) [Finite H],
      Algebra.FiniteType ℂ (invariantsGL H) ∧
      Module.Finite (invariantsGL H) (regularGL n) ∧
      Function.Surjective (PrimeSpectrum.comap (algebraMap (invariantsGL H) (regularGL n))) ∧
      ∀ x y : GLC n, (∀ f : invariantsGL H, f.val.val x = f.val.val y) ↔
        ∃ h : H, y = x * h.val) ∧
    (∀ (n : ℕ) (H : Subgroup (SLC n)) [Finite H],
      Algebra.FiniteType ℂ (invariantsSL H) ∧
      Module.Finite (invariantsSL H) (regularSL n) ∧
      Function.Surjective (PrimeSpectrum.comap (algebraMap (invariantsSL H) (regularSL n))) ∧
      ∀ x y : SLC n, (∀ f : invariantsSL H, f.val.val x = f.val.val y) ↔
        ∃ h : H, y = x * h.val) := by sorry

end
end OMA.S_mo_71771_c3
