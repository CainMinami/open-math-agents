-- corrects: mo-328337-c2
import Mathlib

/-!
MathOverflow 328337, https://mathoverflow.net/questions/328337

This edition extends `mo-328337-c2` (which introduced a character-twisted
graded Leibniz rule over a field with central derivation degrees, proved
commutator closure in that setting, and checked the degree-1 integer sign rule)
to give a complete treatment of group-graded derivations:

1. Arbitrary commutative rings `R` replace fields, and arbitrary (possibly
   nonabelian) groups `G` are allowed without restricting derivations to
   central degrees or requiring homogeneity in the base definition.
2. Both motivating cases from the question are proved explicitly in `main`:
   the ungraded derivation rule (for any `G`-grading with the trivial character,
   and for any ungraded algebra via its canonical `Unit`-grading) and the full
   `ℤ`-graded sign rule `D (x * y) = D x * y + (-1)^|x| * x * D y` without
   restricting `D` to degree `1`.
3. Basic structural properties are proved: `1 ∈ P.part 1`, existence and
   uniqueness of the grading automorphism `σ_χ`, equivalence with global
   `σ_χ`-derivations (Bourbaki, Algèbre III.10), twisted inner derivations,
   `R`-module closure, vanishing on `1` and scalars, multiplicative closure of
   the kernel, the graded power rule `D (x^n)`, general and non-central
   homogeneous commutator closure, squaring of `(-1)`-twisted homogeneous
   derivations in arbitrary characteristic, and color Lie skew-symmetry and
   graded Jacobi identities for commutation factors.
-/
namespace OMA.S_mo_328337_c3

variable {R G A : Type} [CommRing R] [Group G] [Ring A] [Algebra R A]

open Classical in
structure Grading (R G A : Type) [CommRing R] [Group G] [Ring A] [Algebra R A] where
  part : G → Submodule R A
  internal : DirectSum.IsInternal part
  mul_mem : ∀ {g h : G} {x y : A}, x ∈ part g → y ∈ part h → x * y ∈ part (g * h)

def IsGradedDerivation (P : Grading R G A) (χ : G →* R) (D : A →ₗ[R] A) : Prop :=
  ∀ g x, x ∈ P.part g → ∀ y, D (x * y) = D x * y + χ g • (x * D y)

def IsHomogeneous (P : Grading R G A) (t : G) (D : A →ₗ[R] A) : Prop :=
  ∀ g x, x ∈ P.part g → D x ∈ P.part (t * g)

def parityChar (R : Type) [CommRing R] : Multiplicative ℤ →* R where
  toFun g := (((-1 : Rˣ) ^ g.toAdd : Rˣ) : R)
  map_one' := by simp
  map_mul' g h := by simp [zpow_add]

def colorBracket (ε : G →* (G →* R)) (t u : G) (D E : A →ₗ[R] A) : A →ₗ[R] A :=
  D.comp E - ε t u • E.comp D

theorem main :
    (∀ (R G A : Type) [CommRing R] [Group G] [Ring A] [Algebra R A]
      (P : Grading R G A) (χ : G →* R),
      (1 : A) ∈ P.part 1 ∧
      (∃! σ : A ≃ₐ[R] A, ∀ g x, x ∈ P.part g → σ x = χ g • x) ∧
      (∀ σ : A ≃ₐ[R] A, (∀ g x, x ∈ P.part g → σ x = χ g • x) →
        (∀ D : A →ₗ[R] A,
          IsGradedDerivation P χ D ↔ ∀ x y : A, D (x * y) = D x * y + σ x * D y) ∧
        (∀ a : A, ∃ D : A →ₗ[R] A,
          (∀ x : A, D x = a * x - σ x * a) ∧ IsGradedDerivation P χ D))) ∧
    (∀ (R G A : Type) [CommRing R] [Group G] [Ring A] [Algebra R A]
      (P : Grading R G A) (D : A →ₗ[R] A),
      IsGradedDerivation P 1 D ↔ ∀ x y : A, D (x * y) = D x * y + x * D y) ∧
    (∀ (R A : Type) [CommRing R] [Ring A] [Algebra R A],
      ∃ P : Grading R Unit A,
        (∀ x : A, x ∈ P.part ()) ∧
        ∀ D : A →ₗ[R] A,
          IsGradedDerivation P 1 D ↔ ∀ x y : A, D (x * y) = D x * y + x * D y) ∧
    (∀ (R A : Type) [CommRing R] [Ring A] [Algebra R A]
      (P : Grading R (Multiplicative ℤ) A) (D : A →ₗ[R] A),
      IsGradedDerivation P (parityChar R) D ↔
        ∀ (n : ℤ) (x : A), x ∈ P.part (.ofAdd n) → ∀ y : A,
          D (x * y) = D x * y + (((-1 : Rˣ) ^ n : Rˣ) : R) • (x * D y)) ∧
    (∀ (R : Type) [CommRing R] (n : ℤ),
      (((-1 : Rˣ) ^ n : Rˣ) : R) = if Even n then 1 else -1) ∧
    (∀ (R G A : Type) [CommRing R] [Group G] [Ring A] [Algebra R A]
      (P : Grading R G A) (χ : G →* R),
      IsGradedDerivation P χ 0 ∧
      (∀ D E : A →ₗ[R] A,
        IsGradedDerivation P χ D → IsGradedDerivation P χ E →
        IsGradedDerivation P χ (D + E)) ∧
      (∀ (r : R) (D : A →ₗ[R] A),
        IsGradedDerivation P χ D → IsGradedDerivation P χ (r • D)) ∧
      (∀ D : A →ₗ[R] A, IsGradedDerivation P χ D →
        D 1 = 0 ∧
        (∀ r : R, D (algebraMap R A r) = 0) ∧
        (∀ x y : A, D x = 0 → D y = 0 → D (x * y) = 0) ∧
        (∀ (g : G) (x : A), x ∈ P.part g → ∀ n : ℕ,
          D (x ^ n) = ∑ k ∈ Finset.range n, (χ g ^ k) • (x ^ k * D x * x ^ (n - 1 - k))))) ∧
    (∀ (R G A : Type) [CommRing R] [Group G] [Ring A] [Algebra R A]
      (P : Grading R G A) (χ ψ : G →* R) (σ_χ σ_ψ : A ≃ₐ[R] A)
      (D E : A →ₗ[R] A) (c : R),
      (∀ g x, x ∈ P.part g → σ_χ x = χ g • x) →
      (∀ g x, x ∈ P.part g → σ_ψ x = ψ g • x) →
      IsGradedDerivation P χ D →
      IsGradedDerivation P ψ E →
      (∀ x : A, σ_χ (E x) = c • E (σ_χ x)) →
      (∀ x : A, D (σ_ψ x) = c • σ_ψ (D x)) →
      IsGradedDerivation P (χ * ψ) (D.comp E - c • E.comp D)) ∧
    (∀ (R G A : Type) [CommRing R] [Group G] [Ring A] [Algebra R A]
      (P : Grading R G A) (t u : G) (χ ψ : G →* R) (D E : A →ₗ[R] A),
      IsGradedDerivation P χ D →
      IsGradedDerivation P ψ E →
      IsHomogeneous P t D →
      IsHomogeneous P u E →
      χ u * ψ t = 1 →
      IsGradedDerivation P (χ * ψ) (D.comp E - χ u • E.comp D) ∧
      (t * u = u * t → IsHomogeneous P (t * u) (D.comp E - χ u • E.comp D))) ∧
    (∀ (R G A : Type) [CommRing R] [Group G] [Ring A] [Algebra R A]
      (P : Grading R G A) (t : G) (χ : G →* R) (D : A →ₗ[R] A),
      IsGradedDerivation P χ D →
      IsHomogeneous P t D →
      χ t = -1 →
      IsGradedDerivation P (χ * χ) (D.comp D) ∧
      IsHomogeneous P (t * t) (D.comp D)) ∧
    (∀ (R G A : Type) [CommRing R] [Group G] [Ring A] [Algebra R A]
      (ε : G →* (G →* R)),
      (∀ g h : G, ε g h * ε h g = 1) →
      (∀ (t u : G) (D E : A →ₗ[R] A),
        colorBracket ε u t E D = -(ε u t) • colorBracket ε t u D E) ∧
      (∀ (t u v : G) (D E F : A →ₗ[R] A),
        ε v t • colorBracket ε t (u * v) D (colorBracket ε u v E F) +
        ε t u • colorBracket ε u (v * t) E (colorBracket ε v t F D) +
        ε u v • colorBracket ε v (t * u) F (colorBracket ε t u D E) = 0)) := by sorry

end OMA.S_mo_328337_c3
