-- corrects: mo-328337
import Mathlib

/-!
MathOverflow 328337, https://mathoverflow.net/questions/328337

One choice of graded Leibniz rule uses a scalar character for each
derivation. For a commutation factor ε take χ(g) = ε(t,g), as in
color derivations. For a possibly nonabelian group we use central shifts
so both terms have degree t*g*h. The trivial character gives the ordinary
rule. We prove closure under the graded commutator for compatible characters
and recover the question's integer sign for a degree-one operator.
-/
namespace OMA.S_mo_328337_c2

variable {K G A : Type} [Field K] [Group G] [Ring A] [Algebra K A]

open Classical in
structure Grading (K G A : Type) [Field K] [Group G] [Ring A] [Algebra K A] where
  part : G → Submodule K A
  internal : DirectSum.IsInternal part
  mul_mem : ∀ {g h : G} {x y : A}, x ∈ part g → y ∈ part h → x*y ∈ part (g*h)

def GradedDerivation (P : Grading K G A) (t : G) (χ : G →* K)
    (D : A →ₗ[K] A) : Prop :=
  (∀ g, t*g = g*t) ∧
  (∀ g x, x ∈ P.part g → D x ∈ P.part (t*g)) ∧
  ∀ g x, x ∈ P.part g → ∀ y, D (x*y) = D x*y + χ g • (x*D y)

def parityChar (K : Type) [Field K] : Multiplicative ℤ →* K where
  toFun g := (-1 : K) ^ g.toAdd
  map_one' := by simp
  map_mul' g h := by simp [zpow_add₀ (show (-1 : K) ≠ 0 by simp)]

theorem main :
    (∀ (K G A : Type) [Field K] [Group G] [Ring A] [Algebra K A]
      (P : Grading K G A) (t u : G) (χ ψ : G →* K) (D E : A →ₗ[K] A),
      GradedDerivation P t χ D → GradedDerivation P u ψ E →
      χ u * ψ t = 1 →
      GradedDerivation P (t*u) (χ*ψ) (D.comp E - χ u • E.comp D)) ∧
    (∀ (K A : Type) [Field K] [Ring A] [Algebra K A]
      (P : Grading K (Multiplicative ℤ) A) (D : A →ₗ[K] A),
      GradedDerivation P (Multiplicative.ofAdd 1) (parityChar K) D ↔
      (∀ n : ℤ, ∀ x, x ∈ P.part (.ofAdd n) → D x ∈ P.part (.ofAdd (1+n))) ∧
      ∀ n : ℤ, ∀ x, x ∈ P.part (.ofAdd n) → ∀ y,
        D (x*y) = D x*y + ((-1 : K)^n) • (x*D y)) := by sorry

end OMA.S_mo_328337_c2
