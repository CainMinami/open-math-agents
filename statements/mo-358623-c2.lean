-- corrects: mo-358623
import Mathlib

/-!
Composition of differential operators and their bosonic lifts
https://mathoverflow.net/questions/358623

We use the charge-zero polynomial Fock representation in the question.
A formula is allowed to be any function of the two resulting operators.
-/
namespace OMA.S_mo_358623_c2

noncomputable section

/-- Finite complex linear combinations of D^m z^(-k), D = -∂z,
with multiplication by z^(-k) acting first. -/
abbrev Diff := (ℕ × ℤ) →₀ ℂ

/-- Moving z^(-k) past n copies of D uses f D = D f + f'.
The r-th derivative of z^(-k) contributes the falling factorial of -k. -/
def basisComp (u v : ℕ × ℤ) : Diff :=
  ∑ r ∈ Finset.range (v.1 + 1),
    Finsupp.single (u.1 + (v.1 - r), u.2 + v.2 + (r : ℤ))
      ((v.1.choose r : ℂ) * ∏ j ∈ Finset.range r, (-(u.2 : ℂ) - (j : ℂ)))

/-- Composition with b on the right, extended linearly in both arguments. -/
def composeRight (b : Diff) : Diff →ₗ[ℂ] Diff :=
  Finsupp.linearCombination ℂ fun u =>
    Finsupp.linearCombination ℂ (basisComp u) b

abbrev Fock := MvPolynomial ℕ+ ℂ
abbrev Op := Fock → Fock

def mode (i : ℤ) : Op := fun p =>
  if h : 0 < i then MvPolynomial.pderiv (⟨i.toNat, by omega⟩ : ℕ+) p
  else if k : i < 0 then
    MvPolynomial.C ((-i : ℤ) : ℂ) * (MvPolynomial.X (⟨(-i).toNat, by omega⟩ : ℕ+) : Fock) * p
  else 0

/-- Coefficient of z^(-s-m-1) in the normally ordered (J + ∂z)^m J.
Insert a creation mode on the left or an annihilation mode on the right.
The derivative acts on z^(-s-m-1) at the preceding stage.
The sum is locally finite on each polynomial. Positive indices differentiate
only variables present in the input, and the fixed index sum s then bounds
the absolute values of all negative indices. -/
def currentCoeff : ℕ → ℤ → Op
  | 0, s => mode s
  | m + 1, s => fun p =>
    (-(s : ℂ) - (m : ℂ) - 1) • currentCoeff m s p +
      ∑ᶠ i : ℤ, if i < 0 then mode i (currentCoeff m (s-i) p)
                else currentCoeff m (s-i) (mode i p)

/-- The residue after multiplication by z^(-k) selects s = -k-m. -/
def basisLift (u : ℕ × ℤ) : Op :=
  ((u.1 : ℂ) + 1)⁻¹ • currentCoeff u.1 (-u.2 - (u.1 : ℤ))

def boson : Diff →ₗ[ℂ] Op := Finsupp.linearCombination ℂ basisLift

theorem main : ∃ formula : Op → Op → Op, ∀ a b : Diff,
    formula (boson a) (boson b) = boson (composeRight b a) := by sorry

end
end OMA.S_mo_358623_c2
