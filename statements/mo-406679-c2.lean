-- corrects: mo-406679
import Mathlib

/-!
# Restricted plane partitions as torus-fixed points of a Hilbert scheme

MathOverflow 406679, Ramiro Hum-Sah.

We give an ordinary fixed-point count, without virtual weights. The monoid
algebra of ℕ³ over ℂ is ℂ[x,y,z]. The affine subscheme is cut out by x^N
and y^M, omitting the equation for any infinite side (none). Its length n
Hilbert scheme has complex points given by ideals containing these equations
with n-dimensional quotient. We impose the torus fixed-point condition in
the character grading of the coordinate ring: every weight component of
each member belongs to the ideal. The weight spaces are monomial lines.

The equivalence identifies the coefficient of every degree n in the two
counting series, using the actual standard monomials as boxes.
-/
namespace OMA.S_mo_406679_c2

abbrev Exponent := ℕ × ℕ × ℕ
abbrev Coord := AddMonoidAlgebra ℂ Exponent

def inside (N M : Option ℕ) (d : Exponent) : Prop :=
  (∀ a ∈ N, d.1 < a) ∧ (∀ b ∈ M, d.2.1 < b)

def Partitions (N M : Option ℕ) (n : ℕ) :=
  {S : Set Exponent // IsLowerSet S ∧ (∀ d ∈ S, inside N M d) ∧ Nonempty (S ≃ Fin n)}

noncomputable def mono (d : Exponent) : Coord := AddMonoidAlgebra.single d 1

def FixedHilb (N M : Option ℕ) (n : ℕ) :=
  {I : Ideal Coord //
    (∀ a ∈ N, mono (a,0,0) ∈ I) ∧ (∀ b ∈ M, mono (0,b,0) ∈ I) ∧
    (∀ f ∈ I, ∀ d, AddMonoidAlgebra.single d (f.coeff d) ∈ I) ∧
    Nonempty (Module.Basis (Fin n) ℂ (Coord ⧸ I.restrictScalars ℂ))}

theorem main : ∀ (N M : Option ℕ), N ≠ none ∨ M ≠ none → ∀ n : ℕ,
    Finite (Partitions N M n) ∧
    ∃ e : FixedHilb N M n ≃ Partitions N M n,
      ∀ I d, d ∈ (e I).val ↔ mono d ∉ I.val := by sorry

end OMA.S_mo_406679_c2
