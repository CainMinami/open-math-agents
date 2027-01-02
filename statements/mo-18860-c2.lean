-- corrects: mo-18860
import Mathlib

/-!
MathOverflow 18860. We give a finite presentation using the gap-free
exponent patterns proposed in damiano's edited answer. The binary
patterns include the product of all variables. Rotated patterns may
label the same generator. The elimination ideal accounts for these
redundancies as well as all higher relations.
-/

namespace OMA.S_mo_18860_c2

open MvPolynomial
noncomputable section

abbrev K := AlgebraicClosure (ZMod 2)
abbrev I (n : ℕ) := Fin (2 ^ n)
abbrev Exp (n : ℕ) := I n →₀ ℕ
abbrev Poly (n : ℕ) := MvPolynomial (I n) K

def invariant {n : ℕ} (p : Poly n) : Prop :=
  ∀ a : I n, rename (Equiv.addLeft a) p = p

def shift {n : ℕ} (a : I n) (d : Exp n) : Exp n :=
  d.equivMapDomain (Equiv.addLeft a)

def orbit {n : ℕ} (d : Exp n) : Finset (Exp n) :=
  Finset.univ.image fun a => shift a d

/-- Sum over distinct translates, even for patterns with a stabilizer. -/
def symmMon {n : ℕ} (d : Exp n) : Poly n :=
  ∑ t ∈ orbit d, monomial t 1

def pattern {n : ℕ} (d : Exp n) : Prop :=
  (∀ i, d i ≤ 1) ∨ (∀ i k, k < d i → ∃ j, d j = k)

def exponent {n : ℕ} (f : I n → Fin (2 ^ n + 1)) : Exp n :=
  Finsupp.equivFunOnFinite.symm fun i => (f i).val

abbrev Gen (n : ℕ) :=
  {f : I n → Fin (2 ^ n + 1) // exponent f ≠ 0 ∧ pattern (exponent f)}

def generator {n : ℕ} (g : Gen n) : Poly n :=
  symmMon (exponent g.val)

abbrev Pres (n : ℕ) := MvPolynomial (Gen n) K
abbrev Joint (n : ℕ) := MvPolynomial (Gen n ⊕ I n) K

/-- In K[Y,x] impose Y_g = G_g(x) for the finite list of patterns. -/
def graphIdeal (n : ℕ) : Ideal (Joint n) :=
  Ideal.span (Set.range fun g : Gen n =>
    (X (Sum.inl g) - rename Sum.inr (generator g) : Joint n))

/-- Eliminate the original x variables, retaining only relations in K[Y]. -/
def relations (n : ℕ) : Ideal (Pres n) :=
  Ideal.comap (rename (R := K) (Sum.inl : Gen n → Gen n ⊕ I n)) (graphIdeal n)

theorem main : ∀ n : ℕ,
    (∀ p : Poly n, invariant p ↔ ∃ F : Pres n, aeval generator F = p) ∧
    RingHom.ker (aeval (R := K) (generator (n := n))) = relations n ∧
    (relations n).FG := by sorry

end
end OMA.S_mo_18860_c2
