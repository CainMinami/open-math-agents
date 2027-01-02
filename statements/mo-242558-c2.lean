-- corrects: mo-242558
import Mathlib

namespace OMA.S_mo_242558_c2
open Complex Filter Topology
noncomputable section

/-!
MathOverflow 242558, https://mathoverflow.net/questions/242558

We use the multivalued inverse parametrization in the question. A point
records both g and its derivative f. At a zero of f the ODE is singular,
so a global single-valued holomorphic solution cannot be presumed.
The three logarithms of f + u g (u running over the cube roots of unity)
start at zero. Their sum stays zero since the product is one. For f ≠ 0
subtracting a common log of f gives the post's logs of 1 + u (g/f),
without changing coord. Keeping the sum condition tracks the cube root
lost by looking only at g/f. A period translates the whole relation,
preserving both values, as required for a repeated germ of g with g' = f.
The theorem also tests the proposed shift π/√3 − log(-1)/3 for every
choice of logarithm.
-/

def ω : ℂ := (-1 + (Real.sqrt 3 : ℂ) * I) / 2

def coord (a b c : ℂ) : ℂ := (a + ω^2 * b + ω * c) / 3

def Fermat (x f g : ℂ) : Prop :=
  ∃ a b c : ℂ, exp a = f + g ∧ exp b = f + ω * g ∧ exp c = f + ω^2 * g ∧
    a + b + c = 0 ∧ coord a b c = x

def Period (p : ℂ) : Prop := ∀ x f g : ℂ, Fermat (x + p) f g ↔ Fermat x f g

/-- A local branch of g in the increment variable z about the centre x. -/
def Branch (x : ℂ) (g : ℂ → ℂ) : Prop :=
  ∃ f : ℂ → ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), Fermat (x + z) (f z) (g z) ∧
    f z ≠ 0 ∧ HasDerivAt f (-(g z)^2 / f z) z ∧ HasDerivAt g (f z) z

def shift (k l : ℤ) : ℂ :=
  (k : ℂ) * ↑(Real.pi / Real.sqrt 3) + (l : ℂ) * ↑(Real.pi / 3) * I

theorem main :
    (∀ f g : ℂ → ℂ, f 0 = 1 → g 0 = 0 →
      (∀ᶠ x in 𝓝 (0 : ℂ), HasDerivAt f (-(g x)^2 / f x) x ∧ HasDerivAt g (f x) x) →
      ∀ᶠ x in 𝓝 (0 : ℂ), Fermat x (f x) (g x)) ∧
    (∀ x f g, Fermat x f g → f^3 + g^3 = 1) ∧
    (∃ g, Branch 0 g ∧ g 0 = 0 ∧ deriv g 0 = 1) ∧
    (∀ p, Period p ↔ ∀ x g, Branch (x + p) g ↔ Branch x g) ∧
    (∀ p, Period p ↔ ∃ n m : ℤ, p = shift (n + 2*m) (3*n)) ∧
    (∀ k l : ℤ, Period (shift k l) ↔ ∃ n m : ℤ, k = n + 2*m ∧ l = 3*n) ∧
    (∀ z : ℂ, exp z = -1 ↔ ∃ j : ℤ, z = (2*(j : ℂ)+1) * Real.pi * I) ∧
    (∀ j : ℤ, Period (↑(Real.pi / Real.sqrt 3) -
      (2*(j : ℂ)+1) * Real.pi * I / 3) ↔ 3 ∣ (2*j+1)) := by
  sorry

end
end OMA.S_mo_242558_c2
