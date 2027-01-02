-- corrects: mo-234651
import Mathlib

/-!
https://mathoverflow.net/questions/234651

We interpret slow growth as O_ε(|Δ|^ε) for every ε > 0, equivalently
n(F)^k ≤ C_k |Δ| for each positive integer k on nonsingular forms.
We count via arbitrary finite families of pairwise inequivalent representatives,
so the bound also requires finiteness. Clearing denominators in a rational
matrix preserves the twisted action by homogeneity of degree four.
-/
namespace OMA.S_mo_234651_c2

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

def eval (f : Form) (x y : ℤ) : ℤ :=
  f.a*x^4 + f.b*x^3*y + f.c*x^2*y^2 + f.d*x*y^3 + f.e*y^4

def disc (f : Form) : ℤ :=
  let ⟨a,b,c,d,e⟩ := f
  let I := 12*a*e - 3*b*d + c^2
  let J := 72*a*c*e + 9*b*c*d - 27*a*d^2 - 27*b^2*e - 2*c^3
  (4*I^3 - J^2) / 27

def equiv (unitDet : Bool) (f g : Form) : Prop :=
  ∃ a b c d : ℤ, (if unitDet then (a*d-b*c)^2 = 1 else a*d-b*c ≠ 0) ∧
    ∀ x y : ℤ, eval f (a*x+c*y) (b*x+d*y) = (a*d-b*c)^2 * eval g x y

theorem main : ∀ k : ℕ, 0 < k → ∃ C : ℕ, ∀ f : Form, disc f ≠ 0 →
    ∀ (n : ℕ) (g : Fin n → Form), (∀ i, equiv false f (g i)) →
    (∀ i j, equiv true (g i) (g j) → i = j) →
    n^k ≤ C * (disc f).natAbs := by sorry

end OMA.S_mo_234651_c2
