-- corrects: mo-14898
import Mathlib

/-! Lundqvist, An explicit calculation of the Ronkin function, Example 3.9.
The arguments of P are the characteristic and the squared modulus.
The squared modulus convention also covers nonpositive parameters.
Inside the amoeba these are the inequalities of chamber (+,+,+). -/
namespace OMA.S_mo_14898_c2
noncomputable section
open Real
def F (n m x : ℝ) := 1 / ((1-n*sin x^2)*√(1-m*sin x^2))
def I (n m y : ℝ) := ∫ x in (0:ℝ)..y, F n m x
def P (n m : ℝ) := I n m (π/2)
def M (a b c : ℝ) := (1+a+b-c)*(1+a-b+c)*(1-a+b+c)*(-1+a+b+c)/(16*a*b*c)
def N (a b c : ℝ) := (1-a+b+c)*(-1+a+b+c)/(4*b*c)
def R (a b c : ℝ) := N a b c * (b-c)^2/(1-a)^2
def A (a b c : ℝ) := 1-a+b-c
def B (a b c : ℝ) := (1+a)*(b+c)*(1-a+b-c)/((1-a)*(b-c))
def C (a b c : ℝ) := 2*(1+a+b-c)*(a-b)*c/((a-c)*(c-b))

/- The transformation uses a quadratic in sin² x and a logarithmic difference.
Its endpoint values vanish because sin x cos x vanishes. -/
def q (a b c : ℝ) := 2*(a-b)*(a+b+c-1)/((1-a)*(1-b))
def p (a b c : ℝ) := N a b c * N b a c * (b-c)*(a-c)/((1-a)*(1-b))
def E (a b c : ℝ) := (a+c)*(b+c)*(1+a-b-c)*(1-a+b-c)*(1-a-b+c)^2/(16*a*b*c^2*(1-a)*(1-b))
def L (a b c : ℝ) := E a b c - 1 - p a b c
def Y (m x : ℝ) := sin x * cos x * √(1-m*sin x^2)
def W (f g x : ℝ) := 1+f*sin x^2+g*(sin x^2)^2
def primitive (m f g t h x : ℝ) :=
  (log (W f g x + h*t*Y m x) - log (W f g x - h*t*Y m x))/(2*h)
def T (a b c y : ℝ) :=
  primitive (M a b c) (L a b c) (p a b c) (q a b c) (√((1-a-b+c)^2/(16*a*b*c))) y

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    b+c < 1+a → a+c < 1+b → a+b < 1+c →
    a ≠ c → b ≠ c →
    C a b c * P 0 (M a b c) + A a b c * P (N a b c) (M a b c)
    - A b a c * P (N b a c) (M a b c) + B a b c * P (R a b c) (M a b c)
    - B b a c * P (R b a c) (M a b c) = 0 ∧
    ∀ y : ℝ, C a b c * I 0 (M a b c) y + A a b c * I (N a b c) (M a b c) y
      - A b a c * I (N b a c) (M a b c) y + B a b c * I (R a b c) (M a b c) y
      - B b a c * I (R b a c) (M a b c) y = T a b c y := by sorry
end
end OMA.S_mo_14898_c2
