-- corrects: mo-157293
import Mathlib

/-!
MathOverflow 157293. We give an affirmative answer for discrete additive groups
embedded in the real line, including the rationals and dense subgroups with the
discrete topology. The embedding determines the order and the energy coordinate.
Counting Haar measure makes absolute summability precisely the L¹ condition.

The positive cone algebra has contractive multiplicative evaluations at all
quasi-characters bounded by one there. The exponential family gives H∞ functions
on the right half-plane with continuous Fourier boundary values. Reversing the
order gives the other half-plane. The zero coefficient belongs to the positive
part only. Boundary uniqueness recovers every coefficient, even for dense spectra.
-/
namespace OMA.S_mo_157293_c2
noncomputable section
variable {G : Type} [AddCommGroup G]

def L1 (f : G → ℂ) : Prop := Summable (fun x => ‖f x‖)

def cone (h : G →+ ℝ) (f : G → ℂ) : Prop :=
  L1 f ∧ ∀ x, h x < 0 → f x = 0

def conv (f g : G → ℂ) (x : G) : ℂ := ∑' y, f y * g (x - y)

def evalQ (q f : G → ℂ) : ℂ := ∑' x, f x * q x

def kernel (h : G →+ ℝ) (z : ℂ) (x : G) : ℂ :=
  Complex.exp (-z * (h x : ℂ))

def admissible (h : G →+ ℝ) (q : G → ℂ) : Prop :=
  q 0 = 1 ∧ (∀ x y, q (x + y) = q x * q y) ∧ ∀ x, 0 ≤ h x → ‖q x‖ ≤ 1

def hardy (h : G →+ ℝ) (f : G → ℂ) : Prop :=
  let F := fun z => evalQ (kernel h z) f
  DifferentiableOn ℂ F {z | 0 < z.re} ∧ ContinuousOn F {z | 0 ≤ z.re} ∧
    ∀ z, 0 ≤ z.re → ‖F z‖ ≤ ∑' x, ‖f x‖

theorem main :
    ∀ (A : Type) [AddCommGroup A] (h : A →+ ℝ), Function.Injective h →
    (∀ q, admissible h q →
      evalQ q (fun x => if h x = 0 then 1 else 0) = 1 ∧
      ∀ f g, cone h f → cone h g →
        L1 (fun x => f x * q x) ∧ ‖evalQ q f‖ ≤ (∑' x, ‖f x‖) ∧
        (∀ a : ℂ, evalQ q (fun x => a * f x + g x) = a * evalQ q f + evalQ q g) ∧
        cone h (conv f g) ∧ evalQ q (conv f g) = evalQ q f * evalQ q g) ∧
    (∀ z : ℂ, 0 ≤ z.re → admissible h (kernel h z)) ∧
    (∀ f, cone h f → hardy h f) ∧
    (∀ f, L1 f → ∃ p n, cone h p ∧ cone (-h) n ∧ n 0 = 0 ∧ f = p + n ∧
      hardy h p ∧ hardy (-h) n ∧
      ∀ t : ℝ, evalQ (kernel h (t * Complex.I)) f =
        evalQ (kernel h (t * Complex.I)) p + evalQ (kernel (-h) (-(t * Complex.I))) n) ∧
    (∀ f g, L1 f → L1 g →
      (∀ t : ℝ, evalQ (kernel h (t * Complex.I)) f = evalQ (kernel h (t * Complex.I)) g) →
      f = g) := by sorry

end
end OMA.S_mo_157293_c2
