-- corrects: mo-78862
import Mathlib

/-!
For a monic scalar equation on its ordinary locus in ℂ*, continuation of
solution germs intertwines Euler differentiation. This local assertion
requires no restriction on singularities outside the locus.

For the non-determination assertion use the universal cover q = exp z of ℂ*.
The chain rule below identifies the lifted Euler operator with d/dz.
All deck translations are included. Initial values at z = 0 (q = 1)
give coordinates, with the second coordinate the first Euler derivative.
The examples are polynomials in the Euler operator with constant coefficients,
hence regular singular at zero and infinity (inversion negates the operator).
-/

namespace OMA.S_mo_78862_c2
noncomputable section
open Complex Filter
open scoped Topology

abbrev Fn := ℂ → ℂ
def euler (f : Fn) (q : ℂ) := q * deriv f q

def equation {n : ℕ} (a : Fin n → Fn) (f : Fn) (q : ℂ) : ℂ :=
  (euler^[n]) f q - ∑ i, a i q * (euler^[i.val]) f q

/-- Graph on germ representatives. Nearby representatives agree as germs
at the moving point, including at the ends of the loop. -/
def Monodromy {b : ℂ} (γ : Path b b) (D : Fn → Fn) (f g : Fn) : Prop :=
  ∃ F : unitInterval → Fn,
    F 0 =ᶠ[𝓝 b] f ∧ F 1 =ᶠ[𝓝 b] g ∧
    (∀ t, AnalyticAt ℂ (F t) (γ t) ∧ D (F t) =ᶠ[𝓝 (γ t)] 0) ∧
    ∀ t, ∀ᶠ s in 𝓝 t, F s =ᶠ[𝓝 (γ s)] F t

/-- Solutions of (∂ - a) in the logarithmic coordinate. -/
def Factor (a : ℂ) (f : Fn) := ∀ z, HasDerivAt f (a * f z) z

/-- Solutions of (∂ - a)∂ in the same coordinate. -/
def Composite (a : ℂ) (f : Fn) :=
  Differentiable ℂ f ∧ Factor a (deriv f)

def factorMonodromy (a w x y : ℂ) :=
  ∃ f, Factor a f ∧ f 0 = x ∧ f w = y

def compositeMonodromy (a w : ℂ) (x y : ℂ × ℂ) :=
  ∃ f, Composite a f ∧ (f 0, deriv f 0) = x ∧ (f w, deriv f w) = y

theorem main :
    (∀ (n : ℕ) (_ : 0 < n) (a : Fin n → Fn) (b : ℂ) (γ : Path b b),
      (∀ t, γ t ≠ 0 ∧ ∀ i, AnalyticAt ℂ (a i) (γ t)) →
      (∀ f g, Monodromy γ (equation a ∘ euler) f g →
        Monodromy γ (equation a) (euler f) (euler g)) ∧
      (∀ c : ℂ, Monodromy γ (equation a ∘ euler) (fun _ => c) (fun _ => c))) ∧
    (∀ (f : Fn) (z : ℂ), DifferentiableAt ℂ f (exp z) →
      HasDerivAt (f ∘ exp) (euler f (exp z)) z) ∧
    (∀ w : ℂ, exp w = 1 →
      (∀ x y, (factorMonodromy 0 w x y ↔ y = x) ∧
              (factorMonodromy 1 w x y ↔ y = x)) ∧
      (∀ x y, (compositeMonodromy 0 w x y ↔ y = (x.1 + w * x.2, x.2)) ∧
              (compositeMonodromy 1 w x y ↔ y = x))) ∧
    (∃ w : ℂ, exp w = 1 ∧ ∃ x y, compositeMonodromy 0 w x y ∧
      ¬ compositeMonodromy 1 w x y) := by sorry

end
end OMA.S_mo_78862_c2
