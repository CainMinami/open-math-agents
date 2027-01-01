-- corrects: mo-90160
import Mathlib

/-!
MathOverflow 90160. We use Euclidean coordinates in the ambient space,
allowing a central complement (the roots span their own real span).
The roots are the listed positive roots and their negatives. The reflection
condition records both crystallographic integrality and Weyl invariance
of the multiplicities. Nonreduced systems are allowed.
-/
namespace OMA.S_mo_90160_c2
noncomputable section

abbrev V (n : ℕ) := Fin n → ℝ
abbrev Fn (n : ℕ) := V n → ℝ
variable {n : ℕ} {I : Type} [Fintype I]

def dot (a b : V n) : ℝ := ∑ i, a i * b i

def RootData (a : I → V n) (k : I → ℝ) : Prop :=
  Function.Injective a ∧ (∃ t, ∀ r, 0 < dot (a r) t) ∧
  ∀ r s, ∃ m : ℤ, 2 * dot (a r) (a s) = m * dot (a r) (a r) ∧
    ∃ u, k u = k s ∧
      (a s - (m : ℝ) • a r = a u ∨ a s - (m : ℝ) • a r = -a u)

def partialD (i : Fin n) (f : Fn n) (x : V n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

def euler (i : Fin n) (f : Fn n) (x : V n) : ℝ := x i * partialD i f x

def torus (t : V n) : V n := fun i => Real.exp (t i)

/-- Radial Heckman–Opdam operator in additive coordinates. -/
def radial (a : I → V n) (k : I → ℝ) (c : ℝ) (f : Fn n) (t : V n) : ℝ :=
  c * (∑ i, partialD i (partialD i f) t) +
  ∑ r, k r * ((Real.exp (dot (a r) t) + 1) / (Real.exp (dot (a r) t) - 1)) *
    dot (a r) (fun i => partialD i f t)

def multiplicative (a : I → V n) (k : I → ℝ) (c : ℝ) (f : Fn n) (x : V n) : ℝ :=
  c * (∑ i, euler i (euler i f) x) +
  ∑ r, k r * ((Real.exp (dot (a r) (Real.log ∘ x)) + 1) /
    (Real.exp (dot (a r) (Real.log ∘ x)) - 1)) * dot (a r) (fun i => euler i f x)

abbrev P (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
def rootA (p : P n) : V n := Pi.single p.val.1 1 - Pi.single p.val.2 1

def jack (α : ℝ) (f : Fn n) (x : V n) : ℝ :=
  α / 2 * (∑ i, euler i (euler i f) x) +
  ∑ p : P n, (x p.val.1 ^ 2 * partialD p.val.1 f x -
    x p.val.2 ^ 2 * partialD p.val.2 f x) / (x p.val.1 - x p.val.2)

/-- Transport the root-system operator to multiplicative coordinates,
then recover the Jack operator with its central Euler correction. -/
theorem main :
    (∀ (d : ℕ) (J : Type) [Fintype J] (a : J → V d) (k : J → ℝ), RootData a k →
      (∃ t, ∀ r, 1 < Real.exp (dot (a r) t)) ∧
      (∀ (b : J → V d), (∀ r, b r = a r ∨ b r = -a r) →
        ∀ c f t, radial b k c f t = radial a k c f t) ∧
      ∀ (c : ℝ) (f : Fn d), ContDiff ℝ 2 f → ∀ t,
        radial a k c (f ∘ torus) t = multiplicative a k c f (torus t)) ∧
    (∀ d : ℕ, RootData (@rootA d) (fun _ => 1/2)) ∧
    (∀ (d : ℕ) (α : ℝ) (f : Fn d), ContDiff ℝ 2 f → ∀ t : V d, Function.Injective t →
      radial rootA (fun _ => 1/2) (α/2) (f ∘ torus) t +
        (∑ p : P d, (euler p.val.1 f (torus t) + euler p.val.2 f (torus t))/2) =
      jack α f (torus t)) := by sorry
end
end OMA.S_mo_90160_c2
