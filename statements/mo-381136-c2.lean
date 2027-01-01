-- corrects: mo-381136
import Mathlib

/-!
MathOverflow 381136. Exact local formula in Gaussian normal coordinates
around an arbitrary immersed hypersurface, on one sheet at a time.
The base immersion is X(x) = (x,0), with normal ν = (0,1).
The ambient metric is dt² + g(x,t), so the t-lines are unit normal
geodesics and exp_X(uν) is the graph below. No flatness or independence
of t is assumed. The base carries g(x,0). Smallness only serves to keep
the graph inside the coordinate neighborhood. H is the trace (no 1/n)
with second form given by the normal component of ambient acceleration.
-/
namespace OMA.S_mo_381136_c2
noncomputable section
open scoped ContDiff

abbrev Space (n : ℕ) := Fin n → ℝ
abbrev Metric (n : ℕ) := Space n × ℝ → Space n →L[ℝ] Space n →L[ℝ] ℝ
variable {n : ℕ}

def ambient (g : Metric n) (p v w : Space n × ℝ) :=
  g p v.1 w.1 + v.2 * w.2

def graph (u : Space n → ℝ) (x : Space n) := (x, u x)

def tangent (F : Space n → Space n × ℝ) (x a : Space n) :=
  fderiv ℝ F x a

def firstForm (g : Metric n) (F : Space n → Space n × ℝ) (x a b : Space n) :=
  ambient g (F x) (tangent F x a) (tangent F x b)

/-- Lowered Levi-Civita symbols by the Koszul formula on constant fields. -/
def christoffel (g : Metric n) (p v w z : Space n × ℝ) :=
  (fderiv ℝ (fun y => ambient g y w z) p v +
   fderiv ℝ (fun y => ambient g y v z) p w -
   fderiv ℝ (fun y => ambient g y v w) p z) / 2

/-- N is a nonzero normal, normalized in the denominator. -/
def secondForm (g : Metric n) (F : Space n → Space n × ℝ)
    (x : Space n) (N : Space n × ℝ) (a b : Space n) :=
  (ambient g (F x) (fderiv ℝ (fun y => tangent F y b) x a) N +
    christoffel g (F x) (tangent F x a) (tangent F x b) N) /
    Real.sqrt (ambient g (F x) N N)

def traceForm (m A : Space n → Space n → ℝ) :=
  let e : Fin n → Space n := fun i => Pi.single i 1
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => m (e i) (e j)
  ∑ i, ∑ j, G⁻¹ i j * A (e j) (e i)

def meanCurvature (g : Metric n) (F : Space n → Space n × ℝ)
    (x : Space n) (N : Space n × ℝ) :=
  traceForm (firstForm g F x) (secondForm g F x N)

def vertical (g : Metric n) (p : Space n × ℝ) (a b : Space n) :=
  fderiv ℝ (fun y => g y a b) p (0, 1)

def horizontal (g : Metric n) (p : Space n × ℝ) (a b q : Space n) :=
  (fderiv ℝ (fun y => g y b q) p (a, 0) +
   fderiv ℝ (fun y => g y a q) p (b, 0) -
   fderiv ℝ (fun y => g y a b) p (q, 0)) / 2

/-- q is the gradient in the slice at height u(x). -/
theorem main : ∀ (n : ℕ) (_ : 0 < n) (U : Set (Space n)) (V : Set (Space n × ℝ))
    (g : Metric n) (u : Space n → ℝ),
    IsOpen U → IsOpen V → ContDiffOn ℝ ∞ g V →
    (∀ p ∈ V, ∀ a b, g p a b = g p b a) →
    (∀ p ∈ V, ∀ a, a ≠ 0 → 0 < g p a a) →
    ContDiffOn ℝ ∞ u U → (∀ x ∈ U, (x, (0 : ℝ)) ∈ V) →
    Set.MapsTo (graph u) U V →
    ∀ x ∈ U, ∀ q : Space n, (∀ a, g (graph u x) q a = fderiv ℝ u x a) →
    let p := graph u x
    let d := fderiv ℝ u x
    let N : Space n × ℝ := (-q, 1)
    let m := fun a b => g p a b + d a * d b
    let A := fun a b =>
      (fderiv ℝ (fun y => fderiv ℝ u y b) x a - horizontal g p a b q -
       (vertical g p a b + d a * vertical g p b q + d b * vertical g p a q) / 2) /
      Real.sqrt (1 + g p q q)
    Function.Injective (tangent (graph u) x) ∧
    (∀ a, ambient g p (tangent (graph u) x a) N = 0) ∧
    0 < ambient g p N N ∧
    firstForm g (graph u) x = m ∧ secondForm g (graph u) x N = A ∧
    meanCurvature g (graph u) x N = traceForm m A := by sorry

end
end OMA.S_mo_381136_c2
