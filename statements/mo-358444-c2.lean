-- corrects: mo-358444
import Mathlib

/-!
MathOverflow 358444, D. Thomine. We take the rational representation at π
and the potential kernel data as inputs, and explain the specialization.
Integer polynomials with a common denominator suffice by clearing fractions.
The criterion tests the form on zero-sum charges in a basis-free way.
-/
noncomputable section
open Filter Topology Polynomial
namespace OMA.S_mo_358444_c2

abbrev Site := ℤ × ℤ
abbrev Poly := Polynomial ℤ

def step (f : Site → ℝ) (x : Site) : ℝ :=
  (f (x + (1,0)) + f (x + (-1,0)) + f (x + (0,1)) + f (x + (0,-1))) / 4

variable {n : ℕ}

/-- Expected payoff stopped on hitting the sites, with a time cutoff. -/
def stopped (s : Fin n → Site) (f : Site → ℝ) : ℕ → Site → ℝ
  | 0 => f
  | m+1 => fun x => if x ∈ Set.range s then f x else step (stopped s f m) x

/-- The initial step is compulsory. Testing all bounded payoffs gives
the first positive return law (including almost sure return). -/
def Returns (s : Fin n → Site) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i (f : Site → ℝ), (∃ M : ℝ, ∀ x, |f x| ≤ M) →
    Tendsto (fun m => step (stopped s f m) (s i)) atTop
      (𝓝 (∑ j, P i j * f (s j)))

/-- Normalized potential kernel via its Poisson equation and bounded
translate differences. Only differences enter the return identity. -/
def Potential (a : Site → ℝ) : Prop :=
  a 0 = 0 ∧
  (∀ x y, step (fun z => a (z - y)) x = a (x - y) + if x = y then 1 else 0) ∧
  ∀ y z, ∃ M : ℝ, ∀ x, |a (x - y) - a (x - z)| ≤ M

def value (p : Poly) : ℝ := aeval Real.pi p

def Represents (s : Fin n → Site) (N : Matrix (Fin n) (Fin n) Poly) (d : Poly) : Prop :=
  value d ≠ 0 ∧ d.eval 0 ≠ 0 ∧
  Returns s (Matrix.of fun i j => value (N i j) / value d)

def AtIdentity (N : Matrix (Fin n) (Fin n) Poly) (d : Poly) : Prop :=
  ∀ i j, (N i j).eval 0 = if i = j then d.eval 0 else 0

def Nondegenerate (K : Matrix (Fin n) (Fin n) Poly) : Prop :=
  ∀ w : Fin n → ℤ, (∑ i, w i) = 0 →
    (∀ j k, (∑ i, w i * ((K i j).eval 0 - (K i k).eval 0)) = 0) →
    ∀ i, w i = 0

def triple : Fin 3 → Site := ![(0,0), (-1,0), (1,1)]
def cross : Fin 5 → Site := ![(0,0), (1,0), (-1,0), (0,1), (0,-1)]

/-- General criterion, its application with the diagonal potential
value and lattice symmetries, and failure of a universal identity for finite sets. -/
theorem main :
    Transcendental ℤ Real.pi →
    (∀ (n : ℕ) (s : Fin n → Site) (_ : Function.Injective s)
      (a : Site → ℝ) (_ : Potential a)
      (N K : Matrix (Fin n) (Fin n) Poly) (d : Poly),
      Represents s N d → K.IsSymm →
      (∀ i j, value (K i j) = Real.pi * a (s i - s j)) →
      (AtIdentity N d ↔ Nondegenerate K)) ∧
    (∀ (a : Site → ℝ) (_ : Potential a)
      (N : Matrix (Fin 3) (Fin 3) Poly) (d : Poly), Represents triple N d →
      (∀ x y : ℤ, a (-x,-y) = a (x,y) ∧ a (y,x) = a (x,y)) →
      Real.pi * a (1,1) = 4 → AtIdentity N d) ∧
    ¬ ∃ (N : Matrix (Fin 5) (Fin 5) Poly) (d : Poly),
      Represents cross N d ∧ AtIdentity N d := by
  sorry

end OMA.S_mo_358444_c2
