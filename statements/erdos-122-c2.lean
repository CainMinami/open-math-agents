-- corrects: erdos-122
import Mathlib

/-!
Erdős problem 122, https://www.erdosproblems.com/122

We classify arbitrary real arithmetic functions at integer starts. The first
equivalence uses exactly the width condition quoted in the community review.
The second also treats the growing-width formulation discussed at
https://erdosproblems.ai/wiki/problems/arithmetic_functions/E0122/claims/2026_12_01_plasma_ai .
The two questions differ even for integer-valued functions.

A count exceeds a threshold if a finite subcollection already does. This
counts inputs with multiplicity and works even for infinitely many hits.
Smallness means F/|f| tends to zero off one set of natural density zero,
with zeros of f necessarily exceptional on a tail. Sparse uses initial
segments [0,n) and tests all finite subsets of the exceptional points.

The growing-width test involves only integer counts at fixed scales.
For every slope, either arbitrarily late starts force high counts at all
integer lengths above a fixed cutoff, or a set of positive upper density
forces them throughout a finite band [k, |f(x)|/k]. The first alternative
allows shifts from arbitrarily distant inputs when f is signed.
-/

namespace OMA.S_erdos_122_c2

def Sparse (P : ℕ → Prop) : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ s : Finset ℕ,
    (∀ x ∈ s, x < n ∧ P x) → m * s.card ≤ n

def Small (f F : ℕ → ℝ) : Prop :=
  ∃ S : ℕ → Prop, Sparse S ∧ ∀ m : ℕ, ∃ N : ℕ, ∀ x ≥ N,
    ¬ S x → (m : ℝ) * F x ≤ |f x|

def Hit (f : ℕ → ℝ) (x : ℕ) (h : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ (x : ℝ) < n + f n ∧ (n : ℝ) + f n < x + h

def Crowded (f : ℕ → ℝ) (x : ℕ) (h C : ℝ) : Prop :=
  ∃ s : Finset ℕ, (∀ n ∈ s, Hit f x h n) ∧ C * h < (s.card : ℝ)

def Grows (F : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ x ≥ N, (k : ℝ) ≤ F x

def Clusters (f : ℕ → ℝ) (condition : (ℕ → ℝ) → Prop) : Prop :=
  ∀ F : ℕ → ℝ, (∀ x, 0 < F x) → Small f F → condition F →
    ∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ x ≥ N, Crowded f x (F x) C

def RightLimit (f : ℕ → ℝ) (x : ℕ) : Prop :=
  ∀ h : ℝ, 0 < h → ∃ n, Hit f x h n

def Band (f : ℕ → ℝ) (C : ℝ) (k x : ℕ) : Prop :=
  ∀ j : ℕ, k ≤ j → (k : ℝ) * j ≤ |f x| → Crowded f x j C

def ScaleTest (f : ℕ → ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ k : ℕ, 0 < k ∧
    ((∀ N : ℕ, ∃ x ≥ N, ∀ j : ℕ, k ≤ j → Crowded f x j C) ∨
     ¬ Sparse (Band f C k))

theorem main : ∀ f : ℕ → ℝ,
    (Clusters f (fun _ => True) ↔
      (¬ Sparse (fun x => f x = 0)) ∨ (∀ N : ℕ, ∃ x ≥ N, RightLimit f x)) ∧
    (Clusters f Grows ↔ ScaleTest f) := by sorry

end OMA.S_erdos_122_c2
