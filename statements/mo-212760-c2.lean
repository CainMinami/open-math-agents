-- corrects: mo-212760
import Mathlib

namespace OMA.S_mo_212760_c2

/-!
Identify a Boolean vector with the support of its ones. The squarefree
monomial indexed by I is the indicator of the supersets of I. Its span
with the other monomials of size at most d gives exactly the evaluations
of multilinear polynomials of total degree at most d.

A balanced weight selects a set meeting every such upper face evenly.
A lift selects input points with prescribed parities in all fibers of p.
The second criterion eliminates the outer function entirely. For instance,
at k = m - 1 with m positive the only nonzero balanced output weight
is the all-ones weight, so one tests for an odd selection in every fiber.
Both thresholds are arbitrary, including for inner coordinates of full degree.
-/

abbrev Cube (n : ℕ) := Finset (Fin n)
abbrev Bit := ZMod 2
abbrev Table (n : ℕ) := Cube n → Bit

def monomial {n : ℕ} (I : Cube n) : Table n :=
  fun x => if I ⊆ x then 1 else 0

def low (n d : ℕ) : Submodule Bit (Table n) :=
  Submodule.span Bit {f | ∃ I : Cube n, I.card ≤ d ∧ f = monomial I}

def balanced {n : ℕ} (d : ℕ) (w : Table n) : Prop :=
  ∀ I : Cube n, I.card ≤ d → (∑ x, w x * monomial I x) = 0

def liftable {n m : ℕ} (p : Cube n → Cube m) (d : ℕ) (v : Table m) : Prop :=
  ∃ w : Table n, balanced d w ∧
    ∀ y, (∑ x, if p x = y then w x else 0) = v y

theorem main : ∀ (n m d k : ℕ) (p : Cube n → Cube m),
    (∀ s : Table m, s ∘ p ∈ low n d ↔
      ∀ v : Table m, liftable p d v → (∑ y, v y * s y) = 0) ∧
    ((∃ s : Table m, s ∉ low m k ∧ s ∘ p ∈ low n d) ↔
      ∃ v : Table m, balanced k v ∧ ¬ liftable p d v) := by sorry

end OMA.S_mo_212760_c2
