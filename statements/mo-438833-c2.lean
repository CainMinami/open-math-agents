-- corrects: mo-438833
import Mathlib

/-!
https://mathoverflow.net/questions/438833

Worst-case obstruction to the proposed time estimate, already for k = 1.
Use exact unrestarted Arnoldi, ordinary full Gram-Schmidt with dense basis
arrays, and Ritz extraction. Even granting free projected eigensolves and
free sparse matvecs, count just the scalar products inside the dot products
and the live basis entries. The sparse input is a cyclic permutation of
dimension N = n+1. The step certificate identifies every normalized residual
before the last column. Ritz uses the Galerkin equations in these coordinates.
For any constant C and size threshold B, even accuracy 1/2 requires the full
basis, exceeding C times the proposed time bound and requiring N² entries.

For the algorithm and storage conventions see M. Heath, Scientific Computing,
chapter 4, Arnoldi iteration, https://heath.cs.illinois.edu/scicomp/notes/chap04_8up.pdf
-/

namespace OMA.S_mo_438833_c2

abbrev Vec (n : ℕ) := Fin (n+1) → ℂ

def prev (n : ℕ) (i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val = 0 then Fin.last n else ⟨i.val - 1, by omega⟩

def shift (n : ℕ) (x : Vec n) : Vec n := fun i => x (prev n i)

def q (n : ℕ) (j : ℕ) : Vec n := fun i => if i.val = j then 1 else 0

def dot (n : ℕ) (x y : Vec n) : ℂ := ∑ i, star (x i) * y i

def Arnoldi (n : ℕ) : Prop :=
  (∀ j ≤ n, ∀ k ≤ n, dot n (q n j) (q n k) = if j = k then 1 else 0) ∧
  ∀ j < n, shift n (q n j) -
    ∑ k ∈ Finset.range (j+1), dot n (q n k) (shift n (q n j)) • q n k =
      q n (j+1)

def Ritz (n m : ℕ) (z : ℂ) : Prop :=
  ∃ x : Vec n, x ≠ 0 ∧ (∀ i : Fin (n+1), m ≤ i.val → x i = 0) ∧
    ∀ i : Fin (n+1), i.val < m → dot n (q n i.val) (shift n x) = z * dot n (q n i.val) x

def Success (n m : ℕ) : Prop :=
  ∃ z w : ℂ, Ritz n m z ∧ (∃ y : Vec n, y ≠ 0 ∧ shift n y = w • y) ∧ ‖z - w‖ ≤ 1/2

def work (n m : ℕ) := ∑ j ∈ Finset.range m, (j+1)*(n+1)

def space (n m : ℕ) := m*(n+1)

theorem main : ∀ C B : ℕ, ∃ n : ℕ, B ≤ n+1 ∧ Arnoldi n ∧ Success n (n+1) ∧
    ∀ m ≤ n+1, Success n m → m = n+1 ∧
      C * ((n+1)^2 + (n+1)) < work n m ∧ space n m = (n+1)^2 := by sorry

end OMA.S_mo_438833_c2
