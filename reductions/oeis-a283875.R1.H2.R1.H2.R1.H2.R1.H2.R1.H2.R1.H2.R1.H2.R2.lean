import OMAReductions.R_oeis_a283875_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Write x for the index of the pair 6x ± 1. Three such indices
summing to m give all four odd numbers from 6m - 3 through 6m + 3.
An extra summand 3 handles the even numbers. Two-index sums cover
three explicit intervals, so a translate of any interval by an
arbitrary index gives another family. Only the gaps in this union
need the ternary representation in the last hypothesis.
-/

namespace OMA.R_oeis_a283875_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2

open OMA.S_oeis_a283875

def H1 : Prop :=
  ∀ n x y z : ℕ, 1200 < n → (n + 3*(n%2))/6 = x+y+z →
    ((6*x-1).Prime ∧ (6*x+1).Prime) → ((6*y-1).Prime ∧ (6*y+1).Prime) → ((6*z-1).Prime ∧ (6*z+1).Prime) →
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, IsTwinPrime p) ∧ l.sum = n

def H2 : Prop :=
  ∀ d : ℕ, ((17 ≤ d ∧ d ≤ 66) ∨ (227 ≤ d ∧ d ≤ 540) ∨ (702 ≤ d ∧ d ≤ 3953)) →
    ∃ x y : ℕ, d = x+y ∧ ((6*x-1).Prime ∧ (6*x+1).Prime) ∧ ((6*y-1).Prime ∧ (6*y+1).Prime)

def H3 : Prop :=
  ∀ m : ℕ, 200 ≤ m →
    (∀ z d : ℕ, ((6*z-1).Prime ∧ (6*z+1).Prime) → ((17 ≤ d ∧ d ≤ 66) ∨ (227 ≤ d ∧ d ≤ 540) ∨ (702 ≤ d ∧ d ≤ 3953)) → m ≠ d+z) →
    ∃ x y z : ℕ, m = x+y+z ∧ ((6*x-1).Prime ∧ (6*x+1).Prime) ∧
      ((6*y-1).Prime ∧ (6*y+1).Prime) ∧ ((6*z-1).Prime ∧ (6*z+1).Prime)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a283875_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 n hn _
  let m := (n+3*(n%2))/6
  by_cases h : ∃ z d : ℕ, ((6*z-1).Prime ∧ (6*z+1).Prime) ∧ ((17 ≤ d ∧ d ≤ 66) ∨ (227 ≤ d ∧ d ≤ 540) ∨ (702 ≤ d ∧ d ≤ 3953)) ∧ m = d+z
  · obtain ⟨z,d,hz,hd,he⟩ := h
    obtain ⟨x,y,rfl,hx,hy⟩ := h2 d hd
    exact h1 n x y z hn he hx hy hz
  have hm : 200 ≤ m := by unfold m; omega
  obtain ⟨x,y,z,he,hx,hy,hz⟩ := h3 m hm (fun z d hz hd he => h ⟨z,d,hz,hd,he⟩)
  exact h1 n x y z hn he hx hy hz

end OMA.R_oeis_a283875_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2
