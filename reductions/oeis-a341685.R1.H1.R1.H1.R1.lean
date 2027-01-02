import OMAReductions.R_oeis_a341685_R1_H1_R1
import Mathlib

/-!
Write S(m) for the sum to (3m-1)! and V(m) for the 3-adic order of (3m)!.
The three summands in each block have sum congruent to (3m)! modulo
3*(3m)!, and all subsequent blocks vanish at that precision. For a
relation of minimal degree, the derivative has a finite limiting order e.
Taylor expansion then forces the exact order V(m)+e for every m>e.
It remains to rule out this fixed offset in the orders of evaluation.
-/

namespace OMA.R_oeis_a341685_R1_H1_R1_H1_R1

open Finset Polynomial

def H1 : Prop :=
  ∀ m N : ℕ, m < N → m ≤ (3*m).factorial.factorization 3 ∧
    ∃ u : ℤ, ¬ (3:ℤ) ∣ u ∧
      (∑ k ∈ range (3*N), (k.factorial : ℤ)) =
        (∑ k ∈ range (3*m), (k.factorial : ℤ)) + 3^((3*m).factorial.factorization 3)*u

def H2 : Prop :=
  ∀ (P : ℤ[X]) (x h : ℤ), ∃ y : ℤ,
      P.eval (x+h) = P.eval x + h*(derivative P).eval x + h^2*y

def H3 : Prop :=
  ∀ (S : ℕ → ℤ) (V : ℕ → ℕ),
    (∀ m N : ℕ, m < N → m ≤ V m ∧
      ∃ u : ℤ, ¬ (3:ℤ) ∣ u ∧ S N = S m + 3^(V m)*u) →
    (∀ (P : ℤ[X]) (x h : ℤ), ∃ y : ℤ,
      P.eval (x+h) = P.eval x + h*(derivative P).eval x + h^2*y) →
    ∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ 10 → (∀ n : ℕ, (3:ℤ)^n ∣ P.eval (S n)) →
    ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.natDegree ≤ 10 ∧ ∃ e : ℕ, ∀ m : ℕ, e < m →
      (3:ℤ)^(V m + e) ∣ Q.eval (S m) ∧ ¬ (3:ℤ)^(V m + e + 1) ∣ Q.eval (S m)

def H4 : Prop :=
  let S := (fun m : ℕ => ∑ k ∈ range (3*m), (k.factorial : ℤ))
  let V := (fun m : ℕ => (3*m).factorial.factorization 3)
  ¬ ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.natDegree ≤ 10 ∧ ∃ e : ℕ, ∀ m : ℕ, e < m →
      (3:ℤ)^(V m + e) ∣ Q.eval (S m) ∧ ¬ (3:ℤ)^(V m + e + 1) ∣ Q.eval (S m)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a341685_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 P hd hi _ _ _
  by_contra! hn
  exact h4 (h3 (fun m : ℕ => ∑ k ∈ range (3*m), (k.factorial : ℤ))
    (fun m : ℕ => (3*m).factorial.factorization 3) h1 h2 P hi.ne_zero hd hn)

end OMA.R_oeis_a341685_R1_H1_R1_H1_R1
