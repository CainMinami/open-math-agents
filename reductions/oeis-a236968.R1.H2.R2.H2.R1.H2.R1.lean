import OMAReductions.R_oeis_a236968_R1_H2_R2_H2_R1
import Mathlib

/-! Count simultaneous primes by a finite sieve.

For each of the three multipliers, restrict both x and n - d*x to lie
above the common square-root cutoff. Exclude the roots of a product
of four linear forms modulo each small prime. H1 performs the
inclusion-exclusion, H2 counts complete periods and the remainder,
and H3 recovers all four primality conditions from a survivor.
H4 is the remaining positivity estimate for the combined residue sums. -/

open Finset

namespace OMA.R_oeis_a236968_R1_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (I P : Finset ℕ) (F : ℕ → ℤ),
    (∑ A ∈ P.powerset, (-1 : ℤ)^A.card *
      ((I.filter fun x => ∀ p ∈ A, (p : ℤ) ∣ F x).card : ℤ)) =
    ((I.filter fun x => ∀ p ∈ P, ¬ (p : ℤ) ∣ F x).card : ℤ)

def H2 : Prop :=
  ∀ (n d L U : ℕ) (A : Finset ℕ), L ≤ U → (∀ p ∈ A, 0 < p) →
    let F := fun x : ℕ => (x : ℤ) * (6*((n : ℤ)-d*x)-1) *
      (6*((n : ℤ)-d*x)+1) * ((n : ℤ)+1-d-x)
    let Q := ∏ p ∈ A, p
    let R := fun x : ℕ => if ∀ p ∈ A, (p : ℤ) ∣ F x then (1 : ℤ) else 0
    let T := fun M : ℕ => ((M / Q : ℕ) : ℤ) * (∑ r ∈ range Q, R r) +
      ∑ r ∈ range (M % Q), R r
    (((Ico L U).filter fun x => ∀ p ∈ A, (p : ℤ) ∣ F x).card : ℤ) = T U - T L

def H3 : Prop :=
  ∀ n d x : ℕ, 20000 < n → (d = 3 ∨ d = 5 ∨ d = 7) →
    let B := Nat.sqrt (6*n+1)
    let F := fun x : ℕ => (x : ℤ) * (6*((n : ℤ)-d*x)-1) *
      (6*((n : ℤ)-d*x)+1) * ((n : ℤ)+1-d-x)
    x ∈ Ico (B+1) (max (B+1) ((n-B)/d)) →
    (∀ p ∈ Nat.primesLE B, ¬ (p : ℤ) ∣ F x) →
    x.Prime ∧ ¬ x ∣ d ∧ d*x < n ∧ (6*(n-d*x)-1).Prime ∧
      (6*(n-d*x)+1).Prime ∧ (n+1-d-x).Prime

def H4 : Prop :=
  ∀ n : ℕ, 20000 < n → n % 2 = 0 →
    let B := Nat.sqrt (6*n+1)
    0 < ∑ d ∈ ({3,5,7} : Finset ℕ),
      let F := fun x : ℕ => (x : ℤ) * (6*((n : ℤ)-d*x)-1) *
        (6*((n : ℤ)-d*x)+1) * ((n : ℤ)+1-d-x)
      let U := max (B+1) ((n-B)/d)
      ∑ A ∈ (Nat.primesLE B).powerset,
        let Q := ∏ p ∈ A, p
        let R := fun x : ℕ => if ∀ p ∈ A, (p : ℤ) ∣ F x then (1 : ℤ) else 0
        let T := fun M : ℕ => ((M / Q : ℕ) : ℤ) * (∑ r ∈ range Q, R r) +
          ∑ r ∈ range (M % Q), R r
        (-1 : ℤ)^A.card * (T U - T (B+1))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a236968_R1_H2_R2_H2_R1.H2 := by
  intro ie periodic primeFactors positive n hn he _local
  let B := Nat.sqrt (6*n+1)
  let P := Nat.primesLE B
  have pick {s : Finset ℕ} {f : ℕ → ℤ} (h : 0 < ∑ d ∈ s, f d) :
      ∃ d ∈ s, 0 < f d := by
    by_contra! hnop
    exact h.not_ge (sum_nonpos hnop)
  obtain ⟨d,hd,hpos⟩ := pick (positive n hn he)
  have hd' : d = 3 ∨ d = 5 ∨ d = 7 := by simpa using hd
  let F := fun x : ℕ => (x : ℤ) * (6*((n : ℤ)-d*x)-1) *
      (6*((n : ℤ)-d*x)+1) * ((n : ℤ)+1-d-x)
  let L := B+1
  let U := max L ((n-B)/d)
  let I := Ico L U
  have count : 0 < ((I.filter fun x => ∀ p ∈ P, ¬ (p : ℤ) ∣ F x).card : ℤ) := by
    rw [← ie I P F]
    refine lt_of_lt_of_eq hpos ?_
    apply sum_congr rfl
    intro A hA
    apply congrArg (fun y : ℤ => (-1 : ℤ)^A.card * y)
    exact (periodic n d L U A (le_max_left _ _) (fun p hp =>
      (Nat.prime_of_mem_primesLE ((mem_powerset.mp hA) hp)).pos)).symm
  have hc : 0 < (I.filter fun x => ∀ p ∈ P, ¬ (p : ℤ) ∣ F x).card := by exact_mod_cast count
  obtain ⟨x,hx⟩ := card_pos.mp hc
  obtain ⟨hm,hf⟩ := mem_filter.mp hx
  exact ⟨d,x,hd',primeFactors n d x hn hd' hm hf⟩

end OMA.R_oeis_a236968_R1_H2_R2_H2_R1_H2_R1
