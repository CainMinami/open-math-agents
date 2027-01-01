import OMAReductions.R_arxiv_1807_00908_R2_H2_R1
import Mathlib

/-!
For the 7x ± 1 map, certify forward descent after three or four odd steps.
We remove eight classes modulo 512 and forty additional classes modulo 4096.
The residual orbits are separated by the residue modulo four after three iterates.
-/

-- Source: https://arxiv.org/abs/1807.00908 (equation 2)
-- Credit: David Barina, @pyaf (statement), @Gonhog-Creator (tail reduction)

namespace OMA.R_arxiv_1807_00908_R2_H2_R1_H2_R1

open OMA.S_arxiv_1807_00908

-- A pair (a,b) represents a*t+b for every positive t. Zero slope flags
-- loss of the congruence information needed to decide the next branch.
private theorem certify (k M : ℕ) (rs : List ℕ) (n : ℕ) (hn : M ≤ n) (hM : 0 < M)
    (hr : n % M ∈ rs) :
    let step := fun p : ℕ × ℕ =>
      if p.1 % 2 = 0 ∧ p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
      else if p.1 % 4 = 0 ∧ p.2 % 4 = 1 then (7*p.1, 7*p.2 + 1)
      else if p.1 % 4 = 0 ∧ p.2 % 4 = 3 then (7*p.1, 7*p.2 - 1)
      else (0, 0)
    rs.all (fun r =>
      let p := step^[k] (M,r)
      decide (0 < p.1 ∧ p.1 < M ∧ p.2 ≤ r)) = true →
    ∃ m, 0 < m ∧ m < n ∧ ∃ i j : ℕ, f^[i] n = f^[j] m := by
  intro step ok
  let t := n / M
  have ht : 0 < t := Nat.div_pos hn hM
  have one : ∀ p : ℕ × ℕ, 0 < (step p).1 →
      0 < p.1 ∧ f (p.1*t + p.2) = (step p).1*t + (step p).2 := by
    rintro ⟨a,b⟩
    dsimp only [step]
    split
    · rename_i h
      have ha : a*t = 2*(a/2*t) := by
        rw [← Nat.mul_assoc, show 2*(a/2) = a by omega]
      change 0 < a/2 → 0 < a ∧ f (a*t+b) = a/2*t+b/2
      unfold f
      split_ifs <;> omega
    split
    · rename_i h
      have ha : a*t % 4 = 0 := by rw [Nat.mul_mod, h.1, zero_mul]; rfl
      change 0 < 7*a → 0 < a ∧ f (a*t+b) = 7*a*t+(7*b+1)
      rw [Nat.mul_assoc]
      unfold f
      split_ifs <;> omega
    split
    · rename_i h
      have ha : a*t % 4 = 0 := by rw [Nat.mul_mod, h.1, zero_mul]; rfl
      change 0 < 7*a → 0 < a ∧ f (a*t+b) = 7*a*t+(7*b-1)
      rw [Nat.mul_assoc]
      unfold f
      split_ifs <;> omega
    · exact fun h => absurd h (Nat.lt_irrefl 0)
  let start := (M, n % M)
  have he : M*t + n%M = n := Nat.div_add_mod n M
  have run (i : ℕ) : 0 < (step^[i] start).1 →
      f^[i] n = (step^[i] start).1*t + (step^[i] start).2 := by
    induction i with
    | zero => exact fun _ => he.symm
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro pos
      obtain ⟨old, move⟩ := one _ pos
      rw [ih old, move]
  have good : 0 < (step^[k] start).1 ∧ (step^[k] start).1 < M ∧
      (step^[k] start).2 ≤ n % M := of_decide_eq_true (List.all_eq_true.mp ok _ hr)
  refine ⟨(step^[k] start).1*t + (step^[k] start).2, Nat.add_pos_left (Nat.mul_pos good.1 ht) _, ?_, k, 0, run k good.1⟩
  exact (Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right good.2.1 ht) good.2.2).trans_eq he

def H1 : Prop := ∀ n : ℕ, 1000000 < n → n % 16 = 5 →
    n % 64 ∉ ([5,13,51,59] : List ℕ) →
    n % 343 ∉ ([36,50,111,146,197,232,293,307,4,39,143,157,186,200,304,339] : List ℕ) →
    (n % 7 ≠ 2 ∧ n % 7 ≠ 5 ∧ n % 49 ∉ ([8,20,29,41] : List ℕ)) →
    n % 512 ∉ ([37, 109, 149, 173, 285, 373, 485, 509] : List ℕ) →
    n % 4096 ∉ ([29, 85, 213, 293, 365, 421, 493, 677, 749, 805, 877, 957,
      1085, 1141, 1269, 1525, 1653, 1757, 1885, 1941, 1965, 2069, 2093, 2325,
      2349, 2453, 2477, 2789, 2813, 2917, 2941, 3173, 3197, 3301, 3325, 3381,
      3509, 3613, 3741, 3997] : List ℕ) →
    ∃ m, 0 < m ∧ m < n ∧ ∃ i j : ℕ, f^[i] n = f^[j] m

def H2 : Prop := ∀ n : ℕ, 1000000 < n → n % 16 = 13 →
    n % 64 ∉ ([5,13,51,59] : List ℕ) →
    n % 343 ∉ ([36,50,111,146,197,232,293,307,4,39,143,157,186,200,304,339] : List ℕ) →
    (n % 7 ≠ 2 ∧ n % 7 ≠ 5 ∧ n % 49 ∉ ([8,20,29,41] : List ℕ)) →
    n % 512 ∉ ([37, 109, 149, 173, 285, 373, 485, 509] : List ℕ) →
    n % 4096 ∉ ([29, 85, 213, 293, 365, 421, 493, 677, 749, 805, 877, 957,
      1085, 1141, 1269, 1525, 1653, 1757, 1885, 1941, 1965, 2069, 2093, 2325,
      2349, 2453, 2477, 2789, 2813, 2917, 2941, 3173, 3197, 3301, 3325, 3381,
      3509, 3613, 3741, 3997] : List ℕ) →
    ∃ m, 0 < m ∧ m < n ∧ ∃ i j : ℕ, f^[i] n = f^[j] m

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_arxiv_1807_00908_R2_H2_R1.H2 := by
  intro h₁ h₂ n hn h8 h64 h343 h7
  by_cases h3 : n % 512 ∈ ([37, 109, 149, 173, 285, 373, 485, 509] : List ℕ)
  · refine certify 12 512 _ n (by omega) (by decide) h3 ?_
    decide +kernel
  by_cases h4 : n % 4096 ∈ ([29, 85, 213, 293, 365, 421, 493, 677, 749, 805, 877, 957,
      1085, 1141, 1269, 1525, 1653, 1757, 1885, 1941, 1965, 2069, 2093, 2325,
      2349, 2453, 2477, 2789, 2813, 2917, 2941, 3173, 3197, 3301, 3325, 3381,
      3509, 3613, 3741, 3997] : List ℕ)
  · refine certify 16 4096 _ n (by omega) (by decide) h4 ?_
    decide +kernel
  rcases (show n % 16 = 5 ∨ n % 16 = 13 by omega) with h | h
  · exact h₁ n hn h h64 h343 h7 h3 h4
  · exact h₂ n hn h h64 h343 h7 h3 h4

end OMA.R_arxiv_1807_00908_R2_H2_R1_H2_R1
