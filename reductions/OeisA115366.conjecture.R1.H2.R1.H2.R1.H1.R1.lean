import OMAReductions.R_OeisA115366_conjecture_R1_H2_R1_H2_R1

/-!
# A first-divisor sieve for the weighted quadratic prime count

Each excluded integer contributes only to its least prime divisor. The congruences
describe those disjoint classes without testing the quadratic for primality.
The remaining estimate compares the weighted number of exclusions to the full
interval lengths and the local factors modulo five.
-/
namespace OMA.R_OeisA115366_conjecture_R1_H2_R1_H2_R1_H1_R1

open Filter Finset OeisA115366

def H1 : Prop :=
  ∀ k p : ℕ, 1 ≤ k → (Nat.minFac (k^2 + 3*k + 1) = p ∧ p ≤ k+1 ↔
      Nat.Prime p ∧ p ≤ k+1 ∧ p ≠ 2 ∧ (2*k+3)^2 % p = 5 % p ∧
      ∀ q ∈ range p, Nat.Prime q → q ≠ 2 → (2*k+3)^2 % q ≠ 5 % q)

def H2 : Prop :=
  ∀ n : ℕ, a n + (∑ p ∈ range (10^n + 2),
      ((Icc 1 (10^n)).filter fun k : ℕ => Nat.minFac (k^2 + 3*k + 1) = p ∧ p ≤ k+1).card) = 10^n

def H3 : Prop :=
  let D := fun n : ℕ => ∑ p ∈ range (10^n + 2),
      ((Icc 1 (10^n)).filter fun k : ℕ => Nat.Prime p ∧ p ≤ k+1 ∧ p ≠ 2 ∧ (2*k+3)^2 % p = 5 % p ∧
      ∀ q ∈ range p, Nat.Prime q → q ≠ 2 → (2*k+3)^2 % q ≠ 5 % q).card
  let C := fun p : ℕ => if p.Prime then
    if p % 5 = 1 ∨ p % 5 = 4 then ((p:ℝ)-2)/(p-1)
    else if p % 5 = 2 ∨ p % 5 = 3 then (p:ℝ)/(p-1) else 1
    else 1
  let P := fun n : ℕ => (Nat.primeCounting' (10^n) : ℝ)
  ∀ᶠ n in atTop,
    |2 * ((∑ i ∈ range n, ((10:ℝ)^n - 10^i)) - ∑ i ∈ range n, ((D n : ℝ) - D i)) -
      (∏ p ∈ range n, C p) * (∑ i ∈ range n, (P n - P i))| ≤
      (∑ i ∈ range n, (P n - P i)) / 10000

theorem main : H1 → H2 → H3 → OMA.R_OeisA115366_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃
  let D := fun n : ℕ => ∑ p ∈ range (10^n + 2),
      ((Icc 1 (10^n)).filter fun k : ℕ => Nat.Prime p ∧ p ≤ k+1 ∧ p ≠ 2 ∧ (2*k+3)^2 % p = 5 % p ∧
      ∀ q ∈ range p, Nat.Prime q → q ≠ 2 → (2*k+3)^2 % q ≠ 5 % q).card
  have ha (n : ℕ) : (a n : ℝ) + D n = (10:ℝ)^n := by
    have he := h₂ n
    have eq : (∑ p ∈ range (10^n + 2),
      ((Icc 1 (10^n)).filter fun k : ℕ => Nat.minFac (k^2 + 3*k + 1) = p ∧ p ≤ k+1).card) = D n := by
      refine sum_congr rfl fun p _ => congrArg Finset.card (filter_congr ?_)
      exact fun k hk => h₁ k p (mem_Icc.mp hk).1
    rw [eq] at he
    exact_mod_cast he
  have hs (n : ℕ) : (∑ i ∈ range n, ((a n : ℝ) - a i)) =
      (∑ i ∈ range n, ((10:ℝ)^n - 10^i)) - ∑ i ∈ range n, ((D n : ℝ) - D i) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    linarith only [ha n, ha i]
  unfold OMA.R_OeisA115366_conjecture_R1_H2_R1_H2_R1.H1
  simp_rw [hs]
  exact h₃

end OMA.R_OeisA115366_conjecture_R1_H2_R1_H2_R1_H1_R1
