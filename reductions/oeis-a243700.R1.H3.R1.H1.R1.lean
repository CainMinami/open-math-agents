import OMAReductions.R_oeis_a243700_R1_H3_R1
import Mathlib

open OMA.S_oeis_a243700 Filter Finset

namespace OMA.R_oeis_a243700_R1_H3_R1_H1_R1

/-- Every locally admissible prefix has an infinite valid extension.
Past its end, make each sum divisible by the current index and more
than twice the preceding sum. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), 1 ≤ n → a 0 = 0 → a 1 = 1 →
    (∀ i ∈ Icc 1 n, 1 ≤ a i) → Set.InjOn a ↑(Icc 1 n) →
    (∀ i ∈ Icc 1 n, a i ≤ n → a i ∣ ∑ j ∈ Icc 1 (a i), a j) →
    ∃ b, IsValidA243700 b ∧ ∀ i ≤ n, b i = a i

/-- Comparison with any legal value at an index not previously used. -/
def H2 : Prop :=
  (∀ (a : ℕ → ℕ) (n : ℕ), 1 ≤ n → a 0 = 0 → a 1 = 1 →
    (∀ i ∈ Icc 1 n, 1 ≤ a i) → Set.InjOn a ↑(Icc 1 n) →
    (∀ i ∈ Icc 1 n, a i ≤ n → a i ∣ ∑ j ∈ Icc 1 (a i), a j) →
    ∃ b, IsValidA243700 b ∧ ∀ i ≤ n, b i = a i) →
  ∀ a : ℕ → ℕ, IsA243700 a →
    ∀ n : ℕ, 2 ≤ n → (∀ j ∈ Ico 1 n, a j ≠ n) →
      ∀ x : ℕ, 1 ≤ x → x ≠ n → (∀ j ∈ Ico 1 n, a j ≠ x) →
      (x < n → x ∣ ∑ i ∈ Icc 1 x, a i) → a n ≤ x

/-- No earlier unused index can be skipped between a free position
and its value. A delayed value would force a still smaller delayed
value at the first intervening free position. -/
def H3 : Prop :=
  ∀ a : ℕ → ℕ, IsValidA243700 a →
    (∀ n : ℕ, 2 ≤ n → (∀ j ∈ Ico 1 n, a j ≠ n) →
      ∀ x : ℕ, 1 ≤ x → x ≠ n → (∀ j ∈ Ico 1 n, a j ≠ x) →
      (x < n → x ∣ ∑ i ∈ Icc 1 x, a i) → a n ≤ x) →
    ∀ n u v : ℕ, 1 ≤ u → u < n → n < v →
      (∀ j ∈ Ico 1 u, a j ≠ u) → (∀ j ∈ Ico 1 n, a j ≠ n) →
      (∀ j ∈ Ico 1 v, a j ≠ v) → u ≤ a n ∧ a n ≤ v

/-- A multiplicative interval eventually contains an index which has
not already occurred as a value. This only concerns the pattern of
occupied positions, independently of the prefix sum residues. -/
def H4 : Prop :=
  ∀ a : ℕ → ℕ, IsA243700 a → ∀ d : ℕ, 2 ≤ d →
    ∀ᶠ t : ℕ in atTop, ∃ k : ℕ, t < k ∧ k ≤ t + t/d ∧ ∀ j ∈ Ico 1 k, a j ≠ k

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a243700_R1_H3_R1.H1 := by
  intro ext localRule bracket gaps a _ ha ε hε
  obtain ⟨d,hd⟩ := exists_nat_gt (max (1/ε) 2)
  have d2 : 2 ≤ d := by
    have h : (2 : ℝ) < d := (le_max_right _ _).trans_lt hd
    exact_mod_cast h.le
  have hd' : 1 < (d : ℝ) * ε :=
    (div_lt_iff₀ hε).mp ((le_max_left _ _).trans_lt hd)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (gaps a ha d d2)
  filter_upwards [eventually_ge_atTop (2*N+2)] with n hn
  intro h
  have free (j : ℕ) (hj : j ∈ Ico 1 n) : a j ≠ n := by
    intro e
    have g := ha.1.2.2.2.2 j (mem_Ico.mp hj).1
    rw [e] at g
    exact h g
  have hdv : n / d * 2 ≤ n :=
    (Nat.mul_le_mul_left _ d2).trans (Nat.div_mul_le_self _ _)
  let t := n - n/d - 1
  have ht : t + n/d + 1 = n := by unfold t; omega
  obtain ⟨u,hu,hu',fu⟩ := hN t (by omega)
  obtain ⟨v,hv,hv',fv⟩ := hN n (by omega)
  have htd : t/d ≤ n/d := Nat.div_le_div_right (by omega)
  obtain ⟨lo,hi⟩ := bracket a ha.1 (localRule ext a ha) n u v
    (by omega) (by omega) hv fu free fv
  have hb : (n : ℝ) ≤ (a n : ℝ) + (↑(n/d) : ℝ) := by
    exact_mod_cast (show n ≤ a n + n/d by omega)
  have hc : (a n : ℝ) ≤ (n : ℝ) + (↑(n/d) : ℝ) := by exact_mod_cast hi.trans hv'
  have hmul : (↑(n/d) : ℝ) * d ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n d
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have dp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have small : (↑(n/d) : ℝ) < ε*n := by
    apply lt_of_mul_lt_mul_right _ dp.le
    exact lt_of_le_of_lt hmul (by nlinarith [mul_lt_mul_of_pos_right hd' np])
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ np]
    linarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ np]
    linarith

end OMA.R_oeis_a243700_R1_H3_R1_H1_R1

