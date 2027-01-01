import OMAReductions.R_oeis_a260197_R1
import Mathlib

/-!
# A260197. A common mass and a signed gap discrepancy

Source: https://oeis.org/A260197 (Zhi-Wei Sun).
Credit: @ckpxgfnksd-max. Statement by @divmxnd0x and first reduction
by @MonMothma1ABY in https://github.com/lefttosolve2/open-math-agents/pull/425436.

On the support of the squarefree weight, only prime divisors remain
in the logarithmic tail. Replacing the scaled count n*F by one gives
a single sum independent of the multiplier n and the choice of branch.
H2 controls the cost of this replacement with the outer signs intact.
-/

namespace OMA.R_oeis_a260197_R1_H1_R1

open Finset ArithmeticFunction

private lemma prime_tail (m d u : ℕ) (sq : Squarefree (m*d)) :
    Real.log m - (∑ r ∈ m.divisors with r ≤ u, vonMangoldt r) =
    ∑ r ∈ m.divisors with u < r ∧ r.Prime, Real.log r := by
  have full := sum_filter_add_sum_filter_not m.divisors (fun r => r ≤ u)
    (fun r => vonMangoldt r)
  rw [vonMangoldt_sum] at full
  rw [← full, add_sub_cancel_left, sum_filter, sum_filter]
  apply sum_congr rfl
  intro r hr
  by_cases le : r ≤ u
  · rw [if_neg (not_not.mpr le), if_neg (fun h => (not_lt_of_ge le) h.1)]
  rw [if_pos le]
  by_cases pr : r.Prime
  · rw [if_pos ⟨lt_of_not_ge le, pr⟩, vonMangoldt_apply_prime pr]
  rw [if_neg (fun h => pr h.2)]
  apply vonMangoldt_eq_zero_iff.mpr
  intro pp
  have div : r ∣ m*d := dvd_mul_of_dvd_left (Nat.mem_divisors.mp hr).1 d
  exact (moebius_ne_zero_iff_squarefree.mpr (sq.squarefree_of_dvd div))
    (moebius_apply_isPrimePow_not_prime pp pr)

/-- A single eventual lower bound with no prime-counting gaps. -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ u ≥ T,
  let X := u^3
  let Z := fun m : ℕ => ∑ r ∈ m.divisors with u < r ∧ r.Prime, Real.log r
  (X : ℝ) * (5/6) ≤ (∑ d ∈ Ioc 0 u, (moebius d : ℝ) *
      ∑ m ∈ Ioc u (X/d), Z m * (moebius (m*d) : ℝ)^2)

/-- A one-sided discrepancy bound along a subsequence for each choice
of branch and multiplier. The subtraction defining F is in the naturals. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 ≤ n → ∀ b : Bool, ∀ T : ℕ, ∃ u ≥ T,
  let X := u^3
  let Z := fun m : ℕ => ∑ r ∈ m.divisors with u < r ∧ r.Prime, Real.log r
  let J := fun k : ℕ => if b then Nat.nth Nat.Prime (k*n-1) else k*n
  let C := fun i : ℕ => Nat.primeCounting ((Nat.nth Nat.Prime i - 1) / n)
  let F := fun k => ((C (J k) - C (J k - 1) : ℕ) : ℝ)
  (∑ d ∈ Ioc 0 u, (moebius d : ℝ) *
      ∑ m ∈ Ioc u (X/d), Z m * ((moebius (m*d) : ℝ)^2 * (1 - (n : ℝ)*F (m*d)))) < (X : ℝ) / 6

theorem main : H1 → H2 → OMA.R_oeis_a260197_R1.H1 := by
  rintro ⟨T, mass⟩ cost n hn b
  obtain ⟨u, hu, hc⟩ := cost n hn b (max T n)
  refine ⟨u, (le_max_right _ _).trans hu, ?_⟩
  let X := u^3
  let Z := fun m : ℕ => ∑ r ∈ m.divisors with u < r ∧ r.Prime, Real.log r
  let J := fun k : ℕ => if b then Nat.nth Nat.Prime (k*n-1) else k*n
  let C := fun i : ℕ => Nat.primeCounting ((Nat.nth Nat.Prime i - 1) / n)
  let F := fun k => ((C (J k) - C (J k - 1) : ℕ) : ℝ)
  let L := fun m : ℕ => Real.log m - ∑ r ∈ m.divisors with r ≤ u, vonMangoldt r
  have hb := mass u ((le_max_left _ _).trans hu)
  change (X : ℝ) * (5/6) ≤ (∑ d ∈ Ioc 0 u, (moebius d : ℝ) *
      ∑ m ∈ Ioc u (X/d), Z m * (moebius (m*d) : ℝ)^2) at hb
  change (∑ d ∈ Ioc 0 u, (moebius d : ℝ) *
      ∑ m ∈ Ioc u (X/d), Z m * ((moebius (m*d) : ℝ)^2 * (1 - (n : ℝ)*F (m*d)))) < (X : ℝ) / 6 at hc
  change (X : ℝ) * (2/3) < (n : ℝ) * (∑ d ∈ Ioc 0 u, (moebius d : ℝ) *
      ∑ m ∈ Ioc u (X/d), L m * ((moebius (m*d) : ℝ)^2 * F (m*d)))
  have eq :
    (∑ d ∈ Ioc 0 u, (moebius d : ℝ) *
      ∑ m ∈ Ioc u (X/d), Z m * (moebius (m*d) : ℝ)^2) -
    (∑ d ∈ Ioc 0 u, (moebius d : ℝ) *
      ∑ m ∈ Ioc u (X/d), Z m * ((moebius (m*d) : ℝ)^2 * (1 - (n : ℝ)*F (m*d)))) =
    (n : ℝ) * (∑ d ∈ Ioc 0 u, (moebius d : ℝ) *
      ∑ m ∈ Ioc u (X/d), L m * ((moebius (m*d) : ℝ)^2 * F (m*d))) := by
    rw [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro d _
    rw [← mul_sub, ← sum_sub_distrib, mul_left_comm (n : ℝ) (moebius d : ℝ)]
    apply congrArg (fun y : ℝ => (moebius d : ℝ) * y)
    rw [mul_sum]
    apply sum_congr rfl
    intro m _
    by_cases sq : Squarefree (m*d)
    · have h : L m = Z m := prime_tail m d u sq
      rw [h]
      ring
    · simp [moebius_eq_zero_of_not_squarefree sq]
  linarith only [hb, hc, eq]

end OMA.R_oeis_a260197_R1_H1_R1
