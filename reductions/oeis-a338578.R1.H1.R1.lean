import OMAReductions.R_oeis_a338578_R1
import Mathlib

/-!
For the small-divisor term in A338578, control the band mean and
the sum of pairwise distances separately. A start at or below the
threshold is at least t/2 below the mean. Charging its distances
to all the starts gives a bound without choosing a reference start.

Source https://oeis.org/A338578 (CC BY-SA 4.0), statement by
@timehub-uk and parent #423389 by @Rahpaka.
Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a338578_R1_H1_R1
open Finset

/-- A lower bound for the mean of the scaled truncated sums. -/
def H1 : Prop := ∃ T : ℕ, ∀ t ≥ T,
  let W := Ico (16*t^2-4*t) (16*(t+1)^2)
  let S := fun x : ℕ =>
    ∑ j ∈ range t, ∑ z ∈ (x+j+1).divisorsAntidiagonal.filter
      (fun z => z.1 ≤ t),
      ArithmeticFunction.moebius z.1 * (z.2.primeFactors.card : ℤ)
  let F := fun x => 4 * (Nat.log 2 t : ℤ) * S x
  3*(t : ℤ)*W.card ≤ 2*∑ x ∈ W, F x

/-- An upper bound invariant under adding a constant throughout a band. -/
def H2 : Prop := ∃ T : ℕ, ∀ t ≥ T,
  let W := Ico (16*t^2-4*t) (16*(t+1)^2)
  let S := fun x : ℕ =>
    ∑ j ∈ range t, ∑ z ∈ (x+j+1).divisorsAntidiagonal.filter
      (fun z => z.1 ≤ t),
      ArithmeticFunction.moebius z.1 * (z.2.primeFactors.card : ℤ)
  let F := fun x => 4 * (Nat.log 2 t : ℤ) * S x
  4*(∑ x ∈ W, ∑ y ∈ W, |F y - F x|) < (W.card : ℤ)*t^2

lemma few_low (W : Finset ℕ) (F : ℕ → ℤ) (t : ℕ)
    (level : 3*(t : ℤ)*W.card ≤ 2*∑ x ∈ W, F x)
    (spread : 4*(∑ x ∈ W, ∑ y ∈ W, |F y - F x|) < (W.card : ℤ)*t^2) :
    2*(W.filter fun x => F x ≤ t).card < t := by
  let B := W.filter fun x => F x ≤ t
  have far (x : ℕ) (hx : x ∈ B) :
      (W.card : ℤ)*t ≤ 2*∑ y ∈ W, |F y - F x| := by
    have cap := mul_le_mul_of_nonneg_left (mem_filter.mp hx).2
      (show 0 ≤ (W.card : ℤ) by positivity)
    have dist : (∑ y ∈ W, (F y - F x)) ≤ ∑ y ∈ W, |F y - F x| := by
      apply sum_le_sum
      intro y _
      exact le_abs_self (F y - F x)
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at dist
    linarith
  have total : (∑ _x ∈ B, (W.card : ℤ)*t) ≤
      ∑ x ∈ B, 2 * ∑ y ∈ W, |F y - F x| := sum_le_sum far
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at total
  have sub : (∑ x ∈ B, ∑ y ∈ W, |F y - F x|) ≤
      ∑ x ∈ W, ∑ y ∈ W, |F y - F x| := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro x _ _
    exact sum_nonneg fun _ _ => abs_nonneg _
  change 2*B.card < t
  by_contra! h
  have big : (t : ℤ) ≤ 2*(B.card : ℤ) := by exact_mod_cast h
  have scale := mul_le_mul_of_nonneg_right big
    (show 0 ≤ (W.card : ℤ)*t by positivity)
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a338578_R1.H1 := by
  rintro ⟨A, level⟩ ⟨B, spread⟩
  refine ⟨max A B, ?_⟩
  intro t ht
  let W := Ico (16*t^2-4*t) (16*(t+1)^2)
  let S := fun x : ℕ =>
    ∑ j ∈ range t, ∑ z ∈ (x+j+1).divisorsAntidiagonal.filter
      (fun z => z.1 ≤ t),
      ArithmeticFunction.moebius z.1 * (z.2.primeFactors.card : ℤ)
  let F := fun x => 4 * (Nat.log 2 t : ℤ) * S x
  exact few_low W F t (level t ((le_max_left A B).trans ht))
    (spread t ((le_max_right A B).trans ht))

end OMA.R_oeis_a338578_R1_H1_R1
