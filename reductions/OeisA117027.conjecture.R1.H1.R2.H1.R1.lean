import OMAReductions.R_OeisA117027_conjecture_R1_H1_R2
import Mathlib

/-! Reduce all odd moments to comparisons of integer multiples of prime gaps. -/

namespace OMA.R_OeisA117027_conjecture_R1_H1_R2_H1_R1

open Filter Finset
open scoped Topology

def H1 : Prop :=
  ∀ x : ℕ → ℝ, (∀ n, |x n| ≤ 1) →
    (∀ K i : ℕ, i < K → Tendsto (fun N : ℕ =>
      (∑ n ∈ range N, ((if (i:ℝ)+1 ≤ K*x n then (1:ℝ) else 0) -
        (if (i:ℝ)+1 ≤ K*(-x n) then (1:ℝ) else 0))) / N) atTop (𝓝 0)) →
    ∀ j : ℕ, Tendsto (fun N : ℕ =>
      (∑ n ∈ range N, x n ^ (2*j+1)) / (N:ℝ)) atTop (𝓝 0)

/-- Opposite tails at rational gap ratios have asymptotically equal counts. -/
def H2 : Prop :=
  let p (i : ℕ) : ℤ := Nat.nth Nat.Prime i
  let u (n : ℕ) : ℝ := (p (4*n+1) - p (4*n) : ℤ)
  let w (n : ℕ) : ℝ := (p (4*n+3) - p (4*n+2) : ℤ)
  ∀ a b : ℕ, 0 < a → a < b → Tendsto (fun N : ℕ =>
    (∑ n ∈ range N, ((if b*u n ≤ a*w n then (1:ℝ) else 0) -
      (if b*w n ≤ a*u n then (1:ℝ) else 0))) / N) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_OeisA117027_conjecture_R1_H1_R2.H1 := by
  intro recover tails
  let p (i : ℕ) : ℤ := Nat.nth Nat.Prime i
  let u (n : ℕ) : ℝ := (p (4*n+1) - p (4*n) : ℤ)
  let w (n : ℕ) : ℝ := (p (4*n+3) - p (4*n+2) : ℤ)
  let x (n : ℕ) := (w n - u n) / (w n + u n)
  have hmono : StrictMono p := by
    intro i j hij
    have h := Nat.nth_strictMono Nat.infinite_setOfPred_prime hij
    unfold p
    exact_mod_cast h
  have hu (n : ℕ) : 0 < u n :=
    Int.cast_pos.mpr (sub_pos.mpr (hmono (by omega : 4*n < 4*n+1)))
  have hw (n : ℕ) : 0 < w n :=
    Int.cast_pos.mpr (sub_pos.mpr (hmono (by omega : 4*n+2 < 4*n+3)))
  have hd (n : ℕ) := add_pos (hw n) (hu n)
  refine recover x (fun n => ?_) ?_
  · unfold x
    rw [abs_div, abs_of_pos (hd n), div_le_iff₀ (hd n), one_mul, abs_le]
    constructor <;> linarith only [hu n, hw n]
  intro K i hi
  let a := K-(i+1)
  let b := K+i+1
  have ha : (a:ℝ) = K - ((i:ℝ)+1) := by
    unfold a
    rw [Nat.cast_sub (by omega)]
    simp
  have hb : (b:ℝ) = K + (i:ℝ)+1 := by simp [b]
  have hp (n : ℕ) : (i:ℝ)+1 ≤ K*x n ↔ b*u n ≤ a*w n := by
    rw [ha, hb]
    unfold x
    rw [← mul_div_assoc, le_div_iff₀ (hd n)]
    constructor <;> intro h <;> linarith
  have hm (n : ℕ) : (i:ℝ)+1 ≤ K*(-x n) ↔ b*w n ≤ a*u n := by
    rw [ha, hb]
    unfold x
    rw [← neg_div, ← mul_div_assoc, le_div_iff₀ (hd n)]
    constructor <;> intro h <;> linarith
  simp_rw [hp, hm]
  by_cases h : 0 < a
  · exact tails a b h (by unfold a b; omega)
  have h0 : a = 0 := by omega
  have hb0 : (0:ℝ) < b := by exact_mod_cast (show 0 < b by unfold b; omega)
  have hp0 (n : ℕ) : ¬ (b:ℝ)*u n ≤ a*w n := by
    rw [h0, Nat.cast_zero, zero_mul]
    exact not_le.mpr (mul_pos hb0 (hu n))
  have hm0 (n : ℕ) : ¬ (b:ℝ)*w n ≤ a*u n := by
    rw [h0, Nat.cast_zero, zero_mul]
    exact not_le.mpr (mul_pos hb0 (hw n))
  simp only [hp0, hm0, if_false, sub_zero, sum_const_zero, zero_div]
  exact tendsto_const_nhds

end OMA.R_OeisA117027_conjecture_R1_H1_R2_H1_R1
