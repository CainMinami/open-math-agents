import OMAReductions.R_oeis_a161622_R2_H2_R1
import Mathlib

private theorem next_desc (n k : ℕ) :
    (n.descFactorial (k+1) : ℝ) = ((n:ℝ) - k) * (n.descFactorial k : ℝ) := by
  rw [Nat.descFactorial_succ]
  by_cases h : k ≤ n
  · rw [Nat.cast_mul, Nat.cast_sub h]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n < k)]
    simp

private theorem choices (n : ℕ) :
    (n.choose 2 : ℝ) = n * ((n:ℝ)-1) / 2 ∧
    (n.choose 3 : ℝ) = n * ((n:ℝ)-1) * (n-2) / 6 ∧
    (n.choose 4 : ℝ) = n * ((n:ℝ)-1) * (n-2) * (n-3) / 24 := by
  have h (k : ℕ) : (n.descFactorial k : ℝ) = (k.factorial:ℝ) * n.choose k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have a := h 2
  have b := h 3
  have c := h 4
  rw [next_desc n 3, next_desc n 2, next_desc n 1] at c
  rw [next_desc n 2, next_desc n 1] at b
  rw [next_desc n 1] at a
  norm_num [Nat.factorial] at a b c
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem OMA.solution : OMA.R_oeis_a161622_R2_H2_R1.H1 := by
  intro x y
  obtain ⟨xa,xb,xc⟩ := choices x
  obtain ⟨ya,yb,yc⟩ := choices y
  have lower : 0 ≤ ((x:ℝ)+y) * ((x:ℝ)+y-1) := by
    by_cases h : x+y = 0
    · simp [show x=0 by omega, show y=0 by omega]
    · have hp : (1:ℝ) ≤ (x:ℝ)+y := by exact_mod_cast (show 1 ≤ x+y by omega)
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hp)
  dsimp only
  rw [xa,xb,xc,ya,yb,yc]
  have ident :
      48 * ((x:ℝ)*(x-1)*(x-2)*(x-3)/24 + (y:ℝ)*(y-1)*(y-2)*(y-3)/24 +
        ((x:ℝ)*(x-1)/2) * ((y:ℝ)*(y-1)/2) -
        (x:ℝ)*(x-1)*(x-2)/6*y - (x:ℝ)*((y:ℝ)*(y-1)*(y-2)/6)) +
        42*((x:ℝ)+y)^2 - ((x:ℝ)-y)^4 =
      (((x:ℝ)-y)^2 - 6*((x:ℝ)+y))^2 + 16*((x:ℝ)-y)^2 + 12*((x:ℝ)+y)*((x:ℝ)+y-1) := by ring
  linarith only [ident, sq_nonneg (((x:ℝ)-y)^2 - 6*((x:ℝ)+y)), sq_nonneg ((x:ℝ)-y), lower]
