import OMAReductions.R_oeis_a393273_R1

-- Reduction of oeis-a393273.R1.H2 to a finite certificate and a pointwise
-- power bound on consecutive-prime gaps.
-- Credit: @detochenko

namespace OMA.R_oeis_a393273_R1_H2_R2

def H1 : Prop := ∀ j : ℕ, 128 ≤ j →
  ((Nat.nth Nat.Prime (j + 2) - Nat.nth Nat.Prime (j + 1)) / 2) ^ 4 ≤ j ^ 3

def H2 : Prop := ∀ j : ℕ, j < 128 →
  (Nat.nth Nat.Prime (j + 2) - Nat.nth Nat.Prime (j + 1)) / 2 ≤ 42

private theorem root_four_le (n : ℕ) : n.sqrt.sqrt ^ 4 ≤ n := by
  have h : n.sqrt.sqrt ^ 2 ≤ n.sqrt := by simpa [pow_two] using Nat.sqrt_le n.sqrt
  calc
    n.sqrt.sqrt ^ 4 = (n.sqrt.sqrt ^ 2) ^ 2 := by ring
    _ ≤ n.sqrt ^ 2 := Nat.pow_le_pow_left h _
    _ ≤ n := by simpa [pow_two] using Nat.sqrt_le n

private theorem root_next_gt (n : ℕ) : n < (n.sqrt.sqrt + 1) ^ 4 := by
  have h₁ := Nat.lt_succ_sqrt n.sqrt
  have h₂ := Nat.lt_succ_sqrt n
  change n.sqrt < (n.sqrt.sqrt + 1) * (n.sqrt.sqrt + 1) at h₁
  change n < (n.sqrt + 1) * (n.sqrt + 1) at h₂
  calc
    n < (n.sqrt + 1) * (n.sqrt + 1) := h₂
    _ ≤ ((n.sqrt.sqrt + 1) * (n.sqrt.sqrt + 1)) *
        ((n.sqrt.sqrt + 1) * (n.sqrt.sqrt + 1)) := Nat.mul_le_mul (by omega) (by omega)
    _ = (n.sqrt.sqrt + 1) ^ 4 := by ring

private theorem root_pos {n : ℕ} (hn : 0 < n) : 0 < n.sqrt.sqrt := by
  by_contra! hh
  have hz : n.sqrt.sqrt = 0 := by omega
  have ht := root_next_gt n
  rw [hz] at ht
  norm_num at ht
  omega

private theorem root_cube_le {n : ℕ} (hn : 0 < n) : n.sqrt.sqrt ^ 3 ≤ n / n.sqrt.sqrt := by
  apply (Nat.le_div_iff_mul_le (root_pos hn)).2
  calc
    n.sqrt.sqrt ^ 3 * n.sqrt.sqrt = n.sqrt.sqrt ^ 4 := by ring
    _ ≤ n := root_four_le n

private theorem fortyTwo_le_bound {n : ℕ} (hn : 128 ≤ n) : 42 ≤ n / n.sqrt.sqrt := by
  have hr : 3 ≤ n.sqrt.sqrt := by
    rw [← (show Nat.sqrt (Nat.sqrt 128) = 3 by decide +kernel)]
    exact Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hn)
  by_cases he : n.sqrt.sqrt = 3
  · rw [he]
    change 128 / 3 ≤ n / 3
    exact Nat.div_le_div_right hn
  · have hr4 : 4 ≤ n.sqrt.sqrt := by omega
    exact (by decide : 42 ≤ 4 ^ 3).trans
      ((Nat.pow_le_pow_left hr4 3).trans (root_cube_le (by omega : 0 < n)))

theorem main : H1 → H2 → OMA.R_oeis_a393273_R1.H2 := by
  intro h₁ h₂
  change ∀ n : ℕ, 128 ≤ n → ∀ j : ℕ, j ≤ n →
    (Nat.nth Nat.Prime (j + 2) - Nat.nth Nat.Prime (j + 1)) / 2 ≤ n / n.sqrt.sqrt
  intro n hn j hj
  by_cases hs : j < 128
  · exact (h₂ j hs).trans (fortyTwo_le_bound hn)
  · apply (Nat.le_div_iff_mul_le (root_pos (by omega : 0 < n))).2
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc
      (((Nat.nth Nat.Prime (j + 2) - Nat.nth Nat.Prime (j + 1)) / 2) * n.sqrt.sqrt) ^ 4 =
          ((Nat.nth Nat.Prime (j + 2) - Nat.nth Nat.Prime (j + 1)) / 2) ^ 4 * n.sqrt.sqrt ^ 4 := by ring
      _ ≤ n ^ 3 * n := Nat.mul_le_mul
        ((h₁ j (by omega)).trans (Nat.pow_le_pow_left hj 3)) (root_four_le n)
      _ = n ^ 4 := by ring

end OMA.R_oeis_a393273_R1_H2_R2
