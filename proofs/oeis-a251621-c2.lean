import OMAStatements.S_oeis_a251621_c2
import Mathlib

namespace A251621Proof
open OMA.S_oeis_a251621_c2

theorem next_eq (l : List ℕ) (c : ℕ)
    (hc : c ∉ l ∧ 1 < Nat.gcd c (l.getD 1 0) ∧ Nat.gcd c (l.headD 0) = 1)
    (hlt : ∀ m < c, ¬ (m ∉ l ∧ 1 < Nat.gcd m (l.getD 1 0) ∧ Nat.gcd m (l.headD 0) = 1)) : next l = c :=
  le_antisymm (Nat.sInf_le hc) (le_csInf ⟨c, hc⟩ fun m hm => not_lt.1 fun h => hlt m h hm)

theorem terms_succ {k : ℕ} {l : List ℕ} (h : terms k = l) : terms (k + 1) = next l :: l := by
  rw [terms, h]

theorem t0 : terms 0 = [3, 2, 1] := rfl

theorem t1 : terms 1 = [4, 3, 2, 1] := by
  rw [terms_succ t0, next_eq _ 4 (by decide +kernel) (by decide +kernel)]

theorem t2 : terms 2 = [9, 4, 3, 2, 1] := by
  rw [terms_succ t1, next_eq _ 9 (by decide +kernel) (by decide +kernel)]

theorem t3 : terms 3 = [8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t2, next_eq _ 8 (by decide +kernel) (by decide +kernel)]

theorem t4 : terms 4 = [15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t3, next_eq _ 15 (by decide +kernel) (by decide +kernel)]

theorem t5 : terms 5 = [14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t4, next_eq _ 14 (by decide +kernel) (by decide +kernel)]

theorem t6 : terms 6 = [5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t5, next_eq _ 5 (by decide +kernel) (by decide +kernel)]

theorem t7 : terms 7 = [6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t6, next_eq _ 6 (by decide +kernel) (by decide +kernel)]

theorem t8 : terms 8 = [25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t7, next_eq _ 25 (by decide +kernel) (by decide +kernel)]

theorem t9 : terms 9 = [12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t8, next_eq _ 12 (by decide +kernel) (by decide +kernel)]

theorem t10 : terms 10 = [35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t9, next_eq _ 35 (by decide +kernel) (by decide +kernel)]

theorem t11 : terms 11 = [16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t10, next_eq _ 16 (by decide +kernel) (by decide +kernel)]

theorem t12 : terms 12 = [7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t11, next_eq _ 7 (by decide +kernel) (by decide +kernel)]

theorem t13 : terms 13 = [10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t12, next_eq _ 10 (by decide +kernel) (by decide +kernel)]

theorem t14 : terms 14 = [21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t13, next_eq _ 21 (by decide +kernel) (by decide +kernel)]

theorem t15 : terms 15 = [20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t14, next_eq _ 20 (by decide +kernel) (by decide +kernel)]

theorem t16 : terms 16 = [27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t15, next_eq _ 27 (by decide +kernel) (by decide +kernel)]

theorem t17 : terms 17 = [22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t16, next_eq _ 22 (by decide +kernel) (by decide +kernel)]

theorem t18 : terms 18 = [39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t17, next_eq _ 39 (by decide +kernel) (by decide +kernel)]

theorem t19 : terms 19 = [11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t18, next_eq _ 11 (by decide +kernel) (by decide +kernel)]

theorem t20 : terms 20 = [13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t19, next_eq _ 13 (by decide +kernel) (by decide +kernel)]

theorem t21 : terms 21 = [33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t20, next_eq _ 33 (by decide +kernel) (by decide +kernel)]

theorem t22 : terms 22 = [26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t21, next_eq _ 26 (by decide +kernel) (by decide +kernel)]

theorem t23 : terms 23 = [45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t22, next_eq _ 45 (by decide +kernel) (by decide +kernel)]

theorem t24 : terms 24 = [28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t23, next_eq _ 28 (by decide +kernel) (by decide +kernel)]

theorem t25 : terms 25 = [51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t24, next_eq _ 51 (by decide +kernel) (by decide +kernel)]

theorem t26 : terms 26 = [32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t25, next_eq _ 32 (by decide +kernel) (by decide +kernel)]

theorem t27 : terms 27 = [17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t26, next_eq _ 17 (by decide +kernel) (by decide +kernel)]

theorem t28 : terms 28 = [18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t27, next_eq _ 18 (by decide +kernel) (by decide +kernel)]

theorem t29 : terms 29 = [85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t28, next_eq _ 85 (by decide +kernel) (by decide +kernel)]

theorem t30 : terms 30 = [24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t29, next_eq _ 24 (by decide +kernel) (by decide +kernel)]

theorem t31 : terms 31 = [55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t30, next_eq _ 55 (by decide +kernel) (by decide +kernel)]

theorem t32 : terms 32 = [34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t31, next_eq _ 34 (by decide +kernel) (by decide +kernel)]

theorem t33 : terms 33 = [65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t32, next_eq _ 65 (by decide +kernel) (by decide +kernel)]

theorem t34 : terms 34 = [36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t33, next_eq _ 36 (by decide +kernel) (by decide +kernel)]

theorem t35 : terms 35 = [91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t34, next_eq _ 91 (by decide +kernel) (by decide +kernel)]

theorem t36 : terms 36 = [30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t35, next_eq _ 30 (by decide +kernel) (by decide +kernel)]

theorem t37 : terms 37 = [49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t36, next_eq _ 49 (by decide +kernel) (by decide +kernel)]

theorem t38 : terms 38 = [38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t37, next_eq _ 38 (by decide +kernel) (by decide +kernel)]

theorem t39 : terms 39 = [63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t38, next_eq _ 63 (by decide +kernel) (by decide +kernel)]

theorem t40 : terms 40 = [19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t39, next_eq _ 19 (by decide +kernel) (by decide +kernel)]

theorem t41 : terms 41 = [42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t40, next_eq _ 42 (by decide +kernel) (by decide +kernel)]

theorem t42 : terms 42 = [95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t41, next_eq _ 95 (by decide +kernel) (by decide +kernel)]

theorem t43 : terms 43 = [44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t42, next_eq _ 44 (by decide +kernel) (by decide +kernel)]

theorem t44 : terms 44 = [57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t43, next_eq _ 57 (by decide +kernel) (by decide +kernel)]

theorem t45 : terms 45 = [40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t44, next_eq _ 40 (by decide +kernel) (by decide +kernel)]

theorem t46 : terms 46 = [69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t45, next_eq _ 69 (by decide +kernel) (by decide +kernel)]

theorem t47 : terms 47 = [50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t46, next_eq _ 50 (by decide +kernel) (by decide +kernel)]

theorem t48 : terms 48 = [23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t47, next_eq _ 23 (by decide +kernel) (by decide +kernel)]

theorem t49 : terms 49 = [48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t48, next_eq _ 48 (by decide +kernel) (by decide +kernel)]

theorem t50 : terms 50 = [115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t49, next_eq _ 115 (by decide +kernel) (by decide +kernel)]

theorem t51 : terms 51 = [52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t50, next_eq _ 52 (by decide +kernel) (by decide +kernel)]

theorem t52 : terms 52 = [75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t51, next_eq _ 75 (by decide +kernel) (by decide +kernel)]

theorem t53 : terms 53 = [46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t52, next_eq _ 46 (by decide +kernel) (by decide +kernel)]

theorem t54 : terms 54 = [81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t53, next_eq _ 81 (by decide +kernel) (by decide +kernel)]

theorem t55 : terms 55 = [56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t54, next_eq _ 56 (by decide +kernel) (by decide +kernel)]

theorem t56 : terms 56 = [87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t55, next_eq _ 87 (by decide +kernel) (by decide +kernel)]

theorem t57 : terms 57 = [62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t56, next_eq _ 62 (by decide +kernel) (by decide +kernel)]

theorem t58 : terms 58 = [29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t57, next_eq _ 29 (by decide +kernel) (by decide +kernel)]

theorem t59 : terms 59 = [31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t58, next_eq _ 31 (by decide +kernel) (by decide +kernel)]

theorem t60 : terms 60 = [58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t59, next_eq _ 58 (by decide +kernel) (by decide +kernel)]

theorem t61 : terms 61 = [93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t60, next_eq _ 93 (by decide +kernel) (by decide +kernel)]

theorem t62 : terms 62 = [64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t61, next_eq _ 64 (by decide +kernel) (by decide +kernel)]

theorem t63 : terms 63 = [99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t62, next_eq _ 99 (by decide +kernel) (by decide +kernel)]

theorem t64 : terms 64 = [68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t63, next_eq _ 68 (by decide +kernel) (by decide +kernel)]

theorem t65 : terms 65 = [77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t64, next_eq _ 77 (by decide +kernel) (by decide +kernel)]

theorem t66 : terms 66 = [54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t65, next_eq _ 54 (by decide +kernel) (by decide +kernel)]

theorem t67 : terms 67 = [119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t66, next_eq _ 119 (by decide +kernel) (by decide +kernel)]

theorem t68 : terms 68 = [60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t67, next_eq _ 60 (by decide +kernel) (by decide +kernel)]

theorem t69 : terms 69 = [133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t68, next_eq _ 133 (by decide +kernel) (by decide +kernel)]

theorem t70 : terms 70 = [66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t69, next_eq _ 66 (by decide +kernel) (by decide +kernel)]

theorem t71 : terms 71 = [161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t70, next_eq _ 161 (by decide +kernel) (by decide +kernel)]

theorem t72 : terms 72 = [72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t71, next_eq _ 72 (by decide +kernel) (by decide +kernel)]

theorem t73 : terms 73 = [175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t72, next_eq _ 175 (by decide +kernel) (by decide +kernel)]

theorem t74 : terms 74 = [74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t73, next_eq _ 74 (by decide +kernel) (by decide +kernel)]

theorem t75 : terms 75 = [105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t74, next_eq _ 105 (by decide +kernel) (by decide +kernel)]

theorem t76 : terms 76 = [37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t75, next_eq _ 37 (by decide +kernel) (by decide +kernel)]

theorem t77 : terms 77 = [70, 37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t76, next_eq _ 70 (by decide +kernel) (by decide +kernel)]

theorem t78 : terms 78 = [111, 70, 37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t77, next_eq _ 111 (by decide +kernel) (by decide +kernel)]

theorem t79 : terms 79 = [76, 111, 70, 37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t78, next_eq _ 76 (by decide +kernel) (by decide +kernel)]

theorem t80 : terms 80 = [117, 76, 111, 70, 37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t79, next_eq _ 117 (by decide +kernel) (by decide +kernel)]

theorem t81 : terms 81 = [80, 117, 76, 111, 70, 37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t80, next_eq _ 80 (by decide +kernel) (by decide +kernel)]

theorem t82 : terms 82 = [123, 80, 117, 76, 111, 70, 37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t81, next_eq _ 123 (by decide +kernel) (by decide +kernel)]

theorem t83 : terms 83 = [86, 123, 80, 117, 76, 111, 70, 37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t82, next_eq _ 86 (by decide +kernel) (by decide +kernel)]

theorem t84 : terms 84 = [41, 86, 123, 80, 117, 76, 111, 70, 37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t83, next_eq _ 41 (by decide +kernel) (by decide +kernel)]

theorem t85 : terms 85 = [43, 41, 86, 123, 80, 117, 76, 111, 70, 37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t84, next_eq _ 43 (by decide +kernel) (by decide +kernel)]

theorem t86 : terms 86 = [82, 43, 41, 86, 123, 80, 117, 76, 111, 70, 37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t85, next_eq _ 82 (by decide +kernel) (by decide +kernel)]

theorem t87 : terms 87 = [129, 82, 43, 41, 86, 123, 80, 117, 76, 111, 70, 37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t86, next_eq _ 129 (by decide +kernel) (by decide +kernel)]

theorem t88 : terms 88 = [88, 129, 82, 43, 41, 86, 123, 80, 117, 76, 111, 70, 37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t87, next_eq _ 88 (by decide +kernel) (by decide +kernel)]

theorem t89 : terms 89 = [135, 88, 129, 82, 43, 41, 86, 123, 80, 117, 76, 111, 70, 37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t88, next_eq _ 135 (by decide +kernel) (by decide +kernel)]

theorem t90 : terms 90 = [92, 135, 88, 129, 82, 43, 41, 86, 123, 80, 117, 76, 111, 70, 37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t89, next_eq _ 92 (by decide +kernel) (by decide +kernel)]

theorem t91 : terms 91 = [125, 92, 135, 88, 129, 82, 43, 41, 86, 123, 80, 117, 76, 111, 70, 37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t90, next_eq _ 125 (by decide +kernel) (by decide +kernel)]

theorem t92 : terms 92 = [78, 125, 92, 135, 88, 129, 82, 43, 41, 86, 123, 80, 117, 76, 111, 70, 37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t91, next_eq _ 78 (by decide +kernel) (by decide +kernel)]

theorem t93 : terms 93 = [145, 78, 125, 92, 135, 88, 129, 82, 43, 41, 86, 123, 80, 117, 76, 111, 70, 37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t92, next_eq _ 145 (by decide +kernel) (by decide +kernel)]

theorem t94 : terms 94 = [84, 145, 78, 125, 92, 135, 88, 129, 82, 43, 41, 86, 123, 80, 117, 76, 111, 70, 37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t93, next_eq _ 84 (by decide +kernel) (by decide +kernel)]

theorem t95 : terms 95 = [155, 84, 145, 78, 125, 92, 135, 88, 129, 82, 43, 41, 86, 123, 80, 117, 76, 111, 70, 37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t94, next_eq _ 155 (by decide +kernel) (by decide +kernel)]

theorem t96 : terms 96 = [94, 155, 84, 145, 78, 125, 92, 135, 88, 129, 82, 43, 41, 86, 123, 80, 117, 76, 111, 70, 37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t95, next_eq _ 94 (by decide +kernel) (by decide +kernel)]

theorem t97 : terms 97 = [165, 94, 155, 84, 145, 78, 125, 92, 135, 88, 129, 82, 43, 41, 86, 123, 80, 117, 76, 111, 70, 37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t96, next_eq _ 165 (by decide +kernel) (by decide +kernel)]

theorem t98 : terms 98 = [47, 165, 94, 155, 84, 145, 78, 125, 92, 135, 88, 129, 82, 43, 41, 86, 123, 80, 117, 76, 111, 70, 37, 105, 74, 175, 72, 161, 66, 133, 60, 119, 54, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 46, 75, 52, 115, 48, 23, 50, 69, 40, 57, 44, 95, 42, 19, 63, 38, 49, 30, 91, 36, 65, 34, 55, 24, 85, 18, 17, 32, 51, 28, 45, 26, 33, 13, 11, 39, 22, 27, 20, 21, 10, 7, 16, 35, 12, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1] := by
  rw [terms_succ t97, next_eq _ 47 (by decide +kernel) (by decide +kernel)]

def Y : List ℕ := [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 25, 12, 35, 16, 7, 10, 21, 20, 27, 22, 39, 11, 13, 33, 26, 45, 28, 51, 32, 17, 18, 85, 24, 55, 34, 65, 36, 91, 30, 49, 38, 63, 19, 42, 95, 44, 57, 40, 69, 50, 23, 48, 115, 52, 75, 46, 81, 56, 87, 62, 29, 31, 58, 93, 64, 99, 68, 77, 54, 119, 60, 133, 66, 161, 72, 175, 74, 105, 37, 70, 111, 76, 117, 80, 123, 86, 41, 43, 82, 129, 88, 135, 92, 125, 78, 145, 84, 155, 94, 165, 47]

theorem len (n : ℕ) : (terms n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

theorem pre (n d : ℕ) : ∃ X, (terms (n + d)).reverse = (terms n).reverse ++ X := by
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨X, hX⟩ := ih
    refine ⟨X ++ [next (terms (n + d))], ?_⟩
    rw [← Nat.add_assoc, terms, List.reverse_cons, hX, List.append_assoc]

theorem tY : (terms 98).reverse = Y := by rw [t98]; rfl

theorem y_eq (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 101) : y i = Y.getD (i - 1) 0 := by
  unfold y
  rw [if_neg (by omega), ← tY]
  rcases le_total i 98 with h | h
  · obtain ⟨X, hX⟩ := pre i (98 - i)
    rw [show i + (98 - i) = 98 by omega] at hX
    rw [hX, List.getD_append _ _ _ _ (by rw [List.length_reverse, len]; omega)]
  · obtain ⟨X, hX⟩ := pre 98 (i - 98)
    rw [show 98 + (i - 98) = i by omega] at hX
    rw [hX, List.getD_append _ _ _ _ (by rw [List.length_reverse, len]; omega)]

theorem S_eq (j c : ℕ) (hcK : c ≤ 101)
    (h1 : ∀ m < j + 1, 1 ≤ m → ∃ i < c + 1, 1 ≤ i ∧ Y.getD (i - 1) 0 = m)
    (h2 : ∃ m0 < j + 1, 1 ≤ m0 ∧ ∀ i < c, 1 ≤ i → Y.getD (i - 1) 0 ≠ m0) : S j = c := by
  have hmem : ∀ m : ℕ, 1 ≤ m → m ≤ j → ∃ i : ℕ, 1 ≤ i ∧ i ≤ c ∧ y i = m := by
    intro m hm1 hm2
    obtain ⟨i, hi, hi1, hy⟩ := h1 m (by omega) hm1
    exact ⟨i, hi1, by omega, by rw [y_eq i hi1 (by omega)]; exact hy⟩
  have hm' : c ∈ {k : ℕ | ∀ m : ℕ, 1 ≤ m → m ≤ j → ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ y i = m} := hmem
  unfold S
  apply le_antisymm (Nat.sInf_le hm')
  apply le_csInf ⟨c, hm'⟩
  intro k hk
  by_contra hlt
  obtain ⟨m0, hm0, hm01, hne⟩ := h2
  obtain ⟨i, hi1, hik, hy⟩ := hk m0 hm01 (by omega)
  rw [y_eq i hi1 (by omega)] at hy
  exact hne i (by omega) hi1 hy

theorem bnd_step {r b e : ℕ} (h : bnd r = b) (hbe : b < e)
    (hin : ∀ j, b < j → j < e → S (j + 1) = S (b + 1)) (hout : S (e + 1) ≠ S (b + 1)) : bnd (r + 1) = e := by
  rw [bnd, h]
  exact le_antisymm (Nat.sInf_le ⟨hbe, hout⟩)
    (le_csInf ⟨e, hbe, hout⟩ fun j ⟨hj1, hj2⟩ => not_lt.1 fun hlt => hj2 (hin j hj1 hlt))

theorem s1 : S 1 = 1 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s2 : S 2 = 2 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s3 : S 3 = 3 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s4 : S 4 = 4 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s5 : S 5 = 9 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s6 : S 6 = 10 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s7 : S 7 = 15 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s8 : S 8 = 15 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s9 : S 9 = 15 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s10 : S 10 = 16 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s11 : S 11 = 22 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s12 : S 12 = 22 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s13 : S 13 = 23 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s14 : S 14 = 23 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s15 : S 15 = 23 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s16 : S 16 = 23 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s17 : S 17 = 30 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s18 : S 18 = 31 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s19 : S 19 = 43 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s20 : S 20 = 43 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s21 : S 21 = 43 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s22 : S 22 = 43 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s23 : S 23 = 51 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s24 : S 24 = 51 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s25 : S 25 = 51 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s26 : S 26 = 51 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s27 : S 27 = 51 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s28 : S 28 = 51 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s29 : S 29 = 61 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s30 : S 30 = 61 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s31 : S 31 = 62 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s32 : S 32 = 62 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s33 : S 33 = 62 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s34 : S 34 = 62 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s35 : S 35 = 62 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s36 : S 36 = 62 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s37 : S 37 = 79 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s38 : S 38 = 79 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s39 : S 39 = 79 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s40 : S 40 = 79 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s41 : S 41 = 87 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s42 : S 42 = 87 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s43 : S 43 = 88 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s44 : S 44 = 88 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s45 : S 45 = 88 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s46 : S 46 = 88 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem s47 : S 47 = 101 := S_eq _ _ (by norm_num) (by decide +kernel) (by decide +kernel)

theorem b0 : bnd 0 = 0 := rfl

theorem b1 : bnd 1 = 1 :=
  bnd_step (r := 0) b0 (by norm_num)
    (by intro j h1 h2; omega)
    (by norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])

theorem b2 : bnd 2 = 2 :=
  bnd_step (r := 1) b1 (by norm_num)
    (by intro j h1 h2; omega)
    (by norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])

theorem b3 : bnd 3 = 3 :=
  bnd_step (r := 2) b2 (by norm_num)
    (by intro j h1 h2; omega)
    (by norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])

theorem b4 : bnd 4 = 4 :=
  bnd_step (r := 3) b3 (by norm_num)
    (by intro j h1 h2; omega)
    (by norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])

theorem b5 : bnd 5 = 5 :=
  bnd_step (r := 4) b4 (by norm_num)
    (by intro j h1 h2; omega)
    (by norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])

theorem b6 : bnd 6 = 6 :=
  bnd_step (r := 5) b5 (by norm_num)
    (by intro j h1 h2; omega)
    (by norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])

theorem b7 : bnd 7 = 9 :=
  bnd_step (r := 6) b6 (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])
    (by norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])

theorem b8 : bnd 8 = 10 :=
  bnd_step (r := 7) b7 (by norm_num)
    (by intro j h1 h2; omega)
    (by norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])

theorem b9 : bnd 9 = 12 :=
  bnd_step (r := 8) b8 (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])
    (by norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])

theorem b10 : bnd 10 = 16 :=
  bnd_step (r := 9) b9 (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])
    (by norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])

theorem b11 : bnd 11 = 17 :=
  bnd_step (r := 10) b10 (by norm_num)
    (by intro j h1 h2; omega)
    (by norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])

theorem b12 : bnd 12 = 18 :=
  bnd_step (r := 11) b11 (by norm_num)
    (by intro j h1 h2; omega)
    (by norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])

theorem b13 : bnd 13 = 22 :=
  bnd_step (r := 12) b12 (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])
    (by norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])

theorem b14 : bnd 14 = 28 :=
  bnd_step (r := 13) b13 (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])
    (by norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])

theorem b15 : bnd 15 = 30 :=
  bnd_step (r := 14) b14 (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])
    (by norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])

theorem b16 : bnd 16 = 36 :=
  bnd_step (r := 15) b15 (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])
    (by norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])

theorem b17 : bnd 17 = 40 :=
  bnd_step (r := 16) b16 (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])
    (by norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])

theorem b18 : bnd 18 = 42 :=
  bnd_step (r := 17) b17 (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])
    (by norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])

theorem b19 : bnd 19 = 46 :=
  bnd_step (r := 18) b18 (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])
    (by norm_num [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47])

theorem np (k p : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = k) : Nat.nth Nat.Prime k = p := by
  rw [← hc]; exact Nat.nth_count hp

end A251621Proof

open OMA.S_oeis_a251621_c2 A251621Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a251621_c2.main := by
  intro n h1 h2
  unfold a
  interval_cases n
  · rw [b13, b12, np 8 23 (by norm_num) (by decide), np 7 19 (by norm_num) (by decide)]
  · rw [b14, b13, np 9 29 (by norm_num) (by decide), np 8 23 (by norm_num) (by decide)]
  · rw [b15, b14, np 10 31 (by norm_num) (by decide), np 9 29 (by norm_num) (by decide)]
  · rw [b16, b15, np 11 37 (by norm_num) (by decide), np 10 31 (by norm_num) (by decide)]
  · rw [b17, b16, np 12 41 (by norm_num) (by decide), np 11 37 (by norm_num) (by decide)]
  · rw [b18, b17, np 13 43 (by norm_num) (by decide), np 12 41 (by norm_num) (by decide)]
  · rw [b19, b18, np 14 47 (by norm_num) (by decide), np 13 43 (by norm_num) (by decide)]
