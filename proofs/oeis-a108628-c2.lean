import OMAStatements.S_oeis_a108628_c2
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

open OMA.S_oeis_a108628_c2

private def rem (n k : Nat) := (Nat.choose n k)^2 * Nat.choose (n+k+1) k

private theorem step (n k : Nat) :
    primary n k + rem n (k+1) = rem n k + bala n (k+1) := by
  have ratio : (Nat.choose n k + Nat.choose (n+1) (k+1)) * Nat.choose (n+k+1) k =
      Nat.choose n k * Nat.choose (n+k+1+1) (k+1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < k+1 by omega)
    calc
      _ = (Nat.choose n k * (k+1) + Nat.choose (n+1) (k+1) * (k+1)) *
            Nat.choose (n+k+1) k := by ring
      _ = Nat.choose n k * ((n+k+1+1) * Nat.choose (n+k+1) k) := by
            rw [← Nat.add_one_mul_choose_eq n k]
            ring
      _ = _ := by rw [Nat.add_one_mul_choose_eq]; ring
  unfold primary rem bala
  rw [show n+(k+1)+1 = n+k+1+1 by omega]
  rw [Nat.choose_succ_succ' n k] at ratio ⊢
  have h := congrArg (fun v => Nat.choose n (k+1) * v) ratio
  grind

private theorem telescope (n k : Nat) :
    sum (primary n) k + rem n k = sum (bala n) (k+1) := by
  induction k with
  | zero => simp [sum,rem,bala]
  | succ k ih =>
    have h := step n k
    rw [sum, show sum (bala n) (k+1+1) = sum (bala n) (k+1) + bala n (k+1) by rfl]
    omega

private def quick (n k : Nat) :=
  if k ≤ n then Nat.factorial n / (Nat.factorial k * Nat.factorial (n-k)) else 0

private theorem faster (n k : Nat) : Nat.choose n k = quick n k := by
  unfold quick
  split
  · exact Nat.choose_eq_factorial_div_factorial (by assumption)
  · exact Nat.choose_eq_zero_of_lt (by omega)

private def eval (n : Nat) :=
  sum (fun k => (quick (n+1) (k+1))^2 * quick (n+k+1) k) (n+1)

private theorem correct (n : Nat) : a n = eval n := by
  unfold a eval
  have h : primary n = (fun k => (quick (n+1) (k+1))^2 * quick (n+k+1) k) := by
    funext k
    simp only [primary,faster]
  rw [h]

theorem OMA.solution : type_of% @OMA.S_oeis_a108628_c2.main := by
  constructor
  · intro n
    have h : primary n n = rem n n := by simp [primary,rem]
    unfold a
    rw [sum,h,telescope]
  · simp only [correct]
    decide +kernel
