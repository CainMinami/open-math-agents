import OMAStatements.S_mo_262264_c2
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_262264_c2

private theorem coprimeShift (m x : Nat) :
    Nat.Coprime (x + 2*m) (4*m) ↔ Nat.Coprime x (4*m) := by
  have h (y : Nat) : Nat.Coprime y (4*m) ↔ Nat.Coprime y 2 ∧ Nat.Coprime y (2*m) := by
    rw [show 4*m = 2*(2*m) by omega, Nat.coprime_mul_iff_right]
  rw [h, h]
  unfold Nat.Coprime
  rw [Nat.gcd_add_mul_left_left, Nat.gcd_add_self_left]

theorem OMA.solution : type_of% @OMA.S_mo_262264_c2.main := by
  intro A inst m a b E hE
  have period (t k : Nat) : E (t + 4*m*k) = E t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, show t + (4*m*k + 4*m) = t + 4*m*k + 2*m + 2*m by omega,
        hE, hE, neg_neg, ih]
  have shift (x : Nat) : term m a b E (x + 2*m) = -term m a b E x := by
    unfold term
    simp only [coprimeShift]
    split
    · have h : a*(x+2*m)^2 + (2*b+1)*(x+2*m) =
          a*x^2 + (2*b+1)*x + 2*m + 4*m*(a*x + a*m + b) := by grind
      rw [h, period, hE]
    · exact (neg_zero).symm
  have hs (n : Nat) : total (term m a b E) (2*m+n) =
      total (term m a b E) (2*m) + -total (term m a b E) n := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      rw [Nat.add_succ, total, ih,
        show total (term m a b E) (n+1) = total (term m a b E) n + term m a b E (n+1) by rfl,
        show 2*m+n+1 = n+1+2*m by omega, shift, neg_add, add_assoc]
  rw [show 4*m = 2*m + 2*m by omega, hs, add_neg_cancel]
