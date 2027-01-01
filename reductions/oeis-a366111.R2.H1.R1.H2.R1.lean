import OMAReductions.R_oeis_a366111_R2_H1_R1
import Mathlib

/-!
# Nonsquare coefficients for small exits in A366111

Credit: @ckpxgfnksd-max
Source: https://oeis.org/A366111
Statement by Sudharsan Rajendiran. Rectangular exit bound and the
positive-infimum argument from @Zihanbubu in #403779, following
the largest-neighbor reduction of @treybeathard-jpg.

Write y = ab(b+1). For a neighbor x below ab, the quotient k of
x² by y-x is a positive integer less than a. Completing the square gives
(2x+k)² + ak = ak(2b+1)² + k². If ak is a square the gap between the
two squares is too small. Only earlier visits for nonsquare ak remain.
-/

namespace OMA.R_oeis_a366111_R2_H1_R1_H2_R1

open OMA.S_oeis_a366111

private lemma nonsquare {a b k x : ℕ} (ab : a ≤ b) (pos : 0 < k) (lt : k < a)
    (eq : (2*x+k)^2 + a*k = a*k*(2*b+1)^2 + k^2) : ¬ IsSquare (a*k) := by
  rintro ⟨t, ht⟩
  have sm : k*k < t*t := by rw [← ht]; exact Nat.mul_lt_mul_of_pos_right lt pos
  have big : t*t < a*a := by
    rw [← ht]
    exact Nat.mul_lt_mul_of_pos_left lt (by omega)
  have ta : t ≤ a := by
    by_contra! h
    exact (not_le_of_gt big) (Nat.mul_le_mul h.le h.le)
  let P := 2*x+k
  let Q := t*(2*b+1)
  have diff : P*P + t*t = Q*Q + k*k := by
    rw [ht] at eq
    unfold P Q
    nlinarith only [eq]
  have gap : P + 1 ≤ Q := by
    by_contra! h
    have := Nat.mul_le_mul (show Q ≤ P by omega) (show Q ≤ P by omega)
    omega
  have lower : P*P + Q ≤ Q*Q := by
    have m := Nat.mul_le_mul_right Q gap
    rw [Nat.add_mul, one_mul] at m
    have := Nat.mul_le_mul_left P (show P ≤ Q by omega)
    omega
  have ub : t*t ≤ Q := Nat.mul_le_mul_left t (by omega : t ≤ 2*b+1)
  have := Nat.mul_pos pos pos
  omega

private lemma small_exit {a b x : ℕ} (ab : a ≤ b) (hx : 0 < x)
    (small : x < a*b) (dv : a*b*(b+1)-x ∣ x*(a*b*(b+1))) :
    ∃ k : ℕ, 0 < k ∧ k < a ∧ ¬ IsSquare (a*k) ∧
      (2*x+k)^2 + a*k = a*k*(2*b+1)^2 + k^2 := by
  let y := a*b*(b+1)
  have gap : a*b*b < y-x := by unfold y; rw [Nat.mul_add, Nat.mul_one]; omega
  have dist : x ≤ y := by unfold y; rw [Nat.mul_add, Nat.mul_one]; omega
  have cut : y-x ∣ x*x := by
    have hd : y-x ∣ x*y - x*(y-x) := Nat.dvd_sub dv (dvd_mul_left _ _)
    rwa [← Nat.mul_sub, Nat.sub_sub_self dist] at hd
  obtain ⟨k, hk⟩ := cut
  have kp : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, mul_zero] at hk
    exact (Nat.mul_pos hx hx).ne' hk
  have ka : k < a := by
    by_contra! h
    have impossible : x*x < (y-x)*k := calc
      x*x < (a*b)*(a*b) := (Nat.mul_lt_mul_of_pos_right small hx).trans_le (Nat.mul_le_mul_left _ small.le)
      _ = a*b*b*a := by ring
      _ ≤ (y-x)*k := Nat.mul_le_mul gap.le h
    exact impossible.ne hk
  have split : x*x + x*k = y*k := by
    rw [hk, ← Nat.add_mul, Nat.sub_add_cancel dist]
  have pell : (2*x+k)^2 + a*k = a*k*(2*b+1)^2 + k^2 := by
    unfold y at split
    nlinarith only [split]
  exact ⟨k, kp, ka, nonsquare ab kp ka pell, pell⟩

/-- For k = 1 the product itself is pronic. -/
def H1 : Prop :=
  ∀ a b n x : ℕ, 2 ≤ a → a ≤ b → ¬ IsSquare a →
    (terms n).headD 0 = a*b*(b+1) → x*(x+1) = a*b*(b+1) → x ∈ terms n

/-- Larger quotients give a finite range of nonsquare Pell coefficients for each a. -/
def H2 : Prop :=
  ∀ a b n k x : ℕ, 2 ≤ a → a ≤ b → 1 < k → k < a → ¬ IsSquare (a*k) →
    (terms n).headD 0 = a*b*(b+1) →
    (2*x+k)^2 + a*k = a*k*(2*b+1)^2 + k^2 → x ∈ terms n

theorem main : H1 → H2 → OMA.R_oeis_a366111_R2_H1_R1.H2 := by
  intro pronic seen a b n ha ab head pos
  let l := terms n
  let S := {v : ℕ | 0 < v ∧ v ∉ l ∧ 1 < ((v : ℤ) - l.headD 0).natAbs ∧
    ((v : ℤ) - l.headD 0).natAbs ∣ v * l.headD 0}
  change 0 < sInf S at pos
  have existsS : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at pos
    omega
  let x := sInf S
  change a*b ≤ x
  by_contra! small
  have fresh : x ∉ terms n := (Nat.sInf_mem existsS).2.1
  have dv : ((x : ℤ) - (terms n).headD 0).natAbs ∣ x * (terms n).headD 0 :=
    (Nat.sInf_mem existsS).2.2.2
  rw [head] at dv
  have low : x ≤ a*b*(b+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  rw [show ((x : ℤ) - ↑(a*b*(b+1) : ℕ)).natAbs = a*b*(b+1)-x by omega] at dv
  obtain ⟨k, kp, ka, ns, eq⟩ := small_exit ab pos small dv
  apply fresh
  by_cases one : k = 1
  · subst k
    exact pronic a b n x ha ab (by simpa using ns) head (by nlinarith only [eq])
  · exact seen a b n k x ha ab (by omega) ka ns head eq

end OMA.R_oeis_a366111_R2_H1_R1_H2_R1
