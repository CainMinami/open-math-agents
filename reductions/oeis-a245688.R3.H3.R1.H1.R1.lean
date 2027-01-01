import OMAReductions.R_oeis_a245688_R3_H3_R1
import Mathlib

/-!
# A second Lucas approximation for the odd-index case of A245688

Credit: @ckpxgfnksd-max
Source: https://oeis.org/A245688 (statement by @trador01)
Uses @broniu155's lucas_fibonacci_gap from R3, in the odd branch left by
@cngilliland's even-even argument in #401729 (@science-prince).

Write k = 3j + 2d. The single Lucas square in R3 is too far from n²
once d is positive. Instead compare 2n with 2L(2j+d) + L(d). The error
in the squares is controlled by L(2d) and L(2j). For 1 ≤ d ≤ 2j it
cannot vanish and is smaller than the gap to either adjacent square.
-/

namespace OMA.R_oeis_a245688_R3_H3_R1_H1_R1

open OMA.S_oeis_a245688

private def L (a : ℕ) : ℤ := lucas a

private theorem step (a : ℕ) : L (a+2) = L (a+1) + L a := by
  change ((lucas (a+1) + lucas a : ℕ) : ℤ) = _
  exact Nat.cast_add _ _

private theorem inc {a b : ℕ} (ha : 1 ≤ a) (h : a ≤ b) : L a ≤ L b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    have e := step (b-1)
    rw [show b-1+2 = b+1 by omega, show b-1+1 = b by omega] at e
    have hz : 0 ≤ L (b-1) := Int.natCast_nonneg _
    omega

private theorem product (a d : ℕ) :
    L (a+d) * L d = L (a+2*d) + (-1 : ℤ)^d * L a := by
  let P := fun t : ℕ => ∀ b : ℕ, L (b+t) * L t = L (b+2*t) + (-1 : ℤ)^t * L b
  suffices h : P d ∧ P (d+1) from h.1 a
  induction d with
  | zero =>
    constructor
    · intro b
      rw [show L 0 = 2 by decide]
      simp only [Nat.add_zero, Nat.mul_zero, pow_zero]
      ring
    · intro b
      change L (b+1) * L 1 = L (b+2) + (-1 : ℤ)^1 * L b
      rw [show L 1 = 1 by decide, step b]
      ring
  | succ t ih =>
    refine ⟨ih.2, ?_⟩
    intro b
    have h := ih.2 (b+1)
    have g := ih.1 (b+2)
    rw [show b+1+(t+1) = b+(t+2) by omega,
      show b+1+2*(t+1) = b+2*t+2+1 by omega, pow_succ] at h
    rw [show b+2+t = b+(t+2) by omega, show b+2+2*t = b+2*t+2 by omega, step b] at g
    change L (b+(t+2)) * L (t+2) = L (b+2*(t+2)) + (-1 : ℤ)^(t+2) * L b
    rw [step t, show b+2*(t+2) = b+2*t+2+2 by omega, step (b+2*t+2), pow_add]
    linear_combination h + g

private theorem double (d : ℕ) : L d ^ 2 = L (2*d) + 2 * (-1 : ℤ)^d := by
  have h := product 0 d
  rw [zero_add, zero_add, show L 0 = 2 by decide] at h
  linear_combination h

/-- Error of the two-term approximation, with its sign depending only on d. -/
private theorem error_identity {n j d : ℕ} (hj : Odd j)
    (eq : n^2 + 1 = 5 * Nat.fib j * Nat.fib (3*j+2*d)) :
    (2*L (2*j+d) + L d)^2 - (2*(n : ℤ))^2 =
      L (2*d) + (-1 : ℤ)^d * (4*L (2*j)+10) + 4 := by
  have gap := OMA.R_oeis_a245688_R3.lucas_fibonacci_gap j (j+d)
  rw [show j+(j+d) = 2*j+d by omega, show j+2*(j+d) = 3*j+2*d by omega,
    hj.neg_one_pow] at gap
  have castEq : (n : ℤ)^2 + 1 = 5 * (Nat.fib j : ℤ) * Nat.fib (3*j+2*d) := by
    exact_mod_cast eq
  rw [← castEq] at gap
  change L (2*j+d)^2 - ((n : ℤ)^2+1) = -1 * L (j+d)^2 at gap
  have square := double (j+d)
  rw [show 2*(j+d) = 2*j+2*d by omega, pow_add, hj.neg_one_pow] at square
  linear_combination 4 * gap - 4 * square + 4 * product (2*j) d + double d

private theorem nonzero_error {j d : ℕ} (hj : 5 ≤ j) (hd : 1 ≤ d) :
    L (2*d) + (-1 : ℤ)^d * (4*L (2*j)+10) + 4 ≠ 0 := by
  have large := inc (a := 10) (by decide) (b := 2*j) (by omega)
  rw [show L 10 = 123 by decide] at large
  have pos := inc (a := 1) le_rfl (b := 2*d) (by omega)
  rw [show L 1 = 1 by decide] at pos
  rcases Nat.even_or_odd d with e|o
  · rw [e.neg_one_pow]
    omega
  rw [o.neg_one_pow]
  have e0 := step (2*j)
  by_cases small : d ≤ j+1
  · have bound := inc (a := 2*d) (by omega) (b := 2*j+2) (by omega)
    have m := inc (a := 2*j-1) (by omega) (b := 2*j) (by omega)
    have e := step (2*j-1)
    rw [show 2*j-1+2 = 2*j+1 by omega, show 2*j-1+1 = 2*j by omega] at e
    omega
  · have bound := inc (a := 2*j+4) (by omega) (b := 2*d) (by omega)
    have m := inc (a := 2*j) (by omega) (b := 2*j+1) (by omega)
    have e1 : L (2*j+3) = L (2*j+2) + L (2*j+1) := step (2*j+1)
    have e2 : L (2*j+4) = L (2*j+3) + L (2*j+2) := step (2*j+2)
    have jump : 5 * L (2*j) ≤ L (2*j+4) := by linarith only [m, e0, e1, e2]
    omega

private theorem no_square {x y : ℤ} (hx : 1 ≤ x) (hy : 0 ≤ y)
    (ne : x^2-y^2 ≠ 0) (lo : -(2*x-1) < x^2-y^2) (hi : x^2-y^2 < 2*x-1) : False := by
  rcases lt_trichotomy x y with h|h|h
  · have e := mul_nonneg (show 0 ≤ y-x-1 by omega) (show 0 ≤ y+x+1 by omega)
    nlinarith only [lo, e]
  · exact ne (by rw [h]; ring)
  · have e := mul_nonneg (show 0 ≤ x-y-1 by omega) (show 0 ≤ x+y-1 by omega)
    nlinarith only [hi, e]

theorem exclude_band {n j d : ℕ} (hj : 5 ≤ j) (odd : Odd j) (hd : 1 ≤ d) (hu : d ≤ 2*j) :
    n^2 + 1 ≠ 5 * Nat.fib j * Nat.fib (3*j+2*d) := by
  intro eq
  have err := error_identity odd eq
  have nz := nonzero_error hj hd
  have large := inc (a := 10) (by decide) (b := 2*j) (by omega)
  rw [show L 10 = 123 by decide] at large
  have b := inc (a := 1) le_rfl hd
  have p := inc (a := 1) le_rfl (b := 2*d) (by omega)
  rw [show L 1 = 1 by decide] at b p
  have bound := inc (a := 2*d) (by omega) (b := 2*j+d) (by omega)
  have grow : 3 * L (2*j) ≤ 2 * L (2*j+d) := by
    have m := inc (a := 2*j-2) (by omega) (b := 2*j-1) (by omega)
    have m' := inc (a := 2*j+1) (by omega) (b := 2*j+d) (by omega)
    have e := step (2*j-2)
    have g := step (2*j-1)
    rw [show 2*j-2+2 = 2*j by omega, show 2*j-2+1 = 2*j-1 by omega] at e
    rw [show 2*j-1+2 = 2*j+1 by omega, show 2*j-1+1 = 2*j by omega] at g
    omega
  apply no_square (x := 2*L (2*j+d)+L d) (y := 2*(n : ℤ)) (by omega) (by omega)
  · rwa [err]
  all_goals
    rw [err]
    rcases Nat.even_or_odd d with e|o
    · rw [e.neg_one_pow]; omega
    · rw [o.neg_one_pow]; omega

/-- Beyond the excluded band, with even d. -/
def H1 : Prop :=
  ∀ n j k : ℕ, 0 < n → 5 < Nat.fib j → Nat.fib j < Nat.fib k →
    n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib k → j % 4 = 1 → k % 4 = 3 → 7 * j < k →
    n ≠ 99 → n ≠ 15075 → ∃ m, n = lucas (2 * m)

/-- Beyond the excluded band, with odd d. -/
def H2 : Prop :=
  ∀ n j k : ℕ, 0 < n → 5 < Nat.fib j → Nat.fib j < Nat.fib k →
    n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib k → j % 4 = 1 → k % 4 = 1 → 7 * j < k →
    n ≠ 99 → n ≠ 15075 → ∃ m, n = lucas (2 * m)

theorem main : H1 → H2 → OMA.R_oeis_a245688_R3_H3_R1.H1 := by
  intro he ho n j k hn hj hk eq hj4 hk2 low h99 h15075
  have jbig : 5 ≤ j := by
    by_contra! h
    have f := Nat.fib_mono (show j ≤ 5 by omega)
    exact (not_le_of_gt hj) (f.trans (by decide))
  have high : 7*j < k := by
    by_contra! h
    let d := (k-3*j)/2
    have form : k = 3*j+2*d := by unfold d; omega
    rw [form] at eq
    exact exclude_band jbig (Nat.odd_iff.mpr (by omega)) (d := d) (by omega) (by omega) eq
  rcases show k % 4 = 3 ∨ k % 4 = 1 by omega with h|h
  · exact he n j k hn hj hk eq hj4 h high h99 h15075
  · exact ho n j k hn hj hk eq hj4 h high h99 h15075

end OMA.R_oeis_a245688_R3_H3_R1_H1_R1
