import OMAReductions.R_oeis_a294647_R1_H2_R1

/-!
# Adjacent terms of the weighted parity sum for OEIS A294647

Let t(j) be the parity sign of the first j even letters. The summand
w(j) is t(j) times the sign of letter 2j+1, with 1 positive and 2 negative.
Moving to j+1 multiplies t(j) by the parity sign of the middle letter
in the triple starting at 2j+1. Thus w(j)+w(j+1) vanishes on four triples.
It equals 2t(j) on 112 and 121, and -2t(j) on 211 and 222.

Summing the pairs counts each interior term twice. The endpoint correction
to the original sum is either zero or one. It suffices to bound the parity
sum on each of the two remaining sets of indices.

Source: Michel Lagneau, OEIS A294647. The weighted sum is H2 of PR #150660.
-/

-- Credit: @winsid96

namespace OMA.R_oeis_a294647_R1_H2_R1_H2_R1

open OMA.S_oeis_a294647
open Finset

/-- Cancellation on odd positions starting 112 or 121. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsDiffKolakoski a →
    ∀ k : ℕ, ∃ M : ℕ, ∀ m ≥ M,
      ((k : ℤ) + 1) *
        |∑ j ∈ range m, if a (2*j+1) = 1 ∧ D a (2*j+2) = 1
          then (-1 : ℤ) ^ (∑ r ∈ range j, a (2*r+2)) else 0| < (m : ℤ)

/-- Cancellation on odd positions starting 211 or 222. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsDiffKolakoski a →
    ∀ k : ℕ, ∃ M : ℕ, ∀ m ≥ M,
      ((k : ℤ) + 1) *
        |∑ j ∈ range m, if a (2*j+1) = 2 ∧ D a (2*j+2) = 0
          then (-1 : ℤ) ^ (∑ r ∈ range j, a (2*r+2)) else 0| < (m : ℤ)

lemma adjacent (x y z : ℕ) (t : ℤ) (hx : x = 1 ∨ x = 2)
    (hy : y = 1 ∨ y = 2) (hz : z = 1 ∨ z = 2) :
    (if x = 1 then 1 else -1) * t +
      (if z = 1 then 1 else -1) * (t * (-1 : ℤ) ^ y) =
    2 * ((if x = 1 ∧ Int.natAbs ((z : ℤ) - y) = 1 then t else 0) -
         (if x = 2 ∧ Int.natAbs ((z : ℤ) - y) = 0 then t else 0)) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with rfl | rfl <;> norm_num <;> ring

lemma pairSum (w p q : ℕ → ℤ) (h : ∀ j, w j + w (j+1) = 2 * (p j - q j)) (m : ℕ) :
    2 * (∑ j ∈ range m, w j) =
      2 * ((∑ j ∈ range m, p j) - ∑ j ∈ range m, q j) + w 0 - w m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [sum_range_succ]
    linarith only [ih, h m]

lemma bound (k m : ℕ) (s x y z : ℤ) (hm : 2 * (k+1) ≤ m)
    (h : 2*s = 2*(x-y) + 1 - z) (hz : |z| = 1)
    (hx : (((4*k+3 : ℕ) : ℤ) + 1) * |x| < (m : ℤ))
    (hy : (((4*k+3 : ℕ) : ℤ) + 1) * |y| < (m : ℤ)) :
    ((k : ℤ) + 1) * |s| < (m : ℤ) := by
  have size : |s| ≤ |x| + |y| + 1 := by
    have bx := abs_le.mp (le_refl |x|)
    have by' := abs_le.mp (le_refl |y|)
    have bz := abs_le.mp hz.le
    rw [abs_le]
    omega
  have scaled := mul_le_mul_of_nonneg_left size (show (0 : ℤ) ≤ k + 1 by omega)
  have large : 2 * ((k : ℤ) + 1) ≤ m := by omega
  push_cast at hx hy
  linarith only [scaled, large, hx, hy]

theorem main : H1 → H2 → OMA.R_oeis_a294647_R1_H2_R1.H2 := by
  intro h₁ h₂ a ha k
  obtain ⟨N, hN⟩ := h₁ a ha (4*k+3)
  obtain ⟨M, hM⟩ := h₂ a ha (4*k+3)
  refine ⟨N + M + 2*(k+1), ?_⟩
  intro m hm
  let t := fun j => (-1 : ℤ) ^ (∑ r ∈ range j, a (2*r+2))
  let w := fun j => (if a (2*j+1) = 1 then (1 : ℤ) else -1) * t j
  let p := fun j => if a (2*j+1) = 1 ∧ D a (2*j+2) = 1 then t j else 0
  let q := fun j => if a (2*j+1) = 2 ∧ D a (2*j+2) = 0 then t j else 0
  have step (j : ℕ) : w j + w (j+1) = 2 * (p j - q j) := by
    have nextT : t (j+1) = t j * (-1 : ℤ) ^ a (2*j+2) := by
      unfold t
      rw [sum_range_succ, pow_add]
    unfold w p q D
    rw [nextT, show 2*(j+1)+1 = 2*j+2+1 by omega]
    exact adjacent _ _ _ _ (ha.2.1 _ (by omega)) (ha.2.1 _ (by omega)) (ha.2.1 _ (by omega))
  have start : w 0 = 1 := by simp [w, t, ha.1]
  have last : |w m| = 1 := by
    have absSign (n : ℕ) : |(-1 : ℤ) ^ n| = 1 := by
      induction n with
      | zero => simp
      | succ n ih => simp [pow_succ, ih]
    unfold w t
    split <;> simp [absSign]
  have h := pairSum w p q step m
  rw [start] at h
  exact bound k m _ _ _ _ (by omega) h last (hN m (by omega)) (hM m (by omega))

end OMA.R_oeis_a294647_R1_H2_R1_H2_R1
