import OMAReductions.R_oeis_a344338_R1_H2_R2
import Mathlib

/-!
# Recover the start of a consecutive power sum from its value

Credit: @ckpxgfnksd-max
Source: https://oeis.org/A344338 (Jon E. Schoenfield).
Statement by @luciusacarr. We use the tangent and prime-power lemmas
of @kumagi (#402674). The related exponent reduction R1.H2.R1 also
uses a prefix bound.

Fix the left block and its exponent. For a proposed right length v,
the right start must be the first c where the increment of the
(n+1)-st power over v steps exceeds the scaled left sum. This recovers
the start exactly using just two endpoint powers per test. There is
a strict cutoff on v in terms of the left block alone.

H1 proves the inverse formula for every positive exponent, including
blocks starting at zero. The remaining unequal-sums test H2 is open.
-/

namespace OMA.R_oeis_a344338_R1_H2_R2_H2_R1
open Finset
open OMA.R_oeis_a344338_R1_H2_R2 (tangent detect)

/-- Discrete inversion with a strict test, so equality at the preceding
integer causes no ambiguity. -/
def H1 : Prop :=
  ∀ n b v : ℕ, 0 < n → 0 < v →
    let S := ∑ j ∈ range v, (b+j)^n
    sInf {c : ℕ | c^(n+1) + (n+1)*S < (c+v)^(n+1)} = b

/-- Only one right start for each short length, with no free gap parameter. -/
def H2 : Prop :=
  ∀ n a u : ℕ, 4 ≤ n → 0 < a →
    let S := ∑ i ∈ range u, (a+i)^n
    ∀ v : ℕ, 0 < v → v < u → (n+1)*v < a+u →
      let b := sInf {c : ℕ | c^(n+1) + (n+1)*S < (c+v)^(n+1)}
      a+u ≤ b → a+u+2 ≤ b+v → S ≠ ∑ j ∈ range v, (b+j)^n

private lemma step (x n : ℕ) (hn : 0 < n) :
    x^(n+1) + (n+1)*x^n < (x+1)^(n+1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      norm_num
      nlinarith
    have h := Nat.mul_lt_mul_of_pos_right (ih (by omega)) (Nat.succ_pos x)
    rw [pow_succ (x+1) (k+1)]
    rw [pow_succ x (k+1)]
    rw [pow_succ x k] at h ⊢
    nlinarith [Nat.zero_le ((k+1)*x^k)]

theorem above (n b v : ℕ) (hn : 0 < n) (hv : 0 < v) :
    b^(n+1) + (n+1)*(∑ j ∈ range v, (b+j)^n) < (b+v)^(n+1) := by
  induction v with
  | zero => omega
  | succ v ih =>
    rw [sum_range_succ, Nat.mul_add, ← add_assoc, ← add_assoc b v 1]
    refine lt_of_le_of_lt (Nat.add_le_add_right ?_ _) (step (b+v) n hn)
    by_cases h : v = 0
    · simp [h]
    exact (ih (by omega)).le

theorem below (n b c v : ℕ) (h : c < b) :
    (c+v)^(n+1) ≤ c^(n+1) + (n+1)*(∑ j ∈ range v, (b+j)^n) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [sum_range_succ, Nat.mul_add, ← add_assoc c v 1, ← add_assoc (c^(n+1))]
    have ht := tangent (c+v) 1 n
    rw [mul_one] at ht
    exact ht.trans (Nat.add_le_add ih
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))

theorem inversion : H1 := by
  intro n b v hn hv S
  have least : IsLeast {c : ℕ | c^(n+1) + (n+1)*S < (c+v)^(n+1)} b := by
    refine ⟨above n b v hn hv, ?_⟩
    intro c hc
    exact le_of_not_gt fun h => (below n b c v h).not_gt hc
  exact least.csInf_eq

theorem short {n a u b v : ℕ} (hn : 0 < n) (hu : 0 < u) (ab : a+u ≤ b)
    (he : (∑ i ∈ range u, (a+i)^n) = ∑ j ∈ range v, (b+j)^n) :
    (n+1)*v < a+u := by
  have h := above n a u hn hu
  rw [he, pow_succ' (a+u)] at h
  have low : v * (a+u)^n ≤ ∑ j ∈ range v, (b+j)^n := by
    simpa using sum_le_sum (s := range v) (f := fun _ => (a+u)^n)
      (g := fun j => (b+j)^n) (fun j _ => Nat.pow_le_pow_left (by omega) n)
  suffices (n+1)*v * (a+u)^n < (a+u) * (a+u)^n from Nat.lt_of_mul_lt_mul_right this
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ low).trans_lt ((Nat.le_add_left _ _).trans_lt h)

theorem main : H1 → H2 → OMA.R_oeis_a344338_R1_H2_R2.H2 := by
  intro inv test n g u v hn hv vu ug len L R B m a ha bd least _ _
  have strict : R a < L a := by
    refine lt_of_le_of_ne least.1 ?_
    intro eq
    have he : (∑ i ∈ range u, (a+i)^n) = ∑ j ∈ range v, (a+g+j)^n := eq.symm
    have cut := short (by omega) (by omega) (by omega) he
    have t := test n a u hn ha v hv vu cut
    dsimp only at t
    have hInv := inv n (a+g) v (by omega) hv
    dsimp only at hInv
    rw [he, hInv] at t
    exact t (by omega) (by omega) rfl
  -- Apply the height and detection argument from #402674 at this translate.
  have lim : a+g+v ≤ B :=
    (show a+g+v ≤ (a+g+v)*(u-v) by
      simpa using Nat.mul_le_mul_left (a+g+v) (show 1 ≤ u-v by omega)).trans bd
  have lt : L a < 2 ^ ((Nat.log 2 B + 1)*(n+1)) := by
    calc
      L a ≤ u * B^n := by
        simpa [L] using Finset.sum_le_sum (s := range u)
          (f := fun i => (a+i)^n) (g := fun _ => B^n)
          (fun i hi => Nat.pow_le_pow_left (by have := mem_range.mp hi; omega) n)
      _ ≤ B^(n+1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ (by omega)
      _ < _ := by
        rw [pow_mul]
        exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) B) (by omega)
  exact detect strict lt

end OMA.R_oeis_a344338_R1_H2_R2_H2_R1
