import FormalConjectures.Wikipedia.RamanujanTau
import Mathlib

-- Reduction RamanujanTau.ramanujan_petersson.R3 of Ramanujan τ-function — ramanujan petersson
-- Credit: @Rahpaka
-- Source: https://www.numdam.org/articles/10.1007/BF02684373/
-- Credit: Pierre Deligne, La conjecture de Weil I (1974), Theorem 8.2, level 1, weight 12.
-- This is a conditional recurrence criterion for that theorem, with a single sample per prime.

namespace OMA.R_RamanujanTau_ramanujan_petersson_R3

open RamanujanTau

/-- The prime-power part of the Mordell-Hecke relations. -/
def H1 : Prop :=
  ∀ p : ℕ, Prime p → ∀ k : ℕ,
    τ (p ^ (k+2)) = τ p * τ (p ^ (k+1)) - (p : ℤ) ^ 11 * τ (p ^ k)

/-- One sample per prime suffices. No lower bound on this coefficient is needed. -/
def H2 : Prop :=
  ∀ p : ℕ, Prime p → ∃ n : ℕ, 100 * ((p : ℤ) ^ 11) ^ 3 ≤ (n : ℤ) ∧
    τ (p ^ (2*n)) ≤ (n : ℤ)^2 * ((p : ℤ)^11)^n

/-- For an integral recurrence, a violation of the discriminant bound
forces exponential growth along the even subsequence, with an explicit gap. -/
lemma even_growth (a : ℕ → ℤ) (t P : ℤ) (hP : 0 < P)
    (h0 : a 0 = 1) (h1 : a 1 = t)
    (rec : ∀ k, a (k+2) = t * a (k+1) - P * a k)
    (ht : 4 * P < t^2) (n : ℕ) :
    (P+1)^n ≤ a (2*n) ∧ (P+1) * a (2*n) ≤ a (2*(n+1)) := by
  induction n with
  | zero =>
    have h := rec 0
    simp only [zero_add, h0, h1] at h
    norm_num [h0, h]
    nlinarith
  | succ n ih =>
    have he : a (2*(n+1+1)) =
        (t^2 - 2*P) * a (2*(n+1)) - P^2 * a (2*n) := by
      rw [show 2*(n+1+1) = 2*n+2+2 by omega, show 2*(n+1) = 2*n+2 by omega,
        rec (2*n+2), rec (2*n+1), rec (2*n)]
      ring
    have ha : 0 ≤ a (2*n) := le_trans (by positivity) ih.1
    have hb : P * a (2*n) ≤ a (2*(n+1)) :=
      le_trans (by nlinarith : P * a (2*n) ≤ (P+1) * a (2*n)) ih.2
    have hc : 0 ≤ a (2*(n+1)) := le_trans (mul_nonneg hP.le ha) hb
    constructor
    · rw [pow_succ']
      exact le_trans (mul_le_mul_of_nonneg_left ih.1 (by omega)) ih.2
    · rw [he]
      have ht' : 4*P+1 ≤ t^2 := by omega
      nlinarith only [mul_le_mul_of_nonneg_left hb hP.le,
        mul_le_mul_of_nonneg_right ht' hc]

/-- The cubic term alone dominates the proposed envelope. -/
lemma cubic_term (P : ℤ) (hP : 0 < P) (n : ℕ) (hn : 100 * P^3 ≤ (n : ℤ)) :
    (n : ℤ)^2 * P^n < (P+1)^n := by
  have hp : 0 < P^3 := by positivity
  have hn4 : 4 ≤ n := by omega
  have hn0 : 0 < (n : ℤ) := by omega
  have hc : (n : ℤ)^2 * P^3 < (n.choose 3 : ℤ) := by
    have hchoose := Nat.descFactorial_eq_factorial_mul_choose n 3
    norm_num [Nat.descFactorial_succ, Nat.factorial] at hchoose
    have hd := congrArg (fun x : ℕ => (x : ℤ)) hchoose
    push_cast [Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_sub (show 1 ≤ n by omega)] at hd
    have hm : (n : ℤ)^3 ≤ (2 * ((n : ℤ)-2)) * (2 * ((n : ℤ)-1)) * (n : ℤ) := by
      rw [pow_succ, sq]
      gcongr <;> omega
    nlinarith only [hm, hd, mul_lt_mul_of_pos_left
      (show 24 * P^3 < (n : ℤ) by omega) (sq_pos_of_pos hn0)]
  rw [add_comm P, add_pow]
  calc
    _ = ((n : ℤ)^2 * P^3) * P^(n-3) := by
      rw [mul_assoc, ← pow_add, show 3 + (n-3) = n by omega]
    _ < 1^(3 : ℕ) * P^(n-3) * (n.choose 3 : ℤ) := by
      rw [one_pow, one_mul, mul_comm (P^(n-3))]
      exact mul_lt_mul_of_pos_right hc (by positivity)
    _ ≤ _ := Finset.single_le_sum
      (f := fun i : ℕ => (1 : ℤ)^i * P^(n-i) * (n.choose i : ℤ))
      (by intros; positivity) (Finset.mem_range.mpr (by omega))

theorem main : H1 → H2 → type_of% @RamanujanTau.ramanujan_petersson := by
  intro rec sample p hp
  have hpp := (Nat.prime_iff.mpr hp).pos
  have hP : 0 < (p : ℤ)^11 := by positivity
  have hi : τ p ^ 2 ≤ 4 * (p : ℤ)^11 := by
    by_contra! ht
    obtain ⟨n, hn, ha⟩ := sample p hp
    have hg := even_growth (fun k => τ (p^k)) (τ p) _ hP
      (by simpa using τ_one) (by simp) (rec p hp) ht n
    exact (cubic_term _ hP n hn).not_ge (hg.1.trans ha)
  have hr : (τ p : ℝ)^2 ≤ 4 * (p : ℝ)^11 := by exact_mod_cast hi
  have he : ((p : ℝ)^((11 : ℝ)/2))^2 = (p : ℝ)^11 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [Int.cast_abs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, he]
  norm_num
  exact hr

end OMA.R_RamanujanTau_ramanujan_petersson_R3
