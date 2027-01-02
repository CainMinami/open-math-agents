import OMAStatements.S_oeis_a107877_c2
open Polynomial Finset OMA.S_oeis_a107877_c2

namespace Irwin

private def e : ℕ → ℕ → ℕ → ℕ
  | 0, b, _ => b
  | k+1, b, d => e k (b+d) (d+1)

private lemma formula (k b d : ℕ) :
    e k b d = b + (k * (2*d + k - 1)) / 2 := by
  induction k generalizing b d with
  | zero => simp [e]
  | succ k ih =>
    rw [e, ih, show 2*d + (k+1) - 1 = 2*d+k by omega,
      show 2*(d+1)+k-1 = 2*d+k+1 by omega,
      show (k+1)*(2*d+k) = k*(2*d+k+1)+2*d by ring]
    omega

private lemma c0 (b : ℕ) : ((1-X : ℤ[X])^b).coeff 0 = 1 := by
  induction b with
  | zero => simp
  | succ b ih => rw [pow_succ, mul_sub, mul_one, coeff_sub, coeff_mul_X_zero, ih, sub_zero]

private lemma telescope (n b u : ℕ) (h : u ≤ b) :
    (∑ j ∈ range u, ((1-X : ℤ[X])^(b-(j+1))).coeff n) +
      ((1-X : ℤ[X])^b).coeff (n+1) =
      ((1-X : ℤ[X])^(b-u)).coeff (n+1) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [sum_range_succ, add_right_comm, ih (by omega),
      show b-u = b-(u+1)+1 by omega, pow_succ, mul_sub, mul_one,
      coeff_sub, coeff_mul_X, sub_add_cancel]

-- The residual exponent drops by one for each successive child.
private lemma expansion (n b u d : ℕ) (h : u ≤ b) :
    (∑ k ∈ range (n+1), (nested k u d : ℤ) *
      ((1-X : ℤ[X])^(e k b d)).coeff (n-k)) =
      ((1-X : ℤ[X])^(b-u)).coeff n := by
  induction n generalizing b u d with
  | zero => simp [nested, c0]
  | succ n ih =>
    rw [sum_range_succ', ← telescope n b u h]
    simp only [nested, e, Nat.cast_sum, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.add_sub_add_right, sum_mul]
    rw [sum_comm]
    apply congrArg (· + ((1-X : ℤ[X])^b).coeff (n+1))
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [ih (b+d) (j+1+d) (d+1) (by omega),
      show b+d-(j+1+d) = b-(j+1) by omega]

private lemma gen : Generates (fun k => nested k 1 1) := by
  intro n
  have H := expansion n 1 1 1 le_rfl
  simp only [formula, show ∀ k : ℕ, 2*1+k-1 = k+1 by intro k; omega,
    Nat.sub_self, pow_zero] at H
  exact H

theorem characterization (a : ℕ → ℕ) : Generates a ↔ ∀ n, a n = nested n 1 1 := by
  constructor
  · intro ha n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have H := (ha n).trans (gen n).symm
      rw [sum_range_succ, sum_range_succ, Nat.sub_self, c0, mul_one, mul_one] at H
      have eq : ∑ k ∈ range n, (a k : ℤ) *
          ((1-X : ℤ[X])^(1+k*(k+1)/2)).coeff (n-k) =
          ∑ k ∈ range n, (nested k 1 1 : ℤ) *
          ((1-X : ℤ[X])^(1+k*(k+1)/2)).coeff (n-k) := by
        apply sum_congr rfl
        intro k hk
        rw [ih k (mem_range.mp hk)]
      rw [eq] at H
      exact Nat.cast_injective (R := ℤ) (add_left_cancel H)
  · intro ha
    rw [show a = fun n => nested n 1 1 from funext ha]
    exact gen

end Irwin

theorem OMA.solution : type_of% @OMA.S_oeis_a107877_c2.main :=
  Irwin.characterization
