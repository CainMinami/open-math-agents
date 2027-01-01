import OMAStatements.S_oeis_a107882_c2

namespace OMA.S_oeis_a107882_c2
open Polynomial Finset

private def height (n u d : ℕ) := u + n*d + n*(n-1)/2

private noncomputable def remP : ℕ → ℕ → ℕ → ℤ[X]
  | 0, _, _ => 1
  | n+1, u, d => ∑ j ∈ range u, (1-X)^(u-(j+1)) * remP n (j+1+d) (d+1)

private lemma geom (u : ℕ) :
    (1 : ℤ[X]) = (1-X)^u + X * ∑ j ∈ range u, (1-X)^(u-(j+1)) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [sum_range_succ', pow_succ]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    linear_combination ih

private lemma step (n u d : ℕ) :
    remP n u d = (nested n u d : ℤ[X]) * (1-X)^(height n u d) +
      X * remP (n+1) u d := by
  induction n generalizing u d with
  | zero => simpa [remP, nested, height] using geom u
  | succ n ih =>
    rw [remP, nested, remP.eq_2 u d (n+1), Nat.cast_sum, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have h : u-(j+1) + height n (j+1+d) (d+1) = height (n+1) u d := by
      have hj' := mem_range.mp hj
      unfold height
      have e : (n+1)*((n+1)-1) = n*(n-1) + 2*n := by
        cases n <;> simp
        ring
      rw [e, Nat.mul_add n d, Nat.add_mul n 1 d]
      omega
    rw [ih, ← h, pow_add]
    ring

private lemma gen : generating (fun n => nested n 2 1) := by
  intro N
  refine ⟨remP N 2 1, ?_⟩
  induction N with
  | zero => simp [remP]
  | succ n ih =>
    have h : height n 2 1 = 2 + n*(n+1)/2 := by
      unfold height
      have e : n*(n+1) = n*(n-1) + 2*n := by
        cases n <;> simp
        ring
      rw [e]
      omega
    rw [step n 2 1, h] at ih
    rw [sum_range_succ, pow_succ]
    linear_combination ih

private lemma unique (a b : ℕ → ℕ) (ha : generating a) (hb : generating b)
    (n : ℕ) : a n = b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨r, hr⟩ := ha (n+1)
    obtain ⟨s, hs⟩ := hb (n+1)
    rw [sum_range_succ, pow_succ, add_assoc] at hr hs
    have hp : (∑ k ∈ range n, (a k : ℤ[X]) * X^k * (1-X)^(2+k*(k+1)/2)) =
        ∑ k ∈ range n, (b k : ℤ[X]) * X^k * (1-X)^(2+k*(k+1)/2) := by
      exact sum_congr rfl fun k hk => by rw [ih k (mem_range.mp hk)]
    rw [hp] at hr
    have eq := add_left_cancel (hr.trans hs.symm)
    have hc : (a n : ℤ[X]) * (1-X)^(2+n*(n+1)/2) + X*r =
        (b n : ℤ[X]) * (1-X)^(2+n*(n+1)/2) + X*s := by
      apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero (R := ℤ)))
      linear_combination eq
    have ht := congrArg (constantCoeff : ℤ[X] →+* ℤ) hc
    simp only [map_add, map_mul, map_pow, map_sub, map_one, map_natCast] at ht
    simpa using ht

end OMA.S_oeis_a107882_c2

open OMA.S_oeis_a107882_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a107882_c2.main := by
  intro a
  constructor
  · exact fun ha => unique a _ ha gen
  · intro h
    rw [funext h]
    exact gen
