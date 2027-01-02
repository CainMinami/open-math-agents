import OMAStatements.S_oeis_a372611

/-! Mélika Tebni's two congruences for A372611 (May 07 2024).

For p = 2m+1, central binomial coefficients below index p agree with
(-4)ᵏ choose(m,k) modulo p. The geometric series factor then turns the
coefficient at p-1 into the binomial expansion of (1-2)ᵐ.
-/

open Nat Finset PowerSeries OMA.S_oeis_a372611

private lemma central (p m : ℕ) [Fact p.Prime] (e : p = 2*m+1) (k : ℕ) (hk : k < p) :
    (k.centralBinom : ZMod p) = (-4)^k * m.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have z : (2 : ZMod p)*m+1 = 0 := by
      simpa only [cast_add, cast_one, cast_mul, cast_ofNat] using
        (show ((2*m+1 : ℕ) : ZMod p) = 0 by rw [← e, ZMod.natCast_self])
    have a := congrArg (Nat.cast : ℕ → ZMod p) (succ_mul_centralBinom_succ k)
    push_cast at a
    rw [ih (by omega)] at a
    have b : (m.choose (k+1) : ZMod p)*(k+1) = m.choose k * ((m : ZMod p)-k) := by
      by_cases h : k ≤ m
      · simpa [cast_sub h] using congrArg (Nat.cast : ℕ → ZMod p) (choose_succ_right_eq m k)
      · simp [choose_eq_zero_of_lt (by omega : m < k), choose_eq_zero_of_lt (by omega : m < k+1)]
    apply mul_left_cancel₀ (show (k : ZMod p)+1 ≠ 0 by
      rw [← cast_succ, Ne, ZMod.natCast_eq_zero_iff]
      exact not_dvd_of_pos_of_lt (by omega) hk)
    rw [pow_succ]
    linear_combination a + (-4)^k*(4*b + 2*(m.choose k : ZMod p)*z)

private lemma value (p m : ℕ) (hp : p.Prime) (e : p = 2*m+1) :
    (a p : ZMod p) = 2 + 5 * (-1)^m := by
  have : Fact p.Prime := ⟨hp⟩
  let B := Ring.inverse (1 - 2*X) * invSqrt
  have h : (1-2*X)*B = invSqrt :=
    Ring.mul_inverse_cancel_left _ _ (by rw [isUnit_iff_constantCoeff]; simp)
  have step (n : ℕ) : coeff (n+1) B = (n+1).centralBinom + 2 * coeff n B := by
    have t := congrArg (coeff (n+1)) h
    simp [sub_mul, add_mul, two_mul, invSqrt] at t
    omega
  have b (n : ℕ) (hn : n < p) :
      ((coeff n B : ℤ) : ZMod p) = 2^n * ∑ k ∈ range (n+1), (-2 : ZMod p)^k * m.choose k := by
    induction n with
    | zero =>
      have t := congrArg (coeff 0) h
      simp [invSqrt] at t
      simp [t]
    | succ n ih =>
      rw [step, sum_range_succ]
      push_cast
      rw [ih (by omega), central p m e _ hn, show (-4 : ZMod p) = 2*(-2) by ring, mul_pow]
      ring
  have u : (2 : ZMod p)^(2*m) = 1 := by
    rw [show 2*m = p-1 by omega]
    apply ZMod.pow_card_sub_one_eq_one
    intro h
    have v : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at v
    exact not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le; omega) v
  have v : ((coeff (2*m) B : ℤ) : ZMod p) = (-1)^m := by
    rw [b _ (by omega), u, one_mul]
    have t := add_pow (-2 : ZMod p) 1 m
    norm_num at t
    rw [t]
    symm
    refine sum_subset (range_mono (by omega)) fun i _ hi => ?_
    simp [choose_eq_zero_of_lt (show m < i by simp at hi; omega)]
  have w : (p.centralBinom : ZMod p) = 2 := by
    have t := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2*p) (k := p) (p := p)
    rw [Nat.mul_mod_left, Nat.mul_div_cancel _ hp.pos, Nat.mod_self, Nat.div_self hp.pos] at t
    rw [centralBinom_eq_two_mul_choose, (ZMod.natCast_eq_natCast_iff _ _ _).mpr t]
    norm_num [Nat.choose]
  have a' : a p = p.centralBinom + 5 * coeff (2*m) B := by
    rw [e, a, f, mul_assoc]
    change coeff (2*m+1) ((1+3*X)*B) = _
    simp [add_mul, step, show (3:ℤ⟦X⟧) = 1+1+1 by ring]
    ring
  rw [a']
  push_cast
  rw [w, v]

theorem OMA.solution : type_of% @OMA.S_oeis_a372611.main := by
  constructor <;> intro p hp h <;> rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] <;>
    push_cast <;> rw [value p (p/2) hp (by omega)]
  · rw [(show Even (p/2) by rw [even_iff]; omega).neg_one_pow]
    norm_num
  · rw [(show Odd (p/2) by rw [odd_iff]; omega).neg_one_pow]
    norm_num
