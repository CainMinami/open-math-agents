import OMAStatements.S_oeis_a274987

/-!
# A274987 via signed Fourier sums at powers of three

Source: https://oeis.org/A274987
-- Credit: @winsid96

Use the interval (m,3m] with 2m+1 = 3^k. A zero sum modulo
3^k there is an equality of integers with sum 2·3^k. The
nonzero frequencies only require a one-sided average estimate.
-/

namespace OMA.R_oeis_a274987_R2

open Finset AddChar ZMod

section

/-- Orthogonality eliminates all pairs unless their sum vanishes modulo X. -/
theorem vanish {X : ℕ} [NeZero X] (S : Finset ℕ)
    (h : ∀ p ∈ S, ∀ q ∈ S, ¬ X ∣ p + q) :
    (∑ t : ZMod X, (∑ p ∈ S, (Real.log p : ℂ) * stdAddChar ((p : ZMod X) * t))^2) = 0 := by
  have term (p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q ∈ S) :
      (∑ t : ZMod X, (Real.log p : ℂ) * stdAddChar ((p : ZMod X) * t) *
        ((Real.log q : ℂ) * stdAddChar ((q : ZMod X) * t))) = 0 := by
    have hn : (p : ZMod X) + (q : ZMod X) ≠ 0 := by
      rw [← Nat.cast_add, ne_eq, ZMod.natCast_eq_zero_iff]
      exact h p hp q hq
    have ht : ∑ t : ZMod X, stdAddChar (((p : ZMod X) + (q : ZMod X)) * t) = 0 :=
      sum_eq_zero_of_ne_one (isPrimitive_stdAddChar X hn)
    simp_rw [mul_mul_mul_comm (Real.log p : ℂ) _ (Real.log q : ℂ), ← map_add_eq_mul,
      ← add_mul, ← Finset.mul_sum, ht, mul_zero]
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (fun q hq => term p hp q hq)

/-- Omitting frequency zero gives the negative square of the prime mass
whenever a window has no complementary pair. -/
theorem deficit {X : ℕ} [NeZero X] (S : Finset ℕ)
    (h : ∀ p ∈ S, ∀ q ∈ S, ¬ X ∣ p + q) :
    (∑ t ∈ Finset.univ.erase (0 : ZMod X),
      (∑ p ∈ S, (Real.log p : ℂ) * stdAddChar ((p : ZMod X) * t))^2).re =
        - (∑ p ∈ S, Real.log p)^2 := by
  let A (t : ZMod X) := (∑ p ∈ S, (Real.log p : ℂ) * stdAddChar ((p : ZMod X) * t))^2
  have he : (∑ t ∈ Finset.univ.erase (0 : ZMod X), A t) = - A 0 :=
    eq_neg_of_add_eq_zero_left ((sum_erase_add _ A (mem_univ (0 : ZMod X))).trans (vanish S h))
  have hz : A 0 = ((∑ p ∈ S, Real.log p)^2 : ℝ) := by
    simp [A, map_zero_eq_one]
  rw [show (∑ t ∈ Finset.univ.erase (0 : ZMod X),
      (∑ p ∈ S, (Real.log p : ℂ) * stdAddChar ((p : ZMod X) * t))^2) = - A 0 from he, hz]
  rw [Complex.neg_re, Complex.ofReal_re]

end

theorem middle (k : ℕ) : 3^k = 2 * (3^k / 2) + 1 := by
  obtain ⟨r, hr⟩ := (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow (n := k)
  omega

theorem bounds {m p : ℕ} (hp : p ∈ Nat.primesLE (3*m) \ Nat.primesLE m) :
    m < p ∧ p ≤ 3*m ∧ p.Prime := by
  obtain ⟨h, e⟩ := mem_sdiff.mp hp
  obtain ⟨hu, hv⟩ := Nat.mem_primesLE.mp h
  exact ⟨lt_of_not_ge (fun hle => e (Nat.mem_primesLE.mpr ⟨hle, hv⟩)), hu, hv⟩

/-- With both primes in the window, the only possible multiple is twice the modulus. -/
theorem balanced {k m p q : ℕ} (hm : 3^k = 2*m+1)
    (hp : p ∈ Nat.primesLE (3*m) \ Nat.primesLE m)
    (hq : q ∈ Nat.primesLE (3*m) \ Nat.primesLE m)
    (hd : 3^k ∣ p + q) :
    m < p ∧ p.Prime ∧ Nat.Prime (2 * 3 ^ Nat.log 3 (2*p-1) - p) := by
  obtain ⟨hl, hu, hpr⟩ := bounds hp
  obtain ⟨hl', hu', hqr⟩ := bounds hq
  have he : p + q = 2 * 3^k := by
    obtain ⟨d, h⟩ := hd
    have hd2 : d = 2 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · have := Nat.mul_le_mul_left (3^k) (show d ≤ 1 by omega)
        omega
      · have := Nat.mul_le_mul_left (3^k) (show 3 ≤ d by omega)
        omega
    rw [h, hd2, mul_comm]
  have hlog : Nat.log 3 (2*p-1) = k :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  rw [hlog, ← he, Nat.add_sub_cancel_left]
  exact ⟨hl, hpr, hqr⟩

/-- A Chebyshev bound on prime logarithms in a threefold interval. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    Real.log 2 / 2 * m ≤ ∑ p ∈ Nat.primesLE (3*m) \ Nat.primesLE m, Real.log p

/-- A one-sided bound for the mean of the signed nonzero Fourier modes.
The inner square is the complex square, without conjugation. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, B < K ∧
    0 < ∑ k ∈ Finset.Ioc K (2*K),
      let m := 3^k / 2
      (Real.log 2 / 3)^2 +
        (∑ t ∈ Finset.univ.erase (0 : ZMod (3^k)),
          (∑ p ∈ Nat.primesLE (3*m) \ Nat.primesLE m,
            (Real.log p : ℂ) * stdAddChar ((p : ZMod (3^k)) * t))^2).re / (m : ℝ)^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a274987.main := by
  rintro ⟨M, mass⟩ h
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨K, hK, hpos⟩ := h (2*(M+N+1))
  by_contra! none
  apply (not_le.mpr hpos)
  apply Finset.sum_nonpos
  intro k hk
  have hk' := (Finset.mem_Ioc.mp hk).1
  let m : ℕ := 3^k / 2
  have hm : 3^k = 2*m+1 := middle k
  have hex : k < 3^k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
  have hmn : N < m := by omega
  have hmp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  let S := Nat.primesLE (3*m) \ Nat.primesLE m
  have avoid : ∀ p ∈ S, ∀ q ∈ S, ¬ 3^k ∣ p + q := by
    intro p hp q hq hd
    obtain ⟨hl, hpr, hqr⟩ := balanced hm hp hq hd
    exact (not_lt.mpr (none p ⟨hpr, hqr⟩)) (hmn.trans hl)
  have hmass : Real.log 2 / 2 * m ≤ ∑ p ∈ S, Real.log p := mass m (by omega)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw : Real.log 2 / 3 * m ≤ ∑ p ∈ S, Real.log p :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hmp.le) hmass
  dsimp only
  rw [deficit S avoid, neg_div, ← sub_eq_add_neg, sub_nonpos,
    le_div_iff₀ (by positivity : (0:ℝ) < (m:ℝ)^2), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hw _

end OMA.R_oeis_a274987_R2
