import OMAReductions.R_OeisA229969_conjecture_3b_R1_H2_R1_H2_R1

/-!
-- Credit: @djinyus
-- Source: https://oeis.org/A229969 comment (i), second assertion

A rough-number sieve for x = 1. Put z = n - 1 - y. The two linear primes
sum to 2n. We first remove all prime divisors of 2yz+1 up to its cube root.
Among survivors, counting prime factors with multiplicity detects the remaining
semiprimes, including squares. The sufficient estimates below are conjectural.
-/

namespace OMA.R_OeisA229969_conjecture_3b_R1_H2_R1_H2_R1_H3_R2

open scoped Classical

/-- A single integral choice of y works simultaneously at all primes up to M.
It is 1 modulo primes dividing 2n-1 and 0 modulo the others. -/
theorem admissible {n : ℕ} (hn : 1 ≤ n) (hr : n % 3 ≠ 2) (M : ℕ) :
    ∃ a : ℤ, ∀ p : ℕ, p.Prime → p ≤ M →
      let y : ZMod p := a
      let z : ZMod p := n - 1 - y
      (2*y+1) * (2*z+1) * (2*y*z+1) ≠ 0 := by
  refine ⟨1 - ((2*n-1 : ℕ) : ℤ)^M.factorial, fun p hp hM => ?_⟩
  let inst : Fact p.Prime := ⟨hp⟩
  let b : ZMod p := ((2*n-1 : ℕ) : ZMod p)
  have he : b = 2*(n : ZMod p)-1 := by
    unfold b
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  simp only [Int.cast_sub, Int.cast_one, Int.cast_pow, Int.cast_natCast]
  by_cases hb : b = 0
  · have hd := (ZMod.natCast_eq_zero_iff (2*n-1) p).mp hb
    have h2 : (2 : ZMod p) ≠ 0 := by
      have hh : ¬ p ∣ 2 := by
        intro h
        have := Nat.le_of_dvd (by decide : 0 < 2) h
        have := hp.two_le
        have : p = 2 := by omega
        subst p
        omega
      exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 p).mp hh
    have h3 : (3 : ZMod p) ≠ 0 := by
      have hh : ¬ p ∣ 3 := by
        intro h
        have := Nat.le_of_dvd (by decide : 0 < 3) h
        have := hp.two_le
        interval_cases p <;> omega
      exact_mod_cast mt (ZMod.natCast_eq_zero_iff 3 p).mp hh
    have hy : 1 - b ^ M.factorial = 1 := by rw [hb, zero_pow (Nat.factorial_pos M).ne', sub_zero]
    have hz : 2*((n : ZMod p)-1-1)+1 = -2 := by
      linear_combination he.symm.trans hb
    rw [hy, mul_one, show (2 : ZMod p)+1 = 3 by norm_num, hz]
    exact mul_ne_zero (mul_ne_zero h3 (neg_ne_zero.mpr h2)) (neg_ne_zero.mpr h2)
  · have hd := Nat.dvd_factorial (show 0 < p-1 by have := hp.two_le; omega)
      (show p-1 ≤ M by omega)
    have hy : 1 - b ^ M.factorial = 0 := by
      obtain ⟨k, hk⟩ := hd
      rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one hb, one_pow, sub_self]
    have hz : 2*((n : ZMod p)-1)+1 = b := by rw [he]; ring
    rw [hy]
    simpa only [mul_zero, zero_mul, zero_add, sub_zero, one_mul, mul_one, hz] using hb

/-- The excluded residue really does have a local obstruction at 3. -/
theorem obstruction {n : ℕ} (hr : n % 3 = 2) (y : ZMod 3) :
    let z : ZMod 3 := n - 1 - y
    (2*y+1) * (2*z+1) * (2*y*z+1) = 0 := by
  have he : (n : ZMod 3) = 2 := by
    conv_lhs => rw [← Nat.mod_add_div n 3]
    rw [hr]
    norm_num
    exact Or.inl (by decide)
  rw [he]
  revert y
  decide

/-- If the least prime divisor is above the cube root, every composite survivor
has exactly two prime factors counted with multiplicity. -/
theorem rough_length {u : ℕ} (hu : 1 < u) (hs : u < u.minFac^3) :
    u.primeFactorsList.length = if u.Prime then 1 else 2 := by
  split_ifs with hp
  · rw [Nat.primeFactorsList_prime hp]; rfl
  obtain ⟨v,hv⟩ := Nat.minFac_dvd u
  have hq := Nat.minFac_prime hu.ne'
  have hvp : 0 < v := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hv; omega
  have hv1 : v ≠ 1 := by
    intro h
    rw [h, mul_one] at hv
    exact hp (hv.symm ▸ hq)
  have vp : v.Prime := by
    by_contra hvn
    have hle : u.minFac ≤ v.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime hv1).two_le
        ((Nat.minFac_dvd v).trans (hv.symm ▸ Nat.dvd_mul_left v u.minFac))
    have hsq := (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self hvp hvn)
    apply hs.not_ge
    calc
      _ = u.minFac * u.minFac^2 := by ring
      _ ≤ u.minFac * v := Nat.mul_le_mul_left _ hsq
      _ = u := hv.symm
  have e := (Nat.perm_primeFactorsList_mul hq.ne_zero hvp.ne').length_eq
  rw [← hv, Nat.primeFactorsList_prime hq, Nat.primeFactorsList_prime vp] at e
  exact e

/-- The factor-count bound guarantees a positive proportion of prime survivors. -/
theorem survivors (S : Finset ℕ) (T : ℕ → ℕ)
    (h : ∀ y ∈ S, 1 < T y ∧ T y < (T y).minFac^3)
    (havg : 5 * (∑ y ∈ S, (T y).primeFactorsList.length) ≤ 9 * S.card) :
    S.card ≤ 5 * (S.filter fun y => (T y).Prime).card := by
  have he : (∑ y ∈ S, (T y).primeFactorsList.length) +
      (S.filter fun y => (T y).Prime).card = 2 * S.card := by
    calc
      _ = (∑ y ∈ S, (T y).primeFactorsList.length) +
          ∑ y ∈ S, if (T y).Prime then 1 else 0 := by simp
      _ = ∑ _y ∈ S, 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [rough_length (h y hy).1 (h y hy).2]
        split <;> decide
      _ = _ := by simp [mul_comm]
  omega

/-- Lower sieve estimate for locally admissible rows. No primality test on T is needed. -/
def H1 : Prop :=
  ∀ n : ℕ, 8192 < n → n % 3 ≠ 2 →
    ¬ (2*(n-2)+1).Prime → ¬ ((2*(n-3)+1).Prime ∧ (4*(n-3)+1).Prime) →
    ¬ ((2*(n-5)+1).Prime ∧ (12*(n-5)+1).Prime) →
    (∀ M : ℕ, ∃ a : ℤ, ∀ p : ℕ, p.Prime → p ≤ M →
      let y : ZMod p := a
      let z : ZMod p := n - 1 - y
      (2*y+1) * (2*z+1) * (2*y*z+1) ≠ 0) →
    let T := fun y : ℕ => 2*y*(n-1-y)+1
    let S := (Finset.Icc 1 ((n-1)/2)).filter fun y =>
      (2*y+1).Prime ∧ (2*(n-1-y)+1).Prime ∧ T y < (T y).minFac^3
    n ≤ 4 * S.card^4

/-- Upper bound on the first moment of Ω(T) over the rough Goldbach pairs. -/
def H2 : Prop :=
  ∀ n : ℕ, 8192 < n → n % 3 ≠ 2 →
    ¬ (2*(n-2)+1).Prime → ¬ ((2*(n-3)+1).Prime ∧ (4*(n-3)+1).Prime) →
    ¬ ((2*(n-5)+1).Prime ∧ (12*(n-5)+1).Prime) →
    let T := fun y : ℕ => 2*y*(n-1-y)+1
    let S := (Finset.Icc 1 ((n-1)/2)).filter fun y =>
      (2*y+1).Prime ∧ (2*(n-1-y)+1).Prime ∧ T y < (T y).minFac^3
    5 * (∑ y ∈ S, (T y).primeFactorsList.length) ≤ 9 * S.card

theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_3b_R1_H2_R1_H2_R1.H3 := by
  intro lower upper n hn hr h2 h3 h5
  let T := fun y : ℕ => 2*y*(n-1-y)+1
  let S := (Finset.Icc 1 ((n-1)/2)).filter fun y =>
    (2*y+1).Prime ∧ (2*(n-1-y)+1).Prime ∧ T y < (T y).minFac^3
  have hlo : n ≤ 4*S.card^4 := lower n hn hr h2 h3 h5 (admissible (by omega) hr)
  have hpos : 0 < S.card := Nat.pos_of_ne_zero fun hz => by
    rw [hz] at hlo
    norm_num at hlo
    omega
  have h : ∀ y ∈ S, 1 < T y ∧ T y < (T y).minFac^3 := by
    intro y hy
    obtain ⟨hb, _, _, ht⟩ := Finset.mem_filter.mp hy
    obtain ⟨ha, he⟩ := Finset.mem_Icc.mp hb
    have hz : 0 < n-1-y := by omega
    refine ⟨?_, ht⟩
    exact Nat.lt_add_of_pos_left (by positivity)
  have good := survivors S T h (upper n hn hr h2 h3 h5)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp
    (show 0 < (S.filter fun y => (T y).Prime).card by omega)
  obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hy
  obtain ⟨hb,py,pz,_⟩ := Finset.mem_filter.mp hm
  obtain ⟨ha,he⟩ := Finset.mem_Icc.mp hb
  exact ⟨1, y, n-1-y, by decide, ha, by omega, by omega, py, pz, by simpa [T] using hp⟩

end OMA.R_OeisA229969_conjecture_3b_R1_H2_R1_H2_R1_H3_R2
