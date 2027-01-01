import OMAReductions.R_oeis_a047949_R2_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
The primes below a bound are held as one natural number `P`: bit `j ≥ 1` of `P` is set only if
`2 j + 1` is prime. Composite positions come from periodic masks `(2^(d m) - 1) / (2^d - 1)`.
Shifting `P` by `i + 1` for each small prime `2 i + 1` and taking the union marks every `n` for
which `2 n` is a sum of that prime and another one, so a whole band is checked with a few
thousand operations on large numbers.
-/

namespace GoldBits

/-- The number with ones exactly at the positions `0, d, 2 d, ..., (m-1) d`. -/
def geo (d m : ℕ) : ℕ := Nat.div (Nat.pred (Nat.pow 2 (Nat.mul d m))) (Nat.pred (Nat.pow 2 d))

theorem geo_bit {d m t : ℕ} (hd : 0 < d) (ht : t < m) : (geo d m).testBit (d * t) = true := by
  have two : 2 ≤ 2 ^ d := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have e : geo d m = ∑ i ∈ Finset.range m, (2 ^ d) ^ i := by
    rw [Nat.geomSum_eq two]
    change (2 ^ (d * m) - 1) / (2 ^ d - 1) = _
    rw [pow_mul]
  rw [e]
  clear e
  induction m with
  | zero => omega
  | succ m ih =>
    have lt : ∑ i ∈ Finset.range m, (2 ^ d) ^ i < 2 ^ (d * m) := by
      rw [pow_mul]
      exact Nat.geomSum_lt two (fun k hk => Finset.mem_range.mp hk)
    have glue := Nat.two_pow_add_eq_or_of_lt lt 1
    rw [mul_one] at glue
    rw [Finset.sum_range_succ, add_comm, ← pow_mul, glue, Nat.testBit_or]
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with h | h
    · subst h
      rw [Nat.testBit_two_pow_self, Bool.true_or]
    · rw [ih h, Bool.or_true]

/-- Positions of the proper multiples of `3, 5, ..., 2 B + 1`. -/
def comp (L B : ℕ) : ℕ :=
  Nat.rec 0 (fun k y => Nat.lor y (Nat.shiftLeft
    (geo (2 * k + 3) (Nat.succ (Nat.div L (2 * k + 3)))) (3 * k + 4))) B

theorem comp_bit {L B k t : ℕ} (hk : k < B) (ht : t ≤ L / (2 * k + 3)) :
    (comp L B).testBit (3 * k + 4 + (2 * k + 3) * t) = true := by
  induction B with
  | zero => omega
  | succ B ih =>
    have e : comp L (B + 1) = comp L B |||
        (geo (2 * B + 3) (L / (2 * B + 3) + 1) <<< (3 * B + 4)) := rfl
    rw [e, Nat.testBit_or]
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with h | h
    · subst h
      rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel_left,
        geo_bit (by omega) (Nat.lt_succ_of_le ht)]
      simp
    · rw [ih h, Bool.true_or]

def full (L : ℕ) : ℕ := Nat.shiftLeft (Nat.pred (Nat.pow 2 L)) 1

/-- Bit `j` is set only for odd primes `2 j + 1` with `1 ≤ j ≤ L`. -/
def primes (L B : ℕ) : ℕ := Nat.xor (full L) (Nat.land (comp L B) (full L))

theorem primes_bit {L B j : ℕ} (hB : 2 * L + 1 < (2 * B + 3) ^ 2)
    (h : (primes L B).testBit j = true) : (2 * j + 1).Prime := by
  have e : primes L B = ((2 ^ L - 1) <<< 1) ^^^ (comp L B &&& ((2 ^ L - 1) <<< 1)) := rfl
  rw [e, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one] at h
  have hj : 1 ≤ j ∧ j ≤ L ∧ (comp L B).testBit j = false := by
    by_cases h1 : 1 ≤ j
    · by_cases h2 : j - 1 < L
      · cases hc : (comp L B).testBit j
        · exact ⟨h1, by omega, rfl⟩
        · simp [h1, h2, hc] at h
      · simp [h2] at h
    · simp [h1] at h
  obtain ⟨h1, h2, hc⟩ := hj
  by_contra np
  have sq := Nat.minFac_sq_le_self (by omega : 0 < 2 * j + 1) np
  have qp := Nat.minFac_prime (by omega : 2 * j + 1 ≠ 1)
  obtain ⟨c, hq⟩ := Nat.minFac_dvd (2 * j + 1)
  generalize (2 * j + 1).minFac = q at sq qp hq
  have q2 := qp.two_le
  have qc : q ≤ c := by
    by_contra hlt
    have := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge hlt) (by omega : 0 < q)
    rw [← hq, ← pow_two] at this
    omega
  have odd : q % 2 = 1 ∧ c % 2 = 1 := by
    have hm : q * c % 2 = 1 := by omega
    rcases Nat.mod_two_eq_zero_or_one q with a | a <;>
      rcases Nat.mod_two_eq_zero_or_one c with b | b <;> simp [Nat.mul_mod, a, b] at hm ⊢
  obtain ⟨k, rfl⟩ : ∃ k, q = 2 * k + 3 := ⟨(q - 3) / 2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, c = 2 * t + 3 := ⟨(c - 3) / 2, by omega⟩
  have pos : j = 3 * k + 4 + (2 * k + 3) * t := by
    have : 2 * j + 1 = 2 * (3 * k + 4 + (2 * k + 3) * t) + 1 := by rw [hq]; ring
    omega
  have kB : k < B := by
    by_contra hge
    have := Nat.pow_le_pow_left (by omega : 2 * B + 3 ≤ 2 * k + 3) 2
    omega
  have tL : t ≤ L / (2 * k + 3) := by
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
    omega
  rw [pos, comp_bit kB tL] at hc
  contradiction

/-- Union of the copies of `P` shifted by `i + 1` over the set bits `i < I` of `P`. -/
def cover (P I : ℕ) : ℕ :=
  Nat.rec 0 (fun i y => Nat.lor y
    (Nat.mul (Nat.mod (Nat.shiftRight P i) 2) (Nat.shiftLeft P (Nat.succ i)))) I

theorem cover_bit {P I n : ℕ} (h : (cover P I).testBit n = true) :
    ∃ i < I, P.testBit i = true ∧ i + 1 ≤ n ∧ P.testBit (n - (i + 1)) = true := by
  induction I with
  | zero =>
    have e : cover P 0 = 0 := rfl
    simp [e] at h
  | succ I ih =>
    have e : cover P (I + 1) = cover P I ||| (P >>> I % 2 * (P <<< (I + 1))) := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i, hi, rest⟩ := ih h
      exact ⟨i, by omega, rest⟩
    · rcases Nat.mod_two_eq_zero_or_one (P >>> I) with a | a
      · simp [a] at h
      · rw [a, one_mul, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
        refine ⟨I, by omega, ?_, h.1, h.2⟩
        rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, a]
        rfl

/-- Evaluate a natural number before substituting it. -/
def force (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n

theorem force_eq (n : ℕ) (f : ℕ → Bool) : force n f = f n := by cases n <;> rfl

def check (L B I lo T : ℕ) : Bool :=
  force (primes L B) fun P => Nat.beq
    (Nat.land (Nat.shiftRight (cover P I) (Nat.succ lo)) (geo 2 T)) (geo 2 T)

/-- Every odd `n` in the band `(lo, lo + 2 T]` is the midpoint of two primes. -/
theorem band {L B I lo T : ℕ} (hB : 2 * L + 1 < (2 * B + 3) ^ 2) (hI : 2 * I ≤ lo)
    (even : lo % 2 = 0) (hc : check L B I lo T = true) (n : ℕ) (h1 : lo < n) (h2 : n ≤ lo + 2 * T)
    (ho : Odd n) : ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  have o := Nat.odd_iff.mp ho
  unfold check at hc
  rw [force_eq] at hc
  have hc' : (cover (primes L B) I >>> (lo + 1)) &&& geo 2 T = geo 2 T := Nat.eq_of_beq_eq_true hc
  obtain ⟨t, rfl⟩ : ∃ t, n = lo + 1 + 2 * t := ⟨(n - lo - 1) / 2, by omega⟩
  have b := geo_bit (d := 2) (m := T) (t := t) (by decide) (by omega)
  rw [← hc', Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at b
  obtain ⟨i, hi, p, le, q⟩ := cover_bit b.1
  have hp := primes_bit hB p
  have hq := primes_bit hB q
  refine ⟨lo + 1 + 2 * t - (2 * i + 1), by omega, ?_, ?_⟩
  · rwa [show lo + 1 + 2 * t - (lo + 1 + 2 * t - (2 * i + 1)) = 2 * i + 1 by omega]
  · rwa [show lo + 1 + 2 * t + (lo + 1 + 2 * t - (2 * i + 1)) =
      2 * (lo + 1 + 2 * t - (i + 1)) + 1 by omega]

theorem band_ok : check 208600 322 156 156450 26075 = true := by decide +kernel

end GoldBits

theorem OMA.solution : OMA.R_oeis_a047949_R2_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n h1 h2 _ ho
  exact GoldBits.band (by norm_num) (by norm_num) (by norm_num) GoldBits.band_ok n h1
    (by omega) ho
