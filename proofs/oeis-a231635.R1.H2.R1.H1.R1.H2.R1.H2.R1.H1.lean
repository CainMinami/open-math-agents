import OMAReductions.R_oeis_a231635_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.List.Enum

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A231635
-- For the factorial gcd test see #401642 and my proof in #412695.

-- When 3 divides n, the choice m = n forces a factor of three.
-- Otherwise it is the largest possible modulus. Among proper divisors
-- of a multiple of three the largest is n/2 or n/3 according to parity.
private def topModulus (n : ℕ) : ℕ :=
  if 3 ∣ n then (if 2 ∣ n then n / 2 else n / 3) else n

private lemma modulusBound {n m k : ℕ} (hn : 0 < n) (hm : m ∣ n)
    (hk : 2 ≤ k) (hkm : 2 * k ≤ m) (cop : k.Coprime m)
    (hp : Nat.Prime (2 * (n / m * k * (m - k)) - 1)) :
    m ≤ topModulus n := by
  unfold topModulus
  by_cases h3 : 3 ∣ n
  case neg => rw [if_neg h3]; exact Nat.le_of_dvd hn hm
  rw [if_pos h3]
  have ne : m ≠ n := by
    intro eq
    subst m
    rw [Nat.div_self hn, Nat.one_mul] at hp
    have nd : ¬ 3 ∣ k := by
      intro d
      have := Nat.eq_one_of_dvd_coprimes cop d h3
      omega
    have res : k * (n - k) % 3 = 2 := by
      rw [Nat.mul_mod]
      rcases (show k % 3 = 1 ∨ k % 3 = 2 by omega) with e | e
      · simp only [e, show (n - k) % 3 = 2 by omega, Nat.reduceMul, Nat.reduceMod]
      · simp only [e, show (n - k) % 3 = 1 by omega, Nat.reduceMul, Nat.reduceMod]
    have large : 2 * 2 ≤ k * (n - k) := Nat.mul_le_mul hk (by omega)
    have dvd : 3 ∣ 2 * (k * (n - k)) - 1 := by omega
    have := hp.eq_one_or_self_of_dvd 3 dvd
    omega
  obtain ⟨q, hq⟩ := hm
  have two : 2 ≤ q := by
    by_contra! h
    rcases (show q = 0 ∨ q = 1 by omega) with e | e
    · rw [e, Nat.mul_zero] at hq
      omega
    · rw [e, Nat.mul_one] at hq
      omega
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2]
    have := Nat.mul_le_mul_left m two
    omega
  · rw [if_neg h2]
    have three : 3 ≤ q := by
      by_contra! h
      rw [show q = 2 by omega] at hq
      omega
    have := Nat.mul_le_mul_left m three
    omega

-- One gcd suffices since every possible trial divisor divides 313!.
private lemma primeFromGcd {p : ℕ} (lo : 313 < p) (hi : p < 314 * 314)
    (cop : p.Coprime (Nat.factorial 313)) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro d hd hs dvd
  have bound : p.sqrt < 314 := Nat.sqrt_lt.mpr hi
  have := Nat.eq_one_of_dvd_coprimes cop dvd (Nat.dvd_factorial (by omega) (by omega))
  omega

private def checkK (n k : ℕ) : Bool :=
  let m := topModulus n
  let p := 2 * (n / m * k * (m - k)) - 1
  decide (m ∣ n ∧ 2 ≤ k ∧ k ≤ 47 ∧ 2 * k ≤ m ∧ k.Coprime m ∧
    313 < p ∧ p < 314 * 314 ∧ p.Coprime (Nat.factorial 313))

private lemma checkBlock (start stop : ℕ) (ks : List ℕ)
    (size : start + ks.length = stop + 1)
    (valid : (ks.zipIdx start).all (fun r => checkK r.2 r.1) = true)
    (n : ℕ) (lo : start ≤ n) (hi : n ≤ stop) : ∃ k, checkK n k = true := by
  rw [List.all_eq_true, List.forall_mem_zipIdx] at valid
  have i : n - start < ks.length := by omega
  specialize valid (n - start) i
  rw [Nat.add_sub_of_le lo] at valid
  exact ⟨ks[n - start], valid⟩

-- For each n in ascending order, the list supplies only the small
-- normalized summand k. The modulus and the candidate prime are recomputed.
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem chooseK (n : ℕ) (lo : 700 < n) (hi : n ≤ 1400) :
    ∃ k, checkK n k = true := by
  exact checkBlock 701 1400
    [
      5,2,2,17,6,3,2,11,4,3,2,3,2,4,2,5,2,3,7,7,5,7,3,7,6,2,4,3,8,11,6,5,
      7,7,4,3,2,4,4,3,2,5,2,47,2,3,2,19,10,7,5,3,3,5,2,5,2,5,2,11,3,14,22,5,
      11,13,3,11,2,9,5,5,2,2,6,3,2,3,4,7,5,3,7,5,3,5,3,5,3,3,6,7,2,15,4,13,
      4,5,2,21,4,3,2,7,6,3,2,7,5,8,5,5,6,5,2,5,2,3,2,13,8,2,3,7,21,3,2,5,
      2,19,2,3,2,2,2,13,2,3,2,13,8,5,2,5,2,4,5,5,2,3,3,5,3,15,29,15,4,10,5,7,
      4,3,4,5,3,5,3,3,2,2,8,5,2,5,2,11,2,9,2,3,6,2,3,7,4,3,2,5,2,21,2,3,
      8,2,2,11,4,5,4,17,3,3,4,15,4,2,10,5,8,3,5,17,2,7,11,3,2,8,12,3,2,7,3,17,
      2,5,8,7,5,7,8,3,6,9,3,7,2,11,5,23,15,5,3,9,11,3,2,13,4,9,2,3,2,5,3,3,
      2,7,4,23,11,11,4,7,2,2,3,5,2,3,3,5,5,5,4,13,3,4,2,3,19,5,2,5,2,3,2,5,
      2,2,3,7,2,9,4,5,7,5,5,3,3,4,2,9,11,5,2,41,2,11,2,3,5,5,2,11,4,3,5,7,
      5,3,4,9,2,5,2,7,2,7,5,7,4,5,14,3,2,10,7,3,2,5,4,7,14,3,6,3,9,17,3,7,
      7,7,2,5,2,3,2,7,5,2,2,5,4,11,2,11,5,11,2,17,2,4,7,5,2,3,4,7,6,3,7,5,
      3,2,2,9,5,3,5,11,2,5,4,5,3,4,5,3,3,7,3,5,4,25,8,7,4,2,5,3,4,7,2,5,
      5,3,2,3,5,5,2,25,11,3,6,25,2,3,4,7,2,2,3,11,2,5,2,47,3,3,2,17,4,2,3,3,
      7,7,8,11,2,5,16,3,5,4,4,7,7,9,2,13,2,3,2,7,4,2,15,3,3,5,2,25,3,11,2,7,
      13,4,2,5,11,11,3,5,4,3,4,11,4,2,3,5,4,7,2,7,3,3,2,17,3,5,4,3,5,9,3,25,
      7,15,4,5,3,4,4,7,9,11,9,13,3,11,3,3,5,2,6,5,4,5,2,7,6,5,2,9,8,2,5,7,
      6,3,6,5,2,3,10,13,2,2,2,3,2,3,4,13,3,5,3,5,2,10,2,3,2,7,3,5,4,5,4,21,
      2,4,2,9,2,3,7,5,3,5,17,5,2,7,3,7,2,5,2,11,2,9,2,19,5,5,4,15,4,3,3,5,
      2,3,4,3,6,7,4,3,7,7,7,23,3,9,4,9,4,5,5,3,3,11,5,5,2,15,6,5,4,4,2,7,
      4,9,3,5,6,15,10,3,2,38,3,3,2,15,3,7,2,9,7,9,3,2,2,19,9,15,4,11,10,7,3,5,
      2,2,3,3,2,5,2,17,5,3,2,5,2,2,7,5,2,13,5,11,2,7,16,11,3,4,4,9]
    (by decide +kernel) (by decide +kernel) n lo hi

-- The largest admissible modulus works unconditionally throughout this interval.
private theorem maximalPartition (n : ℕ) (lo : 700 < n) (hi : n ≤ 1400) :
    ∃ m : ℕ, m ∣ n ∧ (∃ k : ℕ, 2 ≤ k ∧ k ≤ 47 ∧ 2 * k ≤ m ∧ k.Coprime m ∧
      Nat.Prime (2 * (n / m * k * (m - k)) - 1)) ∧
      ∀ a b : ℕ, a ∣ n → 2 ≤ b → 2 * b ≤ a → b.Coprime a →
        Nat.Prime (2 * (n / a * b * (a - b)) - 1) → a ≤ m := by
  obtain ⟨k, h⟩ := chooseK n lo hi
  unfold checkK at h
  let m := topModulus n
  let p := 2 * (n / m * k * (m - k)) - 1
  have info : m ∣ n ∧ 2 ≤ k ∧ k ≤ 47 ∧ 2 * k ≤ m ∧ k.Coprime m ∧
      313 < p ∧ p < 314 * 314 ∧ p.Coprime (Nat.factorial 313) := of_decide_eq_true h
  obtain ⟨hm, hk, upper, hkm, hc, low, high, test⟩ := info
  exact ⟨m, hm, ⟨k, hk, upper, hkm, hc, primeFromGcd low high test⟩,
    fun _ _ ha hb hba hc' hp => modulusBound (by omega) ha hb hba hc' hp⟩

theorem OMA.solution : OMA.R_oeis_a231635_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _
  obtain ⟨m, hm, ⟨k, hk, _, hkm, hc, hp⟩, _⟩ := maximalPartition n lo hi
  exact ⟨m, hm, k, hk, hkm, hc, hp⟩
