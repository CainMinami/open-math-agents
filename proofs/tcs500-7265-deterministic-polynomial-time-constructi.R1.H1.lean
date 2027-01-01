import OMAReductions.R_tcs500_7265_deterministic_polynomial_time_constructi_R1
import Mathlib

open OMA.S_tcs500_7265_deterministic_polynomial_time_constructi
open OMA.R_tcs500_7265_deterministic_polynomial_time_constructi_R1

private theorem bertrand_pow2 (n : ℕ) (hn : 2 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 2 ^ (n - 1) ≤ p ∧ p < 2 ^ n := by
  have hm : 2 ^ (n - 1) ≠ 0 := by positivity
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (n - 1)) hm
  have h2 : 2 * 2 ^ (n - 1) = 2 ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [h2] at hle
  have hne : p ≠ 2 ^ n := by
    intro heq
    have hpow : ¬ (2 ^ n).Prime := by
      have : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega : n ≠ 0)
      intro hpr
      have := hpr.eq_one_or_self_of_dvd 2 this
      rcases this with h1 | hself
      · omega
      · have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
        omega
    exact hpow (heq ▸ hp)
  exact ⟨p, hp, Nat.le_of_lt hlt, lt_of_le_of_ne hle hne⟩

private theorem encodePosNum_bounds (p : PosNum) :
    1 ≤ (Computability.encodePosNum p).length ∧
    2 ^ ((Computability.encodePosNum p).length - 1) ≤ (p : ℕ) ∧
    (p : ℕ) < 2 ^ (Computability.encodePosNum p).length := by
  induction p with
  | one => decide
  | bit0 m ih =>
    obtain ⟨h1, hlo, hhi⟩ := ih
    simp only [Computability.encodePosNum, List.length_cons, PosNum.cast_bit0]
    have hsub : ((Computability.encodePosNum m).length + 1 - 1) = (Computability.encodePosNum m).length := by omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [hsub]
      have : 2 ^ (Computability.encodePosNum m).length = 2 * 2 ^ ((Computability.encodePosNum m).length - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel h1]
      omega
    · rw [pow_succ']
      omega
  | bit1 m ih =>
    obtain ⟨h1, hlo, hhi⟩ := ih
    simp only [Computability.encodePosNum, List.length_cons, PosNum.cast_bit1]
    have hsub : ((Computability.encodePosNum m).length + 1 - 1) = (Computability.encodePosNum m).length := by omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [hsub]
      have : 2 ^ (Computability.encodePosNum m).length = 2 * 2 ^ ((Computability.encodePosNum m).length - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel h1]
      omega
    · rw [pow_succ']
      omega

private theorem interval_iff_encodeNat_length (n p : ℕ) (hn : 2 ≤ n) :
    (2 ^ (n - 1) ≤ p ∧ p < 2 ^ n) ↔ (Computability.encodeNat p).length = n := by
  unfold Computability.encodeNat
  cases hp : (p : Num) with
  | zero =>
    have hp0 : p = 0 := by
      have := congrArg (fun x : Num => (x : ℕ)) hp
      simpa using this
    subst hp0
    simp only [Computability.encodeNum, List.length_nil]
    constructor
    · rintro ⟨hlo, _⟩
      have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
      omega
    · intro h; omega
  | pos m =>
    have hpm : p = (m : ℕ) := by
      have := congrArg (fun x : Num => (x : ℕ)) hp
      simpa using this
    rw [hpm]
    simp only [Computability.encodeNum]
    obtain ⟨h1, hlo, hhi⟩ := encodePosNum_bounds m
    set k := (Computability.encodePosNum m).length
    constructor
    · rintro ⟨hlo', hhi'⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ k ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · have : 2 ^ n ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    · intro heq
      rw [heq] at hlo hhi
      exact ⟨hlo, hhi⟩

private theorem unaryEncodeNat_length (n : ℕ) : (Computability.unaryEncodeNat n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Computability.unaryEncodeNat, ih]

theorem OMA.solution : OMA.R_tcs500_7265_deterministic_polynomial_time_constructi_R1.H1 :=
  ⟨bertrand_pow2, unaryEncodeNat_length, interval_iff_encodeNat_length⟩
