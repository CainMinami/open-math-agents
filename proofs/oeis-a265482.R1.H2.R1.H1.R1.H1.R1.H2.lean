import OMAReductions.R_oeis_a265482_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! The golden-ratio root 4^k is a square and p is 3 modulo 4. -/

theorem OMA.solution : OMA.R_oeis_a265482_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro k p heq hp
  have hk : k ≠ 0 := by
    rintro rfl
    norm_num at heq
    exact hp.ne_zero heq
  have hbig : 2 < p := by
    have hh : 4 ≤ 4 ^ k := Nat.le_self_pow hk 4
    have hs : 16 ^ k = (4 ^ k) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rw [hs] at heq
    have h : 4 ^ k + 4 ≤ (4 ^ k) ^ 2 := by nlinarith
    omega
  have he : 16 ^ k = p + (4 ^ k + 1) := by omega
  have ho : Odd (p / 2) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [pow_succ, pow_succ] at he
    exact ⟨p / 4, by omega⟩
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ho, ?_⟩
  · have hz := congrArg (fun a : ℕ => (a : ZMod p)) he
    push_cast at hz
    rw [ZMod.natCast_self, zero_add] at hz
    rw [← pow_mul, Nat.mul_comm, pow_mul, show (4 : ZMod p) ^ 2 = 16 by ring]
    exact hz
  · have htwo : (2 : ZMod p) ≠ 0 := by
      have hn : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hbig
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hn
    have heven : 2 * (p / 2) = p - 1 := by
      cases k with
      | zero => contradiction
      | succ j => rw [pow_succ, pow_succ] at he; omega
    rw [show (4 : ZMod p) = 2 ^ 2 by ring, ← pow_mul, ← pow_mul,
      ← Nat.mul_assoc, Nat.mul_right_comm, heven, pow_mul, ZMod.pow_card_sub_one_eq_one htwo, one_pow]
