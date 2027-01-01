import OMAReductions.R_oeis_a282459_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
The odd multiples of 306110805 in the required interval have
multipliers 449, 451, ..., 897. A 13-bit field supplies the
exponent in the low six bits and a proper divisor in the rest.
-/

namespace PowerDifference

private def data : ℕ :=
  0x4422e4110cb8a5ca5e491108905cb2e1291c88e5c7223111559a441221170c886a4f6ada9408884482e49714b944472e3111888a5c22209108b8e4436aea90cb824442243d41490bd6223b52488c4452e291048845c6221972cb84bc22221120b88a4e527911d4a04462229f14882442521110cb925c52e51110890ace2e5970888ea4d22311157a84412212f5c886d526ad29308884482e41724b8a4473e2911888a5cb22091097844432e23b4da8a444224170d5927c2223af1888c4452e49104884a43221b55cb965c22221120b8e5c46af111cb82446222b504882442523110cb905c92e291108905c6528172c88ef622231114b8844122117048865c352947848884485219720b924472e5111888abc822091097884432e397117a44442242918b86a45223ab2888c4452e411048845ca22197194925cb2221120f825c72e2111d586446222970c8824423e1110d4905c82e49110890ee12e3294c88e5c22231114b8e4412212910886a4e

private def exponent (i : ℕ) := (data >>> (13*i)) % 64
private def divisor (i : ℕ) := (data >>> (13*i + 6)) % 128

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma check : ∀ i : Fin 225,
    let a := 306110805 * (449 + 2*i.val)
    let k := exponent i
    let d := divisor i
    0 < k ∧ 2 ^ k < a ∧ 1 < d ∧ d < a - 2 ^ k ∧ (a - 2 ^ k) % d = 0 := by
  decide +kernel

theorem composite (i : Fin 225) (a : ℕ) (ha : a = 306110805 * (449 + 2*i.val)) :
    ∃ k : ℕ, 0 < k ∧ 2 ^ k < a ∧ 1 < a - 2 ^ k ∧ ¬ Nat.Prime (a - 2 ^ k) := by
  subst a
  obtain ⟨hk, hlt, hd, hu, he⟩ := check i
  refine ⟨exponent i, hk, hlt, lt_trans hd hu, ?_⟩
  intro hp
  rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero he) with h | h
  · exact hd.ne' h
  · exact hu.ne h

end PowerDifference

set_option maxHeartbeats 2200000 in
theorem OMA.solution : OMA.R_oeis_a282459_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h
  obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero h
  clear h
  have htlo : 449 ≤ t := by
    change 448 < t
    have hlo : 306110805 * 448 < 2*n+1 := lt_of_lt_of_le (by decide : 306110805 * 448 < 2 * (68719478772+1) + 1)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hl) 1)
    rw [ht] at hlo
    exact Nat.lt_of_mul_lt_mul_left hlo
  have hthi : t ≤ 897 := by
    by_contra! hbad
    have ha : 306110805 * 898 ≤ 2 * n + 1 := by
      rw [ht]
      exact Nat.mul_le_mul_left _ hbad
    exact (by decide : ¬ 306110805 * 898 ≤ 2 * 137438957544 + 1)
      (ha.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hu) 1))
  have odd : t % 2 = 1 := by
    have h1 : (306110805 * t) % 2 = 1 := by
      rw [← ht, Nat.add_mod, Nat.mul_mod_right, zero_add]
    rw [Nat.mul_mod, show 306110805 % 2 = 1 by decide, one_mul, Nat.mod_mod] at h1
    exact h1
  rw [ht]
  clear ht hu hl n
  refine PowerDifference.composite ⟨(t-449)/2, by omega⟩ _ ?_
  apply congrArg (306110805 * ·)
  dsimp only
  omega
