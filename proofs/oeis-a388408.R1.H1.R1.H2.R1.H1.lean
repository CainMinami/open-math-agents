import OMAReductions.R_oeis_a388408_R1_H1_R1_H2_R1

/-! A pair of necessary Fermat congruences at a common exponent.
Each increase of the index triples the exponent, so one cubing
suffices at each step. -/
namespace TwinCheck

def mid (k : ℕ) := 128 * 3^k

def residue (m : ℕ) : ℕ → ℕ
  | 0 => 2^128 % m
  | k+1 => (residue m k)^3 % m

lemma correct (m k : ℕ) : (residue m k : ZMod m) = 2 ^ mid k := by
  induction k with
  | zero => simp only [residue, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat, mid, pow_zero, mul_one]
  | succ k ih =>
    rw [residue, ZMod.natCast_mod, Nat.cast_pow, ih, ← pow_mul]
    simp only [mid,pow_succ,mul_assoc]

def test (k : ℕ) : Bool :=
  let p := mid k + 1
  let q := mid k - 1
  (residue p k * 2 % p == 2 % p) && (residue q k % q == 4 % q)

lemma necessary (k : ℕ) (hp : (mid k+1).Prime) (hq : (mid k-1).Prime) :
    test k = true := by
  let p := mid k+1
  let q := mid k-1
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  simp only [test,Bool.and_eq_true,beq_iff_eq]
  constructor
  · apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
    rw [Nat.cast_mul, correct, Nat.cast_ofNat, ← pow_succ]
    exact ZMod.pow_card (2 : ZMod p)
  · apply (ZMod.natCast_eq_natCast_iff' _ _ q).mp
    rw [correct, Nat.cast_ofNat]
    have e : mid k = q+1 := (Nat.sub_add_cancel (show 1 ≤ mid k by unfold mid; exact Nat.succ_le_of_lt (by positivity))).symm
    calc
      (2 : ZMod q) ^ mid k = 2 ^ (q+1) := congrArg _ e
      _ = 4 := by rw [pow_succ, ZMod.pow_card]; norm_num

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
lemma checked : ∀ i : Fin 300, test (301+i.val) = false := by decide +kernel

end TwinCheck

open TwinCheck in
theorem OMA.solution : OMA.R_oeis_a388408_R1_H1_R1_H2_R1.H1 := by
  rintro k hl hu _ ⟨hp,hq⟩
  have h := checked ⟨k-301, by omega⟩
  change test (301+(k-301)) = false at h
  rw [show 301+(k-301) = k by omega, necessary k hp hq] at h
  contradiction


