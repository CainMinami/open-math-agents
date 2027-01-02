import OMAReductions.R_oeis_a190638_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# The band from 601 to 1200 in A190638

The residue restrictions and the power of two condition are already inconsistent.
Repeated squaring with 26 bits of the exponent suffices.
-/

namespace Range190

def mp (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t+1, e => (mp m t (e/2) ^ 2 * 2^(e%2)) % m

lemma mp_spec (m t e : ℕ) (h : e < 2^t) :
    (mp m t e : ZMod m) = 2^e := by
  induction t generalizing e with
  | zero =>
    rw [pow_zero] at h
    simp [mp,show e = 0 by omega]
  | succ t ih =>
    rw [pow_succ] at h
    rw [mp,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,ih _ (by omega)]
    push_cast
    rw [← pow_mul, ← pow_add, mul_comm (e/2), Nat.div_add_mod]

def ok (m : ℕ) : Bool :=
  decide (3 ∣ m ∨ m % 4 ≠ 3 ∨ m % 5 = 1 ∨ m % 7 = 6) ||
  let u := 6*m-1
  decide (¬ u ∣ mp u 26 (3*m*u) + 1)

lemma impossible (m : ℕ) (hi : m ≤ 1200) (hv : ok m = true)
    (h3 : ¬ 3 ∣ m) (h4 : m % 4 = 3) (h5 : m % 5 ≠ 1) (h7 : m % 7 ≠ 6)
    (hp : (2 : ZMod (6*m-1))^(3*m*(6*m-1)) = -1) : False := by
  simp only [ok,Bool.or_eq_true,decide_eq_true_eq] at hv
  rcases hv with (h|h|h|h)|h
  · exact h3 h
  · exact h h4
  · exact h5 h
  · exact h7 h
  apply h
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have hle : 3*m*(6*m-1) < 2^26 :=
    lt_of_le_of_lt (Nat.mul_le_mul (by omega : 3*m ≤ 3600) (by omega : 6*m-1 ≤ 7199))
      (by decide)
  rw [Nat.cast_add,Nat.cast_one,mp_spec _ _ _ hle,hp,neg_add_cancel]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
lemma cover : (List.range 600).all (fun i => ok (i+601)) = true := by
  decide +kernel

end Range190

theorem OMA.solution : OMA.R_oeis_a190638_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi h3 _ _ _ h4 h5 h7 _ hp
  have h := List.all_eq_true.mp Range190.cover (m-601) (List.mem_range.mpr (by omega))
  rw [show m-601+601 = m by omega] at h
  exact (Range190.impossible m hhi h h3 h4 h5 h7 hp).elim
