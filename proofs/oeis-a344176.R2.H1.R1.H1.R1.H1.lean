import OMAReductions.R_oeis_a344176_R2_H1_R1_H1_R1
import Mathlib

/-! Compare the quadratic target to the minimal possible exponential threshold. -/

private lemma exp_bound344 (k : ℕ) (hk : 3 ≤ k) :
    10 * (k * (k-1)) ≤ 4 * 3 ^ (k-1) + 24 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.succ_sub_one, show (3 : ℕ) ^ k = 3 ^ (k-1) * 3 by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]]
    have he : k - 1 + 1 = k := by omega
    nlinarith [Nat.mul_le_mul hk hk, congrArg (fun m : ℕ => k * m) he,
      Nat.mul_le_mul_left k hk]

theorem OMA.solution : OMA.R_oeis_a344176_R2_H1_R1_H1_R1.H1 := by
  intro p r hr hb
  have ex : ∃ j : ℕ, p ≤ r * 3 ^ j := by
    refine ⟨Nat.log 3 p + 1, ?_⟩
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 3) p).le.trans
      (Nat.le_mul_of_pos_left _ (by omega))
  let k := Nat.find ex
  have hk : p ≤ r * 3 ^ k := Nat.find_spec ex
  have hlo : 3 ≤ k := by
    by_contra! h
    have hpow : 3 ^ k ≤ 3 ^ (2 : ℕ) := Nat.pow_le_pow_right (by decide) (by omega)
    have hle := hk.trans (Nat.mul_le_mul_left r hpow)
    norm_num at hle
    omega
  have hlt : r * 3 ^ (k-1) < p :=
    lt_of_not_ge (Nat.find_min ex (show k-1 < k by omega))
  have h3 := (Nat.mul_le_mul_right (3 ^ (k-1)) hr).trans_lt hlt
  have h4 := exp_bound344 k hlo
  exact ⟨k, hk, by omega⟩
