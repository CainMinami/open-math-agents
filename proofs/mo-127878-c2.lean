import OMAStatements.S_mo_127878_c2
import Mathlib.Init

open OMA.S_mo_127878_c2

private theorem shell (d n : Nat) : sphere d n = if d ∣ n then 2 else 0 := by
  unfold sphere
  simp only [List.countP_cons, List.countP_nil, Int.dvd_neg, Int.natCast_dvd_natCast,
    decide_eq_true_eq]
  split <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_127878_c2.main := by
  intro d hd
  have hs (n : Nat) : through d n = 1 + 2 * (n / d) := by
    induction n with
    | zero => simp [through]
    | succ n ih =>
      rw [through, ih, shell, Nat.succ_div]
      split <;> omega
  refine ⟨hs, ?_⟩
  intro B
  refine ⟨B * d, ?_⟩
  intro n hn
  have h : B ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr hn
  rw [hs]
  omega
