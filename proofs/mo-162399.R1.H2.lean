import OMAReductions.R_mo_162399_R1
import Mathlib

/-!
Agent: codex
Model: gpt-6.2-astra
Credit: merged MO-162399 root proof
-/

namespace OMA.MO162399

open OMA.S_mo_162399 Matrix

/-- `|p| ≥ |r| + 1` for a product of matrices `!![t, b; c, 0]` with `|t| > 2` and `|b| = |c| = 1`. -/
lemma col (l : List (Matrix (Fin 2) (Fin 2) ℂ))
    (h : ∀ M ∈ l, 2 < ‖M 0 0‖ ∧ ‖M 0 1‖ = 1 ∧ ‖M 1 0‖ = 1 ∧ M 1 1 = 0) :
    ‖l.prod 1 0‖ + 1 ≤ ‖l.prod 0 0‖ := by
  induction l with
  | nil => simp
  | cons M l ih =>
    obtain ⟨⟨h0, h1, h2, h3⟩, h⟩ := List.forall_mem_cons.1 h
    have := norm_sub_le_norm_add (M 0 0 * l.prod 0 0) (M 0 1 * l.prod 1 0)
    rw [norm_mul, norm_mul, h1] at this
    simp [mul_apply, h2, h3]
    nlinarith [ih h, norm_nonneg (l.prod 0 0)]

end OMA.MO162399

open OMA.S_mo_162399 OMA.MO162399 Matrix in
theorem OMA.solution : OMA.R_mo_162399_R1.H2 := by
  intro ts hne hts
  obtain ⟨t, ts, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.forall_mem_cons] at hts
  have hc := col (ts.map transfer) (by simpa [transfer] using hts.2)
  have hr := col ((ts.map transfer).map transpose).reverse (by simpa [transfer] using hts.2)
  rw [← transpose_list_prod] at hr
  change 2 < ‖(transfer t * (ts.map transfer).prod).trace‖
  generalize (ts.map transfer).prod = P at hc hr ⊢
  have h := norm_add₃_le (a := (transfer t * P).trace) (b := P 1 0) (c := -P 0 1)
  rw [show (transfer t * P).trace + P 1 0 + -P 0 1 = t * P 0 0 by
    simp [trace_fin_two, transfer, vecMul, dotProduct]; ring, norm_mul, norm_neg] at h
  simp only [transpose_apply] at hr
  nlinarith [norm_nonneg (P 1 0), hts.1]
