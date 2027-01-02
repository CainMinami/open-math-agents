import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R3.H4: hypothesis H4 of reduction ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R3
-- Credit: @Zauberio

/-!
# Semantic Equivalence: Symmetrized Dense 3-SAT ↔ Dense NAE-3-SAT (`R2.H3.R3.H1.R3.H4`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R3.H4`:
if `sym[i, j, l] = mask[i, j, l] || mask[neg i, neg j, neg l]` for all `i, j, l : Fin (2 * k)`,
then a truth assignment `w : ℕ → Bool` satisfies 3-SAT on `sym` iff it satisfies NAE-3-SAT on `mask`.
-/

namespace OMA.Proof_R2_H3_R3_H1_R3_H4

private def negLit (x : ℕ) : ℕ :=
  if x % 2 = 0 then x + 1 else x - 1

private lemma negLit_lt {k x : ℕ} (hx : x < 2 * k) : negLit x < 2 * k := by
  unfold negLit
  split_ifs <;> omega

private lemma negLit_invol (x : ℕ) : negLit (negLit x) = x := by
  unfold negLit
  split_ifs <;> omega

private lemma evalLit_negLit (w : ℕ → Bool) (x : ℕ) :
    (w (negLit x / 2) ^^ decide (negLit x % 2 = 1)) =
      !(w (x / 2) ^^ decide (x % 2 = 1)) := by
  have hdiv : negLit x / 2 = x / 2 := by
    unfold negLit
    split_ifs <;> omega
  rw [hdiv]
  have hmod : decide (negLit x % 2 = 1) = !(decide (x % 2 = 1)) := by
    unfold negLit
    split_ifs with h
    · have h1 : (x + 1) % 2 = 1 := by omega
      have h2 : x % 2 ≠ 1 := by omega
      simp [h1, h2]
    · have h1 : (x - 1) % 2 ≠ 1 := by omega
      have h2 : x % 2 = 1 := by omega
      simp [h1, h2]
  rw [hmod]
  cases w (x / 2) <;> cases decide (x % 2 = 1) <;> decide

theorem h4_main : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R3.H4 := by
  intro k mask sym hsym
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    intro i j l hmask
    constructor
    · apply hw i j l
      have h := hsym i j l
      dsimp only at h
      rw [h, hmask]
      rfl
    · let i' : Fin (2 * k) := ⟨negLit i.val, negLit_lt i.isLt⟩
      let j' : Fin (2 * k) := ⟨negLit j.val, negLit_lt j.isLt⟩
      let l' : Fin (2 * k) := ⟨negLit l.val, negLit_lt l.isLt⟩
      have hsym' := hsym i' j' l'
      dsimp only [i', j', l'] at hsym'
      have hneg_i : (if negLit i.val % 2 = 0 then negLit i.val + 1 else negLit i.val - 1) = i.val :=
        negLit_invol i.val
      have hneg_j : (if negLit j.val % 2 = 0 then negLit j.val + 1 else negLit j.val - 1) = j.val :=
        negLit_invol j.val
      have hneg_l : (if negLit l.val % 2 = 0 then negLit l.val + 1 else negLit l.val - 1) = l.val :=
        negLit_invol l.val
      rw [hneg_i, hneg_j, hneg_l, hmask, Bool.or_true] at hsym'
      have hclause := hw i' j' l' hsym'
      dsimp only [i', j', l'] at hclause
      rw [evalLit_negLit, evalLit_negLit, evalLit_negLit] at hclause
      exact hclause
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    intro i j l hsym_ij
    have h := hsym i j l
    dsimp only at h
    rw [h] at hsym_ij
    cases h1 : (mask[(i.val * (2 * k) + j.val) * (2 * k) + l.val]?).getD false
    · rw [h1, Bool.false_or] at hsym_ij
      let i' : Fin (2 * k) := ⟨negLit i.val, negLit_lt i.isLt⟩
      let j' : Fin (2 * k) := ⟨negLit j.val, negLit_lt j.isLt⟩
      let l' : Fin (2 * k) := ⟨negLit l.val, negLit_lt l.isLt⟩
      have h2 := (hw i' j' l' hsym_ij).2
      dsimp only [i', j', l'] at h2
      rw [evalLit_negLit, evalLit_negLit, evalLit_negLit,
          Bool.not_not, Bool.not_not, Bool.not_not] at h2
      exact h2
    · exact (hw i j l h1).1

end OMA.Proof_R2_H3_R3_H1_R3_H4

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R3.H4 :=
  OMA.Proof_R2_H3_R3_H1_R3_H4.h4_main
