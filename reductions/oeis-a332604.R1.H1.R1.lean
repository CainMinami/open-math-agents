import OMAReductions.R_oeis_a332604_R1
import Mathlib

/-!
Only five deletions of the forbidden factor leave a squarefree word.
At the end of a word, appending the last letter also requires a long
square blocking the first choice.
-/

open OMA.S_oeis_a332604
namespace OMA.R_oeis_a332604_R1_H1_R1

def H1 : Prop :=
  let F : List ℕ := [3,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2]
  ∀ n w, run n = some w → ∀ v, step w = some v →
    (∀ i, (w.drop i).take 21 ≠ F) → ∀ i, (v.drop i).take 21 = F →
    (∃ x : List ℕ, w = x ++ F.take 20 ∧ SqFree (w ++ [2]) ∧
      ∃ z t : List ℕ, 21 ≤ t.length ∧ w ++ [1] = z ++ t ++ t) ∨
    ∃ x y : List ℕ, ∃ j ∈ ([0,4,6,13,20] : List ℕ), (j < 20 ∨ y ≠ []) ∧
      w = x ++ F.eraseIdx j ++ y ∧ v = x ++ F ++ y

def H2 : Prop :=
  let T : List ℕ := [3,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3]
  ∀ n x, run n = some (x ++ T) → SqFree (x ++ T ++ [2]) →
    ∀ z t : List ℕ, 21 ≤ t.length → x ++ T ++ [1] ≠ z ++ t ++ t

def H3 : Prop :=
  let F : List ℕ := [3,2,1,3,1,2,3,1,3,2,1,2,3,1,2,1,3,1,2,3,2]
  ∀ n x y, ∀ j ∈ ([0,4,6,13,20] : List ℕ), (j < 20 ∨ y ≠ []) →
    run n = some (x ++ F.eraseIdx j ++ y) →
    step (x ++ F.eraseIdx j ++ y) ≠ some (x ++ F ++ y)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a332604_R1.H1 := by
  intro h₁ h₂ h₃ n
  induction n with
  | zero =>
    intro w hw i he
    simp [run] at hw
    subst w
    have hl := congrArg List.length he
    simp only [List.length_take, List.length_drop] at hl
    change min 21 (1-i) = 21 at hl
    omega
  | succ n ih =>
    intro v hv i he
    rw [run] at hv
    cases hw : run n with
    | none => simp [hw] at hv
    | some w =>
      rw [hw] at hv
      change step w = some v at hv
      rcases h₁ n w hw v hv (ih w hw) i he with
        ⟨x, rfl, hf, z, t, ht, hsq⟩ | ⟨x, y, j, hj, hinter, rfl, rfl⟩
      · exact h₂ n x hw hf z t ht hsq
      · exact h₃ n x y j hj hinter hw hv

end OMA.R_oeis_a332604_R1_H1_R1
