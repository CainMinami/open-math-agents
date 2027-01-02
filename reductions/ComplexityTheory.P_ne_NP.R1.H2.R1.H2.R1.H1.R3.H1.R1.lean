import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R1.H1.R3.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R1.H1.R3.H1
-- Credit: @Zauberio

/-!
# 2-Bit-Compressing Second-Preimage → General Compressing Second-Preimage (`R1.H2.R1.H2.R1.H1.R3.H1.R1`)

Reduces worst-case second-preimage search for length-decreasing functions (`|h x| < |x|`) to
`2`-bit-compressing hash functions (`|h x| = |x| - 2` for `2 ≤ |x|`) by clamping inputs of
length `< 2` to `[]`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R3_H1_R1

open ComplexityTheory

/-- Existence of a `2`-bit-compressing (`|h x| = |x| - 2` for `2 ≤ |x|`) polynomial-time hash
function hard for worst-case second-preimage search. -/
def H1 : Prop :=
  ∃ h : List Bool → List Bool, IsPolyTime h ∧
    (∀ x : List Bool, 2 ≤ x.length → (h x).length = x.length - 2) ∧
    ∀ S : List Bool → List Bool, IsPolyTime S →
      ∃ y : List Bool, 2 ≤ y.length ∧
        (∃ w : List Bool, w.length = y.length ∧ w ≠ y ∧ h w = h y) ∧
        ¬ ((S y).length = y.length ∧ S y ≠ y ∧ h (S y) = h y)

/-- Polynomial-time closure of clamping inputs of length `< 2` to `[]`. -/
def H2 : Prop :=
  ∀ h : List Bool → List Bool, IsPolyTime h →
    IsPolyTime (fun x : List Bool => if x.length < 2 then [] else h x)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R3.H1 := by
  rintro ⟨h, hh, hhlen, hhhard⟩ hClamp
  let h' : List Bool → List Bool := fun x => if x.length < 2 then [] else h x
  refine ⟨h', hClamp h hh, ?_, fun S hS => ?_⟩
  · intro x hx1
    dsimp only [h']
    by_cases h2 : x.length < 2
    · rw [if_pos h2]; simp; omega
    · rw [if_neg h2, hhlen x (by omega)]; omega
  · obtain ⟨y, hy2, ⟨w, hwlen, hwne, hweq⟩, hnot⟩ := hhhard S hS
    refine ⟨y, ⟨w, hwlen, hwne, ?_⟩, fun ⟨hSlen, hSne, hSeq⟩ => hnot ⟨hSlen, hSne, ?_⟩⟩
    · dsimp only [h']; rw [if_neg (by omega), if_neg (by omega)]; exact hweq
    · dsimp only [h'] at hSeq; rw [if_neg (by omega), if_neg (by omega)] at hSeq; exact hSeq

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R3_H1_R1
