import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R1.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R1.H1
-- Credit: @Zauberio

/-!
# Worst-Case One-Way Function Inversion → Equal-Length NP Search Hardness (`R1.H2.R1.H2.R1.H1.R2`)

Reduces `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1.H1` (existence of a polynomial-time
equal-length search relation `R` with no polynomial-time selector) to the existence of a
length-preserving polynomial-time function `f : List Bool → List Bool` that is worst-case
hard to invert (`∀ S, IsPolyTime S → ∃ x, f (S (f x)) ≠ f x`).

Taking `R (y, w) := decide (f w = y)` immediately gives an equal-length search relation whose
solvers are precisely worst-case inverters for `f`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R2

open ComplexityTheory

/-- Hard core: existence of a length-preserving polynomial-time function `f` that no single
polynomial-time algorithm can invert on every image `f x`. -/
def H1 : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧ (∀ x : List Bool, (f x).length = x.length) ∧
    ∀ S : List Bool → List Bool, IsPolyTime S → ∃ x : List Bool, f (S (f x)) ≠ f x

/-- Polynomial-time closure of graph-equality verification `(y, w) ↦ decide (f w = y)`. -/
def H2 : Prop :=
  ∀ f : List Bool → List Bool, IsPolyTime f →
    IsPolyTime (fun p : List Bool × List Bool => decide (f p.2 = p.1))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨f, hf, hflen, hhard⟩ hVer
  refine ⟨fun p => decide (f p.2 = p.1), hVer f hf, ?_⟩
  intro S hS
  obtain ⟨x, hx⟩ := hhard S hS
  refine ⟨f x, ⟨x, (hflen x).symm, by simp⟩, ?_⟩
  rintro ⟨_, hok⟩
  exact hx (of_decide_eq_true hok)

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R2
