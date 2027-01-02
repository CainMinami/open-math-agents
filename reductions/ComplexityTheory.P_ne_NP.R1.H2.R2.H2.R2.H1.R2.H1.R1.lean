import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R2.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R2.H1
-- Credit: @Zauberio

/-!
# Search Monotone (Positive) NAE-3-SAT to Search Signed NAE-3-SAT

Reduces Search Signed NAE-3-SAT (`ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R2.H1`) to Search Monotone (Positive) NAE-3-SAT (`H1`: all
literals have positive sign `true`), via the linear-time clause embedding `c ↦ ((true, c.1),
(true, c.2.1), (true, c.2.2))` and polynomial-time composition closure (`H2`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R1

open ComplexityTheory

/-- Search Monotone (Positive) NAE-3-SAT is not solvable in polynomial time. -/
def H1 : Prop :=
  let okPos := fun (F : List (List Bool × List Bool × List Bool)) (w : List Bool) =>
    ∀ c ∈ F,
      c.1.length < w.length ∧ c.2.1.length < w.length ∧ c.2.2.length < w.length ∧
      let v1 := w[c.1.length]?.getD false
      let v2 := w[c.2.1.length]?.getD false
      let v3 := w[c.2.2.length]?.getD false
      (v1 || v2 || v3) = true ∧ (!v1 || !v2 || !v3) = true
  ¬ ∃ A : List (List Bool × List Bool × List Bool) → List Bool,
    IsPolyTime A ∧ ∀ F, (∃ w : List Bool, okPos F w) → okPos F (A F)

/-- Polynomial-time closure of composing a Search NAE-3-SAT solver with positive literal tagging. -/
def H2 : Prop :=
  ∀ A : List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)) → List Bool,
    IsPolyTime A →
    IsPolyTime (fun F : List (List Bool × List Bool × List Bool) =>
      A (F.map fun c => ((true, c.1), (true, c.2.1), (true, c.2.2))))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2.H1 := by
  intro hPos hComp ⟨A, hA, hSol⟩
  apply hPos
  let enc : List (List Bool × List Bool × List Bool) →
      List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)) :=
    List.map fun c => ((true, c.1), (true, c.2.1), (true, c.2.2))
  refine ⟨fun F => A (enc F), hComp A hA, fun F ⟨w, hw⟩ => ?_⟩
  have hEx : ∃ w' : List Bool, ∀ c ∈ enc F,
      c.1.2.length < w'.length ∧ c.2.1.2.length < w'.length ∧ c.2.2.2.length < w'.length ∧
      let v1 := w'[c.1.2.length]?.getD false == c.1.1
      let v2 := w'[c.2.1.2.length]?.getD false == c.2.1.1
      let v3 := w'[c.2.2.2.length]?.getD false == c.2.2.1
      (v1 || v2 || v3) = true ∧ (!v1 || !v2 || !v3) = true := by
    refine ⟨w, fun c hc => ?_⟩
    rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
    simpa [beq_true] using hw c0 hc0
  have hOut := hSol (enc F) hEx
  intro c hc
  have hmc := hOut ((true, c.1), (true, c.2.1), (true, c.2.2))
    (List.mem_map.mpr ⟨c, hc, rfl⟩)
  simpa [beq_true] using hmc

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R2_H1_R1
