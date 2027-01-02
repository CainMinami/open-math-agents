import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R3.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R3.H1
-- Credit: @Zauberio

/-!
# Search Positive 2-in-3-SAT to Search Positive 1-in-3-SAT

Reduces Search Positive 1-in-3-SAT (`ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R3.H1`) to Search Positive 2-in-3-SAT (`H1`: every triple
must have exactly two `true` bits and one `false` bit), via bitwise assignment complementation
`a ↦ a.map (!·)` and polynomial-time output-complementation closure (`H2`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3_H1_R1

open ComplexityTheory

/-- Search Positive 2-in-3-SAT is not solvable in polynomial time. -/
def H1 : Prop :=
  let ok2 := fun (F : List (List Bool × List Bool × List Bool)) (a : List Bool) =>
    ∀ c ∈ F,
      c.1.length < a.length ∧ c.2.1.length < a.length ∧ c.2.2.length < a.length ∧
      let b1 := a[c.1.length]?.getD false
      let b2 := a[c.2.1.length]?.getD false
      let b3 := a[c.2.2.length]?.getD false
      (b1 = false ∧ b2 = true ∧ b3 = true) ∨
      (b1 = true ∧ b2 = false ∧ b3 = true) ∨
      (b1 = true ∧ b2 = true ∧ b3 = false)
  ¬ ∃ A : List (List Bool × List Bool × List Bool) → List Bool,
    IsPolyTime A ∧ ∀ F, (∃ a : List Bool, ok2 F a) → ok2 F (A F)

/-- Polynomial-time closure of complementing the output bitstring of a Positive 1-in-3-SAT solver. -/
def H2 : Prop :=
  ∀ A : List (List Bool × List Bool × List Bool) → List Bool,
    IsPolyTime A →
    IsPolyTime (fun F => (A F).map (!·))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3.H1 := by
  intro h2in3 hComp ⟨A, hA, hSol⟩
  apply h2in3
  refine ⟨fun F => (A F).map (!·), hComp A hA, fun F ⟨a, ha⟩ => ?_⟩
  have hget : ∀ (w : List Bool) (k : ℕ), k < w.length →
      (w.map (!·))[k]?.getD false = !(w[k]?.getD false) := by
    intro w k hk
    simp [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by simpa using hk : k < (w.map (!·)).length)]
  have hEx : ∃ a' : List Bool, ∀ c ∈ F,
      c.1.length < a'.length ∧ c.2.1.length < a'.length ∧ c.2.2.length < a'.length ∧
      let b1 := a'[c.1.length]?.getD false
      let b2 := a'[c.2.1.length]?.getD false
      let b3 := a'[c.2.2.length]?.getD false
      (b1 = true ∧ b2 = false ∧ b3 = false) ∨
      (b1 = false ∧ b2 = true ∧ b3 = false) ∨
      (b1 = false ∧ b2 = false ∧ b3 = true) := by
    refine ⟨a.map (!·), fun c hc => ?_⟩
    obtain ⟨h1, h2, h3, hsat⟩ := ha c hc
    refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, ?_⟩
    dsimp only
    rw [hget a _ h1, hget a _ h2, hget a _ h3]
    rcases hsat with ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ <;>
      simp [hb1, hb2, hb3]
  have hOut := hSol F hEx
  intro c hc
  obtain ⟨h1, h2, h3, hsat⟩ := hOut c hc
  refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, ?_⟩
  dsimp only
  rw [hget (A F) _ h1, hget (A F) _ h2, hget (A F) _ h3]
  rcases hsat with ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ <;>
    simp [hb1, hb2, hb3]

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R3_H1_R1
