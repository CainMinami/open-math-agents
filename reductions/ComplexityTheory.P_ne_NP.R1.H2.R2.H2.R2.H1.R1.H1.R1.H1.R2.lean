import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1
-- Credit: @Zauberio

/-!
# Search Vertex-0-Normalized 3-Uniform Hypergraph 2-Colorability

Reduces Search 3-Uniform Hypergraph 2-Colorability (`ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1`) to its symmetry-broken variant
requiring `a.headD false = false` (`H1`), via bitwise color-flip invariance and polynomial-time
normalization closure (`H2`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R2

open ComplexityTheory

/-- Search Vertex-0-Normalized 3-Uniform Hypergraph 2-Colorability (`a.headD false = false`). -/
def H1 : Prop :=
  let validHyp0 := fun (n : ℕ) (E : List (ℕ × ℕ × ℕ)) (a : List Bool) =>
    a.headD false = false ∧ a.length = n ∧
    ∀ e ∈ E, e.1 < n → e.2.1 < n → e.2.2 < n →
      ¬ (a[e.1]?.getD false = a[e.2.1]?.getD false ∧
         a[e.2.1]?.getD false = a[e.2.2]?.getD false)
  ¬ ∃ A : List Bool × List (ℕ × ℕ × ℕ) → List Bool, IsPolyTime A ∧
    ∀ p : List Bool × List (ℕ × ℕ × ℕ),
      (∃ a : List Bool, validHyp0 p.1.length p.2 a) → validHyp0 p.1.length p.2 (A p)

/-- Polynomial-time closure of conditional bit-complement normalization for hypergraph 2-colorings. -/
def H2 : Prop :=
  ∀ A : List Bool × List (ℕ × ℕ × ℕ) → List Bool, IsPolyTime A →
    IsPolyTime (fun p => if (A p).headD false then (A p).map (!·) else A p)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1.H1 := by
  intro hNorm0 hComp ⟨A, hA, hSol⟩
  apply hNorm0
  refine ⟨fun p => if (A p).headD false then (A p).map (!·) else A p, hComp A hA, ?_⟩
  intro p ⟨a, _, ha⟩
  obtain ⟨hlen, hedge⟩ := hSol p ⟨a, ha⟩
  by_cases hh : (A p).headD false = true
  · simp only [hh, ↓reduceIte]
    refine ⟨?_, by simpa using hlen, ?_⟩
    · cases hAp : A p with
      | nil => simp [hAp] at hh
      | cons b tl => simp [hAp] at hh; subst hh; rfl
    · intro e he h1 h2 h3
      have hget : ∀ k < (A p).length, ((A p).map (!·))[k]?.getD false = !((A p)[k]?.getD false) := by
        intro k hk
        simp [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by simpa using hk : k < ((A p).map (!·)).length)]
      rw [hget _ (by omega), hget _ (by omega), hget _ (by omega)]
      intro ⟨he1, he2⟩
      exact hedge e he h1 h2 h3 ⟨Bool.not_inj he1, Bool.not_inj he2⟩
  · simp only [hh, ↓reduceIte]
    exact ⟨Bool.eq_false_iff.mpr hh, hlen, hedge⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R2
