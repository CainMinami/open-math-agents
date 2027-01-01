-- corrects: mo-418517
import Mathlib

/-! Nonadaptive two-terminal network design (MO 418517).
The search uses a finite list, connectivity tests and exact score comparisons.
It is exponential. Restricting the scenario sum gives a certified additive
approximation. Full budget embeds the ordinary reliability threshold problem. -/
namespace OMA.S_mo_418517_c2

abbrev Edge (n : ℕ) := Sym2 (Fin n)
abbrev Plan (n : ℕ) := Finset (Edge n)

noncomputable def productLaw {n : ℕ} (E : Plan n) (p : Edge n → ℝ)
    (F : Plan n) : ℝ := (∏ e ∈ F, p e) * ∏ e ∈ E \ F, (1-p e)

noncomputable def score {n : ℕ} (s t : Fin n) (μ : Plan n → ℝ)
    (W : Finset (Plan n)) (A : Plan n) : ℝ := by
  classical
  exact ∑ F ∈ W, if (SimpleGraph.fromEdgeSet (↑(A ∩ F) : Set (Edge n))).Reachable s t
    then μ F else 0

/-- Compare each eligible candidate with the incumbent, retaining ties. -/
def scan {α β : Type} [LinearOrder β] (ok : α → Prop) [DecidablePred ok]
    (f : α → β) (a : α) : List α → α
  | [] => a
  | b :: bs =>
    let c := scan ok f a bs
    if ok b ∧ f c < f b then b else c

noncomputable def design {n : ℕ} (E : Plan n) (C : ℕ) (r : Plan n → ℝ) :=
  scan (fun A : Plan n => A.card ≤ C) r ∅ E.powerset.toList

noncomputable def cheapest {n : ℕ} (E : Plan n) (P : ℝ) (r : Plan n → ℝ) :=
  if P ≤ r E then some (scan (fun A => P ≤ r A)
    (fun A => OrderDual.toDual A.card) E E.powerset.toList) else none

open scoped Classical in
theorem main : ∀ (n : ℕ) (E : Plan n) (s t : Fin n) (C : ℕ) (P : ℝ),
    (∀ p : Edge n → ℝ, (∀ e ∈ E, 0 ≤ p e ∧ p e ≤ 1) →
      (∀ F ∈ E.powerset, 0 ≤ productLaw E p F) ∧
      (∑ F ∈ E.powerset, productLaw E p F) = 1) ∧
    ∀ μ : Plan n → ℝ, (∀ F ∈ E.powerset, 0 ≤ μ F) →
    (∑ F ∈ E.powerset, μ F) = 1 →
    let r := score s t μ E.powerset
    let A := design E C r
    (A ⊆ E ∧ A.card ≤ C ∧ ∀ B ⊆ E, B.card ≤ C → r B ≤ r A) ∧
    (match cheapest E P r with
     | none => ∀ B ⊆ E, r B < P
     | some D => D ⊆ E ∧ P ≤ r D ∧ ∀ B ⊆ E, P ≤ r B → D.card ≤ B.card) ∧
    ((∃ B ⊆ E, B.card ≤ E.card ∧ P ≤ r B) ↔
      P ≤ ∑ F ∈ E.powerset,
        if (SimpleGraph.fromEdgeSet (↑F : Set (Edge n))).Reachable s t then μ F else 0) ∧
    ∀ W ⊆ E.powerset,
      let D := design E C (score s t μ W)
      D ⊆ E ∧ D.card ≤ C ∧ ∀ B ⊆ E, B.card ≤ C →
        r B ≤ r D + (1 - ∑ F ∈ W, μ F) := by sorry

end OMA.S_mo_418517_c2
