import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R1.H1.R2.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R1.H1.R2.H1
-- Credit: @Zauberio

/-!
# 1-Bit-Expanding OWF → Equal-Length OWF (`R1.H2.R1.H2.R1.H1.R2.H1.R2`)

Reduces worst-case inversion hardness of equal-length one-way functions (`|f x| = |x|`) to
worst-case inversion hardness of `1`-bit-expanding one-way functions (`|g u| = |u| + 1`) via
dummy-bit input padding `f x := if x.isEmpty then [] else g x.tail`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R2_H1_R2

open ComplexityTheory

/-- Existence of a `1`-bit-expanding polynomial-time worst-case one-way function `g`. -/
def H1 : Prop :=
  ∃ g : List Bool → List Bool, IsPolyTime g ∧
    (∀ u : List Bool, (g u).length = u.length + 1) ∧
    ∀ S : List Bool → List Bool, IsPolyTime S → ∃ u : List Bool, g (S (g u)) ≠ g u

/-- Polynomial-time closure of dropping a dummy leading bit before `g` and taking `.tail` of inverter outputs. -/
def H2 : Prop :=
  (∀ g : List Bool → List Bool, IsPolyTime g →
    IsPolyTime (fun x : List Bool => if x.isEmpty then [] else g x.tail)) ∧
  (∀ S : List Bool → List Bool, IsPolyTime S → IsPolyTime (fun y : List Bool => (S y).tail))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R2.H1 := by
  rintro ⟨g, hg, hglen, hghard⟩ ⟨hWrapG, hTailS⟩
  let f : List Bool → List Bool := fun x => if x.isEmpty then [] else g x.tail
  refine ⟨f, hWrapG g hg, ?_, fun S hS => ?_⟩
  · intro x
    cases x with
    | nil => rfl
    | cons b t =>
      simp only [f, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.length_cons]
      exact hglen t
  · obtain ⟨u, huneq⟩ := hghard (fun y => (S y).tail) (hTailS S hS)
    refine ⟨false :: u, fun heq => huneq ?_⟩
    have hfx : f (false :: u) = g u := rfl
    rw [hfx] at heq
    cases hSval : S (g u) with
    | nil =>
      rw [hSval] at heq
      have hlen0 : (g u).length = 0 := by
        have h := congrArg List.length heq
        simpa [f] using h.symm
      have h1 := hglen u; omega
    | cons b t =>
      rw [hSval] at heq
      simpa [f] using heq

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R2_H1_R2
