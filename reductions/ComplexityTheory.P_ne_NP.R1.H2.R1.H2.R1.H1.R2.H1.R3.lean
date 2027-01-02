import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R1.H1.R2.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R1.H1.R2.H1
-- Credit: @Zauberio

/-!
# Length-Doubling OWF → Equal-Length OWF (`R1.H2.R1.H2.R1.H1.R2.H1.R3`)

Reduces worst-case inversion hardness of equal-length one-way functions (`|f x| = |x|`) to
worst-case inversion hardness of length-doubling one-way functions (`|g u| = 2 * |u|`) via
half-input evaluation `f x := g (x.take (x.length / 2)) ++ x.drop (2 * (x.length / 2))`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R2_H1_R3

open ComplexityTheory

/-- Existence of a length-doubling (`|g u| = 2 * |u|`) polynomial-time worst-case one-way function. -/
def H1 : Prop :=
  ∃ g : List Bool → List Bool, IsPolyTime g ∧
    (∀ u : List Bool, (g u).length = 2 * u.length) ∧
    ∀ S : List Bool → List Bool, IsPolyTime S → ∃ u : List Bool, g (S (g u)) ≠ g u

/-- Polynomial-time closure of the equal-length wrapper `f` and half-prefix inverter `S'`. -/
def H2 : Prop :=
  (∀ g : List Bool → List Bool, IsPolyTime g →
    IsPolyTime (fun x : List Bool => g (x.take (x.length / 2)) ++ x.drop (2 * (x.length / 2)))) ∧
  (∀ S : List Bool → List Bool, IsPolyTime S →
    IsPolyTime (fun y : List Bool => (S y).take ((S y).length / 2)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R2.H1 := by
  rintro ⟨g, hg, hglen, hghard⟩ ⟨hWrapG, hHalfS⟩
  let f : List Bool → List Bool := fun x => g (x.take (x.length / 2)) ++ x.drop (2 * (x.length / 2))
  have hflen : ∀ x : List Bool, (f x).length = x.length := by
    intro x
    simp only [f, List.length_append, hglen, List.length_take, List.length_drop]
    omega
  refine ⟨f, hWrapG g hg, hflen, fun S hS => ?_⟩
  obtain ⟨u, huneq⟩ := hghard (fun y => (S y).take ((S y).length / 2)) (hHalfS S hS)
  refine ⟨u ++ u, fun heq => huneq ?_⟩
  have hfuu : f (u ++ u) = g u := by
    dsimp only [f]
    have hlen2 : (u ++ u).length = 2 * u.length := by simp; omega
    have hhalf : (u ++ u).length / 2 = u.length := by omega
    rw [hhalf, List.take_left, List.drop_eq_nil_of_le (by omega), List.append_nil]
  rw [hfuu] at heq
  have hSlen : (S (g u)).length = 2 * u.length := by
    have h1 := congrArg List.length heq
    rw [hflen, hglen] at h1; exact h1
  have hdrop : (S (g u)).drop (2 * ((S (g u)).length / 2)) = [] :=
    List.drop_eq_nil_of_le (by omega)
  dsimp only [f] at heq
  rw [hdrop, List.append_nil] at heq
  exact heq

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R1_H1_R2_H1_R3
