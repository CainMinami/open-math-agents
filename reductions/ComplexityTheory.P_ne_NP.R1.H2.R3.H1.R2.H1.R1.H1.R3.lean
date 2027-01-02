import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1
-- Credit: @Zauberio

/-!
# Bit-Reversed OWP Hard-Core Predicate with Tightened Advantage (`1 / (4 * (n + 1))`)

Reduces `ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1` to the existence of a length-preserving injective OWP with separate polytime
computability and tightened hard-core advantage `< 1/2 + 1 / (4 * (n + 1))` (`H1`), witnessing
`(fun x => (f x).reverse, bit)` via polynomial-time bit-reversal closure (`H2`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R3

open ComplexityTheory Finset

/-- Length-preserving injective OWP with tightened hard-core advantage `< 1/2 + 1 / (4 * (n + 1))`. -/
def H1 : Prop :=
  ∃ (f : List Bool → List Bool) (bit : List Bool → Bool),
    IsPolyTime f ∧ IsPolyTime bit ∧ Function.Injective f ∧
    (∀ x, (f x).length = x.length) ∧
    ∀ P : List Bool × List Bool → Bool, IsPolyTime P → ∃ n : ℕ,
      ∀ r : List Bool, r.length ≤ n + 2 →
        ((univ.filter fun x : Fin n → Bool =>
          P (f (List.ofFn x), r) = bit (List.ofFn x)).card : ℚ) / 2 ^ n <
            1/2 + 1 / (4 * ((n : ℚ) + 1))

/-- Polynomial-time closure of reversing OWP outputs and predictor inputs. -/
def H2 : Prop :=
  (∀ (f : List Bool → List Bool) (bit : List Bool → Bool),
    IsPolyTime f → IsPolyTime bit → IsPolyTime (fun x => bit x :: (f x).reverse)) ∧
  (∀ P : List Bool × List Bool → Bool, IsPolyTime P →
    IsPolyTime (fun p : List Bool × List Bool => P (p.1.reverse, p.2)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1.H1 := by
  rintro ⟨f, bit, hf, hbit, hinj, hlen, hsec⟩ ⟨hCons, hRev⟩
  refine ⟨fun x => (f x).reverse, bit, hCons f bit hf hbit, List.reverse_injective.comp hinj,
    fun x => by simp [hlen], fun P hP => ?_⟩
  obtain ⟨n, hn⟩ := hsec (fun p => P (p.1.reverse, p.2)) (hRev P hP)
  refine ⟨n, fun r hr => ?_⟩
  have hlt := hn r hr
  dsimp only at hlt
  have hmono : (1 : ℚ) / (4 * ((n : ℚ) + 1)) ≤ 1 / (2 * ((n : ℚ) + 1)) := by
    have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R3
