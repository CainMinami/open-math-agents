import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R1.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R1.H1
-- Credit: @Zauberio

/-!
# Bit-Reversed Plain OWP with Tightened Security Bound (`1 / (8 * (2 * m + 1))`)

Reduces `ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R1.H1` to a plain non-uniform length-preserving injective OWP with tightened inversion
bound `< 1 / (8 * (2 * m + 1))` (`H1`), witnessing `fun x => (g x).reverse` via polytime closure (`H2`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R2

open ComplexityTheory Finset

/-- Plain non-uniform length-preserving injective OWP with tightened security `1 / (8*(2*m+1))`. -/
def H1 : Prop :=
  ∃ g : List Bool → List Bool,
    IsPolyTime g ∧ Function.Injective g ∧ (∀ x, (g x).length = x.length) ∧
    ∀ Inv : (List Bool × List Bool) × List Bool → List Bool, IsPolyTime Inv →
      ∃ m : ℕ, 0 < m ∧ ∀ r v : List Bool,
        r.length ≤ 2 * m + 2 →
        v.length = (Nat.log 2 (8 * m * (2 * m + 1) ^ 2 + 1) + 1) * m →
        ((univ.filter fun x : Fin m → Bool =>
          Inv ((g (List.ofFn x), r), v) = List.ofFn x).card : ℚ) / 2 ^ m <
            1 / (8 * (2 * (m : ℚ) + 1))

/-- Polynomial-time closure of bit-reversing OWP outputs and inverter inputs. -/
def H2 : Prop :=
  (∀ g : List Bool → List Bool, IsPolyTime g → IsPolyTime (fun x => (g x).reverse)) ∧
  (∀ Inv : (List Bool × List Bool) × List Bool → List Bool, IsPolyTime Inv →
    IsPolyTime (fun p : (List Bool × List Bool) × List Bool => Inv ((p.1.1.reverse, p.1.2), p.2)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1.H1 := by
  rintro ⟨g, hg, hinj, hlen, hsec⟩ ⟨hRevG, hRevI⟩
  refine ⟨fun x => (g x).reverse, hRevG g hg, List.reverse_injective.comp hinj,
    fun x => by simp [hlen], fun Inv hInv => ?_⟩
  obtain ⟨m, hm, hbound⟩ := hsec (fun p => Inv ((p.1.1.reverse, p.1.2), p.2)) (hRevI Inv hInv)
  refine ⟨m, hm, fun r v hr hv => ?_⟩
  have hlt := hbound r v hr hv
  dsimp only at hlt
  have hmono : (1 : ℚ) / (8 * (2 * (m : ℚ) + 1)) ≤ 1 / (4 * (2 * (m : ℚ) + 1)) := by
    have hpos : (0 : ℚ) < 2 * (m : ℚ) + 1 := by positivity
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact lt_of_lt_of_le hlt hmono

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R2
