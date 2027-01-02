import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R1.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R1.H1
-- Credit: @Zauberio

/-!
# Bit-Complemented Plain OWP with Quadratic Security Bound (`ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R1.H1`)

Reduces `ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R1.H1` to a plain non-uniform length-preserving injective OWP with quadratic inversion
bound `< 1 / (4 * (2 * m + 1)^2)` (`H1`), witnessing `fun x => (g x).map (!·)` via polytime closure (`H2`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R1

open ComplexityTheory Finset

/-- Plain non-uniform length-preserving injective OWP with quadratic security `1 / (4*(2*m+1)^2)`. -/
def H1 : Prop :=
  ∃ g : List Bool → List Bool,
    IsPolyTime g ∧ Function.Injective g ∧ (∀ x, (g x).length = x.length) ∧
    ∀ Inv : (List Bool × List Bool) × List Bool → List Bool, IsPolyTime Inv →
      ∃ m : ℕ, 0 < m ∧ ∀ r v : List Bool,
        r.length ≤ 2 * m + 2 →
        v.length = (Nat.log 2 (8 * m * (2 * m + 1) ^ 2 + 1) + 1) * m →
        ((univ.filter fun x : Fin m → Bool =>
          Inv ((g (List.ofFn x), r), v) = List.ofFn x).card : ℚ) / 2 ^ m <
            1 / (4 * (2 * (m : ℚ) + 1) ^ 2)

/-- Polynomial-time closure of bit-complementing OWP outputs and inverter inputs. -/
def H2 : Prop :=
  (∀ g : List Bool → List Bool, IsPolyTime g → IsPolyTime (fun x => (g x).map (!·))) ∧
  (∀ Inv : (List Bool × List Bool) × List Bool → List Bool, IsPolyTime Inv →
    IsPolyTime (fun p : (List Bool × List Bool) × List Bool => Inv ((p.1.1.map (!·), p.1.2), p.2)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1.H1 := by
  rintro ⟨g, hg, hinj, hlen, hsec⟩ ⟨hMapG, hMapI⟩
  have hNotInj : Function.Injective (List.map (!·) : List Bool → List Bool) :=
    List.map_injective_iff.mpr Bool.not_injective
  refine ⟨fun x => (g x).map (!·), hMapG g hg, hNotInj.comp hinj, fun x => by simp [hlen], fun Inv hInv => ?_⟩
  obtain ⟨m, hm, hbound⟩ := hsec (fun p => Inv ((p.1.1.map (!·), p.1.2), p.2)) (hMapI Inv hInv)
  refine ⟨m, hm, fun r v hr hv => ?_⟩
  have hlt := hbound r v hr hv
  dsimp only at hlt
  have hmono : (1 : ℚ) / (4 * (2 * (m : ℚ) + 1) ^ 2) ≤ 1 / (4 * (2 * (m : ℚ) + 1)) := by
    have hpos : (0 : ℚ) < 2 * (m : ℚ) + 1 := by positivity
    have hle : 4 * (2 * (m : ℚ) + 1) ≤ 4 * (2 * (m : ℚ) + 1) ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) hle
  exact lt_of_lt_of_le hlt hmono

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R1
