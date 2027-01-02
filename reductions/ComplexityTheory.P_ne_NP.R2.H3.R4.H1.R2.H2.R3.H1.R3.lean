import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R3.H1.R3 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R3.H1
-- Credit: @Zauberio

/-!
# Bit-Reversal Symmetry Reduction for Grounded NP Relations (`R2.H3.R4.H1.R2.H2.R3.H1.R3`)

Reduces padded decision hardness of an all-ones-grounded NP relation to bit-reversed witness
verification `R (x, w) := Q (x.reverse, w.reverse)` with reversed decider `test (pad, x.reverse)`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R3_H1_R3

open ComplexityTheory

/-- Padded NP decision hardness for an all-ones-grounded relation with reversed-order verification. -/
def H1 : Prop :=
  ∃ Q : List Bool × List Bool → Bool, IsPolyTime Q ∧
    (∀ n, Q (List.replicate n true, List.replicate n true) = true) ∧
    ¬ ∃ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test ∧
      ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 3 * x.length ≤ t ^ 4 →
        (test ((List.replicate t false, List.replicate (2 ^ t) false), x.reverse) = true ↔
          ∃ w : List Bool, w.length = x.length ∧ Q (x, w) = true)

/-- Polynomial-time closure of reversing instance and witness inputs to `Q`. -/
def H2 : Prop :=
  ∀ Q : List Bool × List Bool → Bool, IsPolyTime Q →
    IsPolyTime (fun p : List Bool × List Bool => Q (p.1.reverse, p.2.reverse))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R3.H1 := by
  rintro ⟨Q, hQ, hQ1, hQhard⟩ hRevQ
  let R : List Bool × List Bool → Bool := fun p => Q (p.1.reverse, p.2.reverse)
  refine ⟨R, hRevQ Q hQ, ?_, ?_⟩
  · intro n; simp [R, List.reverse_replicate, hQ1]
  · rintro ⟨test, htest, hspec⟩
    apply hQhard
    refine ⟨test, htest, fun t ht x hx => ?_⟩
    have hlen : x.reverse.length = x.length := List.length_reverse
    rw [hspec t ht x.reverse (by omega)]
    constructor
    · rintro ⟨w, hwlen, hRw⟩
      refine ⟨w.reverse, by simp [hwlen], ?_⟩
      simpa only [R, List.reverse_reverse] using hRw
    · rintro ⟨w, hwlen, hQw⟩
      refine ⟨w.reverse, by simp [hwlen], ?_⟩
      simpa only [R, List.reverse_reverse] using hQw

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R3_H1_R3
