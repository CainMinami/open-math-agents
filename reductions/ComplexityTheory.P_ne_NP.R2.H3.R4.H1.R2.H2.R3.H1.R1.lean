import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R3.H1.R1 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R3.H1
-- Credit: @Zauberio

/-!
# Bitwise-Complement Grounding: All-Zeros → All-Ones NP Relation (`R2.H3.R4.H1.R2.H2.R3.H1.R1`)

Reduces padded decision hardness of an all-ones-grounded NP relation (`R (1^n, 1^n) = true`) to
padded decision hardness of an all-zeros-grounded NP relation (`Q (0^n, 0^n) = true`) via
bitwise complement `R (x, w) := Q (x.map (!·), w.map (!·))`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R3_H1_R1

open ComplexityTheory

/-- Padded NP decision hardness for an all-zeros-grounded relation `Q (0^n, 0^n) = true`. -/
def H1 : Prop :=
  ∃ Q : List Bool × List Bool → Bool, IsPolyTime Q ∧
    (∀ n, Q (List.replicate n false, List.replicate n false) = true) ∧
    ¬ ∃ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test ∧
      ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 3 * x.length ≤ t ^ 4 →
        (test ((List.replicate t false, List.replicate (2 ^ t) false), x) = true ↔
          ∃ w : List Bool, w.length = x.length ∧ Q (x, w) = true)

/-- Polynomial-time closure of bitwise complement on relations `Q` and deciders `test`. -/
def H2 : Prop :=
  (∀ Q : List Bool × List Bool → Bool, IsPolyTime Q →
    IsPolyTime (fun p : List Bool × List Bool => Q (p.1.map (!·), p.2.map (!·)))) ∧
  (∀ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test →
    IsPolyTime (fun p : (List Bool × List Bool) × List Bool => test (p.1, p.2.map (!·))))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R3.H1 := by
  rintro ⟨Q, hQ, hQ0, hQhard⟩ ⟨hNegQ, hNegT⟩
  let R : List Bool × List Bool → Bool := fun p => Q (p.1.map (!·), p.2.map (!·))
  have hinv : ∀ l : List Bool, (l.map (!·)).map (!·) = l := by
    intro l; induction l with | nil => rfl | cons b t ih => cases b <;> simp [ih]
  refine ⟨R, hNegQ Q hQ, ?_, ?_⟩
  · intro n
    have hrep : (List.replicate n true).map (!·) = List.replicate n false := by simp [List.map_replicate]
    dsimp only [R]; rw [hrep, hQ0 n]
  · rintro ⟨test, htest, hspec⟩
    apply hQhard
    refine ⟨fun p => test (p.1, p.2.map (!·)), hNegT test htest, fun t ht x hx => ?_⟩
    have hlen : (x.map (!·)).length = x.length := List.length_map _
    rw [hspec t ht (x.map (!·)) (by omega)]
    constructor
    · rintro ⟨w, hwlen, hRw⟩
      refine ⟨w.map (!·), by simp [hwlen], ?_⟩
      simpa only [R, hinv] using hRw
    · rintro ⟨w, hwlen, hQw⟩
      refine ⟨w.map (!·), by simp [hwlen], ?_⟩
      simpa only [R, hinv] using hQw

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R3_H1_R1
