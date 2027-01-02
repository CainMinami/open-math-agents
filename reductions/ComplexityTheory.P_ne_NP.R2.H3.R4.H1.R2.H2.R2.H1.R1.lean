import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R2.H1.R1 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R2.H1
-- Credit: @Zauberio

/-!
# Bitwise-Complement Grounding Reduction: All-Ones → All-Zeros OWF Range Membership (`R2.H3.R4.H1.R2.H2.R2.H1.R1`)

Reduces padded range-membership hardness of an all-zeros-grounded OWF (`f (0^n) = 0^n`) to
padded range-membership hardness of an all-ones-grounded OWF (`g (1^n) = 1^n`) via conjugation
`f w := (g (w.map (!·))).map (!·)`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R2_H1_R1

open ComplexityTheory

/-- Padded range-membership hardness for an all-ones-grounded equal-length OWF `g (1^n) = 1^n`. -/
def H1 : Prop :=
  ∃ g : List Bool → List Bool, IsPolyTime g ∧
    (∀ w, (g w).length = w.length) ∧
    (∀ n, g (List.replicate n true) = List.replicate n true) ∧
    ¬ ∃ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test ∧
      ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 3 * x.length ≤ t ^ 4 →
        (test ((List.replicate t false, List.replicate (2 ^ t) false), x) = true ↔
          ∃ w : List Bool, w.length = x.length ∧ g w = x)

/-- Polynomial-time closure of bitwise complement conjugation on `g` and `test`. -/
def H2 : Prop :=
  (∀ g : List Bool → List Bool, IsPolyTime g →
    IsPolyTime (fun w : List Bool => (g (w.map (!·))).map (!·))) ∧
  (∀ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test →
    IsPolyTime (fun p : (List Bool × List Bool) × List Bool => test (p.1, p.2.map (!·))))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R2.H1 := by
  rintro ⟨g, hg, hglen, hg1, hghard⟩ ⟨hConjG, hConjT⟩
  let f : List Bool → List Bool := fun w => (g (w.map (!·))).map (!·)
  have hinv : ∀ l : List Bool, (l.map (!·)).map (!·) = l := by
    intro l; induction l with | nil => rfl | cons b t ih => cases b <;> simp [ih]
  refine ⟨f, hConjG g hg, ?_, ?_, ?_⟩
  · intro w; simp [f, hglen]
  · intro n
    have hrep : (List.replicate n false).map (!·) = List.replicate n true := by
      simp [List.map_replicate]
    dsimp only [f]
    rw [hrep, hg1 n]
    simp [List.map_replicate]
  · rintro ⟨test, htest, hspec⟩
    apply hghard
    refine ⟨fun p => test (p.1, p.2.map (!·)), hConjT test htest, fun t ht x hx => ?_⟩
    have hlen : (x.map (!·)).length = x.length := List.length_map _
    rw [hspec t ht (x.map (!·)) (by omega)]
    constructor
    · rintro ⟨w, hwlen, hfw⟩
      refine ⟨w.map (!·), by simp [hwlen], ?_⟩
      have h1 := congrArg (List.map (!·)) hfw
      simpa only [f, hinv] using h1
    · rintro ⟨w, hwlen, hgw⟩
      refine ⟨w.map (!·), by simp [hwlen], ?_⟩
      dsimp only [f]
      rw [hinv, hgw]

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R2_H1_R1
