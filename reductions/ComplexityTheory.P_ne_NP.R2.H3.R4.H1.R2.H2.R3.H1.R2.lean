import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R3.H1.R2 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R3.H1
-- Credit: @Zauberio

/-!
# Prefix-Tagged Tighter-Slack Grounded NP Relation (`R2.H3.R4.H1.R2.H2.R3.H1.R2`)

Reduces padded decision hardness of an all-ones-grounded NP relation at slack `3 * |x| ≤ t^4` to
tighter slack `6 * |x| ≤ t^4` (`H1`) via leading-bit tagging
`R (x, w) := if x.isEmpty then true else (x.headD true == w.headD true) && Q (x.tail, w.tail)`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R3_H1_R2

open ComplexityTheory

/-- Padded NP decision hardness for an all-ones-grounded relation at slack `6 * |x| ≤ t^4`. -/
def H1 : Prop :=
  ∃ Q : List Bool × List Bool → Bool, IsPolyTime Q ∧
    (∀ n, Q (List.replicate n true, List.replicate n true) = true) ∧
    ¬ ∃ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test ∧
      ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 6 * x.length ≤ t ^ 4 →
        (test ((List.replicate t false, List.replicate (2 ^ t) false), x) = true ↔
          ∃ w : List Bool, w.length = x.length ∧ Q (x, w) = true)

/-- Polynomial-time closure of leading-bit tagging on `Q` and `true`-prepending on `test`. -/
def H2 : Prop :=
  (∀ Q : List Bool × List Bool → Bool, IsPolyTime Q →
    IsPolyTime (fun p : List Bool × List Bool =>
      if p.1.isEmpty then true else (p.1.headD true == p.2.headD true) && Q (p.1.tail, p.2.tail))) ∧
  (∀ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test →
    IsPolyTime (fun p : (List Bool × List Bool) × List Bool => test (p.1, true :: p.2)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R3.H1 := by
  rintro ⟨Q, hQ, hQ1, hQhard⟩ ⟨hTagQ, hConsT⟩
  let R : List Bool × List Bool → Bool := fun p =>
    if p.1.isEmpty then true else (p.1.headD true == p.2.headD true) && Q (p.1.tail, p.2.tail)
  refine ⟨R, hTagQ Q hQ, ?_, ?_⟩
  · intro n; cases n with
    | zero => rfl
    | succ n => simp [R, List.replicate_succ, hQ1]
  · rintro ⟨test, htest, hspec⟩
    apply hQhard
    refine ⟨fun p => test (p.1, true :: p.2), hConsT test htest, fun t ht x hx => ?_⟩
    have hbound : 3 * (true :: x).length ≤ t ^ 4 := by
      have ht4 : 3 ≤ t ^ 4 := by
        have h1 : 16 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left ht 4; omega
      simp only [List.length_cons]
      by_cases hx0 : x.length = 0
      · rw [hx0]; omega
      · omega
    rw [hspec t ht (true :: x) hbound]
    constructor
    · rintro ⟨w, hwlen, hRw⟩
      cases w with
      | nil => simp at hwlen
      | cons b t =>
        simp only [R, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
          List.tail_cons, Bool.and_eq_true] at hRw
        exact ⟨t, by simp at hwlen; exact hwlen, hRw.2⟩
    · rintro ⟨w, hwlen, hQw⟩
      refine ⟨true :: w, by simp [hwlen], ?_⟩
      simp [R, hQw]

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R3_H1_R2
