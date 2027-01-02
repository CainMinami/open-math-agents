import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R2.H1.R3 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R2.H1
-- Credit: @Zauberio

/-!
# Prefix-Tagged Grounded OWF Range Membership Reduction (`R2.H3.R4.H1.R2.H2.R2.H1.R3`)

Reduces padded range-membership hardness of a grounded equal-length OWF (`3 * |x| ≤ t^4`) to
padded range-membership hardness of a grounded equal-length OWF at tighter slack `6 * |x| ≤ t^4`
(`H1`) via leading-bit tagging `f w := if w.isEmpty then [] else w.headD false :: g w.tail`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R2_H1_R3

open ComplexityTheory

/-- Grounded equal-length OWF with padded range-membership hardness at slack `6 * |x| ≤ t^4`. -/
def H1 : Prop :=
  ∃ g : List Bool → List Bool, IsPolyTime g ∧
    (∀ w, (g w).length = w.length) ∧
    (∀ n, g (List.replicate n false) = List.replicate n false) ∧
    ¬ ∃ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test ∧
      ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 6 * x.length ≤ t ^ 4 →
        (test ((List.replicate t false, List.replicate (2 ^ t) false), x) = true ↔
          ∃ w : List Bool, w.length = x.length ∧ g w = x)

/-- Polynomial-time closure of leading-bit tagging on `g` and `false`-prepending on `test`. -/
def H2 : Prop :=
  (∀ g : List Bool → List Bool, IsPolyTime g →
    IsPolyTime (fun w : List Bool => if w.isEmpty then [] else w.headD false :: g w.tail)) ∧
  (∀ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test →
    IsPolyTime (fun p : (List Bool × List Bool) × List Bool => test (p.1, false :: p.2)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R2.H1 := by
  rintro ⟨g, hg, hglen, hg0, hghard⟩ ⟨hTagG, hConsT⟩
  let f : List Bool → List Bool := fun w => if w.isEmpty then [] else w.headD false :: g w.tail
  refine ⟨f, hTagG g hg, ?_, ?_, ?_⟩
  · intro w; cases w with | nil => rfl | cons b t => simp [f, hglen]
  · intro n; cases n with
    | zero => rfl
    | succ n => simp [f, List.replicate_succ, hg0]
  · rintro ⟨test, htest, hspec⟩
    apply hghard
    refine ⟨fun p => test (p.1, false :: p.2), hConsT test htest, fun t ht x hx => ?_⟩
    have hbound : 3 * (false :: x).length ≤ t ^ 4 := by
      have ht4 : 3 ≤ t ^ 4 := by
        have h1 : 16 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left ht 4
        omega
      simp only [List.length_cons]
      have h2 : 3 * x.length + 3 ≤ 6 * x.length + 3 := by omega
      by_cases hx0 : x.length = 0
      · rw [hx0]; omega
      · omega
    rw [hspec t ht (false :: x) hbound]
    constructor
    · rintro ⟨w, hwlen, hfw⟩
      cases w with
      | nil => simp at hwlen
      | cons b t =>
        simp only [f, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
          List.tail_cons, List.cons.injEq] at hfw
        exact ⟨t, by simp at hwlen; exact hwlen, hfw.2⟩
    · rintro ⟨w, hwlen, hgw⟩
      refine ⟨false :: w, by simp [hwlen], ?_⟩
      simp [f, hgw]

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R2_H1_R3
