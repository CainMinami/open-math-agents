import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R2.H1.R3 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R2.H1
-- Credit: @Zauberio

/-!
# Prefix-Tagged Tighter-Slack Hard-Core Predicate Reduction (`R2.H3.R4.H1.R1.H1.R2.H1.R3`)

Reduces padded hard-core predicate hardness at slack `12 * |x| ≤ t^4` to tighter slack
`24 * |x| ≤ t^4` (`H1`) via leading-bit tagging `f' w := if w.isEmpty then [] else w.headD false :: f w.tail`
and `P' w := P w.tail`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R2_H1_R3

open ComplexityTheory

/-- Padded hard-core predicate hardness at tighter slack `24 * |x| ≤ t^4`. -/
def H1 : Prop :=
  ∃ (f : List Bool → List Bool) (P : List Bool → Bool),
    IsPolyTime f ∧ IsPolyTime P ∧ Function.Injective f ∧
    (∀ x, (f x).length = x.length) ∧
    ¬ ∃ pred : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime pred ∧
      ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 24 * x.length ≤ t ^ 4 →
        pred ((List.replicate t false, List.replicate (2 ^ t) false), f x) = P x

/-- Polynomial-time closure of leading-bit tagging on `f`, `.tail` on `P`, and `false`-prepending on `pred`. -/
def H2 : Prop :=
  (∀ f : List Bool → List Bool, IsPolyTime f →
    IsPolyTime (fun w : List Bool => if w.isEmpty then [] else w.headD false :: f w.tail)) ∧
  (∀ P : List Bool → Bool, IsPolyTime P → IsPolyTime (fun w : List Bool => P w.tail)) ∧
  (∀ pred : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime pred →
    IsPolyTime (fun p : (List Bool × List Bool) × List Bool => pred (p.1, false :: p.2)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R2.H1 := by
  rintro ⟨f, P, hf, hP, hinj, hlen, hhard⟩ ⟨hTagF, hTailP, hConsPred⟩
  let f' : List Bool → List Bool := fun w => if w.isEmpty then [] else w.headD false :: f w.tail
  have hinj' : Function.Injective f' := by
    intro a b hab
    cases a with
    | nil =>
      cases b with
      | nil => rfl
      | cons _ _ => simp [f'] at hab
    | cons ba ta =>
      cases b with
      | nil => simp [f'] at hab
      | cons bb tb =>
        simp only [f', List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
          List.tail_cons, List.cons.injEq] at hab
        rw [hab.1, hinj hab.2]
  refine ⟨f', fun w => P w.tail, hTagF f hf, hTailP P hP, hinj', ?_, ?_⟩
  · intro w; cases w with | nil => rfl | cons b t => simp [f', hlen]
  · rintro ⟨pred, hpred, hspec⟩
    apply hhard
    refine ⟨fun p => pred (p.1, false :: p.2), hConsPred pred hpred, fun t ht x hx => ?_⟩
    have hbound : 12 * (false :: x).length ≤ t ^ 4 := by
      have ht4 : 12 ≤ t ^ 4 := by
        have h1 : 16 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left ht 4; omega
      simp only [List.length_cons]
      by_cases hx0 : x.length = 0
      · rw [hx0]; omega
      · omega
    have h := hspec t ht (false :: x) hbound
    simpa only [f', List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
      List.tail_cons] using h

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R2_H1_R3
