import OMAReductions.R_oeis_a282561_R1_H1_R1_H4_R1
import Mathlib

/-!
# Reduction oeis-a282561.R1.H1.R1.H4.R1.H2.R1

Removes every level divisible by 16 from the open tail `18000 < n`.

The witness shape of `R1.H1.R1.H4` is homogeneous under `n ↦ 16 n` via
`(t, b, A, B, r, s, g) ↦ (2t, 4b, A, B, 2r, 2s, g)`: the fourth power `t^4` and the square `b^2`
gain a factor 16, the quadratic `D = g A r^2 + g B s^2 - 181 g r s` gains a factor 4, and so does
`g r s`. `H1` records this scaling step. With the merged finite table `H1_holds` (`n ≤ 18000`) and
strong induction, every `n = 16 m` in the tail follows from `m` (which is either in the table or
again in the tail), so only the levels `18000 < n` with `16 ∤ n` remain, which is `H2`.
(This matches the exceptional set of A282561, which is closed under `16^k`.)

Scaling lemma found by worker q (rescue helper `scale16`).
-/

namespace OMA.R_oeis_a282561_R1_H1_R1_H4_R1_H2_R1

open OMA.R_oeis_a282561_R1_H1_R1_H4_R1

/-- The witness shape is preserved by multiplying the level by sixteen. -/
def H1 : Prop := ∀ m : ℕ,
  (∃ t b A B r s g : ℕ, A*B = 8190 ∧ t^2 ≤ 2*b ∧ 5 ∣ 2*t^2+b ∧
    181*(g*r*s) ≤ g*A*r^2 + g*B*s^2 ∧
    let D := g*A*r^2 + g*B*s^2 - 181*(g*r*s)
    Even D ∧ 20*m = 4*(t^4+b^2) + 5*(D^2 + 4*(g*r*s)^2)) →
  ∃ t b A B r s g : ℕ, A*B = 8190 ∧ t^2 ≤ 2*b ∧ 5 ∣ 2*t^2+b ∧
    181*(g*r*s) ≤ g*A*r^2 + g*B*s^2 ∧
    let D := g*A*r^2 + g*B*s^2 - 181*(g*r*s)
    Even D ∧ 20*(16*m) = 4*(t^4+b^2) + 5*(D^2 + 4*(g*r*s)^2)

/-- The open core: levels in the tail that are not divisible by sixteen. -/
def H2 : Prop := ∀ n : ℕ, 18000 < n → ¬ 16 ∣ n →
  ∃ t b A B r s g : ℕ, A*B = 8190 ∧ t^2 ≤ 2*b ∧ 5 ∣ 2*t^2+b ∧
    181*(g*r*s) ≤ g*A*r^2 + g*B*s^2 ∧
    let D := g*A*r^2 + g*B*s^2 - 181*(g*r*s)
    Even D ∧ 20*n = 4*(t^4+b^2) + 5*(D^2 + 4*(g*r*s)^2)

/-- The scaling step itself (worker q's `scale16`). -/
theorem scale16 : H1 := by
  intro m h
  obtain ⟨t, b, A, B, r, s, g, hAB, h1, h2, h3, h4⟩ := h
  dsimp only at h4
  obtain ⟨hE, hEq⟩ := h4
  refine ⟨2*t, 4*b, A, B, 2*r, 2*s, g, hAB, ?_, ?_, ?_, ?_⟩
  · have e : (2*t)^2 = 4*t^2 := by ring
    rw [e]; omega
  · have e : 2*(2*t)^2 + 4*b = 4*(2*t^2+b) := by ring
    rw [e]; exact Dvd.dvd.mul_left h2 4
  · have e1 : g*A*(2*r)^2 + g*B*(2*s)^2 = 4*(g*A*r^2 + g*B*s^2) := by ring
    have e2 : 181*(g*(2*r)*(2*s)) = 4*(181*(g*r*s)) := by ring
    rw [e1, e2]; exact Nat.mul_le_mul_left 4 h3
  · dsimp only
    have e1 : g*A*(2*r)^2 + g*B*(2*s)^2 = 4*(g*A*r^2 + g*B*s^2) := by ring
    have e2 : 181*(g*(2*r)*(2*s)) = 4*(181*(g*r*s)) := by ring
    have e3 : g*(2*r)*(2*s) = 4*(g*r*s) := by ring
    rw [e1, e2, e3]
    generalize g*A*r^2 + g*B*s^2 = P at hE hEq h3 ⊢
    generalize 181*(g*r*s) = R at hE hEq h3 ⊢
    generalize g*r*s = W at hE hEq ⊢
    have hD : 4*P - 4*R = 4*(P - R) := by omega
    rw [hD]
    generalize P - R = D at hE hEq ⊢
    refine ⟨Even.mul_left hE 4, ?_⟩
    have e4 : 4*((2*t)^4+(4*b)^2) + 5*((4*D)^2 + 4*(4*W)^2)
        = 16*(4*(t^4+b^2) + 5*(D^2 + 4*W^2)) := by ring
    rw [e4, ← hEq]; ring

theorem main : H1 → H2 → OMA.R_oeis_a282561_R1_H1_R1_H4_R1.H2 := by
  intro scale core n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h16 : 16 ∣ n
    · obtain ⟨m, rfl⟩ := h16
      by_cases hm : m ≤ 18000
      · exact scale m (H1_holds m hm)
      · exact scale m (ih m (by omega) (by omega))
    · exact core n hn h16

end OMA.R_oeis_a282561_R1_H1_R1_H4_R1_H2_R1
