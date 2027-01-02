import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R3
import Mathlib.Algebra.Order.BigOperators.Expect
open Finset
open scoped BigOperators

private lemma variance {α : Type*} [Fintype α] [Nonempty α] (p : α → ℚ)
    (hp : ∑ x, p x = 1) :
    (∑ x, (p x - 1 / (Fintype.card α : ℚ)) ^ 2) =
      (∑ x, (p x)^2) - 1 / (Fintype.card α : ℚ) := by
  have hn : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ = ∑ x, ((p x)^2 - (2 / (Fintype.card α : ℚ)) * p x + (1 / (Fintype.card α : ℚ))^2) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hp, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
      ring

private lemma signed_bound {α : Type*} [Fintype α] [Nonempty α] (p : α → ℚ) (T : α → Bool)
    (ε : ℚ) (he : 0 ≤ ε) (hp : ∑ x, p x = 1)
    (hc : ∑ x, (p x)^2 ≤ (1 + ε^2) / (Fintype.card α : ℚ)) :
    |(∑ x, if T x then p x else 0) -
      (𝔼 x, if T x then (1 : ℚ) else 0)| ≤ ε / 2 := by
  classical
  have hn : (0 : ℚ) < Fintype.card α := by
    by_cases h : Nonempty α
    · exact_mod_cast Fintype.card_pos
    · have : IsEmpty α := not_nonempty_iff.mp h
      simp at hp
  let c : ℚ := Fintype.card α
  have hc0 : c ≠ 0 := ne_of_gt hn
  have hv : (∑ x, (p x - 1/c)^2) ≤ ε^2/c := by
    rw [variance p hp]
    change (∑ x, p x ^ 2) - 1/c ≤ ε^2/c
    calc
      _ ≤ (1+ε^2)/c - 1/c := sub_le_sub_right hc _
      _ = _ := by ring
  let g := fun x => if T x then (1 : ℚ) else -1
  have hg : (∑ x, (g x)^2) = c := by
    simp [g, c]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun x => p x - 1/c) g
  have hsq : (∑ x, (p x - 1/c) * g x)^2 ≤ ε^2 := by
    calc
      _ ≤ (∑ x, (p x - 1/c)^2) * (∑ x, (g x)^2) := hs
      _ ≤ (ε^2/c)*c := by rw [hg]; exact mul_le_mul_of_nonneg_right hv (le_of_lt hn)
      _ = _ := by field_simp
  have hsign : (∑ x, (p x - 1/c) * g x) =
      2 * ((∑ x, if T x then p x else 0) - (𝔼 x, if T x then (1 : ℚ) else 0)) := by
    rw [Fintype.expect_eq_sum_div_card]
    have hid : ∀ x, (p x - 1/c) * g x =
        2 * (if T x then p x else 0) - 2 / c * (if T x then (1 : ℚ) else 0) - p x + 1/c := by
      intro x; cases h : T x <;> simp [g, h] <;> ring
    simp_rw [hid]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change _ = 2 * (_ - _ / c)
    field_simp
    ring
  rw [hsign] at hsq
  have ha : 0 ≤ |(∑ x, if T x then p x else 0) - (𝔼 x, if T x then (1 : ℚ) else 0)| := abs_nonneg _
  rw [abs_le]
  constructor <;> nlinarith

-- Step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R3.H2
-- Credit: @charlesbreeze with GPT-6. Parent @Zauberio, #433908.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/433908
-- Finite Cauchy–Schwarz applied to the centered distribution and a signed test.
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R3.H2 := by
  intro m p ε T he _ hp hc
  have hc' : (∑ y, (p y)^2) ≤ (1 + ε^2) / (Fintype.card (Fin m → Bool) : ℚ) := by
    simpa using hc
  exact signed_bound p T ε he hp hc'

