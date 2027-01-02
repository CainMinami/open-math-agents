import OMAReductions.R_oeis_a067864_R1_H2_R1

/-!
# Estimating the off-diagonal sum by block totals and a digit count

A digit in the outer four positions contributes at least 49 to the
diagonal. Every other digit contributes at least 1. If the outer four
digits make up at least a third of the string, the diagonal contributes
at least 17 times its length. This leaves an allowance of 52 per digit
for the sum of squares of the block totals.
-/

open Finset

namespace OMA.R_oeis_a067864_R1_H2_R1_H2_R1

/-- Deterministic estimate for arbitrary decimal strings. -/
def H1 : Prop := ∀ (N : ℕ) (d : Fin N → ℕ), (∀ i, d i < 10) →
  N ≤ 3 * (univ.filter fun i => d i ≤ 1 ∨ 8 ≤ d i).card →
  let z := fun i => 2*(d i : ℤ)-9
  (∑ i : Fin N, ∑ j : Fin N with j.val / 96 = i.val / 96 ∧ j ≠ i, z i * z j) +
    17*(N : ℤ) ≤
    ∑ b ∈ range (N / 96 + 1), (∑ i : Fin N with i.val / 96 = b, z i)^2

/-- Lower frequency estimate for digits 0, 1, 8 and 9 combined. -/
def H2 : Prop := ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 3 ∣ k →
  let d := Nat.digits 10 (6^k)
  d.length ≤ 3 * (univ.filter fun i : Fin d.length => d.get i ≤ 1 ∨ 8 ≤ d.get i).card

/-- Upper second-moment estimate for the block totals, including the last short block. -/
def H3 : Prop := ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 3 ∣ k →
  let d := Nat.digits 10 (6^k)
  let z := fun i : Fin d.length => 2*(d.get i : ℤ)-9
  (∑ b ∈ range (d.length / 96 + 1),
    (∑ i : Fin d.length with i.val / 96 = b, z i)^2) ≤ 52*(d.length : ℤ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a067864_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃
  obtain ⟨u,hu⟩ := h₂
  obtain ⟨v,hv⟩ := h₃
  refine ⟨max u v, fun k hk h3 => ?_⟩
  let d := Nat.digits 10 (6^k)
  have hd : ∀ i, d.get i < 10 := fun i => Nat.digits_lt_base (by decide) (List.get_mem d i)
  have h := (h₁ d.length d.get hd (hu k (by omega) h3)).trans (hv k (by omega) h3)
  dsimp only at h ⊢
  linarith only [h]

end OMA.R_oeis_a067864_R1_H2_R1_H2_R1
