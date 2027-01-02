import OMAReductions.R_oeis_a300002_R2_H2_R1
import Mathlib

open Filter Finset OMA.S_oeis_a300002

/-!
# Bounding line obstructions by integral intercepts of inversions

Pass the finitely many indices with small values. A blocking line
now slopes downwards and must hit the omitted level at an integer.
H1 is a sufficient sparsity estimate on those inversions in arbitrary
prefixes. It counts pairs, so no choices of representative witnesses
at multiply blocked positions are needed.
-/

namespace OMA.R_oeis_a300002_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Function.Injective a → (∀ n, a n ≤ 2^n) →
    ∀ y : ℕ, 10 ≤ y → (∀ t, 1 ≤ t → t < y → ∃ i, a i = t) →
    (∀ i, a i ≠ y) → ∀ᶠ L : ℕ in atTop,
      5 * (((range L) ×ˢ (range L)).filter fun t =>
        let i := t.1
        let j := t.2
        i < j ∧ y < a j ∧ a j < a i ∧
        (a i-a j) ∣ (j-i)*(a j-y) ∧
        (j-i)*(a j-y) < (a i-a j)*(L-j)).card ≤ L

def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (y : ℕ), ∀ i j n : ℕ, i < j → j < n → y < a j →
      (Lagrange.interpolate {i,j} (fun t => (t:ℚ))
        (fun t => (a t:ℚ))).eval (n:ℚ) = (y:ℚ) →
      a j < a i ∧ (j-i)*(a j-y) = (a i-a j)*(n-j)

def H3 : Prop := by
  classical
  exact ∀ (a : ℕ → ℕ) (y M L : ℕ), (∀ j ≥ M, y < a j) →
    (∀ i j n : ℕ, i < j → j < n → y < a j →
      (Lagrange.interpolate {i,j} (fun t => (t:ℚ))
        (fun t => (a t:ℚ))).eval (n:ℚ) = (y:ℚ) →
      a j < a i ∧ (j-i)*(a j-y) = (a i-a j)*(n-j)) →
    ((Ico M L).filter fun n => ∃ S : Finset ℕ, S ⊆ range n ∧ ¬ S ⊆ range M ∧
      S.card = 2 ∧ (Lagrange.interpolate S (fun i => (i : ℚ)) (fun i => (a i : ℚ))).eval (n : ℚ) = (y : ℚ)).card ≤
      (((range L) ×ˢ (range L)).filter fun t =>
        let i := t.1
        let j := t.2
        i < j ∧ y < a j ∧ a j < a i ∧
        (a i-a j) ∣ (j-i)*(a j-y) ∧
        (j-i)*(a j-y) < (a i-a j)*(L-j)).card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a300002_R2_H2_R1.H2 := by
  intro sparse secant count a lexi inj growth y hy prev miss
  obtain ⟨N,hN⟩ := eventually_atTop.mp (sparse a lexi inj growth y hy prev miss)
  obtain ⟨K,hK⟩ := ((Set.finite_Iic y).preimage inj.injOn).bddAbove
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop K] with M hm hk
  let B := (M+1)*2^M
  let L := M+4*B
  have late (j : ℕ) (hj : M ≤ j) : y < a j := by
    by_contra! h
    have : j ≤ K := hK (show j ∈ a ⁻¹' Set.Iic y from h)
    omega
  have hsmall := hN L (by unfold L; omega)
  apply (count a y M L late (secant a y)).trans
  have le : M ≤ B := (Nat.le_succ M).trans (Nat.le_mul_of_pos_right _ (by positivity))
  change _ ≤ B
  have : L ≤ 5*B := by unfold L; omega
  omega

end OMA.R_oeis_a300002_R2_H2_R1_H2_R1
