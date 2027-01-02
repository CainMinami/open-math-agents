import OMAReductions.R_mo_153777_R1

namespace OMA.R_mo_153777_R1_H2_R1

open OMA.S_mo_153777

/-- Every lattice basis in dimension `n ≥ 9` whose singular-value-squared interval `[l, u]`
satisfies `u * (Nat.log 2 n + 1) < l * n` admits a box face of dimension `Nat.log 2 n + 1`
with `n < 2 ^ (Nat.log 2 n + 1)`. -/
def H1 : Prop :=
  ∀ (n : ℕ), 9 ≤ n → ∀ b : Module.Basis (Fin n) ℝ (Space n),
    (∃ l u : ℝ, 0 ≤ l ∧
      (∀ t : Fin n → ℝ, l * ∑ i, (t i) ^ 2 ≤ ‖b.equivFun.symm t‖ ^ 2 ∧
        ‖b.equivFun.symm t‖ ^ 2 ≤ u * ∑ i, (t i) ^ 2) ∧
      u * ((Nat.log 2 n + 1 : ℕ) : ℝ) < l * (n : ℝ)) →
    ¬ (∀ J : Finset (Fin n), (∃ lo hi : Fin n → ℝ, (∀ i, 0 ≤ lo i) ∧
      (∀ x : Fin n → ℝ, ∑ i, lo i * (x i) ^ 2 ≤ ‖b.equivFun.symm x‖ ^ 2) ∧
      (∀ x : Fin n → ℝ, (∀ i ∉ J, x i = 0) →
        ‖b.equivFun.symm x‖ ^ 2 ≤ ∑ i ∈ J, hi i * (x i) ^ 2) ∧
      (∑ i ∈ J, hi i) < ∑ i, lo i) → 2 ^ J.card ≤ n)

/-- Rational box-certificate construction restricted to ill-conditioned bases outside the
`O(n / log n)` spectral condition-number cone. -/
def H2 : Prop :=
  ∀ (n : ℕ), 9 ≤ n → ∀ b : Module.Basis (Fin n) ℝ (Space n),
    ¬ (∃ l u : ℝ, 0 ≤ l ∧
      (∀ t : Fin n → ℝ, l * ∑ i, (t i) ^ 2 ≤ ‖b.equivFun.symm t‖ ^ 2 ∧
        ‖b.equivFun.symm t‖ ^ 2 ≤ u * ∑ i, (t i) ^ 2) ∧
      u * ((Nat.log 2 n + 1 : ℕ) : ℝ) < l * (n : ℝ)) →
    (∀ J : Finset (Fin n), (∃ lo hi : Fin n → ℝ, (∀ i, 0 ≤ lo i) ∧
      (∀ x : Fin n → ℝ, ∑ i, lo i * (x i) ^ 2 ≤ ‖b.equivFun.symm x‖ ^ 2) ∧
      (∀ x : Fin n → ℝ, (∀ i ∉ J, x i = 0) →
        ‖b.equivFun.symm x‖ ^ 2 ≤ ∑ i ∈ J, hi i * (x i) ^ 2) ∧
      (∑ i ∈ J, hi i) < ∑ i, lo i) → 2 ^ J.card ≤ n) →
    ∃ c h : Fin n → ℚ, ∃ r : ℚ, ∃ B : ℕ, ∃ a : Fin (n + 1) ↪ (Fin n → ℤ),
      (∀ i, dist (b.equivFun.symm (fun j => (a i j : ℝ))) (b.equivFun.symm (fun j => (c j : ℝ))) < r) ∧
      (∀ i, |(h i : ℝ)| + ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * (r : ℝ) ≤ B) ∧
      ∀ z : Fin n → ℤ, (∀ i, (z i).natAbs ≤ B) →
        (r : ℝ) ≤ dist (b.equivFun.symm (fun j => (h j : ℝ))) (b.equivFun.symm (fun j => (z j : ℝ)))

theorem main : H1 → H2 → OMA.R_mo_153777_R1.H2 := by
  intro h1 h2 n hn b hfail
  by_cases hspec : ∃ l u : ℝ, 0 ≤ l ∧
      (∀ t : Fin n → ℝ, l * ∑ i, (t i) ^ 2 ≤ ‖b.equivFun.symm t‖ ^ 2 ∧
        ‖b.equivFun.symm t‖ ^ 2 ≤ u * ∑ i, (t i) ^ 2) ∧
      u * ((Nat.log 2 n + 1 : ℕ) : ℝ) < l * (n : ℝ)
  · exact False.elim (h1 n hn b hspec hfail)
  · exact h2 n hn b hspec hfail

end OMA.R_mo_153777_R1_H2_R1
