import OMAStatements.S_oeis_a274122
import Mathlib

open OMA.S_oeis_a274122 Finset

namespace OMA.R_oeis_a274122_R1

/-- The gap race, after the exceptional triple 3,5,7. -/
def H1 : Prop :=
  let P := fun n : ℕ => if n.Prime then (1:ℤ) else 0
  let D := fun n : ℕ => (gapCount 2 n : ℤ) - gapCount 4 n
  D 3 = 1 ∧ ∀ n : ℕ, 3 ≤ n →
    D (n+1) = D n + P (n+1)*(P (n+3)-P (n+5)) ∧
    (D (n+1) ≠ D n → (n+1).Prime ∧ (nextPrimeGap (n+1) = 2 ∨ nextPrimeGap (n+1) = 4))

/-- The low and high values on each block of six can be written using
the discrete difference of the prime indicator on just one progression. -/
def H2 : Prop :=
  let P := fun n : ℕ => if n.Prime then (1:ℤ) else 0
  let S := fun n : ℕ => ∑ i ∈ range n, P (6*i+7)*(P (6*i+5)-P (6*i+11))
  ∀ D : ℕ → ℤ, D 3 = 1 →
    (∀ n : ℕ, 3 ≤ n → D (n+1) = D n + P (n+1)*(P (n+3)-P (n+5))) →
    ∀ n, D (6*n+4) = 1 + S n ∧ D (6*n+5) = 1 + S n + P (6*n+5)*P (6*n+7)

/-- Discrete crossing with an active last step. -/
def H3 : Prop :=
  ∀ D : ℕ → ℤ, (∀ n : ℕ, 3 ≤ n → D n - 1 ≤ D (n+1) ∧ D (n+1) ≤ D n + 1) →
    ∀ i j : ℕ, 3 ≤ i → i < j → (D i < 0 ∧ 0 ≤ D j ∨ 0 < D i ∧ D j ≤ 0) →
    ∃ k : ℕ, i ≤ k ∧ k < j ∧ D k ≠ 0 ∧ D (k+1) = 0

/-- Two one-sided inequalities for a signed sum of correlations on
6i+5 and 6i+7. They need not hold at the same index. -/
def H4 : Prop :=
  let P := fun n : ℕ => if n.Prime then (1:ℤ) else 0
  let S := fun n : ℕ => ∑ i ∈ range n, P (6*i+7)*(P (6*i+5)-P (6*i+11))
  ∀ B : ℕ, ∃ i j : ℕ, B < i ∧ B < j ∧
    S i ≤ -1 ∧ -1 ≤ S j + P (6*j+5)*P (6*j+7) ∧
    (S i < -1 ∨ -1 < S j + P (6*j+5)*P (6*j+7))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a274122.main := by
  intro update blocks cross oscillate
  let P := fun n : ℕ => if n.Prime then (1:ℤ) else 0
  let D := fun n : ℕ => (gapCount 2 n : ℤ) - gapCount 4 n
  obtain ⟨start,inc⟩ := update
  have block := blocks D start (fun n h => (inc n h).1)
  have lips (n : ℕ) (h : 3 ≤ n) : D n - 1 ≤ D (n+1) ∧ D (n+1) ≤ D n + 1 := by
    have eq : D (n+1) = D n + P (n+1)*(P (n+3)-P (n+5)) := (inc n h).1
    rw [eq]
    unfold P
    split_ifs <;> omega
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨i,j,hi,hj,_,_,side⟩ := oscillate B
  obtain ⟨s,t,hs,ht,low,high,_⟩ := oscillate (i+j)
  have path : ∃ m n : ℕ, B < m ∧ 3 ≤ m ∧ m < n ∧
      (D m < 0 ∧ 0 ≤ D n ∨ 0 < D m ∧ D n ≤ 0) := by
    rcases side with neg|pos
    · refine ⟨6*i+4,6*t+5,by omega,by omega,by omega,Or.inl ?_⟩
      rw [(block i).1,(block t).2]
      omega
    · refine ⟨6*j+5,6*s+4,by omega,by omega,by omega,Or.inr ?_⟩
      rw [(block j).2,(block s).1]
      omega
  obtain ⟨m,n,bm,hm,lt,sg⟩ := path
  obtain ⟨k,km,_,hne,hit⟩ := cross D lips m n hm lt sg
  obtain ⟨pr,gap⟩ := (inc k (by omega)).2 (show D (k+1) ≠ D k by omega)
  unfold D at hit
  exact ⟨k+1,⟨by omega,pr,gap,by omega⟩,by omega⟩

end OMA.R_oeis_a274122_R1

