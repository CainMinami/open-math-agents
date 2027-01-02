import OMAReductions.R_oeis_a300286_R1
import Mathlib

/-! Each halving contributes 100 units toward the growth cost of odd
steps. The costs are 101 at a prime and 159 otherwise, by comparison of
hundredth powers above the threshold 100. A nonrepeating orbit has a
strict minimum on some tail above that threshold. H4 asks for one prefix
with enough halvings on any orbit which stays above the threshold. -/

open OMA.S_oeis_a300286 Function Finset

namespace OMA.R_oeis_a300286_R1_H1_R1

def H1 : Prop := ∀ x : ℕ, 100 ≤ x →
    2^100 * (step 2 x)^100 ≤
      2^(if x%2 = 0 then 0 else if x.Prime then 201 else 259) * x^100

def H2 : Prop := ∀ (z w : ℕ → ℕ),
    (∀ i, 2^100 * (z (i+1))^100 ≤ 2^(w i) * (z i)^100) →
    ∀ k : ℕ, (∑ i ∈ range k, w i) ≤ 100*k → z k ≤ z 0

def H3 : Prop := ∀ f : ℕ → ℕ, (∀ i j, i < j → f i ≠ f j) →
    ∀ B : ℕ, ∃ i, B ≤ f i ∧ ∀ j, 0 < j → f i < f (i+j)

def H4 : Prop :=
    ∀ x : ℕ, (∀ j : ℕ, 100 ≤ (step 2)^[j] x) →
    ∃ k : ℕ, 0 < k ∧
      (∑ i ∈ range k,
        let y := (step 2)^[i] x
        if y%2 = 0 then 0 else if y.Prime then 201 else 259) ≤ 100*k

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a300286_R1.H1 := by
  intro localBound transfer escape balance n _
  by_contra! norep
  let f (i : ℕ) := (step 2)^[i] (2*n+1)
  obtain ⟨i,hi,hmin⟩ := escape f norep 100
  let z (j : ℕ) := (step 2)^[j] (f i)
  let w (j : ℕ) := if z j%2 = 0 then 0 else if (z j).Prime then 201 else 259
  have eq (j : ℕ) : z j = f (i+j) := by
    unfold z f
    rw [Nat.add_comm i j,iterate_add_apply]
  have high (j : ℕ) : 100 ≤ z j := by
    rw [eq]
    by_cases hj : j = 0
    · simpa [hj] using hi
    · exact hi.trans (hmin j (by omega)).le
  obtain ⟨k,hk,hb⟩ := balance (f i) high
  have bound (j : ℕ) : 2^100*(z (j+1))^100 ≤ 2^(w j)*(z j)^100 := by
    have h : z (j+1) = step 2 (z j) := iterate_succ_apply' _ _ _
    rw [h]
    exact localBound _ (high j)
  have hle := transfer z w bound k hb
  rw [eq,eq,Nat.add_zero] at hle
  exact (hmin k hk).not_ge hle

end OMA.R_oeis_a300286_R1_H1_R1
