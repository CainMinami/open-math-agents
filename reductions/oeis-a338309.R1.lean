import OMAStatements.S_oeis_a338309

-- Credit: @thatoneguy006
-- Source: https://oeis.org/A338309. The two questions of continuation and
-- coverage were distinguished in the desk discussion. For coverage only a
-- finite number of visits to the neighbors of each semiprime is needed.

namespace OMA.R_oeis_a338309_R1

open OMA.S_oeis_a338309
open scoped Classical

/-- Additive input for continuing past any finite history. -/
def H1 : Prop :=
  ∀ x : ℕ, x.IsSemiprime → ∀ B : ℕ,
    ∃ y : ℕ, B < y ∧ y.IsSemiprime ∧ (x + y).IsSemiprime

/-- Build the one-based greedy path given an unbounded supply of neighbors. -/
def H2 : Prop :=
  (∀ x : ℕ, x.IsSemiprime → ∀ B : ℕ,
    ∃ y : ℕ, B < y ∧ y.IsSemiprime ∧ (x + y).IsSemiprime) →
    ∃ a : ℕ+ → ℕ, IsA338309 a

/-- The successors at distinct positions use distinct smaller semiprimes. -/
def H3 : Prop :=
  ∀ a : ℕ+ → ℕ, IsA338309 a → ∀ (m : ℕ) (s : Finset ℕ+),
    (∀ i ∈ s, a (i + 1) < m) →
    s.card ≤ ((Finset.range m).filter Nat.IsSemiprime).card

/-- A finite recurrence question, involving sums rather than a prescribed term. -/
def H4 : Prop :=
  ∀ a : ℕ+ → ℕ, IsA338309 a → ∀ m : ℕ, m.IsSemiprime →
    ∃ s : Finset ℕ+, ((Finset.range m).filter Nat.IsSemiprime).card < s.card ∧
      ∀ i ∈ s, (a i + m).IsSemiprime

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a338309.main := by
  intro supply build bound visits
  obtain ⟨a, ha⟩ := build supply
  refine ⟨a, ha, ?_⟩
  intro m hm
  by_contra miss
  push Not at miss
  obtain ⟨s, hs, good⟩ := visits a ha m hm
  apply (not_le_of_gt hs)
  apply bound a ha m s
  intro i hi
  have le : a (i + 1) ≤ m :=
    (ha.2 i).2 ⟨hm, good i hi, fun j _ => miss j⟩
  exact lt_of_le_of_ne le (miss (i + 1))

end OMA.R_oeis_a338309_R1
