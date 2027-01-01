import OMAStatements.S_oeis_a089339

/-!
# A089339 via a count of prime powers

Source: https://oeis.org/A089339 (Amarnath Murthy)
Statement: @Dugongue
Credit: @thatoneguy006

In a block of X consecutive integers, two kth powers with k ≥ 2
have bases separated by at most √X. Sum this bound over the possible
exponents. The same estimate works in a translated block, even when
its location is much larger than its length.

A lower bound on the number of pairs of prime powers can therefore
absorb all higher powers in both slots. The open input allows the
suffix length to grow with the prefix. It gives no numerical cutoff.
-/

namespace OMA.R_oeis_a089339_R1

open Finset OMA.S_oeis_a089339
open scoped Classical

/-- For a fixed exponent, bound the diameter of the possible bases. -/
def H1 : Prop :=
  ∀ A X k : ℕ, 2 ≤ k →
    ((range X).filter fun u => ∃ b : ℕ, A + u = b^k).card ≤ Nat.sqrt X + 1

/-- Cover the nonprime powers by the possible exponents. -/
def H2 : Prop :=
  ∀ A X : ℕ,
    ((range X).filter fun u => IsPrimePow (A+u) ∧ ¬(A+u).Prime).card ≤
      ∑ k ∈ Icc 2 (Nat.log 2 (A+X)),
        ((range X).filter fun u => ∃ b : ℕ, A + u = b^k).card

/-- Exact width, including the lower endpoint and excluding the upper. -/
def H3 : Prop :=
  ∀ d p : ℕ, 0 < d → 10^(d-1) ≤ p → p < 10^d → (Nat.digits 10 p).length = d

/-- The remaining estimate counts prime powers at a decimal shift. -/
def H4 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ d : ℕ, 0 < d ∧ 10^d ≤ n ∧
    let X := 10^d
    let A := n * X
    ((Nat.log 2 X + 1) + (Nat.log 2 (A+X) + 1)) * (Nat.sqrt X + 1) <
      ((Ico (10^(d-1)) X).filter fun p => IsPrimePow p ∧ IsPrimePow (A+p)).card

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a089339.main := by
  intro spacing cover width abundance
  obtain ⟨N, many⟩ := abundance
  refine (Set.finite_Iio N).subset ?_
  rintro n ⟨_, zero⟩
  change n < N
  by_contra! hn
  obtain ⟨d, hd, hX, lower⟩ := many n hn
  let X := 10^d
  let A := n * X
  let hit := (Ico (10^(d-1)) X).filter fun p => IsPrimePow p ∧ IsPrimePow (A+p)
  let bad := fun t : ℕ => (range X).filter fun u => IsPrimePow (t+u) ∧ ¬(t+u).Prime
  have estimate (t : ℕ) : (bad t).card ≤ (Nat.log 2 (t+X) + 1) * (Nat.sqrt X + 1) := by
    apply (cover t X).trans
    calc
      _ ≤ ∑ _k ∈ Icc 2 (Nat.log 2 (t+X)), (Nat.sqrt X + 1) :=
        sum_le_sum fun k hk => spacing t X k (mem_Icc.mp hk).1
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul, Nat.card_Icc]
        exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have subset : hit ⊆ bad 0 ∪ bad A := by
    intro p hp
    obtain ⟨interval, left, right⟩ := mem_filter.mp hp
    obtain ⟨low, high⟩ := mem_Ico.mp interval
    by_cases prime : p.Prime
    · apply mem_union_right
      refine mem_filter.mpr ⟨mem_range.mpr high, right, ?_⟩
      intro shifted
      have pos : 0 < a n := by
        apply card_pos.mpr
        refine ⟨p, mem_filter.mpr ⟨mem_range.mpr (high.trans_le hX), prime, ?_⟩⟩
        rw [concat, width d p hd low high]
        exact shifted
      exact (ne_of_gt pos) zero
    · apply mem_union_left
      exact mem_filter.mpr ⟨mem_range.mpr high, by simpa only [zero_add] using And.intro left prime⟩
  have bound := (card_le_card subset).trans
    ((card_union_le _ _).trans (Nat.add_le_add (estimate 0) (estimate A)))
  rw [zero_add, ← add_mul] at bound
  exact (not_lt_of_ge bound) lower

end OMA.R_oeis_a089339_R1
