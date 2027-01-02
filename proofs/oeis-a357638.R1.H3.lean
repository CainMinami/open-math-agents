import OMAReductions.R_oeis_a357638_R1
import Mathlib

-- Step oeis-a357638.R1.H3: hypothesis H3 of reduction oeis-a357638.R1
-- Credit: @lettucrisp
-- H3 := (∀ (j n : ℕ), n≤4*j → T n j=T (4*j-n) j)

/-!
Proof idea.  Summing the signs `+,-,-,+,+,-,-,+,...` of the rows over the cells of one column of
height `x` gives `G x = 1, 0, -1, 0` according as `x ≡ 1, 2, 3, 0 (mod 4)`, so the skew sum of a
partition is the sum of `G` over its parts.

The involution `σ` of the positive integers swapping `4k+1 ↔ 4k+3` (fixing even numbers) satisfies
`σ x = x + 2 G x` and `G (σ x) = - G x`.  Applied to every part, it sends a partition of `n` with
skew `s` to a partition of `n + 2 s` with skew `-s`.  With `s = 2j - n` this is an injection of the
fibre `Fiber n j` into `Fiber (4j - n) j`, and it works in both directions.
-/

section
open OMA.S_oeis_a357638 Finset

def a357638_G (x : ℕ) : ℤ := if x % 4 = 1 then 1 else if x % 4 = 3 then -1 else 0

/-- The involution `4k+1 ↔ 4k+3`. -/
def a357638_s (x : ℕ) : ℕ := (x + 2 * a357638_G x).toNat

theorem a357638_rowsum (a : ℕ) :
    (∑ i ∈ range a, if positive i then (1 : ℤ) else -1) = a357638_G a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [sum_range_succ, ih]
    simp [a357638_G, positive]
    split_ifs <;> omega

theorem a357638_skew {n : ℕ} (p : n.Partition) : skew p = (p.parts.map a357638_G).sum := by
  unfold skew rowLen
  have h : ∀ x ∈ p.parts, x ≤ n := fun _ => p.le_of_mem_parts
  generalize p.parts = s at h ⊢
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.forall_mem_cons] at h
    rw [Multiset.map_cons, Multiset.sum_cons, ← ih h.2, ← a357638_rowsum,
      show range a = (range n).filter (· < a) by ext; simp; omega, sum_filter, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [Multiset.countP_cons]; split_ifs <;> omega

theorem a357638_le (j n m : ℕ) (h : n + m = 4 * j) : T n j ≤ T m j := by
  have sp (x : ℕ) : (0 < x → 0 < a357638_s x) ∧ a357638_s (a357638_s x) = x ∧
      (a357638_s x : ℤ) = x + 2 * a357638_G x ∧ a357638_G (a357638_s x) = -a357638_G x := by
    unfold a357638_s a357638_G; split_ifs <;> omega
  have key (s : Multiset ℕ) : ((s.map a357638_s).sum : ℤ) = s.sum + 2 * (s.map a357638_G).sum ∧
      ((s.map a357638_s).map a357638_G).sum = -(s.map a357638_G).sum := by
    induction s using Multiset.induction <;> simp [*]; omega
  unfold T
  refine Nat.card_le_card_of_injective (fun q => ⟨⟨q.1.parts.map a357638_s,
    (Multiset.forall_mem_map_iff.2 fun x hx => (sp x).1 <| q.1.parts_pos hx) _, ?_⟩, ?_⟩)
    fun q r e => Subtype.ext <| Nat.Partition.ext <|
      Multiset.map_injective (Function.LeftInverse.injective fun x => (sp x).2.1) <| congrArg (·.1.parts) e
  · have := (key q.1.parts).1
    rw [q.1.parts_sum, ← a357638_skew, q.2] at this
    omega
  · rw [a357638_skew, (key _).2, ← a357638_skew, q.2]; omega

theorem OMA.solution : OMA.R_oeis_a357638_R1.H3 := by
  intro j n _
  apply le_antisymm <;> apply a357638_le <;> omega
end
