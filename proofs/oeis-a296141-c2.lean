import OMAStatements.S_oeis_a296141_c2
import Mathlib

/-!
Proof for A296141: smaller parts over the partitions of n into two distinct parts, larger part even, counted on the partitions.

Credit: completing edition by @pankajarm (former edition by @ivillar).

Plan. `sum_parts2` re-indexes a sum over the pairs of `parts2 n` as a sum over the smaller
part i in 1..n - 1) / 2, with the larger part n - i; the filter on the parity of (n - i) becomes the
factor in Hurt's sum (`formula`). The count is then the former edition's sequence `P296141.a` (`a_fun`), and the
former edition's proof (on upstream main, proofs/oeis-a296141.lean, by @ivillar and later provers; kept below word for
word inside the namespace `P296141`, with access modifiers dropped, its final theorem renamed `pmain`)
gives the rest for the count.
-/

namespace P296141
/-- A296141: `a(n) = Sum_{i=1..floor((n-1)/2)} i * ((n-i+1) mod 2)`. -/
def a (n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 ((n - 1) / 2), i * ((n - i + 1) % 2)

-- a_step is the merged proof's (by @iakovnv); its closed forms on 4m+r are replaced by the
-- second difference below, so the recurrence is D(p+8) - 2 D(p+4) + D(p) = 0 for D(p) = a(p+1) - a(p).
theorem OMA.A296141.a_step (n : ℕ) :
    a (n + 2) = a n + ((n + 1) / 2) * ((n + 3 - (n + 1) / 2) % 2) := by
  unfold a
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  · have e1 : (n + 2 - 1) / 2 = (n - 1) / 2 + 1 := by omega
    rw [e1, Finset.sum_Icc_succ_top (by omega)]
    have e2 : (n - 1) / 2 + 1 = (n + 1) / 2 := by omega
    have e3 : (n + 2 - ((n - 1) / 2 + 1) + 1) % 2 = (n + 3 - (n + 1) / 2) % 2 := by omega
    rw [e3, e2]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Icc] at hi
    have e4 : (n + 2 - i + 1) % 2 = (n - i + 1) % 2 := by omega
    rw [e4]

-- a(p+5) - a(p+4) - a(p+1) + a(p) = ±1 depends only on p mod 4, via a_step at p, p+1, p+2, p+3
theorem OMA.A296141.key (p : ℕ) :
    (a (p + 5) : ℤ) - a (p + 4) - a (p + 1) + a p = if p % 4 = 3 then -1 else 1 := by
  have := OMA.A296141.a_step p; have := OMA.A296141.a_step (p + 1)
  have := OMA.A296141.a_step (p + 2); have := OMA.A296141.a_step (p + 3)
  have H (x y : ℕ) : x * (y % 2) = if y % 2 = 1 then x else 0 := by
    rcases Nat.mod_two_eq_zero_or_one y with h | h <;> simp [h]
  simp only [H, add_assoc, Nat.reduceAdd] at *
  split_ifs at * <;> omega

theorem pmain : ∀ n : ℕ, 9 < n →
    (a n : ℤ) = a (n - 1) + 2 * a (n - 4) - 2 * a (n - 5) - a (n - 8) + a (n - 9) := by
  intro n hn
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 9 := ⟨n - 9, by omega⟩
  have := OMA.A296141.key p; have := OMA.A296141.key (p + 4)
  simp only [add_assoc, Nat.reduceAdd, Nat.reduceSubDiff] at *
  split_ifs at * <;> omega

end P296141

namespace Q296141
open Finset OMA.S_oeis_a296141_c2

lemma sum_parts2 {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ × ℕ → M) :
    ∑ t ∈ parts2 m, g t = ∑ i ∈ Icc 1 ((m - 1) / 2), g (i, m - i) := by
  refine Finset.sum_bij' (fun t _ => t.1) (fun i _ => (i, m - i)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [parts2, mem_filter, mem_product, mem_Icc] at h
    simp only [mem_Icc]
    omega
  · intro i h
    simp only [mem_Icc] at h
    simp only [parts2, mem_filter, mem_product, mem_Icc]
    omega
  · rintro ⟨x, y⟩ h
    simp only [parts2, mem_filter, mem_product, mem_Icc] at h
    simp only [Prod.mk.injEq, true_and]
    omega
  · intro i _
    rfl
  · rintro ⟨x, y⟩ h
    simp only [parts2, mem_filter, mem_product, mem_Icc] at h
    have : y = m - x := by omega
    subst this
    rfl

lemma formula (n : ℕ) : a n = ∑ i ∈ Finset.Icc 1 ((n - 1) / 2), i * ((n - i + 1) % 2) := by
  unfold a
  rw [Finset.sum_filter, sum_parts2]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_Icc] at hi
  rcases Nat.mod_two_eq_zero_or_one (n - i) with h | h
  · have h' : ((n - i) + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : ((n - i) + 1) % 2 = 0 := by omega
    simp [h, h']

lemma a_fun : a = P296141.a := funext fun n => (formula n).trans rfl

end Q296141

theorem OMA.solution : type_of% @OMA.S_oeis_a296141_c2.main := by
  refine ⟨Q296141.formula, ?_⟩
  rw [Q296141.a_fun]
  exact P296141.pmain
