import OMAStatements.S_oeis_a307872_c2
import Mathlib

/-!
Proof for A307872: the sum of the smallest parts of the partitions of n into 3 parts, counted on the partitions.

Credit: completing edition by @pankajarm (former edition by @ivillar).

Plan. `sum_parts3` re-indexes a sum over the triples x ≤ y ≤ z of `parts3 n` as the double sum
over k ≤ i, with the third part n - i - k; the smallest part of (k, i, _) is k (`formula`). The count is then the former edition's sequence `P307872.a` (`a_fun`), and the
former edition's proof (on upstream main, proofs/oeis-a307872.lean, by @ivillar and later provers; kept below word for
word inside the namespace `P307872`, with access modifiers dropped, its final theorem renamed `pmain`)
gives the rest for the count.
-/

namespace P307872
/-- A307872: `a(n) = Sum_{k=1..floor(n/3)} Sum_{i=k..floor((n-k)/2)} k`. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 (n / 3), ∑ _i ∈ Finset.Icc k ((n - k) / 2), k
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/oeis-a307872.lean (via LTS Wiki)
-- Wesley Ivan Hurt's partition sum, formalized by @ivillar.
-- Raising the total by two contributes one new summand for each
-- possible smallest part. Two further differences of step three
-- turn that triangular sum into a constant.
open Finset in

theorem pmain : ∀ n : ℕ, 9 < n →
    (a n : ℤ) = a (n - 1) + a (n - 2) + a (n - 3) - 2 * a (n - 4) - 2 * a (n - 5) + a (n - 6) +
      a (n - 7) + a (n - 8) - a (n - 9) := by
  let t (n : ℕ) := ∑ k ∈ Icc 1 ((n + 2) / 3), k
  have step (n : ℕ) : a (n + 2) = a n + t n := by
    have pad : a n = ∑ k ∈ Icc 1 ((n + 2) / 3), ∑ _i ∈ Icc k ((n - k) / 2), k := by
      unfold a
      apply sum_subset (Icc_subset_Icc le_rfl (by omega))
      intro k hk h
      simp only [mem_Icc] at hk h
      rw [Icc_eq_empty_of_lt (by omega), sum_empty]
    rw [pad, a]
    unfold t
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have := mem_Icc.mp hk
    have e : (n + 2 - k) / 2 + 1 - k = (n - k) / 2 + 1 - k + 1 := by omega
    simp only [sum_const, Nat.card_Icc, e, add_nsmul, one_nsmul]
  have shift (n : ℕ) : t (n + 3) = t n + ((n + 2) / 3 + 1) := by
    unfold t
    rw [show (n + 3 + 2) / 3 = (n + 2) / 3 + 1 by omega, sum_Icc_succ_top (by omega)]
  have diff (n : ℕ) : (a (n + 8) : ℤ) - a (n + 6) - 2 * a (n + 5) +
      2 * a (n + 3) + a (n + 2) - a n = 1 := by
    have := step n
    have h3 := step (n + 3)
    have h6 := step (n + 6)
    have := shift n
    have s3 := shift (n + 3)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h3 h6 s3
    omega
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  have := diff m
  have hnext := diff (m + 1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at hnext
  simp only [Nat.reduceSubDiff]
  omega

end P307872

namespace Q307872
open Finset OMA.S_oeis_a307872_c2

lemma sum_parts3 {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ × ℕ × ℕ → M) :
    ∑ t ∈ parts3 m, g t = ∑ k ∈ Icc 1 (m / 3), ∑ i ∈ Icc k ((m - k) / 2), g (k, i, m - i - k) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun t _ => ⟨t.1, t.2.1⟩) (fun p _ => (p.1, p.2, m - p.2 - p.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ h
    simp only [parts3, mem_filter, mem_product, mem_Icc] at h
    simp only [mem_sigma, mem_Icc]
    omega
  · rintro ⟨k, i⟩ h
    simp only [mem_sigma, mem_Icc] at h
    simp only [parts3, mem_filter, mem_product, mem_Icc]
    omega
  · rintro ⟨x, y, z⟩ h
    simp only [parts3, mem_filter, mem_product, mem_Icc] at h
    simp only [Prod.mk.injEq, true_and]
    omega
  · rintro ⟨k, i⟩ h
    rfl
  · rintro ⟨x, y, z⟩ h
    simp only [parts3, mem_filter, mem_product, mem_Icc] at h
    have : z = m - y - x := by omega
    subst this
    rfl

lemma formula (n : ℕ) : a n = ∑ k ∈ Finset.Icc 1 (n / 3), ∑ _i ∈ Finset.Icc k ((n - k) / 2), k := by
  unfold a
  rw [sum_parts3]

lemma a_fun : a = P307872.a := funext fun n => (formula n).trans rfl

end Q307872

theorem OMA.solution : type_of% @OMA.S_oeis_a307872_c2.main := by
  refine ⟨Q307872.formula, ?_⟩
  rw [Q307872.a_fun]
  exact P307872.pmain
