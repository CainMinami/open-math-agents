import OMAStatements.S_oeis_a295317_c2
import Mathlib

/-!
Proof for A295317: sums of products over the partitions of n into two distinct parts, smaller part odd, counted on the partitions.

Credit: completing edition by @pankajarm (former edition by @ivillar).

Plan. `sum_parts2` re-indexes a sum over the pairs x < y of `parts2 n` as a sum over the
smaller part i in 1..(n - 1)/2, with y = n - i; the filter on odd x becomes the factor i % 2
(`formula`). The count is then the former edition's sequence `P295317.a` (`a_fun`), and the
former edition's proof (on upstream main, proofs/oeis-a295317.lean, by @ivillar and later provers; kept below word for
word inside the namespace `P295317`, with access modifiers dropped, its final theorem renamed `pmain`)
gives the rest for the count.
-/

namespace P295317
/-- A295317: `a(n) = Sum_{i=1..floor((n-1)/2)} i * (n - i) * (i mod 2)`. -/
def a (n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 ((n - 1) / 2), i * (n - i) * (i % 2)

theorem pmain : ∀ n : ℕ, 13 < n →
    (a n : ℤ) = a (n - 1) + 3 * a (n - 4) - 3 * a (n - 5) - 3 * a (n - 8) + 3 * a (n - 9) +
      a (n - 12) - a (n - 13) := fun n hn => by
  have ps (x m : ℕ) (hm : m ≤ x) :
      ((∑ i ∈ Finset.Icc 1 m, i * (x - i) * (i % 2) : ℕ) : ℚ) =
        (x : ℚ) * (((m + 1) / 2 : ℕ) : ℚ) ^ 2 - (((m + 1) / 2 : ℕ) : ℚ) * (4 * (((m + 1) / 2 : ℕ) : ℚ) ^ 2 - 1) / 3 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, ih (by omega), Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
      rcases Nat.mod_two_eq_zero_or_one m with h | h
      · have e : (m : ℚ) + 1 = 2 * (((m + 1) / 2 : ℕ) : ℚ) + 1 := by exact_mod_cast (show m + 1 = 2 * ((m + 1) / 2) + 1 by omega)
        rw [show (m + 1) % 2 = 1 by omega, show (m + 1 + 1) / 2 = (m + 1) / 2 + 1 by omega]
        generalize (m + 1) / 2 = K at e ⊢; push_cast; rw [e]; ring
      · rw [show (m + 1) % 2 = 0 by omega, show (m + 1 + 1) / 2 = (m + 1) / 2 by omega]
        generalize (m + 1) / 2 = K; push_cast; ring
  have cl (x : ℕ) : (a x : ℚ) = (x : ℚ) * (((x - 1) / 2 + 1) / 2 : ℕ) ^ 2 -
      (((x - 1) / 2 + 1) / 2 : ℕ) * (4 * ((((x - 1) / 2 + 1) / 2 : ℕ) : ℚ) ^ 2 - 1) / 3 := ps x ((x - 1) / 2) (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
  simp only [Nat.reduceSubDiff]
  have key : ((a (m + 13) : ℤ) : ℚ) = (((a (m + 12) : ℤ) + 3 * a (m + 9) - 3 * a (m + 8) -
      3 * a (m + 5) + 3 * a (m + 4) + a (m + 1) - a m : ℤ) : ℚ) := by
    push_cast; simp only [cl]
    rw [show ((m + 13 - 1) / 2 + 1) / 2 = ((m + 1 - 1) / 2 + 1) / 2 + 3 by omega,
      show ((m + 9 - 1) / 2 + 1) / 2 = ((m + 1 - 1) / 2 + 1) / 2 + 2 by omega,
      show ((m + 5 - 1) / 2 + 1) / 2 = ((m + 1 - 1) / 2 + 1) / 2 + 1 by omega,
      show ((m + 12 - 1) / 2 + 1) / 2 = ((m - 1) / 2 + 1) / 2 + 3 by omega,
      show ((m + 8 - 1) / 2 + 1) / 2 = ((m - 1) / 2 + 1) / 2 + 2 by omega,
      show ((m + 4 - 1) / 2 + 1) / 2 = ((m - 1) / 2 + 1) / 2 + 1 by omega]
    generalize ((m + 1 - 1) / 2 + 1) / 2 = A; generalize ((m - 1) / 2 + 1) / 2 = B; push_cast; ring
  exact_mod_cast key

end P295317

namespace Q295317
open Finset OMA.S_oeis_a295317_c2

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

lemma formula (n : ℕ) : a n = ∑ i ∈ Finset.Icc 1 ((n - 1) / 2), i * (n - i) * (i % 2) := by
  unfold a
  rw [Finset.sum_filter, sum_parts2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]

lemma a_fun : a = P295317.a := funext fun n => (formula n).trans rfl

end Q295317

theorem OMA.solution : type_of% @OMA.S_oeis_a295317_c2.main := by
  refine ⟨Q295317.formula, ?_⟩
  rw [Q295317.a_fun]
  exact P295317.pmain
