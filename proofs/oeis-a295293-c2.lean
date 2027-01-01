import OMAStatements.S_oeis_a295293_c2
import Mathlib

/-!
Proof for A295293: products over the partitions of n into two parts, larger part even, counted on the partitions.

Credit: completing edition by @pankajarm (former edition by @ivillar).

Plan. `sum_parts2w` re-indexes a sum over the pairs of `parts2w n` as a sum over the smaller
part i in 1..n / 2, with the larger part n - i; the filter on the parity of (n - i) becomes the
factor in Hurt's sum (`formula`). The count is then the former edition's sequence `P295293.a` (`a_fun`), and the
former edition's proof (on upstream main, proofs/oeis-a295293.lean, by @ivillar and later provers; kept below word for
word inside the namespace `P295293`, with access modifiers dropped, its final theorem renamed `pmain`)
gives the rest for the count.
-/

namespace P295293
/-- A295293: `a(n) = Sum_{i=1..floor(n/2)} i * (n - i) * ((n-i+1) mod 2)`. -/
def a (n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 (n / 2), i * (n - i) * ((n - i + 1) % 2)
/-! A295293: closed form of the sum up to m (K = number of contributing i ≤ m) by induction, then the recurrence follows by `ring`. -/
open Finset

lemma c (n m : ℕ) (h : m ≤ n) :
    ((∑ i ∈ Icc 1 m, i * (n - i) * ((n - i + 1) % 2) : ℕ) : ℚ) =
      let q := n % 2
      let K := (m + q) / 2
      (↑K : ℚ) * ((↑K + 1) * (↑n + 2 * ↑q - (4 * ↑K + 2) / 3) - ↑q * (↑n + ↑q)) := by
  dsimp only
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), Nat.cast_add, ih (by omega)]
    generalize hq : n % 2 = q
    generalize hK : (m + q) / 2 = K
    rcases Nat.mod_two_eq_zero_or_one (n - (m+1) + 1) with e | e
    · simp [e, show (m+1+q)/2 = K by omega]
    · rw [e, show (m+1+q)/2 = K+1 by omega]
      push_cast [Nat.cast_sub h]
      have : (m : ℚ) + 1 + q = 2 * K + 2 := by norm_cast; omega
      grind

theorem pmain : ∀ n : ℕ, 13 < n →
    (a n : ℤ) = a (n - 1) + 3 * a (n - 4) - 3 * a (n - 5) - 3 * a (n - 8) + 3 * a (n - 9) +
      a (n - 12) - a (n - 13) := by
  intro n h
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 h.le
  qify
  simp only [Nat.reduceSubDiff, a, c, Nat.div_le_self, (by omega : ∀ y, (y + 4) % 2 = y % 2),
    (by omega : ∀ y q, ((y + 4) / 2 + q) / 2 = (y / 2 + q) / 2 + 1)]
  push_cast
  ring

end P295293

namespace Q295293
open Finset OMA.S_oeis_a295293_c2

lemma sum_parts2w {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ × ℕ → M) :
    ∑ t ∈ parts2w m, g t = ∑ i ∈ Icc 1 (m / 2), g (i, m - i) := by
  refine Finset.sum_bij' (fun t _ => t.1) (fun i _ => (i, m - i)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [parts2w, mem_filter, mem_product, mem_Icc] at h
    simp only [mem_Icc]
    omega
  · intro i h
    simp only [mem_Icc] at h
    simp only [parts2w, mem_filter, mem_product, mem_Icc]
    omega
  · rintro ⟨x, y⟩ h
    simp only [parts2w, mem_filter, mem_product, mem_Icc] at h
    simp only [Prod.mk.injEq, true_and]
    omega
  · intro i _
    rfl
  · rintro ⟨x, y⟩ h
    simp only [parts2w, mem_filter, mem_product, mem_Icc] at h
    have : y = m - x := by omega
    subst this
    rfl

lemma formula (n : ℕ) : a n = ∑ i ∈ Finset.Icc 1 (n / 2), i * (n - i) * ((n - i + 1) % 2) := by
  unfold a
  rw [Finset.sum_filter, sum_parts2w]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_Icc] at hi
  rcases Nat.mod_two_eq_zero_or_one (n - i) with h | h
  · have h' : ((n - i) + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : ((n - i) + 1) % 2 = 0 := by omega
    simp [h, h']

lemma a_fun : a = P295293.a := funext fun n => (formula n).trans rfl

end Q295293

theorem OMA.solution : type_of% @OMA.S_oeis_a295293_c2.main := by
  refine ⟨Q295293.formula, ?_⟩
  rw [Q295293.a_fun]
  exact P295293.pmain
