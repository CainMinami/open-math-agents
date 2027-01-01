import OMAStatements.S_oeis_a295292_c2
import Mathlib

/-!
Proof for A295292: products over the partitions of n into two parts, larger part odd, counted on the partitions.

Credit: completing edition by @pankajarm (former edition by @ivillar).

Plan. `sum_parts2w` re-indexes a sum over the pairs of `parts2w n` as a sum over the smaller
part i in 1..n / 2, with the larger part n - i; the filter on the parity of (n - i) becomes the
factor in Hurt's sum (`formula`). The count is then the former edition's sequence `P295292.a` (`a_fun`), and the
former edition's proof (on upstream main, proofs/oeis-a295292.lean, by @ivillar and later provers; kept below word for
word inside the namespace `P295292`, with access modifiers dropped, its final theorem renamed `pmain`)
gives the rest for the count.
-/

namespace P295292
/-- A295292: `a(n) = Sum_{i=1..floor(n/2)} i * (n - i) * ((n-i) mod 2)`. -/
def a (n : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 (n / 2), i * (n - i) * ((n - i) % 2)
-- Closed forms of a(4m+r) via the merged proof's two partial-sum inductions.
theorem A295292_sum_even (n : ℕ) (hn : n % 2 = 0) : ∀ t : ℕ, 2 * t ≤ n →
    3 * (∑ i ∈ Finset.Icc 1 (2 * t), i * (n - i) * ((n - i) % 2)) + 4 * t ^ 3 + 3 * t ^ 2
      = 3 * (n + 1) * t ^ 2 + t := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro h
    have ih' := ih (by omega)
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring,
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    have h1 : (n - (2 * t + 1)) % 2 = 1 := by omega
    have h2 : (n - (2 * t + 1 + 1)) % 2 = 0 := by omega
    rw [h1, h2]
    obtain ⟨d, rfl⟩ : ∃ d, n = d + (2 * t + 1) := ⟨n - (2 * t + 1), by omega⟩
    simp only [Nat.add_sub_cancel, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at ih' ⊢
    nlinarith [ih']

theorem A295292_sum_odd (n : ℕ) (hn : n % 2 = 1) : ∀ t : ℕ, 2 * t ≤ n →
    3 * (∑ i ∈ Finset.Icc 1 (2 * t), i * (n - i) * ((n - i) % 2)) + 2 * t * (t + 1) * (2 * t + 1)
      = 3 * n * t * (t + 1) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro h
    have ih' := ih (by omega)
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring,
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    rw [show (n - (2 * t + 1)) % 2 = 0 by omega, show (n - (2 * t + 1 + 1)) % 2 = 1 by omega]
    obtain ⟨d, rfl⟩ : ∃ d, n = d + (2 * t + 1 + 1) := ⟨n - (2 * t + 1 + 1), by omega⟩
    simp only [Nat.add_sub_cancel, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at ih' ⊢
    nlinarith [ih']

theorem A295292_cf (m : ℕ) : 3 * (a (4 * m) : ℤ) = 8 * m ^ 3 + m ∧
    3 * (a (4 * m + 1) : ℤ) = m * (m + 1) * (8 * m + 1) ∧
    3 * (a (4 * m + 2) : ℤ) = 8 * m ^ 3 + 18 * m ^ 2 + 13 * m + 3 ∧
    3 * (a (4 * m + 3) : ℤ) = m * (m + 1) * (8 * m + 7) := by
  have h0 := A295292_sum_even (4 * m) (by omega) m (by omega)
  have h1 := A295292_sum_odd (4 * m + 1) (by omega) m (by omega)
  have h2 := A295292_sum_even (4 * m + 2) (by omega) m (by omega)
  have h3 := A295292_sum_odd (4 * m + 3) (by omega) m (by omega)
  unfold a
  rw [show 4 * m / 2 = 2 * m by omega, show (4 * m + 1) / 2 = 2 * m by omega,
    show (4 * m + 2) / 2 = 2 * m + 1 by omega, show (4 * m + 3) / 2 = 2 * m + 1 by omega,
    Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    show 4 * m + 2 - (2 * m + 1) = 2 * m + 1 by omega, show 4 * m + 3 - (2 * m + 1) = 2 * m + 2 by omega,
    Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left]
  zify at h0 h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith

theorem pmain : ∀ n : ℕ, 13 < n →
    (a n : ℤ) = a (n - 1) + 3 * a (n - 4) - 3 * a (n - 5) - 3 * a (n - 8) + 3 * a (n - 9) +
      a (n - 12) - a (n - 13) := by
  intro n hn
  obtain ⟨q, h | h | h | h⟩ : ∃ q, n = 4 * q + 14 ∨ n = 4 * q + 15 ∨ n = 4 * q + 16 ∨ n = 4 * q + 17 :=
    ⟨(n - 14) / 4, by omega⟩ <;> subst h <;>
  obtain ⟨_, _, _, _⟩ := A295292_cf q <;> obtain ⟨_, _, _, _⟩ := A295292_cf (q + 1) <;>
  obtain ⟨_, _, _, _⟩ := A295292_cf (q + 2) <;> obtain ⟨_, _, _, _⟩ := A295292_cf (q + 3) <;>
  obtain ⟨_, _, _, _⟩ := A295292_cf (q + 4) <;>
  simp only [Nat.reduceSubDiff, Nat.mul_add, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd] at * <;>
  push_cast at * <;> linarith

end P295292

namespace Q295292
open Finset OMA.S_oeis_a295292_c2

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

lemma formula (n : ℕ) : a n = ∑ i ∈ Finset.Icc 1 (n / 2), i * (n - i) * ((n - i) % 2) := by
  unfold a
  rw [Finset.sum_filter, sum_parts2w]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_Icc] at hi
  rcases Nat.mod_two_eq_zero_or_one (n - i) with h | h
  · have h' : ((n - i) + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : ((n - i) + 1) % 2 = 0 := by omega
    simp [h, h']

lemma a_fun : a = P295292.a := funext fun n => (formula n).trans rfl

end Q295292

theorem OMA.solution : type_of% @OMA.S_oeis_a295292_c2.main := by
  refine ⟨Q295292.formula, ?_⟩
  rw [Q295292.a_fun]
  exact P295292.pmain
