import OMAStatements.S_oeis_a295292_c2
import Mathlib

-- Source: https://oeis.org/A295292
-- Credit: @pankajarm (completing edition); former edition @ivillar and @iakovnv; shortened by @faddat

open Finset OMA.S_oeis_a295292_c2

def s (n : ℕ) : ℕ := ∑ i ∈ Icc 1 (n / 2), i * (n - i) * ((n - i) % 2)

theorem sum_even (n : ℕ) (hn : n % 2 = 0) : ∀ t : ℕ, 2 * t ≤ n →
    3 * (∑ i ∈ Icc 1 (2 * t), i * (n - i) * ((n - i) % 2)) + 4 * t ^ 3 + 3 * t ^ 2
      = 3 * (n + 1) * t ^ 2 + t := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro h
    have ih' := ih (by omega)
    rw [show 2 * (t + 1) = 2 * t + 2 by ring, sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega), show (n - (2 * t + 1)) % 2 = 1 by omega,
      show (n - (2 * t + 2)) % 2 = 0 by omega]
    obtain ⟨d, rfl⟩ : ∃ d, n = d + (2 * t + 1) := ⟨n - (2 * t + 1), by omega⟩
    simp only [Nat.add_sub_cancel, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at ih' ⊢
    nlinarith [ih']

theorem sum_odd (n : ℕ) (hn : n % 2 = 1) : ∀ t : ℕ, 2 * t ≤ n →
    3 * (∑ i ∈ Icc 1 (2 * t), i * (n - i) * ((n - i) % 2)) + 2 * t * (t + 1) * (2 * t + 1)
      = 3 * n * t * (t + 1) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro h
    have ih' := ih (by omega)
    rw [show 2 * (t + 1) = 2 * t + 2 by ring, sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega), show (n - (2 * t + 1)) % 2 = 0 by omega,
      show (n - (2 * t + 2)) % 2 = 1 by omega]
    obtain ⟨d, rfl⟩ : ∃ d, n = d + (2 * t + 2) := ⟨n - (2 * t + 2), by omega⟩
    simp only [Nat.add_sub_cancel, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at ih' ⊢
    nlinarith [ih']

theorem cf (m : ℕ) : 3 * (s (4 * m) : ℤ) = 8 * m ^ 3 + m ∧
    3 * (s (4 * m + 1) : ℤ) = m * (m + 1) * (8 * m + 1) ∧
    3 * (s (4 * m + 2) : ℤ) = 8 * m ^ 3 + 18 * m ^ 2 + 13 * m + 3 ∧
    3 * (s (4 * m + 3) : ℤ) = m * (m + 1) * (8 * m + 7) := by
  have h0 := sum_even (4 * m) (by omega) m (by omega)
  have h1 := sum_odd (4 * m + 1) (by omega) m (by omega)
  have h2 := sum_even (4 * m + 2) (by omega) m (by omega)
  have h3 := sum_odd (4 * m + 3) (by omega) m (by omega)
  unfold s
  rw [show 4 * m / 2 = 2 * m by omega, show (4 * m + 1) / 2 = 2 * m by omega,
    show (4 * m + 2) / 2 = 2 * m + 1 by omega, show (4 * m + 3) / 2 = 2 * m + 1 by omega,
    sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega),
    show 4 * m + 2 - (2 * m + 1) = 2 * m + 1 by omega,
    show 4 * m + 3 - (2 * m + 1) = 2 * m + 2 by omega,
    Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left]
  zify at h0 h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith

theorem rec (n : ℕ) (hn : 13 < n) :
    (s n : ℤ) = s (n - 1) + 3 * s (n - 4) - 3 * s (n - 5) - 3 * s (n - 8) + 3 * s (n - 9) +
      s (n - 12) - s (n - 13) := by
  obtain ⟨q, h | h | h | h⟩ : ∃ q, n = 4 * q + 14 ∨ n = 4 * q + 15 ∨ n = 4 * q + 16 ∨ n = 4 * q + 17 :=
    ⟨(n - 14) / 4, by omega⟩ <;> subst h <;>
  obtain ⟨_, _, _, _⟩ := cf q <;> obtain ⟨_, _, _, _⟩ := cf (q + 1) <;>
  obtain ⟨_, _, _, _⟩ := cf (q + 2) <;> obtain ⟨_, _, _, _⟩ := cf (q + 3) <;>
  obtain ⟨_, _, _, _⟩ := cf (q + 4) <;>
  simp only [Nat.reduceSubDiff, Nat.mul_add, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd] at * <;>
  push_cast at * <;> linarith

lemma parts_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ × ℕ → M) :
    ∑ t ∈ parts2w n, g t = ∑ i ∈ Icc 1 (n / 2), g (i, n - i) := by
  refine sum_bij' (fun t _ => t.1) (fun i _ => (i, n - i)) ?_ ?_ ?_ ?_ ?_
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
    have : y = n - x := by omega
    subst this
    rfl

lemma hurt (n : ℕ) : a n = s n := by
  unfold a s
  rw [sum_filter, parts_sum]
  refine sum_congr rfl fun i hi => ?_
  rcases Nat.mod_two_eq_zero_or_one (n - i) with h | h <;> simp [h]

theorem OMA.solution : type_of% @OMA.S_oeis_a295292_c2.main :=
  ⟨hurt, fun n hn => by simp_rw [hurt]; exact rec n hn⟩
