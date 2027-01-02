import OMAReductions.R_oeis_a383941_R1_H2_R1_H1_R1
import Mathlib

/-! Recover the choice properties and injectivity from the defining minimum. -/

namespace Choice383941

open OMA.S_oeis_a383941

private def candidates (n : ℕ) : Set ℕ :=
  {k | 1 ≤ k ∧ k ∉ terms n ∧ Nat.Coprime k (a n) ∧ Nat.Coprime k (terms n).sum}

private theorem next_eq (n : ℕ) : a (n + 1) = sInf (candidates n) := by
  unfold a at *
  rw [terms]
  simp [candidates, a]

private theorem terms_extend (n : ℕ) : terms (n + 1) = terms n ++ [a (n + 1)] := by
  rw [next_eq, terms]
  rfl

private theorem member_le_sum {m : ℕ} {l : List ℕ} (hm : m ∈ l) : m ≤ l.sum := by
  induction l with
  | nil => simp at hm
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hm with here | later
    · omega
    · have := ih later
      omega

private theorem zero_choice : 1 ∈ candidates 0 := by
  simp [candidates, terms, a]

private theorem nonempty (n : ℕ) : (candidates n).Nonempty := by
  induction n with
  | zero => exact ⟨1, zero_choice⟩
  | succ n ih =>
    have good : a (n + 1) ∈ candidates n := by
      rw [next_eq]
      exact Nat.sInf_mem ih
    let u := a (n + 1)
    let s := (terms (n + 1)).sum
    let k := 1 + s * u
    have hPos : 1 ≤ u := good.1
    have oneStep : s ≤ s * u := by
      simpa only [mul_one] using Nat.mul_le_mul_left s hPos
    have gt : s < k := by dsimp [k]; omega
    refine ⟨k, by omega, ?_, ?_, ?_⟩
    · intro hit
      exact gt.not_ge (member_le_sum hit)
    · change Nat.Coprime k u
      apply Nat.Coprime.symm
      change Nat.Coprime u (1 + s * u)
      rw [Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right _
    · change Nat.Coprime k s
      apply Nat.Coprime.symm
      change Nat.Coprime s (1 + s * u)
      rw [mul_comm s u, Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right _

private theorem chosen (n : ℕ) : a (n + 1) ∈ candidates n := by
  rw [next_eq]
  exact Nat.sInf_mem (nonempty n)

private theorem occurrence {m n : ℕ} :
    m ∈ terms n ↔ ∃ i : ℕ, i ≤ n ∧ a i = m := by
  induction n with
  | zero => simp [terms, a, eq_comm]
  | succ n ih =>
    rw [terms_extend, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, bound, eq⟩ | atLast)
      · exact ⟨i, by omega, eq⟩
      · exact ⟨n + 1, le_rfl, atLast.symm⟩
    · rintro ⟨i, bound, eq⟩
      by_cases last : i = n + 1
      · exact Or.inr (by rw [← last]; exact eq.symm)
      · exact Or.inl ⟨i, by omega, eq⟩

private theorem no_repeat : Function.Injective a := by
  intro i j eq
  have unequal {i j : ℕ} (lt : i < j) : a i ≠ a j := by
    intro identical
    cases j with
    | zero => omega
    | succ j =>
      have earlier : a (j + 1) ∈ terms j := occurrence.mpr ⟨i, by omega, identical⟩
      exact (chosen j).2.1 earlier
  obtain lt | rfl | gt := lt_trichotomy i j
  · exact (unequal lt eq).elim
  · rfl
  · exact (unequal gt eq.symm).elim

end Choice383941

open Choice383941

theorem OMA.solution : OMA.R_oeis_a383941_R1_H2_R1_H1_R1.H2 := by
  exact ⟨no_repeat, fun n => (chosen n).2.2⟩
