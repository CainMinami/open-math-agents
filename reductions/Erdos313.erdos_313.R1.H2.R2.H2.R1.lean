import OMAReductions.R_Erdos313_erdos_313_R1_H2_R2
import Mathlib

/-!
Threshold split for H2 of Erdos313.erdos_313.R1.H2.R2 at N = 2214502422.
For smaller N the primary pseudoperfect set P = {2, 3, 11, 23, 31, 47059}, with
product 2214502422, works. The leftover is the same statement for larger N.
-/

namespace OMA.R_Erdos313_erdos_313_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 2214502422 → ∃ P : Finset ℕ, N ≤ (∏ p ∈ P, p) ∧ (∀ p ∈ P, p.Prime) ∧
    (∀ p ∈ P, p ∣ (∏ q ∈ P.erase p, q) + 1) ∧
    2 * (∑ p ∈ P, ∏ q ∈ P.erase p, q) ≤ 3 * (∏ p ∈ P, p)

def H2 : Prop :=
  ∀ N : ℕ, 2214502422 < N → ∃ P : Finset ℕ, N ≤ (∏ p ∈ P, p) ∧ (∀ p ∈ P, p.Prime) ∧
    (∀ p ∈ P, p ∣ (∏ q ∈ P.erase p, q) + 1) ∧
    2 * (∑ p ∈ P, ∏ q ∈ P.erase p, q) ≤ 3 * (∏ p ∈ P, p)

theorem H1_holds : H1 := by
  intro N hN
  refine ⟨{2, 3, 11, 23, 31, 47059}, le_trans hN (by decide +kernel), ?_,
    by decide +kernel, by decide +kernel⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem main : H1 → H2 → OMA.R_Erdos313_erdos_313_R1_H2_R2.H2 := by
  intro h1 h2 N
  rcases Nat.lt_or_ge 2214502422 N with h | h
  · exact h2 N h
  · exact h1 N h

end OMA.R_Erdos313_erdos_313_R1_H2_R2_H2_R1
