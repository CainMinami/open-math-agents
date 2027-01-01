import OMAReductions.R_arxiv_2511_19744_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private def sc (S : Set ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p ≠ 5 → ∀ F : Finset ℕ,
    (∀ q ∈ F, q ∈ S) → p - 1 ∣ 4 * (∏ q ∈ F, q) → p ∈ S

private def gen (p : ℕ) : Prop := ∀ S : Set ℕ, sc S → p ∈ S

private theorem mem_pair {S : Set ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) :
    ∀ q ∈ ({a, b} : Finset ℕ), q ∈ S := by
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> assumption

private theorem mem_triple {S : Set ℕ} {a b c : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    ∀ q ∈ ({a, b, c} : Finset ℕ), q ∈ S := by
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;> assumption

private theorem gen_P1 : gen 1048963 := by
  intro S hS
  have h3 : (3 : ℕ) ∈ S := hS 3 (by norm_num) ⟨1, by norm_num⟩ (by norm_num) ∅ (by simp) (by norm_num)
  have h7 : (7 : ℕ) ∈ S := hS 7 (by norm_num) ⟨3, by norm_num⟩ (by norm_num) {3} (by simpa using h3) (by norm_num)
  have h13 : (13 : ℕ) ∈ S := hS 13 (by norm_num) ⟨6, by norm_num⟩ (by norm_num) {3} (by simpa using h3) (by norm_num)
  have h79 : (79 : ℕ) ∈ S := hS 79 (by norm_num) ⟨39, by norm_num⟩ (by norm_num) {3, 13} (mem_pair h3 h13) (by decide)
  have h2213 : (2213 : ℕ) ∈ S := hS 2213 (by norm_num) ⟨1106, by norm_num⟩ (by norm_num) {7, 79} (mem_pair h7 h79) (by decide)
  exact hS 1048963 (by norm_num) ⟨524481, by norm_num⟩ (by norm_num) {3, 79, 2213}
    (mem_triple h3 h79 h2213) (by decide)


def H1 : Prop := ∀ B : ℕ, 1048963 ≤ B → B < 9033467 → ∃ p : ℕ, B < p ∧ gen p

def H2 : Prop := ∀ B : ℕ, 9033467 ≤ B → ∃ p : ℕ, B < p ∧ gen p

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hlt1 : B < 1048963
  · exact ⟨1048963, hlt1, gen_P1⟩
  · by_cases hlt2 : B < 9033467
    · exact h1 B (by omega) hlt2
    · exact h2 B (by omega)

end OMA.R_arxiv_2511_19744_R2_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
