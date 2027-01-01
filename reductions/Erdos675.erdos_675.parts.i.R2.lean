import FormalConjectures.ErdosProblems.«675»

/-!
# Low-n Proof (n ≤ 2), Odd-to-Even Monotonicity Collapse, and Mod-4 Split of Erdos Problem 675 (Part i)

Unconditionally proves the translation property for sums of two squares for all `n ≤ 2`
(using explicit shift `t = 8`, since `1, 2, 9 = 3^2 + 0^2, 10 = 3^2 + 1^2` are all sums of
two squares) and proves downward monotonicity from `n + 1` to `n`, collapsing all odd `n ≥ 3`
to even `n + 1` and leaving only `4 ∣ n` (`n ≥ 4`) and `n % 4 = 2` (`n ≥ 6`).
-/

namespace OMA.R_Erdos675_erdos_675_parts_i_R2

open Erdos675

/-- Multiples of 4 (`4 ∣ n`, `n ≥ 4`). -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → 4 ∣ n → ∃ t : ℕ, IsTranslation {m : ℕ | ∃ x y : ℕ, m = x ^ 2 + y ^ 2} n t

/-- Singly even cutoffs (`n % 4 = 2`, `n ≥ 6`). -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n % 4 = 2 → ∃ t : ℕ, IsTranslation {m : ℕ | ∃ x y : ℕ, m = x ^ 2 + y ^ 2} n t

private lemma isTranslation_two :
    IsTranslation {m : ℕ | ∃ x y : ℕ, m = x ^ 2 + y ^ 2} 2 8 := by
  refine ⟨by decide, fun a ha1 ha2 => ?_⟩
  have ha : a = 1 ∨ a = 2 := by omega
  rcases ha with rfl | rfl
  · constructor
    · intro _; exact ⟨3, 0, by decide⟩
    · intro _; exact ⟨1, 0, by decide⟩
  · constructor
    · intro _; exact ⟨3, 1, by decide⟩
    · intro _; exact ⟨1, 1, by decide⟩

private lemma isTranslation_mono {A : Set ℕ} {n m t : ℕ} (hnm : n ≤ m)
    (h : IsTranslation A m t) : IsTranslation A n t :=
  ⟨h.1, fun a ha1 han => h.2 a ha1 (le_trans han hnm)⟩

theorem main : H1 → H2 → type_of% @Erdos675.erdos_675.parts.i := by
  intro h1 h2 n
  by_cases hn2 : n ≤ 2
  · exact ⟨8, isTranslation_mono hn2 isTranslation_two⟩
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · by_cases hk : Even k
      · rcases hk with ⟨r, rfl⟩
        exact h1 (r + r + (r + r)) (by omega) ⟨r, by omega⟩
      · rw [Nat.not_even_iff_odd] at hk
        rcases hk with ⟨r, rfl⟩
        exact h2 ((2 * r + 1) + (2 * r + 1)) (by omega) (by omega)
    · have hnext : ∃ t, IsTranslation {m : ℕ | ∃ x y : ℕ, m = x ^ 2 + y ^ 2} (2 * k + 2) t := by
        by_cases hk : Even k
        · rcases hk with ⟨r, rfl⟩
          exact h2 (2 * (r + r) + 2) (by omega) (by omega)
        · rw [Nat.not_even_iff_odd] at hk
          rcases hk with ⟨r, rfl⟩
          exact h1 (2 * (2 * r + 1) + 2) (by omega) ⟨r + 1, by omega⟩
      rcases hnext with ⟨t, ht⟩
      exact ⟨t, isTranslation_mono (by omega) ht⟩

end OMA.R_Erdos675_erdos_675_parts_i_R2
