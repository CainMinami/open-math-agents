import OMAReductions.R_OeisA83753_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Parts of this file are adapted from the merged proof of OeisA83753.conjecture.R1.H2.R1.H3.R1.H2.R1.H1
-- by @yi908478-oss: https://github.com/lefttosolve2/open-math-agents/pull/404264
-- That proof itself names:
--   Credit: @yi908478-oss

/-!
Step OeisA83753.conjecture.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1: the range 600 < x <= 1200.

Finite check over the 600 values of x and e in {6, 8, 9}: x^e < 10^28, and for each pair the
decimal digit list `expand 28` (proved equal to `Nat.digits 10` below 10^28) differs from its
reverse (in fact no x^e here is a palindrome of any length).  The kernel decides the 1800 cases
through a Fin 30 x Fin 20 grid; `sound` transfers the result to `IsDecimalPalindrome`.
-/

namespace PowerDigitsLarge

/-- Base-10 digits of n with at most k steps (well founded recursion as a structural one). -/
private def expand : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => if n = 0 then [] else n % 10 :: expand k (n / 10)

private theorem spec (k n : ℕ) (h : n < 10 ^ k) : expand k n = Nat.digits 10 n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    rw [show n = 0 by omega, expand, Nat.digits_zero]
  | succ k ih =>
    rw [pow_succ] at h
    by_cases hz : n = 0
    · simp [hz, expand]
    rw [expand, if_neg hz, Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hz,
      ih _ (by omega)]

private def good (n : ℕ) : Prop :=
  n < 10 ^ 28 ∧ expand 28 n ≠ (expand 28 n).reverse

private instance (n : ℕ) : Decidable (good n) := by
  unfold good
  infer_instance

private theorem sound {n : ℕ} (h : good n) : ¬ OeisA83753.IsDecimalPalindrome n := by
  obtain ⟨hb, hn⟩ := h
  rw [spec _ _ hb] at hn
  exact hn

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
private theorem checked : ∀ i : Fin 30, ∀ j : Fin 20,
    let x := 601 + 20 * i.val + j.val
    good (x ^ 6) ∧ good (x ^ 8) ∧ good (x ^ 9) := by
  decide +kernel

theorem interval (x e : ℕ) (hl : 600 < x) (hu : x ≤ 1200) (he : e = 6 ∨ e = 8 ∨ e = 9) :
    ¬ OeisA83753.IsDecimalPalindrome (x ^ e) := by
  have h := checked ⟨(x - 601) / 20, by omega⟩ ⟨(x - 601) % 20, by omega⟩
  dsimp only at h
  rw [show 601 + 20 * ((x - 601) / 20) + (x - 601) % 20 = x by omega] at h
  rcases he with rfl | rfl | rfl
  · exact sound h.1
  · exact sound h.2.1
  · exact sound h.2.2

end PowerDigitsLarge

theorem OMA.solution : OMA.R_OeisA83753_conjecture_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro x e hl hu _ he _
  exact PowerDigitsLarge.interval x e hl hu he
