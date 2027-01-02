import OMAStatements.S_oeis_a235681
import Mathlib

-- Credit: @TheBeems
-- Prime-index correlation separated from a one-variable exceptional set.
-- H2 needs no simultaneous primality. For the square case of B(n), write
-- B(n)=(n-d)^2. Then Q(n)/n=2*d+1-d^2/n, d=O(log n). Cipolla's expansion
-- for the nth prime Q localizes n to short intervals near odd levels.
namespace OMA.R_oeis_a235681_R1

open ArithmeticFunction
open scoped Classical

lemma majorize (n a b : ℕ) (no : ¬ (n.Prime ∧ a.Prime ∧ b.Prime)) :
    vonMangoldt n * vonMangoldt a * vonMangoldt b ≤
    if (IsPrimePow n ∧ ¬ n.Prime) ∨ (IsPrimePow a ∧ ¬ a.Prime) ∨
       (IsPrimePow b ∧ ¬ b.Prime) then
      Real.log n * Real.log a * Real.log b else 0 := by
  split_ifs with h
  · have ln : 0 ≤ Real.log (n : ℝ) := le_trans vonMangoldt_nonneg vonMangoldt_le_log
    have la : 0 ≤ Real.log (a : ℝ) := le_trans vonMangoldt_nonneg vonMangoldt_le_log
    exact mul_le_mul
      (mul_le_mul vonMangoldt_le_log vonMangoldt_le_log vonMangoldt_nonneg ln)
      vonMangoldt_le_log vonMangoldt_nonneg (mul_nonneg ln la)
  · by_contra! pos
    obtain ⟨ab, cb⟩ := mul_ne_zero_iff.mp pos.ne'
    obtain ⟨cn, ca⟩ := mul_ne_zero_iff.mp ab
    have pn := vonMangoldt_ne_zero_iff.mp cn
    have pa := vonMangoldt_ne_zero_iff.mp ca
    have pb := vonMangoldt_ne_zero_iff.mp cb
    exact no ⟨by by_contra e; exact h (.inl ⟨pn,e⟩),
      by by_contra e; exact h (.inr (.inl ⟨pa,e⟩)),
      by by_contra e; exact h (.inr (.inr ⟨pb,e⟩))⟩

def H1 : Prop :=
  let A := fun n : ℕ => Nat.nth Nat.Prime (n-1) - n + 1
  let B := fun n : ℕ => n*(n+1) - Nat.nth Nat.Prime (n-1)
  ∀ T : ℕ, ∃ X : ℕ, T ≤ X ∧
    (X : ℝ) / Real.log X <
      ∑ n ∈ Finset.Icc X (2*X), vonMangoldt n * vonMangoldt (A n) * vonMangoldt (B n)

def H2 : Prop :=
  let A := fun n : ℕ => Nat.nth Nat.Prime (n-1) - n + 1
  let B := fun n : ℕ => n*(n+1) - Nat.nth Nat.Prime (n-1)
  let bad := fun a : ℕ => IsPrimePow a ∧ ¬ a.Prime
  ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
    (∑ n ∈ Finset.Icc X (2*X),
      if bad n ∨ bad (A n) ∨ bad (B n) then
        Real.log n * Real.log (A n) * Real.log (B n) else 0) ≤
      (X : ℝ) / Real.log X

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235681.main := by
  intro lower upper
  intro fin
  obtain ⟨M, bound⟩ := fin.bddAbove
  obtain ⟨T, ht⟩ := upper
  obtain ⟨X, hx, mass⟩ := lower (max T (M+1))
  refine (not_lt_of_ge (le_trans ?_ (ht X (le_trans (le_max_left _ _) hx)))) mass
  apply Finset.sum_le_sum
  intro n hn
  have hnX := (Finset.mem_Icc.mp hn).1
  apply majorize
  intro h
  have nm : n ≤ M := bound (show n ∈ {p : ℕ | p.Prime ∧
    (Nat.nth Nat.Prime (p-1) - p + 1).Prime ∧
    (p*(p+1) - Nat.nth Nat.Prime (p-1)).Prime} from h)
  omega

end OMA.R_oeis_a235681_R1
