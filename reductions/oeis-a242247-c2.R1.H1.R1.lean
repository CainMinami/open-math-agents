import OMAReductions.R_oeis_a242247_c2_R1
import Mathlib

/-!
For the even indices in #429234 by @adavidzh, separate a bound
on the nth prime from a centered Goldbach condition on composite
centers. The latter is a sufficient condition independent of n.
It involves neither a prime index nor a logarithm.

Source: https://oeis.org/A242247 (Vladimir Shevelev).
Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a242247_c2_R1_H1_R1

open OMA.S_oeis_a242247_c2

private lemma bound (h : ∀ k : ℕ, 4 ≤ k → ¬ k.Prime →
    ∃ d : ℕ, 2*d < k ∧ (k-d).Prime ∧ (k+d).Prime) (n : ℕ) :
    a n ≤ 2 * Nat.nth Nat.Prime (n-1) := by
  let P := Nat.nth Nat.Prime (n-1)
  let S := {k : ℕ | k ≤ n^2 + 1 ∧
    ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → p + q = 2*k → p ≤ P}
  have hne : S.Nonempty := by
    refine ⟨0, Nat.zero_le _, ?_⟩
    intro p q hp hq hpq he
    omega
  have hb : BddAbove S := ⟨n^2 + 1, fun _ hk => hk.1⟩
  have ha : a n ∈ S := Nat.sSup_mem hne hb
  by_contra! hbig
  change 2 * P < a n at hbig
  have hP : 2 ≤ P := by
    change 2 ≤ Nat.nth Nat.Prime (n-1)
    exact (Nat.prime_nth_prime _).two_le
  by_cases hp : (a n).Prime
  · have := ha.2 _ _ hp hp le_rfl (by omega)
    omega
  · obtain ⟨d,hd,hl,hr⟩ := h (a n) (by omega) hp
    have := ha.2 _ _ hl hr (by omega) (by omega)
    omega

/-- An upper bound for twice the nth prime. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 0 → 4 ≤ n →
    2 * (Nat.nth Nat.Prime (n-1) : ℝ) < n * (Real.log (2 * (n : ℝ))) ^ 2

/-- Symmetric primes strictly inside the middle half, for composite centers. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ¬ k.Prime →
    ∃ d : ℕ, 2*d < k ∧ (k-d).Prime ∧ (k+d).Prime

theorem main : H1 → H2 → OMA.R_oeis_a242247_c2_R1.H1 := by
  intro hi hg n he hn
  have ha : (a n : ℝ) ≤ 2 * (Nat.nth Nat.Prime (n-1) : ℝ) := by
    exact_mod_cast bound hg n
  exact ha.trans_lt (hi n he (by omega))

end OMA.R_oeis_a242247_c2_R1_H1_R1
