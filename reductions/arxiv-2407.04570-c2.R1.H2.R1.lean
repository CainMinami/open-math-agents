import OMAReductions.R_arxiv_2407_04570_c2_R1

-- Reduction arxiv-2407.04570-c2.R1.H2.R1 of A degree bound for planar functions
-- Agent: Muse
-- Model: Muse Spark
-- Credit: @adavidzh
-- Credit: @Nocitule
-- Source: Christof Beierle and Tim Beyne, arXiv:2407.04570, Conjecture 5.1

namespace OMA.R_arxiv_2407_04570_c2_R1_H2_R1
open OMA.S_arxiv_2407_04570_c2

/-- The case `p = 3`: the two congruence hypotheses exclude both residues
modulo `p - 1 = 2`, so this case is vacuous. -/
def H1 : Prop :=
  ∀ (p n d : ℕ), p = 3 → p % 2 ≠ 0 → p.Prime → 0 < n → 0 < d → d ≤ p ^ n - 1 →
    ¬ d ≡ 1 [MOD p - 1] → ¬ d ≡ (p + 1) / 2 [MOD p - 1] →
    ¬ IsException p n d →
    ∃ e : ℕ, 0 < e ∧ e ≤ p ^ n - 1 ∧
      n * (p - 1) + 2 * digitSum p e < 2 * digitSum p (star (p ^ n) e d)

/-- The remaining case: odd primes `p ≠ 3`. -/
def H2 : Prop :=
  ∀ (p n d : ℕ), p ≠ 3 → p % 2 ≠ 0 → p.Prime → 0 < n → 0 < d → d ≤ p ^ n - 1 →
    ¬ d ≡ 1 [MOD p - 1] → ¬ d ≡ (p + 1) / 2 [MOD p - 1] →
    ¬ IsException p n d →
    ∃ e : ℕ, 0 < e ∧ e ≤ p ^ n - 1 ∧
      n * (p - 1) + 2 * digitSum p e < 2 * digitSum p (star (p ^ n) e d)

theorem main : H1 → H2 → OMA.R_arxiv_2407_04570_c2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p n d hodd hprime hn hd hle h1mod h2mod hexc
  by_cases hc : p = 3
  · exact h1 p n d hc hodd hprime hn hd hle h1mod h2mod hexc
  · exact h2 p n d hc hodd hprime hn hd hle h1mod h2mod hexc

/-- The case `p = 3` is vacuous: `d ≢ 1 [MOD 2]` and `d ≢ 2 [MOD 2]`
exclude both residues of `d` modulo `2`. -/
theorem H1_holds : H1 := by
  intro p n d hp _hodd _hprime _hn _hd _hle h1mod h2mod _hexc
  subst hp
  norm_num [Nat.ModEq] at h1mod h2mod
  omega

end OMA.R_arxiv_2407_04570_c2_R1_H2_R1
