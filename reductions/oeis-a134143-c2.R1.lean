import OMAStatements.S_oeis_a134143_c2
import Mathlib

/-!
# Reduction R1 for oeis-a134143-c2

Credit: @svengeboers

Separates the elementary mod-6 twin-prime structure `p = 6 * k - 1` for `p ≥ 5` (`H1`)
from the additive twin-prime-index core `k = i + j` (`H2`).
-/

namespace OMA.R_oeis_a134143_c2_R1

open OMA.S_oeis_a134143_c2

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (p + 2).Prime → 5 ≤ p → ∃ k : ℕ, 1 ≤ k ∧ p = 6 * k - 1

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → (6 * k - 1).Prime → (6 * k + 1).Prime →
    ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ i + j = k ∧
      (6 * i - 1).Prime ∧ (6 * i + 1).Prime ∧
      (6 * j - 1).Prime ∧ (6 * j + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a134143_c2.main := by
  intro h1 h2 p hp hp2 hp11
  obtain ⟨k, hk1, hpk⟩ := h1 p hp hp2 (by omega)
  have hk2 : 2 ≤ k := by omega
  have hp_minus : (6 * k - 1).Prime := by rwa [← hpk]
  have hp_plus : (6 * k + 1).Prime := by
    have : 6 * k + 1 = p + 2 := by omega
    rwa [this]
  obtain ⟨i, j, hi1, hj1, hij, hi_m, hi_p, hj_m, hj_p⟩ := h2 k hk2 hp_minus hp_plus
  refine ⟨6 * i - 1, 6 * j - 1, hi_m, ?_, hj_m, ?_, ?_⟩
  · have : 6 * i - 1 + 2 = 6 * i + 1 := by omega
    rwa [this]
  · have : 6 * j - 1 + 2 = 6 * j + 1 := by omega
    rwa [this]
  · omega

end OMA.R_oeis_a134143_c2_R1
