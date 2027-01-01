import OMAStatements.S_oeis_a232109_c2
import Mathlib

/-!
# Reduction oeis-a232109-c2.R1 of Sun's conjectures for A232109

The first claim is split at `n = 300`. `H1` is its finite range `0 < n ≤ 300`; it is proved below
as `H1_holds`: for each such `n` the kernel finds an odd prime `p < 150` with `p < n + 5` and
`n + (p-1)(p-3)/8` prime (trial division by `d < 56` decides primality below `3136`; the largest
least `p` needed is `149`). `H2` is the open tail `300 < n` of the first claim and `H3` is the
second claim, unchanged.
-/

namespace OMA.R_oeis_a232109_c2_R1

/-- The first claim for `0 < n ≤ 300`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p < n + 5 ∧
    (n + (p - 1) * (p - 3) / 8).Prime

/-- The first claim for `300 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p < n + 5 ∧
    (n + (p - 1) * (p - 3) / 8).Prime

/-- The second claim. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
    (p : ℝ) < 2 * Real.sqrt (n : ℝ) * Real.log (7 * (n : ℝ)) ∧
    (n + (p - 1) * (p - 3) / 8).Prime

theorem prime_iff_trial {x : ℕ} (hx : x < 3136) :
    Nat.Prime x ↔ (2 ≤ x ∧ ∀ d < 56, d ≤ 1 ∨ x < d * d ∨ x % d ≠ 0) := by
  constructor
  · intro hp
    refine ⟨hp.two_le, fun d _ => ?_⟩
    by_contra! h
    obtain ⟨h1, h2, h3⟩ := h
    have hdvd : d ∣ x := Nat.dvd_of_mod_eq_zero h3
    rcases hp.eq_one_or_self_of_dvd d hdvd with e | e
    · omega
    · subst e
      nlinarith
  · rintro ⟨h2, h⟩
    by_contra hp
    have hm2 : 2 ≤ x.minFac := (Nat.minFac_prime (by omega)).two_le
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hp
    have hlt : x.minFac < 56 := by nlinarith
    rcases h x.minFac hlt with e | e | e
    · omega
    · nlinarith
    · exact e (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
theorem table : ∀ n < 301, n = 0 ∨ ∃ p < 150, p ≠ 2 ∧ p < n + 5 ∧
    (2 ≤ p ∧ ∀ d < 56, d ≤ 1 ∨ p < d * d ∨ p % d ≠ 0) ∧
    (2 ≤ n + (p - 1) * (p - 3) / 8 ∧ ∀ d < 56, d ≤ 1 ∨ n + (p - 1) * (p - 3) / 8 < d * d ∨
      (n + (p - 1) * (p - 3) / 8) % d ≠ 0) := by
  decide +kernel

theorem H1_holds : H1 := by
  intro n hn h300
  rcases table n (by omega) with h | ⟨p, hp150, hp2, hpn, hp, hq⟩
  · omega
  · have hq3 : n + (p - 1) * (p - 3) / 8 < 3136 := by
      have h1 : (p - 1) * (p - 3) ≤ 149 * 149 := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact ⟨p, (prime_iff_trial (by omega)).mpr hp, hp2, hpn, (prime_iff_trial hq3).mpr hq⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a232109_c2.main := by
  intro h1 h2 h3
  refine ⟨fun n hn => ?_, h3⟩
  by_cases h : n ≤ 300
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a232109_c2_R1
