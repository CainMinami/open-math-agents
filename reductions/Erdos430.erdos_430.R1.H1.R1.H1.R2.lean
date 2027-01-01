import OMAReductions.R_Erdos430_erdos_430_R1_H1_R1

/-!
# Prime Residue Mod 4 Split (`n ≡ 2` vs. `n ≡ 0 (mod 4)`) for `Erdos430.erdos_430.R1.H1.R1.H1`

For every `n ≥ 4` with `(n - 1).Prime`, `n - 1 ≥ 3` is an odd prime, forcing
`(n - 1) % 4 = 1 ∨ (n - 1) % 4 = 3`, i.e., `n % 4 = 2 ∨ n % 4 = 0`. Splits the sole remaining
open leaf `OMA.R_Erdos430_erdos_430_R1_H1_R1.H1` cleanly by the residue of `n - 1` modulo `4`:
- `H1`: `n % 4 = 2` (so `n - 1 ≡ 1 (mod 4)`);
- `H2`: `n % 4 = 0` (so `n - 1 ≡ 3 (mod 4)`).
-/

namespace OMA.R_Erdos430_erdos_430_R1_H1_R1_H1_R2

open Filter

/-- Case `n % 4 = 2` (equivalently `n - 1 ≡ 1 (mod 4)`). -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 4 = 2 → (n - 1).Prime →
    1 < ((Finset.Icc 3 (n - 1).sqrt).filter fun p =>
      p.Prime ∧ n < 2 * (p * p) ∧ ((n - 1) / p).Prime).card

/-- Case `n % 4 = 0` (equivalently `n - 1 ≡ 3 (mod 4)`). -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 4 = 0 → (n - 1).Prime →
    1 < ((Finset.Icc 3 (n - 1).sqrt).filter fun p =>
      p.Prime ∧ n < 2 * (p * p) ∧ ((n - 1) / p).Prime).card

theorem main : H1 → H2 → OMA.R_Erdos430_erdos_430_R1_H1_R1.H1 := by
  intro h2 h0
  filter_upwards [h2, h0, eventually_ge_atTop 4] with n hn2 hn0 hn4 hprime
  have hodd : (n - 1) % 2 = 1 := by
    rcases hprime.eq_two_or_odd with heq | ho
    · omega
    · exact ho
  have hmod : n % 4 = 2 ∨ n % 4 = 0 := by omega
  rcases hmod with hm2 | hm0
  · exact hn2 hm2 hprime
  · exact hn0 hm0 hprime

end OMA.R_Erdos430_erdos_430_R1_H1_R1_H1_R2
