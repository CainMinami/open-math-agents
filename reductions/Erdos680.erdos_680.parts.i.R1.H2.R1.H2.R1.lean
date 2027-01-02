import OMAReductions.R_Erdos680_erdos_680_parts_i_R1_H2_R1

/-!
# Prime Shift Discharge (`n + 10` Composite) and Mod-30 Split (`n ≡ 13` vs. `n ≡ 23 (mod 30)`) for `Erdos680.erdos_680.parts.i.R1.H2.R1.H2`

For every `n ≥ 100`, if `n + 10` is prime then `k = 10` immediately satisfies
`(n + 10).minFac = n + 10 > 10 ^ 2 + 1 = 101`. Discharging `(n + 10).Prime` unconditionally splits
`OMA.R_Erdos680_erdos_680_parts_i_R1_H2_R1.H2` cleanly between its two residue classes modulo `30`:
- `H1`: `n % 30 = 13` with `n + 4`, `n + 6`, `n + 8`, `n + 10` composite;
- `H2`: `n % 30 = 23` with `n + 4`, `n + 6`, `n + 8`, `n + 10` composite.
-/

namespace OMA.R_Erdos680_erdos_680_parts_i_R1_H2_R1_H2_R1

open Filter

/-- Residue class `n ≡ 13 (mod 30)` with shifts `4, 6, 8, 10` composite. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 30 = 13 → ¬ (n + 4).Prime → ¬ (n + 6).Prime →
    ¬ (n + 8).Prime → ¬ (n + 10).Prime → ∃ k ≠ 0, (n + k).minFac > k ^ 2 + 1

/-- Residue class `n ≡ 23 (mod 30)` with shifts `4, 6, 8, 10` composite. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, n % 30 = 23 → ¬ (n + 4).Prime → ¬ (n + 6).Prime →
    ¬ (n + 8).Prime → ¬ (n + 10).Prime → ∃ k ≠ 0, (n + k).minFac > k ^ 2 + 1

theorem main : H1 → H2 → OMA.R_Erdos680_erdos_680_parts_i_R1_H2_R1.H2 := by
  intro h13 h23
  filter_upwards [h13, h23, eventually_ge_atTop 100] with n hn13 hn23 hn100 hmod hc4 hc6 hc8
  by_cases hp10 : (n + 10).Prime
  · exact ⟨10, by decide, by rw [hp10.minFac_eq]; omega⟩
  · rcases hmod with hm13 | hm23
    · exact hn13 hm13 hc4 hc6 hc8 hp10
    · exact hn23 hm23 hc4 hc6 hc8 hp10

end OMA.R_Erdos680_erdos_680_parts_i_R1_H2_R1_H2_R1
