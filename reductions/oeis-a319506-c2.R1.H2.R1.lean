import OMAReductions.R_oeis_a319506_c2_R1
import Mathlib

/-!
# Reduction oeis-a319506-c2.R1.H2.R1

All three conjectures on `40 < k` follow from two single-interval prime statements:

* `H1`: for `k ≥ 20`, the interval `(T (2k - 1), T (2k)]` contains a number `3p`, `p` prime
  (this is the third conjecture, from `k = 20` on);
* `H2`: for `k ≥ 20`, the interval `(T (2k), T (2k + 1)]` contains a number `2p`, `p` prime.

The interval `(T (k - 1), T k]` of the second conjecture is one of these two intervals, by the
parity of `k`. Each interval of the first conjecture contains the `H2` interval of index `k` and
an `H1` interval (index `k`, resp. `k + 1`). The primes are distinct by size: `p = q` would put
both `2p` and `3p` in intervals where `3 T (2k) ≥ 2 T (2k + 2)` rules this out. Numerically both
`H1` and `H2` hold for all `20 ≤ k ≤ 20000`.
-/

namespace OMA.R_oeis_a319506_c2_R1_H2_R1

open OMA.S_oeis_a319506_c2

/-- A number `3p` in `(T (2k - 1), T (2k)]` for `k ≥ 20`. -/
def H1 : Prop := ∀ k : ℕ, 20 ≤ k → HasMul 3 (T (2 * k - 1)) (T (2 * k))

/-- A number `2p` in `(T (2k), T (2k + 1)]` for `k ≥ 20`. -/
def H2 : Prop := ∀ k : ℕ, 20 ≤ k → HasMul 2 (T (2 * k)) (T (2 * k + 1))

theorem T_mono {a b : ℕ} (h : a ≤ b) : T a ≤ T b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem T_even (m : ℕ) : T (2 * m) = m * (2 * m + 1) := by
  unfold T
  rw [show 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) by ring]
  exact Nat.mul_div_cancel_left _ (by norm_num)

theorem size (k : ℕ) (hk : 20 ≤ k) : 2 * T (2 * (k + 1)) ≤ 3 * T (2 * k) := by
  rw [T_even, T_even]
  nlinarith

theorem main : H1 → H2 → OMA.R_oeis_a319506_c2_R1.H2 := by
  intro hA hB
  refine ⟨fun k hk => ⟨?_, ?_⟩, fun k hk => ?_, fun k hk => hA k (by omega)⟩
  · obtain ⟨p, hp, hp1, hp2⟩ := hB k (by omega)
    obtain ⟨q, hq, hq1, hq2⟩ := hA k (by omega)
    have m1 : T (2 * k - 1) ≤ T (2 * k) := T_mono (by omega)
    have m2 : T (2 * k) ≤ T (2 * k + 1) := T_mono (by omega)
    refine ⟨p, q, hp, hq, ?_, by omega, hp2, hq1, by omega⟩
    rintro rfl
    omega
  · obtain ⟨p, hp, hp1, hp2⟩ := hB k (by omega)
    obtain ⟨q, hq, hq1, hq2⟩ := hA (k + 1) (by omega)
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at hq1
    have m1 : T (2 * k + 1) ≤ T (2 * (k + 1)) := T_mono (by omega)
    have m2 : T (2 * k) ≤ T (2 * k + 1) := T_mono (by omega)
    have hs := size k (by omega)
    refine ⟨p, q, hp, hq, ?_, hp1, by omega, by omega, hq2⟩
    rintro rfl
    omega
  · obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · exact Or.inr (hA j (by omega))
    · left
      rw [show 2 * j + 1 - 1 = 2 * j by omega]
      exact hB j (by omega)

end OMA.R_oeis_a319506_c2_R1_H2_R1
