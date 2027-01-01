import OMAReductions.R_oeis_a076980_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-! For `301 ≤ k ≤ 600` the two power constraints give `104 k / 100 ≤ y`.  `9 ^ y + y ^ 9`
is nondecreasing in `y`, so it suffices to test, for each `k` of the range, the first `y ≥
104 k / 100` with `10 ^ k ≤ 9 ^ y + y ^ 9`: there `9 ^ y + y ^ 9` already dominates
`10 ^ k + k ^ 10`.  The `k`-scan is a kernel computation on the integers; the hypothesis
`10 y ≤ 11 k` and `Nat.Coprime y k` are not needed. -/

namespace Aux

/-- `9^y + y^9` is nondecreasing in `y`. -/
lemma mono (y y' : ℕ) (h : y ≤ y') : 9 ^ y + y ^ 9 ≤ 9 ^ y' + y' ^ 9 := by
  have h1 : 9 ^ y ≤ 9 ^ y' := Nat.pow_le_pow_right (by decide) h
  have h2 : y ^ 9 ≤ y' ^ 9 := Nat.pow_le_pow_left h 9
  omega

/-- Scan `y` upwards from `y0` (with `p = 9^y`) for the first `y` with `T ≤ 9^y + y^9`,
and test the conclusion `T + K ≤ 9^y + y^9` there. -/
def scan (T K : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, y, p => if T ≤ p + y ^ 9 then decide (T + K ≤ p + y ^ 9)
                   else scan T K n (y + 1) (p * 9)

/-- Soundness of the scan: only the monotonicity of `9^y + y^9` is used. -/
lemma scan_sound (T K : ℕ) : ∀ (n y p : ℕ), p = 9 ^ y → scan T K n y p = true →
    ∀ y', y ≤ y' → T ≤ 9 ^ y' + y' ^ 9 → T + K ≤ 9 ^ y' + y' ^ 9 := by
  intro n
  induction n with
  | zero => intro y p _ h; simp [scan] at h
  | succ n ih =>
    intro y p hp h y' hy' hT
    simp only [scan] at h
    by_cases c : T ≤ p + y ^ 9
    · rw [if_pos c] at h
      simp only [decide_eq_true_eq] at h
      rw [hp] at h
      have hm := mono y y' hy'
      omega
    · rw [if_neg c] at h
      have hlt : y < y' := by
        rcases lt_or_ge y y' with h' | h'
        · exact h'
        · exfalso
          have hm := mono y' y h'
          rw [hp] at c
          omega
      exact ih (y + 1) (p * 9) (by rw [hp, pow_succ]) h y' hlt hT

/-- One check per `k`: start the scan at `104 k / 100`. -/
def chk (k : ℕ) : Bool :=
  scan (10 ^ k) (k ^ 10) 100 (104 * k / 100) (9 ^ (104 * k / 100))

lemma chk_true : ∀ k ∈ Finset.Icc 301 600, chk k = true := by
  decide +kernel

end Aux

theorem OMA.solution : OMA.R_oeis_a076980_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro k y hk1 hk2 _h100 _h9 _hcop hlo _hhi hT
  have hmem : k ∈ Finset.Icc 301 600 := Finset.mem_Icc.mpr ⟨by omega, hk2⟩
  have hscan := Aux.chk_true k hmem
  have hscan' : Aux.scan (10 ^ k) (k ^ 10) 100 (104 * k / 100) (9 ^ (104 * k / 100)) = true := by
    simpa [Aux.chk] using hscan
  have hy0 : 104 * k / 100 ≤ y := by omega
  exact Aux.scan_sound (10 ^ k) (k ^ 10) 100 (104 * k / 100) (9 ^ (104 * k / 100)) rfl hscan' y hy0 hT
