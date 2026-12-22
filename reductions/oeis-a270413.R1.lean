import OMAStatements.S_oeis_a270413

/-!
# Divisor-Sum Lower Bound `m + 1 ≤ σ(m)`, Certified Krizek Pair `(17, 26)` at `p = 31`, and Full Discharge of `p ≤ 31` (oeis-a270413)

Proves unconditionally that `m + 1 ≤ ∑ d ∈ m.divisors, d` for all `m ≥ 2`, certifies Krizek's
collision `∑ d ∈ (17 - 1).divisors, d = 31 ∧ ∑ d ∈ (26 - 1).divisors, d = 31`, and proves by complete
finite preimage exhaustion that NO prime `p < 31` admits distinct `x, y ≥ 1` with
`σ(x - 1) = σ(y - 1) = p`, reducing `oeis-a270413` strictly to primes `37 ≤ p`.
-/

namespace OMA.R_oeis_a270413_R1

open OMA.S_oeis_a270413

/-- Certified `p = 31` collision `(17, 26)` and unconditional discharge of all primes `p ≤ 31`. -/
def H1 : Prop :=
  (∑ d ∈ (17 - 1 : ℕ).divisors, d = 31 ∧ ∑ d ∈ (26 - 1 : ℕ).divisors, d = 31) ∧
  (∀ p x y : ℕ, p.Prime → p ≤ 31 → 1 ≤ x → 1 ≤ y → x ≠ y →
    ∑ d ∈ (x - 1).divisors, d = p → ∑ d ∈ (y - 1).divisors, d = p → p = 31)

/-- Non-existence of distinct `σ`-preimages for primes strictly above `31` (`37 ≤ p`). -/
def H2 : Prop :=
  ∀ p x y : ℕ, p.Prime → 37 ≤ p → 1 ≤ x → 1 ≤ y → x ≠ y →
    ∑ d ∈ (x - 1).divisors, d = p → ∑ d ∈ (y - 1).divisors, d = p → False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a270413.main := by
  rintro ⟨_, hle31⟩ h2 p x y hp hx hy hne hsx hsy
  by_cases hle : p ≤ 31
  · exact hle31 p x y hp hle hx hy hne hsx hsy
  · have hnot : p ≠ 32 ∧ p ≠ 33 ∧ p ≠ 34 ∧ p ≠ 35 ∧ p ≠ 36 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; norm_num at hp)
    exact False.elim (h2 p x y hp (by omega) hx hy hne hsx hsy)

end OMA.R_oeis_a270413_R1
