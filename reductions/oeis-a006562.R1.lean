import OMAStatements.S_oeis_a006562

-- Credit: @thatoneguy006
-- Source: https://oeis.org/A006562 (first limit conjecture, A. Rocchelli)
-- Isolate the short gaps. The deterministic transfer works with any
-- positive constant, including alternatives to the proposed 1/2.

namespace OMA.R_oeis_a006562_R1

open OMA.S_oeis_a006562 Filter Topology

/-- After discarding the first point, the primes without a predecessor
within t occupy disjoint intervals of length t inside [0,x]. -/
def H1 : Prop :=
  ∀ (P : ℕ → Prop), (∀ p, P p → p.Prime) → ∀ (x : ℕ) (t : ℝ), 0 < t →
    let A := ({p : ℕ | p ≤ x ∧ P p}.ncard : ℝ)
    let B := ({p : ℕ | p ≤ x ∧ P p ∧
      ∃ q : ℕ, q.Prime ∧ q < p ∧ (p : ℝ) - q ≤ t}.ncard : ℝ)
    B ≤ A ∧ A ≤ B + 1 + x / t

/-- The loss in the packing estimate is negligible at the balanced-prime scale. -/
def H2 : Prop :=
  ∀ (A B : ℕ → ℝ) (c : ℝ),
    (∀ᶠ x : ℕ in atTop, B x ≤ A x ∧ A x ≤ B x + 1 + x / Real.log x ^ 3) →
    Tendsto (fun x : ℕ => B x * Real.log x ^ 2 / x) atTop (𝓝 c) →
    Tendsto (fun x : ℕ => A x * Real.log x ^ 2 / x) atTop (𝓝 c)

/-- Positive count asymptotics force infinitude and recover the one-based rank. -/
def H3 : Prop :=
  ∀ (P : ℕ → Prop) (c : ℝ), 0 < c →
    Tendsto (fun x : ℕ => ({p : ℕ | p ≤ x ∧ P p}.ncard : ℝ) * Real.log x ^ 2 / x)
      atTop (𝓝 c) →
    Tendsto (fun n : ℕ => (n : ℝ) * Real.log (Nat.nth P (n - 1)) ^ 2 /
      Nat.nth P (n - 1)) atTop (𝓝 c)

/-- The remaining conjecture counts only balanced triples of small spacing. -/
def H4 : Prop :=
  Tendsto (fun x : ℕ =>
    ({p : ℕ | p ≤ x ∧ IsBalanced p ∧
      ∃ q : ℕ, q.Prime ∧ q < p ∧ (p : ℝ) - q ≤ Real.log x ^ 3}.ncard : ℝ) *
      Real.log x ^ 2 / x) atTop (𝓝 (1 / 2))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a006562.main := by
  intro pack negligible rank short
  have prime : ∀ p : ℕ, IsBalanced p → p.Prime := by
    rintro _ ⟨k, _, rfl, _⟩
    exact Nat.prime_nth_prime k
  apply rank IsBalanced (1 / 2) (by norm_num)
  let B := fun x : ℕ =>
    ({p : ℕ | p ≤ x ∧ IsBalanced p ∧
      ∃ q : ℕ, q.Prime ∧ q < p ∧ (p : ℝ) - q ≤ Real.log x ^ 3}.ncard : ℝ)
  refine negligible _ B _ ?_ short
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with x hx
  exact pack IsBalanced prime x _ (pow_pos (Real.log_pos (by exact_mod_cast hx)) 3)

end OMA.R_oeis_a006562_R1
