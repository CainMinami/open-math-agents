-- corrects: mo-250617
import Mathlib

/-!
# Cycle-counting identities, alternating sums, and three-factor permutation sums

MathOverflow 250617 (score 7, 1 answer of score 2 with 2 answer comments, 0 question comments)
recalls the identity `(1 / k!) * ∑_{π ∈ S_k} n^{cyc(π)} = C(n + k - 1, k)` and asks whether the
three-factor sum `∑_{π ∈ S_k} n₁^{cyc(π)} n₂^{cyc(π ξ)} n₃^{cyc(π ξ⁻¹)}` (where `ξ` is a `k`-cycle)
admits a closed form or Pólya-enumeration interpretation, noting the highest-`n₂` monomials
`n₁ n₂^k n₃` (odd `k`) and `n₁ n₂^k n₃²` (even `k`). The score-2 answer remarks that the sum is
symmetric in `(n₂, n₃)` and not in `n₁`, recalls `∑_{π ∈ S_k} x^{cyc(π)} = x^{(k)}`, and states
the alternating analogue `-∑_{π ∈ S_k} x^{cyc(π)} (-1)^{cyc(π ξ)} = x_{(k)}`; an answer comment
explains this via the parity relation between `cyc(π)` and `cyc(π ξ)`.

The parent formalization `mo-250617` (held for review on 2026-11-30) states only the original
rising-factorial identity for the finite range `1 ≤ k ≤ 5`. This corrected edition keeps that
statement verbatim and adds general-`k` theorems covering the question, the answer, and the
answer comment:

1. **Parent statement verbatim (`mo-250617`):** `∑_{π ∈ S_k} n^{cyc(π)} = k! C(n + k - 1, k)`
   for `1 ≤ k ≤ 5` and all `n : ℕ`.
2. **General-`k` rising-factorial and binomial identities:** for all `k : ℕ` and `x : ℤ`,
   `∑_{π ∈ S_k} x^{cyc(π)} = ∏_{j < k} (x + j)`; for all `k ≥ 1` and `n : ℕ`,
   `∑_{π ∈ S_k} n^{cyc(π)} = k! C(n + k - 1, k)`.
3. **Burnside/Pólya coloring counts (all `k, n, n₁, n₂, n₃ : ℕ`):** `∑ n^{cyc(π)}` counts pairs
   `(π, f)` with `f : Fin k → Fin n` invariant under `π`, and `threeSum ξ n₁ n₂ n₃` counts tuples
   `(π, f₁, f₂, f₃)` invariant under `π`, `π ξ`, and `π ξ⁻¹` respectively.
4. **Sign-cycle identity, parity law, and alternating identity:** `sign(π) = (-1)^{k - cyc(π)}`
   for all `k, π`; for every `k ≥ 1` and `k`-cycle `ξ`, `cyc(π)` and `cyc(π ξ)` have the same
   parity when `k` is odd and opposite parity when `k` is even, while `cyc(π ξ)` and `cyc(π ξ⁻¹)`
   always have the same parity; `∑_{π ∈ S_k} sign(π) x^{cyc(π)} = ∏_{j < k} (x - j)` for all `k`;
   for all `k ≥ 1` and `k`-cycles `ξ`, `-∑_{π ∈ S_k} x^{cyc(π)} (-1)^{cyc(π ξ)} = ∏_{j < k} (x - j)`,
   while at `k = 0` (with `ξ = 1`, `x = 1`) the LHS is `-1 ≠ 1`.
5. **Characterization and conjugacy invariance of `threeSum`:** for `k ≥ 2`, `IsFullCycle ξ`
   holds iff `ξ.IsCycle ∧ ξ.support.card = k`, and `threeSum ξ n₁ n₂ n₃` does not depend on the
   choice of `k`-cycle `ξ`.
6. **Symmetries and marginal specializations (all `k ≥ 1`, any `k`-cycle `ξ`, all `x, y : ℤ`):**
   symmetry in `(n₂, n₃)`, symmetry of the two-factor sum `threeSum ξ x y 1`, exact formulas for
   `threeSum ξ` at `(x, 1, 1)`, `(1, x, 1)`, `(1, 1, x)`, `(x, -1, 1)`, `(-1, x, 1)`, `(1, x, -1)`,
   `(x, -1, -1)`, `(-1, x, -1)`, and `(1, 1, 1)`.
7. **Unique highest-degree terms in `n₁`, `n₂`, and `n₃` (all `k ≥ 1`, any `k`-cycle `ξ`):**
   `cyc(π) ≤ k` with equality iff `π = 1`; the unique `n₁^k` term is `n₁^k n₂ n₃` (`π = 1`),
   the unique `n₂^k` term is `n₁ n₂^k n₃` (odd `k`) or `n₁ n₂^k n₃²` (even `k ≥ 2`) (`π = ξ⁻¹`),
   and the unique `n₃^k` term is `n₁ n₂ n₃^k` (odd `k`) or `n₁ n₂² n₃^k` (even `k ≥ 2`) (`π = ξ`).
8. **Asymmetry in `(n₁, n₂)` vs small-`k` `S₃`-symmetry:** `threeSum ξ` is NOT symmetric in
   `(n₁, n₂)` for any even `k ≥ 2` (from the `n₂^k` vs `n₁^k` monomials) nor for `k = 7`
   (where the coefficient of `n₁^5 n₂ n₃` is `35` while that of `n₁ n₂^5 n₃` is `28`), whereas
   it IS fully `S₃`-symmetric for `k = 1`, `k = 3`, and `k = 5` (sharpening the score-2 answer's
   remark about asymmetry in `n₁`). Explicit polynomial formulas are also stated for `k = 1, 2, 3, 4`.

Note: this file states the theorem (`theorem main : ... := by sorry`).

Not covered: the question's open-ended search for a closed-form formula for `threeSum` at
arbitrary `k`, or a characterization of all odd `k` for which `threeSum` is symmetric in `n₁`.

Source: https://mathoverflow.net/questions/250617
Parent formalization: `mo-250617`, AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
Credit: @Genbox, @yhay81
-/

namespace OMA.S_mo_250617_c2

/-- Number of cycles of a permutation, counting fixed points as cycles of length one. -/
def cyc {k : ℕ} (π : Equiv.Perm (Fin k)) : ℕ :=
  Multiset.card π.cycleType + (Finset.univ.filter fun x => π x = x).card

/-- `ξ` is conjugate to the standard `k`-cycle `finRotate k` (for `k ≥ 2`, a `k`-cycle). -/
def IsFullCycle {k : ℕ} (ξ : Equiv.Perm (Fin k)) : Prop :=
  ∃ τ : Equiv.Perm (Fin k), ξ = τ * finRotate k * τ⁻¹

/-- The three-factor permutation sum `∑_{π ∈ S_k} n₁^{cyc(π)} n₂^{cyc(π ξ)} n₃^{cyc(π ξ⁻¹)}`. -/
def threeSum {R : Type*} [CommRing R] {k : ℕ} (ξ : Equiv.Perm (Fin k)) (n₁ n₂ n₃ : R) : R :=
  ∑ π : Equiv.Perm (Fin k), n₁ ^ cyc π * n₂ ^ cyc (π * ξ) * n₃ ^ cyc (π * ξ⁻¹)

/-- Rising factorial `x^{(k)} = ∏_{j < k} (x + j)`. -/
def risingFac (x : ℤ) (k : ℕ) : ℤ :=
  ∏ j ∈ Finset.range k, (x + (j : ℤ))

/-- Falling factorial `x_{(k)} = ∏_{j < k} (x - j)`. -/
def fallingFac (x : ℤ) (k : ℕ) : ℤ :=
  ∏ j ∈ Finset.range k, (x - (j : ℤ))

theorem main :
    -- (1) Parent statement verbatim
    (∀ k : ℕ, 1 ≤ k → k ≤ 5 → ∀ n : ℕ,
      ∑ π : Equiv.Perm (Fin k), n ^ cyc π = k.factorial * Nat.choose (n + k - 1) k) ∧
    -- (2) General-k rising-factorial and binomial identities
    (∀ (k : ℕ) (x : ℤ), ∑ π : Equiv.Perm (Fin k), x ^ cyc π = risingFac x k) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
      ∑ π : Equiv.Perm (Fin k), n ^ cyc π = k.factorial * Nat.choose (n + k - 1) k) ∧
    -- (3) Burnside / Polya coloring interpretations
    (∀ (k n : ℕ),
      ∑ π : Equiv.Perm (Fin k), n ^ cyc π =
        Fintype.card {p : Equiv.Perm (Fin k) × (Fin k → Fin n) // ∀ i, p.2 (p.1 i) = p.2 i}) ∧
    (∀ (k n₁ n₂ n₃ : ℕ) (ξ : Equiv.Perm (Fin k)),
      ∑ π : Equiv.Perm (Fin k), n₁ ^ cyc π * n₂ ^ cyc (π * ξ) * n₃ ^ cyc (π * ξ⁻¹) =
        Fintype.card
          {q : Equiv.Perm (Fin k) × (Fin k → Fin n₁) × (Fin k → Fin n₂) × (Fin k → Fin n₃) //
            (∀ i, q.2.1 (q.1 i) = q.2.1 i) ∧
            (∀ i, q.2.2.1 ((q.1 * ξ) i) = q.2.2.1 i) ∧
            (∀ i, q.2.2.2 ((q.1 * ξ⁻¹) i) = q.2.2.2 i)}) ∧
    -- (4) Sign-cycle relation, parity law, and alternating identity (plus k = 0 counterexample)
    (∀ (k : ℕ) (π : Equiv.Perm (Fin k)), (Equiv.Perm.sign π : ℤ) = (-1 : ℤ) ^ (k - cyc π)) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ (ξ : Equiv.Perm (Fin k)), IsFullCycle ξ →
      (Odd k → ∀ π : Equiv.Perm (Fin k), Even (cyc π) ↔ Even (cyc (π * ξ))) ∧
      (Even k → ∀ π : Equiv.Perm (Fin k), Even (cyc π) ↔ Odd (cyc (π * ξ))) ∧
      (∀ π : Equiv.Perm (Fin k), Even (cyc (π * ξ)) ↔ Even (cyc (π * ξ⁻¹)))) ∧
    (∀ (k : ℕ) (x : ℤ),
      ∑ π : Equiv.Perm (Fin k), (Equiv.Perm.sign π : ℤ) * x ^ cyc π = fallingFac x k) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ (ξ : Equiv.Perm (Fin k)), IsFullCycle ξ → ∀ x : ℤ,
      -(∑ π : Equiv.Perm (Fin k), x ^ cyc π * (-1 : ℤ) ^ cyc (π * ξ)) = fallingFac x k) ∧
    (-(∑ π : Equiv.Perm (Fin 0),
        (1 : ℤ) ^ cyc π * (-1 : ℤ) ^ cyc (π * (1 : Equiv.Perm (Fin 0)))) = -1 ∧
      fallingFac 1 0 = 1) ∧
    -- (5) Full-cycle characterization and conjugacy invariance
    (∀ (k : ℕ), 2 ≤ k → ∀ (ξ : Equiv.Perm (Fin k)),
      IsFullCycle ξ ↔ ξ.IsCycle ∧ ξ.support.card = k) ∧
    (∀ (k : ℕ) (ξ ξ' : Equiv.Perm (Fin k)), IsFullCycle ξ → IsFullCycle ξ' →
      ∀ n₁ n₂ n₃ : ℤ, threeSum ξ n₁ n₂ n₃ = threeSum ξ' n₁ n₂ n₃) ∧
    -- (6) Symmetries and marginal specializations
    (∀ (k : ℕ) (ξ : Equiv.Perm (Fin k)) (n₁ n₂ n₃ : ℤ),
      threeSum ξ n₁ n₂ n₃ = threeSum ξ n₁ n₃ n₂) ∧
    (∀ (k : ℕ) (ξ : Equiv.Perm (Fin k)) (x y : ℤ),
      threeSum ξ x y 1 = threeSum ξ y x 1) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ (ξ : Equiv.Perm (Fin k)), IsFullCycle ξ → ∀ x : ℤ,
      threeSum ξ x 1 1 = risingFac x k ∧
      threeSum ξ 1 x 1 = risingFac x k ∧
      threeSum ξ 1 1 x = risingFac x k ∧
      threeSum ξ x (-1) 1 = -fallingFac x k ∧
      threeSum ξ (-1) x 1 = -fallingFac x k ∧
      threeSum ξ 1 x (-1) = (-1 : ℤ) ^ k * fallingFac x k ∧
      threeSum ξ x (-1) (-1) = risingFac x k ∧
      threeSum ξ (-1) x (-1) = (-1 : ℤ) ^ (k - 1) * risingFac x k ∧
      threeSum ξ 1 1 1 = (k.factorial : ℤ)) ∧
    -- (7) Unique highest-degree terms in n₁, n₂, and n₃
    (∀ (k : ℕ), 1 ≤ k → ∀ (ξ : Equiv.Perm (Fin k)), IsFullCycle ξ →
      (∀ π : Equiv.Perm (Fin k), cyc π ≤ k ∧ (cyc π = k ↔ π = 1)) ∧
      (cyc (1 : Equiv.Perm (Fin k)) = k ∧ cyc ((1 : Equiv.Perm (Fin k)) * ξ) = 1 ∧
        cyc ((1 : Equiv.Perm (Fin k)) * ξ⁻¹) = 1) ∧
      (∀ π : Equiv.Perm (Fin k), cyc (π * ξ) = k ↔ π = ξ⁻¹) ∧
      (cyc (ξ⁻¹ * ξ) = k ∧ cyc ξ⁻¹ = 1 ∧
        cyc (ξ⁻¹ * ξ⁻¹) = if Even k then 2 else 1) ∧
      (∀ π : Equiv.Perm (Fin k), cyc (π * ξ⁻¹) = k ↔ π = ξ) ∧
      (cyc (ξ * ξ⁻¹) = k ∧ cyc ξ = 1 ∧
        cyc (ξ * ξ) = if Even k then 2 else 1)) ∧
    -- (8) Asymmetry for all even k ≥ 2 and for k = 7, vs full S₃-symmetry for k = 1, 3, 5,
    --     plus explicit formulas for k = 1, 2, 3, 4
    (∀ (k : ℕ), 2 ≤ k → Even k → ∀ (ξ : Equiv.Perm (Fin k)), IsFullCycle ξ →
      ∃ n₁ n₂ n₃ : ℤ, threeSum ξ n₁ n₂ n₃ ≠ threeSum ξ n₂ n₁ n₃) ∧
    (∃ n₁ n₂ n₃ : ℤ,
      threeSum (finRotate 7) n₁ n₂ n₃ ≠ threeSum (finRotate 7) n₂ n₁ n₃) ∧
    (∀ n₁ n₂ n₃ : ℤ,
      threeSum (finRotate 1) n₁ n₂ n₃ = n₁ * n₂ * n₃ ∧
      threeSum (finRotate 2) n₁ n₂ n₃ = n₁ ^ 2 * n₂ * n₃ + n₁ * n₂ ^ 2 * n₃ ^ 2 ∧
      threeSum (finRotate 3) n₁ n₂ n₃ =
        n₁ ^ 3 * n₂ * n₃ + n₁ * n₂ ^ 3 * n₃ + n₁ * n₂ * n₃ ^ 3 + 3 * n₁ ^ 2 * n₂ ^ 2 * n₃ ^ 2 ∧
      threeSum (finRotate 4) n₁ n₂ n₃ =
        n₁ ^ 4 * n₂ * n₃ + 6 * n₁ ^ 3 * n₂ ^ 2 * n₃ ^ 2 + 2 * n₁ ^ 2 * n₂ ^ 3 * n₃ ^ 3 +
        4 * n₁ ^ 2 * n₂ ^ 3 * n₃ + 4 * n₁ ^ 2 * n₂ * n₃ ^ 3 + n₁ ^ 2 * n₂ * n₃ +
        n₁ * n₂ ^ 4 * n₃ ^ 2 + n₁ * n₂ ^ 2 * n₃ ^ 4 + 4 * n₁ * n₂ ^ 2 * n₃ ^ 2 ∧
      threeSum (finRotate 5) n₁ n₂ n₃ = threeSum (finRotate 5) n₂ n₁ n₃) := by
  sorry

end OMA.S_mo_250617_c2
