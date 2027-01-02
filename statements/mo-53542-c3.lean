-- corrects: mo-53542-c2
import Mathlib

/-!
# Covering numbers of `[0, 1]^{n × n}` in the cut norm

Source: https://mathoverflow.net/questions/53542

For `n ≥ 1` and `ε > 0`, let `N(n, ε)` be the minimum cardinality of a finite `ε`-net
`S ⊂ ℝ_+^{n × n}` of `[0, 1]^{n × n}` with respect to the unnormalized cut-norm distance
`d_C(A, B) = max_{I, J ⊆ [n]} |∑_{i ∈ I, j ∈ J} (A i j - B i j)|`, where net matrices may
have arbitrary nonnegative entries (not restricted to `[0, 1]`).

The previous edition `mo-53542-c2` defined `N(n, ε)` via quantifier elimination and only
proved non-matching explicit bounds `⌈1 / (2 ε)⌉₊^{n^2} ≤ N(n, ε) ≤ (max 1 ⌈n^2 / (2 ε)⌉₊)^{n^2}`,
whose lower bound collapses to `1` for `ε ≥ 1/2` and whose logarithms differ by `2 n^2 log n`
for fixed small `ε`.

This edition establishes the full order of growth of `N(n, ε)` and `log N(n, ε)` across all
regimes of `n ≥ 1` and `ε > 0`:
1. Attainment: `coveringNumber n ε` is the least cardinality of a finite `ε`-net.
2. Exponential regime `0 < ε < n^2 / 4`: with `rate n ε = min (n^2 log (2 + n^{3/2} / ε)) (n^5 / ε^2)`,
   there exist universal constants `c > 0` and `C > 0` such that
   `c * (1 - 4 ε / n^2)^2 * rate n ε ≤ log N(n, ε) ≤ C * rate n ε`.
   In particular, for every fixed `θ ∈ (0, 1/4)`, `log N(n, ε) = Θ_θ(n^2 log(2 + n^{3/2} / ε))`
   when `0 < ε ≤ n^{3/2}` and `log N(n, ε) = Θ_θ(n^5 / ε^2)` when `n^{3/2} ≤ ε ≤ θ n^2`.
3. Critical threshold `ε = n^2 / 4`: `2 ≤ N(n, n^2 / 4) ≤ 2 n^2 + 1`.
4. Bounded regime `n^2 / 4 < ε < n^2 / 2`: writing `η = ε / n^2 - 1 / 4`,
   `N(n, ε)` is bounded independently of `n` by `⌈π / (2 arctan(2 √η)) - 1⌉₊`,
   with matching large-`n` lower bound
   `min (exp (2 η^2 n)) (π / (2 arctan(2 √(2 η))) - 1) ≤ N(n, ε)` and `2 ≤ N(n, ε)`.
5. Trivial regime `ε ≥ n^2 / 2`: `N(n, ε) = 1`.
-/

namespace OMA.S_mo_53542_c3

noncomputable section

abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

/-- The unnormalized cut norm `‖A‖_C = max_{I, J ⊆ [n]} |∑_{i ∈ I, j ∈ J} A i j|`. -/
def cutNorm {n : ℕ} (A : Mat n) : ℝ :=
  sSup (Set.range fun p : Finset (Fin n) × Finset (Fin n) =>
    |∑ i ∈ p.1, ∑ j ∈ p.2, A i j|)

/-- Membership in the unit cube `[0, 1]^{n × n}`. -/
def inCube {n : ℕ} (A : Mat n) : Prop :=
  ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1

/-- A finite `ε`-net `S ⊂ ℝ_+^{n × n}` of `[0, 1]^{n × n}` under the cut-norm distance. -/
def IsCutNet {n : ℕ} (ε : ℝ) (S : Finset (Mat n)) : Prop :=
  (∀ B ∈ S, ∀ i j, 0 ≤ B i j) ∧
  ∀ A : Mat n, inCube A → ∃ B ∈ S, cutNorm (fun i j => A i j - B i j) ≤ ε

/-- The minimum cardinality `N(n, ε)` of an `ε`-net of `[0, 1]^{n × n}` in the cut norm. -/
def coveringNumber (n : ℕ) (ε : ℝ) : ℕ :=
  sInf {m : ℕ | ∃ S : Finset (Mat n), IsCutNet ε S ∧ S.card = m}

/-- The two-regime rate function `min (n^2 log(2 + n^{3/2} / ε), n^5 / ε^2)`. -/
def rate (n : ℕ) (ε : ℝ) : ℝ :=
  min ((n : ℝ) ^ 2 * Real.log (2 + (n : ℝ) * Real.sqrt n / ε)) ((n : ℝ) ^ 5 / ε ^ 2)

theorem main :
    (∀ (n : ℕ) (ε : ℝ), 1 ≤ n → 0 < ε →
      IsLeast {m : ℕ | ∃ S : Finset (Mat n), IsCutNet ε S ∧ S.card = m}
        (coveringNumber n ε)) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ) (ε : ℝ), 1 ≤ n → 0 < ε → ε < (n : ℝ) ^ 2 / 4 →
        c * (1 - 4 * ε / (n : ℝ) ^ 2) ^ 2 * rate n ε ≤ Real.log (coveringNumber n ε : ℝ) ∧
        Real.log (coveringNumber n ε : ℝ) ≤ C * rate n ε) ∧
    (∀ n : ℕ, 1 ≤ n →
      2 ≤ coveringNumber n ((n : ℝ) ^ 2 / 4) ∧
      coveringNumber n ((n : ℝ) ^ 2 / 4) ≤ 2 * n ^ 2 + 1) ∧
    (∀ (n : ℕ) (ε : ℝ), 1 ≤ n → (n : ℝ) ^ 2 / 4 < ε → ε < (n : ℝ) ^ 2 / 2 →
      let η := ε / (n : ℝ) ^ 2 - 1 / 4
      2 ≤ coveringNumber n ε ∧
      coveringNumber n ε ≤ ⌈Real.pi / (2 * Real.arctan (2 * Real.sqrt η)) - 1⌉₊ ∧
      min (Real.exp (2 * η ^ 2 * (n : ℝ)))
          (Real.pi / (2 * Real.arctan (2 * Real.sqrt (2 * η))) - 1) ≤
        (coveringNumber n ε : ℝ)) ∧
    (∀ (n : ℕ) (ε : ℝ), 1 ≤ n → (n : ℝ) ^ 2 / 2 ≤ ε →
      coveringNumber n ε = 1) := by
  sorry

end

end OMA.S_mo_53542_c3
