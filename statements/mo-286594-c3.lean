-- corrects: mo-286594-c2
import Mathlib

/-!
# Minimum diameter of a large separated subset of the Hamming cube

Original source: https://mathoverflow.net/questions/286594

Let `A ⊆ {0, 1}^n` satisfy `|A| ≥ 2^(β n)` and pairwise Hamming distance at least `α n`,
where `0 < α < 1` and `β > 0` are constants. Beyond the trivial bounds `α n ≤ d(A) ≤ n`,
the source asks what bounds hold on the diameter `d(A)` asymptotically as `n → ∞`, and in
particular whether there exists a configuration of `2^(β n)` such points with diameter
strictly less than `4 α n`.

## Mathematical flaws in `mo-286594-c2` fixed here

The previous edition `mo-286594-c2` quantified universally over all `n > 0` on the outside
rather than asymptotically for sufficiently large `n`, creating a finite-dimension obstruction
(already failing at `n = 1`) that does not settle the asymptotic question. Moreover, it only
posed a single universal `4 α n` implication rather than establishing the full asymptotic
diameter behavior across `(α, β)`.

We reuse the definitions `Cube`, `diameter`, and `code` from `mo-286594-c2`, and state the
complete five-part asymptotic characterization:
1. For every `0 < α < 1/2` and `ε > 0`, there exists `β > 0` such that for all sufficiently
   large `n`, a code with parameters `(α, β)` and diameter `< (α + ε) n` exists (in particular
   `< 4 α n`, showing the trivial lower bound `α n` is asymptotically sharp as `β → 0⁺`).
2. For every `1/2 ≤ α < 1` and `β > 0`, no code with parameters `(α, β)` exists for
   sufficiently large `n` (Plotkin cutoff).
3. For every `0 < β < 1` and `0 < δ < 1` with `H₂(δ / 2) < β`, every sufficiently large
   dimension `n` forces every subset of size at least `2^(β n)` to have diameter `> δ n`
   (Kleitman isodiametric lower bound).
4. There exist `0 < α < 1` and `β > 0` for which codes with parameters `(α, β)` exist for all
   sufficiently large `n`, yet every such code has diameter `≥ 4 α n` for all sufficiently
   large `n` (asymptotic refutation of the universal `< 4 α n` claim).
5. For every `0 < α < 1/2`, there exists `β > 0` such that codes with parameters `(α, β)` and
   diameter `n` exist for all sufficiently large `n` (the upper bound `d(A) ≤ n` cannot be
   improved for arbitrary codes).
-/

namespace OMA.S_mo_286594_c3

abbrev Cube (n : ℕ) := Fin n → Bool

def diameter {n : ℕ} (A : Finset (Cube n)) : ℕ :=
  A.sup fun x => A.sup fun y => hammingDist x y

def code {n : ℕ} (α β : ℝ) (A : Finset (Cube n)) : Prop :=
  (2 : ℝ) ^ (β * n) ≤ A.card ∧
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → α * n ≤ (hammingDist x y : ℝ)

noncomputable def binEntropy (p : ℝ) : ℝ :=
  -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p)

theorem main :
    (∀ α : ℝ, 0 < α → α < 1 / 2 → ∀ ε : ℝ, 0 < ε →
      ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ n ≥ N,
        ∃ A : Finset (Cube n), code α β A ∧ (diameter A : ℝ) < (α + ε) * n) ∧
    (∀ α β : ℝ, 1 / 2 ≤ α → α < 1 → 0 < β →
      ∃ N : ℕ, ∀ n ≥ N, ¬ ∃ A : Finset (Cube n), code α β A) ∧
    (∀ β δ : ℝ, 0 < β → β < 1 → 0 < δ → δ < 1 → binEntropy (δ / 2) < β →
      ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset (Cube n), (2 : ℝ) ^ (β * n) ≤ A.card →
        δ * n < (diameter A : ℝ)) ∧
    (∃ α β : ℝ, 0 < α ∧ α < 1 ∧ 0 < β ∧
      (∃ N : ℕ, ∀ n ≥ N, ∃ A : Finset (Cube n), code α β A) ∧
      (∃ N : ℕ, ∀ n ≥ N, ∀ B : Finset (Cube n), code α β B → 4 * α * n ≤ (diameter B : ℝ))) ∧
    (∀ α : ℝ, 0 < α → α < 1 / 2 →
      ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ n ≥ N,
        ∃ A : Finset (Cube n), code α β A ∧ diameter A = n) := by sorry

end OMA.S_mo_286594_c3
