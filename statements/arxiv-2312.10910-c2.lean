-- corrects: arxiv-2312.10910
import Mathlib

/-!
# Bounds for greedy `B_h`-sets (arXiv:2312.10910)

Source: `https://arxiv.org/abs/2312.10910` (Kevin O'Bryant, *Bounds for Greedy `B_h`-sets*).

The parent statement `statements/arxiv-2312.10910.lean` (no `Credit:` line) stated only the
general lower bound `h ^ (k - 1) ≤ k! * a k` for any `B_h`-set `0 = a 0 < a 1 < ⋯ < a k`.
The open review flag (2026-11-30) notes that this omits the paper's actual subject: the greedy
`B_h`-set sequence `γ_k(h)`, the exact formulas for `γ_0, …, γ_4`, the nontrivial lower bound
`γ_5(h) ≥ h⁴/8 + h³/2`, and the nontrivial upper bounds `γ_k(h) ≤ α_k h^(k-1) + O_k(h^(k-2))`
for `k ≥ 5`.

What is stated here (`main`, all conjuncts):
- (0) The parent statement verbatim: for `h, k ≥ 1` and any `B_h`-set containing strictly
  increasing `0 = a 0 < ⋯ < a k`, `h ^ (k - 1) ≤ k! * a k`.
- (1) `lem:combinatorics lower` and `lem:combinatorics`: for any `h ≥ 1`, `k : ℕ`, and `B_h`-set
  containing strictly increasing `a 0 < ⋯ < a k`, `C(k + h, k) - 1 ≤ h * (a k - a 0)`; in
  particular, `C(k + h, k) - 1 ≤ h * γ_k(h)`.
- (2) `lem:greedy forbiddens`: for `h ≥ 1`, `k : ℕ`, and a `B_h`-set containing strictly
  increasing `a 0 < ⋯ < a k`, the set `S` of `f > a k` such that `{a 0, …, a k, f}` is not a
  `B_h`-set satisfies `a 0 ≤ f` and `f + (h - 1) * a 0 ≤ h * a k` (correcting the paper's line
  stating `[h * a 0, h * a k]` after setting `a 0 = 0`, which fails when `a 0 > 0`, e.g.,
  `h = 2`, `{10, 11}`, `f = 12 < 20`), is finite, and has cardinality at most
  `∑_{r=1}^{h-1} ∑_{M=1}^{h} C(k, M) * C(k - M + h - r, h - r) * (C(h, M) - C(r, M))`; in
  particular `γ_{k+1}(h) ≤ h * γ_k(h) + 1`.
- (3) `lem:mex`: for `h ≥ 1` and `k : ℕ`, `γ_{k+1}(h)` is the least nonnegative integer outside
  `forbiddenSet h k` (equations `(eq:F_r)` and `(eq:F)`, written without division by clearing `r`).
- (4) `lem:formulas`: for all `h ≥ 1`, `γ_0(h) = 0`, `γ_1(h) = 1`, `γ_2(h) = h + 1`,
  `γ_3(h) = h² + h + 1`, and `γ_4(h) = ⌊(h + 3) / 2⌋ * h² + ⌊(3h + 2) / 2⌋`.
- (5) `thm:g5 lower`: for all `h ≥ 1`, `h⁴ + 4 * h³ ≤ 8 * γ_5(h)`, i.e., `γ_5(h) ≥ h⁴/8 + h³/2`.
- (6) `thm:upper bound` and the decay remark in Section 6: using `alphaSeq` defined by
  `α_4 = 1/2`, `α_5 = 467214/10^6`, `α_6 = 382978/10^6`, `α_7 = 269877/10^6`, and the Section 6
  recurrence `α_{k+1} = α_k / 2 + (1 / (2^k k!)) ∑_{j=0}^{k-1} C(k-1, j) C(k, j) 2^j` for `k ≥ 7`,
  for every `k ≥ 4` there exists `C : ℝ` such that `γ_k(h) ≤ α_k * h^(k-1) + C * h^(k-2)` for all
  `h ≥ 1`; moreover `2^k * α_k` is uniformly bounded above, and `(2 - ε)^k * α_k → 0` for every
  `0 < ε < 2`.

Discrepancies noted in `arXiv:2312.10910`:
- The Abstract and Theorem 1.1 omit the `α_k / 2 +` term in the recurrence for `α_{k+1}` (`k ≥ 7`);
  Section 6 includes it, and the commented-out table value `α_8 = 0.165670` matches Section 6
  (`0.1656692...`), not `0.0307307...`.
- Section 6 prose writes `β_k ≤ α_k / 2` where the assumption `β_k ≥ α_k / 2` is used, and drops
  the `O(h^{k-1})` error inside the cutoff `m_k < h * β_k / α_k`.
- Lemma `lem:greedy forbiddens` states the interval `[h * a 0, h * a k]` without restricting to
  `a 0 = 0`; the shift-invariant upper bound is `f + (h - 1) * a 0 ≤ h * a k`.
- The remark in Section 6 writes `∀ ε > 0` for `(2 - ε)^k α_k = o(1)`, implicitly requiring
  `ε < 2` (or `ε < 4`).

Conventions mapped to Mathlib: `IsBhSet` matches the parent statement verbatim; `greedyBh h`
constructs `γ_k(h)` via `Nat.find` on `IsBhSet`; `alphaSeq` is valued in `ℚ` and cast to `ℝ`.
`Nat` division implements floor division (`⌊·⌋`).

Credit: @yhay81.

Not covered:
- The conjectural quasi-polynomial formula for `γ_5(h)` modulo `6` (Section 3,
  `γ_5(h) = h⁴/3 + O(h³)`) and all open problems in Section 7.
- The hypergeometric rewrite `₂F₁(1 - k, -k; 1; 2)` for the finite sum in `alphaSeq`.
- The intermediate inequality `(1 / (2k k!)) ∑_{j=0}^k C(k, j)²` in Section 6's remark.
- The fixed-`h` explicit polynomial upper bounds for `γ_k(2)`, `γ_k(3)`, and general
  `O_h(k^{2h-2})` derived from Lemma `lem:greedy forbiddens`.
- Computed tables for OEIS A365515 and A369819.
-/

namespace OMA.S_arxiv_2312_10910_c2

/-- `A ⊆ ℕ` is a `B_h`-set: two multisets of `h` elements of `A` with equal sums are equal. -/
def IsBhSet (h : ℕ) (A : Set ℕ) : Prop :=
  ∀ s t : Multiset ℕ, Multiset.card s = h → Multiset.card t = h →
    (∀ x ∈ s, x ∈ A) → (∀ x ∈ t, x ∈ A) → s.sum = t.sum → s = t

/-- Least integer `x > m` making `insert x S` a `B_h`-set, defaulting to `m + 1` if none exists. -/
noncomputable def nextBh (h : ℕ) (m : ℕ) (S : Set ℕ) : ℕ :=
  open scoped Classical in
  if hex : ∃ x : ℕ, m < x ∧ IsBhSet h (insert x S) then Nat.find hex else m + 1

/-- Pair `(γ_k(h), {γ_0(h), …, γ_k(h)})` constructed recursively by the greedy rule. -/
noncomputable def greedyBhPair (h : ℕ) : ℕ → ℕ × Set ℕ
  | 0 => (0, {0})
  | k + 1 =>
      let p := greedyBhPair h k
      let x := nextBh h p.1 p.2
      (x, insert x p.2)

/-- The `k`-th element `γ_k(h)` of the greedy `B_h`-set, starting `γ_0(h) = 0`. -/
noncomputable def greedyBh (h k : ℕ) : ℕ := (greedyBhPair h k).1

/-- The set `F^{(k)}` of nonnegative integers forbidden from `γ_{k+1}(h)` (eqs. `(eq:F_r)` and
`(eq:F)`), written without division by clearing the denominator `r`. -/
def forbiddenSet (h k : ℕ) : Set ℕ :=
  {x : ℕ | ∃ r : ℕ, 1 ≤ r ∧ r ≤ h ∧
    ∃ m m' : Fin k → ℕ,
      (∑ i, m i) ≤ h ∧ (∑ i, m' i) ≤ h - r ∧
      (r : ℤ) * (x : ℤ) = ∑ i, (greedyBh h (i.val + 1) : ℤ) * ((m i : ℤ) - (m' i : ℤ))}

/-- Explicit finite upper bound from Lemma `lem:greedy forbiddens` (terms with `M > h` vanish). -/
def greedyForbiddenBound (h k : ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc 1 (h - 1),
    ∑ M ∈ Finset.Icc 1 h,
      k.choose M * (k - M + h - r).choose (h - r) * (h.choose M - r.choose M)

/-- The upper-bound coefficient sequence `α_k` from Section 6 of `arXiv:2312.10910`. -/
def alphaSeq : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1 / 2
  | 5 => 467214 / 1000000
  | 6 => 382978 / 1000000
  | 7 => 269877 / 1000000
  | k + 1 =>
      alphaSeq k / 2 +
        (∑ j ∈ Finset.range k, (Nat.choose (k - 1) j * Nat.choose k j * 2 ^ j : ℚ)) /
          ((2 ^ k * Nat.factorial k : ℕ) : ℚ)

/-- Combined formalization of the main results of `arXiv:2312.10910` together with the parent
general lower bound. -/
theorem main :
    -- (0) Parent statement verbatim
    (∀ h k : ℕ, 1 ≤ h → 1 ≤ k → ∀ A : Set ℕ, IsBhSet h A →
      ∀ a : ℕ → ℕ, StrictMono a → a 0 = 0 → (∀ i ≤ k, a i ∈ A) →
      h ^ (k - 1) ≤ k.factorial * a k) ∧
    -- (1) Combinatorial lower bounds (Lemma combinatorics lower and Lemma combinatorics)
    (∀ h k : ℕ, 1 ≤ h → ∀ A : Set ℕ, IsBhSet h A →
      ∀ a : ℕ → ℕ, StrictMono a → (∀ i ≤ k, a i ∈ A) →
      (k + h).choose k - 1 ≤ h * (a k - a 0)) ∧
    (∀ h k : ℕ, 1 ≤ h → (k + h).choose k - 1 ≤ h * greedyBh h k) ∧
    -- (2) Finiteness and cardinality bound on forbidden extensions (Lemma greedy forbiddens)
    (∀ h k : ℕ, 1 ≤ h → ∀ A : Set ℕ, IsBhSet h A →
      ∀ a : ℕ → ℕ, StrictMono a → (∀ i ≤ k, a i ∈ A) →
      let S := {f : ℕ | a k < f ∧ ¬ IsBhSet h (insert f {y | ∃ i ≤ k, y = a i})}
      (∀ f ∈ S, a 0 ≤ f ∧ f + (h - 1) * a 0 ≤ h * a k) ∧
        S.Finite ∧ S.ncard ≤ greedyForbiddenBound h k) ∧
    (∀ h k : ℕ, 1 ≤ h → greedyBh h (k + 1) ≤ h * greedyBh h k + 1) ∧
    -- (3) Mex characterization of the greedy sequence (Lemma mex)
    (∀ h k : ℕ, 1 ≤ h →
      (∀ x < greedyBh h (k + 1), x ∈ forbiddenSet h k) ∧
        greedyBh h (k + 1) ∉ forbiddenSet h k) ∧
    -- (4) Exact formulas for gamma_0 through gamma_4 (Lemma formulas)
    (∀ h : ℕ, 1 ≤ h →
      greedyBh h 0 = 0 ∧
      greedyBh h 1 = 1 ∧
      greedyBh h 2 = h + 1 ∧
      greedyBh h 3 = h ^ 2 + h + 1 ∧
      greedyBh h 4 = ((h + 3) / 2) * h ^ 2 + (3 * h + 2) / 2) ∧
    -- (5) Nontrivial lower bound on gamma_5 (Theorem g5 lower)
    (∀ h : ℕ, 1 ≤ h → h ^ 4 + 4 * h ^ 3 ≤ 8 * greedyBh h 5) ∧
    -- (6) Nontrivial upper bounds on gamma_k for k >= 4 (Theorem upper bound, Section 6)
    (∀ k : ℕ, 4 ≤ k → ∃ C : ℝ, ∀ h : ℕ, 1 ≤ h →
      (greedyBh h k : ℝ) ≤ (alphaSeq k : ℝ) * (h : ℝ) ^ (k - 1) + C * (h : ℝ) ^ (k - 2)) ∧
    (∃ M : ℝ, ∀ k : ℕ, (2 : ℝ) ^ k * (alphaSeq k : ℝ) ≤ M) ∧
    (∀ ε : ℝ, 0 < ε → ε < 2 →
      Filter.Tendsto (fun k : ℕ => (2 - ε) ^ k * (alphaSeq k : ℝ))
        Filter.atTop (nhds 0)) := by sorry

end OMA.S_arxiv_2312_10910_c2
