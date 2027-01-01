-- corrects: arxiv-2405.12013
import Mathlib

/-!
# Fully graphic degree sequences and Erdős–Gallai characterizations

Source: https://arxiv.org/abs/2405.12013

Péter L. Erdős, István Miklós, and Lajos Soukup, *Fully graphic degree
sequences and P-stable degree sequences* (arXiv:2405.12013v2).

The parent formalization `arxiv-2405.12013` states only Theorem 3.1
(`th:JMS`), a sufficient range condition for all Erdős–Gallai inequalities
that is proved in the source itself rather than being an open problem.
This corrected edition preserves the parent statement verbatim as
conjunct (0) and states the full combinatorial Erdős–Gallai framework of
Sections 2, 3, and 4.2 of the paper, using 0-indexed sequences
`d : ℕ → ℕ` (matching the parent `d : ℕ → ℤ`), and resolving several
slips found in the v2 TeX source:

- Definition 2.3 (`df:simple`, line 270) prints `1 ≤ k ≤ n`, excluding
  `k = 0`; the even-sum primitive sequence `(2, 1, 1, 1, 1)` in
  `D(5, 6, 3, 1)` requires `k = 0, a = 2` (and `k = n` makes `n - 1 - k`
  negative). `IsPrimitive` uses the corrected range `0 ≤ k ≤ n - 1`, and
  conjunct (2f) exhibits the counterexample to `1 ≤ k ≤ n`.
- Lemma 2.6(1) (`lm:one-step`, lines 318–320) claims `D' = D + 1^{+ℓ}_{-m}`
  stays in `D(n, Σ, c₁, c₂)` for any `1 ≤ ℓ < m ≤ n` with `d_ℓ < c₁` and
  `d_m > c₂`, which can break the nonincreasing order; conjunct (2f)
  exhibits `(3, 2, 2, 2, 1)` with 0-indexed `ℓ = 1, m = 2` yielding
  `(3, 3, 1, 2, 1)`. Conjunct (2b) adds the boundary hypotheses
  `∀ i < ℓ, d i = c₁` and `∀ i > m, d i = c₂` (satisfied by the extremal
  indices used in Theorem 2.5(2)). The paper's Case 1 of Lemma 2.6(2)
  also relies on `d_m ≤ d_ℓ`, which follows from nonincreasingness.
- Lemma 2.9 (`th:surprise`, line 413) and Section 4.1 (line 686) write
  `φ_FG(n, c₂, c₁)` for the inequality defined as `φ_FG(n, c₁, c₂)` in
  eq. (eq:FG) (line 415). Conjunct (4) uses the eq. (eq:FG) argument order `phiFG n c₁ c₂`.
- Theorem 3.1 proof (`th:JMS`, lines 466, 470, 481, 485) contains the
  typographical slips `4nc_4`, `-4c_1c_2 - 4c_2`, `(n-k-2)c_2`, and
  `(n-ℓ-1)c_2`; the theorem itself holds and is preserved verbatim in (0).
- Theorem 3.4 proof (`th:GS`, lines 515, 537, 545) replaces `min(a, k)`
  by `a` in (eq:gs1) (when `k < a`, `4(S - c₁^2 - c₁) ≥ 1` still follows
  from `4S ≥ (2c₁ + 1)^2`), omits the factor `c₂` after `(n - k - 1)` in
  (eq:gs5), and (eq:gs6) needs `a ≤ k` (which fails when `k = c₁ - 1` and
  `a = c₁`); using `ℓ = k + 1` and `a ≤ c₁` yields the same discriminant
  bound and Remark 3.5 threshold stated in (6a)–(6c).
- Theorem 3.6 proof (`th:JMS2`, lines 593, 637–644) prints `c_k` for `c₂`
  in (eq:eg-kplus2), and its (eq:rhs2) and (eq:rhs2x) fail in the allowed
  range `c₂ ≤ k + 1 ≤ c₁` (conjunct (5b) gives even-sum witnesses inside
  `D[φ*_JMS]` at `n = 5, c₁ = 3, c₂ = 1, Σ = 6, k = 0` for (eq:rhs2) and
  `n = 7, c₁ = 3, c₂ = 1, Σ = 10, k = 1` for (eq:rhs2x)); handling
  `k + 1 ≤ c₂` via Proposition 2.2 and `k ≥ c₂` via
  `(1 - x)(2k - 2c₂ + x) ≥ 0` preserves Theorem 3.6 itself, stated in
  (5a).
- Lemmas 4.9 and 4.10 (`lm:dm_0_2` line 892, `lm:dm-3` line 908) print
  `2(1-2)` for `2(2-1)` and `1(1-0)` for `1(1-1)`; the statements hold for
  all `m ≥ 4` and are stated in (7).

Conventions:
- `egAt n d k` is `(EG_k)` from Definition 2.1 (`df:EG`) in 0-indexed
  form on `ℕ`: `∑_{i < k} d i ≤ k (k - 1) + ∑_{i < n - k} min (d (k + i)) k`.
- `HasEG n d` requires `egAt n d k` for all `1 ≤ k ≤ n`.
- `InDSeq n S c₁ c₂ d` requires `d` nonincreasing on `0..n-1`, values in
  `[c₂, c₁]`, and sum `S` (without restricting `S` to be even, so the
  universal statements apply in particular to all even-sum sequences).
- `legSeq n S c₁ c₂` is `LEG(n, Σ, c₁, c₂)` from Definition 2.4 (`df:MBLB`).
- `phiFG`, `jmsStar`, and `d0Seq` encode `φ_FG`, `φ*_JMS`, and `D_m`.

Not covered: the classical Erdős–Gallai theorem equating `HasEG` with
realizability by a simple graph, `P`-stability, the `P`-stability results of Section 4.1
(Theorems 4.1–4.4, Lemma 4.5, and Theorem 4.6) and the `P`-stability
conclusion of Theorem 4.7, and Sections 5–6 of the paper.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2405_12013_c2

/-- The `k`-th Erdős–Gallai inequality for a 0-indexed sequence `d : ℕ → ℕ` of length `n`. -/
def egAt (n : ℕ) (d : ℕ → ℕ) (k : ℕ) : Prop :=
  (∑ i ∈ Finset.range k, d i) ≤
    k * (k - 1) + ∑ i ∈ Finset.range (n - k), min (d (k + i)) k

/-- The Erdős–Gallai property (`EG_k` for all `1 ≤ k ≤ n`, Definition 2.1). -/
def HasEG (n : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → egAt n d k

/-- `d` is nonincreasing on indices `0, ..., n - 1`. -/
def IsNonInc (n : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ j → j < n → d j ≤ d i

/-- Membership in the bounded nonincreasing integer sequences with sum `S` (omitting evenness). -/
def InDSeq (n S c₁ c₂ : ℕ) (d : ℕ → ℕ) : Prop :=
  IsNonInc n d ∧ (∀ i < n, c₂ ≤ d i ∧ d i ≤ c₁) ∧ (∑ i ∈ Finset.range n, d i) = S

/-- Corrected primitive sequence predicate (`0 ≤ k ≤ n - 1`, Definition 2.3). -/
def IsPrimitive (n c₁ c₂ : ℕ) (d : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, k < n ∧ ∃ a : ℕ, c₂ ≤ a ∧ a ≤ c₁ ∧
    (∀ i < k, d i = c₁) ∧ d k = a ∧ (∀ i : ℕ, k < i → i < n → d i = c₂)

/-- The sequence `LEG(n, S, c₁, c₂)` of Definition 2.4 (`df:MBLB`). -/
def legSeq (n S c₁ c₂ : ℕ) (i : ℕ) : ℕ :=
  if c₁ = c₂ then c₁
  else
    let α := (S - n * c₂) / (c₁ - c₂)
    if i < α then c₁
    else if i = α then S - (α * c₁ + (n - 1 - α) * c₂)
    else c₂

/-- Strict lexicographic order on the first `n` entries. -/
def LexLT (n : ℕ) (d e : ℕ → ℕ) : Prop :=
  ∃ j < n, (∀ i < j, d i = e i) ∧ d j < e j

/-- One-step transfer `D + 1^{+ℓ}_{-m}` (0-indexed). -/
def bump (d : ℕ → ℕ) (l m i : ℕ) : ℕ :=
  if i = l then d l + 1 else if i = m then d m - 1 else d i

/-- The property `φ_FG(n, c₁, c₂)` of eq. (eq:FG) and Section 4.1. -/
def phiFG (n c₁ c₂ : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → c₁ * k ≤ k * (k - 1) + c₂ * (n - k) + 1

/-- The property `φ*_JMS(n, S, c₁, c₂)` of (P3) and Theorem 3.6 (`th:JMS2`). -/
def jmsStar (n S c₁ c₂ : ℕ) : Prop :=
  ((S : ℤ) - (n : ℤ) * (c₂ : ℤ)) * ((n : ℤ) * (c₁ : ℤ) - (S : ℤ)) ≤
    ((c₁ : ℤ) - (c₂ : ℤ)) *
      (((S : ℤ) - (n : ℤ) * (c₂ : ℤ)) * ((n : ℤ) - (c₁ : ℤ) - 1) +
        ((n : ℤ) * (c₁ : ℤ) - (S : ℤ)) * (c₂ : ℤ))

/-- The sequence `D_m = (m)_2 (3)_1 (1)_{2m-3}` from Section 4.2 eq. (eq:D_m). -/
def d0Seq (m i : ℕ) : ℕ :=
  if i < 2 then m else if i = 2 then 3 else 1

theorem main :
    -- (0) Parent statement (Theorem 3.1, th-JMS) verbatim
    (∀ (n : ℕ) (c₁ c₂ : ℤ) (d : ℕ → ℤ),
      0 ≤ c₂ → c₂ ≤ c₁ → c₁ < (n : ℤ) →
      (∀ i < n, c₂ ≤ d i ∧ d i ≤ c₁) →
      (c₁ - c₂ + 1) ^ 2 ≤ 4 * c₂ * ((n : ℤ) - c₁ - 1) →
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        (∑ i ∈ Finset.range k, d i) ≤
          (k : ℤ) * ((k : ℤ) - 1) +
            ∑ i ∈ Finset.range (n - k), min (d (k + i)) (k : ℤ)) ∧
    -- (1) Proposition 2.2 (th-trivi)
    (∀ (n c₁ c₂ : ℕ) (d : ℕ → ℕ),
      c₂ ≤ c₁ → c₁ < n →
      (∀ i < n, c₂ ≤ d i ∧ d i ≤ c₁) →
      ∀ k : ℕ, 1 ≤ k → k ≤ n → (k ≤ c₂ ∨ c₁ < k) → egAt n d k) ∧
    -- (2a) Theorem 2.5(1) (tm-SIMPLE)
    (∀ (n S c₁ c₂ : ℕ),
      1 ≤ n → c₂ ≤ c₁ → c₁ < n → n * c₂ ≤ S → S ≤ n * c₁ →
      InDSeq n S c₁ c₂ (legSeq n S c₁ c₂) ∧
        IsPrimitive n c₁ c₂ (legSeq n S c₁ c₂)) ∧
    -- (2b) Lemma 2.6 (lm-one-step) with corrected boundary hypotheses
    (∀ (n S c₁ c₂ : ℕ) (d : ℕ → ℕ) (l m : ℕ),
      InDSeq n S c₁ c₂ d → l < m → m < n → d l < c₁ → c₂ < d m →
      (∀ i < l, d i = c₁) → (∀ i : ℕ, m < i → i < n → d i = c₂) →
      InDSeq n S c₁ c₂ (bump d l m) ∧
        LexLT n d (bump d l m) ∧
        (HasEG n (bump d l m) → HasEG n d)) ∧
    -- (2c) Lemma 2.7 (lm-lexmax) uniqueness and lex-maximality
    (∀ (n S c₁ c₂ : ℕ) (d : ℕ → ℕ),
      InDSeq n S c₁ c₂ d →
      (IsPrimitive n c₁ c₂ d → ∀ i < n, d i = legSeq n S c₁ c₂ i) ∧
      ((∃ i < n, d i ≠ legSeq n S c₁ c₂ i) → LexLT n d (legSeq n S c₁ c₂))) ∧
    -- (2d) Theorem 2.5(2) (tm-SIMPLE)
    (∀ (n S c₁ c₂ : ℕ),
      1 ≤ n → c₂ ≤ c₁ → c₁ < n → n * c₂ ≤ S → S ≤ n * c₁ →
      (HasEG n (legSeq n S c₁ c₂) ↔ ∀ d : ℕ → ℕ, InDSeq n S c₁ c₂ d → HasEG n d)) ∧
    -- (2e) Corollary 2.8 (th-check-simple)
    (∀ (φ : ℕ → ℕ → ℕ → ℕ → Prop),
      (∀ (n S c₁ c₂ : ℕ) (d : ℕ → ℕ),
        c₂ ≤ c₁ → c₁ < n → φ n S c₁ c₂ → InDSeq n S c₁ c₂ d → HasEG n d) ↔
      (∀ (n S c₁ c₂ : ℕ),
        1 ≤ n → c₂ ≤ c₁ → c₁ < n → n * c₂ ≤ S → S ≤ n * c₁ →
        φ n S c₁ c₂ → HasEG n (legSeq n S c₁ c₂))) ∧
    -- (2f) Witnesses for Definition 2.3 (1 ≤ k ≤ n) and Lemma 2.6(1) slips
    ((let d : ℕ → ℕ := fun i => if i = 0 then 2 else 1
      InDSeq 5 6 3 1 d ∧ Even 6 ∧ IsPrimitive 5 3 1 d ∧
        ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5 ∧ ∃ a : ℕ, 1 ≤ a ∧ a ≤ 3 ∧
          (∀ i < k, d i = 3) ∧ (k < 5 → d k = a) ∧
          (∀ i : ℕ, k < i → i < 5 → d i = 1)) ∧
     (let d : ℕ → ℕ := fun i => if i = 0 then 3 else if i ≤ 3 then 2 else 1
      InDSeq 5 10 3 1 d ∧ Even 10 ∧ d 1 < 3 ∧ 1 < d 2 ∧
        ¬ IsNonInc 5 (bump d 1 2))) ∧
    -- (3) Theorem 3.2 (tm-TV+, Tripathi-Vijay)
    (∀ (n : ℕ) (d : ℕ → ℕ),
      IsNonInc n d → (∀ i < n, d i < n) →
      (HasEG n d ↔ ∀ k : ℕ, 1 ≤ k → k < n → d k < d (k - 1) → egAt n d k)) ∧
    -- (4) Lemma 2.9 (th-surprise) with corrected argument order phiFG n c₁ c₂
    (∀ (n c₁ c₂ : ℕ),
      c₂ ≤ c₁ → c₁ < n →
      (∀ (S : ℕ) (d : ℕ → ℕ), Even S → InDSeq n S c₁ c₂ d → HasEG n d) →
      phiFG n c₁ c₂) ∧
    -- (5a) Theorem 3.6 (th-JMS2)
    (∀ (n S c₁ c₂ : ℕ) (d : ℕ → ℕ),
      c₂ ≤ c₁ → c₁ < n → jmsStar n S c₁ c₂ → InDSeq n S c₁ c₂ d → HasEG n d) ∧
    -- (5b) Counterexamples to intermediate inequalities (eq-rhs2) and (eq-rhs2x) inside D[φ*_JMS]
    ((jmsStar 5 6 3 1 ∧ Even 6 ∧
        (1 : ℕ) ≤ 0 + 1 ∧ 0 + 1 ≤ 3 ∧
        (2 * (0 : ℚ) - 1 - 2) < ((1 / 2 : ℚ) * (2 * 0 + (1 / 2) - 3 - 1 - 1))) ∧
     (jmsStar 7 10 3 1 ∧ Even 10 ∧
        (1 : ℕ) ≤ 1 ∧ 1 ≤ 3 ∧ 1 + 1 ≤ 3 ∧
        (2 * (1 : ℚ) - 3 - 1) < ((1 / 2 : ℚ) * (2 * 1 - 3 - 1 + (1 / 2) - 1)))) ∧
    -- (6a) Theorem 3.4 (th-GS) exact threshold from eq. (eq-main-gs2)
    (∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ (n S c₁ c₂ : ℕ) (d : ℕ → ℕ),
        2 ≤ c₂ → c₂ ≤ c₁ → c₁ < n →
        (c₁ : ℝ) ^ 2 ≤ (1 - ε) * (S : ℝ) →
        (1 : ℝ) / (8 * (1 - Real.sqrt (1 - ε)) ^ 2) ≤ (n : ℝ) →
        InDSeq n S c₁ c₂ d → HasEG n d) ∧
    -- (6b) Remark 3.5 case 1 - ε = 1/9
    (∀ (n S c₁ c₂ : ℕ) (d : ℕ → ℕ),
      2 ≤ c₂ → c₂ ≤ c₁ → c₁ < n →
      (c₁ : ℝ) ^ 2 ≤ (1 / 9 : ℝ) * (S : ℝ) →
      InDSeq n S c₁ c₂ d → HasEG n d) ∧
    -- (6c) Theorem 3.4 (th-GS) almost fully graphic formulation
    (∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∃ N : ℕ, ∀ (n S c₁ c₂ : ℕ) (d : ℕ → ℕ),
        N ≤ n → 2 ≤ c₂ → 3 ≤ c₁ → c₂ ≤ c₁ → c₁ < n →
        (c₁ : ℝ) ^ 2 ≤ (1 - ε) * (S : ℝ) →
        InDSeq n S c₁ c₂ d → HasEG n d) ∧
    -- (7) Lemmas 4.8, 4.9, and 4.10 (lm-D_0_1, lm-dm_0_2, lm-dm-3) for D_m (m ≥ 4)
    (∀ m : ℕ, 4 ≤ m →
      InDSeq (2 * m) (4 * m) m 1 (d0Seq m) ∧
      Even (4 * m) ∧
      ¬ jmsStar (2 * m) (4 * m) m 1 ∧
      ((4 * (m : ℤ) - 1 * (2 * (m : ℤ))) * ((m : ℤ) * (2 * (m : ℤ)) - 4 * (m : ℤ)) -
          ((m : ℤ) - 1) *
            ((4 * (m : ℤ) - 1 * (2 * (m : ℤ))) * (2 * (m : ℤ) - (m : ℤ) - 1) +
              ((m : ℤ) * (2 * (m : ℤ)) - 4 * (m : ℤ)) * 1) =
        2 * (m : ℤ) ^ 2 - 6 * (m : ℤ)) ∧
      HasEG (2 * m) (d0Seq m) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 2 * m →
        (∑ i ∈ Finset.range k, d0Seq m i) ≤ k * (k - 1) + (2 * m - k) + 1)) := by sorry

end OMA.S_arxiv_2405_12013_c2
