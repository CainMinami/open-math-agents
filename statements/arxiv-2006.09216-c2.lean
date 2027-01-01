-- corrects: arxiv-2006.09216
import Mathlib

/-!
# Gordon-type partition identities and the `r = 2, 3` cases of Afsharijoo's conjecture

Source: https://arxiv.org/abs/2006.09216 (Pooneh Afsharijoo, *Looking for a new version of
Gordon's identities*).

This corrects `arxiv-2006.09216`, which stated only Theorem 4.1 (the `r = 2` refined identity
with smallest part greater than `m + k - i`) and omitted both Gordon's identities (`Theorem 1.1`)
and the paper's main new-part Gordon identity for `r = 3` (`Theorem 6.1`, `\label{r3}`).

What is stated here:
1. **Parent Theorem 4.1 verbatim:** for all `n, m ≥ 0`, `k ≥ 1`, and `i ∈ {1, 2}`,
   `c k i m n = b k i m n`, where `c k i m n` counts partitions of `n` into `m` parts all
   greater than `m + k - i`, and `b k i m n` counts partitions of `n` into `m` parts all at
   least `k`, at most `i - 1` parts equal to `k`, and no equal or consecutive parts.
2. **Gordon's identities (`Theorem 1.1`) for all `r ≥ 2`, `1 ≤ i ≤ r`, `n ≥ 0`:**
   `B r i n = A r i n`, where `B r i n` counts partitions `λ_1 ≥ ... ≥ λ_s` of `n` with
   `λ_j - λ_{j + r - 1} ≥ 2` and at most `i - 1` parts equal to `1`, and `A r i n` counts
   partitions of `n` into parts not congruent to `0, ±i (mod 2r + 1)`.
3. **Afsharijoo's new-part Gordon identities for `r = 2` and `r = 3` (`Theorem 6.1`):**
   using the recursive `(i, ℓ)`-new parts `p_{i, ℓ}(Λ)` of Definition 5.1 (for `1 ≤ ℓ ≤ r - 1`)
   and Remark 5.3 (defining `p_{i, r}`), letting `cNew r i m n` count partitions of `n` into `m`
   parts with at most `i - 1` parts equal to `1` (omitted in the prose of Remark 5.3 and
   Theorem 6.1, included in Conjecture 5.2 and used in Theorem 6.1's proof) and `p_{i, r} = 0`
   (equivalently, `N_i < r - 1`, or `N_i = r - 1` and `m ≤ ∑_{j=1}^{r-1} p_{i, j} - (r - i)`),
   states `cNew r i m n = bGen r i m n` for all `r ∈ {2, 3}`, `1 ≤ i ≤ r`, `m, n ≥ 0`, and
   hence `CNew r i n = B r i n = A r i n` for all `n ≥ 0`.

Not covered: the general-`r` new-part identity `CNew r i n = B r i n` for `r ≥ 4` (Conjecture 5.2
of the paper, open in this source) and the graded-algebra Hilbert–Poincaré series interpretation
of `C_{r, i}(n)` (Sections 2, 3, and 5; Proposition 5.4) and the analytic forms (Sections 7 and 8).

Formalization notes: parent `statements/arxiv-2006.09216.lean` carries no `@handle` credit line.
Partitions are `Nat.Partition n`, sorted descending via `p.parts.sort (· ≥ ·)`.
Credit: @yhay81
-/

namespace OMA.S_arxiv_2006_09216_c2

/-- Parent `c k i m n`: partitions of `n` into exactly `m` parts, each greater than `m + k - i`. -/
def c (k i m n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : n.Partition =>
    Multiset.card p.parts = m ∧ ∀ x ∈ p.parts, m + k - i < x)).card

/-- Parent `b k i m n`: partitions of `n` into exactly `m` parts, all at least `k`,
at most `i - 1` parts equal to `k`, and no two parts equal or consecutive. -/
def b (k i m n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : n.Partition =>
    Multiset.card p.parts = m ∧ (∀ x ∈ p.parts, k ≤ x) ∧ p.parts.count k ≤ i - 1 ∧
      p.parts.Nodup ∧ ∀ x ∈ p.parts, x + 1 ∉ p.parts)).card

/-- Descending list of parts of a partition. -/
def partsDesc {n : ℕ} (p : n.Partition) : List ℕ := p.parts.sort (· ≥ ·)

/-- 1-based lookup into a list, returning `0` out of bounds (`j = 0` or `j > lam.length`). -/
def getPart (lam : List ℕ) (j : ℕ) : ℕ :=
  if h : 1 ≤ j ∧ j ≤ lam.length then lam[j - 1]'(by omega) else 0

/-- Returns `(p_{i, ℓ}(lam), ∑_{j=1}^ℓ p_{i, j}(lam))` for `ℓ ≥ 1` (and `(0, 0)` at `ℓ = 0`),
stopping at `0` once any new part vanishes (Definition 5.1). -/
def newPartAux (i : ℕ) (lam : List ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 =>
    let v := getPart lam lam.length
    (v, v)
  | ℓ + 2 =>
    let prev := newPartAux i lam (ℓ + 1)
    if prev.1 = 0 then (0, prev.2)
    else
      let idx := if ℓ + 2 ≤ i then lam.length - prev.2 else lam.length + (ℓ + 2) - i - prev.2
      let v := if prev.2 ≤ (if ℓ + 2 ≤ i then lam.length else lam.length + (ℓ + 2) - i)
               then getPart lam idx else 0
      (v, prev.2 + v)

/-- The `(i, ℓ)`-new part `p_{i, ℓ}(lam)` (Definition 5.1). -/
def newPart (i : ℕ) (lam : List ℕ) (ℓ : ℕ) : ℕ := (newPartAux i lam ℓ).1

/-- General Gordon condition on a descending list: `λ_j - λ_{j + r - 1} ≥ 2` and at most `i - 1`
parts equal to `1`. -/
def isGordonB (r i : ℕ) (lam : List ℕ) : Prop :=
  lam.count 1 ≤ i - 1 ∧
  ∀ j : Fin lam.length, (h : j.val + (r - 1) < lam.length) →
    lam[j.val + (r - 1)]'h + 2 ≤ lam[j.val]'j.isLt

instance (r i : ℕ) (lam : List ℕ) : Decidable (isGordonB r i lam) := by
  unfold isGordonB; infer_instance

/-- Refined Gordon count `bGen r i m n`. -/
def bGen (r i m n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : n.Partition =>
    Multiset.card p.parts = m ∧ isGordonB r i (partsDesc p))).card

/-- Gordon count `B r i n`. -/
def B (r i n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : n.Partition => isGordonB r i (partsDesc p))).card

/-- Gordon congruence count `A r i n`: partitions of `n` into parts `≢ 0, ±i (mod 2r + 1)`. -/
def A (r i n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : n.Partition =>
    ∀ x ∈ p.parts, x % (2 * r + 1) ≠ 0 ∧ x % (2 * r + 1) ≠ i % (2 * r + 1) ∧
      x % (2 * r + 1) ≠ (2 * r + 1 - i % (2 * r + 1)) % (2 * r + 1))).card

/-- Refined Afsharijoo count `cNew r i m n`: partitions of `n` into `m` parts with at most
`i - 1` parts equal to `1` and `p_{i, r} = 0`. -/
def cNew (r i m n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : n.Partition =>
    Multiset.card p.parts = m ∧ p.parts.count 1 ≤ i - 1 ∧ newPart i (partsDesc p) r = 0)).card

/-- Afsharijoo count `CNew r i n`. -/
def CNew (r i n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : n.Partition =>
    p.parts.count 1 ≤ i - 1 ∧ newPart i (partsDesc p) r = 0)).card

theorem main :
    (∀ n m k i : ℕ, 1 ≤ k → (i = 1 ∨ i = 2) → c k i m n = b k i m n) ∧
    (∀ r i n : ℕ, 2 ≤ r → 1 ≤ i → i ≤ r → B r i n = A r i n) ∧
    (∀ r i m n : ℕ, (r = 2 ∨ r = 3) → 1 ≤ i → i ≤ r → cNew r i m n = bGen r i m n) ∧
    (∀ r i n : ℕ, (r = 2 ∨ r = 3) → 1 ≤ i → i ≤ r → CNew r i n = B r i n ∧ B r i n = A r i n) := by
  sorry

end OMA.S_arxiv_2006_09216_c2
