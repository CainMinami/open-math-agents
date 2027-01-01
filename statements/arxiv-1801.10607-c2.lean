-- corrects: arxiv-1801.10607
import Mathlib

/-!
# Hypercube Packings and Coverings with Higher Dimensional Rooks

Source: https://arxiv.org/abs/1801.10607
Authors: Mehtaab Sawhney and David Stoner
Credit: @yhay81

This corrected edition expands `arxiv-1801.10607` from the single basic
sphere-packing bound (Theorem 2) to the core covering and packing theorems
across Sections 1 through 4 of the paper:

1. **Theorem 2 (`SpherePacking`):** the parent statement verbatim:
   `n ^ (k + 1) ≤ a_{n, k + 1, l} * (l * (n - 1) + 1)` and `a_{n, k + 1, l} ≤ n ^ k`.
2. **Theorem 3 (`Singleton`):** `b_{n, k, l} * l ≤ k * n ^ (k - 1)` for `1 ≤ l ≤ k`,
   and `c_{n, k, l} * C(l, 2) ≤ C(k, 2) * n ^ (k - 2)` for `2 ≤ l ≤ k`.
3. **Theorem 5 (`aexists`):** existence of the asymptotic limits
   `a_{k, l} = lim_{n → ∞} a_{n, k, l} / n ^ (k - 1)` and
   `b_{k, l} = lim_{n → ∞} b_{n, k, l} / n ^ (k - 1)` for `1 ≤ l ≤ k`.
4. **Theorem 6 (`cExists`):** existence of the asymptotic limit
   `c_{k, l} = lim_{n → ∞} c_{n, k, l} / n ^ (k - 2)` for `2 ≤ l ≤ k`.
5. **Theorem 7 (`KeyIdea`, amortized Rodemich bound):** for all `n ≥ 1`, `k ≥ 1`,
   and any set `S` of `N ≤ n ^ (k - 1)` full `k`-rooks in `H_{n, k}`, the number
   of covered points is at most `k * N * n - (k - 1) * N ^ 2 / n ^ (k - 2)`.
   (Stated for all `n ≥ 1`, strengthening the paper's sufficiently-large-`n` phrasing.)
6. **Theorem 8 and Corollary 10:** for `1 ≤ l ≤ k`, the limit `a_{k, l}` satisfies
   `2 / (l * (1 + √(1 - 4 * (l - 1) / (l ^ 2 * C(k, l))))) ≤ a_{k, l}`, and hence
   `a_{k, l} ≠ 1 / l` whenever `2 ≤ l ≤ k`.
7. **Theorem 11 (corrected) and Corollary 12:** the paper states
   `a_{k, l} ≤ ⌈f(k) / l⌉ / (f(k) - 1)` where `f(k)` is the largest prime power
   at most `k`, citing `a_{f(k), f(k)} = 1 / (f(k) - 1)`; in fact perfect Hamming
   1-covering codes give `a_{q + 1, q + 1} = 1 / q` when `q` is a prime power
   (the case `a_{7, 7} = 1 / 6` is flagged open in Section 5). This edition states
   the corrected prime bound `a_{k, l} ≤ ⌈(p + 1) / l⌉ / p` for every prime `p`
   with `p + 1 ≤ k` and `1 ≤ l ≤ k`, together with the corollary
   `lim_{k → ∞} a_{k, l} = 1 / l` for every `l ≥ 1`.
8. **Section 4 packing bounds:** `b_{k * t, t} = k` (`Theorem firstStep`),
   `b_{k, l} ≥ ⌊k / l⌋` (its Corollary), `b_{k, 2} = k / 2` for `k ≥ 2`,
   `c_{k, k} = 1` for `k ≥ 2`, and `c_{k, 2} = C(k, 2)` for `k ≥ 2`.

All definitions place at most one rook per lattice point of `Fin k → Fin n` via a
direction assignment `directions : (Fin k → Fin n) → Finset (Fin k)`. For
`0 < n` and `l ≤ k`, `aNum`, `bNum`, and `cNum` equal the exact `IsLeast` minimum
and `IsGreatest` maxima.

Not covered: the two explicit bounds on `a_{3, 2}` in Section 3 (namely
`(9 - 3√5) / 4 ≤ a_{3, 2} ≤ 1 / √2`), the case `c_{1, 1}` (paper assumes `l ≥ 2`
for `c_{k, l}`), and the open conjectures of Section 5. This docstring states
the theorems above and does not assert open conjectures.
-/

open Filter
open scoped Topology BigOperators

namespace OMA.S_arxiv_1801_10607_c2

/-- A rook at `x` with direction set `directions x` covers `x` itself and every
point obtained by changing one coordinate in `directions x`. -/
def CoversPoint {n k : ℕ} (directions : (Fin k → Fin n) → Finset (Fin k))
    (x y : Fin k → Fin n) : Prop :=
  y = x ∨ ∃ i ∈ directions x, ∃ a, y = Function.update x i a

/-- A covering places at most one `l`-rook per point so that every point is covered. -/
def Covers {n k : ℕ} (l : ℕ) (S : Finset (Fin k → Fin n))
    (directions : (Fin k → Fin n) → Finset (Fin k)) : Prop :=
  (∀ x ∈ S, (directions x).card = l) ∧
    ∀ y, ∃ x ∈ S, CoversPoint directions x y

/-- A 1-packing places at most one `l`-rook per point so that no rook attacks another. -/
def Packing1 {n k : ℕ} (l : ℕ) (S : Finset (Fin k → Fin n))
    (directions : (Fin k → Fin n) → Finset (Fin k)) : Prop :=
  (∀ x ∈ S, (directions x).card = l) ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ CoversPoint directions x y

/-- A 2-packing places at most one `l`-rook per point so that no two rooks attack
the same point. -/
def Packing2 {n k : ℕ} (l : ℕ) (S : Finset (Fin k → Fin n))
    (directions : (Fin k → Fin n) → Finset (Fin k)) : Prop :=
  (∀ x ∈ S, (directions x).card = l) ∧
    ∀ x ∈ S, ∀ y ∈ S, ∀ z, CoversPoint directions x z → CoversPoint directions y z → x = y

/-- Minimum size `a_{n, k, l}` of an `l`-rook covering of `H_{n, k}`. -/
noncomputable def aNum (n k l : ℕ) : ℕ :=
  sInf {m | ∃ S directions, Covers (n := n) (k := k) l S directions ∧ S.card = m}

/-- Maximum size `b_{n, k, l}` of an `l`-rook 1-packing of `H_{n, k}`. -/
noncomputable def bNum (n k l : ℕ) : ℕ :=
  sSup {m | ∃ S directions, Packing1 (n := n) (k := k) l S directions ∧ S.card = m}

/-- Maximum size `c_{n, k, l}` of an `l`-rook 2-packing of `H_{n, k}`. -/
noncomputable def cNum (n k l : ℕ) : ℕ :=
  sSup {m | ∃ S directions, Packing2 (n := n) (k := k) l S directions ∧ S.card = m}

/-- The set of points in `H_{n, k}` covered by full `k`-rooks placed at `S`. -/
noncomputable def coveredByFull {n k : ℕ} (S : Finset (Fin k → Fin n)) :
    Finset (Fin k → Fin n) := by
  classical
  exact Finset.univ.filter fun y =>
    ∃ x ∈ S, CoversPoint (fun _ => Finset.univ) x y

/-- Core proved theorems of Sawhney and Stoner (arXiv:1801.10607) on hypercube
coverings and packings with higher-dimensional rooks. -/
theorem main :
    (∀ n k l : ℕ, 0 < n → 0 < l → l ≤ k + 1 →
      ∃ m : ℕ, IsLeast {m | ∃ S directions, Covers (n := n) (k := k + 1) l S directions ∧
        S.card = m} m ∧
        n ^ (k + 1) ≤ m * (l * (n - 1) + 1) ∧ m ≤ n ^ k) ∧
    (∀ n k l : ℕ, 0 < n → 0 < l → l ≤ k →
      (∃ m : ℕ, IsGreatest {m | ∃ S directions, Packing1 (n := n) (k := k) l S directions ∧
        S.card = m} m ∧ m * l ≤ k * n ^ (k - 1)) ∧
      (2 ≤ l → ∃ m : ℕ, IsGreatest {m | ∃ S directions, Packing2 (n := n) (k := k) l S directions ∧
        S.card = m} m ∧ m * l.choose 2 ≤ k.choose 2 * n ^ (k - 2))) ∧
    (∀ k l : ℕ, 0 < l → l ≤ k →
      (∃ a : ℝ, Tendsto (fun n : ℕ => (aNum n k l : ℝ) / (n : ℝ) ^ (k - 1)) atTop (𝓝 a)) ∧
      (∃ b : ℝ, Tendsto (fun n : ℕ => (bNum n k l : ℝ) / (n : ℝ) ^ (k - 1)) atTop (𝓝 b))) ∧
    (∀ k l : ℕ, 2 ≤ l → l ≤ k →
      ∃ c : ℝ, Tendsto (fun n : ℕ => (cNum n k l : ℝ) / (n : ℝ) ^ (k - 2)) atTop (𝓝 c)) ∧
    (∀ (n k : ℕ) (S : Finset (Fin k → Fin n)), 0 < n → 0 < k → S.card ≤ n ^ (k - 1) →
      ((coveredByFull S).card : ℝ) ≤
        (k : ℝ) * (S.card : ℝ) * (n : ℝ) -
          ((k - 1 : ℕ) : ℝ) * (S.card : ℝ) ^ 2 / (n : ℝ) ^ (k - 2)) ∧
    (∀ k l : ℕ, 0 < l → l ≤ k → ∀ a : ℝ,
      Tendsto (fun n : ℕ => (aNum n k l : ℝ) / (n : ℝ) ^ (k - 1)) atTop (𝓝 a) →
      2 / ((l : ℝ) * (1 + Real.sqrt (1 - 4 * ((l : ℝ) - 1) /
        ((l : ℝ) ^ 2 * (k.choose l : ℝ))))) ≤ a ∧
      (2 ≤ l → a ≠ 1 / (l : ℝ))) ∧
    ((∀ k l p : ℕ, 0 < l → l ≤ k → p.Prime → p + 1 ≤ k → ∀ a : ℝ,
      Tendsto (fun n : ℕ => (aNum n k l : ℝ) / (n : ℝ) ^ (k - 1)) atTop (𝓝 a) →
      a ≤ (((p + 1 + l - 1) / l : ℕ) : ℝ) / (p : ℝ)) ∧
    (∀ l : ℕ, 0 < l → ∀ f : ℕ → ℝ,
      (∀ k : ℕ, l ≤ k →
        Tendsto (fun n : ℕ => (aNum n k l : ℝ) / (n : ℝ) ^ (k - 1)) atTop (𝓝 (f k))) →
      Tendsto f atTop (𝓝 (1 / (l : ℝ))))) ∧
    ((∀ k t : ℕ, 0 < k → 0 < t →
      Tendsto (fun n : ℕ => (bNum n (k * t) t : ℝ) / (n : ℝ) ^ (k * t - 1)) atTop (𝓝 (k : ℝ))) ∧
    (∀ k l : ℕ, 0 < l → l ≤ k → ∀ b : ℝ,
      Tendsto (fun n : ℕ => (bNum n k l : ℝ) / (n : ℝ) ^ (k - 1)) atTop (𝓝 b) →
      ((k / l : ℕ) : ℝ) ≤ b) ∧
    (∀ k : ℕ, 2 ≤ k →
      Tendsto (fun n : ℕ => (bNum n k 2 : ℝ) / (n : ℝ) ^ (k - 1)) atTop (𝓝 ((k : ℝ) / 2)))) ∧
    (∀ k : ℕ, 2 ≤ k →
      Tendsto (fun n : ℕ => (cNum n k k : ℝ) / (n : ℝ) ^ (k - 2)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => (cNum n k 2 : ℝ) / (n : ℝ) ^ (k - 2)) atTop (𝓝 ((k.choose 2 : ℕ) : ℝ))) := by
  sorry

end OMA.S_arxiv_1801_10607_c2
