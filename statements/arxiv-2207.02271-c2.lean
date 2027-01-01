-- corrects: arxiv-2207.02271
import Mathlib

/-!
# Maximum size of a triangle-free graph with bounded maximum degree and matching number

Source: https://arxiv.org/abs/2207.02271
(Milad Ahanjideh, Tınaz Ekim, and Mehmet Akif Yıldız, *Maximum size of a triangle-free
graph with bounded maximum degree and matching number*, 2022.)

Parent issue: The parent statement `statements/arxiv-2207.02271.lean` (flagged 2026-12-13,
citing PR #118594; open PR #148441 touches only `proofs/arxiv-2207.02271.lean`; the parent
file carries no `Credit:` header) states only Theorem 4.1 (`thm:case-d-1`, `f_△(1, m) = m`),
whose proof is a one-line observation on graphs of maximum degree at most one. It omits the
paper's main results determining `f_△(d, m)` (shared per-section counter: Theorems 3.3, 3.4,
4.7, 4.9, 4.10, and 5.1, together with the bounds on `Z(d)` in Lemmas 4.5 and 4.6).

What is stated here (in `theorem main`):
1. Parent statement (Theorem 4.1) verbatim: for every `m : ℕ`, among finite triangle-free
   graphs of maximum degree at most `1` and matching number at most `m`, the maximum number
   of edges is `m`, attained on `Fin m × Bool`.
2. Theorem 3.3 (`thm:case-d-greater-m`): for all `1 ≤ m < d`, `f_△(d, m) = d * m`.
3. Theorem 3.4 (`thm:case-d-d`): `f_△(1, 1) = 1`, and for all `d ≥ 2`, `f_△(d, d) = d^2 + 1`.
4. Lemmas 4.5 (`lem:smaller-Z(d)-values`) and 4.6 (`lem:lower-bound-Z(d)`), plus `Z 6 = 7`
   for `Z(d)` (minimum matching number of a nonempty finite triangle-free factor-critical
   almost `d`-regular graph): `Z 2 = 2`, `Z 3 = 3`, `Z 4 = 5`, `Z 5 = 6`, `Z 6 = 7`; for all
   even `d ≥ 2`, `Z d = 5 * d / 4`; and for all odd `d ≥ 3`,
   `5 * (d - 1) / 4 ≤ Z d ≤ 5 * (d + 1) / 4`.
5. Theorem 4.7 (`thm:5d-over-4-case`): for all `d ≥ 2` and `Z d ≤ m < 2 * d`,
   `f_△(d, m) = d * m + d / 2`.
6. Theorem 5.1 (`thm:ALL-IN-ONE`, also covering Theorem 4.9 `thm:d123` for `d ∈ {2, 3}` and
   Theorem 4.10 `thm:d4567` for `d ∈ {4, 5, 6}`): for all `d ≥ 2` and `m ≥ 1` satisfying
   `m ≤ d ∨ d ≤ 6 ∨ (Z d ≤ m ∧ m < 2 * d)`, with `k = m / Z d` and `r = m % Z d`,
   `f_△(d, m) = d * m + k * (d / 2)` if `r < d`, and
   `f_△(d, m) = d * m + k * (d / 2) + r - d + 1` if `r ≥ d`.

Conventions: `IsMaxEdges d m f` states both that every finite triangle-free graph `G` with
`Δ(G) ≤ d` and `ν(G) ≤ m` has `|E(G)| ≤ f` and that some finite `SimpleGraph (Fin n)` attains
`|E(G)| = f`. `IsAlmostReg G d` means `d`-regular for even `d`, and one vertex of degree
`d - 1` with all other vertices of degree `d` for odd `d`. In `Z d`, `0 < n` excludes the
vacuous empty graph (and for `d ≥ 2`, `IsFactorCritical` forces `G` to be connected of odd
order `2 * matchNum G + 1`).

Not covered: the paper's three open conjectures (for `7 ≤ d < m < Z(d)` and for odd `d ≥ 21`),
the integer-programming reformulation and its structural propositions conditional on the
conjectures, the comparison `h_△(d, m) = f_GEN(d, m) - f_△(d, m)`, and the paper's minor
remark on the extremal-graph decomposition when `r > d` (which requires `r - d` extra
`d`-stars alongside `k` copies of `C_d` and `A_d`).

Credit: @yhay81
-/

namespace OMA.S_arxiv_2207_02271_c2

/-- Parent admissibility condition for `Δ ≤ 1` and `ν ≤ m` (verbatim). -/
def admissible {V : Type} (G : SimpleGraph V) (m : ℕ) : Prop :=
  G.CliqueFree 3 ∧
  (∀ v a b, G.Adj v a → G.Adj v b → a = b) ∧
  ∀ M : G.Subgraph, M.IsMatching → M.edgeSet.ncard ≤ m

/-- Admissibility for triangle-free graphs with maximum degree `≤ d` and matching number `≤ m`. -/
def admissibleD {V : Type} (G : SimpleGraph V) (d m : ℕ) : Prop :=
  G.CliqueFree 3 ∧
  (∀ v : V, {w | G.Adj v w}.ncard ≤ d) ∧
  ∀ M : G.Subgraph, M.IsMatching → M.edgeSet.ncard ≤ m

/-- `f` equals `f_△(d, m)`: the exact maximum edge count among finite admissible graphs. -/
def IsMaxEdges (d m f : ℕ) : Prop :=
  (∀ (V : Type) [Finite V] (G : SimpleGraph V), admissibleD G d m → G.edgeSet.ncard ≤ f) ∧
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), admissibleD G d m ∧ G.edgeSet.ncard = f

/-- Matching number `ν(G)` of a graph `G`. -/
noncomputable def matchNum {V : Type} (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k}

/-- `G` is factor-critical if deleting any single vertex leaves a graph with a perfect matching. -/
def IsFactorCritical {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = {v}ᶜ

/-- `G` is (almost) `d`-regular: `d`-regular if `d` is even, or one vertex of degree `d - 1`
and all others of degree `d` if `d` is odd. -/
def IsAlmostReg {V : Type} (G : SimpleGraph V) (d : ℕ) : Prop :=
  if Even d then
    ∀ v : V, {w | G.Adj v w}.ncard = d
  else
    ∃ v : V, {w | G.Adj v w}.ncard = d - 1 ∧ ∀ u : V, u ≠ v → {w | G.Adj u w}.ncard = d

/-- `Z(d)`: minimum matching number of a nonempty finite triangle-free factor-critical
(almost) `d`-regular graph. -/
noncomputable def Z (d : ℕ) : ℕ :=
  sInf {ν : ℕ | ∃ (n : ℕ), 0 < n ∧ ∃ G : SimpleGraph (Fin n),
    G.CliqueFree 3 ∧ IsFactorCritical G ∧ IsAlmostReg G d ∧ matchNum G = ν}

theorem main :
    (∀ m : ℕ,
      (∀ (V : Type) [Finite V] (G : SimpleGraph V),
        admissible G m → G.edgeSet.ncard ≤ m) ∧
      ∃ G : SimpleGraph (Fin m × Bool), admissible G m ∧ G.edgeSet.ncard = m) ∧
    (∀ d m : ℕ, 1 ≤ m → m < d → IsMaxEdges d m (d * m)) ∧
    (IsMaxEdges 1 1 1 ∧ ∀ d : ℕ, 2 ≤ d → IsMaxEdges d d (d ^ 2 + 1)) ∧
    (Z 2 = 2 ∧ Z 3 = 3 ∧ Z 4 = 5 ∧ Z 5 = 6 ∧ Z 6 = 7 ∧
      (∀ d : ℕ, 2 ≤ d → Even d → Z d = 5 * d / 4) ∧
      (∀ d : ℕ, 3 ≤ d → Odd d → 5 * (d - 1) / 4 ≤ Z d ∧ Z d ≤ 5 * (d + 1) / 4)) ∧
    (∀ d m : ℕ, 2 ≤ d → Z d ≤ m → m < 2 * d → IsMaxEdges d m (d * m + d / 2)) ∧
    (∀ d m : ℕ, 2 ≤ d → 1 ≤ m → (m ≤ d ∨ d ≤ 6 ∨ (Z d ≤ m ∧ m < 2 * d)) →
      let k := m / Z d
      let r := m % Z d
      IsMaxEdges d m
        (if r < d then d * m + k * (d / 2) else d * m + k * (d / 2) + r - d + 1)) := by
  sorry

end OMA.S_arxiv_2207_02271_c2
