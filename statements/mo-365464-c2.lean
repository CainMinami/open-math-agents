-- corrects: mo-365464
import Mathlib

/-!
Graph chromatic numbers defined by interactive proof, https://mathoverflow.net/questions/365464
Credit: @Harry-Jing

What the source asks. For a finite graph `G` and a real `p` with `0 ≤ p ≤ 1`, take the smallest `n`
for which some probability distribution on the maps `c : V(G) → {1, ..., n}` satisfies
`P(c(x) ≠ c(y)) ≥ p` for every edge `xy`; or equivalently, for a given `n`, take the supremum of the
thresholds `p` that `n` colours allow. Does this number have a standard name, and is it discussed
somewhere in the literature?

What this edition states (the question itself, in the classical, unweighted form that the post
condenses it to). The answer is yes, and a theorem can express it only as an identification of the
post's number with the published one, which is what `main` does, for every finite graph with at least
one edge and every number of colours. The supremum threshold for `n` colours is the parameter
`s(K_n, G)` of Färnqvist, Jonsson and Thapper, and it is the reciprocal of `χ_{K_n}(G)`, the
fractional covering number of `G` by `K_n`-cuts of Engström, Färnqvist, Jonsson and Thapper, Graph
homomorphisms, circular colouring, and fractional covering by H-cuts, https://arxiv.org/abs/0904.4600
(formula (1) for `s`, Definition 4.1 for `χ_H`, formula (12) for `χ_H(G) = 1 / s(H, G)`). For `n = 2`
this is the fractional cut-covering number `x(G)` of Šámal, https://arxiv.org/abs/0911.2589 .
Consequently the post's chromatic number with threshold `p` is the least `n` with `p ≤ s(K_n, G)`, and the least
`n ≥ 2` with `χ_{K_n}(G) ≤ 1 / p`.

Whose result. The relation `χ_H(G) = 1 / s(H, G)` is theirs (linear programming duality). Nobody in
the thread gives this answer (the one reply suggests a new name); the identification of the post's
number with these parameters is made here.

What the earlier statement got wrong. It said that the request for a name and for literature was left
out, and proved seven facts about the number instead (values at `p = 0` and `p = 1`, complete graphs,
odd cycles, and so on), none of which mentions a notion from the literature.

What is NOT covered. The quantum variant, the variant with Popescu-Rohrlich boxes and the variant with
a different threshold on each edge, for which the post asks the same question; and of course no
theorem can say whether a name is standard.

Conventions. Colours are `Fin n`, `K_n` is the complete graph `⊤` on `Fin n`. Edges are elements of
`Sym2`, as in `SimpleGraph.edgeSet`. The weights in the definition of `s` are nonnegative reals (the
paper takes rational weights, which gives the same infimum), and only weighted graphs with a
nonzero denominator are considered. A graph without edges is excluded: there every threshold is
reached and the quotients that define `s` and `1 / χ` are void. For `n = 1` a graph with an edge has no
covering by `K_1`-cuts, hence the condition `2 ≤ n` wherever `χ_{K_n}` occurs.
-/

namespace OMA.S_mo_365464_c2

universe u v w

open Classical in
/-- `G` is interactively `n`-colorable with threshold `p`: there is a probability distribution `μ`
on the set of all maps `c : V → Fin n` such that for every edge `xy` of `G` the probability of
`c x ≠ c y` is at least `p`. -/
def IsInteractivelyColorable {V : Type u} [Fintype V] (G : SimpleGraph V) (n : ℕ) (p : ℝ) : Prop :=
  ∃ μ : (V → Fin n) → ℝ, (∀ c, 0 ≤ μ c) ∧ ∑ c, μ c = 1 ∧
    ∀ x y : V, G.Adj x y → p ≤ ∑ c with c x ≠ c y, μ c

/-- The number the post asks about: the smallest `n` such that `G` is interactively `n`-colorable
with threshold `p`. -/
noncomputable def interactiveChromaticNumber {V : Type u} [Fintype V] (G : SimpleGraph V) (p : ℝ) :
    ℕ :=
  sInf {n : ℕ | IsInteractivelyColorable G n p}

/-- The equivalent form in the post: the supremum of the `p` in `[0, 1]` for which `G` is
interactively `n`-colorable with threshold `p`, for a given `n`. -/
noncomputable def maxThreshold {V : Type u} [Fintype V] (G : SimpleGraph V) (n : ℕ) : ℝ :=
  sSup {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ IsInteractivelyColorable G n p}

open Classical in
/-- `mc_M(H, ω)`, the optimum of the problem MAX `M`-COL on the edge-weighted graph `(H, ω)`: the
largest total weight of a subgraph `H'` of `H` that has a homomorphism to `M`. For `M = K_n` it is the
weight of a largest `n`-cut. -/
noncomputable def maxColorableWeight {A : Type v} {W : Type w} [Fintype W] (M : SimpleGraph A)
    (H : SimpleGraph W) (ω : Sym2 W → ℝ) : ℝ :=
  sSup {t : ℝ | ∃ H' : SimpleGraph W, H' ≤ H ∧ Nonempty (H' →g M) ∧
    t = ∑ e : Sym2 W with e ∈ H'.edgeSet, ω e}

/-- The parameter `s(M, N)` of Färnqvist, Jonsson and Thapper: the infimum of
`mc_M(H, ω) / mc_N(H, ω)` over all finite graphs `H` with nonnegative edge weights `ω` (for which the
denominator is not zero). -/
noncomputable def separation {A : Type v} {B : Type u} (M : SimpleGraph A) (N : SimpleGraph B) : ℝ :=
  sInf {r : ℝ | ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (ω : Sym2 W → ℝ),
    (∀ e, 0 ≤ ω e) ∧ 0 < maxColorableWeight N H ω ∧
      r = maxColorableWeight M H ω / maxColorableWeight N H ω}

/-- An `H`-cut in `G`: the set of the edges of `G` that some vertex map `f : V(G) → V(H)` sends to
edges of `H`. For `H = K_n` these are the `n`-cuts. -/
def IsHCut {B : Type v} {V : Type u} (H : SimpleGraph B) (G : SimpleGraph V) (X : Set (Sym2 V)) :
    Prop :=
  ∃ f : V → B, X = {e | e ∈ G.edgeSet ∧ e.map f ∈ H.edgeSet}

/-- `χ_H(G)`, the fractional covering number of `G` by `H`-cuts: the infimum of `N / k` over all
`H`-cut `N/k`-covers of `G`, that is, collections `X_1, ..., X_N` of `H`-cuts in `G` such that every
edge of `G` is in at least `k` of them. -/
noncomputable def cutCoveringNumber {B : Type v} {V : Type u} (H : SimpleGraph B)
    (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∃ N k : ℕ, 0 < k ∧ r = (N : ℝ) / k ∧ ∃ X : Fin N → Set (Sym2 V),
    (∀ i, IsHCut H G (X i)) ∧ ∀ e ∈ G.edgeSet, k ≤ {i : Fin N | e ∈ X i}.ncard}

/-- For every finite graph `G` with at least one edge: the best threshold for `n` colours is attained
and equals `s(K_n, G)`, and `1 / χ_{K_n}(G)` when `n ≥ 2`; and for `0 < p ≤ 1` the interactive
chromatic number of `G` with threshold `p` is the least `n` with `p ≤ s(K_n, G)`, and the least
`n ≥ 2` with `χ_{K_n}(G) ≤ 1 / p`. -/
theorem main : ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G ≠ ⊥ →
    (∀ n : ℕ, 1 ≤ n →
      IsInteractivelyColorable G n (maxThreshold G n) ∧
      maxThreshold G n = separation (⊤ : SimpleGraph (Fin n)) G ∧
      (2 ≤ n → maxThreshold G n = 1 / cutCoveringNumber (⊤ : SimpleGraph (Fin n)) G)) ∧
    (∀ p : ℝ, 0 < p → p ≤ 1 →
      IsLeast {n : ℕ | p ≤ separation (⊤ : SimpleGraph (Fin n)) G}
        (interactiveChromaticNumber G p) ∧
      IsLeast {n : ℕ | 2 ≤ n ∧ cutCoveringNumber (⊤ : SimpleGraph (Fin n)) G ≤ 1 / p}
        (interactiveChromaticNumber G p)) := by sorry

end OMA.S_mo_365464_c2
