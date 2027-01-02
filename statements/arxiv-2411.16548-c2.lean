-- corrects: arxiv-2411.16548
import Mathlib

/-!
# Bow metrics and hyperbolicity

Source: Feodor F. Dragan, Guillaume Ducoffe, Michel Habib, and Laurent Viennot,
*Bow Metrics and Hyperbolicity*, https://arxiv.org/abs/2411.16548 (arXiv:2411.16548v1).

The parent statement `statements/arxiv-2411.16548.lean` formalizes only
Proposition 3 (`prop:bow-metric-sl`), the converse direction showing that
`s`-slim triangles imply the `(s, 2s)`-bow metric (flagged on 2026-11-30).
This corrected edition preserves the parent theorem verbatim and states the
paper's main partial results and reduction toward the conjecture that a
`(λ, μ)`-bow metric implies hyperbolicity in connected graphs:

1. Parent theorem verbatim (`prop:bow-metric-sl`): connected `s`-slim graphs
   satisfy the `(s, 2s)`-bow metric.
2. `prop:bow-metric`: connected graphs satisfying the Gromov 4-point condition
   with additive constant `d₂ ≤ 2l` (i.e. `δ`-hyperbolic with `d₂ = 2δ`, `δ ≤ l`)
   satisfy the `(l, d₂)`-bow metric.
3. Quantitative equivalence between slim triangles and Gromov hyperbolicity
   (`prop:sl-vs-hb`, with the elementary constants `2δ ≤ 4s + 2` and `s ≤ 4δ`).
4. `prop:bow-int-thin`: in a connected `(λ, μ)`-bow metric graph whose metric
   triangles have side length at most `q`, intervals are `max(μ, q + 2λ)`-thin.
5. `prop:delta-hyp-2nd` and `cor:bow-int-hyperb`: bounded metric triangles
   (side length at most `q`) together with `p`-thin intervals imply
   `2δ ≤ 4q + p`; combined with (4), `(λ, μ)`-bow metric implies bounded
   hyperbolicity and slimness.
6. `lm:1-subdiv` (corrected constant and counterexample): the 1-subdivision
   `subdiv1 G` of a connected `(λ, μ)`-bow metric graph is connected and
   satisfies the `(2λ + 2, 2μ + 4)`-bow metric. Moreover, the paper's published
   constant `(2λ + 2, 2μ + 2)` is false: `twoC5` (two 5-cycles sharing an edge,
   on 8 vertices) is connected and satisfies the `(1, 0)`-bow metric, whereas
   `subdiv1 twoC5` fails the `(4, 2)`-bow metric (achieving deficit 4).
7. `lem:bip-decrease-lambda`: if `G` is connected, bipartite, and satisfies the
   `(λ, μ)`-bow metric with `λ > 0`, then its line graph `lineGraph G` satisfies
   the `(λ - 1, μ + 2)`-bow metric.
8. `th:reduce` (bipartite line-graph reduction with corrected constant):
   `subdiv1 G` is bipartite, and hyperbolicity `2δ ≤ d₂` of
   `lineGraph (subdiv1 G)` implies `2δ ≤ (d₂ + 4) / 2` for `G`; hence any
   uniform hyperbolicity bound for line graphs of bipartite `(2λ + 1, 2μ + 6)`-bow
   metric graphs implies a uniform hyperbolicity bound for all connected
   `(λ, μ)`-bow metric graphs.

Not covered: the open conjecture that `(λ, μ)`-bow metric implies hyperbolicity
for all connected graphs, the sharper constants of `prop:sl-vs-hb` and
`cor:bow-int-hyperb`, whether `th:reduce` holds with the narrower parameter
`(2λ + 1, 2μ + 4)` despite the failure of `lm:1-subdiv`, and the specialized
sections on AT-free, `k`-chordal, tree-length, meshed, weakly modular, CB,
Helly, median, and bipartite `(1, μ)` graphs.

Credit: @yhay81.
-/

namespace OMA.S_arxiv_2411_16548_c2

/-- Every vertex on a side of a shortest-path triangle is within `s` of
one of the other two shortest paths. -/
def SlimTriangles {V : Type} (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∀ (u v x : V) (p : G.Walk u v) (q : G.Walk v x) (r : G.Walk u x),
    p.length = G.dist u v → q.length = G.dist v x → r.length = G.dist u x →
      ∀ w ∈ q.support, (∃ y ∈ p.support, G.dist w y ≤ s) ∨
        (∃ y ∈ r.support, G.dist w y ≤ s)

/-- The `(l, m)`-bow metric condition on `G`. -/
def BowMetric {V : Type} (G : SimpleGraph V) (l m : ℕ) : Prop :=
  ∀ u v w x : V, G.dist u w = G.dist u v + G.dist v w →
    G.dist v x = G.dist v w + G.dist w x → l < G.dist v w →
    G.dist u v + G.dist v w + G.dist w x ≤ G.dist u x + m

/-- Gromov 4-point hyperbolicity with doubled constant `d₂ = 2δ`. -/
def IsHyperbolic2 {V : Type} (G : SimpleGraph V) (d₂ : ℕ) : Prop :=
  ∀ a b c d : V,
    G.dist a b + G.dist c d ≤ max (G.dist a c + G.dist b d) (G.dist a d + G.dist b c) + d₂

/-- `w` lies in the metric interval `I(u, v)`. -/
def InInterval {V : Type} (G : SimpleGraph V) (u v w : V) : Prop :=
  G.dist u v = G.dist u w + G.dist w v

/-- `a, b, c` form a metric triangle in `G`. -/
def IsMetricTriangle {V : Type} (G : SimpleGraph V) (a b c : V) : Prop :=
  (∀ z, InInterval G a b z → InInterval G a c z → z = a) ∧
  (∀ z, InInterval G a b z → InInterval G b c z → z = b) ∧
  (∀ z, InInterval G a c z → InInterval G b c z → z = c)

/-- Every metric triangle of `G` has all three side lengths at most `q`. -/
def MetricTrianglesBounded {V : Type} (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∀ a b c : V, IsMetricTriangle G a b c →
    G.dist a b ≤ q ∧ G.dist b c ≤ q ∧ G.dist a c ≤ q

/-- All metric intervals of `G` are `p`-thin. -/
def ThinIntervals {V : Type} (G : SimpleGraph V) (p : ℕ) : Prop :=
  ∀ u v x y : V, InInterval G u v x → InInterval G u v y →
    G.dist u x = G.dist u y → G.dist x y ≤ p

/-- `G` is bipartite (admits a proper 2-coloring). -/
def IsBipartite {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ col : V → Bool, ∀ u v : V, G.Adj u v → col u ≠ col v

/-- The 1-subdivision of `G`, placing a new vertex on each edge. -/
def subdiv1 {V : Type} (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) where
  Adj a b := match a, b with
    | Sum.inl v, Sum.inr e => v ∈ e.1
    | Sum.inr e, Sum.inl v => v ∈ e.1
    | _, _ => False
  symm := ⟨fun a b h => by cases a <;> cases b <;> exact h⟩
  loopless := ⟨fun a h => by cases a <;> exact h⟩

/-- The line graph of `G`, on vertex set `G.edgeSet`. -/
def lineGraph {V : Type} (G : SimpleGraph V) : SimpleGraph G.edgeSet where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ ∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1
  symm := ⟨fun _ _ ⟨hne, v, h1, h2⟩ => ⟨hne.symm, v, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Two 5-cycles (`0-1-2-3-4-0` and `3-4-5-6-7-3`) glued along the edge `3-4`. -/
def twoC5 : SimpleGraph (Fin 8) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 4) ∨
    (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
    (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5) ∨
    (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 6) ∨
    (u = 7 ∧ v = 3) ∨ (u = 3 ∧ v = 7)
  symm := ⟨fun a b h => by fin_cases a <;> fin_cases b <;> simp_all⟩
  loopless := ⟨fun a h => by fin_cases a <;> simp_all⟩

theorem main :
    (∀ (V : Type) (G : SimpleGraph V) (s : ℕ), G.Connected →
      SlimTriangles G s → BowMetric G s (2 * s)) ∧
    (∀ (V : Type) (G : SimpleGraph V) (l d₂ : ℕ), G.Connected →
      d₂ ≤ 2 * l → IsHyperbolic2 G d₂ → BowMetric G l d₂) ∧
    (∀ (V : Type) (G : SimpleGraph V) (s d₂ : ℕ), G.Connected →
      (SlimTriangles G s → IsHyperbolic2 G (4 * s + 2)) ∧
      (IsHyperbolic2 G d₂ → SlimTriangles G (2 * d₂))) ∧
    (∀ (V : Type) (G : SimpleGraph V) (l m q : ℕ), G.Connected →
      BowMetric G l m → MetricTrianglesBounded G q → ThinIntervals G (max m (q + 2 * l))) ∧
    (∀ (V : Type) (G : SimpleGraph V) (l m p q : ℕ), G.Connected →
      MetricTrianglesBounded G q →
      (ThinIntervals G p → IsHyperbolic2 G (4 * q + p)) ∧
      (BowMetric G l m →
        IsHyperbolic2 G (4 * q + max m (q + 2 * l)) ∧
        SlimTriangles G (2 * (4 * q + max m (q + 2 * l))))) ∧
    ((∀ (V : Type) (G : SimpleGraph V) (l m : ℕ), G.Connected →
      BowMetric G l m →
      (subdiv1 G).Connected ∧ BowMetric (subdiv1 G) (2 * l + 2) (2 * m + 4)) ∧
     (twoC5.Connected ∧ BowMetric twoC5 1 0 ∧ ¬ BowMetric (subdiv1 twoC5) 4 2)) ∧
    (∀ (V : Type) (G : SimpleGraph V) (l m : ℕ), G.Connected →
      IsBipartite G → 0 < l → BowMetric G l m →
      BowMetric (lineGraph G) (l - 1) (m + 2)) ∧
    (∀ (V : Type) (G : SimpleGraph V) (l m d₂ : ℕ), G.Connected →
      BowMetric G l m → IsBipartite (subdiv1 G) ∧
      (IsHyperbolic2 (lineGraph (subdiv1 G)) d₂ → IsHyperbolic2 G ((d₂ + 4) / 2))) ∧
    (∀ (l m g : ℕ),
      (∀ (W : Type) (H : SimpleGraph W), H.Connected → IsBipartite H →
        BowMetric (lineGraph H) (2 * l + 1) (2 * m + 6) →
        IsHyperbolic2 (lineGraph H) g) →
      ∀ (V : Type) (G : SimpleGraph V), G.Connected → BowMetric G l m →
        IsHyperbolic2 G ((g + 4) / 2)) := by
  sorry

end OMA.S_arxiv_2411_16548_c2
