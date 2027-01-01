-- corrects: arxiv-1811.11806
import Mathlib

/-!
# Fractional coloring with local demands

Source: https://arxiv.org/abs/1811.11806
Authors: Tom Kelly and Luke Postle
Credit: @yhay81

This corrected edition expands `arxiv-1811.11806` from Theorem 2.1 alone to the
core self-contained definitions and results across Sections 1 through 6:

1. **Theorem 2.1 (`caro wei theorem`, parent verbatim):** the discrete form of
   the Local Fractional Greedy Bound for any finite simple graph `G` and demand
   `f : V → ℚ` with `0 ≤ f v ≤ 1 / (deg(v) + 1)`.
2. **Proposition 1.4 (`equivalent definitions`):** for a finite simple graph `G`
   and rational demand `f : V → [0, 1] ∩ ℚ`, the equivalence of:
   (a) an analytic `f`-coloring inside `[0, 1]` using Lebesgue measure,
   (b) a discrete `(f, N)`-coloring for some positive common denominator `N`,
   (c) a probability distribution over independent sets with `Pr[v ∈ I] ≥ f(v)`,
   (d) membership of `f` in the stable set polytope (exact convex combination),
   (e) for every weight `w ≥ 0`, an independent set `I` with
       `∑_{v ∈ I} w(v) ≥ ∑_v w(v) f(v)`.
3. **Section 1.1 remarks:** convex combinations of demand functions preserve
   fractional colorability, and every `f`-colorable graph contains for any `k`
   an induced `k`-colorable subgraph of size at least
   `∑_v (1 - (1 - f(v)) ^ k)`.
4. **Proposition 3.3 (`extending partial coloring`):** gluing a fractional
   `(f|_S, L)`-coloring of `G[S]` with a fractional `(f|_{V \ S}, L_φ)`-coloring
   of `G - S`.
5. **Lemma 3.4 (`list coloring lemma`) and Proposition 1.5
   (`local fractional list implication`):** for measurable lists `L : V → Set ℝ`,
   if every subset `S` with positive `μ(⋂_{v ∈ S} L(v))` admits an `f`-coloring
   of `G[S]`, then `G` admits a fractional `(g, L)`-coloring whenever
   `g(v) ≤ f(v) * μ(L(v))` (in `ENNReal`); in particular, `μ(L(v)) ≥ f(v)⁻¹`
   suffices when `G` is `f`-colorable and `f(v) > 0`.
6. **Lemma 3.5 (`halls`, Edwards and King) and Lemma 3.6
   (`coloring K_n minus a matching`):** Hall-type sufficient condition for a
   fractional `(g, L)`-coloring (stated for arbitrary finite graphs, proved via
   a clique coloring), and its application to `K_n - M` for a matching `M`.
7. **Lemma 5.4 (`clique size of blowup lemma`):** replacing each vertex `v`
   with a clique of size `N / (c * ω(v))` yields clique number at most `N / c`.
8. **Lemma 6.3 (`subgraph constraint lemma`), Lemma 6.4
   (`multigraph to simple lemma`), and the matching-polytope inequalities of
   Theorems 2.7 and 6.1:** for nonempty finite simple graphs,
   `∑_v d(v) / (d(v) + 1) ≤ |V| - 1`; for any multigraph vertex star,
   `∑_{u ∈ s} m_u / (d + m_u) ≤ |s| / (1 + |s|)`; and the Edmonds matching
   polytope vertex and odd/general subgraph constraints hold for both the
   local fractional generalized Vizing and Shannon demands.

Not covered: the Lovasz Local Lemma / nibble results for triangle-free,
`K_r`-free, and low-clique-number graphs (Theorems 2.2, 2.4, 2.5, 2.6, 2.10),
the Alon-Tuza-Voigt discrete list theorem (Theorem 3.2), the perfect-graph
and Chudnovsky-Seymour corollaries (Theorems 2.7/2.8/5.1), and Edmonds'
matching polytope characterization itself (Theorem 6.2), as well as the open
conjectures of the paper. This docstring states the results above and does not
assert open conjectures.
-/

open scoped BigOperators Classical
open MeasureTheory

namespace OMA.S_arxiv_1811_11806_c2

/-- Discrete `(f, N)`-coloring existence (parent Definition 1.3 form). -/
def HasDiscreteFColoring {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → ℚ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ (∀ v, ∃ k : ℤ, (k : ℚ) = N * f v) ∧
    ∃ colors : V → Finset (Fin N),
      (∀ v, (N : ℚ) * f v ≤ (colors v).card) ∧
      (∀ u v, G.Adj u v → Disjoint (colors u) (colors v))

/-- Analytic `f`-coloring inside `[0, 1]` using Lebesgue measure (Definition 1.2). -/
def HasAnalyticFColoring {V : Type} (G : SimpleGraph V) (f : V → ℚ) : Prop :=
  ∃ φ : V → Set ℝ,
    (∀ v, MeasurableSet (φ v)) ∧
    (∀ v, φ v ⊆ Set.Icc 0 1) ∧
    (∀ v, ENNReal.ofReal (f v : ℝ) ≤ volume (φ v)) ∧
    (∀ u v, G.Adj u v → Disjoint (φ u) (φ v))

/-- Fractional `(g, L)`-coloring with measurable lists `L` (Section 3.2). -/
def HasFractionalListColoring {V : Type} (G : SimpleGraph V) (g : V → ℝ) (L : V → Set ℝ) : Prop :=
  ∃ φ : V → Set ℝ,
    (∀ v, MeasurableSet (φ v)) ∧
    (∀ v, φ v ⊆ L v) ∧
    (∀ v, ENNReal.ofReal (g v) ≤ volume (φ v)) ∧
    (∀ u v, G.Adj u v → Disjoint (φ u) (φ v))

/-- Existence of a probability distribution over independent sets with `Pr[v ∈ I] ≥ f(v)`. -/
def HasIndepDist {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → ℚ) : Prop :=
  ∃ p : {I : Finset V // G.IsIndepSet (I : Set V)} → ℝ,
    (∀ I, 0 ≤ p I) ∧
    (∑ I, p I = 1) ∧
    (∀ v, (f v : ℝ) ≤ ∑ I, if v ∈ I.1 then p I else 0)

/-- Membership of `f` in the stable set polytope (convex hull of independent-set indicators). -/
def InStableSetPolytope {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → ℚ) : Prop :=
  ∃ p : {I : Finset V // G.IsIndepSet (I : Set V)} → ℝ,
    (∀ I, 0 ≤ p I) ∧
    (∑ I, p I = 1) ∧
    (∀ v, (f v : ℝ) = ∑ I, p I * (if v ∈ I.1 then (1 : ℝ) else 0))

/-- Weighted independence number lower bound condition (Proposition 1.4(e)). -/
def HasWeightedIndep {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → ℚ) : Prop :=
  ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
      ∑ v, w v * (f v : ℝ) ≤ ∑ v ∈ I, w v

/-- Local clique number `ω_G(v)`: maximum cardinality of a clique containing `v`. -/
noncomputable def localCliqueNumber {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  sSup {k : ℕ | ∃ K : Finset V, G.IsClique (K : Set V) ∧ v ∈ K ∧ K.card = k}

/-- Core self-contained theorems of Kelly and Postle (arXiv:1811.11806) on
fractional coloring with local demands. -/
theorem main :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℚ),
      (∀ v, 0 ≤ f v) → (∀ v, f v ≤ 1 / ((G.degree v : ℚ) + 1)) →
      HasDiscreteFColoring G f) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (f : V → ℚ),
      (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
      (HasAnalyticFColoring G f ↔ HasDiscreteFColoring G f) ∧
      (HasDiscreteFColoring G f ↔ HasIndepDist G f) ∧
      (HasIndepDist G f ↔ InStableSetPolytope G f) ∧
      (InStableSetPolytope G f ↔ HasWeightedIndep G f)) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (f g : V → ℚ) (lam : ℚ),
      (∀ v, 0 ≤ f v ∧ f v ≤ 1) → (∀ v, 0 ≤ g v ∧ g v ≤ 1) →
      0 ≤ lam ∧ lam ≤ 1 →
      HasAnalyticFColoring G f → HasAnalyticFColoring G g →
      HasAnalyticFColoring G (fun v => lam * f v + (1 - lam) * g v)) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (f : V → ℚ) (k : ℕ),
      (∀ v, 0 ≤ f v ∧ f v ≤ 1) → HasAnalyticFColoring G f →
      ∃ (S : Finset V) (c : S → Fin k),
        (∀ u v : S, G.Adj u.1 v.1 → c u ≠ c v) ∧
        ∑ v : V, (1 - (1 - (f v : ℝ)) ^ k) ≤ (S.card : ℝ)) ∧
    (∀ (V : Type) (G : SimpleGraph V) (f : V → ℚ) (L : V → Set ℝ) (S : Set V)
      (φ : S → Set ℝ),
      (∀ u : S, MeasurableSet (φ u)) →
      (∀ u : S, φ u ⊆ L u.1) →
      (∀ u : S, ENNReal.ofReal (f u.1 : ℝ) ≤ volume (φ u)) →
      (∀ u v : S, G.Adj u.1 v.1 → Disjoint (φ u) (φ v)) →
      HasFractionalListColoring (G.induce Sᶜ) (fun v => (f v.1 : ℝ))
        (fun v => L v.1 \ ⋃ (u : S) (_ : G.Adj u.1 v.1), φ u) →
      HasFractionalListColoring G (fun v => (f v : ℝ)) L) ∧
    ((∀ (V : Type) [Fintype V] (G : SimpleGraph V) (f : V → ℚ) (g : V → ℝ) (L : V → Set ℝ),
        (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
        (∀ v, MeasurableSet (L v)) →
        (∀ v, ENNReal.ofReal (g v) ≤ ENNReal.ofReal (f v : ℝ) * volume (L v)) →
        (∀ S : Finset V, 0 < volume (⋂ v ∈ S, L v) →
          HasAnalyticFColoring (G.induce (S : Set V)) (fun v => f v.1)) →
        HasFractionalListColoring G g L) ∧
      (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (f : V → ℚ) (L : V → Set ℝ),
        (∀ v, 0 < f v ∧ f v ≤ 1) →
        (∀ v, MeasurableSet (L v)) →
        (∀ v, ENNReal.ofReal ((f v : ℝ)⁻¹) ≤ volume (L v)) →
        HasAnalyticFColoring G f →
        HasFractionalListColoring G (fun _ => 1) L)) ∧
    ((∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) (g : V → ℝ) (L : V → Set ℝ),
        (∀ v, 0 ≤ g v) →
        (∀ v, MeasurableSet (L v)) →
        (∀ S : Finset V, ENNReal.ofReal (∑ v ∈ S, g v) ≤ volume (⋃ v ∈ S, L v)) →
        HasFractionalListColoring H g L) ∧
      (∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) (M : Finset (Sym2 V))
        (g : V → ℝ) (L : V → Set ℝ),
        (∀ e ∈ M, ¬ e.IsDiag) →
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)) →
        (∀ u v : V, u ≠ v → (H.Adj u v ↔ s(u, v) ∉ M)) →
        (∀ v, 0 ≤ g v) →
        (∀ v, MeasurableSet (L v)) →
        (∀ v : V, (∀ e ∈ M, v ∉ e) →
          ENNReal.ofReal
            ((∑ u ∈ Finset.univ.filter (fun u => ∀ e ∈ M, u ∉ e), g u) +
             (∑ e ∈ M, Sym2.lift ⟨fun x y => max (g x) (g y), fun _ _ => max_comm _ _⟩ e)) ≤
          volume (L v)) →
        (∀ (v : V), (∃ e ∈ M, v ∈ e) →
          ENNReal.ofReal
            (g v + ∑ e ∈ M.filter (fun e => v ∉ e),
              Sym2.lift ⟨fun x y => max (g x) (g y), fun _ _ => max_comm _ _⟩ e) ≤
          volume (L v)) →
        (∀ u v : V, s(u, v) ∈ M →
          ENNReal.ofReal (∑ w : V, g w) ≤ volume (L u) + volume (L v)) →
        HasFractionalListColoring H g L)) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : ℚ) (N : ℕ) (sz : V → ℕ),
      0 < c → 0 < N →
      (∀ v : V, (sz v : ℚ) = (N : ℚ) / (c * (localCliqueNumber G v : ℚ))) →
      let G' : SimpleGraph (Σ v : V, Fin (sz v)) :=
        { Adj := fun p q => p ≠ q ∧ (p.1 = q.1 ∨ G.Adj p.1 q.1)
          symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.elim (fun he => Or.inl he.symm) (fun ha => Or.inr ha.symm)⟩⟩
          loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
      ∀ K : Finset (Σ v : V, Fin (sz v)), G'.IsClique (K : Set (Σ v : V, Fin (sz v))) →
        (K.card : ℚ) ≤ (N : ℚ) / c) ∧
    ((∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        1 ≤ Fintype.card V →
        ∑ v : V, (G.degree v : ℝ) / ((G.degree v : ℝ) + 1) ≤ (Fintype.card V : ℝ) - 1) ∧
      (∀ (V : Type) (s : Finset V) (m : V → ℕ),
        let d : ℕ := ∑ u ∈ s, m u
        ∑ u ∈ s, (m u : ℝ) / ((d : ℝ) + (m u : ℝ)) ≤ (s.card : ℝ) / (1 + (s.card : ℝ))) ∧
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (mult : V → V → ℕ) (hmult : ∀ u v, mult u v = mult v u),
        (∀ u v, G.Adj u v ↔ 0 < mult u v) →
        let degM : V → ℕ := fun v => ∑ u ∈ G.neighborFinset v, mult u v
        let fViz : V → V → ℝ := fun u v =>
          (mult u v : ℝ) / ((max (degM u) (degM v) : ℝ) + (mult u v : ℝ))
        let fShan : V → V → ℝ := fun u v =>
          2 * (mult u v : ℝ) / (3 * (max (degM u) (degM v) : ℝ))
        (∀ v : V, ∑ u ∈ G.neighborFinset v, fViz u v ≤ 1) ∧
        (∀ S : Finset V,
          ∑ e ∈ G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S),
            Sym2.lift ⟨fViz, fun u v => by dsimp only [fViz]; rw [hmult u v, max_comm]⟩ e ≤
          (S.card / 2 : ℕ)) ∧
        (∀ v : V, ∑ u ∈ G.neighborFinset v, fShan u v ≤ 1) ∧
        (∀ S : Finset V,
          ∑ e ∈ G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S),
            Sym2.lift ⟨fShan, fun u v => by dsimp only [fShan]; rw [hmult u v, max_comm]⟩ e ≤
          (S.card / 2 : ℕ)))) := by
  sorry

end OMA.S_arxiv_1811_11806_c2
