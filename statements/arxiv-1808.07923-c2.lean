-- corrects: arxiv-1808.07923
import Mathlib

/-!
# Nullity condition criteria and Z-structure topology

Source: https://arxiv.org/abs/1808.07923 (Craig R. Guilbault, Molly A. Moran,
and Carrie J. Tirel, *Boundaries of Baumslag-Solitar Groups*, Section 2:
Definition 2.5, Lemma 2.6, Lemma 2.7 (`Lemma: Nullity Condition Check`), and
the Lebesgue-number covering principle of Lemma 2.3 / Lemma 2.6).
Credit: @yhay81

## What is corrected and expanded

The parent formalization `statements/arxiv-1808.07923.lean` states only
Lemma 2.6. This corrected edition states:

1. **Lemma 2.6 (parent verbatim):** for a weak `Z`-structure `(Y, Z)` on `G`
   (with `X = Y \ Z` proper, `G` acting geometrically on `X`, `Y` a compact
   metric AR, and `Z` a `Z`-set in `Y`), the open-cover nullity condition is
   equivalent to eventual small `d`-diameter of `translated e C g` for every
   compact `C ⊆ X`.
2. **Metric independence of the diameter criterion:** for any two metric
   structures on the same compact topological space `Y` inducing its topology,
   the eventual small-diameter condition `(†)` is equivalent.
3. **Density of `Zᶜ` for every `Z`-set:** if `IsZSet Z`, then `Zᶜ` is dense in
   `Y` (so `e(X)` is dense in `Y`).
4. **Finite-cover step of Lemma 2.7:** if `X` is a proper metric space with a
   proper action of `G` and `C ⊆ X` is compact with `⋃ g, g • C = univ`, then
   every compact `K ⊆ X` is covered by finitely many translates of `C`.
5. **Corrected Lemma 2.7 (`Lemma: Nullity Condition Check`):** the source proof
   covers a compact `K ⊆ X` by `g₁ C ∪ ... ∪ gₙ C`, bounds each
   `diam(g gᵢ C) < ε / n`, and concludes `diam(g K) ≤ ε`. That triangle
   inequality step requires a connected cover (in general, a disconnected union
   of small-diameter sets need not have small diameter). We state the valid
   version assuming `X` is connected and locally connected (in which every
   compact `K` enlarges to a compact connected `K'`), proving that verifying
   the diameter condition `(†)` (and hence the open-cover nullity condition)
   on a single compact `C` with `G • C = X` implies it for all compact `K ⊆ X`.
6. **Disconnected counterexample to the unguarded Lemma 2.7 argument:** an
   explicit proper metric space `X = ℤ` with geometric `ℤ`-action and a
   compact metric compactification `Y ⊆ ℝ` (`Z` a 4-point closed set, not an
   AR) where `C = {0}` is compact, `G • C = X`, and `diam(e(g • C)) = 0` for
   every `g`, yet `K = {0, 1}` is compact and `diam(e(g • K)) ≥ 10` for every
   `g`.
7. **Compact-subset Lebesgue number lemma** (the covering argument underlying
   Lemma 2.6 and Lemma 2.3) and the **single-basepoint characterization of
   proper isometric actions** on proper metric spaces.

## Conventions and what is not covered

- Universe-polymorphic in `u`, matching the parent definitions `IsAbsoluteRetract`,
  `IsZSet`, `IsGeometricAction`, and `translated` verbatim.
- Not covered: the main Baumslag-Solitar and generalized Baumslag-Solitar
  classification theorems (Theorems 1.1, 1.2, and 3.x), the Boundary Swapping
  Proposition (Proposition 2.8, citing [Bes96, GuMo18]), the CAT(0) cone
  neighborhood lemma (Lemma 2.3 in the paper's CAT(0) `U(z, 1/δ, δ)` form),
  and the equivariant extensions for `BS(m, n)`.
-/

open Filter Set Topology
open scoped unitInterval
universe u

namespace OMA.S_arxiv_1808_07923_c2

def IsAbsoluteRetract (Y : Type u) [MetricSpace Y] : Prop :=
  ∀ (W : Type u) [MetricSpace W] (i : Y → W), IsClosedEmbedding i →
    ∃ r : W → Y, Continuous r ∧ Function.LeftInverse r i

def IsZSet {Y : Type u} [MetricSpace Y] (Z : Set Y) : Prop :=
  IsClosed Z ∧ ∃ H : Y × I → Y, Continuous H ∧
    (∀ y, H (y, 0) = y) ∧ (∀ y (t : I), (0 : ℝ) < (t : ℝ) → H (y, t) ∉ Z)

def IsGeometricAction (G X : Type u) [Group G] [MetricSpace X] [MulAction G X] : Prop :=
  (∀ g : G, Isometry (fun x : X => g • x)) ∧
    (∀ K : Set X, IsCompact K →
      {g : G | ((fun x : X => g • x) '' K ∩ K).Nonempty}.Finite) ∧
    (∃ K : Set X, IsCompact K ∧ ⋃ g : G, (fun x : X => g • x) '' K = univ)

def translated {G X Y : Type u} [Group G] [MulAction G X]
    (e : X → Y) (C : Set X) (g : G) : Set Y :=
  (fun x => e (g • x)) '' C

/-- Core nullity-condition criteria and Z-structure topology facts from
Guilbault, Moran, and Tirel (arXiv:1808.07923, Section 2). -/
theorem main :
    -- 1. Lemma 2.6 (parent verbatim)
    (∀ {G X Y : Type u} [Group G] [MetricSpace X] [ProperSpace X]
      [MulAction G X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
      (Z : Set Y) (e : X → Y), IsEmbedding e → range e = Zᶜ →
      IsAbsoluteRetract Y → IsZSet Z → IsGeometricAction G X →
      ((∀ C : Set X, IsCompact C → ∀ U : Set (Set Y), (∀ V ∈ U, IsOpen V) →
        ⋃₀ U = univ → ∀ᶠ g : G in cofinite, ∃ V ∈ U, translated e C g ⊆ V) ↔
      (∀ C : Set X, IsCompact C → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ g : G in cofinite, Metric.diam (translated e C g) < ε))) ∧
    -- 2. Metric independence of the diameter nullity condition
    (∀ {G X Y : Type u} [Group G] [TopologicalSpace X] [MulAction G X]
      (m₁ m₂ : MetricSpace Y) (e : X → Y),
      m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace →
      @CompactSpace Y m₁.toUniformSpace.toTopologicalSpace →
      ((∀ C : Set X, IsCompact C → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ g : G in cofinite, @Metric.diam Y m₁.toPseudoMetricSpace (translated e C g) < ε) ↔
      (∀ C : Set X, IsCompact C → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ g : G in cofinite, @Metric.diam Y m₂.toPseudoMetricSpace (translated e C g) < ε))) ∧
    -- 3. Complement of any Z-set is dense
    (∀ {Y : Type u} [MetricSpace Y] (Z : Set Y), IsZSet Z → Dense Zᶜ) ∧
    -- 4. Finite-cover step of Lemma 2.7
    (∀ {G X : Type u} [Group G] [MetricSpace X] [MulAction G X] (C K : Set X),
      (∀ L : Set X, IsCompact L →
        {g : G | ((fun x : X => g • x) '' L ∩ L).Nonempty}.Finite) →
      IsCompact C → IsCompact K →
      (⋃ g : G, (fun x : X => g • x) '' C = univ) →
      ∃ s : Finset G, K ⊆ ⋃ g ∈ s, (fun x : X => g • x) '' C) ∧
    -- 5. Corrected Lemma 2.7 (for connected, locally connected proper X)
    (∀ {G X Y : Type u} [Group G] [MetricSpace X] [ProperSpace X]
      [ConnectedSpace X] [LocallyConnectedSpace X]
      [MulAction G X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
      (e : X → Y) (C : Set X),
      Continuous e →
      IsGeometricAction G X →
      IsCompact C →
      (⋃ g : G, (fun x : X => g • x) '' C = univ) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ g : G in cofinite, Metric.diam (translated e C g) < ε) →
      (∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ g : G in cofinite, Metric.diam (translated e K g) < ε) ∧
      (∀ K : Set X, IsCompact K → ∀ U : Set (Set Y), (∀ V ∈ U, IsOpen V) →
        ⋃₀ U = univ → ∀ᶠ g : G in cofinite, ∃ V ∈ U, translated e K g ⊆ V)) ∧
    -- 6. Counterexample showing connectedness cannot be omitted in Lemma 2.7
    (∃ (Y : Set ℝ) (e : ℤ → Y) (Z : Set Y) (C K : Set ℤ),
      IsCompact (univ : Set Y) ∧ IsClosed Z ∧ IsEmbedding e ∧ range e = Zᶜ ∧
      (∀ g : Multiplicative ℤ, Isometry (fun x : ℤ => Multiplicative.toAdd g + x)) ∧
      (∀ L : Set ℤ, IsCompact L →
        {g : Multiplicative ℤ |
          ((fun x : ℤ => Multiplicative.toAdd g + x) '' L ∩ L).Nonempty}.Finite) ∧
      IsCompact C ∧ (⋃ g : Multiplicative ℤ,
        (fun x : ℤ => Multiplicative.toAdd g + x) '' C = univ) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ g : Multiplicative ℤ in cofinite,
        Metric.diam ((fun x : ℤ => e (Multiplicative.toAdd g + x)) '' C) < ε) ∧
      IsCompact K ∧
      ∀ g : Multiplicative ℤ,
        (10 : ℝ) ≤ Metric.diam ((fun x : ℤ => e (Multiplicative.toAdd g + x)) '' K)) ∧
    -- 7. Compact-subset Lebesgue number principle and basepoint properness characterization
    (∀ {Y : Type u} [MetricSpace Y] (B : Set Y) (U : Set (Set Y)),
      IsCompact B → (∀ V ∈ U, IsOpen V) → B ⊆ ⋃₀ U →
      ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ B, ∃ V ∈ U, Metric.ball z δ ⊆ V) ∧
    (∀ {G X : Type u} [Group G] [MetricSpace X] [ProperSpace X] [MulAction G X],
      (∀ g : G, Isometry (fun x : X => g • x)) →
      ∀ x0 : X,
      ((∀ K : Set X, IsCompact K →
        {g : G | ((fun x : X => g • x) '' K ∩ K).Nonempty}.Finite) ↔
      (∀ r : ℝ, 0 < r →
        {g : G | ((fun x : X => g • x) '' Metric.closedBall x0 r ∩
          Metric.closedBall x0 r).Nonempty}.Finite))) := by
  sorry

end OMA.S_arxiv_1808_07923_c2
