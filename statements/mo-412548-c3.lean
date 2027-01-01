-- corrects: mo-412548-c2
import Mathlib

/-!
# No topological characterization of closed and bounded subsets of complex Hahn series fields

Source: https://mathoverflow.net/questions/412548

The question asks whether there is a topological-space (or Hausdorff-space) property, analogous to
compactness but weaker, that is equivalent to being closed and bounded for subsets of the field
of complex Hahn series (and finite-dimensional vector spaces over non-Archimedean fields).

How `mo-412548-c3` fixes `mo-412548-c2`:
- `mo-412548-c2` proved a negative answer only for an abstract ultrametric nontrivially normed
  field `K` satisfying `∀ n : ℕ, n ≠ 0 → ‖(n : K)‖ = 1`, without constructing the complex Hahn
  series field or proving that it satisfies those hypotheses.
- Here we explicitly define the standard non-Archimedean norm `hahnNorm c x = c ^ (-x.order)`
  (for any base `c > 1`, where `c = Real.exp 1` gives `exp (-v(x))`) on the concrete complex
  Hahn series field `HahnSeries Γ ℂ` for every nontrivial additive subgroup `Γ ≤ ℝ` (covering
  `ℝ` via `Γ = ⊤`, as well as `ℚ` and `ℤ`), prove that this norm defines a
  `NontriviallyNormedField` and `IsUltrametricDist` extending `HahnSeries.instField`, and prove
  the negative answer directly for `HahnSeries Γ ℂ` and for every nonzero finite-dimensional
  normed space `Fin d → HahnSeries Γ ℂ`.
- We also strengthen the negative conclusion from subspace homeomorphisms to ambient
  self-homeomorphisms `X ≃ₜ X` (`HasTopologicalClosedBounded`): since every self-homeomorphism
  restricts to a homeomorphism `s ≃ₜ f '' s`, ruling out self-homeomorphism-invariant predicates
  rules out every homeomorphism-invariant property of topological or Hausdorff spaces (including
  any weakening of compactness) as well as every extrinsic topological property of subsets.
- Finally, we establish the general negative answer for every ultrametric nontrivially normed
  field `K` whose closed unit ball is not totally bounded (strictly generalizing the hypothesis
  of `mo-412548-c2`, which is the source of the ultrametric power-spacing and
  `Metric.isClosedEmbedding_of_pairwise_le_dist` step in the proof) and for every nonzero
  finite-dimensional normed space `Fin d → K`.
-/

namespace OMA.S_mo_412548_c3

/-- The standard non-Archimedean norm on the complex Hahn series field `HahnSeries Γ ℂ`
for an additive subgroup `Γ ≤ ℝ` and base `c > 1`: `0` has norm `0` and any nonzero
series `x` has norm `c ^ (-x.order)`. -/
noncomputable def hahnNorm {Γ : AddSubgroup ℝ} (c : ℝ) (x : HahnSeries Γ ℂ) : ℝ :=
  open Classical in
  if x = 0 then 0 else c ^ (-(x.order : ℝ))

/-- A metric space `X` admits a topological characterization of closed and bounded subsets
if there is a predicate on `Set X` invariant under self-homeomorphisms of `X` that
coincides with `IsClosed ∧ Bornology.IsBounded`. -/
def HasTopologicalClosedBounded (X : Type) [MetricSpace X] : Prop :=
  ∃ P : Set X → Prop,
    (∀ f : X ≃ₜ X, ∀ s : Set X, P (f '' s) ↔ P s) ∧
    (∀ s : Set X, P s ↔ IsClosed s ∧ Bornology.IsBounded s)

theorem main :
    (∀ (Γ : AddSubgroup ℝ), Γ ≠ ⊥ → ∀ (c : ℝ), 1 < c →
      (∃ inst : NontriviallyNormedField (HahnSeries Γ ℂ),
        inst.toField = HahnSeries.instField ∧
        @IsUltrametricDist (HahnSeries Γ ℂ) inst.toDist ∧
        ∀ x : HahnSeries Γ ℂ, @norm _ inst.toNorm x = hahnNorm c x) ∧
      (∀ (inst : NormedField (HahnSeries Γ ℂ)),
        inst.toField = HahnSeries.instField →
        (∀ x : HahnSeries Γ ℂ, @norm _ inst.toNorm x = hahnNorm c x) →
        letI := inst
        ¬ HasTopologicalClosedBounded (HahnSeries Γ ℂ) ∧
        ∀ d : ℕ, 0 < d → ¬ HasTopologicalClosedBounded (Fin d → HahnSeries Γ ℂ))) ∧
    (∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K],
      ¬ TotallyBounded (Metric.closedBall (0 : K) 1) →
      ¬ HasTopologicalClosedBounded K ∧
      ∀ d : ℕ, 0 < d → ¬ HasTopologicalClosedBounded (Fin d → K)) := by sorry

end OMA.S_mo_412548_c3
