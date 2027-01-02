-- corrects: arxiv-2401.11015
import Mathlib

/-!
Topological complexity of Milnor fibration, https://arxiv.org/abs/2401.11015
(Cesar A. Ipanaque Zapata, Taciana O. Souza)

The abstract: "We conjecture that the topological complexity of Milnor fibration coincides with the topological complexity of
its base." The base of the tube fibration {‖x‖ ≤ ε, ‖f x‖ = η} → {‖b‖ = η} of a germ f : (ℝⁿ,0) → (ℝᵖ,0) is a sphere.

Partial answer: `main` proves three facts about the number of planners, for every number k at once.
(1) If a map f has a continuous section, then k planners for f give k planners for its base: TC(base) ≤ TC(f).
(2) If moreover the identity of the total space is homotopic to section ∘ f, then TC(f) = TC(base).
(3) The conjectured equality TC(tube fibration) = TC(base sphere) holds for every surjective linear f : E → B between
finite-dimensional real normed spaces, for every ε > 0 and all small η > 0.
Singular germs, the real subject of the conjecture, are covered only when the hypotheses of (1) or (2) are checked for them.
The value TC = 3 for even-dimensional spheres (Farber) is not proved here. We did not check whether (3) is in the literature.

Model: `HasPlanners f k` says that X × Y is covered by k open sets, each with a continuous choice, for (x, y), of a path
in X from x to a point of the fibre over y. TC(f) is the least such k, and TC(Y) is TC of the identity map of Y.

The parent only required f to be analytic and nonzero somewhere, so the zero germ refuted it; here the germs are submersions.
The definitions `HasPlanners`, `Tube`, `TubeMap` are taken from the parent statement.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2401_11015_c2

open Set

/-- An open cover by k domains of local continuous tasking planners. -/
def HasPlanners {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (k : ℕ) : Prop :=
  ∃ U : Fin k → Set (X × Y),
    (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = univ ∧
    ∀ i, ∃ s : U i → unitInterval → X,
      Continuous (fun q : U i × unitInterval => s q.1 q.2) ∧
      (∀ q, s q 0 = q.val.1) ∧ ∀ q, f (s q 1) = q.val.2

abbrev Tube {E B : Type} [Norm E] [Norm B] (f : E → B) (ε η : ℝ) :=
  {x : E // ‖x‖ ≤ ε ∧ ‖f x‖ = η}

def TubeMap {E B : Type} [Norm E] [NormedAddCommGroup B] (f : E → B) (ε η : ℝ) :
    Tube f ε η → Metric.sphere (0 : B) η :=
  fun x => ⟨f x.val, by rw [Metric.mem_sphere, dist_zero_right]; exact x.property.2⟩

theorem main :
    (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (s : Y → X),
      Continuous f → Continuous s → (∀ y, f (s y) = y) →
        (∀ k, HasPlanners f k → HasPlanners (id : Y → Y) k) ∧
        ((∃ h : X × unitInterval → X, Continuous h ∧ (∀ x, h (x, 0) = x) ∧ ∀ x, h (x, 1) = s (f x)) →
          ∀ k, HasPlanners f k ↔ HasPlanners (id : Y → Y) k)) ∧
    ∀ (E B : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] (f : E →ₗ[ℝ] B),
      Function.Surjective f → ∀ ε > 0, ∃ η₀ > 0, ∀ η > 0, η ≤ η₀ → ∀ k,
        HasPlanners (TubeMap f ε η) k ↔
          HasPlanners (id : Metric.sphere (0 : B) η → Metric.sphere (0 : B) η) k := by sorry

end OMA.S_arxiv_2401_11015_c2
