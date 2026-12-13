import OMAStatements.S_mo_304034

/-!
# Reduction of MO 304034
Credit: @SirMacke

Write J* for insertion of the complex structure in all slots and
T = d J* d. The intermediate derivative of an L² form need not be L².
H1 concerns the full second order operator. One approach is to approximate
a harmonic test form in the graph norm of the Hodge Laplacian by compactly
supported smooth forms. The adjoint of T on those forms is controlled by
the Laplacian since J* is unitary and commutes with the Kähler Laplacian.

For a closed pure-type form u, J*u is a constant multiple of u, so
T(fu) is a nonzero constant times the Lefschetz operator applied to u.
H2 and H3 isolate its harmonicity and injectivity. Neither assumes any
growth restriction on f. H4 is Hodge duality.
-/

namespace OMA.R_mo_304034_R1

open OMA.S_mo_304034 MeasureTheory
open scoped ContDiff Manifold Topology

/-- An L² harmonic form in the image of the maximal second-order
operator d J* d on smooth L² inputs is zero. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace (V n) X] [IsManifold 𝓘(ℂ, V n) ω X]
    [MeasurableSpace X] [BorelSpace X] (f : X → ℝ) (μ : Measure X),
    Potential n f → IsVolume n f μ → CompleteMetric n f →
    ∀ (k : ℕ) (v : Form X n k), SmoothForm v → SquareIntegrable f μ v →
    let J := (Complex.I • ContinuousLinearMap.id ℂ (V n)).restrictScalars ℝ
    let w := exterior (fun x => (exterior v x).compContinuousLinearMap J)
    Harmonic f μ w → w = 0

/-- The Kähler commutation and norm bound for the Lefschetz operator. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace (V n) X] [IsManifold 𝓘(ℂ, V n) ω X]
    [MeasurableSpace X] [BorelSpace X] (f : X → ℝ) (μ : Measure X),
    Potential n f → IsVolume n f μ → CompleteMetric n f →
    ∀ (p q : ℕ) (u : Form X n (p + q)), Bidegree p q u → Harmonic f μ u →
    let J := (Complex.I • ContinuousLinearMap.id ℂ (V n)).restrictScalars ℝ
    Harmonic f μ (exterior (fun x => (exterior (f • u) x).compContinuousLinearMap J))

/-- Local injectivity below middle degree. No completeness or integrability. -/
def H3 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace (V n) X] [IsManifold 𝓘(ℂ, V n) ω X]
    (f : X → ℝ), Potential n f →
    ∀ (p q : ℕ), p + q < n → ∀ u : Form X n (p + q),
    Bidegree p q u → SmoothForm u → exterior u = 0 →
    let J := (Complex.I • ContinuousLinearMap.id ℂ (V n)).restrictScalars ℝ
    exterior (fun x => (exterior (f • u) x).compContinuousLinearMap J) = 0 → u = 0

/-- Hodge duality takes a nonzero harmonic form to one in complementary degree. -/
def H4 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace (V n) X] [IsManifold 𝓘(ℂ, V n) ω X]
    [MeasurableSpace X] [BorelSpace X] (f : X → ℝ) (μ : Measure X),
    Potential n f → IsVolume n f μ → CompleteMetric n f →
    ∀ p q : ℕ, p ≤ n → q ≤ n → ∀ u : Form X n (p + q),
    Bidegree p q u → Harmonic f μ u → u ≠ 0 →
    ∃ v : Form X n (n - q + (n - p)), Bidegree (n - q) (n - p) v ∧
      Harmonic f μ v ∧ v ≠ 0

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (V n) X]

lemma potential_continuous {f : X → ℝ} (hf : Potential n f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let e := chartAt (V n) x
  have hx : x ∈ e.source := mem_chart_source (V n) x
  have h := (hf x).1.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source hx))
  apply (h.comp (e.continuousAt hx)).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact congrArg f (e.left_inv hy).symm

lemma smooth_product {f : X → ℝ} {u : Form X n k} (hf : Potential n f) (hu : SmoothForm u) :
    SmoothForm (f • u) := by
  intro a
  exact (hf a).1.smul (hu a)

lemma pairing_product (f : X → ℝ) (u : Form X n k) (x : X) :
    pairing f (f • u) (f • u) x = (f x : ℂ) ^ 2 * pairing f u u x := by
  unfold pairing
  have hsm (v : Fin k → V n) : (f • u) x v = (f x : ℂ) * u x v :=
    Complex.real_smul
  simp only [hsm, Complex.star_def, map_mul, Complex.conj_ofReal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma square_product [MeasurableSpace X] [BorelSpace X] {f : X → ℝ} {μ : Measure X}
    {u : Form X n k} (hf : Potential n f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hu : SquareIntegrable f μ u) : SquareIntegrable f μ (f • u) := by
  obtain ⟨C, hC⟩ := hb
  have hc : Continuous (fun x => (f x : ℂ) ^ 2) :=
    (Complex.continuous_ofReal.comp (potential_continuous hf)).pow 2
  have hm : ∀ᵐ x ∂μ, ‖(f x : ℂ) ^ 2‖ ≤ C ^ 2 := by
    refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  unfold SquareIntegrable at *
  rw [show pairing f (f • u) (f • u) = fun x => (f x : ℂ) ^ 2 * pairing f u u x
    from funext (pairing_product f u)]
  exact hu.bdd_mul hc.aestronglyMeasurable hm

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_304034.main := by
  intro h1 h2 h3 h4 n X _ _ _ _ _ _ _ f μ hf hμ hcomp hb
  have lower : ∀ p q : ℕ, p + q < n → ∀ u : Form X n (p + q),
      Bidegree p q u → Harmonic f μ u → u = 0 := by
    intro p q hlt u ht hu
    exact h3 n X f hf p q hlt u ht hu.1 hu.2.2.1
      (h1 n X f μ hf hμ hcomp (p + q) (f • u) (smooth_product hf hu.1)
        (square_product hf hb hu.2.1) (h2 n X f μ hf hμ hcomp p q u ht hu))
  intro p q hp hq hne u ht hu
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lower p q hlt u ht hu
  by_contra hn
  obtain ⟨v, hvt, hv, hnv⟩ := h4 n X f μ hf hμ hcomp p q hp hq u ht hu hn
  exact hnv (lower (n - q) (n - p) (by omega) v hvt hv)

end OMA.R_mo_304034_R1
