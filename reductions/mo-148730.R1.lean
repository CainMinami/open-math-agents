import OMAStatements.S_mo_148730
import Mathlib.Tactic.Linarith

/-!
# Global deviations of sectional curvature about the Einstein mean

Source: https://mathoverflow.net/questions/148730
Credit: @winsid96

A is the largest upward deviation from c/3 and B the largest downward
deviation. H1 is an extremum estimate with a rigidity clause, motivated
by the Weitzenböck formula at a plane of minimum curvature. H2 compares
only the widths on the two sides of the mean. Neither geometric input
is proved here.

The rechart argument adapts smooth_pullback from
PoincareConjecture.poincare_conjecture.variants.smooth_implication.R1.
The two estimates only need to be proved for manifolds in Type. A
countable basis permits an exact transfer of charts and metric to Type.
-/

namespace OMA.R_mo_148730_R1

open Bundle Manifold Topology Filter Set OMA.S_mo_148730
open scoped ContDiff Manifold

universe u

section

section

/-- Code every point by its membership in a countable basis. -/
lemma small_model (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] :
    ∃ (X : Type) (_ : TopologicalSpace X), Nonempty (X ≃ₜ M) := by
  obtain ⟨b,hb⟩ := TopologicalSpace.exists_seq_basis M
  let f : M → Set ℕ := fun p => {i | p ∈ b i}
  have hf : Function.Injective f := by
    intro p q heq
    by_contra hpq
    obtain ⟨s,⟨i,rfl⟩,hi,hsub⟩ := hb.exists_subset_of_mem_open
      (show p ∈ ({q} : Set M)ᶜ from hpq) isClosed_singleton.isOpen_compl
    have hq : i ∈ f q := heq ▸ (show i ∈ f p from hi)
    exact (hsub hq) rfl
  let a := (Equiv.ofInjective f hf).symm
  let : TopologicalSpace (range f) := TopologicalSpace.induced a inferInstance
  exact ⟨range f, inferInstance, ⟨a.toHomeomorphOfIsInducing ⟨rfl⟩⟩⟩

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
  {X : Type} [TopologicalSpace X]

/-- Use the same coordinate domains on the smaller point set. -/
lemma rechart (e : X ≃ₜ M) :
    ∃ (_ : ChartedSpace E X), IsManifold (𝓡 4) ∞ X ∧
      ∀ p : X, chartAt E p = e.transOpenPartialHomeomorph (chartAt E (e p)) := by
  let chart (x : X) := e.transOpenPartialHomeomorph (chartAt E (e x))
  let c : ChartedSpace E X := {
    atlas := Set.range chart
    chartAt := chart
    mem_chart_source := fun x => ChartedSpace.mem_chart_source (e x)
    chart_mem_atlas := fun x => ⟨x,rfl⟩ }
  let := c
  refine ⟨c, ?_, fun _ => rfl⟩
  refine { compatible := ?_ }
  intro f g hf hg
  obtain ⟨x,rfl⟩ := hf
  obtain ⟨y,rfl⟩ := hg
  change (chart x).symm.trans (chart y) ∈ _
  have cancel : e.toOpenPartialHomeomorph.symm.trans e.toOpenPartialHomeomorph =
      OpenPartialHomeomorph.refl M := by
    rw [← Homeomorph.symm_toOpenPartialHomeomorph, ← Homeomorph.trans_toOpenPartialHomeomorph]
    simp
  dsimp only [chart]
  rw [Homeomorph.transOpenPartialHomeomorph_eq_trans, Homeomorph.transOpenPartialHomeomorph_eq_trans,
    OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
    ← OpenPartialHomeomorph.trans_assoc e.toOpenPartialHomeomorph.symm, cancel,
    OpenPartialHomeomorph.refl_trans]
  exact HasGroupoid.compatible (ChartedSpace.chart_mem_atlas _) (ChartedSpace.chart_mem_atlas _)

variable [ChartedSpace E X] [IsManifold (𝓡 4) ∞ X]
  (e : X ≃ₜ M) (he : ∀ p : X, chartAt E p = e.transOpenPartialHomeomorph (chartAt E (e p)))

include he

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ X] in
lemma chart_value (p x : X) : chartAt E p x = chartAt E (e p) (e x) := by
  rw [he]
  rfl

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ X] in
lemma chart_inv (p : X) (z : E) :
    e ((chartAt E p).symm z) = (chartAt E (e p)).symm z := by
  rw [he]
  exact e.apply_symm_apply _

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ X] in
lemma smooth_model : ContMDiff (𝓡 4) (𝓡 4) ∞ e := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨e.continuous.continuousAt, ?_⟩
  have hi := (contMDiffAt_iff.mp (contMDiffAt_id (I := 𝓡 4) (n := ∞) (x := e p))).2
  have hfun : e ∘ (extChartAt (𝓡 4) p).symm = (extChartAt (𝓡 4) (e p)).symm := by
    funext z
    exact chart_inv e he p z
  rw [hfun, show extChartAt (𝓡 4) p p = extChartAt (𝓡 4) (e p) (e p) from chart_value e he p p]
  exact hi

lemma tangent_model (p q : X) :
    tangentCoordChange (𝓡 4) p q q = tangentCoordChange (𝓡 4) (e p) (e q) (e q) := by
  rw [tangentCoordChange_def, tangentCoordChange_def]
  have hfun : extChartAt (𝓡 4) q ∘ (extChartAt (𝓡 4) p).symm =
      extChartAt (𝓡 4) (e q) ∘ (extChartAt (𝓡 4) (e p)).symm := by
    funext z
    change chartAt E q ((chartAt E p).symm z) =
      chartAt E (e q) ((chartAt E (e p)).symm z)
    rw [chart_value e he, chart_inv e he]
  rw [hfun, show extChartAt (𝓡 4) p q = extChartAt (𝓡 4) (e p) (e q) from chart_value e he p q]

end

section

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
  {X : Type} [TopologicalSpace X]

/-- In the preferred chart trivialization a bilinear form acts on
the two inverse changes of tangent coordinates. -/
lemma inner_components
    (h : ∀ q : M, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (p q : M) (hq : q ∈ (chartAt E p).source) (v w : E) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M => TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ)
      p ⟨q, h q⟩).2 v w =
    h q (tangentCoordChange (𝓡 4) p q q v) (tangentCoordChange (𝓡 4) p q q w) := by
  have hh : q ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun x : M => TangentSpace (𝓡 4) x →L[ℝ] ℝ) p).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hq, Set.mem_univ _⟩
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hh,
    TangentBundle.symmL_trivializationAt_eq_core hq]
  simp [tangentCoordChange]
  rfl

variable [ChartedSpace E X] [IsManifold (𝓡 4) ∞ X]
  (e : X ≃ₜ M) (he : ∀ p : X, chartAt E p = e.transOpenPartialHomeomorph (chartAt E (e p)))

include he

lemma metric_model (g : SmoothMetric (M := M)) :
    ∃ g' : SmoothMetric (M := X), ∀ (q : X) (v w : E), g'.inner q v w = g.inner (e q) v w := by
  let h : ∀ q : X, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ :=
    fun q => g.inner (e q)
  refine ⟨{ inner := h, symm := fun q => g.symm (e q), pos := fun q => g.pos (e q),
            isVonNBounded := fun q => g.isVonNBounded (e q), contMDiff := ?_ },
    fun _ _ _ => rfl⟩
  intro p
  rw [contMDiffAt_section]
  have hg := g.contMDiff (e p)
  rw [contMDiffAt_section] at hg
  apply (hg.comp p (smooth_model e he p)).congr_of_eventuallyEq
  filter_upwards [(chartAt E p).open_source.mem_nhds (ChartedSpace.mem_chart_source p)] with q hq
  have hq' : e q ∈ (chartAt E (e p)).source := by
    rw [he] at hq
    exact hq
  ext v w
  dsimp only [Function.comp_apply]
  rw [inner_components h p q hq, inner_components g.inner (e p) (e q) hq',
    tangent_model e he]
  rfl

end

section
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
  {X : Type} [TopologicalSpace X]
variable [ChartedSpace E X] [IsManifold (𝓡 4) ∞ X]
  (e : X ≃ₜ M) (he : ∀ p : X, chartAt E p = e.transOpenPartialHomeomorph (chartAt E (e p)))

include he

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ X] in
lemma target_model (p : X) :
    (chartAt E p).target = (chartAt E (e p)).target := by
  rw [he]
  rfl

/-- Even the total chart formulas off the preferred domains agree. -/
lemma coefficients_model (g : SmoothMetric (M := M)) (g' : SmoothMetric (M := X))
    (hg : ∀ (q : X) (v w : E), g'.inner q v w = g.inner (e q) v w) (p : X) :
    metricInChart g' p = metricInChart g (e p) := by
  have heq : e ∘ (chartAt E p).symm = (chartAt E (e p)).symm := by
    funext z
    exact chart_inv e he p z
  have hwr (z : E) : writtenInExtChartAt (𝓡 4) (𝓡 4) z (chartAt E p).symm =
      writtenInExtChartAt (𝓡 4) (𝓡 4) z (chartAt E (e p)).symm := by
    funext t
    change chartAt E ((chartAt E p).symm z) ((chartAt E p).symm t) =
      chartAt E ((chartAt E (e p)).symm z) ((chartAt E (e p)).symm t)
    rw [chart_value e he, chart_inv e he, chart_inv e he]
  funext z
  have hd : MDifferentiableAt (𝓡 4) (𝓡 4) (chartAt E p).symm z ↔
      MDifferentiableAt (𝓡 4) (𝓡 4) (chartAt E (e p)).symm z := by
    rw [mdifferentiableAt_iff, mdifferentiableAt_iff, hwr, ← e.comp_continuousAt_iff, heq]
  have hh : (mfderiv (𝓡 4) (𝓡 4) (chartAt E p).symm z : E →L[ℝ] E) =
      (mfderiv (𝓡 4) (𝓡 4) (chartAt E (e p)).symm z : E →L[ℝ] E) := by
    by_cases hm : MDifferentiableAt (𝓡 4) (𝓡 4) (chartAt E p).symm z
    · rw [hm.mfderiv, (hd.mp hm).mfderiv, hwr]
    · rw [mfderiv_zero_of_not_mdifferentiableAt hm,
        mfderiv_zero_of_not_mdifferentiableAt (mt hd.mpr hm)]
      rfl
  ext i j
  dsimp only [metricInChart]
  let D : E →L[ℝ] E := mfderiv (𝓡 4) (𝓡 4) (chartAt E p).symm z
  let t : M → E →L[ℝ] E →L[ℝ] ℝ := fun y => g.inner y
  refine (hg ((chartAt E p).symm z) (D (basisVector i)) (D (basisVector j))).trans ?_
  change t (e ((chartAt E p).symm z)) (D (basisVector i)) (D (basisVector j)) = _
  dsimp only [D]
  rw [chart_inv e he p, hh]
  rfl

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ X] in
lemma orientation_model (sign : M → ℝ) (ho : IsOrientation sign) :
    IsOrientation (sign ∘ e) := by
  refine ⟨fun p => ho.1 (e p), ?_⟩
  intro p q z hz hz'
  rw [target_model e he] at hz
  have hs : (chartAt E (e p)).symm z ∈ (chartAt E (e q)).source := by
    rw [← chart_inv e he p z]
    rw [he q] at hz'
    exact hz'
  have ht : (fun w : E => chartAt E q ((chartAt E p).symm w)) =
      (fun w : E => chartAt E (e q) ((chartAt E (e p)).symm w)) := by
    funext w
    rw [chart_value e he, chart_inv e he]
  rw [ht]
  exact ho.2 (e p) (e q) z hz hs

end

end

section

/-- Transfer the pointwise extremum estimate to the global upward
deviation. Retaining the equality case allows a closed pinching bound. -/
lemma extremal_bound (c A B r : ℝ) (hc : c < 0) (hb : 0 ≤ B)
    (hr : B ≤ 2*r) (ha : r ≤ A)
    (hmp : 3*B^2 + c*B ≤ (2*r-B)^2)
    (hrig : 3*B^2 + c*B = (2*r-B)^2 → r = A → 2*A = B)
    (hpin : 4*A^2 ≤ A*B + 2*B^2) : 3*A+c < 0 := by
  rcases hb.eq_or_lt with h | h
  · subst B
    have hA : A ≤ 0 := by nlinarith
    linarith
  by_contra! hn
  have hchain : (2*A-B)^2 ≤ 3*B^2 + c*B := by
    nlinarith only [hpin, mul_nonneg hn h.le]
  have hra : r = A := by
    apply ha.eq_or_lt.resolve_right
    intro hlt
    have hsq : (2*r-B)^2 < (2*A-B)^2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
    linarith
  have hdeg := hrig (le_antisymm hmp (hra.symm ▸ hchain)) hra
  rw [hra, ← hdeg] at hmp
  have hA : 0 < A := by linarith
  nlinarith only [hmp, mul_nonneg hn hA.le, sq_pos_of_pos hA]

end

/-- The maximum principle at a most negative plane. In the geometric
argument r is the greatest upward deviation at its base point. Equality
when r is also the global maximum forces a repeated upper eigenvalue. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SecondCountableTopology M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (M := M)) (sign : M → ℝ) (c : ℝ),
    IsOrientation sign → c < 0 → IsSelfDualEinstein g sign c →
    let S : Set ℝ := {k | ∃ (p : M) (z v w : E), z ∈ (chartAt E p).target ∧
        let G := metricInChart g p
        let D := metricPair G z v v * metricPair G z w w - (metricPair G z v w)^2
        0 < D ∧ k = curvaturePair G z v w v w / D - c/3}
    S.Nonempty → ∃ A B r : ℝ, IsGreatest S A ∧ IsLeast S (-B) ∧
      0 ≤ B ∧ B ≤ 2*r ∧ r ≤ A ∧
      3*B^2 + c*B ≤ (2*r-B)^2 ∧
      (3*B^2 + c*B = (2*r-B)^2 → r = A → 2*A = B)

/-- Global asymmetry of the curvature range. The threshold for A/B
when B is positive is (1 + √33)/8. The constant case is included. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SecondCountableTopology M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (M := M)) (sign : M → ℝ) (c : ℝ),
    IsOrientation sign → c < 0 → IsSelfDualEinstein g sign c →
    let S : Set ℝ := {k | ∃ (p : M) (z v w : E), z ∈ (chartAt E p).target ∧
        let G := metricInChart g p
        let D := metricPair G z v v * metricPair G z w w - (metricPair G z v w)^2
        0 < D ∧ k = curvaturePair G z v w v w / D - c/3}
    ∀ A B : ℝ, IsGreatest S A → IsLeast S (-B) → 4*A^2 ≤ A*B + 2*B^2

lemma model_negative : H1 → H2 →
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SecondCountableTopology M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (M := M)) (sign : M → ℝ) (c : ℝ),
    IsOrientation sign → c < 0 → IsSelfDualEinstein g sign c →
    HasNegativeSectionalCurvature g := by
  intro h₁ h₂ M _ _ _ _ _ _ g sign c ho hc he p z v w hz G hd
  let D := metricPair G z v v * metricPair G z w w - (metricPair G z v w)^2
  change 0 < D at hd
  change curvaturePair G z v w v w < 0
  let S : Set ℝ := {k | ∃ (q : M) (y a b : E), y ∈ (chartAt E q).target ∧
        let G := metricInChart g q
        let D := metricPair G y a a * metricPair G y b b - (metricPair G y a b)^2
        0 < D ∧ k = curvaturePair G y a b a b / D - c/3}
  have hm : curvaturePair G z v w v w / D - c/3 ∈ S :=
    ⟨p,z,v,w,hz,hd,rfl⟩
  obtain ⟨A,B,r,hA,hB,hb,hr,ha,hmp,hrig⟩ :=
    h₁ M g sign c ho hc he ⟨_,hm⟩
  have hpin := h₂ M g sign c ho hc he A B hA hB
  have hupper := hA.2 hm
  have hneg := extremal_bound c A B r hc hb hr ha hmp hrig hpin
  have hk : curvaturePair G z v w v w / D < 0 := by linarith
  simpa only [zero_mul] using (div_lt_iff₀ hd).mp hk

theorem main : H1 → H2 → type_of% @OMA.S_mo_148730.main := by
  intro h₁ h₂ M _ _ _ _ _ _ g sign c ho hc he
  obtain ⟨X,t,⟨e⟩⟩ := small_model M
  let _ : T2Space X := e.symm.t2Space
  let _ : CompactSpace X := e.symm.compactSpace
  let _ : SecondCountableTopology X := e.secondCountableTopology
  obtain ⟨a,i,ha⟩ := rechart e
  obtain ⟨g',hg'⟩ := metric_model e ha g
  have hcoeff := coefficients_model e ha g g' hg'
  have he' : IsSelfDualEinstein g' (sign ∘ e) c := by
    intro q z hz
    rw [target_model e ha] at hz
    rw [hcoeff q]
    exact he (e q) z hz
  have hk := model_negative h₁ h₂ X g' (sign ∘ e) c
    (orientation_model e ha sign ho) hc he'
  intro p
  obtain ⟨q,rfl⟩ := e.surjective p
  intro z v w hz
  rw [← target_model e ha q] at hz
  have hn := hk q z v w hz
  rw [hcoeff q] at hn
  exact hn

end OMA.R_mo_148730_R1
