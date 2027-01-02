import OMAStatements.S_arxiv_2504_00688_c2
import Mathlib

/-!
Proof of arxiv-2504.00688-c2. Source of the argument: Aaron Brunk and Marco F. P. ten Eikelder,
https://arxiv.org/abs/2504.00688 (proof of the theorem on structure-preserving properties): test the phase equation
with mu + g [rho] y, the potential equation with minus the discrete time derivative of phi, the momentum equation with
the new velocity, the continuity equation with p + g {rho} (y - mean y), and add.
-/

open MeasureTheory Matrix OMA.S_arxiv_2504_00688_c2

namespace OMA.NSCH

/-- Essentially bounded, almost everywhere strongly measurable scalar functions on `Ω`. -/
structure Nice {d : ℕ} (Ω : Set (E d)) (F : E d → ℝ) : Prop where
  aesm : AEStronglyMeasurable F (volume.restrict Ω)
  bdd : ∃ C : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |F x| ≤ C

variable {d : ℕ} {Ω : Set (E d)}

theorem Nice.const (c : ℝ) : Nice Ω (fun _ => c) :=
  ⟨aestronglyMeasurable_const, |c|, Filter.Eventually.of_forall fun _ => le_rfl⟩

theorem Nice.add {F G : E d → ℝ} (hF : Nice Ω F) (hG : Nice Ω G) : Nice Ω (fun x => F x + G x) := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨D, hD⟩ := hG.bdd
  refine ⟨hF.aesm.add hG.aesm, C + D, ?_⟩
  filter_upwards [hC, hD] with x h1 h2
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem Nice.mul {F G : E d → ℝ} (hF : Nice Ω F) (hG : Nice Ω G) : Nice Ω (fun x => F x * G x) := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨D, hD⟩ := hG.bdd
  refine ⟨hF.aesm.mul hG.aesm, C * D, ?_⟩
  filter_upwards [hC, hD] with x h1 h2
  rw [abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

theorem Nice.neg {F : E d → ℝ} (hF : Nice Ω F) : Nice Ω (fun x => -F x) := by
  have := (Nice.const (Ω := Ω) (-1)).mul hF
  simpa using this

theorem Nice.sub {F G : E d → ℝ} (hF : Nice Ω F) (hG : Nice Ω G) : Nice Ω (fun x => F x - G x) := by
  have := hF.add hG.neg
  simpa [sub_eq_add_neg] using this

theorem Nice.div_const {F : E d → ℝ} (hF : Nice Ω F) (c : ℝ) : Nice Ω (fun x => F x / c) := by
  have := hF.mul (Nice.const c⁻¹)
  simpa [div_eq_mul_inv] using this

theorem Nice.sum {ι : Type*} (s : Finset ι) {F : ι → E d → ℝ} (hF : ∀ i, Nice Ω (F i)) :
    Nice Ω (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Nice.const (Ω := Ω) 0
  | insert a s ha ih =>
    have := (hF a).add ih
    simpa [Finset.sum_insert ha] using this

theorem Nice.dot {F G : E d → Fin d → ℝ} (hF : ∀ i, Nice Ω (fun x => F x i))
    (hG : ∀ i, Nice Ω (fun x => G x i)) : Nice Ω (fun x => F x ⬝ᵥ G x) :=
  Nice.sum _ fun i => (hF i).mul (hG i)

theorem Nice.mulVec {A : E d → Matrix (Fin d) (Fin d) ℝ} {G : E d → Fin d → ℝ}
    (hA : ∀ i k, Nice Ω (fun x => A x i k))
    (hG : ∀ i, Nice Ω (fun x => G x i)) (i : Fin d) : Nice Ω (fun x => (A x *ᵥ G x) i) :=
  Nice.dot (F := fun x => A x i) (fun k => hA i k) hG

theorem Nice.frob {A B : E d → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i k, Nice Ω (fun x => A x i k)) (hB : ∀ i k, Nice Ω (fun x => B x i k)) :
    Nice Ω (fun x => frob (A x) (B x)) :=
  Nice.sum _ fun i => Nice.sum _ fun k => (hA i k).mul (hB i k)

theorem Nice.comp_cont {F : E d → ℝ} (hF : Nice Ω F) {h : ℝ → ℝ} (hh : Continuous h) :
    Nice Ω (fun x => h (F x)) := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn hh.continuousOn
  refine ⟨hh.comp_aestronglyMeasurable hF.aesm, D, ?_⟩
  filter_upwards [hC] with x h1
  exact hD _ (abs_le.1 h1)

theorem Nice.comp_ext {F : E d → ℝ} (hF : Nice Ω F) {c₁ c₂ : ℝ} {h : ℝ → ℝ}
    (hh : IsPositiveExtension c₁ c₂ h) : Nice Ω (fun x => h (F x)) := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨D, hD⟩ := hh.locally_bounded C
  refine ⟨(hh.measurable.comp_aemeasurable hF.aesm.aemeasurable).aestronglyMeasurable, D, ?_⟩
  filter_upwards [hC] with x h1
  rw [abs_of_nonneg (hh.nonneg _)]
  exact hD _ h1

theorem closure_compact (T : Mesh Ω) : IsCompact (closure Ω) := by
  rw [T.cover]
  refine (T.finite.subset (Set.sep_subset _ _)).isCompact_biUnion fun s _ => ?_
  exact (s.finite_toSet).isCompact_convexHull (𝕜 := ℝ)

theorem finiteMeasure (T : Mesh Ω) : IsFiniteMeasure (volume.restrict Ω) := by
  rw [isFiniteMeasure_restrict]
  exact ((measure_mono subset_closure).trans_lt (closure_compact T).measure_lt_top).ne

theorem Nice.integrable (T : Mesh Ω) {F : E d → ℝ} (hF : Nice Ω F) : Integrable F (volume.restrict Ω) := by
  have := finiteMeasure T
  obtain ⟨C, hC⟩ := hF.bdd
  exact Integrable.of_bound hF.aesm C hC

theorem contDiff_coord (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun x : E d => x i) :=
  (EuclideanSpace.proj i : E d →L[ℝ] ℝ).contDiff

theorem contDiff_poly (q : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : E d => MvPolynomial.eval (fun i => x i) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_coord i)

theorem mesh_ae (hΩ : IsOpen Ω) (T : Mesh Ω) : ∀ᵐ x ∂(volume.restrict Ω),
    ∃ s ∈ T.complex.faces, s.card = d + 1 ∧ x ∈ interior (convexHull ℝ (s : Set (E d))) := by
  have hN : ∀ᵐ x : E d, ∀ s ∈ T.complex.faces, x ∉ frontier (convexHull ℝ (s : Set (E d))) := by
    rw [ae_ball_iff T.finite.countable]
    intro s _
    exact measure_eq_zero_iff_ae_notMem.1 ((convex_convexHull ℝ _).addHaar_frontier volume)
  rw [ae_restrict_iff' hΩ.measurableSet]
  filter_upwards [hN] with x hx hxΩ
  have h1 := subset_closure hxΩ
  rw [T.cover] at h1
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at h1
  obtain ⟨s, ⟨hs, hc⟩, hxs⟩ := h1
  refine ⟨s, hs, hc, ?_⟩
  by_contra hi
  exact hx s hs ⟨subset_closure hxs, hi⟩

theorem pp_eventually {T : Mesh Ω} {k : ℕ} {u : E d → ℝ} (hu : IsPiecewisePoly T k u) {s : Finset (E d)}
    (hs : s ∈ T.complex.faces) (hc : s.card = d + 1) :
    ∃ q : MvPolynomial (Fin d) ℝ, ∀ x ∈ interior (convexHull ℝ (s : Set (E d))),
      u =ᶠ[nhds x] fun x : E d => MvPolynomial.eval (fun i => x i) q := by
  obtain ⟨q, _, hq⟩ := hu.2 s hs hc
  refine ⟨q, fun x hx => ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy using hq y hy

theorem pp_diff (hΩ : IsOpen Ω) {T : Mesh Ω} {k : ℕ} {u : E d → ℝ} (hu : IsPiecewisePoly T k u) :
    ∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ u x := by
  filter_upwards [mesh_ae hΩ T] with x ⟨s, hs, hc, hx⟩
  obtain ⟨q, hq⟩ := pp_eventually hu hs hc
  exact ((hq x hx).differentiableAt_iff).2 ((contDiff_poly q).differentiable (by simp) x)

theorem pp_nice (hΩ : IsOpen Ω) {T : Mesh Ω} {k : ℕ} {u : E d → ℝ} (hu : IsPiecewisePoly T k u) : Nice Ω u := by
  obtain ⟨C, hC⟩ := (closure_compact T).exists_bound_of_continuousOn hu.1
  refine ⟨(hu.1.mono subset_closure).aestronglyMeasurable hΩ.measurableSet, C, ?_⟩
  rw [ae_restrict_iff' hΩ.measurableSet]
  exact Filter.Eventually.of_forall fun x hx => hC x (subset_closure hx)

theorem pp_nice_grad (hΩ : IsOpen Ω) {T : Mesh Ω} {k : ℕ} {u : E d → ℝ} (hu : IsPiecewisePoly T k u)
    (i : Fin d) : Nice Ω (fun x => grad u x i) := by
  have h1 : ∀ s : Finset (E d), ∃ C : ℝ, s ∈ T.complex.faces → s.card = d + 1 →
      ∀ x ∈ interior (convexHull ℝ (s : Set (E d))), |grad u x i| ≤ C := by
    intro s
    by_cases h : s ∈ T.complex.faces ∧ s.card = d + 1
    · obtain ⟨q, hq⟩ := pp_eventually hu h.1 h.2
      have hcont : Continuous fun x : E d =>
          fderiv ℝ (fun x : E d => MvPolynomial.eval (fun i => x i) q) x (EuclideanSpace.single i 1) :=
        ((contDiff_poly q).continuous_fderiv (by simp)).clm_apply continuous_const
      obtain ⟨C, hC⟩ := (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).exists_bound_of_continuousOn
        hcont.continuousOn
      refine ⟨C, fun _ _ x hx => ?_⟩
      have := hC x (interior_subset hx)
      unfold grad
      rw [(hq x hx).fderiv_eq]
      exact this
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose C hC using h1
  obtain ⟨D, hD⟩ := (T.finite.image C).bddAbove
  refine ⟨(measurable_fderiv_apply_const ℝ u _).aestronglyMeasurable, D, ?_⟩
  filter_upwards [mesh_ae hΩ T] with x ⟨s, hs, hc, hx⟩
  exact (hC s hs hc x hx).trans (hD (Set.mem_image_of_mem C hs))

theorem pp_add {T : Mesh Ω} {k : ℕ} {u w : E d → ℝ} (hu : IsPiecewisePoly T k u) (hw : IsPiecewisePoly T k w) :
    IsPiecewisePoly T k (fun x => u x + w x) := by
  refine ⟨hu.1.add hw.1, fun s hs hc => ?_⟩
  obtain ⟨p, hp, hp'⟩ := hu.2 s hs hc
  obtain ⟨q, hq, hq'⟩ := hw.2 s hs hc
  refine ⟨p + q, (MvPolynomial.totalDegree_add p q).trans (max_le hp hq), fun x hx => ?_⟩
  simp [hp' x hx, hq' x hx]

theorem pp_const_mul {T : Mesh Ω} {k : ℕ} {u : E d → ℝ} (c : ℝ) (hu : IsPiecewisePoly T k u) :
    IsPiecewisePoly T k (fun x => c * u x) := by
  refine ⟨continuousOn_const.mul hu.1, fun s hs hc => ?_⟩
  obtain ⟨p, hp, hp'⟩ := hu.2 s hs hc
  refine ⟨c • p, (MvPolynomial.totalDegree_smul_le c p).trans hp, fun x hx => ?_⟩
  simp [hp' x hx]

theorem pp_const (T : Mesh Ω) (k : ℕ) (c : ℝ) : IsPiecewisePoly T k (fun _ => c) :=
  ⟨continuousOn_const, fun _ _ _ => ⟨MvPolynomial.C c, by simp, fun x _ => by simp⟩⟩

theorem pp_coord (T : Mesh Ω) (i : Fin d) : IsPiecewisePoly T 1 (fun x => x i) :=
  ⟨(contDiff_coord i).continuous.continuousOn, fun _ _ _ => ⟨MvPolynomial.X i, by simp, fun x _ => by simp⟩⟩

theorem grad_add {u w : E d → ℝ} {x : E d} (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    grad (fun z => u z + w z) x = grad u x + grad w x := by
  funext k
  simp only [grad, Pi.add_apply]
  rw [fderiv_fun_add hu hw]
  rfl

theorem grad_const_mul {u : E d → ℝ} {x : E d} (c : ℝ) (hu : DifferentiableAt ℝ u x) :
    grad (fun z => c * u z) x = c • grad u x := by
  funext k
  simp only [grad, Pi.smul_apply]
  rw [fderiv_const_mul hu]
  rfl

theorem grad_const (c : ℝ) (x : E d) : grad (fun _ : E d => c) x = 0 := by
  funext k
  simp [grad]

theorem grad_coord (i : Fin d) (x : E d) : grad (fun z : E d => z i) x = Pi.single i 1 := by
  funext k
  have : HasFDerivAt (fun z : E d => z i) (EuclideanSpace.proj i : E d →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : E d →L[ℝ] ℝ).hasFDerivAt
  simp only [grad]
  rw [this.fderiv]
  simp [Pi.single_apply, eq_comm]

/-- Integrability together with the value of the integral. -/
def HasI (Ω : Set (E d)) (F : E d → ℝ) (r : ℝ) : Prop :=
  Integrable F (volume.restrict Ω) ∧ ∫ x in Ω, F x = r

theorem HasI.add {F G : E d → ℝ} {r s : ℝ} (hF : HasI Ω F r) (hG : HasI Ω G s) :
    HasI Ω (fun x => F x + G x) (r + s) :=
  ⟨hF.1.add hG.1, by rw [integral_add hF.1 hG.1, hF.2, hG.2]⟩

theorem HasI.sub {F G : E d → ℝ} {r s : ℝ} (hF : HasI Ω F r) (hG : HasI Ω G s) :
    HasI Ω (fun x => F x - G x) (r - s) :=
  ⟨hF.1.sub hG.1, by rw [integral_sub hF.1 hG.1, hF.2, hG.2]⟩

theorem HasI.cmul {F : E d → ℝ} {r : ℝ} (c : ℝ) (hF : HasI Ω F r) :
    HasI Ω (fun x => c * F x) (c * r) :=
  ⟨hF.1.const_mul c, by rw [integral_const_mul, hF.2]⟩

theorem HasI.eq_of_ae {F G : E d → ℝ} {r s : ℝ} (hF : HasI Ω F r) (hG : HasI Ω G s)
    (h : ∀ᵐ x ∂(volume.restrict Ω), F x = G x) : r = s := by
  rw [← hF.2, ← hG.2]
  exact integral_congr_ae h

theorem Nice.hasI (T : Mesh Ω) {F : E d → ℝ} (hF : Nice Ω F) : HasI Ω F (∫ x in Ω, F x) :=
  ⟨hF.integrable T, rfl⟩

theorem timeAvg_mul {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) (a b : ℝ) :
    timeAvg f τ n a b * (a - b) = f a - f b := by
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f ((a - b) / τ * (t - ((n : ℝ) + 1) * τ) + a))
      (deriv f ((a - b) / τ * (t - ((n : ℝ) + 1) * τ) + a) * ((a - b) / τ)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (a - b) / τ * (t - ((n : ℝ) + 1) * τ) + a) ((a - b) / τ) t := by
      have := (((hasDerivAt_id t).sub_const (((n : ℝ) + 1) * τ)).const_mul ((a - b) / τ)).add_const a
      simpa using this
    exact ((hf.differentiable (by simp) _).hasDerivAt).comp t h1
  have hcont : Continuous fun t : ℝ =>
      deriv f ((a - b) / τ * (t - ((n : ℝ) + 1) * τ) + a) * ((a - b) / τ) :=
    ((hf.continuous_deriv (by simp)).comp (by fun_prop)).mul continuous_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (n : ℝ) * τ) (b := ((n : ℝ) + 1) * τ)
    (fun t _ => hder t) (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const] at hint
  have e1 : (a - b) / τ * (((n : ℝ) + 1) * τ - ((n : ℝ) + 1) * τ) + a = a := by ring
  have e2 : (a - b) / τ * ((n : ℝ) * τ - ((n : ℝ) + 1) * τ) + a = b := by field_simp; ring
  rw [e1, e2] at hint
  rw [← hint, timeAvg]
  ring

theorem frob_stress_nonneg (P : Model d) (s : ℝ) (he : 0 ≤ P.etaExt s) (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ frob (P.stress s A) A := by
  have hd : 0 < (d : ℝ) := by
    have := P.vert.pos
    exact_mod_cast this
  have h1 : frob (P.stress s A) A
      = P.etaExt s * ((∑ i, ∑ k, (A i k + A k i) * A i k) - 2 / (d : ℝ) * A.trace ^ 2) := by
    have h2 : ∀ i k, P.stress s A i k * A i k
        = P.etaExt s * ((A i k + A k i) * A i k)
          + P.etaExt s * (-2 / (d : ℝ) * A.trace) * (if i = k then A i k else 0) := by
      intro i k
      simp only [Model.stress, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
        Matrix.one_apply]
      split_ifs <;> ring
    simp only [frob, h2, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h3 : ∑ i, A i i = A.trace := rfl
    rw [h3]
    ring
  rw [h1]
  refine mul_nonneg he ?_
  have h4 : ∑ i, ∑ k, (A i k + A k i) * A i k = 1 / 2 * ∑ i, ∑ k, (A i k + A k i) ^ 2 := by
    have h5 : ∑ i, ∑ k, (A i k + A k i) * A k i = ∑ i, ∑ k, (A i k + A k i) * A i k := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    have h6 : ∑ i, ∑ k, (A i k + A k i) ^ 2
        = ∑ i, ∑ k, (A i k + A k i) * A i k + ∑ i, ∑ k, (A i k + A k i) * A k i := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [h6, h5]
    ring
  have h7 : ∑ i, (2 * A i i) ^ 2 ≤ ∑ i, ∑ k, (A i k + A k i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := Finset.single_le_sum (f := fun k => (A i k + A k i) ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    refine le_trans (le_of_eq ?_) this
    ring
  have h8 : A.trace ^ 2 ≤ (d : ℝ) * ∑ i, A i i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := fun i => A i i)
    simpa [Matrix.trace] using this
  have h9 : ∑ i, (2 * A i i) ^ 2 = 4 * ∑ i, A i i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h10 : 2 / (d : ℝ) * A.trace ^ 2 ≤ 2 * ∑ i, A i i ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    nlinarith
  rw [h4]
  linarith

theorem dot_sub_self (V W : Fin d → ℝ) :
    (V - W) ⬝ᵥ (V - W) = V ⬝ᵥ V - 2 * (W ⬝ᵥ V) + W ⬝ᵥ W := by
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm V W]
  ring

/-- The pointwise identity behind the energy law: the sum of the four tested equations is the discrete time derivative
of the energy density plus dissipation plus two squares plus the gravity contribution. -/
theorem pointwise {τ γ g α J Am r₁ r₂ : ℝ} (hτ : τ ≠ 0) (hα : J + α * Am = 0)
    (hJ : J = (r₁ - r₂) / 2) (hA : Am = (r₁ + r₂) / 2)
    (a b m p s y ybar fa fb ra rb sv dv : ℝ) (A B G H j V W : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    τ * (((a - b) / τ * (m + g * J * y)
        - (s • V) ⬝ᵥ (G + (g * J) • j)
        + (M *ᵥ (G + α • H)) ⬝ᵥ (G + (g * J) • j))
      + (m * (-(1 / τ) * (a - b)) - γ * (A ⬝ᵥ (-(1 / τ) • (A - B))) - -(1 / τ) * (fa - fb))
      + ((((ra - rb) / τ) • ((1 / 2 : ℝ) • V) + rb • ((1 / τ) • (V - W))) ⬝ᵥ V
        + sv - p * dv + (s • G) ⬝ᵥ V + ((mix r₁ r₂ s * g) • j) ⬝ᵥ V)
      + (dv * (p + g * Am * (y - ybar)) + α * ((M *ᵥ (G + α • H)) ⬝ᵥ (H + (g * Am) • j))))
    = (γ / 2 * (A ⬝ᵥ A) + fa + ra / 2 * (V ⬝ᵥ V) + g * mix r₁ r₂ a * y)
      - (γ / 2 * (B ⬝ᵥ B) + fb + rb / 2 * (W ⬝ᵥ W) + g * mix r₁ r₂ b * y)
      + τ * ((G + α • H) ⬝ᵥ (M *ᵥ (G + α • H)) + sv)
      + (γ / 2 * ((A - B) ⬝ᵥ (A - B)) + rb / 2 * ((V - W) ⬝ᵥ (V - W)))
      + (τ * Am) * (g * (y * dv + V ⬝ᵥ j)) - (τ * Am * ybar) * (g * (1 * dv + V ⬝ᵥ (0 : Fin d → ℝ))) := by
  rw [dot_sub_self, dot_sub_self]
  generalize M *ᵥ (G + α • H) = z
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub,
    smul_eq_mul, dotProduct_zero, mix]
  rw [dotProduct_comm G z, dotProduct_comm H z, dotProduct_comm j V, dotProduct_comm G V, dotProduct_comm A B]
  subst hJ hA
  field_simp
  linear_combination (2 * τ * g * (z ⬝ᵥ j)) * hα

/-- One time step. -/
theorem step (hΩ : IsOpen Ω) (T : Mesh Ω) (P : Model d) (hP : P.Admissible) {τ : ℝ} (hτ : 0 < τ) (n : ℕ)
    {a b m p s : E d → ℝ} {V W U : E d → Fin d → ℝ}
    (ha : IsPiecewisePoly T 1 a) (hb : IsPiecewisePoly T 1 b) (hm : IsPiecewisePoly T 1 m)
    (hp : IsPiecewisePoly T 1 p) (hs : IsPiecewisePoly T 1 s)
    (hV : ∀ i, IsPiecewisePoly T 2 (fun x => V x i)) (hW : ∀ i, IsPiecewisePoly T 2 (fun x => W x i))
    (ybar : ℝ)
    (e1 : (∫ x in Ω, (a x - b x) / τ * (m x + P.g * ((P.ρ₁ - P.ρ₂) / 2) * x P.vert))
      - (∫ x in Ω, (s x • V x) ⬝ᵥ grad (fun z => m z + P.g * ((P.ρ₁ - P.ρ₂) / 2) * z P.vert) x)
      + (∫ x in Ω, (P.M (s x) *ᵥ grad (fun z => m z + P.α * p z) x) ⬝ᵥ
          grad (fun z => m z + P.g * ((P.ρ₁ - P.ρ₂) / 2) * z P.vert) x) = 0)
    (e2 : (∫ x in Ω, m x * (-(1 / τ) * (a x - b x)))
      - P.γ * (∫ x in Ω, grad a x ⬝ᵥ grad (fun z => -(1 / τ) * (a z - b z)) x)
      - (∫ x in Ω, timeAvg P.f τ n (a x) (b x) * (-(1 / τ) * (a x - b x))) = 0)
    (e3 : (∫ x in Ω, (((P.rhoExt (a x) - P.rhoExt (b x)) / τ) • ((1 / 2 : ℝ) • V x)
        + P.rhoExt (b x) • ((1 / τ) • (V x - W x))) ⬝ᵥ V x)
      + cskw Ω U V V
      + (∫ x in Ω, frob (P.stress (s x) (gradv V x)) (gradv V x))
      - (∫ x in Ω, p x * div V x)
      + (∫ x in Ω, (s x • grad m x) ⬝ᵥ V x)
      + (∫ x in Ω, ((P.ρ (s x) * P.g) • P.j) ⬝ᵥ V x) = 0)
    (e4 : (∫ x in Ω, div V x * (p x + P.g * ((P.ρ₁ + P.ρ₂) / 2) * (x P.vert - ybar)))
      + P.α * (∫ x in Ω, (P.M (s x) *ᵥ grad (fun z => m z + P.α * p z) x) ⬝ᵥ
          grad (fun z => p z + P.g * ((P.ρ₁ + P.ρ₂) / 2) * (z P.vert - ybar)) x) = 0)
    (g1 : P.g * (∫ x in Ω, (x P.vert * div V x + V x ⬝ᵥ grad (fun z : E d => z P.vert) x)) = 0)
    (g0 : P.g * (∫ x in Ω, ((1 : ℝ) * div V x + V x ⬝ᵥ grad (fun _ : E d => (1 : ℝ)) x)) = 0) :
    P.energy Ω a V + τ * P.dissipation Ω s (fun z => m z + P.α * p z) V ≤ P.energy Ω b W := by
  have hy := pp_coord T P.vert
  have hξ : IsPiecewisePoly T 1 (fun z => m z + P.α * p z) := pp_add hm (pp_const_mul _ hp)
  have hψ : IsPiecewisePoly T 1 (fun z => m z + P.g * ((P.ρ₁ - P.ρ₂) / 2) * z P.vert) :=
    pp_add hm (pp_const_mul _ hy)
  have hab : IsPiecewisePoly T 1 (fun z => a z - b z) := by
    have := pp_add ha (pp_const_mul (-1) hb)
    simpa [sub_eq_add_neg] using this
  have hχ : IsPiecewisePoly T 1 (fun z => -(1 / τ) * (a z - b z)) := pp_const_mul _ hab
  have hyb : IsPiecewisePoly T 1 (fun z : E d => z P.vert - ybar) := by
    have := pp_add hy (pp_const T 1 (-ybar))
    simpa [sub_eq_add_neg] using this
  have hq : IsPiecewisePoly T 1 (fun z => p z + P.g * ((P.ρ₁ + P.ρ₂) / 2) * (z P.vert - ybar)) :=
    pp_add hp (pp_const_mul _ hyb)
  have na := pp_nice hΩ ha
  have nb := pp_nice hΩ hb
  have nm := pp_nice hΩ hm
  have np := pp_nice hΩ hp
  have ns := pp_nice hΩ hs
  have ny := pp_nice hΩ hy
  have nV := fun i => pp_nice hΩ (hV i)
  have nW := fun i => pp_nice hΩ (hW i)
  have nga := pp_nice_grad hΩ ha
  have ngb := pp_nice_grad hΩ hb
  have ngm := pp_nice_grad hΩ hm
  have ngξ := pp_nice_grad hΩ hξ
  have ngψ := pp_nice_grad hΩ hψ
  have ngχ := pp_nice_grad hΩ hχ
  have ngq := pp_nice_grad hΩ hq
  have nJ : ∀ i k, Nice Ω (fun x => gradv V x i k) := fun i k => pp_nice_grad hΩ (hV i) k
  have ndiv : Nice Ω (fun x => div V x) := by
    have h1 : Nice Ω (fun x => ∑ i, gradv V x i i) := Nice.sum Finset.univ fun i => nJ i i
    exact h1
  have nM : ∀ i k, Nice Ω (fun x => P.M (s x) i k) := fun i k =>
    ns.comp_cont (h := fun t => P.M t i k) (hP.M_continuous.matrix_elem i k)
  have nMξ := Nice.mulVec nM ngξ
  have nra := na.comp_ext hP.rhoExt_ext
  have nrb := nb.comp_ext hP.rhoExt_ext
  have nη := ns.comp_ext hP.etaExt_ext
  have hmix : Continuous (fun t => P.ρ t) := by
    unfold Model.ρ mix
    fun_prop
  have nρa := na.comp_cont hmix
  have nρb := nb.comp_cont hmix
  have nρs := ns.comp_cont hmix
  have nfa := na.comp_cont hP.f_smooth.continuous
  have nfb := nb.comp_cont hP.f_smooth.continuous
  have nS : ∀ i k, Nice Ω (fun x => P.stress (s x) (gradv V x) i k) := by
    intro i k
    have h1 : Nice Ω (fun x => P.etaExt (s x) * (2 * (1 / 2 * (gradv V x i k + gradv V x k i))
        + -2 / (d : ℝ) * div V x * (1 : Matrix (Fin d) (Fin d) ℝ) i k)) :=
      nη.mul (((Nice.const _).mul ((Nice.const _).mul ((nJ i k).add (nJ k i)))).add
        (((Nice.const _).mul ndiv).mul (Nice.const _)))
    exact h1
  have nSV := Nice.frob nS nJ
  have nVi := nV
  have t1 := (((na.sub nb).div_const τ).mul (pp_nice hΩ hψ)).hasI T
  have t2 := (Nice.dot (F := fun x => s x • V x) (fun i => ns.mul (nV i)) ngψ).hasI T
  have t3 := (Nice.dot nMξ ngψ).hasI T
  have t4 := (nm.mul (pp_nice hΩ hχ)).hasI T
  have t5 := (Nice.dot nga ngχ).hasI T
  have hT6 : (fun x => timeAvg P.f τ n (a x) (b x) * (-(1 / τ) * (a x - b x)))
      = fun x => -(1 / τ) * (P.f (a x) - P.f (b x)) := by
    funext x
    rw [← timeAvg_mul hP.f_smooth hτ n (a x) (b x)]
    ring
  rw [hT6] at e2
  have t6 := ((Nice.const (Ω := Ω) (-(1 / τ))).mul (nfa.sub nfb)).hasI T
  have t7 := (Nice.dot (F := fun x => (((P.rhoExt (a x) - P.rhoExt (b x)) / τ) • ((1 / 2 : ℝ) • V x)
        + P.rhoExt (b x) • ((1 / τ) • (V x - W x))))
      (fun i => (((nra.sub nrb).div_const τ).mul ((Nice.const _).mul (nV i))).add
        (nrb.mul ((Nice.const _).mul ((nV i).sub (nW i))))) nV).hasI T
  have t8 := nSV.hasI T
  have t9 := (np.mul ndiv).hasI T
  have t10 := (Nice.dot (F := fun x => s x • grad m x) (fun i => ns.mul (ngm i)) nV).hasI T
  have t11 := (Nice.dot (F := fun x => (P.ρ (s x) * P.g) • P.j)
    (fun i => (nρs.mul (Nice.const _)).mul (Nice.const _)) nV).hasI T
  have t12 := (ndiv.mul (pp_nice hΩ hq)).hasI T
  have t13 := (Nice.dot nMξ ngq).hasI T
  have t14 := ((ny.mul ndiv).add (Nice.dot nV (pp_nice_grad hΩ hy))).hasI T
  have t15 := (((Nice.const (Ω := Ω) 1).mul ndiv).add (Nice.dot nV (pp_nice_grad hΩ (pp_const T 1 1)))).hasI T
  have E1 : HasI Ω _ (P.energy Ω a V) := ((((((Nice.const _).mul (Nice.dot nga nga)).add nfa).add
    ((nra.div_const 2).mul (Nice.dot nV nV))).add (((Nice.const P.g).mul nρa).mul ny))).hasI T
  have E0 : HasI Ω _ (P.energy Ω b W) := ((((((Nice.const _).mul (Nice.dot ngb ngb)).add nfb).add
    ((nrb.div_const 2).mul (Nice.dot nW nW))).add (((Nice.const P.g).mul nρb).mul ny))).hasI T
  have D1 : HasI Ω _ (P.dissipation Ω s (fun z => m z + P.α * p z) V) := ((Nice.dot ngξ nMξ).add nSV).hasI T
  have R1 := (((Nice.const (Ω := Ω) (P.γ / 2)).mul (Nice.dot (F := fun x => grad a x - grad b x)
    (G := fun x => grad a x - grad b x) (fun i => (nga i).sub (ngb i)) (fun i => (nga i).sub (ngb i)))).add
    ((nrb.div_const 2).mul (Nice.dot (F := fun x => V x - W x) (G := fun x => V x - W x)
      (fun i => (nV i).sub (nW i)) (fun i => (nV i).sub (nW i))))).hasI T
  have L := ((((t1.sub t2).add t3).add ((t4.sub (t5.cmul P.γ)).sub t6)).add
    ((((t7.add t8).sub t9).add t10).add t11)).add (t12.add (t13.cmul P.α)) |>.cmul τ
  have R := ((((E1.sub E0).add (D1.cmul τ)).add R1).add ((t14.cmul P.g).cmul (τ * ((P.ρ₁ + P.ρ₂) / 2)))).sub
    ((t15.cmul P.g).cmul (τ * ((P.ρ₁ + P.ρ₂) / 2) * ybar))
  have hα : (P.ρ₁ - P.ρ₂) / 2 + P.α * ((P.ρ₁ + P.ρ₂) / 2) = 0 := by
    have := hP.ρ_pos.ne'
    unfold Model.α
    field_simp
    try ring
  have hae := L.eq_of_ae R (by
    filter_upwards [pp_diff hΩ ha, pp_diff hΩ hb, pp_diff hΩ hm, pp_diff hΩ hp, pp_diff hΩ hy] with x da db dm dp dy
    have gξ : grad (fun z => m z + P.α * p z) x = grad m x + P.α • grad p x := by
      rw [grad_add dm (dp.const_mul _), grad_const_mul _ dp]
    have gψ : grad (fun z => m z + P.g * ((P.ρ₁ - P.ρ₂) / 2) * z P.vert) x
        = grad m x + (P.g * ((P.ρ₁ - P.ρ₂) / 2)) • P.j := by
      rw [grad_add dm (dy.const_mul _), grad_const_mul _ dy, grad_coord]
      rfl
    have gχ : grad (fun z => -(1 / τ) * (a z - b z)) x = -(1 / τ) • (grad a x - grad b x) := by
      have h1 : (fun z => a z - b z) = fun z => a z + (-1) * b z := by
        funext z
        ring
      rw [grad_const_mul _ (da.fun_sub db), h1, grad_add da (db.const_mul _), grad_const_mul _ db]
      congr 1
      rw [neg_one_smul, sub_eq_add_neg]
    have gq : grad (fun z => p z + P.g * ((P.ρ₁ + P.ρ₂) / 2) * (z P.vert - ybar)) x
        = grad p x + (P.g * ((P.ρ₁ + P.ρ₂) / 2)) • P.j := by
      have h1 : (fun z : E d => z P.vert - ybar) = fun z => z P.vert + (-ybar) := by
        funext z
        ring
      rw [grad_add dp ((dy.sub_const _).const_mul _), grad_const_mul _ (dy.sub_const _), h1,
        grad_add dy (differentiableAt_const _), grad_coord, grad_const, add_zero]
      rfl
    have key := pointwise (γ := P.γ) (g := P.g) hτ.ne' hα rfl rfl (a x) (b x) (m x) (p x) (s x) (x P.vert) ybar
      (P.f (a x)) (P.f (b x)) (P.rhoExt (a x)) (P.rhoExt (b x))
      (frob (P.stress (s x) (gradv V x)) (gradv V x)) (div V x)
      (grad a x) (grad b x) (grad m x) (grad p x) P.j (V x) (W x) (P.M (s x))
    rw [← gξ, ← gψ, ← gχ, ← gq, ← grad_const 1 x] at key
    have hj : grad (fun z : E d => z P.vert) x = P.j := grad_coord _ _
    beta_reduce
    rw [hj]
    exact key)
  have hc : cskw Ω U V V = 0 := by
    unfold cskw
    ring
  rw [hc] at e3
  have hR : 0 ≤ ∫ x in Ω, (P.γ / 2 * ((grad a x - grad b x) ⬝ᵥ (grad a x - grad b x))
      + P.rhoExt (b x) / 2 * ((V x - W x) ⬝ᵥ (V x - W x))) := by
    refine integral_nonneg fun x => ?_
    have h1 := hP.γ_pos
    have h2 := hP.rhoExt_ext.nonneg (b x)
    have h3 : ∀ z : Fin d → ℝ, 0 ≤ z ⬝ᵥ z := fun z => Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h4 := h3 (grad a x - grad b x)
    have h5 := h3 (V x - W x)
    show 0 ≤ _ + _
    positivity
  rw [g1, g0] at hae
  have hzero : ∀ t : ℝ, t = 0 → τ * t = 0 := fun t ht => by rw [ht, mul_zero]
  rw [hzero _ (by linear_combination e1 + e2 + e3 + e4)] at hae
  linarith

theorem scalar_lin {bc : BoundaryCondition d} {u w : E d → ℝ} (c : ℝ) (hu : bc.Scalar Ω u) (hw : bc.Scalar Ω w) :
    bc.Scalar Ω (fun x => c * (u x - w x)) := by
  cases bc with
  | periodic L =>
    intro i x hx h0
    show c * (u _ - w _) = c * (u x - w x)
    rw [hu i x hx h0, hw i x hx h0]
  | walls Γ => trivial

theorem scalar_const (bc : BoundaryCondition d) (c : ℝ) : bc.Scalar Ω (fun _ => c) := by
  cases bc with
  | periodic L => intro i x _ _; rfl
  | walls Γ => trivial

theorem scalar_add_grav {P : Model d} {bc : BoundaryCondition d} (hbc : bc.Fits P Ω) {u : E d → ℝ}
    (c : ℝ) (r : E d → ℝ) (hu : bc.Scalar Ω u) : bc.Scalar Ω (fun x => u x + P.g * c * r x) := by
  cases bc with
  | periodic L =>
    intro i x hx h0
    have hg : P.g = 0 := hbc.2.2
    simp only [hg, zero_mul, add_zero]
    exact hu i x hx h0
  | walls Γ => trivial

theorem trace_grav {P : Model d} {bc : BoundaryCondition d} (hbc : bc.Fits P Ω) {v : E d → Fin d → ℝ}
    (hv : bc.Velocity Ω v) {q : E d → ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q) :
    P.g * (∫ x in Ω, (q x * div v x + v x ⬝ᵥ grad q x)) = 0 := by
  cases bc with
  | periodic L =>
    have hg : P.g = 0 := hbc.2.2
    rw [hg, zero_mul]
  | walls Γ => rw [hv.2 q hq, mul_zero]

theorem dissipation_nonneg {P : Model d} (hP : P.Admissible) (s ξ : E d → ℝ) (v : E d → Fin d → ℝ) :
    0 ≤ P.dissipation Ω s ξ v := by
  refine integral_nonneg fun x => ?_
  have h1 := (hP.M_posSemidef (s x)).dotProduct_mulVec_nonneg (grad ξ x)
  rw [star_trivial] at h1
  exact add_nonneg h1 (frob_stress_nonneg P _ (hP.etaExt_ext.nonneg _) _)

theorem exists_mean (T : Mesh Ω) {y : E d → ℝ} (hy : Integrable y (volume.restrict Ω)) :
    ∃ c : ℝ, ∫ x in Ω, (y x - c) = 0 := by
  have := finiteMeasure T
  refine ⟨(∫ x in Ω, y x) / (volume.restrict Ω).real Set.univ, ?_⟩
  rw [integral_sub hy (integrable_const _), integral_const, smul_eq_mul]
  by_cases h : (volume.restrict Ω).real Set.univ = 0
  · have h0 : volume.restrict Ω = 0 := by
      rw [measureReal_eq_zero_iff] at h
      exact Measure.measure_univ_eq_zero.1 h
    simp [h0]
  · field_simp
    try ring

theorem mass_step (hΩ : IsOpen Ω) {P : Model d} {T : Mesh Ω} {bc : BoundaryCondition d} {τ : ℝ} (hτ : 0 < τ) {N : ℕ}
    {φ : ℕ → E d → ℝ} {v : ℕ → E d → Fin d → ℝ} {μ p : ℕ → E d → ℝ}
    {φs : ℕ → E d → ℝ} {vs : ℕ → E d → Fin d → ℝ}
    (h : IsSolution P T bc τ N φ v μ p φs vs) (n : ℕ) (hn : n < N) :
    (∫ x in Ω, φ (n + 1) x) = ∫ x in Ω, φ n x := by
  have h1 := h.phase n hn (fun _ => 1) ⟨pp_const T 1 1, scalar_const bc 1⟩
  simp only [grad_const, dotProduct_zero, integral_zero, sub_zero, add_zero, mul_one] at h1
  have ia := (pp_nice hΩ (h.φ_mem (n + 1) hn).1).integrable T
  have ib := (pp_nice hΩ (h.φ_mem n hn.le).1).integrable T
  rw [integral_div, integral_sub ia ib] at h1
  have h2 := (div_eq_zero_iff.1 h1).resolve_right hτ.ne'
  linarith

theorem energy_step (hΩ : IsOpen Ω) {P : Model d} (hP : P.Admissible) {T : Mesh Ω} {bc : BoundaryCondition d}
    (hbc : bc.Fits P Ω) {τ : ℝ} (hτ : 0 < τ) {N : ℕ}
    {φ : ℕ → E d → ℝ} {v : ℕ → E d → Fin d → ℝ} {μ p : ℕ → E d → ℝ}
    {φs : ℕ → E d → ℝ} {vs : ℕ → E d → Fin d → ℝ}
    (h : IsSolution P T bc τ N φ v μ p φs vs) (n : ℕ) (hn : n < N) :
    P.energy Ω (φ (n + 1)) (v (n + 1))
          + τ * P.dissipation Ω (φs n) (fun z => μ (n + 1) z + P.α * p (n + 1) z) (v (n + 1))
        ≤ P.energy Ω (φ n) (v n) := by
  have hy := pp_coord T P.vert
  obtain ⟨c, hc⟩ := exists_mean T ((pp_nice hΩ hy).integrable T)
  have ha := h.φ_mem (n + 1) hn
  have hb := h.φ_mem n hn.le
  have hm := h.μ_mem n hn
  have hp := h.p_mem n hn
  have hs := h.φs_mem n hn
  have hV := h.v_mem (n + 1) hn
  have hW := h.v_mem n hn.le
  have hyb : IsPiecewisePoly T 1 (fun z : E d => z P.vert - c) := by
    have := pp_add hy (pp_const T 1 (-c))
    simpa [sub_eq_add_neg] using this
  have hab : IsPiecewisePoly T 1 (fun z => φ (n + 1) z - φ n z) := by
    have := pp_add ha.1 (pp_const_mul (-1) hb.1)
    simpa [sub_eq_add_neg] using this
  refine step hΩ T P hP hτ n ha.1 hb.1 hm.1 hp.1.1 hs.1 hV.1 hW.1 c
    (h.phase n hn _ ⟨pp_add hm.1 (pp_const_mul _ hy), scalar_add_grav hbc _ _ hm.2⟩)
    (h.potential n hn _ ⟨pp_const_mul _ hab, scalar_lin _ ha.2 hb.2⟩)
    (h.momentum n hn _ hV)
    (h.continuity n hn _ ⟨⟨pp_add hp.1.1 (pp_const_mul _ hyb), scalar_add_grav hbc _ _ hp.1.2⟩, ?_⟩)
    (trace_grav hbc hV.2 (contDiff_coord P.vert))
    (trace_grav hbc hV.2 contDiff_const)
  have ip := (pp_nice hΩ hp.1.1).integrable T
  have iy := (pp_nice hΩ hyb).integrable T
  rw [integral_add ip (iy.const_mul _), integral_const_mul, hc, hp.2]
  ring

end OMA.NSCH

open OMA.NSCH in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00688_c2.main := by
  intro d P hP Ω hΩ T bc hbc τ hτ N φ v μ p φs vs h n hn
  have hmass : ∀ k ≤ N, (∫ x in Ω, φ k x) = ∫ x in Ω, φ 0 x := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; rw [mass_step hΩ hτ h k hk, ih (by omega)]
  have hdis : ∀ k, 0 ≤ P.dissipation Ω (φs k) (fun z => μ (k + 1) z + P.α * p (k + 1) z) (v (k + 1)) :=
    fun k => dissipation_nonneg hP _ _ _
  have hen : ∀ k ≤ N, P.energy Ω (φ k) (v k) ≤ P.energy Ω (φ 0) (v 0) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      have h1 := energy_step hΩ hP hbc hτ h k hk
      have h2 := mul_nonneg hτ.le (hdis k)
      have h3 := ih (by omega)
      linarith
  have hρ : ∀ k ≤ N, (∫ x in Ω, P.ρ (φ k x))
      = (∫ _x in Ω, (P.ρ₁ + P.ρ₂) / 2) + (P.ρ₁ - P.ρ₂) / 2 * ∫ x in Ω, φ k x := by
    intro k hk
    have := finiteMeasure T
    have i1 := (pp_nice hΩ (h.φ_mem k hk).1).integrable T
    rw [← integral_const_mul, ← integral_add (integrable_const _) (i1.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Model.ρ, mix]
    ring
  refine ⟨hmass (n + 1) hn, ?_, energy_step hΩ hP hbc hτ h n hn, hdis n, hen (n + 1) hn⟩
  rw [hρ (n + 1) hn, hρ 0 (Nat.zero_le _), hmass (n + 1) hn]
