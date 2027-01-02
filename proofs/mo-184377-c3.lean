import OMAStatements.S_mo_184377_c3
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
# Positive cone comparison and the Markov Poisson equation

Completing the square gives order preservation and concavity. Almost surely
H is invertible, by Fubini along the scalar matrices. Comparing first to gain
zero and then to A H⁻¹ yields a sublinear expected trace along the ray sW
by dominated convergence. No inverse moment of H is needed.

For any increasing concave cost f, the excess of its l-step expectation
starting at X over that at zero is bounded by (1 + trace X / w) times the
next increment at zero. Sum those excesses for the Poisson solution.
Applying the same comparison after any additional number of steps yields
a geometric error estimate. The difference of two putative solutions with
different constants would have linearly diverging expectation.
-/

open OMA.S_mo_184377_c3
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped MatrixOrder ENNReal NNReal Topology

namespace OMA.P_mo_184377_c3

variable {n : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2dfacdac67571fa5610a19c198fc8339610fe900/statements/mo-184377-c2.lean#L9-L28 (via LTS Wiki)
-- Credit: @kent234535

/-! ## Completing the square -/

noncomputable def trial (A Z W H X K : Mat n) : Mat n :=
  (A - K*H) * X * (A - K*H)ᵀ + K * Z * Kᵀ + W

noncomputable def gain (A Z H X : Mat n) : Mat n :=
  A * X * Hᵀ * (H * X * Hᵀ + Z)⁻¹

lemma sandwich {X : Mat n} (hx : 0 ≤ X) (B : Mat n) : 0 ≤ B * X * Bᵀ := by
  rw [Matrix.nonneg_iff_posSemidef] at *
  simpa only [conjTranspose_eq_transpose_of_trivial] using hx.mul_mul_conjTranspose_same B

lemma denominator {Z X : Mat n} (hz : Z.PosDef) (hx : 0 ≤ X) (H : Mat n) :
    (H * X * Hᵀ + Z).PosDef :=
  PosDef.posSemidef_add (Matrix.nonneg_iff_posSemidef.mp (sandwich hx H)) hz

lemma gain_eq (A H : Mat n) {Z X : Mat n} (hz : Z.PosDef) (hx : 0 ≤ X) :
    gain A Z H X * (H * X * Hᵀ + Z) = A * X * Hᵀ := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (denominator hz hx H).isUnit
  rw [gain, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, mul_one]

lemma gain_eq' (A H : Mat n) {Z X : Mat n} (hz : Z.PosDef) (hx : 0 ≤ X) :
    (H * X * Hᵀ + Z) * (gain A Z H X)ᵀ = H * X * Aᵀ := by
  have hu := congrArg Matrix.transpose (gain_eq A H hz hx)
  rw [Matrix.transpose_mul, ← conjTranspose_eq_transpose_of_trivial (H * X * Hᵀ + Z),
    (denominator hz hx H).isHermitian.eq, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_mul, ← conjTranspose_eq_transpose_of_trivial X,
    (Matrix.nonneg_iff_posSemidef.mp hx).isHermitian.eq, ← Matrix.mul_assoc] at hu
  exact hu

lemma completion (A W H K : Mat n) {Z X : Mat n} (hz : Z.PosDef) (hx : 0 ≤ X) :
    trial A Z W H X K - step A Z W H X =
      (K - gain A Z H X) * (H * X * Hᵀ + Z) * (K - gain A Z H X)ᵀ := by
  rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc K _ (gain A Z H X)ᵀ,
    Matrix.mul_assoc (gain A Z H X) _ (gain A Z H X)ᵀ, gain_eq' A H hz hx, gain_eq A H hz hx]
  unfold trial step gain
  rw [Matrix.transpose_sub, Matrix.transpose_mul]
  noncomm_ring

lemma step_le (A W H K : Mat n) {Z X : Mat n} (hz : Z.PosDef) (hx : 0 ≤ X) :
    step A Z W H X ≤ trial A Z W H X K := by
  rw [← sub_nonneg, completion A W H K hz hx]
  exact sandwich (Matrix.nonneg_iff_posSemidef.mpr (denominator hz hx H).posSemidef) _

lemma trial_gain (A W H : Mat n) {Z X : Mat n} (hz : Z.PosDef) (hx : 0 ≤ X) :
    trial A Z W H X (gain A Z H X) = step A Z W H X := by
  apply sub_eq_zero.mp
  rw [completion _ _ _ _ hz hx, sub_self, zero_mul, zero_mul]

lemma step_nonneg (A H : Mat n) {Z W X : Mat n} (hz : Z.PosDef) (hw : 0 ≤ W) (hx : 0 ≤ X) :
    0 ≤ step A Z W H X := by
  rw [← trial_gain A W H hz hx]
  exact add_nonneg (add_nonneg (sandwich hx _) (sandwich
    (Matrix.nonneg_iff_posSemidef.mpr hz.posSemidef) _)) hw

/-! ## Order, concavity and trace bounds -/

lemma mat_scale {t : ℝ} (ht : 0 ≤ t) {X Y : Mat n} (h : X ≤ Y) : t • X ≤ t • Y := by
  rw [← sub_nonneg, ← smul_sub, Matrix.nonneg_iff_posSemidef]
  exact (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).smul ht

lemma sandwich_mono {X Y : Mat n} (h : X ≤ Y) (B : Mat n) : B * X * Bᵀ ≤ B * Y * Bᵀ := by
  have hh := sandwich (sub_nonneg.mpr h) B
  rwa [Matrix.mul_sub, Matrix.sub_mul, sub_nonneg] at hh

lemma trial_diff (A Z W H X Y K : Mat n) :
    trial A Z W H X K - trial A Z W H Y K = (A - K*H) * (X-Y) * (A - K*H)ᵀ := by
  unfold trial
  noncomm_ring

lemma step_growth (A W H : Mat n) {Z U V X : Mat n} (hz : Z.PosDef)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hx : 0 ≤ X)
    {t : ℝ} (ht : 1 ≤ t) (h : X - U ≤ t • (V - U)) :
    step A Z W H X - step A Z W H U ≤ t • (step A Z W H V - step A Z W H U) := by
  let K := gain A Z H V
  have ha : trial A Z W H X K - trial A Z W H U K ≤
      t • (trial A Z W H V K - trial A Z W H U K) := by
    rw [trial_diff, trial_diff]
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using sandwich_mono h (A - K*H)
  have he : trial A Z W H V K = step A Z W H V := trial_gain A W H hz hv
  rw [he] at ha
  have hb := mat_scale (sub_nonneg.mpr ht) (step_le A W H K hz hu)
  simp only [sub_smul, one_smul] at hb
  apply le_trans (sub_le_sub (step_le A W H K hz hx) le_rfl)
  rw [smul_sub] at ha ⊢
  rw [← sub_nonneg]
  convert add_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb) using 1
  abel

lemma rotate_mono (U : Matrix.unitaryGroup (Fin n) ℝ) :
    Monotone (Unitary.conjStarAlgAut ℝ (Mat n) U) := by
  intro X Y h
  have hh := sandwich_mono h U.val
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial U.val] at hh
  exact hh

lemma trace_bound {X : Mat n} (hx : 0 ≤ X) : X ≤ X.trace • (1 : Mat n) := by
  have hp := Matrix.nonneg_iff_posSemidef.mp hx
  let U := hp.isHermitian.eigenvectorUnitary
  have hu : diagonal (RCLike.ofReal ∘ hp.isHermitian.eigenvalues : Fin n → ℝ) ≤
      X.trace • (1 : Mat n) := by
    rw [Matrix.le_iff, Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    intro i
    rw [sub_nonneg, hp.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.single_le_sum (f:=fun j => hp.isHermitian.eigenvalues j)
      (fun j _ => hp.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hv := rotate_mono U hu
  rw [map_smul, map_one] at hv
  exact hp.isHermitian.spectral_theorem.le.trans hv

lemma lower_bound [NeZero n] {W : Mat n} (hw : W.PosDef) :
    ∃ w : ℝ, 0 < w ∧ w • (1 : Mat n) ≤ W := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ hw.isHermitian.eigenvalues Finset.univ_nonempty
  let w := hw.isHermitian.eigenvalues i
  refine ⟨w,hw.eigenvalues_pos i,?_⟩
  have hu : w • (1 : Mat n) ≤
      diagonal (RCLike.ofReal ∘ hw.isHermitian.eigenvalues : Fin n → ℝ) := by
    rw [Matrix.le_iff, Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    exact fun j => sub_nonneg.mpr (hi j (Finset.mem_univ j))
  have hv := rotate_mono hw.isHermitian.eigenvectorUnitary hu
  rw [map_smul, map_one] at hv
  exact hv.trans hw.isHermitian.spectral_theorem.ge

lemma tr_mono {X Y : Mat n} (h : X ≤ Y) : X.trace ≤ Y.trace := by
  have ht := (Matrix.le_iff.mp h).trace_nonneg
  rwa [Matrix.trace_sub, sub_nonneg] at ht

lemma tr_nonneg {X : Mat n} (h : 0 ≤ X) : 0 ≤ X.trace :=
  (Matrix.nonneg_iff_posSemidef.mp h).trace_nonneg

lemma step_tr (A W H : Mat n) {Z X : Mat n} (hz : Z.PosDef) (hx : 0 ≤ X) :
    (step A Z W H X).trace ≤ X.trace * (A*Aᵀ).trace + W.trace := by
  have hh := sandwich_mono (trace_bound hx) A
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at hh
  have hl := step_le A W H 0 hz hx
  simp only [trial, zero_mul, sub_zero, add_zero] at hl
  apply (tr_mono (hl.trans (add_le_add_left hh W))).trans
  rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

lemma step_fixed (A W : Mat n) {Z H X : Mat n} (hz : Z.PosDef) (hx : 0 ≤ X)
    (hu : IsUnit H.det) :
    (step A Z W H X).trace ≤ (A*H⁻¹ * Z * (A*H⁻¹)ᵀ + W).trace := by
  have hl := step_le A W H (A*H⁻¹) hz hx
  unfold trial at hl
  rw [Matrix.mul_assoc A H⁻¹ H, Matrix.nonsing_inv_mul H hu, mul_one, sub_self, zero_mul, zero_mul, zero_add] at hl
  exact tr_mono hl

lemma step_zero (A Z W H : Mat n) : step A Z W H 0 = W := by
  simp [step]

/-! ## Continuity and measurable costs of linear growth -/

instance lawProbability (n : ℕ) : IsProbabilityMeasure (law n) := by
  unfold law
  infer_instance

lemma Wnonneg (D : Model n) : 0 ≤ D.W :=
  Matrix.nonneg_iff_posSemidef.mpr D.hw.posSemidef

lemma update_nonneg (D : Model n) {X : Mat n} (hx : 0 ≤ X) (y : Noise n) :
    0 ≤ update D X y :=
  step_nonneg _ _ D.hz (Wnonneg D) hx

lemma matrixOf_cont : Continuous (matrixOf (n:=n)) := by
  apply continuous_matrix
  intro i j
  exact continuous_apply (i,j)

lemma inv_cont {B : Mat n} (hb : B.PosDef) : ContinuousAt Inv.inv B := by
  apply continuousAt_matrix_inv
  simp only [funext (Ring.inverse_eq_inv (G₀:=ℝ))]
  exact continuousAt_inv₀ hb.det_pos.ne'

lemma update_cont (D : Model n) :
    Continuous (fun p : Cone n × Noise n => update D p.1.val p.2) := by
  let f (p : Cone n × Noise n) := matrixOf p.2 * p.1.val * (matrixOf p.2)ᵀ + D.Z
  have hf : Continuous f := by
    unfold f
    have h := matrixOf_cont (n:=n)
    fun_prop
  have hfi : Continuous (fun p => (f p)⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro p
    have h0 : (f p).PosDef := denominator D.hz p.1.property (matrixOf p.2)
    exact (inv_cont h0).comp hf.continuousAt
  have hm := matrixOf_cont (n:=n)
  unfold update step
  unfold f at hfi
  fun_prop

lemma admissible.joint {f : Mat n → ℝ} (hf : admissible f) (D : Model n) :
    Measurable (fun p : Cone n × Noise n => f (update D p.1.val p.2)) := by
  have hc : Continuous (fun p : Cone n × Noise n =>
      (⟨update D p.1.val p.2, update_nonneg D p.1.property p.2⟩ : Cone n)) :=
    (update_cont D).subtype_mk _
  exact hf.1.comp hc.measurable

lemma admissible.bound {f : Mat n → ℝ} (hf : admissible f) (D : Model n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X, 0 ≤ X → ∀ y, ‖f (update D X y)‖ ≤ C * (1 + X.trace) := by
  obtain ⟨K,hk,h⟩ := hf.2
  have hw := tr_nonneg (Wnonneg D)
  let a := (D.A * D.Aᵀ).trace
  refine ⟨K * (1 + |a| + D.W.trace), by positivity, ?_⟩
  intro X hx y
  rw [Real.norm_eq_abs, mul_assoc]
  apply (h _ (update_nonneg D hx y)).trans
  apply mul_le_mul_of_nonneg_left _ hk
  have hu : (update D X y).trace ≤ X.trace * a + D.W.trace := step_tr _ _ _ D.hz hx
  have h0 := tr_nonneg hx
  linarith only [hu, h0, mul_nonneg h0 hw, abs_nonneg a,
    mul_le_mul_of_nonneg_left (le_abs_self a) h0]

lemma admissible.integrable {f : Mat n → ℝ} (hf : admissible f) (D : Model n)
    {X : Mat n} (hx : 0 ≤ X) :
    Integrable (fun y => f (update D X y)) (law n) := by
  obtain ⟨C,_,h⟩ := admissible.bound hf D
  have hm := (admissible.joint hf D).comp (measurable_prodMk_left
    (β:=Noise n) (x:=(⟨X,hx⟩ : Cone n)))
  change Measurable (fun y : Noise n => f (update D X y)) at hm
  exact (integrable_const (C*(1+X.trace))).mono' hm.aestronglyMeasurable
    (Eventually.of_forall (h X hx))

lemma admissible.applyT {f : Mat n → ℝ} (hf : admissible f) (D : Model n) :
    admissible (T D f) := by
  obtain ⟨C,hC,h⟩ := admissible.bound hf D
  refine ⟨((admissible.joint hf D).stronglyMeasurable.integral_prod_right' (ν:=law n)).measurable,
    C,hC,?_⟩
  intro X hx
  have e := norm_integral_le_of_norm_le_const (μ:=law n) (f:=fun y => f (update D X y))
    (C:=C*(1+X.trace)) (Eventually.of_forall (h X hx))
  simpa only [T, Real.norm_eq_abs, probReal_univ, mul_one] using e

lemma admissible.iter {f : Mat n → ℝ} (hf : admissible f) (D : Model n) (k : ℕ) :
    admissible ((T D)^[k] f) := by
  induction k
  · exact hf
  · rw [Function.iterate_succ_apply']
    apply admissible.applyT
    assumption

/-! ## Singular matrices form a null set -/

lemma gauss_density (I : Type) [Fintype I] :
    Measure.pi (fun _ : I => gaussianReal 0 1) =
    (volume : Measure (I → ℝ)).withDensity
      (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  have hi : Integrable (fun x : I → ℝ => ∏ i, gaussianPDFReal 0 1 (x i))
      (Measure.pi (fun i => volume.restrict (s i))) :=
    Integrable.fintype_prod (f:=fun _ => gaussianPDFReal 0 1)
      (fun i => (integrable_gaussianPDFReal 0 1).integrableOn)
  have hp : ∀ x : I → ℝ, 0 ≤ ∏ i, gaussianPDFReal 0 1 (x i) :=
    fun _ => Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp)]
  rw [integral_fintype_prod_eq_prod (E:=fun _ : I => ℝ) (fun _ => gaussianPDFReal 0 1)]
  rw [ENNReal.ofReal_prod_of_nonneg
    (fun _ _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact Finset.prod_congr rfl (fun i _ => (gaussianReal_apply_eq_integral _ one_ne_zero (s i)).symm)

lemma translate_ae {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableSub₂ G]
    [MeasurableAdd G] (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
    {f : ℝ → G} (hf : Measurable f) {p : G → Prop} (hp : MeasurableSet {x | p x})
    (h : ∀ y, ∀ᵐ t : ℝ, p (y - f t)) : ∀ᵐ y ∂μ, p y := by
  have hm : MeasurableSet {z : G × ℝ | p (z.1 - f z.2)} :=
    (measurable_fst.sub (hf.comp measurable_snd)) hp
  have hu : ∀ᵐ t : ℝ, ∀ᵐ y ∂μ, p (y - f t) :=
    (Measure.ae_ae_comm (p := fun y t => p (y - f t)) hm).mp (Eventually.of_forall h)
  obtain ⟨t,ht⟩ := hu.exists
  have he := measurePreserving_sub_right μ (f t)
  have ha := (ae_map_iff he.measurable.aemeasurable hp).mpr ht
  rwa [he.map_eq] at ha

lemma shifts_invertible (Y : Mat n) :
    ∀ᵐ t : ℝ, (Y - t • (1 : Mat n)).det ≠ 0 := by
  have h : ∀ᵐ t : ℝ, t ∉ spectrum ℝ Y := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using Y.finite_spectrum.measure_zero (volume : Measure ℝ)
  filter_upwards [h] with t ht
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at ht
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← neg_sub]
  exact ht.neg

lemma law_invertible : ∀ᵐ y ∂law n, IsUnit (matrixOf y).det := by
  have hac : law n ≪ (volume : Measure (Noise n)) := by
    rw [law, gauss_density]
    exact withDensity_absolutelyContinuous _ _
  apply hac.ae_le
  let J : Noise n := fun ij => (1 : Mat n) ij.1 ij.2
  have hm : MeasurableSet {y : Noise n | IsUnit (matrixOf y).det} := by
    simp only [isUnit_iff_ne_zero]
    exact (matrixOf_cont.matrix_det).measurable (measurableSet_singleton 0).compl
  apply translate_ae volume (show Measurable (fun t : ℝ => t • J) by fun_prop) hm
  intro y
  filter_upwards [shifts_invertible (matrixOf y)] with t ht
  exact isUnit_iff_ne_zero.mpr ht

/-! ## A sublinear drift along the covariance ray -/

lemma trace_adm : admissible (fun X : Mat n => X.trace) := by
  refine ⟨continuous_subtype_val.matrix_trace.measurable, 1, zero_le_one, ?_⟩
  intro X hx
  rw [abs_of_nonneg (tr_nonneg hx), one_mul]
  exact le_add_of_nonneg_left zero_le_one

lemma scale_nonneg {t : ℝ} (ht : 0 ≤ t) {X : Mat n} (hx : 0 ≤ X) : 0 ≤ t • X :=
  Matrix.nonneg_iff_posSemidef.mpr ((Matrix.nonneg_iff_posSemidef.mp hx).smul ht)

lemma update_div_bound (D : Model n) (y : Noise n) (k : ℕ) :
    ‖(update D ((k:ℝ) • D.W) y).trace / (k:ℝ)‖ ≤
      D.W.trace * (D.A * D.Aᵀ).trace + D.W.trace := by
  have hn := tr_nonneg (Wnonneg D)
  have h0 := scale_nonneg (Nat.cast_nonneg k) (Wnonneg D)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (tr_nonneg (update_nonneg D h0 y)) (Nat.cast_nonneg _))]
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · have hA : 0 ≤ (D.A * D.Aᵀ).trace := by
      simpa using tr_nonneg (sandwich (show (0:Mat n) ≤ 1 from zero_le_one) D.A)
    simp only [Nat.cast_zero, div_zero]
    positivity
  · have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
    apply (div_le_iff₀ (zero_lt_one.trans_le hp)).mpr
    apply (step_tr _ _ _ D.hz h0).trans
    rw [Matrix.trace_smul, smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left hp hn]

lemma update_div_limit (D : Model n) (y : Noise n) (hu : IsUnit (matrixOf y).det) :
    Tendsto (fun k : ℕ => (update D ((k:ℝ) • D.W) y).trace / (k:ℝ)) atTop (𝓝 0) := by
  let K := D.A * (matrixOf y)⁻¹
  apply squeeze_zero' _ _ (tendsto_const_div_atTop_nhds_zero_nat (K * D.Z * Kᵀ + D.W).trace)
  · filter_upwards with k
    exact div_nonneg (tr_nonneg (update_nonneg D (scale_nonneg (Nat.cast_nonneg k)
      (Wnonneg D)) y)) (Nat.cast_nonneg _)
  · filter_upwards with k
    exact div_le_div_of_nonneg_right (step_fixed _ _ D.hz
      (scale_nonneg (Nat.cast_nonneg k) (Wnonneg D)) hu) (Nat.cast_nonneg k)

lemma vanish (D : Model n) :
    Tendsto (fun k : ℕ => T D Matrix.trace ((k:ℝ) • D.W) / (k:ℝ)) atTop (𝓝 0) := by
  let F (k : ℕ) (y : Noise n) := (update D ((k:ℝ) • D.W) y).trace / (k:ℝ)
  have hf : ∀ k, AEStronglyMeasurable (F k) (law n) := fun k =>
    ((admissible.integrable trace_adm D (scale_nonneg (Nat.cast_nonneg k) (Wnonneg D))).div_const _).aestronglyMeasurable
  have h := tendsto_integral_of_dominated_convergence (μ:=law n) (f:=fun _ => (0:ℝ))
    (fun _ => D.W.trace * (D.A * D.Aᵀ).trace + D.W.trace) hf (integrable_const _)
    (fun k => Eventually.of_forall fun y => update_div_bound D y k)
    (law_invertible.mono fun y hu => update_div_limit D y hu)
  simpa only [F,T,integral_zero, integral_div] using h

/-! ## Transport of increasing concave costs -/

def IncreasingConcave (f : Mat n → ℝ) : Prop :=
  ∀ U V X : Mat n, 0 ≤ U → 0 ≤ V → 0 ≤ X → ∀ t : ℝ, 1 ≤ t →
    X - U ≤ t • (V - U) → f X - f U ≤ t * (f V - f U)

lemma IncreasingConcave.mono {f : Mat n → ℝ} (hc : IncreasingConcave f)
    {X Y : Mat n} (hx : 0 ≤ X) (h : X ≤ Y) : f X ≤ f Y := by
  have e := hc 0 Y X le_rfl (hx.trans h) hx 1 le_rfl (by simpa using h)
  simpa using e

lemma trace_ic : IncreasingConcave (fun X : Mat n => X.trace) := by
  intro U V X _ _ _ t _ h
  simpa only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] using tr_mono h

lemma IncreasingConcave.applyT {f : Mat n → ℝ} (hc : IncreasingConcave f)
    (hf : admissible f) (D : Model n) : IncreasingConcave (T D f) := by
  intro U V X hu hv hx t ht h
  unfold T
  rw [← integral_sub (admissible.integrable hf D hx) (admissible.integrable hf D hu),
    ← integral_sub (admissible.integrable hf D hv) (admissible.integrable hf D hu), ← integral_const_mul]
  apply integral_mono ((admissible.integrable hf D hx).sub (admissible.integrable hf D hu))
    (((admissible.integrable hf D hv).sub (admissible.integrable hf D hu)).const_mul t)
  intro y
  exact hc _ _ _ (update_nonneg D hu y) (update_nonneg D hv y) (update_nonneg D hx y)
    t ht (step_growth D.A D.W (matrixOf y) D.hz hu hv hx ht h)

lemma IncreasingConcave.iter {f : Mat n → ℝ} (hc : IncreasingConcave f)
    (hf : admissible f) (D : Model n) (k : ℕ) : IncreasingConcave ((T D)^[k] f) := by
  induction k
  · exact hc
  · rw [Function.iterate_succ_apply']
    exact IncreasingConcave.applyT (by assumption) (admissible.iter hf D _) D

lemma cone_compare {V X : Mat n} {v : ℝ} (hv : 0 < v)
    (hV : v • (1 : Mat n) ≤ V) (hx : 0 ≤ X) :
    X ≤ (1+X.trace / v) • V := by
  have hp := tr_nonneg hx
  apply (trace_bound hx).trans
  apply le_trans _ (mat_scale (by positivity : 0 ≤ 1+X.trace/v) hV)
  rw [smul_smul, add_mul, div_mul_cancel₀ _ hv.ne', one_mul, add_smul]
  exact le_add_of_nonneg_left (scale_nonneg hv.le zero_le_one)

lemma IncreasingConcave.compare {f : Mat n → ℝ} (hc : IncreasingConcave f)
    {V X : Mat n} {v : ℝ} (hv : 0 < v) (hV : v • (1 : Mat n) ≤ V) (hx : 0 ≤ X) :
    f X - f 0 ≤ (1+X.trace/v) * (f V - f 0) := by
  have h0 := tr_nonneg hx
  apply hc _ _ _ le_rfl ((scale_nonneg hv.le zero_le_one).trans hV) hx _ (le_add_of_nonneg_right (by positivity))
  simpa using cone_compare hv hV hx

lemma T_le_affine (D : Model n) {f g : Mat n → ℝ} (hf : admissible f) (hg : admissible g)
    (a b : ℝ) (h : ∀ Y, 0 ≤ Y → f Y ≤ a + b * g Y) {X} (hx : 0 ≤ X) :
    T D f X ≤ a + b * T D g X := by
  unfold T
  apply le_trans (integral_mono (admissible.integrable hf D hx)
    ((integrable_const a).add ((admissible.integrable hg D hx).const_mul b))
    (fun y => h _ (update_nonneg D hx y)))
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const a) ((admissible.integrable hg D hx).const_mul b),
    integral_const, integral_const_mul, probReal_univ, one_smul]

lemma iter_le_affine (D : Model n) {f g : Mat n → ℝ} (hf : admissible f) (hg : admissible g)
    (a b : ℝ) (h : ∀ Y, 0 ≤ Y → f Y ≤ a + b * g Y) (k : ℕ) :
    ∀ X, 0 ≤ X → (T D)^[k] f X ≤ a + b * (T D)^[k] g X := by
  induction k
  · exact h
  · rename_i k ih
    intro X hx
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact T_le_affine D (admissible.iter hf D k) (admissible.iter hg D k) a b ih hx

/-! ## An effective one-step test and the uniform moment bound -/

lemma drift_at (D : Model n) {w : ℝ} (hw : 0 < w) (hW : w • (1:Mat n) ≤ D.W)
    {k : ℕ} (hk : 0 < k) (he : T D Matrix.trace ((k:ℝ) • D.W) ≤ k*w/2) :
    ∀ X : Mat n, 0 ≤ X → T D Matrix.trace X ≤ k*w/2 + X.trace / 2 := by
  have hp : 0 < (k:ℝ) := by positivity
  have hv : 0 < (k:ℝ)*w := mul_pos hp hw
  have hV : ((k:ℝ)*w) • (1:Mat n) ≤ (k:ℝ) • D.W := by
    rw [← smul_smul]
    exact mat_scale hp.le hW
  intro X hx
  have hu := (trace_ic.applyT trace_adm D).compare hv hV hx
  have hz : 0 ≤ T D Matrix.trace 0 :=
    integral_nonneg (fun y => tr_nonneg (update_nonneg D le_rfl y))
  have hh := div_nonneg (tr_nonneg hx) hv.le
  have hl := mul_le_mul_of_nonneg_left he (add_nonneg zero_le_one hh)
  have heq : X.trace / (k*w) * (k*w) = X.trace := div_mul_cancel₀ _ hv.ne'
  linarith only [hu,hl,heq,mul_nonneg hh hz]

lemma threshold (D : Model n) {w : ℝ} (hw : 0 < w) :
    ∃ k : ℕ, 0 < k ∧ T D Matrix.trace ((k:ℝ) • D.W) ≤ k*w/2 := by
  obtain ⟨k,hk,hg⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((vanish D).eventually (ge_mem_nhds (half_pos hw)))).exists
  refine ⟨k,hk,?_⟩
  linarith only [(div_le_iff₀ (by positivity : 0 < (k:ℝ))).mp hg]

lemma trace_cap (D : Model n) {w : ℝ} (hw : 0 < w) (hW : w • (1:Mat n) ≤ D.W)
    {k : ℕ} (hk : 0 < k) (he : T D Matrix.trace ((k:ℝ) • D.W) ≤ k*w/2) :
    ∀ l : ℕ, (T D)^[l] Matrix.trace 0 ≤ k*w := by
  have h := drift_at D hw hW hk he
  intro l
  induction l
  · simpa only [Function.iterate_zero_apply, Matrix.trace_zero] using (show 0 ≤ k*w by positivity)
  · rename_i l ih
    rw [Function.iterate_succ_apply]
    have hh := iter_le_affine D (admissible.applyT trace_adm D) trace_adm (k*w/2) (1/2)
      (fun X hx => by simpa only [one_div,inv_mul_eq_div] using h X hx) l 0 le_rfl
    linarith only [ih,hh]

lemma uniform_trace [NeZero n] (D : Model n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, (T D)^[k] Matrix.trace 0 ≤ B := by
  obtain ⟨w,hw,hW⟩ := lower_bound D.hw
  obtain ⟨k,hk,he⟩ := threshold D hw
  exact ⟨k*w,by positivity,trace_cap D hw hW hk he⟩

lemma T_zero (D : Model n) (f : Mat n → ℝ) : T D f 0 = f D.W := by
  simp [T, update, step_zero]

/-! ## Summing the excess over the zero initial condition -/

noncomputable def avg (D : Model n) (f : Mat n → ℝ) (k : ℕ) :=
  (T D)^[k] f 0

noncomputable def inc (D : Model n) (f : Mat n → ℝ) (k : ℕ) :=
  avg D f (k+1) - avg D f k

noncomputable def gap (D : Model n) (f : Mat n → ℝ) (k : ℕ) (X : Mat n) :=
  (T D)^[k] f X - avg D f k

noncomputable def potential (D : Model n) (f : Mat n → ℝ) (X : Mat n) :=
  ∑' k : ℕ, gap D f k X

lemma avg_step (D : Model n) (f : Mat n → ℝ) (k : ℕ) :
    avg D f (k+1) = (T D)^[k] f D.W := by
  rw [avg, Function.iterate_succ_apply', T_zero]

lemma gap_positive (D : Model n) {f : Mat n → ℝ} (hf : admissible f)
    (hc : IncreasingConcave f) (k : ℕ) {X} (hx : 0 ≤ X) :
    0 ≤ gap D f k X :=
  sub_nonneg.mpr ((hc.iter hf D k).mono le_rfl hx)

lemma inc_positive (D : Model n) {f : Mat n → ℝ} (hf : admissible f)
    (hc : IncreasingConcave f) (k : ℕ) : 0 ≤ inc D f k := by
  rw [inc, avg_step]
  exact gap_positive D hf hc k (Wnonneg D)

lemma gap_control (D : Model n) {f : Mat n → ℝ} (hf : admissible f)
    (hc : IncreasingConcave f) {w : ℝ} (hw : 0 < w) (hW : w • (1:Mat n) ≤ D.W)
    (k : ℕ) {X} (hx : 0 ≤ X) :
    gap D f k X ≤ (1+X.trace/w) * inc D f k := by
  rw [inc, avg_step]
  exact (hc.iter hf D k).compare hw hW hx

lemma avg_bounded [NeZero n] (D : Model n) {f : Mat n → ℝ} (hf : admissible f) :
    BddAbove (Set.range (avg D f)) := by
  obtain ⟨K,hk,h⟩ := hf.2
  obtain ⟨B,_,hB⟩ := uniform_trace D
  refine ⟨K + K*B, ?_⟩
  rintro _ ⟨k,rfl⟩
  have hl : ∀ Y, 0 ≤ Y → f Y ≤ K + K * Y.trace := by
    intro Y hy
    simpa only [mul_add, mul_one] using (le_abs_self _).trans (h Y hy)
  exact (iter_le_affine D hf trace_adm K K hl k 0 le_rfl).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (hB k) hk) K)

lemma avg_limit [NeZero n] (D : Model n) {f : Mat n → ℝ} (hf : admissible f)
    (hc : IncreasingConcave f) :
    ∃ m : ℝ, Tendsto (avg D f) atTop (𝓝 m) ∧ HasSum (inc D f) (m - f 0) := by
  have hmono : Monotone (avg D f) := monotone_nat_of_le_succ
    (fun k => sub_nonneg.mp (inc_positive D hf hc k))
  have ht := tendsto_atTop_ciSup hmono (avg_bounded D hf)
  refine ⟨_,ht,?_⟩
  apply (hasSum_iff_tendsto_nat_of_nonneg (inc_positive D hf hc) _).mpr
  simp only [inc, Finset.sum_range_sub]
  exact ht.sub_const (f 0)

lemma gap_sum [NeZero n] (D : Model n) {f : Mat n → ℝ} (hf : admissible f)
    (hc : IncreasingConcave f) {m : ℝ} (hm : HasSum (inc D f) (m-f 0))
    {X : Mat n} (hx : 0 ≤ X) :
    HasSum (fun k => gap D f k X) (potential D f X) := by
  obtain ⟨w,hw,hW⟩ := lower_bound D.hw
  exact (Summable.of_nonneg_of_le (fun k => gap_positive D hf hc k hx)
    (fun k => gap_control D hf hc hw hW k hx) (hm.mul_left _).summable).hasSum

lemma potential_adm [NeZero n] (D : Model n) {f : Mat n → ℝ} (hf : admissible f)
    (hc : IncreasingConcave f) {m : ℝ} (hm : HasSum (inc D f) (m-f 0)) :
    admissible (potential D f) := by
  obtain ⟨w,hw,hW⟩ := lower_bound D.hw
  have hp := hm.nonneg (inc_positive D hf hc)
  refine ⟨?_,(1+1/w)*(m-f 0),by positivity,?_⟩
  · apply Measurable.tsum
    intro k
    exact (admissible.iter hf D k).1.sub measurable_const
  · intro X hx
    have hs := gap_sum D hf hc hm hx
    rw [abs_of_nonneg (hs.nonneg (fun k => gap_positive D hf hc k hx))]
    apply (hasSum_le (fun k => gap_control D hf hc hw hW k hx) hs (hm.mul_left _)).trans
    rw [mul_right_comm (1+1/w)]
    apply mul_le_mul_of_nonneg_right _ hp
    have ht := tr_nonneg hx
    field_simp
    nlinarith only [ht,hw]

lemma gap_integrable (D : Model n) {f : Mat n → ℝ} (hf : admissible f)
    (k : ℕ) {X} (hx : 0 ≤ X) :
    Integrable (fun y => gap D f k (update D X y)) (law n) :=
  (admissible.integrable (admissible.iter hf D k) D hx).sub (integrable_const _)

lemma gap_step (D : Model n) {f : Mat n → ℝ} (hf : admissible f)
    (k : ℕ) {X} (hx : 0 ≤ X) :
    (∫ y, gap D f k (update D X y) ∂law n) = gap D f (k+1) X + inc D f k := by
  unfold gap inc
  rw [integral_sub (admissible.integrable (admissible.iter hf D k) D hx) (integrable_const _),
    integral_const, probReal_univ, one_smul, sub_add_sub_cancel,
    Function.iterate_succ_apply']
  rfl

lemma poisson_identity [NeZero n] (D : Model n) {f : Mat n → ℝ} (hf : admissible f)
    (hc : IncreasingConcave f) {m : ℝ} (hm : HasSum (inc D f) (m-f 0))
    {X} (hx : 0 ≤ X) :
    m + potential D f X = f X + T D (potential D f) X := by
  have hs := (hasSum_nat_add_iff' 1).mpr (gap_sum D hf hc hm hx)
  have hg : HasSum (fun k => gap D f (k+1) X + inc D f k)
      (potential D f X - (f X - f 0) + (m - f 0)) := by
    simpa only [Finset.sum_range_one, show gap D f 0 X = f X - f 0 from rfl] using hs.add hm
  have hh : HasSum (fun k => ∫ y, gap D f k (update D X y) ∂law n)
      (potential D f X - (f X - f 0) + (m - f 0)) := by
    simpa only [gap_step D hf _ hx] using hg
  have ht : Summable (fun k => ∫ y, ‖gap D f k (update D X y)‖ ∂law n) := by
    simp only [Real.norm_eq_abs, abs_of_nonneg
      (gap_positive D hf hc _ (update_nonneg D hx _))]
    exact hh.summable
  have he : T D (potential D f) X = potential D f X - (f X - f 0) + (m - f 0) :=
    (hasSum_integral_of_summable_integral_norm (fun k => gap_integrable D hf k hx) ht).unique hh
  linarith only [he]

/-! ## Uniqueness of the constant via iteration -/

lemma admissible.sub {f g : Mat n → ℝ} (hf : admissible f) (hg : admissible g) :
    admissible (fun X => f X - g X) := by
  obtain ⟨K,hk,h⟩ := hf.2
  obtain ⟨L,hl,h'⟩ := hg.2
  refine ⟨hf.1.sub hg.1,K+L,by positivity,?_⟩
  intro X hx
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (h X hx) (h' X hx))

lemma T_sub (D : Model n) {f g : Mat n → ℝ} (hf : admissible f) (hg : admissible g)
    {X} (hx : 0 ≤ X) : T D (fun Y => f Y - g Y) X = T D f X - T D g X :=
  integral_sub (admissible.integrable hf D hx) (admissible.integrable hg D hx)

lemma iter_sub (D : Model n) {f g : Mat n → ℝ} (hf : admissible f) (hg : admissible g)
    (k : ℕ) : ∀ X, 0 ≤ X →
    (T D)^[k] (fun Y => f Y - g Y) X = (T D)^[k] f X - (T D)^[k] g X := by
  induction k
  · exact fun _ _ => rfl
  · rename_i k ih
    intro X hx
    simp only [Function.iterate_succ_apply']
    rw [← T_sub D (admissible.iter hf D k) (admissible.iter hg D k) hx]
    exact integral_congr_ae (Eventually.of_forall fun y => ih _ (update_nonneg D hx y))

lemma iter_shift (D : Model n) {g : Mat n → ℝ} (hg : admissible g) (c : ℝ)
    (h : ∀ X, 0 ≤ X → T D g X = c + g X) (k : ℕ) :
    ∀ X, 0 ≤ X → (T D)^[k] g X = k*c + g X := by
  induction k
  · simp
  · rename_i k ih
    intro X hx
    rw [Function.iterate_succ_apply']
    have he : T D ((T D)^[k] g) X = T D (fun Y => k*c + g Y) X :=
      integral_congr_ae (Eventually.of_forall fun y => ih _ (update_nonneg D hx y))
    rw [he]
    unfold T
    rw [integral_add (integrable_const _) (admissible.integrable hg D hx), integral_const,
      probReal_univ, one_smul]
    change (k:ℝ)*c + T D g X = _
    rw [h X hx, Nat.cast_add, Nat.cast_one]
    ring

lemma shift_nonpos [NeZero n] (D : Model n) {g : Mat n → ℝ} (hg : admissible g)
    {c : ℝ} (h : ∀ X, 0 ≤ X → T D g X = c + g X) : c ≤ 0 := by
  obtain ⟨b,hb⟩ := avg_bounded D hg
  by_contra! hp
  obtain ⟨k,hk⟩ := exists_nat_gt ((b-g 0)/c)
  have hu := hb (Set.mem_range_self (f:=avg D g) k)
  rw [avg, iter_shift D hg c h k 0 le_rfl] at hu
  linarith only [hu,(div_lt_iff₀ hp).mp hk]

def Solves (D : Model n) (f : Mat n → ℝ) (m : ℝ) : Prop :=
  ∃ g : Mat n → ℝ, admissible g ∧ g 0 = 0 ∧
    ∀ X, 0 ≤ X → m + g X = f X + T D g X

lemma Solves.le [NeZero n] {D : Model n} {f : Mat n → ℝ} {a b : ℝ}
    (ha : Solves D f a) (hb : Solves D f b) : a ≤ b := by
  obtain ⟨g,hg,_,hg'⟩ := ha
  obtain ⟨h,hh,_,hh'⟩ := hb
  apply sub_nonpos.mp
  apply shift_nonpos D (admissible.sub hg hh)
  intro X hx
  rw [T_sub D hg hh hx]
  linarith only [hg' X hx,hh' X hx]

lemma Solves.sub {D : Model n} {f f' : Mat n → ℝ} {a b : ℝ}
    (ha : Solves D f a) (hb : Solves D f' b) :
    Solves D (fun X => f X - f' X) (a-b) := by
  obtain ⟨g,hg,hg0,hg'⟩ := ha
  obtain ⟨h,hh,hh0,hh'⟩ := hb
  refine ⟨_,admissible.sub hg hh,by simp [hg0,hh0],?_⟩
  intro X hx
  rw [T_sub D hg hh hx]
  linarith only [hg' X hx,hh' X hx]

lemma solves_concave [NeZero n] (D : Model n) {f : Mat n → ℝ} (hf : admissible f)
    (hc : IncreasingConcave f) :
    ∃ m, Tendsto (avg D f) atTop (𝓝 m) ∧ Solves D f m := by
  obtain ⟨m,ht,hm⟩ := avg_limit D hf hc
  refine ⟨m,ht,_,potential_adm D hf hc hm,?_,fun _ hx => poisson_identity D hf hc hm hx⟩
  simp [potential,gap,avg]

/-! ## Matrix entries as differences of increasing costs -/

lemma entry_bounds {X : Mat n} (hx : 0 ≤ X) (i j : Fin n) :
    |X i j| ≤ X.trace := by
  have hp := Matrix.nonneg_iff_posSemidef.mp hx
  have hd (i : Fin n) : X i i ≤ X.trace :=
    Finset.single_le_sum (f:=fun k => X k k) (fun _ _ => hp.diag_nonneg) (Finset.mem_univ i)
  have he : X j i = X i j := by
    have h := hp.isHermitian.eq
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact congrArg (fun Y => Y i j) h
  have ha := hp.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have hs := hp.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
    single_dotProduct, Matrix.mulVec_single_one, Pi.add_apply, Pi.sub_apply, Matrix.col_apply, one_mul, he] at ha hs
  rw [abs_le]
  constructor <;> linarith only [hd i,hd j,ha,hs]

noncomputable def shifted (i j : Fin n) (X : Mat n) : ℝ := X.trace + X i j

lemma shifted_adm (i j : Fin n) : admissible (shifted i j) := by
  refine ⟨?_,2,by norm_num,?_⟩
  · exact (continuous_subtype_val.matrix_trace.add
      (continuous_subtype_val.matrix_elem i j)).measurable
  · intro X hx
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (tr_nonneg hx)]
    linarith only [entry_bounds hx i j]

lemma shifted_ic (i j : Fin n) : IncreasingConcave (shifted i j) := by
  intro U V X _ _ _ t _ h
  have hh := (abs_le.mp (entry_bounds (sub_nonneg.mpr h) i j)).1
  simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at hh
  unfold shifted
  linarith only [hh]

lemma decompose (i j : Fin n) :
    (fun X : Mat n => X i j) = fun X => shifted i j X - X.trace := by
  funext X
  simp [shifted]

lemma entry_adm (i j : Fin n) : admissible (fun X : Mat n => X i j) := by
  rw [decompose]
  exact admissible.sub (shifted_adm i j) trace_adm

lemma solve_entry [NeZero n] (D : Model n) (i j : Fin n) :
    ∃ m, Tendsto (avg D (fun X => X i j)) atTop (𝓝 m) ∧
      Solves D (fun X => X i j) m := by
  obtain ⟨a,ha,ha'⟩ := solves_concave D (shifted_adm i j) (shifted_ic i j)
  obtain ⟨b,hb,hb'⟩ := solves_concave D trace_adm trace_ic
  rw [decompose]
  refine ⟨a-b,?_,ha'.sub hb'⟩
  apply (ha.sub hb).congr'
  filter_upwards with k
  exact (iter_sub D (shifted_adm i j) trace_adm k _ le_rfl).symm

/-! ## Product measures on histories and the Markov operator -/

instance histories_prob (n k : ℕ) : IsProbabilityMeasure (histories n k) := by
  unfold histories
  infer_instance

lemma path_nonneg (D : Model n) (k : ℕ) :
    ∀ X, 0 ≤ X → ∀ ω, 0 ≤ path D k X ω := by
  induction k
  · exact fun _ hx _ => hx
  · rename_i k ih
    intro X hx ω
    exact ih _ (update_nonneg D hx _) _

lemma path_cont (D : Model n) (k : ℕ) :
    Continuous (fun p : Cone n × History n k => path D k p.1.val p.2) := by
  induction k
  · exact continuous_subtype_val.comp continuous_fst
  · rename_i k ih
    let u (p : Cone n × History n (k+1)) : Cone n :=
      ⟨update D p.1.val (p.2 0), update_nonneg D p.1.property _⟩
    have hu : Continuous u :=
      ((update_cont D).comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))).subtype_mk _
    have ht : Continuous (fun p : Cone n × History n (k+1) => fun i : Fin k => p.2 i.succ) := by
      fun_prop
    exact ih.comp (hu.prodMk ht)

lemma path_bound (D : Model n) {f : Mat n → ℝ} (hf : admissible f) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X, 0 ≤ X → ∀ ω, ‖f (path D k X ω)‖ ≤ K*(1+X.trace) := by
  induction k
  · obtain ⟨K,hk,h⟩ := hf.2
    exact ⟨K,hk,fun X hx _ => by simpa only [path,Real.norm_eq_abs] using h X hx⟩
  · rename_i k ih
    obtain ⟨K,hk,h⟩ := ih
    obtain ⟨C,hc,e⟩ := admissible.bound trace_adm D
    refine ⟨K*(1+C),by positivity,?_⟩
    intro X hx ω
    rw [path, mul_assoc]
    apply (h _ (update_nonneg D hx _) _).trans
    apply mul_le_mul_of_nonneg_left _ hk
    have he := e X hx (ω 0)
    rw [Real.norm_eq_abs] at he
    linarith only [(le_abs_self _).trans he,tr_nonneg hx]

lemma path_integrable (D : Model n) {f : Mat n → ℝ} (hf : admissible f) (k : ℕ)
    {X : Mat n} (hx : 0 ≤ X) :
    Integrable (fun ω => f (path D k X ω)) (histories n k) := by
  obtain ⟨K,_,hb⟩ := path_bound D hf k
  have he : Continuous (fun ω : History n k => path D k X ω) :=
    (path_cont D k).comp ((continuous_const (y:=(⟨X,hx⟩ : Cone n))).prodMk continuous_id)
  have hu : Continuous (fun ω : History n k =>
      (⟨path D k X ω,path_nonneg D k X hx ω⟩ : Cone n)) := he.subtype_mk _
  exact (integrable_const (K*(1+X.trace))).mono' (hf.1.comp hu.measurable).aestronglyMeasurable
    (Eventually.of_forall (hb X hx))

lemma split_expectation (n k : ℕ) (g : Noise n → History n k → ℝ)
    (hg : Integrable (fun ω : History n (k+1) => g (ω 0) (fun i => ω i.succ))
      (histories n (k+1))) :
    (∫ ω, g (ω 0) (fun i => ω i.succ) ∂histories n (k+1)) =
      ∫ y, ∫ ω, g y ω ∂histories n k ∂law n := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Noise n) 0
  have he : MeasurePreserving e (histories n (k+1)) ((law n).prod (histories n k)) :=
    measurePreserving_piFinSuccAbove (fun _ => law n) 0
  let G (p : Noise n × History n k) := g p.1 p.2
  have eq : G ∘ e = fun ω => g (ω 0) (fun i => ω i.succ) := by
    funext ω
    change g (ω 0) (fun i => ω ((0 : Fin (k+1)).succAbove i)) = _
    rw [Fin.succAbove_zero]
  rw [← eq] at hg ⊢
  have hi := (he.integrable_comp_emb e.measurableEmbedding).mp hg
  exact (he.integral_comp' G).trans (integral_prod G hi)

lemma expectation (D : Model n) {f : Mat n → ℝ} (hf : admissible f) (k : ℕ) :
    ∀ X, 0 ≤ X → (∫ ω, f (path D k X ω) ∂histories n k) = (T D)^[k] f X := by
  induction k
  · intro X _
    simp [path]
  · rename_i k ih
    intro X hx
    rw [Function.iterate_succ_apply']
    apply (split_expectation n k (fun y ω => f (path D k (update D X y) ω))
      (path_integrable D hf (k+1) hx)).trans
    exact integral_congr_ae (Eventually.of_forall fun y => ih _ (update_nonneg D hx y))

lemma expectation_zero (D : Model n) {f : Mat n → ℝ} (hf : admissible f) (k : ℕ) :
    moment D k f = avg D f k :=
  expectation D hf k _ le_rfl

lemma mean_apply (D : Model n) (i j : Fin n) (k : ℕ) :
    mean D k i j = avg D (fun X => X i j) k :=
  expectation_zero D (entry_adm i j) k

/-! ## Controlling subsequent increments -/

lemma future_bound (D : Model n) {f : Mat n → ℝ} (hf : admissible f)
    (hc : IncreasingConcave f) {w B : ℝ} (hw : 0 < w) (hW : w • (1:Mat n) ≤ D.W)
    (hB : ∀ k : ℕ, (T D)^[k] Matrix.trace 0 ≤ B) (k l : ℕ) :
    avg D f (l+k) ≤ avg D f k + (1+B/w) * inc D f k := by
  have he : ∀ Y, 0 ≤ Y → (T D)^[k] f Y ≤ (avg D f k + inc D f k) +
      inc D f k / w * Y.trace := by
    intro Y hy
    have hh := gap_control D hf hc hw hW k hy
    unfold gap at hh
    rw [add_mul, one_mul] at hh
    rw [div_mul_eq_mul_div, mul_comm (inc D f k), ← div_mul_eq_mul_div]
    linarith only [hh]
  have hp := iter_le_affine D (admissible.iter hf D k) trace_adm _ _ he l 0 le_rfl
  rw [avg, Function.iterate_add_apply]
  apply hp.trans
  have hg := mul_le_mul_of_nonneg_left (hB l) (div_nonneg (inc_positive D hf hc k) hw.le)
  rw [add_mul, one_mul, show B / w * inc D f k = inc D f k / w * B by ring]
  linarith only [hg]

lemma minus_ic (i j : Fin n) :
    IncreasingConcave (fun X : Mat n => X.trace - X i j) := by
  intro U V X _ _ _ t _ h
  have hh := (abs_le.mp (entry_bounds (sub_nonneg.mpr h) i j)).2
  simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at hh
  linarith only [hh]

lemma avg_mono (D : Model n) {f : Mat n → ℝ} (hf : admissible f)
    (hc : IncreasingConcave f) : Monotone (avg D f) :=
  monotone_nat_of_le_succ (fun k => sub_nonneg.mp (inc_positive D hf hc k))

lemma increment_entry (D : Model n) (i j : Fin n) {k l : ℕ} (h : k ≤ l) :
    |mean D l i j - mean D k i j| ≤ avg D Matrix.trace l - avg D Matrix.trace k := by
  have ht := avg_mono D (shifted_adm i j) (shifted_ic i j) h
  have hu := avg_mono D (admissible.sub trace_adm (entry_adm i j)) (minus_ic i j) h
  have he (m : ℕ) : avg D (shifted i j) m - avg D Matrix.trace m = mean D m i j := by
    rw [mean_apply, decompose]
    exact (iter_sub D (shifted_adm i j) trace_adm m _ le_rfl).symm
  have hm (m : ℕ) : avg D (fun X => X.trace - X i j) m =
      avg D Matrix.trace m - mean D m i j := by
    rw [mean_apply]
    exact iter_sub D trace_adm (entry_adm i j) m _ le_rfl
  rw [hm,hm] at hu
  rw [abs_le]
  constructor <;> linarith only [hu,ht,he k,he l]

/-! ## A posteriori and geometric error bounds -/

lemma tail_trace (D : Model n) {w : ℝ} (hw : 0 < w) (hW : w • (1:Mat n) ≤ D.W)
    {k : ℕ} (hk : 0 < k) (he : T D Matrix.trace ((k:ℝ) • D.W) ≤ k*w/2)
    {m : ℝ} (ht : Tendsto (avg D Matrix.trace) atTop (𝓝 m)) (l : ℕ) :
    m - avg D Matrix.trace l ≤ (1 + k) * inc D Matrix.trace l := by
  have h := future_bound D trace_adm trace_ic hw hW (trace_cap D hw hW hk he) l
  have h₁ := le_of_tendsto (ht.comp (tendsto_add_atTop_nat l)) (Eventually.of_forall h)
  rw [mul_div_cancel_right₀ _ hw.ne'] at h₁
  linarith only [h₁]

lemma geom_trace (D : Model n) {w : ℝ} (hw : 0 < w) (hW : w • (1:Mat n) ≤ D.W)
    {k : ℕ} (hk : 0 < k) (he : T D Matrix.trace ((k:ℝ) • D.W) ≤ k*w/2)
    {m : ℝ} (ht : Tendsto (avg D Matrix.trace) atTop (𝓝 m)) (l : ℕ) :
    m - avg D Matrix.trace l ≤ k*w * ((k:ℝ) / (1+k))^l := by
  induction l
  · rw [pow_zero, mul_one]
    have hu := le_of_tendsto ht (Eventually.of_forall (trace_cap D hw hW hk he))
    have hv : avg D Matrix.trace 0 = 0 := by simp [avg]
    rwa [hv,sub_zero]
  · rename_i l ih
    have h := tail_trace D hw hW hk he ht l
    unfold inc at h
    rw [pow_succ, ← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ (k:ℝ)/(1+k)))
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0:ℝ) < 1+k)]
    linarith only [h]

/-! ## Reassembly into the matrix Poisson equation -/

lemma poisson_iff (D : Model n) (M : Mat n) :
    Poisson D M ↔ ∀ i j, Solves D (fun X => X i j) (M i j) := by
  constructor
  · rintro ⟨B,h0,h,e⟩ i j
    exact ⟨_, h i j, by rw [h0]; rfl, fun X hx => e X hx i j⟩
  · intro h
    unfold Solves at h
    choose g hg hz he using h
    refine ⟨fun X => Matrix.of fun i j => g i j X, ?_, hg, fun X hx i j => he i j X hx⟩
    ext i j
    exact hz i j

lemma poisson_unique [NeZero n] (D : Model n) {M M' : Mat n}
    (h : Poisson D M) (h' : Poisson D M') : M = M' := by
  rw [poisson_iff] at h h'
  ext i j
  exact le_antisymm ((h i j).le (h' i j)) ((h' i j).le (h i j))

lemma poisson_limit [NeZero n] (D : Model n) :
    ∃ M : Mat n, (∀ M', Poisson D M' ↔ M' = M) ∧
      ∀ i j, Tendsto (fun k => mean D k i j) atTop (𝓝 (M i j)) := by
  choose m ht hs using solve_entry D
  let M : Mat n := Matrix.of m
  have hm : Poisson D M := (poisson_iff D M).mpr hs
  refine ⟨M,fun M' => ⟨fun hp => poisson_unique D hp hm,fun he => he.symm ▸ hm⟩,?_⟩
  intro i j
  apply (ht i j).congr'
  exact Eventually.of_forall (fun k => (mean_apply D i j k).symm)

lemma error_by_trace (D : Model n) {M : Mat n}
    (h : ∀ i j, Tendsto (fun k => mean D k i j) atTop (𝓝 (M i j)))
    {m : ℝ} (ht : Tendsto (avg D Matrix.trace) atTop (𝓝 m)) (k : ℕ) (i j : Fin n) :
    |M i j - mean D k i j| ≤ m - avg D Matrix.trace k := by
  apply le_of_tendsto_of_tendsto ((h i j).sub_const (mean D k i j)).abs
    (ht.sub_const (avg D Matrix.trace k))
  filter_upwards [eventually_ge_atTop k] with l hl
  exact increment_entry D i j hl

end OMA.P_mo_184377_c3

open OMA.P_mo_184377_c3

theorem OMA.solution : type_of% @OMA.S_mo_184377_c3.main := by
  intro n hn D
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨M,hu,hM⟩ := poisson_limit D
  refine ⟨?_,?_,M,hu,hM,lower_bound D.hw,?_⟩
  · intro l ω H
    exact (Matrix.isUnit_iff_isUnit_det _).mp
      (denominator D.hz (path_nonneg D l 0 le_rfl ω) H).isUnit
  · exact fun l i j => path_integrable D (entry_adm i j) l le_rfl
  · intro w hw hW
    refine ⟨threshold D hw,?_⟩
    intro s hs he l i j
    obtain ⟨m,ht,_⟩ := avg_limit D trace_adm trace_ic
    have h := error_by_trace D hM ht l i j
    rw [expectation_zero D trace_adm, expectation_zero D trace_adm]
    exact ⟨h.trans (tail_trace D hw hW hs he ht l),
      h.trans (geom_trace D hw hW hs he ht l)⟩
