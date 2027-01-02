import OMAStatements.S_mo_184542_c3
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A finite perturbation argument for entanglement anti-concentration

Two translations and a one-column contraction give k³ trials. Quadratic
interpolation and strong concavity imply at most 6k² hits from any input.
The shell of radii from 1/2 to 1 has a definite volume fraction. On each
preimage of a shell hit the direction changes by at most 16kh. Compare
the Gibbs weights only for those directions and integrate the estimates
for superlevel sets. This works even if the global density ratio is huge.

The model and sampling definitions adapt the previous edition by kent234535.
The arbitrary-centre question and Cameron-Lyons's prior argument appear in
https://github.com/lefttosolve2/open-math-agents/issues/429000#issuecomment-8280852933.
-/

open MeasureTheory Filter OMA.S_mo_184542_c3
open scoped Topology

namespace OMA.P_mo_184542_c3

open MeasureTheory Filter Matrix Real
open scoped ENNReal Topology ComplexConjugate ComplexOrder Pointwise

/-! ## Convexity of x log x minus half its square -/

noncomputable def entropyAux (x : ℝ) := x * Real.log x - (x*x)/2

lemma entropyAux_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt entropyAux (Real.log x + 1 - x) x := by
  convert! (Real.hasDerivAt_mul_log hx.ne').fun_sub (((hasDerivAt_id' x).fun_mul
    (hasDerivAt_id' x)).div_const 2) using 1
  ring

lemma entropyAux_deriv2 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv entropyAux) (x⁻¹ - 1) x := by
  apply (((Real.hasDerivAt_log hx.ne').add_const 1).fun_sub (hasDerivAt_id' x)).congr_of_eventuallyEq
  exact (lt_mem_nhds hx).mono (fun y hy => (entropyAux_deriv hy).deriv)

lemma entropyAux_convex : ConvexOn ℝ (Set.Icc 0 1) entropyAux := by
  apply convexOn_of_deriv2_nonneg (convex_Icc 0 1)
  · exact (Real.continuous_mul_log.sub ((continuous_id.mul continuous_id).div_const 2)).continuousOn
  all_goals rw [interior_Icc]
  · exact fun _ h => (entropyAux_deriv h.1).differentiableAt.differentiableWithinAt
  · exact fun _ h => (entropyAux_deriv2 h.1).differentiableAt.differentiableWithinAt
  intro x h
  rw [Function.iterate_succ_apply', Function.iterate_one, (entropyAux_deriv2 h.1).deriv]
  exact sub_nonneg.mpr (one_le_inv₀ h.1 |>.mpr h.2.le)

/-! ## Spectral Jensen inequality in a rotated basis -/

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma un_left (U : Matrix.unitaryGroup ι ℂ) : U.valᴴ * U.val = 1 := U.property.1

lemma un_right (U : Matrix.unitaryGroup ι ℂ) : U.val * U.valᴴ = 1 := U.property.2

lemma norm_square_inner (a : ℂ) (z : ℝ) :
    ((a * (z : ℂ) * conj a).re) = ‖a‖^2 * z := by
  rw [mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
    Complex.ofReal_re]

lemma un_row (U : Matrix.unitaryGroup ι ℂ) (i : ι) :
    ∑ j, ‖U.val i j‖^2 = 1 := by
  have h := congrArg Complex.re (congrFun (congrFun (un_right U) i) i)
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using h

lemma un_col (U : Matrix.unitaryGroup ι ℂ) (j : ι) :
    ∑ i, ‖U.val i j‖^2 = 1 := by
  simpa [Unitary.coe_star] using un_row (star U) j

noncomputable def diagRead (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) (i : ι) : ℝ :=
  ((U.val * A * U.valᴴ) i i).re

noncomputable def rotateDiag (V : Matrix.unitaryGroup ι ℂ) (p : ι → ℝ) :=
  V.val * diagonal (fun k => (p k : ℂ)) * V.valᴴ

lemma read_rotate (U V : Matrix.unitaryGroup ι ℂ) (p : ι → ℝ) (i : ι) :
    diagRead U (rotateDiag V p) i = ∑ j, ‖(U * V).val i j‖^2 * p j := by
  have he : U.val * rotateDiag V p * U.valᴴ = rotateDiag (U * V) p := by
    change _ = U.val * V.val * diagonal _ * (U.val * V.val)ᴴ
    simp only [rotateDiag, conjTranspose_mul, Matrix.mul_assoc]
  unfold diagRead
  rw [he, rotateDiag, Matrix.mul_apply, Complex.re_sum]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def, norm_square_inner]

lemma read_mem (U V : Matrix.unitaryGroup ι ℂ) {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (i : ι) : diagRead U (rotateDiag V p) i ∈ Set.Icc 0 1 := by
  rw [read_rotate]
  exact (convex_Icc (𝕜 := ℝ) 0 1).sum_mem (fun j _ => sq_nonneg _) (un_row (U*V) i)
    (fun j _ => hp j)

lemma read_sum_le (U V : Matrix.unitaryGroup ι ℂ) {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    ∑ i, entropyAux (diagRead U (rotateDiag V p) i) ≤ ∑ i, entropyAux (p i) := by
  apply le_trans (b := ∑ i, ∑ j, ‖(U * V).val i j‖^2 * entropyAux (p j))
  · apply Finset.sum_le_sum
    intro i _
    rw [read_rotate]
    exact entropyAux_convex.map_sum_le (fun j _ => sq_nonneg _) (un_row (U*V) i) (fun j _ => hp j)
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, un_col, one_mul, le_refl]

lemma read_self (W : Matrix.unitaryGroup ι ℂ) (p : ι → ℝ) (i : ι) :
    diagRead (star W) (rotateDiag W p) i = p i := by
  change ((W.valᴴ * (W.val * diagonal (fun j => (p j : ℂ)) * W.valᴴ) * (W.valᴴ)ᴴ) i i).re = _
  rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, un_left,
    Matrix.one_mul, Matrix.mul_assoc, un_left, Matrix.mul_one, Matrix.diagonal_apply_eq, Complex.ofReal_re]

lemma read_mix (U : Matrix.unitaryGroup ι ℂ) (A B : Matrix ι ι ℂ)
    (a b : ℝ) (i : ι) : diagRead U (a • A + b • B) i =
      a * diagRead U A i + b * diagRead U B i := by
  simp [diagRead, Matrix.mul_add, Matrix.add_mul]

lemma aux_mix (U V W : Matrix.unitaryGroup ι ℂ) {p q r : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ i, q i ∈ Set.Icc 0 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h : rotateDiag W r = a • rotateDiag U p + b • rotateDiag V q) :
    ∑ i, entropyAux (r i) ≤ a * ∑ i, entropyAux (p i) + b * ∑ i, entropyAux (q i) := by
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (read_sum_le (star W) U hp) ha)
    (mul_le_mul_of_nonneg_left (read_sum_le (star W) V hq) hb))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← read_self W r i, h, read_mix]
  exact entropyAux_convex.2 (read_mem _ _ hp _) (read_mem _ _ hq _) ha hb hab

end

/-! ## Hilbert–Schmidt mass and a single diagonal entry -/

section

variable {ι : Type} [Fintype ι]

noncomputable def massSq (A : Matrix ι ι ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (A i j)

lemma massSq_eq (A : Matrix ι ι ℂ) :
    massSq A = (A * Aᴴ).trace.re := by
  simp only [massSq, Matrix.trace, diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]

end

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma massSq_rotate (U : Matrix.unitaryGroup ι ℂ) (p : ι → ℝ) :
    massSq (rotateDiag U p) = ∑ i, p i * p i := by
  let D := diagonal (fun k => (p k : ℂ))
  have hd : Dᴴ = D := by simp [D]
  rw [massSq_eq]
  change (U.val * D * U.valᴴ * (U.val * D * U.valᴴ)ᴴ).trace.re = _
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hd, ← mul_assoc, ← mul_assoc,
    mul_assoc _ U.valᴴ, un_left, mul_one, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, un_left, Matrix.one_mul]
  simp [D, diagonal_mul_diagonal, Complex.re_sum]

end

section

variable {ι : Type} [Fintype ι]

lemma massSq_mix (A B : Matrix ι ι ℂ) {a b : ℝ} (hab : a + b = 1) :
    massSq (a • A + b • B) = a * massSq A + b * massSq B - a*b * massSq (A-B) := by
  have hb : b = 1 - a := by linarith
  subst b
  simp only [massSq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp [Complex.normSq_apply]
  ring

end

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma massSq_diag (A B : Matrix ι ι ℂ) (i : ι) :
    ((A i i).re - (B i i).re)^2 ≤ massSq (A - B) := by
  have hs : ∀ j k, 0 ≤ Complex.normSq ((A-B) j k) := fun _ _ => Complex.normSq_nonneg _
  apply le_trans _ (Finset.single_le_sum (f := fun j => ∑ k, Complex.normSq ((A-B) j k))
    (fun j _ => Finset.sum_nonneg (fun k _ => hs j k)) (Finset.mem_univ i))
  apply le_trans _ (Finset.single_le_sum (fun k _ => hs i k) (Finset.mem_univ i))
  rw [Complex.normSq_apply, Matrix.sub_apply, Complex.sub_re]
  nlinarith [sq_nonneg ((A i i - B i i).im)]

end

/-! ## Strong concavity and measurability on density matrices -/

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma aux_sum_eq (U : Matrix.unitaryGroup ι ℂ) (p : ι → ℝ) :
    ∑ i, entropyAux (p i) = -entropy p - massSq (rotateDiag U p) / 2 := by
  simp only [entropyAux, entropy, massSq_rotate, Finset.sum_sub_distrib, neg_neg, Finset.sum_div]

lemma entropy_mix (U V W : Matrix.unitaryGroup ι ℂ) {p q r : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ i, q i ∈ Set.Icc 0 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h : rotateDiag W r = a • rotateDiag U p + b • rotateDiag V q) (i : ι) :
    a * entropy p + b * entropy q +
      a*b/2 * (((rotateDiag U p) i i).re - ((rotateDiag V q) i i).re)^2 ≤ entropy r := by
  have hz := aux_mix U V W hp hq ha hb hab h
  rw [aux_sum_eq W, aux_sum_eq U, aux_sum_eq V, h, massSq_mix _ _ hab] at hz
  have hl := mul_le_mul_of_nonneg_left (massSq_diag (rotateDiag U p) (rotateDiag V q) i) (mul_nonneg ha hb)
  linarith only [hz, hl]

lemma hermitian_rotate {A : Matrix ι ι ℂ} (h : A.IsHermitian) :
    rotateDiag h.eigenvectorUnitary h.eigenvalues = A := by
  exact h.spectral_theorem.symm

lemma density_spectrum {A : Matrix ι ι ℂ} (hp : A.PosSemidef) (ht : A.trace.re = 1) (i : ι) :
    hp.isHermitian.eigenvalues i ∈ Set.Icc 0 1 := by
  rw [hp.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum] at ht
  have hs : ∑ j, hp.isHermitian.eigenvalues j = 1 := ht
  exact ⟨hp.eigenvalues_nonneg i, (Finset.single_le_sum (fun j _ => hp.eigenvalues_nonneg j)
    (Finset.mem_univ i)).trans_eq hs⟩

lemma entropy_concave {A B C : Matrix ι ι ℂ}
    (hp : A.PosSemidef) (ht : A.trace.re = 1) (hq : B.PosSemidef) (hs : B.trace.re = 1)
    (hr : C.IsHermitian) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h : C = a • A + b • B) (i : ι) :
    a * entropy hp.isHermitian.eigenvalues + b * entropy hq.isHermitian.eigenvalues +
      a*b/2 * ((A i i).re - (B i i).re)^2 ≤ entropy hr.eigenvalues := by
  have e := entropy_mix hp.isHermitian.eigenvectorUnitary hq.isHermitian.eigenvectorUnitary
    hr.eigenvectorUnitary (r := hr.eigenvalues) (density_spectrum hp ht) (density_spectrum hq hs)
    ha hb hab (by simpa only [hermitian_rotate] using h) i
  simpa only [hermitian_rotate] using e

lemma diag_equal {A : Matrix ι ι ℂ} (hp : A.PosSemidef) :
    ∑ i, entropyAux (diagRead (star hp.isHermitian.eigenvectorUnitary) A i) =
      -entropy hp.isHermitian.eigenvalues - massSq A/2 := by
  have h := aux_sum_eq hp.isHermitian.eigenvectorUnitary hp.isHermitian.eigenvalues
  rw [hermitian_rotate] at h
  rw [← h]
  refine Finset.sum_congr rfl (fun i _ => congrArg entropyAux ?_)
  simpa only [hermitian_rotate] using read_self hp.isHermitian.eigenvectorUnitary hp.isHermitian.eigenvalues i

lemma diag_bound {A : Matrix ι ι ℂ} (hp : A.PosSemidef) (ht : A.trace.re = 1)
    (U : Matrix.unitaryGroup ι ℂ) :
    ∑ i, entropyAux (diagRead U A i) ≤ -entropy hp.isHermitian.eigenvalues - massSq A/2 := by
  have h := read_sum_le U hp.isHermitian.eigenvectorUnitary (density_spectrum hp ht)
  rw [aux_sum_eq hp.isHermitian.eigenvectorUnitary hp.isHermitian.eigenvalues, hermitian_rotate] at h
  exact h

lemma entropyAux_cont : Continuous entropyAux :=
  Real.continuous_mul_log.sub ((continuous_id.mul continuous_id).div_const 2)

lemma diag_cont {X : Type} [TopologicalSpace X] {A : X → Matrix ι ι ℂ} (hc : Continuous A)
    (U : Matrix.unitaryGroup ι ℂ) :
    Continuous fun x => ∑ i, entropyAux (diagRead U (A x) i) := by
  exact continuous_finsetSum _ fun i _ => entropyAux_cont.comp
    (Complex.continuous_re.comp
      (((continuous_const (y := U.val)).matrix_mul hc).matrix_mul
        (continuous_const (y := U.valᴴ)) |>.matrix_elem i i))

lemma entropy_measurable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {A : X → Matrix ι ι ℂ} (hc : Continuous A)
    (hp : ∀ x, (A x).PosSemidef) (ht : ∀ x, (A x).trace.re = 1) :
    Measurable fun x => entropy (hp x).isHermitian.eigenvalues := by
  have hl : LowerSemicontinuous (fun x => -entropy (hp x).isHermitian.eigenvalues - massSq (A x)/2) := by
    intro x t h
    let U := star (hp x).isHermitian.eigenvectorUnitary
    have he : t < ∑ i, entropyAux (diagRead U (A x) i) := (diag_equal (hp x)).symm ▸ h
    exact (((diag_cont hc U).continuousAt).eventually (lt_mem_nhds he)).mono
      (fun y hy => lt_of_lt_of_le hy (diag_bound (hp y) (ht y) U))
  have hq : Continuous (fun x => massSq (A x)) := by
    simp_rw [massSq_eq]
    exact Complex.continuous_re.comp (hc.matrix_mul hc.matrix_conjTranspose).matrix_trace
  have h := (hl.measurable.add (hq.measurable.div_const 2)).neg
  change Measurable (fun x => -((-entropy (hp x).isHermitian.eigenvalues - massSq (A x) / 2) +
    massSq (A x) / 2)) at h
  simpa only [sub_add_cancel, neg_neg] using h

end

/-! ## Pure states and their Gram matrices -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2dfacdac67571fa5610a19c198fc8339610fe900/statements/mo-184542-c2.lean#L14-L44 (via LTS Wiki)
-- Credit: @kent234535

section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

noncomputable def gram (x : Space ι κ) := amp x * (amp x)ᴴ

lemma gram_row (x : Space ι κ) (i : ι) : ((gram x) i i).re = ∑ j, ‖x (i,j)‖^2 := by
  simp only [gram, amp, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_sum, Complex.ofReal_re]

lemma gram_trace (x : Space ι κ) : (gram x).trace.re = ‖x‖^2 := by
  simp only [Matrix.trace, diag_apply, Complex.re_sum, gram_row,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]

lemma pure_trace (ψ : Pure ι κ) : (gram ψ.val).trace.re = 1 := by
  rw [gram_trace, show ‖ψ.val‖ = 1 by simp, one_pow]

lemma gram_pos (x : Space ι κ) : (gram x).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

lemma entanglement_measurable [DecidableEq ι] :
    Measurable (entanglement : Pure ι κ → ℝ) := by
  apply entropy_measurable (A := fun ψ : Pure ι κ => gram ψ.val) _ (fun ψ => gram_pos ψ.val) pure_trace
  have ha : Continuous fun ψ : Pure ι κ => amp ψ.val := by
    apply continuous_matrix
    intro i j
    change Continuous (fun ψ : Pure ι κ => ψ.val (i,j))
    fun_prop
  exact ha.matrix_mul ha.matrix_conjTranspose

end

/-! ## Contracting one column -/

section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

noncomputable def col (x : Space ι κ) (j : κ) : Matrix ι ι ℂ :=
  Matrix.of fun i k => x (i,j) * conj (x (k,j))

noncomputable def signal (x : Space ι κ) (i : ι) (j : κ) : ℝ :=
  (col x j i i).re * ‖x‖^2 - (gram x i i).re * (col x j).trace.re

noncomputable def shrink (j : κ) (s : ℝ) : Space ι κ →ₗ[ℝ] Space ι κ where
  toFun x := WithLp.toLp 2 fun a => if a.2 = j then Real.sqrt (1-s) • x a else x a
  map_add' x y := by
    ext a
    by_cases h : a.2 = j <;> simp [h, smul_add]
  map_smul' c x := by
    ext a
    by_cases h : a.2 = j <;> simp [h, mul_left_comm]

end

section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

lemma shrink_apply (x : Space ι κ) (j : κ) (s : ℝ) (a : ι × κ) :
    shrink j s x a = if a.2 = j then Real.sqrt (1-s) • x a else x a := rfl

omit [DecidableEq κ] in
lemma col_diag (x : Space ι κ) (i : ι) (j : κ) :
    (col x j i i).re = ‖x (i,j)‖^2 := by
  rw [col, Matrix.of_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma gram_shrink (x : Space ι κ) (j : κ) {s : ℝ} (hs : s ≤ 1) :
    gram (shrink j s x) = gram x - s • col x j := by
  ext i k
  simp only [gram, amp, Matrix.sub_apply, Matrix.smul_apply, col, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, shrink_apply]
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single j]
  · simp only [ite_true, Complex.real_smul, map_mul, Complex.conj_ofReal]
    have e : ((Real.sqrt (1-s) : ℝ) : ℂ)^2 = 1 - (s : ℂ) := by
      exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hs)
    linear_combination (x (i,j) * conj (x (k,j))) * e
  · intro l _ h
    simp [h]
  · simp

lemma shrink_norm_sq (x : Space ι κ) (j : κ) {s : ℝ} (hs : s ≤ 1) :
    ‖shrink j s x‖^2 = ‖x‖^2 - s * (col x j).trace.re := by
  rw [← gram_trace, gram_shrink x j hs, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re,
    gram_trace x]
  simp

lemma shrink_bound (x : Space ι κ) (j : κ) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    (1-s) * ‖x‖ ≤ ‖shrink j s x‖ ∧ ‖shrink j s x‖ ≤ ‖x‖ := by
  have h0 : 0 ≤ (col x j).trace.re := by
    simp only [Matrix.trace, Complex.re_sum, diag_apply, col_diag]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have h1 : (col x j).trace.re ≤ ‖x‖^2 := by
    simpa only [shrink_norm_sq x j (le_refl 1), one_mul, sub_nonneg] using sq_nonneg ‖shrink j 1 x‖
  have hw := shrink_norm_sq x j hs.2
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, hw]
    have hh : (1-s)^2 ≤ (1-s) := pow_le_of_le_one (sub_nonneg.mpr hs.2) (sub_le_self 1 hs.1) (by decide : (2:ℕ) ≠ 0)
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖x‖), mul_le_mul_of_nonneg_left h1 hs.1]
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    exact hw.trans_le (sub_le_self _ (mul_nonneg hs.1 h0))

omit [DecidableEq κ] in
lemma gram_ray (ψ : Pure ι κ) (r : ℝ) : gram (r • ψ.val) = r^2 • gram ψ.val := by
  have ha : amp (r • ψ.val) = r • amp ψ.val := by
    ext i j
    rfl
  rw [gram, ha, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, sq]
  rfl

end

/-! ## Three hits along a normalized affine ray -/

section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

lemma ray_relations {x : Space ι κ} {j : κ} {s r : ℝ} (hs : s ≤ 1)
    {ψ : Pure ι κ} (h : shrink j s x = r • ψ.val) (i : ι) :
    r^2 • gram ψ.val = gram x - s • col x j ∧
    r^2 = ‖x‖^2 - s * (col x j).trace.re ∧
    r^2 * (gram ψ.val i i).re = (gram x i i).re - s * (col x j i i).re := by
  have h0 := gram_shrink x j hs
  rw [h, gram_ray] at h0
  refine ⟨h0, ?_, ?_⟩
  · have ht := congrArg (fun A : Matrix ι ι ℂ => A.trace.re) h0
    simpa only [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      pure_trace, Complex.ofReal_im, zero_mul, sub_zero, mul_one, Matrix.trace_sub,
      Complex.sub_re, gram_trace x] using ht
  · have hd := congrArg (fun A : Matrix ι ι ℂ => (A i i).re) h0
    simpa [-Complex.ofReal_pow] using hd

end

lemma ray_gap {a c X Z R P x z u v : ℝ}
    (hx : x = R - a*P) (hz : z = R - c*P)
    (hu : x*u = X - a*Z) (hv : z*v = X - c*Z) :
    x*z*(u-v) = (c-a)*(Z*R-X*P) := by
  linear_combination z * hu - x * hv + (X - a*Z) * hz - (X - c*Z) * hx

lemma ray_balance {a b c R P x y z : ℝ} (hx : x = R - a*P)
    (hy : y = R - b*P) (hz : z = R - c*P) :
    (c-b)*x + (b-a)*z = (c-a)*y := by
  linear_combination (c-b)*hx + (b-a)*hz - (c-a)*hy

lemma ray_matrix {E : Type} [AddCommGroup E] [Module ℝ E]
    {X Y Z G D : E} {a b c x y z : ℝ}
    (hx : x • X = G - a • D) (hy : y • Y = G - b • D) (hz : z • Z = G - c • D)
    (hw : 0 < (c-a)*y) :
    Y = ((c-b)*x/((c-a)*y)) • X + ((b-a)*z/((c-a)*y)) • Z := by
  apply (smul_right_injective E hw.ne')
  dsimp only
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hw.ne', mul_div_cancel₀ _ hw.ne',
    mul_smul, hy, mul_smul, hx, mul_smul, hz]
  module

lemma ray_penalty {a b c x y z u v D : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hac : a < c)
    (hu : x*z*(u-v) = (c-a)*D) :
    (c-b)*x/((c-a)*y) * ((b-a)*z/((c-a)*y)) / 2 * (u-v)^2 =
      (c-b)*(b-a)*D^2 / (2*x*z*y^2) := by
  have hc := sub_pos.mpr hac
  field_simp
  linear_combination (c-b)*(b-a) * (x*z*(u-v) + (c-a)*D) * hu

lemma penalty_large {a b c x y z D h : ℝ}
    (hx : x ∈ Set.Ioc 0 1) (hy : y ∈ Set.Ioc 0 1) (hz : z ∈ Set.Ioc 0 1)
    (hab : h ≤ b-a) (hbc : h ≤ c-b) (hh : h ∈ Set.Ioc 0 (1/100))
    (hD : h^4/16 ≤ |D|) :
    2*h^12 < (c-b)*(b-a)*D^2 / (2*x*z*y^2) := by
  have hp := hh.1
  apply (lt_div_iff₀ (by have := hx.1; have := hz.1; have := hy.1; positivity)).mpr
  have he : 2*x*z*y^2 ≤ 2 * 1 * 1 * (1:ℝ)^2 := by
    have := hx.1
    have := hz.1
    have := hy.1
    gcongr <;> first | exact hx.2 | exact hy.2 | exact hz.2
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (by positivity))
  have he' : h*h*(h^4/16)^2 ≤ (c-b)*(b-a)*D^2 := by
    rw [← sq_abs D]
    exact mul_le_mul (mul_le_mul hbc hab hp.le (hp.le.trans hbc))
      (pow_le_pow_left₀ (by positivity) hD 2) (by positivity)
      (mul_nonneg (hp.le.trans hbc) (hp.le.trans hab))
  apply lt_of_lt_of_le _ he'
  have h1 := pow_le_pow_left₀ hp.le hh.2 2
  nlinarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ h^10 by positivity), pow_pos hp 10]

lemma window_contradiction {a b X Y Z P t ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hx : |X-t| ≤ ε) (hy : |Y-t| ≤ ε) (hz : |Z-t| ≤ ε)
    (hm : a*X + b*Z + P ≤ Y) (hp : 2*ε < P) : False := by
  have h0 := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 ha
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hz).1 hb
  linarith only [h0, h1, (abs_le.mp hy).2, hm, hp, congrArg (fun u => u * (t-ε)) hab]

section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def rays (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (t ε : ℝ) : Set (Space ι κ) :=
  Set.Ioo (0:ℝ) 1 • Subtype.val '' window ι κ t ε

lemma no_three_scales {x : Space ι κ} {i : ι} {j : κ} {a b c h t : ℝ}
    (hh : h ∈ Set.Ioc 0 (1/100)) (hab : h ≤ b-a) (hbc : h ≤ c-b) (hc : c ≤ 1)
    (hD : h^4/16 ≤ |signal x i j|)
    (ha : shrink j a x ∈ rays ι κ t (h^12)) (hb : shrink j b x ∈ rays ι κ t (h^12))
    (hd : shrink j c x ∈ rays ι κ t (h^12)) : False := by
  obtain ⟨r,hr,_,⟨ψ,hψ,rfl⟩,er⟩ := Set.mem_smul.mp ha
  obtain ⟨s,hs,_,⟨φ,hφ,rfl⟩,es⟩ := Set.mem_smul.mp hb
  obtain ⟨u,hu,_,⟨χ,hχ,rfl⟩,eu⟩ := Set.mem_smul.mp hd
  have h1 : a < b := by linarith only [hh.1, hab]
  have h2 : b < c := by linarith only [hh.1, hbc]
  obtain ⟨ma,tr,da⟩ := ray_relations ((h1.trans h2).le.trans hc) er.symm i
  obtain ⟨mb,ts,db⟩ := ray_relations (h2.le.trans hc) es.symm i
  obtain ⟨mc,tu,dc⟩ := ray_relations hc eu.symm i
  have hz (v : ℝ) (hv : v ∈ Set.Ioo (0:ℝ) 1) : v^2 ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨pow_pos hv.1 2, pow_le_one₀ hv.1.le hv.2.le⟩
  have hw := mul_pos (sub_pos.mpr (h1.trans h2)) (hz s hs).1
  have mw := ray_matrix ma mb mc hw
  have hA := div_nonneg (mul_nonneg (sub_nonneg.mpr h2.le) (sq_nonneg r)) hw.le
  have hB := div_nonneg (mul_nonneg (sub_nonneg.mpr h1.le) (sq_nonneg u)) hw.le
  have hAB : (c-b)*r^2/((c-a)*s^2) + (b-a)*u^2/((c-a)*s^2) = 1 := by
    rw [← add_div, ray_balance tr ts tu, div_self hw.ne']
  have he := entropy_concave (gram_pos ψ.val) (pure_trace ψ) (gram_pos χ.val) (pure_trace χ)
    (gram_pos φ.val).isHermitian hA hB hAB mw i
  rw [ray_penalty (hz r hr).1 (hz s hs).1 (hz u hu).1 (h1.trans h2) (ray_gap tr tu da dc)] at he
  exact window_contradiction hA hB hAB (show |entanglement ψ-t| ≤ h^12 from hψ)
    (show |entanglement φ-t| ≤ h^12 from hφ) (show |entanglement χ-t| ≤ h^12 from hχ) he
    (penalty_large (hz r hr) (hz s hs) (hz u hu) hab hbc hh hD)

end

/-! ## Two translations and a quadratic interpolation test -/

section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

noncomputable def kick (i : ι) (j : κ) (s : ℝ) : Space ι κ :=
  s • EuclideanSpace.single (i,j) (1 : ℂ)

lemma norm_kick (i : ι) (j : κ) (s : ℝ) : ‖kick i j s‖ = |s| := by
  simp [kick, norm_smul]

lemma no_two_entries {x : Space ι κ} {i : ι} {j : κ} {a b h : ℝ}
    (hab : h ≤ b-a)
    (ha : ‖(x + kick i j a) (i,j)‖ < h/2) (hb : ‖(x + kick i j b) (i,j)‖ < h/2) : False := by
  have h1 := (Complex.abs_re_le_norm _).trans_lt ha
  have h2 := (Complex.abs_re_le_norm _).trans_lt hb
  simp [kick] at h1 h2
  linarith only [hab, (abs_lt.mp h1).1, (abs_lt.mp h2).2]

lemma signal_shift (x : Space ι κ) {i i' : ι} {j j' : κ} (hi : i ≠ i') (hj : j ≠ j') (s : ℝ) :
    signal (x + kick i' j' s) i j = signal x i j + ‖x (i,j)‖^2 *
      (2*s*inner ℝ x (EuclideanSpace.single (i',j') (1 : ℂ)) + s^2) := by
  have hc : col (x + kick i' j' s) j = col x j := by
    ext a b
    simp [col, kick, hj]
  have hr : (gram (x + kick i' j' s) i i).re = (gram x i i).re := by
    simp [gram_row, kick, hi]
  rw [signal, signal, hc, hr, col_diag, norm_add_sq_real, norm_kick, sq_abs, kick,
    real_inner_smul_right]
  ring

end

lemma quadratic_separation {a b c h K L r : ℝ} (hh : 0 < h) (hr : h/2 ≤ r)
    (hab : h ≤ b-a) (hbc : h ≤ c-b)
    (ha : |K + r^2*(2*a*L+a^2)| < h^4/16)
    (hb : |K + r^2*(2*b*L+b^2)| < h^4/16)
    (hc : |K + r^2*(2*c*L+c^2)| < h^4/16) : False := by
  have h1 := mul_lt_mul_of_pos_left (abs_lt.mp ha).2 (hh.trans_le hbc)
  have h2 := mul_lt_mul_of_pos_left (abs_lt.mp hc).2 (hh.trans_le hab)
  have h3 := mul_lt_mul_of_pos_left (abs_lt.mp hb).1 (show 0 < c-a by linarith only [hh, hab, hbc])
  have h4 : (h/2)^2*h*h ≤ r^2*(b-a)*(c-b) := by
    have hp := hh.trans_le hab
    have hq := hh.trans_le hbc
    gcongr
  have h5 : h^4/8 ≤ r^2*(b-a)*(c-b) := by nlinarith only [h4, pow_pos hh 4]
  linarith only [h1, h2, h3, mul_le_mul_of_nonneg_right h5
    (show 0 ≤ c-a by linarith only [hh, hab, hbc])]

section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma no_three_signals {x : Space ι κ} {i i' : ι} {j j' : κ}
    (hi : i ≠ i') (hj : j ≠ j') {a b c h : ℝ}
    (hh : 0 < h) (hr : h/2 ≤ ‖x (i,j)‖) (hab : h ≤ b-a) (hbc : h ≤ c-b)
    (ha : |signal (x + kick i' j' a) i j| < h^4/16)
    (hb : |signal (x + kick i' j' b) i j| < h^4/16)
    (hc : |signal (x + kick i' j' c) i j| < h^4/16) : False := by
  simp only [signal_shift _ hi hj] at ha hb hc
  exact quadratic_separation hh hr hab hbc ha hb hc

end

/-! ## Counting exceptional grid parameters -/

lemma few_exceptions {n : ℕ} (f : Fin n → ℝ) {g b : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ b)
    (hf : ∀ i, f i ≤ b)
    (ht : ∀ a b' c, a < b' → b' < c → g < f a → g < f b' → g < f c → False) :
    ∑ i, f i ≤ n*g + 2*b := by
  let s := Finset.univ.filter fun i => g < f i
  have hs : s.card ≤ 2 := by
    by_contra! he
    obtain ⟨a, ha, b', hb', c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp he
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb' hc
    grind
  have he : ∀ i, f i ≤ g + (if i ∈ s then b else 0) := by
    intro i
    split
    · exact (hf i).trans (le_add_of_nonneg_left hg)
    · simp_all only [add_zero, s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)).trans
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin]
  gcongr
  exact_mod_cast hs

noncomputable def grid {n : ℕ} (h : ℝ) (u : Fin n) : ℝ := u.val*h

lemma grid_diff {n : ℕ} {u v : Fin n} {h : ℝ} (hh : 0 ≤ h) (huv : u < v) :
    h ≤ grid h v - grid h u := by
  have h0 : (u.val : ℝ) + 1 ≤ v.val := by exact_mod_cast (show u.val + 1 ≤ v.val from huv)
  unfold grid
  linarith only [mul_le_mul_of_nonneg_right h0 hh]

lemma grid_range {n : ℕ} {h : ℝ} (hh : 0 ≤ h) (u : Fin n) :
    grid h u ∈ Set.Icc 0 (n*h) :=
  ⟨mul_nonneg (Nat.cast_nonneg _) hh, mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr u.isLt.le) hh⟩

section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

noncomputable def hits (j : κ) (t h : ℝ) (v : ℕ) (x : Space ι κ) : ℝ :=
  ∑ c : Fin v, (rays ι κ t (h^12)).indicator (fun _ => (1:ℝ)) (shrink j (grid h c) x)

lemma ind_upper {X : Type} (s : Set X) (x : X) :
    s.indicator (fun _ => (1:ℝ)) x ≤ 1 := by
  exact Set.indicator_le_self' (fun _ _ => zero_le_one) x

lemma hits_upper (x : Space ι κ) (j : κ) (t h : ℝ) (n : ℕ) : hits j t h n x ≤ n := by
  unfold hits
  apply le_trans (Finset.sum_le_sum (fun c _ => ind_upper _ _))
  simp

lemma hits_small {x : Space ι κ} {i : ι} {j : κ} {n : ℕ} {t h : ℝ}
    (hh : h ∈ Set.Ioc 0 (1/100)) (hn : n*h ≤ 1)
    (hD : h^4/16 ≤ |signal x i j|) : hits j t h n x ≤ 2 := by
  have hm {X : Type} {s : Set X} {y : X} :
      0 < s.indicator (fun _ => (1:ℝ)) y → y ∈ s := by
    contrapose!
    intro hy
    rw [Set.indicator_of_notMem hy]
  unfold hits
  apply le_trans (few_exceptions _ (le_refl (0:ℝ)) zero_le_one (fun _ => ind_upper _ _) ?_)
  · simp
  intro a b c hab hbc ha hb hc
  exact no_three_scales hh (grid_diff hh.1.le hab) (grid_diff hh.1.le hbc)
    ((grid_range hh.1.le c).2.trans hn) hD (hm ha) (hm hb) (hm hc)

lemma shift_hits {x : Space ι κ} {i i' : ι} {j j' : κ}
    (hi : i ≠ i') (hj : j ≠ j') {n : ℕ} {t h : ℝ}
    (hh : h ∈ Set.Ioc 0 (1/100)) (hn : n*h ≤ 1) (hr : h/2 ≤ ‖x (i,j)‖) :
    ∑ b : Fin n, hits j t h n (x + kick i' j' (grid h b)) ≤ 4 * n := by
  have bad : ∀ y : Space ι κ, 2 < hits j t h n y → |signal y i j| < h^4/16 := by
    intro y h1
    exact lt_of_not_ge (fun he => h1.not_ge (hits_small hh hn he))
  apply le_trans (few_exceptions _ (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n)
    (fun _ => hits_upper _ _ _ _ _) ?_)
  · linarith
  intro a b c hab hbc ha hb hc
  exact no_three_signals hi hj hh.1 hr (grid_diff hh.1.le hab) (grid_diff hh.1.le hbc)
    (bad _ ha) (bad _ hb) (bad _ hc)

noncomputable def attempt (i i' : ι) (j j' : κ) (h : ℝ) {n : ℕ}
    (a b c : Fin n) (x : Space ι κ) : Space ι κ :=
  shrink j (grid h c) (x + kick i j (grid h a) + kick i' j' (grid h b))

lemma count_hits (x : Space ι κ) {i i' : ι} {j j' : κ} (hi : i ≠ i') (hj : j ≠ j')
    {n : ℕ} {t h : ℝ} (hh : h ∈ Set.Ioc 0 (1/100)) (hn : n*h ≤ 1) :
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (rays ι κ t (h^12)).indicator (fun _ => (1:ℝ))
      (attempt i i' j j' h a b c x) ≤ 6*(n:ℝ)^2 := by
  let f (a : Fin n) := ∑ b : Fin n, hits j t h n (x + kick i j (grid h a) + kick i' j' (grid h b))
  have hb : ∀ a, f a ≤ (n:ℝ)^2 := by
    intro a
    apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun b _ => hits_upper
      (x + kick i j (grid h a) + kick i' j' (grid h b)) j t h n))
    simp [sq]
  have h0 (a) (ha : 4*n < f a) : ‖(x + kick i j (grid h a)) (i,j)‖ < h/2 :=
    lt_of_not_ge (fun hr => ha.not_ge (shift_hits hi hj hh hn hr))
  apply le_trans (few_exceptions f (by positivity : (0:ℝ) ≤ 4*n) (sq_nonneg _) hb ?_)
  · linarith
  intro a b c hab _ ha hb' _
  exact no_two_entries (grid_diff hh.1.le hab) (h0 a ha) (h0 b hb')

end

/-! ## Volume of preimages and integration of the hit count -/

lemma cone_measurable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s : Set (Metric.sphere (0:E) 1)} (hs : MeasurableSet s) :
    MeasurableSet (Set.Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
  let r : Set.Ioi (0:ℝ) := ⟨1, Set.mem_Ioi.mpr one_pos⟩
  have he : Set.Ioo (0:ℝ) 1 • (Subtype.val '' s) =
      Subtype.val '' (homeomorphUnitSphereProd E ⁻¹' (s ×ˢ Set.Iio r)) := by
    change Set.Ioo (0:ℝ) r.val • _ = _
    rw [← Set.image2_smul, Set.image2_image_right, ← Homeomorph.image_symm, Set.image_image,
      ← Set.image_subtype_val_Ioi_Iio, Set.image2_image_left, Set.image2_swap, ← Set.image_prod]
    rfl
  rw [he]
  exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).measurableSet_image.mpr
    ((hs.prod measurableSet_Iio).preimage (homeomorphUnitSphereProd E).measurable)

section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

lemma window_meas (t ε : ℝ) : MeasurableSet (window ι κ t ε) :=
  measurableSet_le (continuous_abs.measurable.comp (entanglement_measurable.sub_const t)) measurable_const

lemma rays_meas (t ε : ℝ) : MeasurableSet (rays ι κ t ε) := cone_measurable (window_meas _ _)

lemma norm_lt_of_ray {t ε : ℝ} {x : Space ι κ} (h : x ∈ rays ι κ t ε) :
    ‖x‖ < 1 := by
  obtain ⟨r,hr,_,⟨ψ,_,rfl⟩,rfl⟩ := Set.mem_smul.mp h
  simpa [norm_smul, abs_of_pos hr.1] using hr.2

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

lemma contraction_preimage (μ : Measure E) [μ.IsAddHaarMeasure] {L : E →ₗ[ℝ] E}
    (hL : ∀ x, ‖L x‖ ≤ ‖x‖) (hi : Function.Injective L) (A : Set E) :
    μ A ≤ μ (L ⁻¹' A) := by
  have hs : L '' Metric.ball 0 1 ⊆ Metric.ball 0 1 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    exact (hL x).trans_lt hx
  have hb := measure_mono (μ := μ) hs
  rw [μ.addHaar_image_linearMap] at hb
  have hd : ENNReal.ofReal |LinearMap.det L| ≤ 1 :=
    (ENNReal.mul_le_mul_iff_left (Metric.measure_ball_pos μ 0 one_pos).ne'
      measure_ball_lt_top.ne).mp (by rwa [one_mul])
  have he := μ.addHaar_image_linearMap L (L ⁻¹' A)
  rw [Set.image_preimage_eq A (LinearMap.surjective_of_injective hi)] at he
  rw [he]
  exact mul_le_of_le_one_left bot_le hd

end

lemma pow_two_bound {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hu : r ≤ 1/2) (hv : d*r ≤ 1/2) : (1+r)^d ≤ 2 := by
  have he := one_add_mul_le_pow (show -2 ≤ -r by linarith only [hu]) d
  have hf : 1/2 ≤ (1+ -r)^d := by linarith only [he,hv]
  have hp : ((1+r)*(1+ -r))^d ≤ 1 :=
    pow_le_one₀ (mul_nonneg (by positivity) (by linarith)) (by nlinarith)
  rw [mul_pow] at hp
  linarith only [hp, mul_le_mul_of_nonneg_left hf (show 0 ≤ (1+r)^d by positivity)]

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

lemma volume_margin (μ : Measure E) [μ.IsAddHaarMeasure] {r : ℝ}
    (hr : 0 ≤ r) (hu : r ≤ 1/2) (hv : (Module.finrank ℝ E:ℝ)*r ≤ 1/2) :
    μ.real (Metric.ball 0 (1+r)) ≤ 2 * μ.real (Metric.ball 0 1) := by
  rw [measureReal_def, μ.addHaar_ball_of_pos _ (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), measureReal_def]
  exact mul_le_mul_of_nonneg_right (pow_two_bound hr hu hv) ENNReal.toReal_nonneg

end

lemma integrate_hits {X J : Type} [MeasurableSpace X] [Fintype J] (μ : Measure X)
    {B W : Set X} (hf : μ B < ∞) (hw : MeasurableSet W)
    (f : J → X → X) (hm : ∀ j, Measurable (f j)) (hb : ∀ j, f j ⁻¹' W ⊆ B)
    (hv : ∀ j, μ W ≤ μ (f j ⁻¹' W)) (K : ℝ)
    (hk : ∀ x, ∑ j, W.indicator (fun _ => (1:ℝ)) (f j x) ≤ K) :
    (Fintype.card J:ℝ) * μ.real W ≤ K * μ.real B := by
  have : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr hf.ne
  let g (j : J) := (f j ⁻¹' W).indicator (fun _ => (1:ℝ))
  have hi : ∀ j ∈ Finset.univ, Integrable (g j) (μ.restrict B) :=
    fun j _ => (integrable_const _).indicator (hw.preimage (hm j))
  have hh : (fun x => ∑ j, g j x) ≤ (fun _ => K) := by
    intro x
    apply le_trans _ (hk x)
    exact Finset.sum_le_sum (fun j _ => le_of_eq (Set.indicator_comp_right (f j) (g := fun _ => (1:ℝ))))
  have hc := integral_mono (integrable_finsetSum _ hi) (integrable_const _) hh
  rw [integral_finsetSum _ hi, setIntegral_const, smul_eq_mul, mul_comm] at hc
  apply le_trans _ hc
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j _
  unfold g
  rw [integral_indicator_const _ (hw.preimage (hm j)), smul_eq_mul, mul_one, measureReal_def, measureReal_def,
    Measure.restrict_apply (hw.preimage (hm j)), Set.inter_eq_left.mpr (hb j)]
  exact ENNReal.toReal_mono (measure_lt_top_mono (hb j) hf).ne (hv j)

section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma attempt_meas (i i' : ι) (j j' : κ) (h : ℝ) {n : ℕ} (a b c : Fin n) :
    Measurable (attempt i i' j j' h a b c) := by
  exact (LinearMap.continuous_of_finiteDimensional (shrink j (grid h c) :
    Space ι κ →ₗ[ℝ] Space ι κ)).measurable.comp
      ((measurable_id.add_const (kick i j (grid h a))).add_const (kick i' j' (grid h b)))

lemma attempt_volume (i i' : ι) (j j' : κ) {h : ℝ} {n : ℕ}
    (hh : 0 < h) (hn : n*h ≤ 1/2) (a b c : Fin n) (S : Set (Space ι κ)) :
    volume S ≤ volume (attempt i i' j j' h a b c ⁻¹' S) := by
  change volume S ≤ volume ((fun x => x + kick i j (grid h a)) ⁻¹'
    ((fun y => y + kick i' j' (grid h b)) ⁻¹' (shrink j (grid h c) ⁻¹' S)))
  rw [measure_preimage_add_right, measure_preimage_add_right]
  obtain ⟨h0,h1⟩ := grid_range hh.le c
  have he : grid h c ∈ Set.Icc 0 1 := ⟨h0, h1.trans (by linarith only [hn])⟩
  apply contraction_preimage volume (fun x => (shrink_bound x j he).2)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have ht := (shrink_bound x j he).1
  rw [hx, norm_zero] at ht
  apply norm_le_zero_iff.mp
  exact nonpos_of_mul_nonpos_right ht (by linarith only [hn, h1])

end

/-! ## Margin of the unit ball and the unweighted bound -/

lemma undo_scale {r s y : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/2) (hs : s ≤ r)
    (h : (1-s)*y < 1) : y < 1 + 2*r := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1-s by linarith only [hs,hu])
  apply h.trans_le
  have hv : 0 ≤ r*(1-2*r) := mul_nonneg hr (by linarith only [hu])
  linarith only [hv, mul_le_mul_of_nonneg_right hs (show 0 ≤ 1+2*r by positivity)]

lemma undo_shift {E : Type} [NormedAddCommGroup E] (x u v : E) :
    ‖x‖ ≤ ‖x+u+v‖ + ‖v‖ + ‖u‖ := by
  have h := norm_sub_le (x+u+v) v
  rw [add_sub_cancel_right] at h
  exact (show ‖x‖ ≤ ‖x+u‖ + ‖u‖ by simpa using norm_sub_le (x+u) u).trans (by gcongr)

section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma attempt_preimage (i i' : ι) (j j' : κ) {h : ℝ} {n : ℕ} (hh : 0 < h)
    (hn : n*h ≤ 1/2) (a b c : Fin n) (t ε : ℝ) :
    attempt i i' j j' h a b c ⁻¹' rays ι κ t ε ⊆ Metric.ball 0 (1+4*(n*h)) := by
  intro x hx
  obtain ⟨hc, hu⟩ := grid_range hh.le c
  have hs : grid h c ∈ Set.Icc 0 1 := ⟨hc, hu.trans (by linarith only [hn])⟩
  let u := kick i j (grid h a)
  let v := kick i' j' (grid h b)
  have ht : (1-grid h c)*‖x+u+v‖ < 1 :=
    ((shrink_bound _ j hs).1).trans_lt (norm_lt_of_ray (Set.mem_preimage.mp hx))
  have hl := undo_scale (hc.trans hu) hn hu ht
  rw [Metric.mem_ball, dist_zero_right]
  apply (undo_shift x u v).trans_lt
  unfold u v at *
  rw [norm_kick, norm_kick, abs_of_nonneg (grid_range hh.le b).1, abs_of_nonneg (grid_range hh.le a).1]
  linarith only [hl, (grid_range hh.le a).2, (grid_range hh.le b).2]

lemma ray_window_volume {i i' : ι} {j j' : κ} (hi : i ≠ i') (hj : j ≠ j')
    {n : ℕ} {t h : ℝ} (hh : h ∈ Set.Ioc 0 (1/100))
    (hn : n*h ≤ 1/2) :
    (n:ℝ)^3 * volume.real (rays ι κ t (h^12)) ≤
      (6*(n:ℝ)^2) * volume.real (Metric.ball (0 : Space ι κ) (1+4*(n*h))) := by
  let f (u : Fin n × Fin n × Fin n) := attempt i i' j j' h u.1 u.2.1 u.2.2
  have hk : ∀ x, ∑ u, (rays ι κ t (h^12)).indicator (fun _ => (1:ℝ)) (f u x) ≤ 6*(n:ℝ)^2 := by
    intro x
    simpa only [f, Fintype.sum_prod_type] using count_hits x hi hj hh (hn.trans (by norm_num : (1:ℝ)/2 ≤ 1)) (t:=t)
  have h0 := integrate_hits volume measure_ball_lt_top (rays_meas _ _) f
    (fun u => attempt_meas _ _ _ _ _ _ _ _)
    (fun u => attempt_preimage _ _ _ _ hh.1 hn _ _ _ _ _)
    (fun u => attempt_volume _ _ _ _ hh.1 hn _ _ _ _) _ hk
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h0
  convert h0 using 2
  ring

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

lemma transfer_cones (μ : Measure E) [μ.IsAddHaarMeasure]
    {S : Set (Metric.sphere (0 : E) 1)} (hs : MeasurableSet S) {x y : ℝ}
    (h : x * μ.real (Set.Ioo (0:ℝ) 1 • Subtype.val '' S) ≤ y * μ.real (Metric.ball 0 1)) :
    x * μ.toSphere.real S ≤ y * μ.toSphere.real Set.univ := by
  rw [measureReal_def, measureReal_def, μ.toSphere_apply' hs,
    μ.toSphere_apply_univ, ENNReal.toReal_mul, ENNReal.toReal_mul]
  rw [mul_left_comm, mul_left_comm y]
  exact mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg

end

lemma cancel_count {R S T n : ℝ} (hp : 0 < n) (h0 : n^3 * R ≤ 6*n^2 * S)
    (hb : S ≤ 2*T) : n * R ≤ 12 * T := by
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  linarith only [h0, mul_le_mul_of_nonneg_left hb (sq_nonneg n)]

section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma area_window {i i' : ι} {j j' : κ} (hi : i ≠ i') (hj : j ≠ j')
    {n : ℕ} (hn : 0 < n) {t h : ℝ}
    (hh : h ∈ Set.Ioc 0 (1/100)) (hs : 4*(n*h) ≤ 1/2)
    (hw : (Module.finrank ℝ (Space ι κ):ℝ) * (4*(n*h)) ≤ 1/2) :
    (n:ℝ) * volume.toSphere.real (window ι κ t (h^12)) ≤
      12 * (volume : Measure (Space ι κ)).toSphere.real Set.univ := by
  have h0 := ray_window_volume hi hj (t:=t) hh
    (show (n:ℝ)*h ≤ 1/2 by linarith only [hs])
  have hp : 0 < (n:ℝ) := by positivity
  have hb := volume_margin (E := Space ι κ) (r := 4*(n*h)) volume
    (mul_nonneg (by norm_num) (mul_nonneg hp.le hh.1.le)) hs hw
  exact transfer_cones (E := Space ι κ) volume (window_meas t (h^12)) (cancel_count hp h0 hb)

end

/-! ## Cones and their outer shells -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def sector (S : Set (Metric.sphere (0:E) 1)) : Set E :=
  Set.Ioo (0:ℝ) 1 • Subtype.val '' S

def shell (S : Set (Metric.sphere (0:E) 1)) : Set E :=
  sector S \ (1/2:ℝ) • sector S

lemma sector_subset (S : Set (Metric.sphere (0:E) 1)) :
    sector S ⊆ Metric.ball 0 1 := by
  rintro x hx
  obtain ⟨r,hr,_,⟨ψ,_,rfl⟩,rfl⟩ := Set.mem_smul.mp hx
  simpa [Metric.mem_ball, norm_smul, abs_of_pos hr.1] using hr.2

lemma mem_scaled_iff {x : E} {S : Set (Metric.sphere (0:E) 1)} {r : ℝ} (hr : 0 < r) :
    x ∈ r • sector S ↔ ∃ ψ ∈ S, ∃ t ∈ Set.Ioo (0:ℝ) r, x = t • ψ.val := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := Set.mem_smul_set.mp h
    obtain ⟨t,ht,_,⟨ψ,hp,rfl⟩,rfl⟩ := Set.mem_smul.mp hy
    exact ⟨ψ,hp,r*t,⟨mul_pos hr ht.1, mul_lt_of_lt_one_right hr ht.2⟩,(mul_smul r t ψ.val).symm⟩
  · rintro ⟨ψ,hp,t,ht,rfl⟩
    apply Set.mem_smul_set.mpr
    refine ⟨(t/r) • ψ.val, ?_, ?_⟩
    · exact Set.mem_smul.mpr ⟨t/r, ⟨div_pos ht.1 hr, (div_lt_one hr).mpr ht.2⟩,
        ψ.val, ⟨ψ,hp,rfl⟩, rfl⟩
    · rw [smul_smul, mul_div_cancel₀ _ hr.ne']

lemma half_subset (S : Set (Metric.sphere (0:E) 1)) :
    (1/2:ℝ) • sector S ⊆ sector S := by
  intro x hx
  obtain ⟨ψ,hψ,t,ht,rfl⟩ := (mem_scaled_iff (by norm_num : (0:ℝ) < 1/2)).mp hx
  exact Set.mem_smul.mpr ⟨t,⟨ht.1, ht.2.trans (by norm_num)⟩,ψ.val,⟨ψ,hψ,rfl⟩,rfl⟩

lemma shell_rep {S : Set (Metric.sphere (0:E) 1)} {y : E} (hy : y ∈ shell S) :
    ∃ ψ ∈ S, ∃ r ∈ Set.Ico (1/2:ℝ) 1, y = r • ψ.val := by
  obtain ⟨r,hr,_,⟨ψ,hψ,rfl⟩,rfl⟩ := Set.mem_smul.mp hy.1
  refine ⟨ψ,hψ,r,⟨?_,hr.2⟩,rfl⟩
  by_contra! hh
  exact hy.2 ((mem_scaled_iff (by norm_num : (0:ℝ) < 1/2)).mpr ⟨ψ,hψ,r,⟨hr.1,hh⟩,rfl⟩)

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

omit [BorelSpace E] in
lemma sector_finite (μ : Measure E) [μ.IsAddHaarMeasure] (S : Set (Metric.sphere (0:E) 1)) :
    μ (sector S) < ∞ :=
  measure_lt_top_mono (sector_subset S) measure_ball_lt_top

lemma sector_smul (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set (Metric.sphere (0:E) 1)}
    {r : ℝ} (hr : 0 ≤ r) :
    μ.real (r • sector S) = r ^ Module.finrank ℝ E * μ.real (sector S) := by
  rw [measureReal_def, μ.addHaar_smul_of_nonneg hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), measureReal_def]

lemma shell_volume (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E]
    {S : Set (Metric.sphere (0:E) 1)} (hs : MeasurableSet S) :
    μ.real (sector S) ≤ 2 * μ.real (shell S) := by
  have hm : MeasurableSet (sector S) := cone_measurable hs
  rw [shell, measureReal_sdiff (half_subset S) (hm.const_smul₀ _) (sector_finite μ S).ne,
    sector_smul μ (by norm_num : (0:ℝ) ≤ 1/2)]
  have hb : (1/2:ℝ)^Module.finrank ℝ E ≤ 1/2 :=
    pow_le_of_le_one (by norm_num) (by norm_num) Module.finrank_pos.ne'
  linarith only [mul_le_mul_of_nonneg_right hb (measureReal_nonneg (μ := μ) (s := sector S))]

lemma sector_margin (μ : Measure E) [μ.IsAddHaarMeasure] (S : Set (Metric.sphere (0:E) 1))
    {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/2) (hv : (Module.finrank ℝ E:ℝ)*r ≤ 1/2) :
    μ.real ((1+r) • sector S) ≤ 2 * μ.real (sector S) := by
  rw [sector_smul μ (show 0 ≤ 1+r by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_two_bound hr hu hv) measureReal_nonneg

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma transfer_sectors (μ : Measure E) [μ.IsAddHaarMeasure]
    {S T : Set (Metric.sphere (0:E) 1)} (hs : MeasurableSet S) (ht : MeasurableSet T) {x y : ℝ}
    (h : x * μ.real (sector S) ≤ y * μ.real (sector T)) :
    x * μ.toSphere.real S ≤ y * μ.toSphere.real T := by
  rw [measureReal_def, measureReal_def, μ.toSphere_apply' hs,
    μ.toSphere_apply' ht, ENNReal.toReal_mul, ENNReal.toReal_mul, mul_left_comm, mul_left_comm y]
  exact mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg

end

/-! ## Controlling the change of direction -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma near_direction {ψ φ : Metric.sphere (0:E) 1} {t r q : ℝ} (ht : 0 < t)
    (hr : 1/2 ≤ r) (he : ‖t • φ.val - r • ψ.val‖ ≤ 4*q) :
    ‖φ.val - ψ.val‖ ≤ 16*q := by
  have hr0 : 0 < r := by linarith
  have hb := (abs_norm_sub_norm_le (t • φ.val) (r • ψ.val)).trans he
  simp [norm_smul, abs_of_pos ht, abs_of_pos hr0] at hb
  have hl : ‖r • (φ.val - ψ.val)‖ ≤ 4*q + 4*q := by
    rw [smul_sub, ← sub_add_sub_cancel (r • φ.val) (t • φ.val) (r • ψ.val)]
    apply (norm_add_le _ _).trans
    apply add_le_add _ he
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    simpa using hb
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0] at hl
  linarith only [hl,mul_le_mul_of_nonneg_right hr (norm_nonneg (φ.val-ψ.val))]

lemma wide_of_close {x : E} {ψ : Metric.sphere (0:E) 1} {T : Set (Metric.sphere (0:E) 1)}
    {r q : ℝ} (hr : r ∈ Set.Ico (1/2:ℝ) 1) (hp : 0 ≤ q) (hq : q ≤ 1/100)
    (he : ‖x - r • ψ.val‖ ≤ 4*q)
    (hlt : ∀ φ : Metric.sphere (0:E) 1, ‖φ.val - ψ.val‖ ≤ 16*q → φ ∈ T) :
    x ∈ (1+4*q) • sector T := by
  have hr0 : 0 < r := by linarith only [hr.1]
  have ab := (abs_norm_sub_norm_le x (r • ψ.val)).trans he
  simp [norm_smul, abs_of_pos hr0] at ab
  have hx : 0 < ‖x‖ := by linarith only [hr.1, (abs_le.mp ab).1, hq]
  let φ : Metric.sphere (0:E) 1 := ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hx), inv_mul_cancel₀ hx.ne']⟩
  have eq : ‖x‖ • φ.val = x := smul_inv_smul₀ hx.ne' x
  apply (mem_scaled_iff (show 0 < 1+4*q by positivity)).mpr
  refine ⟨φ, hlt φ (near_direction hx hr.1 ?_), ‖x‖, ⟨hx, ?_⟩, eq.symm⟩
  · rwa [eq]
  · linarith only [hr.2, (abs_le.mp ab).2]

end

section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

lemma subtract_shrink (x : Space ι κ) (j : κ) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    ‖x - shrink j s x‖ ≤ s*‖x‖ := by
  have ht : 1-s ≤ Real.sqrt (1-s) := by
    apply Real.le_sqrt (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hs.2) |>.mpr
    exact pow_le_of_le_one (sub_nonneg.mpr hs.2) (sub_le_self 1 hs.1) (by decide : (2:ℕ) ≠ 0)
  apply le_of_sq_le_sq _ (mul_nonneg hs.1 (norm_nonneg _))
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  change ‖x k - shrink j s x k‖^2 ≤ _
  rw [shrink_apply, ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  split
  · have h0 := sub_smul (1:ℝ) (Real.sqrt (1-s)) (x k)
    rw [one_smul] at h0
    rw [← h0, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_one.mpr (sub_le_self 1 hs.1)))]
    exact mul_le_mul_of_nonneg_right (by linarith only [ht]) (norm_nonneg _)
  · rw [sub_self, norm_zero]
    exact mul_nonneg hs.1 (norm_nonneg _)

end

section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma attempt_offset (x : Space ι κ) (i i' : ι) (j j' : κ) {h : ℝ} {n : ℕ}
    (hh : 0 < h) (hn : n*h ≤ 1/2) (a b c : Fin n)
    (hx : ‖attempt i i' j j' h a b c x‖ < 1) :
    ‖x - attempt i i' j j' h a b c x‖ ≤ 4*(n*h) := by
  let y := x + kick i j (grid h a) + kick i' j' (grid h b)
  obtain ⟨hc,hu⟩ := grid_range hh.le c
  have hs : grid h c ∈ Set.Icc 0 1 := ⟨hc, hu.trans (by linarith only [hn])⟩
  have ht := undo_scale (hc.trans hu) hn hu (((shrink_bound y j hs).1).trans_lt hx)
  have hy : ‖x-y‖ ≤ 2*(n*h) := by
    rw [norm_sub_rev]
    unfold y
    rw [add_assoc, add_sub_cancel_left]
    apply (norm_add_le _ _).trans
    rw [norm_kick, norm_kick, abs_of_nonneg (grid_range hh.le a).1, abs_of_nonneg (grid_range hh.le b).1]
    linarith only [(grid_range hh.le a).2, (grid_range hh.le b).2]
  rw [← sub_add_sub_cancel x y (attempt i i' j j' h a b c x)]
  apply (norm_add_le _ _).trans
  have h1 := (subtract_shrink y j hs).trans (mul_le_mul hu (show ‖y‖ ≤ 2 by linarith only [hn,ht])
    (norm_nonneg _) (hc.trans hu))
  exact (add_le_add hy h1).trans (by linarith)

lemma outer_preimage (i i' : ι) (j j' : κ) {h : ℝ} {n : ℕ}
    (hh : 0 < h) (hn : n*h ≤ 1/100) (a b c : Fin n)
    {S T : Set (Pure ι κ)}
    (hT : ∀ ψ ∈ S, ∀ φ : Pure ι κ, ‖φ.val - ψ.val‖ ≤ 16*(n*h) → φ ∈ T) :
    attempt i i' j j' h a b c ⁻¹' shell S ⊆ (1+4*(n*h)) • sector T := by
  intro x hx
  have he := Set.mem_preimage.mp hx
  have hl := sector_subset S he.1
  rw [Metric.mem_ball, dist_zero_right] at hl
  have hoff := attempt_offset x i i' j j' hh (by linarith only [hn]) a b c hl
  obtain ⟨ψ,hψ,r,hr,hrx⟩ := shell_rep he
  rw [hrx] at hoff
  exact wide_of_close hr (by positivity) hn hoff (hT ψ hψ)

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma shell_mono {S T : Set (Metric.sphere (0:E) 1)} (hs : S ⊆ T) : shell S ⊆ sector T := by
  intro x hx
  obtain ⟨r,hr,_,⟨ψ,hψ,rfl⟩,rfl⟩ := Set.mem_smul.mp hx.1
  exact Set.mem_smul.mpr ⟨r,hr,ψ.val,⟨ψ,hs hψ,rfl⟩,rfl⟩

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

lemma expanded_finite (μ : Measure E) [μ.IsAddHaarMeasure] (S : Set (Metric.sphere (0:E) 1))
    (r : ℝ) : μ (r • sector S) < ∞ := by
  rw [μ.addHaar_smul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (sector_finite μ S)

end

/-! ## Transporting shell hits between two sectors -/

section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma weighted_volume {i i' : ι} {j j' : κ}
    (hi : i ≠ i') (hj : j ≠ j') {n : ℕ} {t h : ℝ}
    (hh : h ∈ Set.Ioc 0 (1/100)) (hs : n*h ≤ 1/100)
    {S T : Set (Pure ι κ)} (hm : MeasurableSet S)
    (hsub : S ⊆ window ι κ t (h^12))
    (hT : ∀ ψ ∈ S, ∀ φ : Pure ι κ, ‖φ.val - ψ.val‖ ≤ 16*(n*h) → φ ∈ T) :
    (n:ℝ)^3 * volume.real (shell S) ≤
      6*(n:ℝ)^2 * volume.real ((1+4*(n*h)) • sector T) := by
  let f (u : Fin n × Fin n × Fin n) := attempt i i' j j' h u.1 u.2.1 u.2.2
  have hw : MeasurableSet (sector S) := cone_measurable hm
  have hm' : MeasurableSet (shell S) := hw.diff (hw.const_smul₀ _)
  have hk : ∀ x, ∑ u, (shell S).indicator (fun _ => (1:ℝ)) (f u x) ≤ 6*(n:ℝ)^2 := by
    intro x
    have h₀ : ∑ u, (rays ι κ t (h^12)).indicator (fun _ => (1:ℝ)) (f u x) ≤ 6*(n:ℝ)^2 := by
      simpa only [f, Fintype.sum_prod_type] using count_hits x hi hj hh (by linarith only [hs] : n*h ≤ 1) (t:=t)
    apply le_trans _ h₀
    apply Finset.sum_le_sum
    intro u _
    exact Set.indicator_le_indicator_of_subset (shell_mono hsub) (fun _ => zero_le_one) _
  have h0 := integrate_hits volume (expanded_finite volume T (1+4*(n*h))) hm' f
    (fun u => attempt_meas _ _ _ _ _ _ _ _)
    (fun u => outer_preimage _ _ _ _ hh.1 hs _ _ _ hT)
    (fun u => attempt_volume _ _ _ _ hh.1 (by linarith only [hs] : n*h ≤ 1/2) _ _ _ _) _ hk
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h0
  convert h0 using 2
  ring

lemma window_transport [Nontrivial (Space ι κ)] {i i' : ι} {j j' : κ}
    (hi : i ≠ i') (hj : j ≠ j') {n : ℕ} (hn : 0 < n) {t h : ℝ}
    (hh : h ∈ Set.Ioc 0 (1/100)) (hs : n*h ≤ 1/100)
    (hw : (Module.finrank ℝ (Space ι κ):ℝ) * (4*(n*h)) ≤ 1/2)
    {S T : Set (Pure ι κ)} (hm : MeasurableSet S) (ht : MeasurableSet T)
    (hsub : S ⊆ window ι κ t (h^12))
    (hT : ∀ ψ ∈ S, ∀ φ : Pure ι κ, ‖φ.val - ψ.val‖ ≤ 16*(n*h) → φ ∈ T) :
    (n:ℝ) * volume.toSphere.real S ≤ 24 * volume.toSphere.real T := by
  have hm0 := weighted_volume hi hj hh hs hm hsub hT
  have hp : 0 < (n:ℝ) := by positivity
  have hm1 := sector_margin (E:=Space ι κ) volume T (r := 4*(n*h))
    (by have := hh.1; positivity) (by linarith only [hs]) hw
  have hm2 := cancel_count hp hm0 hm1
  apply transfer_sectors (E:=Space ι κ) volume hm ht
  apply le_trans (mul_le_mul_of_nonneg_left (shell_volume volume hm) hp.le)
  linarith only [hm2]

end

/-! ## Layer integration of weighted estimates -/

section

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

lemma compare_layers {w : X → ℝ} (hw : Measurable w) (hp : ∀ x, 0 ≤ w x)
    {A : Set X} (hm : MeasurableSet A) {k M : ℝ} (hk : 0 ≤ k) (hM : 0 ≤ M)
    (h : ∀ t : ℝ, k * μ.real ({x | t ≤ w x} ∩ A) ≤ 24 * μ.real {x | t ≤ M * w x}) :
    ENNReal.ofReal k * μ.withDensity (fun x => ENNReal.ofReal (w x)) A ≤
    ENNReal.ofReal 24 * (ENNReal.ofReal M * μ.withDensity (fun x => ENNReal.ofReal (w x)) Set.univ) := by
  rw [withDensity_apply _ hm, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← lintegral_const_mul' (ENNReal.ofReal M) _ ENNReal.ofReal_ne_top]
  simp only [← ENNReal.ofReal_mul hM]
  rw [lintegral_eq_lintegral_meas_le _ (Filter.Eventually.of_forall hp) hw.aemeasurable,
    lintegral_eq_lintegral_meas_le _ (Filter.Eventually.of_forall (fun x => mul_nonneg hM (hp x)))
      (measurable_const.mul hw).aemeasurable]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  dsimp only
  rw [Measure.restrict_apply (measurableSet_le measurable_const hw)]
  have h₀ := ENNReal.ofReal_le_ofReal (h t)
  rw [ENNReal.ofReal_mul hk, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 24),
    measureReal_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at h₀
  exact h₀

lemma compare_weighted {w : X → ℝ} (hw : Measurable w) (hp : ∀ x, 0 ≤ w x)
    {A : Set X} (hm : MeasurableSet A) {k M : ℝ} (hk : 0 ≤ k) (hM : 0 ≤ M)
    (hi : Integrable w μ)
    (h : ∀ t : ℝ, k * μ.real ({x | t ≤ w x} ∩ A) ≤ 24 * μ.real {x | t ≤ M * w x}) :
    k * (μ.withDensity (fun x => ENNReal.ofReal (w x))).real A ≤
    24 * (M * (μ.withDensity (fun x => ENNReal.ofReal (w x))).real Set.univ) := by
  have := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  have hb := compare_layers μ hw hp hm hk hM h
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))) hb
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, ENNReal.toReal_ofReal hk,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 24), measureReal_def] using hr

end

section

variable {X : Type} [MeasurableSpace X] (μ : Measure X)

lemma weighted_total_pos {w : X → ℝ} (hw : Measurable w) (hp : ∀ x, 0 < w x)
    (hi : Integrable w μ) (hμ : μ ≠ 0) :
    0 < (μ.withDensity (fun x => ENNReal.ofReal (w x))).real Set.univ := by
  have := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  apply ne_of_gt
  rw [lintegral_pos_iff_support hw.ennreal_ofReal]
  have he : Function.support (fun x => ENNReal.ofReal (w x)) = Set.univ :=
    Set.eq_univ_of_forall (fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')
  rw [he]
  exact pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr hμ)

end

/-! ## Gibbs weights and recentring the spectrum -/

section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma weight_continuous (H : Hamiltonian ι κ) (β : ℝ) : Continuous (weight H β) := by
  unfold weight energy
  fun_prop

lemma weight_integrable (H : Hamiltonian ι κ) (β : ℝ) :
    Integrable (weight H β) (volume : Measure (Space ι κ)).toSphere :=
  (weight_continuous H β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma tilted_total [Nontrivial (Space ι κ)] (H : Hamiltonian ι κ) (β : ℝ) :
    0 < (tilted H β).real Set.univ :=
  weighted_total_pos _ (weight_continuous H β).measurable
    (fun _ => Real.exp_pos _) (weight_integrable H β) (Measure.toSphere_ne_zero _)

end

section

variable {I : Type} [Fintype I]

lemma coeff_bound (d : I → ℝ) {L : ℝ} (hL : 0 ≤ L) (hd : ∀ i, |d i| ≤ L)
    (u v : EuclideanSpace ℂ I) :
    (∑ i, d i * (‖u i‖^2 - ‖v i‖^2)) ≤ L * (‖u-v‖ * ‖u‖ + ‖u-v‖ * ‖v‖) := by
  have cs (x : EuclideanSpace ℂ I) : (∑ i, ‖u i - v i‖ * ‖x i‖) ≤ ‖u-v‖ * ‖x‖ := by
    rw [EuclideanSpace.norm_eq (u-v), EuclideanSpace.norm_eq x]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ (fun i => ‖u i - v i‖) (fun i => ‖x i‖)
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (cs u) (cs v)) hL)
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply le_trans (le_abs_self _)
  rw [abs_mul, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖u i‖ + ‖v i‖)]
  rw [← mul_add, mul_comm ‖u i - v i‖]
  exact mul_le_mul (hd i)
    (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)) (by positivity) hL

lemma recenter (d : I → ℝ) (r β : ℝ) (u v : EuclideanSpace ℂ I)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    -β * (∑ i, d i * ‖u i‖^2) - -β * (∑ i, d i * ‖v i‖^2) =
      ∑ i, (-β * (d i - r)) * (‖u i‖^2 - ‖v i‖^2) := by
  have hz : ∑ i, (‖u i‖^2 - ‖v i‖^2) = 0 := by
    rw [Finset.sum_sub_distrib, ← EuclideanSpace.norm_sq_eq u, ← EuclideanSpace.norm_sq_eq v, hu, hv, sub_self]
  calc
    _ = -β * (∑ i, d i * ‖u i‖^2) - -β * (∑ i, d i * ‖v i‖^2) +
        β*r * (∑ i, (‖u i‖^2 - ‖v i‖^2)) := by rw [hz, mul_zero, add_zero]
    _ = _ := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

end

section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma weight_ratio (H : Hamiltonian ι κ) (j : ι × κ)
    {β L : ℝ} (hβ : 0 < β) (hL : 0 ≤ L) (hd : ∀ i, β * |H.E i - H.E j| ≤ L)
    (ψ φ : Pure ι κ) (hdist : 2*L*‖φ.val-ψ.val‖ ≤ 1) :
    weight H β ψ ≤ Real.exp 1 * weight H β φ := by
  have hu : ‖H.coord ψ.val‖ = 1 := by simp
  have hv : ‖H.coord φ.val‖ = 1 := by simp
  have he : ∀ i, |-β * (H.E i - H.E j)| ≤ L := by
    intro i
    simpa only [abs_mul, abs_neg, abs_of_pos hβ] using hd i
  have h := coeff_bound _ hL he (H.coord ψ.val) (H.coord φ.val)
  rw [← recenter H.E (H.E j) β _ _ hu hv, hu, hv, ← map_sub, LinearIsometryEquiv.norm_map,
    norm_sub_rev ψ.val φ.val] at h
  unfold weight energy
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [h,hdist]

end

/-! ## The finite-dimensional inequality -/

section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma tilted_window [Nontrivial (Space ι κ)] {i i' : ι} {j j' : κ}
    (hi : i ≠ i') (hj : j ≠ j') {n : ℕ} (hn : 0 < n) {t h ε : ℝ}
    (hh : h ∈ Set.Ioc 0 (1/100)) (hs : n*h ≤ 1/100)
    (hw : (Module.finrank ℝ (Space ι κ):ℝ) * (4*(n*h)) ≤ 1/2) (hε : ε ≤ h^12)
    (H : Hamiltonian ι κ) {β L : ℝ} (hβ : 0 < β) (hL : 0 ≤ L)
    (hd : ∀ p q, β * |H.E p - H.E q| ≤ L) (hm : 32*L*(n*h) ≤ 1) :
    (n:ℝ) * (tilted H β).real (window ι κ t ε) ≤
      24 * (Real.exp 1 * (tilted H β).real Set.univ) := by
  have hmeas := (weight_continuous H β).measurable
  apply compare_weighted _ hmeas (fun _ => (Real.exp_pos _).le) (window_meas _ _)
    (Nat.cast_nonneg _) (Real.exp_pos _).le (weight_integrable H β)
  intro y
  apply window_transport hi hj hn (t:=t) hh hs hw
    ((measurableSet_le measurable_const hmeas).inter (window_meas _ _))
    (measurableSet_le measurable_const (measurable_const.mul hmeas))
  · exact fun ψ hψ => le_trans hψ.2 hε
  · intro ψ hψ φ hφ
    refine le_trans (show y ≤ weight H β ψ from hψ.1) ?_
    apply weight_ratio H (i,j) hβ hL (fun p => hd p (i,j))
    linarith only [hm, mul_le_mul_of_nonneg_left hφ (by positivity : 0 ≤ 2*L)]

end

/-! ## An exponential grid and the asymptotic bound -/

lemma decay_scaled {d : ℝ} (hd : 0 < d) (k : ℕ) (B : ℝ) :
    Tendsto (fun n : ℕ => B * (n:ℝ)^k * Real.exp (-(d*n))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => d*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hd
  have hp := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp ht).const_mul (B / d^k)
  rw [mul_zero] at hp
  apply hp.congr'
  filter_upwards with n
  simp only [Function.comp_apply, mul_pow]
  field_simp

lemma step_bound {x : ℝ} (hx : 0 ≤ x) :
    (⌈Real.exp (2*x)⌉₊ : ℝ) * Real.exp (-(4*x)) ≤ 2 * Real.exp (-(2*x)) := by
  have hp := Nat.ceil_lt_add_one (Real.exp_pos (2*x)).le
  have hu : (⌈Real.exp (2*x)⌉₊ : ℝ) ≤ 2 * Real.exp (2*x) := by
    linarith only [hp, Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 2*x)]
  apply (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans
  rw [mul_assoc, ← Real.exp_add, show 2*x + -(4*x) = -(2*x) by ring]

lemma step_width {C x : ℝ} (hc : C * Real.exp (-(48*x)) ≤ 1) :
    C * Real.exp (-(96*x)) ≤ Real.exp (-(4*x)) ^ 12 := by
  have hu := mul_le_mul_of_nonneg_right hc (Real.exp_pos (-(48*x))).le
  rw [mul_assoc, ← Real.exp_add, one_mul] at hu
  rw [← Real.exp_nat_mul]
  rw [show (↑(12:ℕ):ℝ) * -(4*x) = -(48*x) by ring,
    show -(96*x) = -(48*x) + -(48*x) by ring]
  exact hu

lemma scaled_bounds (a b : ℕ) {d : ℝ} (hd : 0 < d) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, let x := d*n
      let q := (⌈Real.exp (2*x)⌉₊ : ℝ) * Real.exp (-(4*x))
      q ≤ 1/100 ∧ (2*a*b*(n:ℝ)^2)*(4*q) ≤ 1/2 ∧
        32*Real.exp x*q ≤ 1 ∧ C * Real.exp (-(48*x)) ≤ 1 := by
  have h₁ := (decay_scaled (by positivity : 0 < 2*d) 0 2).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100))
  have h₂ := (decay_scaled (by positivity : 0 < 2*d) 2 (16*a*b)).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have h₃ := (decay_scaled hd 0 64).eventually (ge_mem_nhds zero_lt_one)
  have h₄ := (decay_scaled (by positivity : 0 < 48*d) 0 C).eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [h₁,h₂,h₃,h₄] with n h₁ h₂ h₃ h₄
  simp only [pow_zero, mul_one, mul_assoc] at h₁ h₂ h₃ h₄
  have hb := step_bound (show 0 ≤ d*n by positivity)
  refine ⟨hb.trans h₁, ?_, ?_, h₄⟩
  · apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4))
      (by positivity : (0:ℝ) ≤ 2*a*b*(n:ℝ)^2)).trans
    linarith only [h₂]
  · apply (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 32 * Real.exp (d*n))).trans
    rw [mul_mul_mul_comm, ← Real.exp_add, show d*n + -(2*(d*n)) = -(d*n) by ring]
    linarith only [h₃]

lemma real_dimension (a b n : ℕ) :
    (Module.finrank ℝ (Space (Fin (a*n)) (Fin (b*n))) : ℝ) = 2*a*b*(n:ℝ)^2 := by
  rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex]
  simp only [Space, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

lemma ratio_estimate {A B x : ℝ} (hp : 0 < B) (ha : 0 ≤ A)
    (hu : (⌈Real.exp (2*x)⌉₊ : ℝ) * A ≤ 24 * (Real.exp 1 * B)) :
    A / B ≤ 24 * Real.exp 1 * Real.exp (-(2*x)) := by
  have hv := (mul_le_mul_of_nonneg_right (Nat.le_ceil (Real.exp (2*x))) ha).trans hu
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ hp (Real.exp_pos _)).mpr
  rwa [mul_comm A, mul_assoc]

lemma scaled_estimate {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {β : ℝ} (hβ : 0 < β)
    (H : (n : ℕ) → Hamiltonian (Fin (a*n)) (Fin (b*n)))
    (hH : ∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop,
      ∀ i j, β * |(H n).E i - (H n).E j| ≤ Real.exp (d*n))
    (z : ℕ → ℝ) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 0 < (tilted (H n) β).real Set.univ ∧
      (tilted (H n) β).real (window _ _ (z n) (C * Real.exp (-(c*n)))) /
        (tilted (H n) β).real Set.univ ≤
        24 * Real.exp 1 * Real.exp (-(c/48*n)) := by
  let d := c/96
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [scaled_bounds a b hd C, hH d hd, eventually_gt_atTop 1] with n h hn hn'
  have ha' : Nontrivial (Fin (a*n)) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; exact hn'.trans_le (Nat.le_mul_of_pos_left n ha))
  have hb' : Nontrivial (Fin (b*n)) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; exact hn'.trans_le (Nat.le_mul_of_pos_left n hb))
  obtain ⟨i,i',hi⟩ := exists_pair_ne (Fin (a*n))
  obtain ⟨j,j',hj⟩ := exists_pair_ne (Fin (b*n))
  have hp := tilted_total (H n) β
  refine ⟨hp, ?_⟩
  let x := d*n
  have hx : 0 ≤ x := mul_nonneg hd.le (Nat.cast_nonneg _)
  have hk : 0 < ⌈Real.exp (2*x)⌉₊ := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hh : Real.exp (-(4*x)) ≤ 1/100 := by
    apply le_trans _ h.1
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by exact_mod_cast hk)
  rw [show c/48*n = 2*x by unfold x d; ring]
  apply ratio_estimate hp measureReal_nonneg
  apply tilted_window hi hj hk ⟨Real.exp_pos _,hh⟩ h.1 _ _ _ hβ (Real.exp_pos x).le hn h.2.2.1
  · rw [real_dimension]
    exact h.2.1
  · rw [show c*n = 96*x by unfold x d; ring]
    exact step_width h.2.2.2

theorem anti_concentration :
    ∀ a b : ℕ, 0 < a → 0 < b → ∀ β : ℝ, 0 < β →
    ∀ H : (n : ℕ) → Hamiltonian (Fin (a*n)) (Fin (b*n)),
      (∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop,
        ∀ i j, β * |(H n).E i - (H n).E j| ≤ Real.exp (d*n)) →
    ∀ z : ℕ → ℝ, ∀ C c : ℝ, 0 < C → 0 < c →
      (∀ᶠ n : ℕ in atTop, 0 < (tilted (H n) β).real Set.univ ∧
        (tilted (H n) β).real (window _ _ (z n) (C * Real.exp (-(c*n)))) /
          (tilted (H n) β).real Set.univ ≤
          24 * Real.exp 1 * Real.exp (-(c/48*n))) ∧
      Tendsto (fun n : ℕ =>
        (tilted (H n) β).real (window _ _ (z n) (C * Real.exp (-(c*n)))) /
          (tilted (H n) β).real Set.univ) atTop (𝓝 0) := by
  intro a b ha hb β hβ H hH z C c _ hc
  have he := scaled_estimate ha hb hβ H hH z C hc
  refine ⟨he, ?_⟩
  have ht := decay_scaled (by positivity : 0 < c/48) 0 (24 * Real.exp 1)
  simp only [pow_zero, mul_one] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall (fun _ => div_nonneg measureReal_nonneg measureReal_nonneg)
  · exact he.mono fun _ h => h.2

end OMA.P_mo_184542_c3

theorem OMA.solution : type_of% @OMA.S_mo_184542_c3.main :=
  OMA.P_mo_184542_c3.anti_concentration
