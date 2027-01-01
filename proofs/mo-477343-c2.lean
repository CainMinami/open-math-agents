import OMAStatements.S_mo_477343_c2
import Mathlib

-- Problem: mo-477343-c2 (corrects mo-477343)
-- Upstream: https://mathoverflow.net/questions/477343
-- Credit: @pankajarm
-- The route is Christopher Sorg's MathOverflow answer 509517 (2026-03-26, rewritten
-- 2026-04-24, https://mathoverflow.net/a/509517). The helper namespace Aux477343parent
-- reuses the parent's merged deterministic step (statement mo-477343, credited to yhay81;
-- merged proof credited to vadimloginov).
--
-- Plan: on the event that G_xx is invertible, charpoly K = z^n - sum c_j z^(j-1) with
-- c = G_xx^(-1) b (parent similarity plus the companion charpoly from PowerBasis); the
-- Mahler measure bound and the product of the roots give
-- q ^ #(roots outside [1/q, q]) <= (1 + sum |c_j|)^2 / |c_1|.  The probabilistic part uses
-- only one Gaussian coordinate at a time (lmarginal Fubini): |c_j| is large only if a row
-- is large or u_j lies in a thin slab around a hyperplane fixed by the other rows, and
-- |c_1| is small only if u_1 is large or u_{n+1} lies in a thin slab.

open MeasureTheory ProbabilityTheory Finset

namespace Aux477343c2

lemma one_coord {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (ν i)]
    {S : Set (∀ i, X i)} (hS : MeasurableSet S) (i : ι) (δ : ENNReal)
    (h : ∀ ω, ν i {x | Function.update ω i x ∈ S} ≤ δ) : Measure.pi ν S ≤ δ := by
  rcases isEmpty_or_nonempty (∀ i, X i) with hE | hne
  · rw [Set.eq_empty_of_isEmpty S]; simp
  obtain ⟨ω0⟩ := hne
  have hf : Measurable (S.indicator (1 : (∀ i, X i) → ENNReal)) :=
    measurable_one.indicator hS
  rw [← lintegral_indicator_one hS, lintegral_eq_lmarginal_univ ω0,
    ← Finset.insert_erase (mem_univ i), lmarginal_insert' _ hf (notMem_erase i _)]
  calc (∫⋯∫⁻_(univ.erase i), (fun x ↦ ∫⁻ xᵢ, S.indicator 1 (Function.update x i xᵢ) ∂ν i) ∂ν) ω0
      ≤ (∫⋯∫⁻_(univ.erase i), (fun _ ↦ δ) ∂ν) ω0 := by
        apply lmarginal_mono
        intro x
        have : (fun xᵢ => S.indicator (1 : (∀ i, X i) → ENNReal) (Function.update x i xᵢ)) =
            {xᵢ | Function.update x i xᵢ ∈ S}.indicator 1 := by
          ext xᵢ; simp [Set.indicator]
        simp only
        rw [this, lintegral_indicator_one₀]
        · exact h x
        · exact (hS.preimage (measurable_update x)).nullMeasurableSet
    _ = δ := by simp [lmarginal]

lemma gaussianPDFReal_le_half (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 / 2 := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have h1 : Real.exp (-x ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := sq_nonneg x; linarith
  have h2 : (2 : ℝ) ≤ √(2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [Real.pi_gt_three]
  have h3 : (√(2 * Real.pi))⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) h2
  have h4 : 0 ≤ (√(2 * Real.pi))⁻¹ := by positivity
  calc (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) ≤ (√(2 * Real.pi))⁻¹ * 1 := by gcongr
    _ ≤ 1 / 2 := by linarith

lemma gauss_ball (a h : ℝ) :
    gaussianReal 0 1 {x | |x - a| < h} ≤ ENNReal.ofReal h := by
  rcases le_or_gt h 0 with hh | hh
  · have : {x : ℝ | |x - a| < h} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact hh.trans (abs_nonneg _)
    rw [this]; simp
  have hs : {x : ℝ | |x - a| < h} = Set.Ioo (a - h) (a + h) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, abs_lt]; constructor <;> intro H <;>
      constructor <;> linarith [H.1, H.2]
  rw [gaussianReal_apply 0 one_ne_zero, hs]
  calc ∫⁻ x in Set.Ioo (a - h) (a + h), gaussianPDF 0 1 x
      ≤ ∫⁻ _ in Set.Ioo (a - h) (a + h), ENNReal.ofReal (1 / 2) := by
        apply lintegral_mono
        intro x
        rw [gaussianPDF]
        exact ENNReal.ofReal_le_ofReal (gaussianPDFReal_le_half x)
    _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * h) := by
        rw [setLIntegral_const, Real.volume_Ioo]; congr 2; ring
    _ = ENNReal.ofReal h := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

lemma gauss_point (a : ℝ) : gaussianReal 0 1 {a} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact measure_singleton a

lemma gauss_tail (c : ℝ) (hc : 0 < c) :
    gaussianReal 0 1 {x | c ≤ |x|} ≤ ENNReal.ofReal (1 / c ^ 2) := by
  have := meas_ge_le_variance_div_sq (μ := gaussianReal 0 1) (X := id)
    (memLp_id_gaussianReal 2) hc
  simpa [integral_id_gaussianReal, variance_id_gaussianReal] using this

end Aux477343c2

namespace Aux477343c2

lemma sum_update_mul {m : ℕ} (ω w : Fin m → ℝ) (k : Fin m) (y : ℝ) :
    ∑ l, Function.update ω k y l * w l = ∑ l, ω l * w l + (y - ω k) * w k := by
  have : Function.update ω k y = ω + Pi.single k (y - ω k) := by
    ext l; by_cases hl : l = k
    · subst hl; simp
    · simp [hl]
  rw [this]; simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]

lemma small_ball {m : ℕ} (w : Fin m → ℝ) (s : ℝ) :
    Measure.pi (fun _ : Fin m => gaussianReal 0 1) {x | |∑ k, x k * w k| < s * ∑ k, |w k|}
      ≤ ENNReal.ofReal (m * s) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨k0, -, hk0⟩ := Finset.exists_max_image univ (fun k => |w k|) ⟨⟨0, hm⟩, mem_univ _⟩
  have hsum : ∑ k, |w k| ≤ m * |w k0| := by
    calc ∑ k, |w k| ≤ ∑ _k : Fin m, |w k0| := sum_le_sum fun k _ => hk0 k (mem_univ k)
    _ = m * |w k0| := by simp
  have hmeas : MeasurableSet {x : Fin m → ℝ | |∑ k, x k * w k| < s * ∑ k, |w k|} := by
    apply measurableSet_lt
    · fun_prop
    · fun_prop
  apply one_coord _ hmeas k0
  intro ω
  by_cases hw : w k0 = 0
  · have hz : ∀ k, w k = 0 := fun k =>
      abs_nonpos_iff.mp ((hk0 k (mem_univ k)).trans (by simp [hw]))
    have hempty : {x : ℝ | Function.update ω k0 x ∈
        {x : Fin m → ℝ | |∑ k, x k * w k| < s * ∑ k, |w k|}} = ∅ := by
      ext x; simp [hz]
    rw [hempty]; simp
  · refine (measure_mono ?_).trans (gauss_ball (ω k0 - (∑ l, ω l * w l) / w k0) (m * s))
    intro y hy
    simp only [Set.mem_ofPred_eq, sum_update_mul] at hy ⊢
    have hpos : 0 < |w k0| := abs_pos.mpr hw
    have key : |y - (ω k0 - (∑ l, ω l * w l) / w k0)| * |w k0| =
        |∑ l, ω l * w l + (y - ω k0) * w k0| := by
      rw [← abs_mul]; congr 1; field_simp; ring
    have h2 : |∑ l, ω l * w l + (y - ω k0) * w k0| < m * s * |w k0| := by
      calc _ < s * ∑ k, |w k| := hy
        _ ≤ s * (m * |w k0|) := by
          rcases le_or_gt 0 s with hs | hs
          · gcongr
          · have : |∑ l, ω l * w l + (y - ω k0) * w k0| < s * ∑ k, |w k| := hy
            have h0 : s * ∑ k, |w k| ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg hs.le (sum_nonneg fun k _ => abs_nonneg _)
            linarith [abs_nonneg (∑ l, ω l * w l + (y - ω k0) * w k0)]
        _ = _ := by ring
    rw [← key] at h2
    exact lt_of_mul_lt_mul_right h2 hpos.le

/-- The law of an `m × m` matrix with i.i.d. `N(0,1)` entries. -/
noncomputable abbrev GM (m : ℕ) : Measure (Fin m → Fin m → ℝ) :=
  Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1

lemma entry_bound {m : ℕ} (r k : Fin m) (T : Set ℝ) (hT : MeasurableSet T) :
    GM m {U | U r k ∈ T} ≤ gaussianReal 0 1 T := by
  have hm : MeasurableSet {U : Fin m → Fin m → ℝ | U r k ∈ T} :=
    hT.preimage ((measurable_pi_apply k).comp (measurable_pi_apply r))
  apply one_coord _ hm r
  intro ω
  have hm2 : MeasurableSet {x : Fin m → ℝ | x k ∈ T} := hT.preimage (measurable_pi_apply k)
  have hs : {x : Fin m → ℝ | Function.update ω r x ∈ {U : Fin m → Fin m → ℝ | U r k ∈ T}} =
      {x | x k ∈ T} := by ext x; simp
  rw [hs]
  apply one_coord _ hm2 k
  intro x
  apply le_of_eq; congr 1; ext y; simp

lemma row_l1_tail {m : ℕ} (r : Fin m) (R : ℝ) (hR : 0 < R) :
    GM m {U | R < ∑ k, |U r k|} ≤ ENNReal.ofReal (m * (m / R) ^ 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact r.elim0
  have hmR : 0 < R / m := div_pos hR (by exact_mod_cast hm)
  have hsub : {U : Fin m → Fin m → ℝ | R < ∑ k, |U r k|} ⊆ ⋃ k, {U | U r k ∈ {x : ℝ | R / m ≤ |x|}} := by
    intro U hU
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hU ⊢
    by_contra hcon
    push Not at hcon
    have : ∑ k, |U r k| < ∑ _k : Fin m, R / m :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, mem_univ _⟩ fun k _ => hcon k
    simp at this
    rw [mul_div_cancel₀ _ (by exact_mod_cast hm.ne')] at this
    linarith
  calc GM m {U | R < ∑ k, |U r k|} ≤ ∑ k, GM m {U | U r k ∈ {x : ℝ | R / m ≤ |x|}} :=
        (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _k : Fin m, ENNReal.ofReal (1 / (R / m) ^ 2) := by
        gcongr with k
        exact (entry_bound r k _ (measurableSet_le measurable_const measurable_abs)).trans
          (gauss_tail _ hmR)
    _ = ENNReal.ofReal (m * (m / R) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp

lemma det_update_row_zero {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (v : Fin (k + 1) → ℝ) (x : ℝ) :
    (B.updateRow 0 (Function.update v 0 x)).det =
      (B.updateRow 0 (Function.update v 0 0)).det + x * (B.submatrix Fin.succ Fin.succ).det := by
  have hv : Function.update v 0 x = Function.update v 0 0 + x • Pi.single 0 1 := by
    ext l; by_cases hl : l = 0
    · subst hl; simp
    · simp [hl]
  rw [hv, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  congr 2
  rw [← Matrix.adjugate_apply, Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp

lemma cont_det_sub {m k : ℕ} (f g : Fin k → Fin m) :
    Continuous fun U : Fin m → Fin m → ℝ => ((Matrix.of U).submatrix f g).det :=
  Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (g j)).comp (continuous_apply (f i)))

lemma null_det {m : ℕ} : ∀ (k : ℕ) (f g : Fin k → Fin m), Function.Injective f →
    Function.Injective g → GM m {U | ((Matrix.of U).submatrix f g).det = 0} = 0
  | 0, f, g, _, _ => by simp
  | k + 1, f, g, hf, hg => by
    set D : (Fin m → Fin m → ℝ) → ℝ :=
      fun U => ((Matrix.of U).submatrix (f ∘ Fin.succ) (g ∘ Fin.succ)).det with hD
    have IH := null_det k (f ∘ Fin.succ) (g ∘ Fin.succ) (hf.comp (Fin.succ_injective _))
      (hg.comp (Fin.succ_injective _))
    have hsub : {U : Fin m → Fin m → ℝ | ((Matrix.of U).submatrix f g).det = 0} ⊆
        {U | D U = 0} ∪ {U | D U ≠ 0 ∧ ((Matrix.of U).submatrix f g).det = 0} := by
      intro U hU
      by_cases h : D U = 0
      · left; exact h
      · right; exact ⟨h, hU⟩
    refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) (by simp)
    rw [show {U | D U = 0} = {U : Fin m → Fin m → ℝ |
      ((Matrix.of U).submatrix (f ∘ Fin.succ) (g ∘ Fin.succ)).det = 0} from rfl, IH, zero_add]
    have hWm : MeasurableSet {U : Fin m → Fin m → ℝ | D U ≠ 0 ∧
        ((Matrix.of U).submatrix f g).det = 0} :=
      ((measurableSet_eq_fun (cont_det_sub _ _).measurable measurable_const).compl).inter
        (measurableSet_eq_fun (cont_det_sub _ _).measurable measurable_const)
    apply one_coord _ hWm (f 0) 0
    intro U
    set B := (Matrix.of U).submatrix f g
    have hrow : ∀ w : Fin m → ℝ, (Matrix.of (Function.update U (f 0) w)).submatrix f g =
        B.updateRow 0 (w ∘ g) := by
      intro w; ext i j
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [B]
      · have : f i.succ ≠ f 0 := hf.ne (Fin.succ_ne_zero i)
        simp [B, Function.update_of_ne this]
    have hDu : ∀ w : Fin m → ℝ, D (Function.update U (f 0) w) = D U := by
      intro w
      have : ((Matrix.of (Function.update U (f 0) w)).submatrix f g).submatrix Fin.succ Fin.succ =
          B.submatrix Fin.succ Fin.succ := by
        rw [hrow]; ext i j; simp
      simp only [hD]
      rw [← Matrix.submatrix_submatrix, this, Matrix.submatrix_submatrix]
    have hWm2 : MeasurableSet {w : Fin m → ℝ | Function.update U (f 0) w ∈
        {U | D U ≠ 0 ∧ ((Matrix.of U).submatrix f g).det = 0}} :=
      hWm.preimage (measurable_update U)
    apply one_coord _ hWm2 (g 0) 0
    intro r
    by_cases h0 : D U = 0
    · apply le_of_eq
      convert measure_empty (μ := gaussianReal 0 1)
      ext x; simp [hDu, h0]
    · refine (measure_mono ?_).trans (le_of_eq (gauss_point
        (-(B.updateRow 0 (Function.update (r ∘ g) 0 0)).det / D U)))
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      obtain ⟨-, hx⟩ := hx
      rw [hrow, Function.update_comp_eq_of_injective r hg 0 x, det_update_row_zero] at hx
      rw [Set.mem_singleton_iff]
      have hBD : (B.submatrix Fin.succ Fin.succ).det = D U := rfl
      rw [hBD] at hx
      field_simp
      linarith

end Aux477343c2

namespace Aux477343c2
open Polynomial

/-- The companion matrix (same shape as `OMA.S_mo_477343.C`). -/
def Cm {k : ℕ} (c : Fin (k + 1) → ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j => if j = Fin.last k then c i else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

lemma coeff_compPoly {R : Type*} [CommRing R] {N : ℕ} (a : Fin N → R) (i : ℕ) (hi : i < N) :
    (X ^ N - ∑ l : Fin N, C (a l) * X ^ (l : ℕ) : R[X]).coeff i = - a ⟨i, hi⟩ := by
  rw [coeff_sub, coeff_X_pow, if_neg (by omega), finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single ⟨i, hi⟩]
  · simp
  · intro b _ hb; rw [if_neg]; intro h; exact hb (Fin.ext h.symm)
  · simp

lemma compPoly_monic {R : Type*} [CommRing R] [Nontrivial R] {N : ℕ} (a : Fin N → R) :
    (X ^ N - ∑ l : Fin N, C (a l) * X ^ (l : ℕ) : R[X]).Monic ∧
    (X ^ N - ∑ l : Fin N, C (a l) * X ^ (l : ℕ) : R[X]).natDegree = N := by
  have hdeg := degree_sum_fin_lt a
  have hm := monic_X_pow_sub hdeg
  refine ⟨hm, ?_⟩
  have h2 : (X ^ N - ∑ l : Fin N, C (a l) * X ^ (l : ℕ) : R[X]).degree = N := by
    rw [degree_sub_eq_left_of_degree_lt] <;> simp [hdeg]
  exact natDegree_eq_of_degree_eq_some h2

lemma charpoly_Cm {k : ℕ} (c : Fin (k + 1) → ℝ) :
    (Cm c).charpoly = X ^ (k + 1) - ∑ i : Fin (k + 1), C (c i) * X ^ (i : ℕ) := by
  set q : ℝ[X] := X ^ (k + 1) - ∑ i : Fin (k + 1), C (c i) * X ^ (i : ℕ) with hq
  obtain ⟨hmon, hnat⟩ := compPoly_monic (R := ℝ) c
  let pb := AdjoinRoot.powerBasis hmon.ne_zero
  have hdim : pb.dim = k + 1 := by simp only [pb, AdjoinRoot.powerBasis_dim]; exact hnat
  have hmin : minpoly ℝ pb.gen = q := AdjoinRoot.minpoly_powerBasis_gen_of_monic hmon
  have h1 := charpoly_leftMulMatrix pb
  rw [PowerBasis.leftMulMatrix, PowerBasis.minpolyGen_eq, hmin] at h1
  have hM : Cm c = Matrix.reindex (finCongr hdim) (finCongr hdim) (@Matrix.of (Fin pb.dim)
      (Fin pb.dim) _ fun i j =>
        if (j : ℕ) + 1 = pb.dim then -q.coeff ↑i else if (i : ℕ) = j + 1 then 1 else 0) := by
    ext i j
    simp only [Cm, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast]
    by_cases hj : j = Fin.last k
    · have : (j : ℕ) + 1 = pb.dim := by rw [hdim, hj]; simp
      rw [if_pos hj, if_pos this, coeff_compPoly c i i.2]; simp
    · have : ¬ ((j : ℕ) + 1 = pb.dim) := by
        rw [hdim]; intro h; apply hj; ext; simp; omega
      rw [if_neg hj, if_neg this]
  rw [hM, Matrix.charpoly_reindex, h1]

lemma max_sq_div_ge {z : ℂ} (hz : z ≠ 0) (q : ℝ) (hq : 1 < q) :
    1 ≤ max 1 ‖z‖ ^ 2 / ‖z‖ ∧
    (¬ (q⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ q) → q ≤ max 1 ‖z‖ ^ 2 / ‖z‖) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rcases le_total 1 ‖z‖ with h | h
  · rw [max_eq_right h, sq, mul_div_assoc, div_self hn.ne', mul_one]
    refine ⟨h, fun hnot => ?_⟩
    by_contra hlt; push Not at hlt
    apply hnot; refine ⟨?_, hlt.le⟩
    exact (inv_le_one_of_one_le₀ hq.le).trans h
  · rw [max_eq_left h, one_pow]
    refine ⟨by rw [le_div_iff₀ hn]; linarith, fun hnot => ?_⟩
    have hlt : ‖z‖ < q⁻¹ := by
      by_contra hge; push Not at hge
      exact hnot ⟨hge, h.trans hq.le⟩
    rw [le_div_iff₀ hn]
    calc q * ‖z‖ ≤ q * q⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by linarith)

lemma pow_card_le_prod_real (s : Multiset ℝ) (a : ℝ) (ha : 0 ≤ a) (h : ∀ x ∈ s, a ≤ x) :
    a ^ Multiset.card s ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.card_cons, Multiset.prod_cons, pow_succ']
    have hb := h b (Multiset.mem_cons_self _ _)
    exact mul_le_mul hb (ih fun x hx => h x (Multiset.mem_cons_of_mem hx)) (pow_nonneg ha _)
      (ha.trans hb)

lemma roots_bound {N : ℕ} (hN : 0 < N) (a : Fin N → ℂ) (ha : a ⟨0, hN⟩ ≠ 0) (q : ℝ)
    (hq : 1 < q) :
    (X ^ N - ∑ i : Fin N, C (a i) * X ^ (i : ℕ) : ℂ[X]).roots.card = N ∧
    q ^ ((X ^ N - ∑ i : Fin N, C (a i) * X ^ (i : ℕ) : ℂ[X]).roots.filter
      (fun z => ¬ (q⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ q))).card ≤ (1 + ∑ i, ‖a i‖) ^ 2 / ‖a ⟨0, hN⟩‖ := by
  classical
  set p : ℂ[X] := X ^ N - ∑ i : Fin N, C (a i) * X ^ (i : ℕ) with hp
  obtain ⟨hmon, hnat⟩ := compPoly_monic (R := ℂ) a
  rw [← hp] at hmon hnat
  have hcard : p.roots.card = N := by rw [IsAlgClosed.card_roots_eq_natDegree, hnat]
  refine ⟨hcard, ?_⟩
  -- Mahler measure bound
  have hM : (p.roots.map (fun z => max 1 ‖z‖)).prod ≤ 1 + ∑ i, ‖a i‖ := by
    have h1 := mahlerMeasure_eq_leadingCoeff_mul_prod_roots p
    rw [hmon.leadingCoeff, norm_one, one_mul] at h1
    rw [← h1]
    refine (mahlerMeasure_le_sum_norm_coeff p).trans (le_of_eq ?_)
    rw [sum_over_range' p (fun _ => norm_zero) (N + 1) (by omega), Finset.sum_range_succ]
    have hlead : p.coeff N = 1 := by
      have := hmon.coeff_natDegree; rwa [hnat] at this
    rw [hlead, norm_one, add_comm, Finset.sum_range]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_compPoly a i i.2]; simp
  -- product of roots
  have hsplit : Splits p := IsAlgClosed.splits p
  have hprod : (p.roots.map (fun z => ‖z‖)).prod = ‖a ⟨0, hN⟩‖ := by
    have h0 := hsplit.coeff_zero_eq_prod_roots_of_monic hmon
    rw [coeff_compPoly a 0 hN] at h0
    have : ‖p.roots.prod‖ = ‖a ⟨0, hN⟩‖ := by
      have h2 := congrArg norm h0
      rw [norm_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h2
      exact h2.symm
    rw [← this]
    exact (map_multiset_prod (normHom : ℂ →*₀ ℝ) p.roots).symm
  have hnz : ∀ z ∈ p.roots, z ≠ 0 := by
    intro z hz h0
    rw [h0, mem_roots hmon.ne_zero, IsRoot, ← coeff_zero_eq_eval_zero,
      coeff_compPoly a 0 hN, neg_eq_zero] at hz
    exact ha hz
  set P : ℂ → Prop := fun z => ¬ (q⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ q)
  set g : ℂ → ℝ := fun z => max 1 ‖z‖ ^ 2 / ‖z‖
  have hg_prod : (p.roots.map g).prod =
      (p.roots.map (fun z => max 1 ‖z‖)).prod ^ 2 / ‖a ⟨0, hN⟩‖ := by
    rw [← hprod, ← Multiset.prod_map_pow, ← Multiset.prod_map_div]
  have hsplit2 : (p.roots.map g).prod = ((p.roots.filter P).map g).prod *
      ((p.roots.filter (fun z => ¬ P z)).map g).prod := by
    rw [← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]
  have hA : q ^ (p.roots.filter P).card ≤ ((p.roots.filter P).map g).prod := by
    rw [← Multiset.card_map g]
    apply pow_card_le_prod_real _ q (by linarith)
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨hz1, hz2⟩ := Multiset.mem_filter.mp hz
    exact (max_sq_div_ge (hnz z hz1) q hq).2 hz2
  have hB : 1 ≤ ((p.roots.filter (fun z => ¬ P z)).map g).prod := by
    have := pow_card_le_prod_real ((p.roots.filter (fun z => ¬ P z)).map g) 1 zero_le_one ?_
    · simpa using this
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    exact (max_sq_div_ge (hnz z (Multiset.mem_filter.mp hz).1) q hq).1
  have hApos : 0 ≤ ((p.roots.filter P).map g).prod := by
    apply Multiset.prod_nonneg; intro x hx
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hx
    positivity
  have hMpos : 0 ≤ (p.roots.map (fun z => max 1 ‖z‖)).prod := by
    apply Multiset.prod_nonneg; intro x hx
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.mp hx
    positivity
  calc q ^ (p.roots.filter P).card ≤ ((p.roots.filter P).map g).prod := hA
    _ ≤ ((p.roots.filter P).map g).prod *
        ((p.roots.filter (fun z => ¬ P z)).map g).prod := le_mul_of_one_le_right hApos hB
    _ = (p.roots.map (fun z => max 1 ‖z‖)).prod ^ 2 / ‖a ⟨0, hN⟩‖ := by rw [← hsplit2, hg_prod]
    _ ≤ (1 + ∑ i, ‖a i‖) ^ 2 / ‖a ⟨0, hN⟩‖ := by gcongr

end Aux477343c2

namespace Aux477343c2
open OMA.S_mo_477343_c2 Matrix

variable {n : ℕ}

lemma Gxx_apply (U : Fin (n + 1) → Fin (n + 1) → ℝ) (i j : Fin n) :
    Gxx U i j = ∑ k, U i.castSucc k * U j.castSucc k := by
  simp [Gxx, OMA.S_mo_477343_c2.gram, Matrix.mul_apply]

lemma Gyx_apply (U : Fin (n + 1) → Fin (n + 1) → ℝ) (i j : Fin n) :
    Gyx U i j = ∑ k, U i.succ k * U j.castSucc k := by
  simp [Gyx, OMA.S_mo_477343_c2.gram, Matrix.mul_apply]

/-- `b_i = ⟨u_i, u_{n+1}⟩`. -/
def bvec (U : Fin (n + 1) → Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i => ∑ k, U i.castSucc k * U (Fin.last n) k

/-- The coefficients `c = G_xx⁻¹ b` of the projection of `u_{n+1}` on the span of the others. -/
noncomputable def cvec (U : Fin (n + 1) → Fin (n + 1) → ℝ) : Fin n → ℝ :=
  (Gxx U)⁻¹ *ᵥ bvec U

lemma Gxx_cvec (U : Fin (n + 1) → Fin (n + 1) → ℝ) (hU : (Gxx U).det ≠ 0) :
    Gxx U *ᵥ cvec U = bvec U := by
  rw [cvec, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hU), one_mulVec]

lemma c_bound (U : Fin (n + 1) → Fin (n + 1) → ℝ) (hU : (Gxx U).det ≠ 0) (j : Fin n)
    (w : Fin (n + 1) → ℝ) (hw : ∀ i : Fin n, i ≠ j → ∑ k, U i.castSucc k * w k = 0) :
    |cvec U j * ∑ k, U j.castSucc k * w k| ≤ (∑ k, |U (Fin.last n) k|) * ∑ k, |w k| := by
  set c := cvec U with hc
  set u := U (Fin.last n) with hu
  set y : Fin (n + 1) → ℝ := fun k => ∑ i, c i * U i.castSucc k with hy
  have hswap : ∀ v : Fin (n + 1) → ℝ,
      ∑ k, y k * v k = ∑ i, c i * ∑ k, U i.castSucc k * v k := by
    intro v
    simp only [hy, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro k _; ring
  have hyw : ∑ k, y k * w k = c j * ∑ k, U j.castSucc k * w k := by
    rw [hswap, Finset.sum_eq_single j]
    · intro i _ hi; rw [hw i hi, mul_zero]
    · simp
  have hUy : ∀ i : Fin n, ∑ k, U i.castSucc k * y k = bvec U i := by
    intro i
    have h := congrFun (Gxx_cvec U hU) i
    rw [← h]
    simp only [mulVec, dotProduct, Gxx_apply, hy, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _; apply Finset.sum_congr rfl; intro k _; ring
  have hyy : ∑ k, y k ^ 2 = ∑ k, y k * u k := by
    have h1 : ∑ k, y k ^ 2 = ∑ k, y k * y k := by simp [sq]
    rw [h1, hswap, hswap]
    apply Finset.sum_congr rfl; intro i _
    rw [hUy i]; rfl
  have cs1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y u
  have cs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y w
  have hY : ∑ k, y k ^ 2 ≤ ∑ k, u k ^ 2 := by
    rw [← hyy] at cs1
    have h0 : 0 ≤ ∑ k, y k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    rcases h0.eq_or_lt with h | h
    · rw [← h]; exact Finset.sum_nonneg fun k _ => sq_nonneg _
    · rw [sq] at cs1; exact le_of_mul_le_mul_left cs1 h
  have hu2 : ∑ k, u k ^ 2 ≤ (∑ k, |u k|) ^ 2 := by
    have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun k => |u k|)
      (fun k _ => abs_nonneg _)
    simpa [sq_abs] using this
  have hw2 : ∑ k, w k ^ 2 ≤ (∑ k, |w k|) ^ 2 := by
    have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun k => |w k|)
      (fun k _ => abs_nonneg _)
    simpa [sq_abs] using this
  rw [← hyw]
  apply abs_le_of_sq_le_sq _ (mul_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _)
    (Finset.sum_nonneg fun k _ => abs_nonneg _))
  calc (∑ k, y k * w k) ^ 2 ≤ (∑ k, y k ^ 2) * ∑ k, w k ^ 2 := cs2
    _ ≤ (∑ k, u k ^ 2) * ∑ k, w k ^ 2 :=
        mul_le_mul_of_nonneg_right hY (Finset.sum_nonneg fun k _ => sq_nonneg _)
    _ ≤ (∑ k, |u k|) ^ 2 * (∑ k, |w k|) ^ 2 :=
        mul_le_mul hu2 hw2 (Finset.sum_nonneg fun k _ => sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring

/-- The vector `v` with `c_j = ⟨u_{n+1}, v⟩`; it depends only on the rows `u_1, …, u_n`. -/
noncomputable def vvec (U : Fin (n + 1) → Fin (n + 1) → ℝ) (j : Fin n) : Fin (n + 1) → ℝ :=
  fun k => ∑ i, (Gxx U)⁻¹ j i * U i.castSucc k

lemma c_eq_v (U : Fin (n + 1) → Fin (n + 1) → ℝ) (j : Fin n) :
    cvec U j = ∑ k, U (Fin.last n) k * vvec U j k := by
  simp only [cvec, mulVec, dotProduct, bvec, vvec, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro k _; ring

lemma one_le_v (U : Fin (n + 1) → Fin (n + 1) → ℝ) (hU : (Gxx U).det ≠ 0) (j : Fin n) :
    1 ≤ (∑ k, |U j.castSucc k|) * ∑ k, |vvec U j k| := by
  have h1 : ∑ k, U j.castSucc k * vvec U j k = 1 := by
    have h := congrFun (congrFun (nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hU)) j) j
    rw [Matrix.one_apply_eq, Matrix.mul_apply] at h
    rw [← h]
    simp only [vvec, Gxx_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro k _; ring
  calc (1 : ℝ) = |∑ k, U j.castSucc k * vvec U j k| := by rw [h1, abs_one]
    _ ≤ ∑ k, |U j.castSucc k| * |vvec U j k| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_mul]
    _ ≤ ∑ k, |U j.castSucc k| * ∑ l, |vvec U j l| := by
        gcongr with k
        exact Finset.single_le_sum (f := fun l => |vvec U j l|) (fun l _ => abs_nonneg _)
          (Finset.mem_univ k)
    _ = _ := by rw [Finset.sum_mul]

lemma cont_Gxx : Continuous fun U : Fin (n + 1) → Fin (n + 1) → ℝ => Gxx U := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Gxx_apply]
  fun_prop

lemma meas_inv_entry (i j : Fin n) :
    Measurable fun U : Fin (n + 1) → Fin (n + 1) → ℝ => (Gxx U)⁻¹ i j := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact (cont_Gxx.matrix_det.measurable.inv).mul
    ((continuous_apply_apply i j).comp cont_Gxx.matrix_adjugate).measurable

lemma meas_cvec (j : Fin n) : Measurable fun U : Fin (n + 1) → Fin (n + 1) → ℝ => cvec U j := by
  simp only [cvec, mulVec, dotProduct, bvec]
  refine Finset.measurable_sum _ fun i _ => (meas_inv_entry j i).mul ?_
  exact Continuous.measurable (by fun_prop)

lemma Gxx_update_last (U : Fin (n + 1) → Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ) :
    Gxx (Function.update U (Fin.last n) x) = Gxx U := by
  ext i j
  simp [Gxx_apply]

lemma vvec_update_last (U : Fin (n + 1) → Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ) (j : Fin n) :
    vvec (Function.update U (Fin.last n) x) j = vvec U j := by
  ext k
  simp [vvec, Gxx_update_last]

end Aux477343c2

namespace Aux477343c2
open OMA.S_mo_477343_c2 Matrix

lemma gm_eq (n : ℕ) : gaussianMatrix n = GM (n + 1) := rfl

lemma det_Gxx_null (n : ℕ) : gaussianMatrix n {U | (Gxx U).det = 0} = 0 := by
  have hsub : {U : Fin (n + 1) → Fin (n + 1) → ℝ | (Gxx U).det = 0} ⊆
      {U | ((Matrix.of U).submatrix Fin.castSucc Fin.castSucc).det = 0} := by
    intro U hU
    simp only [Set.mem_ofPred_eq] at hU ⊢
    obtain ⟨a, ha, hGa⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hU
    set X : Matrix (Fin n) (Fin (n + 1)) ℝ := Matrix.of fun i k => U i.castSucc k with hX
    have hG : Gxx U = X * X.transpose := by
      ext i j; simp [Gxx_apply, X, Matrix.mul_apply]
    have h0 : (a ᵥ* X) ⬝ᵥ (a ᵥ* X) = 0 := by
      have : a ⬝ᵥ (Gxx U *ᵥ a) = 0 := by rw [hGa, dotProduct_zero]
      rw [hG, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose] at this
      exact this
    have h1 : a ᵥ* X = 0 := dotProduct_self_eq_zero.mp h0
    apply Matrix.exists_vecMul_eq_zero_iff.mp
    refine ⟨a, ha, ?_⟩
    ext l
    have := congrFun h1 l.castSucc
    simpa [vecMul, dotProduct, X] using this
  rw [gm_eq]
  exact le_antisymm ((measure_mono hsub).trans (le_of_eq (null_det n _ _
    (Fin.castSucc_injective n) (Fin.castSucc_injective n)))) (by simp)

lemma exists_perp (n : ℕ) (U : Fin (n + 1) → Fin (n + 1) → ℝ) (j : Fin n) :
    ∃ w : Fin (n + 1) → ℝ, w ≠ 0 ∧ ∀ i : Fin n, i ≠ j → ∑ k, U i.castSucc k * w k = 0 := by
  classical
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun r k =>
    if ∃ i : Fin n, i ≠ j ∧ r = i.castSucc then U r k else 0
  have hM : M.det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last n)
    intro k
    simp only [M, Matrix.of_apply]
    rw [if_neg]
    rintro ⟨i, -, h⟩
    exact (Fin.castSucc_lt_last i).ne' h
  obtain ⟨w, hw0, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM
  refine ⟨w, hw0, fun i hi => ?_⟩
  have := congrFun hMw i.castSucc
  have hcond : ∃ i2 : Fin n, i2 ≠ j ∧ i.castSucc = i2.castSucc := ⟨i, hi, rfl⟩
  simp only [M, mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, if_pos hcond] at this
  exact this

lemma E1 (n : ℕ) (j : Fin n) (R t : ℝ) (hR : 0 < R) (ht : 0 < t) :
    gaussianMatrix n {U | (Gxx U).det ≠ 0 ∧ ∑ k, |U (Fin.last n) k| ≤ R ∧ t < |cvec U j|} ≤
      ENNReal.ofReal ((n + 1 : ℕ) * (R / t)) := by
  rw [gm_eq]
  have hmeas : MeasurableSet {U : Fin (n + 1) → Fin (n + 1) → ℝ |
      (Gxx U).det ≠ 0 ∧ ∑ k, |U (Fin.last n) k| ≤ R ∧ t < |cvec U j|} := by
    have hm1 : MeasurableSet {U : Fin (n + 1) → Fin (n + 1) → ℝ | (Gxx U).det ≠ 0} :=
      (measurableSet_eq_fun cont_Gxx.matrix_det.measurable measurable_const).compl
    have hm2 : MeasurableSet {U : Fin (n + 1) → Fin (n + 1) → ℝ | ∑ k, |U (Fin.last n) k| ≤ R} :=
      measurableSet_le (Continuous.measurable
        (f := fun U : Fin (n + 1) → Fin (n + 1) → ℝ => ∑ k, |U (Fin.last n) k|) (by fun_prop))
        measurable_const
    have hm3 : MeasurableSet {U : Fin (n + 1) → Fin (n + 1) → ℝ | t < |cvec U j|} :=
      measurableSet_lt measurable_const (meas_cvec j).abs
    exact hm1.inter (hm2.inter hm3)
  apply one_coord _ hmeas j.castSucc
  intro U
  obtain ⟨w, hw0, hw⟩ := exists_perp n U j
  refine (measure_mono ?_).trans (small_ball w (R / t))
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨hdet, hR', hct⟩ := hx
  set U' := Function.update U j.castSucc x with hU'
  have hw' : ∀ i : Fin n, i ≠ j → ∑ k, U' i.castSucc k * w k = 0 := by
    intro i hi
    rw [hU', Function.update_of_ne (fun h => hi (Fin.castSucc_injective _ h))]
    exact hw i hi
  have hb := c_bound U' hdet j w hw'
  have hx' : U' j.castSucc = x := by simp [U']
  rw [hx', abs_mul] at hb
  have hwpos : 0 < ∑ k, |w k| := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hw0
    exact lt_of_lt_of_le (abs_pos.mpr hk)
      (Finset.single_le_sum (f := fun l => |w l|) (fun l _ => abs_nonneg _) (Finset.mem_univ k))
  have hb2 : |cvec U' j| * |∑ k, x k * w k| ≤ R * ∑ k, |w k| :=
    hb.trans (mul_le_mul_of_nonneg_right hR' hwpos.le)
  rw [div_mul_eq_mul_div, lt_div_iff₀ ht]
  rcases (abs_nonneg (∑ k, x k * w k)).eq_or_lt with h0 | h0
  · rw [← h0]; simp only [zero_mul]; positivity
  · calc |∑ k, x k * w k| * t < |∑ k, x k * w k| * |cvec U' j| := by gcongr
      _ = |cvec U' j| * |∑ k, x k * w k| := by ring
      _ ≤ R * ∑ k, |w k| := hb2

lemma E2 (n : ℕ) (hn : 0 < n) (R τ : ℝ) :
    gaussianMatrix n {U | (Gxx U).det ≠ 0 ∧ ∑ k, |U (⟨0, hn⟩ : Fin n).castSucc k| ≤ R ∧
      |cvec U ⟨0, hn⟩| < τ} ≤ ENNReal.ofReal ((n + 1 : ℕ) * (R * τ)) := by
  rw [gm_eq]
  set j0 : Fin n := ⟨0, hn⟩
  have hmeas : MeasurableSet {U : Fin (n + 1) → Fin (n + 1) → ℝ |
      (Gxx U).det ≠ 0 ∧ ∑ k, |U j0.castSucc k| ≤ R ∧ |cvec U j0| < τ} := by
    have hm1 : MeasurableSet {U : Fin (n + 1) → Fin (n + 1) → ℝ | (Gxx U).det ≠ 0} :=
      (measurableSet_eq_fun cont_Gxx.matrix_det.measurable measurable_const).compl
    have hm2 : MeasurableSet {U : Fin (n + 1) → Fin (n + 1) → ℝ | ∑ k, |U j0.castSucc k| ≤ R} :=
      measurableSet_le (Continuous.measurable
        (f := fun U : Fin (n + 1) → Fin (n + 1) → ℝ => ∑ k, |U j0.castSucc k|) (by fun_prop))
        measurable_const
    have hm3 : MeasurableSet {U : Fin (n + 1) → Fin (n + 1) → ℝ | |cvec U j0| < τ} :=
      measurableSet_lt (meas_cvec j0).abs measurable_const
    exact hm1.inter (hm2.inter hm3)
  apply one_coord _ hmeas (Fin.last n)
  intro U
  by_cases hdet : (Gxx U).det = 0
  · have hE : {x : Fin (n + 1) → ℝ | Function.update U (Fin.last n) x ∈
        {U : Fin (n + 1) → Fin (n + 1) → ℝ |
          (Gxx U).det ≠ 0 ∧ ∑ k, |U j0.castSucc k| ≤ R ∧ |cvec U j0| < τ}} = ∅ := by
      ext x; simp [Gxx_update_last, hdet]
    rw [hE, measure_empty]; simp
  refine (measure_mono ?_).trans (small_ball (vvec U j0) (R * τ))
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨-, hR', hc⟩ := hx
  have hne : Fin.last n ≠ j0.castSucc := (Fin.castSucc_lt_last j0).ne'
  rw [c_eq_v, vvec_update_last, Function.update_self] at hc
  rw [Function.update_of_ne hne.symm] at hR'
  have h1 := one_le_v U hdet j0
  have hτ : 0 < τ := lt_of_le_of_lt (abs_nonneg _) hc
  have hv : 1 ≤ R * ∑ k, |vvec U j0 k| :=
    h1.trans (mul_le_mul_of_nonneg_right hR' (Finset.sum_nonneg fun k _ => abs_nonneg _))
  calc |∑ k, x k * vvec U j0 k| < τ := hc
    _ ≤ τ * (R * ∑ k, |vvec U j0 k|) := le_mul_of_one_le_right hτ.le hv
    _ = R * τ * ∑ k, |vvec U j0 k| := by ring

end Aux477343c2

/-! The parent's deterministic step (statement `mo-477343`, credited to yhay81; its merged
proof, credited to vadimloginov), reused here as a helper: `G_yx = Cᵀ G_xx`, hence
`charpoly (G_xx⁻¹ G_yx) = charpoly C`. -/
namespace Aux477343parent
open Matrix

/-- The companion matrix with ones on the subdiagonal and last column `c`. -/
def C {n : ℕ} (c : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => if j = Fin.last n then c i else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- `X`: the rows `u₁, …, u_{n+1}`. -/
def Xm {n m : ℕ} (u : Fin (n + 2) → Fin m → ℝ) : Matrix (Fin (n + 1)) (Fin m) ℝ :=
  Matrix.of fun i => u i.castSucc

/-- `Y`: the rows `u₂, …, u_{n+2}`. -/
def Ym {n m : ℕ} (u : Fin (n + 2) → Fin m → ℝ) : Matrix (Fin (n + 1)) (Fin m) ℝ :=
  Matrix.of fun i => u i.succ

theorem part1 (n m : ℕ) (u : Fin (n + 2) → Fin m → ℝ) (c : Fin (n + 1) → ℝ)
    (h : ∀ i : Fin (n + 1), (u (Fin.last (n + 1)) - ∑ j, c j • u j.castSucc) ⬝ᵥ u i.castSucc = 0) :
    Ym u * (Xm u).transpose = (C c).transpose * (Xm u * (Xm u).transpose) := by
  ext i j
  have hj := h j
  rw [sub_dotProduct, sum_dotProduct, sub_eq_zero] at hj
  simp only [Matrix.mul_apply, Matrix.transpose_apply, C, Xm, Ym, Matrix.of_apply]
  by_cases hi : i = Fin.last n
  · aesop
  · simp only [if_neg hi]
    have hlt : (i : ℕ) < n := by grind
    let k0 : Fin (n + 1) := ⟨i + 1, by omega⟩
    rw [Finset.sum_eq_single k0]
    · aesop
    · grind
    · simp

theorem similarity (n m : ℕ) (u : Fin (n + 2) → Fin m → ℝ) (c : Fin (n + 1) → ℝ)
    (h : ∀ i : Fin (n + 1), (u (Fin.last (n + 1)) - ∑ j, c j • u j.castSucc) ⬝ᵥ u i.castSucc = 0)
    (hu : IsUnit (Xm u * (Xm u).transpose).det) :
    ((Xm u * (Xm u).transpose)⁻¹ * (Ym u * (Xm u).transpose)).charpoly = (C c).charpoly := by
  have h1 := part1 n m u c h
  rw [h1, ← Matrix.mul_assoc]
  have := Matrix.charpoly_units_conj' (Matrix.nonsingInvUnit _ hu) (C c).transpose
  rw [Matrix.charpoly_transpose] at this
  exact this

end Aux477343parent

namespace Aux477343c2
open OMA.S_mo_477343_c2 Matrix Polynomial

lemma charpoly_koopman {k : ℕ} (U : Fin (k + 2) → Fin (k + 2) → ℝ) (hU : (Gxx U).det ≠ 0) :
    (koopman U).charpoly = X ^ (k + 1) - ∑ i : Fin (k + 1), C (cvec U i) * X ^ (i : ℕ) := by
  have hX : Aux477343parent.Xm U * (Aux477343parent.Xm U).transpose = Gxx U := by
    ext i j; simp [Aux477343parent.Xm, Matrix.mul_apply, Gxx_apply]
  have hY : Aux477343parent.Ym U * (Aux477343parent.Xm U).transpose = Gyx U := by
    ext i j; simp [Aux477343parent.Xm, Aux477343parent.Ym, Matrix.mul_apply, Gyx_apply]
  have horth : ∀ i : Fin (k + 1), (U (Fin.last (k + 1)) - ∑ j, cvec U j • U j.castSucc) ⬝ᵥ
      U i.castSucc = 0 := by
    intro i
    have h := congrFun (Gxx_cvec U hU) i
    simp only [mulVec, dotProduct, Gxx_apply, bvec] at h
    rw [sub_dotProduct, sum_dotProduct, sub_eq_zero]
    simp only [dotProduct]
    have e1 : ∑ l, U (Fin.last (k + 1)) l * U i.castSucc l =
        ∑ l, U i.castSucc l * U (Fin.last (k + 1)) l :=
      Finset.sum_congr rfl fun l _ => mul_comm _ _
    have e2 : ∑ j, ∑ l, (cvec U j • U j.castSucc) l * U i.castSucc l =
        ∑ j, (∑ l, U i.castSucc l * U j.castSucc l) * cvec U j := by
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro l _
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e1, e2, h]
  have hs := Aux477343parent.similarity k (k + 2) U (cvec U) horth (by rw [hX]; exact isUnit_iff_ne_zero.mpr hU)
  rw [hX, hY] at hs
  rw [koopman, hs]
  exact charpoly_Cm (cvec U)

lemma eigenvalues_eq {k : ℕ} (U : Fin (k + 2) → Fin (k + 2) → ℝ) (hU : (Gxx U).det ≠ 0) :
    eigenvalues U = (X ^ (k + 1) - ∑ i : Fin (k + 1), C ((cvec U i : ℝ) : ℂ) * X ^ (i : ℕ) :
      ℂ[X]).roots := by
  rw [eigenvalues, charpoly_koopman U hU]
  simp [Polynomial.map_sum]

/-- The deterministic core: on `G_xx` invertible and `c_1 ≠ 0`, the number of eigenvalues
outside the annulus `[q⁻¹, q]` satisfies `q ^ #out ≤ (1 + ∑ |c_j|)² / |c_1|`. -/
lemma out_bound {k : ℕ} (U : Fin (k + 2) → Fin (k + 2) → ℝ) (hU : (Gxx U).det ≠ 0)
    (hc : cvec U ⟨0, Nat.succ_pos k⟩ ≠ 0) (q : ℝ) (hq : 1 < q) :
    (eigenvalues U).card = k + 1 ∧
    q ^ ((eigenvalues U).filter (fun z => ¬ (q⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ q))).card ≤
      (1 + ∑ i, |cvec U i|) ^ 2 / |cvec U ⟨0, Nat.succ_pos k⟩| := by
  rw [eigenvalues_eq U hU]
  have h := roots_bound (Nat.succ_pos k) (fun i => ((cvec U i : ℝ) : ℂ))
    (by simpa using hc) q hq
  simpa [Complex.norm_real] using h

end Aux477343c2

namespace Aux477343c2
open OMA.S_mo_477343_c2 Filter Topology MeasureTheory

lemma tendsto_poly_div_pow (p : ℕ) {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ p / r ^ n) atTop (𝓝 0) := by
  have hr0 : r ≠ 0 := by positivity
  have h := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_const_div_const_pow_of_one_lt p hr)
  have h2 := h.const_mul r
  rw [mul_zero] at h2
  refine h2.congr (fun n => ?_)
  push_cast
  rw [pow_succ]
  field_simp

lemma bad_subset (k : ℕ) (ρ ε : ℝ) (hρ1 : ρ < 1) (hρ0 : 0 < ρ) (a : ℝ) (ha : 1 ≤ a)
    (hkey : ((k + 2 : ℕ) : ℝ) ^ 2 * a ^ 6 < (1 - ρ)⁻¹ ^ (ε * ((k + 1 : ℕ) : ℝ))) :
    {U : Fin (k + 2) → Fin (k + 2) → ℝ | ε ≤ |annulusFraction ρ U - 1|} ⊆
      ({U | (Gxx U).det = 0} ∪
      (⋃ j : Fin (k + 1), ({U | a < ∑ l, |U (Fin.last (k + 1)) l|} ∪
        {U | (Gxx U).det ≠ 0 ∧ ∑ l, |U (Fin.last (k + 1)) l| ≤ a ∧ a ^ 2 < |cvec U j|}))) ∪
      ({U | a < ∑ l, |U (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)).castSucc l|} ∪
        {U | (Gxx U).det ≠ 0 ∧ ∑ l, |U (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)).castSucc l| ≤ a ∧
          |cvec U ⟨0, Nat.succ_pos k⟩| < 1 / a ^ 2}) := by
  classical
  intro U hU
  by_contra hnot
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
    not_and, not_lt] at hnot
  obtain ⟨⟨hdet, hj⟩, ⟨h0a, h0b⟩⟩ := hnot
  have hcj : ∀ j, |cvec U j| ≤ a ^ 2 := fun j => (hj j).2 hdet (hj j).1
  have hc0 : 1 / a ^ 2 ≤ |cvec U ⟨0, Nat.succ_pos k⟩| := h0b hdet h0a
  have ha2 : 0 < a ^ 2 := by positivity
  have hc0pos : 0 < |cvec U ⟨0, Nat.succ_pos k⟩| := lt_of_lt_of_le (by positivity) hc0
  have hc0ne : cvec U ⟨0, Nat.succ_pos k⟩ ≠ 0 := abs_pos.mp hc0pos
  have hq1 : 1 < (1 - ρ)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
  obtain ⟨hcard, hout⟩ := out_bound U hdet hc0ne ((1 - ρ)⁻¹) hq1
  simp only [inv_inv] at hout
  have hIO : (eigenvalues U).countP (fun z : ℂ => 1 - ρ ≤ ‖z‖ ∧ ‖z‖ ≤ (1 - ρ)⁻¹) +
      ((eigenvalues U).filter (fun z : ℂ => ¬ (1 - ρ ≤ ‖z‖ ∧ ‖z‖ ≤ (1 - ρ)⁻¹))).card =
      k + 1 := by
    rw [← Multiset.countP_eq_card_filter, ← Multiset.card_eq_countP_add_countP, hcard]
  have hfrac : annulusFraction ρ U =
      ((eigenvalues U).countP (fun z : ℂ => 1 - ρ ≤ ‖z‖ ∧ ‖z‖ ≤ (1 - ρ)⁻¹) : ℝ) /
        ((k + 1 : ℕ) : ℝ) := rfl
  rw [Set.mem_ofPred_eq, hfrac] at hU
  generalize ((eigenvalues U).filter
    (fun z : ℂ => ¬ (1 - ρ ≤ ‖z‖ ∧ ‖z‖ ≤ (1 - ρ)⁻¹))).card = O at hout hIO
  generalize (eigenvalues U).countP (fun z : ℂ => 1 - ρ ≤ ‖z‖ ∧ ‖z‖ ≤ (1 - ρ)⁻¹) = I at hIO hU
  have hsum : ∑ i, |cvec U i| ≤ (k + 1 : ℕ) * a ^ 2 := by
    calc ∑ i, |cvec U i| ≤ ∑ _i : Fin (k + 1), a ^ 2 := Finset.sum_le_sum fun i _ => hcj i
      _ = _ := by simp
  have hinv : 1 / |cvec U ⟨0, Nat.succ_pos k⟩| ≤ a ^ 2 := (one_div_le hc0pos ha2).mpr hc0
  have h1 : 1 + ∑ i, |cvec U i| ≤ (k + 2 : ℕ) * a ^ 2 := by
    have : (1 : ℝ) ≤ a ^ 2 := one_le_pow₀ ha
    push_cast at hsum ⊢; nlinarith
  have hS0 : 0 ≤ 1 + ∑ i, |cvec U i| :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hqO : (1 - ρ)⁻¹ ^ O < (1 - ρ)⁻¹ ^ (ε * ((k + 1 : ℕ) : ℝ)) := by
    have e : (1 + ∑ i, |cvec U i|) ^ 2 / |cvec U ⟨0, Nat.succ_pos k⟩| =
        (1 + ∑ i, |cvec U i|) ^ 2 * (1 / |cvec U ⟨0, Nat.succ_pos k⟩|) := by ring
    have h2 : (1 + ∑ i, |cvec U i|) ^ 2 ≤ (((k + 2 : ℕ) : ℝ) * a ^ 2) ^ 2 :=
      pow_le_pow_left₀ hS0 h1 2
    have h3 : (1 + ∑ i, |cvec U i|) ^ 2 * (1 / |cvec U ⟨0, Nat.succ_pos k⟩|) ≤
        (((k + 2 : ℕ) : ℝ) * a ^ 2) ^ 2 * a ^ 2 :=
      mul_le_mul h2 hinv (by positivity) (by positivity)
    have h4 : (((k + 2 : ℕ) : ℝ) * a ^ 2) ^ 2 * a ^ 2 = ((k + 2 : ℕ) : ℝ) ^ 2 * a ^ 6 := by ring
    rw [e] at hout
    exact lt_of_le_of_lt (hout.trans (h3.trans h4.le)) hkey
  rw [← Real.rpow_natCast, Real.rpow_lt_rpow_left_iff hq1] at hqO
  have hN : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hIr : (I : ℝ) = ((k + 1 : ℕ) : ℝ) - O := by
    rw [← hIO]; push_cast; ring
  have habs : |(I : ℝ) / ((k + 1 : ℕ) : ℝ) - 1| = (O : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    rw [hIr, sub_div, div_self hN.ne', sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
  rw [habs, le_div_iff₀ hN] at hU
  linarith

end Aux477343c2

namespace Aux477343c2
open OMA.S_mo_477343_c2 Filter Topology MeasureTheory

lemma bad_measure (k : ℕ) (ρ ε : ℝ) (hρ1 : ρ < 1) (hρ0 : 0 < ρ) (a : ℝ) (ha : 1 ≤ a)
    (hkey : ((k + 2 : ℕ) : ℝ) ^ 2 * a ^ 6 < (1 - ρ)⁻¹ ^ (ε * ((k + 1 : ℕ) : ℝ))) :
    gaussianMatrix (k + 1) {U | ε ≤ |annulusFraction ρ U - 1|} ≤
      ENNReal.ofReal (((k + 2 : ℕ) : ℝ) ^ 4 / a ^ 2 + ((k + 2 : ℕ) : ℝ) ^ 2 / a) := by
  have ha0 : 0 < a := by linarith
  set m : ℝ := ((k + 2 : ℕ) : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  have hT1 := row_l1_tail (m := k + 2) (Fin.last (k + 1)) a ha0
  have hT0 := row_l1_tail (m := k + 2) (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)).castSucc a ha0
  have hE2 := E2 (k + 1) (Nat.succ_pos k) a (1 / a ^ 2)
  rw [gm_eq] at hE2 ⊢
  refine (measure_mono (bad_subset k ρ ε hρ1 hρ0 a ha hkey)).trans ?_
  refine (measure_union_le _ _).trans ?_
  refine (add_le_add (measure_union_le _ _) (measure_union_le _ _)).trans ?_
  have hdet := det_Gxx_null (k + 1)
  rw [gm_eq] at hdet
  rw [hdet, zero_add]
  have hU : GM (k + 2) (⋃ j : Fin (k + 1), ({U | a < ∑ l, |U (Fin.last (k + 1)) l|} ∪
        {U | (Gxx U).det ≠ 0 ∧ ∑ l, |U (Fin.last (k + 1)) l| ≤ a ∧ a ^ 2 < |cvec U j|})) ≤
      ∑ _j : Fin (k + 1), (ENNReal.ofReal (m * (m / a) ^ 2) + ENNReal.ofReal (m * (a / a ^ 2))) := by
    refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (measure_union_le _ _).trans (add_le_add hT1 ?_)
    have := E1 (k + 1) j a (a ^ 2) ha0 (by positivity)
    rw [gm_eq] at this
    exact this
  refine (add_le_add hU (add_le_add hT0 hE2)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [← hm]
  have hmk : ((k + 1 : ℕ) : ℝ) = m - 1 := by rw [hm]; push_cast; ring
  rw [hmk]
  field_simp
  ring

end Aux477343c2

open OMA.S_mo_477343_c2 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_477343_c2.main := by
  refine ⟨Aux477343c2.det_Gxx_null, ?_⟩
  intro ρ hρ0 hρ1 ε hε
  have hq1 : 1 < (1 - ρ)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
  set q : ℝ := (1 - ρ)⁻¹ with hq
  set γ : ℝ := q ^ (ε / 8) with hγ
  have hγ1 : 1 < γ := Real.one_lt_rpow hq1 (by positivity)
  set δ : ℝ := q ^ (ε / 4) with hδ
  have hδ1 : 1 < δ := Real.one_lt_rpow hq1 (by positivity)
  have hev : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) ^ 2 / δ ^ n < 1 :=
    (Aux477343c2.tendsto_poly_div_pow 2 hδ1).eventually (gt_mem_nhds one_pos)
  have hγ2 : 1 < γ ^ 2 := one_lt_pow₀ hγ1 two_ne_zero
  have hF : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 4 / (γ ^ 2) ^ n + ((n : ℝ) + 1) ^ 2 / γ ^ n)
      atTop (𝓝 0) := by
    simpa using (Aux477343c2.tendsto_poly_div_pow 4 hγ2).add (Aux477343c2.tendsto_poly_div_pow 2 hγ1)
  have hF' : Tendsto (fun n : ℕ => ENNReal.ofReal
      (((n : ℝ) + 1) ^ 4 / (γ ^ 2) ^ n + ((n : ℝ) + 1) ^ 2 / γ ^ n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hF
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hF'
    (Eventually.of_forall fun n => by simp) ?_
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have ha : 1 ≤ γ ^ (k + 1) := one_le_pow₀ hγ1.le
  have hkey : ((k + 2 : ℕ) : ℝ) ^ 2 * (γ ^ (k + 1)) ^ 6 <
      (1 - ρ)⁻¹ ^ (ε * ((k + 1 : ℕ) : ℝ)) := by
    have hδpos : 0 < δ ^ (k + 1) := by positivity
    have h1 : ((k + 2 : ℕ) : ℝ) ^ 2 < δ ^ (k + 1) := by
      rw [div_lt_one hδpos] at hn; push_cast at hn ⊢; linarith
    have h2 : δ ^ (k + 1) * (γ ^ (k + 1)) ^ 6 = (1 - ρ)⁻¹ ^ (ε * ((k + 1 : ℕ) : ℝ)) := by
      rw [← hq, hδ, hγ, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith),
        ← Real.rpow_add (by linarith)]
      congr 1; push_cast; ring
    rw [← h2]
    exact mul_lt_mul_of_pos_right h1 (by positivity)
  refine (Aux477343c2.bad_measure k ρ ε hρ1 hρ0 (γ ^ (k + 1)) ha hkey).trans (le_of_eq ?_)
  congr 1
  push_cast
  rw [← pow_mul, ← pow_mul]
  ring_nf
