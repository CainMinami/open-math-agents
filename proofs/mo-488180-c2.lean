import OMAStatements.S_mo_488180_c2
import Mathlib

namespace OMA.S_mo_488180_c2

open Filter Topology

section
variable {𝕜 X : Type} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

lemma af_comm (T : X →L[𝕜] X) (a : 𝕜) : ∀ (l : List 𝕜) (y : X),
    applyFactors T l (T y - a • y) = T (applyFactors T l y) - a • applyFactors T l y
  | [], y => rfl
  | b :: l, y => by
    simp only [applyFactors]
    rw [af_comm T a l y]
    simp only [map_sub, map_smul]
    module

lemma eig_of (T : X →L[𝕜] X) {w : 𝕜} {v : X} (hv : v ≠ 0) (h : T v = w • v) :
    Module.End.HasEigenvalue T.toLinearMap w :=
  Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using h), hv⟩)

lemma gap_vec {T : X →L[𝕜] X} {z : 𝕜} {r : ℝ} (hG : Gap T z r) {w : 𝕜} (hw : ‖w - z‖ < r)
    {v : X} (hv : T v = w • v) : v = 0 := by
  obtain ⟨h0, h1⟩ := hG w hw
  by_cases hw0 : w = 0
  · subst hw0
    apply h0 rfl
    simp [hv]
  · have hres := h1 hw0
    rw [spectrum.mem_resolventSet_iff] at hres
    obtain ⟨U, hU⟩ := hres
    have hz : (algebraMap 𝕜 (X →L[𝕜] X) w - T) v = 0 := by
      simp [Algebra.algebraMap_eq_smul_one, hv]
    have key : ((↑U⁻¹ : X →L[𝕜] X) * (↑U : X →L[𝕜] X)) v = v := by
      rw [Units.inv_mul]; rfl
    have key' : (↑U⁻¹ : X →L[𝕜] X) ((↑U : X →L[𝕜] X) v) = v := key
    rw [hU, hz, map_zero] at key'
    exact key'.symm

lemma not_approx_of_gap (A : ℕ → X →L[𝕜] X) (z : 𝕜) (r : ℝ) (hr : 0 < r)
    (h : ∃ᶠ n in atTop, Gap (A n) z r) : ¬ Approximated A z := by
  intro hA
  obtain ⟨n, hG, w, hw, hwz⟩ := (h.and_eventually (hA r hr)).exists
  obtain ⟨v, hv⟩ := hw.exists_hasEigenvector
  exact (Module.End.hasEigenvector_iff.mp hv).2 (gap_vec hG hwz hv.apply_eq_smul)

lemma gap_of_not_approx [CompleteSpace X] (A : ℕ → X →L[𝕜] X) (z : 𝕜)
    (hA : ∀ n, IsCompactOperator (A n)) (h : ¬ Approximated A z) :
    ∃ r > 0, ∃ᶠ n in atTop, Gap (A n) z r := by
  simp only [Approximated, not_forall, Filter.not_eventually, not_exists, not_and, not_lt] at h
  obtain ⟨ε, hε, hfr⟩ := h
  refine ⟨ε, hε, hfr.mono fun n hn => ?_⟩
  intro w hw
  refine ⟨fun hw0 => ?_, fun hw0 => ?_⟩
  · subst hw0
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    exact absurd (hn 0 (eig_of _ hv0 (by simp [hv]))) (not_le.mpr hw)
  · rcases (hA n).hasEigenvalue_or_mem_resolventSet hw0 with he | hr
    · exact absurd (hn w he) (not_le.mpr hw)
    · exact hr

lemma adj_eq (A : ℕ → X →L[𝕜] X) (x : X) (z : 𝕜)
    (h : Tendsto (fun n => ‖A n x - z • x‖) atTop (𝓝 0)) :
    ∀ p ∈ AdjointLimits A, p.2 x = z * p.1 x := by
  rintro p ⟨f, hf, hp⟩
  set φ : WeakDual 𝕜 X × WeakDual 𝕜 X → 𝕜 := fun q => q.2 x - z * q.1 x with hφ_def
  have hφ : Continuous φ :=
    ((WeakDual.eval_continuous x).comp continuous_snd).sub
      (continuous_const.mul ((WeakDual.eval_continuous x).comp continuous_fst))
  have h1 : Tendsto (φ ∘ fun n => ((f n).toWeakDual, StrongDual.toWeakDual ((f n).comp (A n))))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) h
    have : (φ ∘ fun n => ((f n).toWeakDual, StrongDual.toWeakDual ((f n).comp (A n)))) n
        = f n (A n x - z • x) := by
      simp [hφ_def, map_sub, map_smul, smul_eq_mul]
    rw [this]
    exact ((f n).le_opNorm _).trans (by nlinarith [hf n, norm_nonneg (A n x - z • x)])
  have h2 := hp.continuousAt_comp hφ.continuousAt
  have h3 : φ p = 0 := eq_of_nhds_neBot (ClusterPt.mono h2 h1)
  exact sub_eq_zero.mp h3

lemma exists_adj (A : ℕ → X →L[𝕜] X) (M : ℝ) (hM : ∀ n, ‖A n‖ ≤ M) (x : X) (z : 𝕜)
    (h : ¬ Tendsto (fun n => ‖A n x - z • x‖) atTop (𝓝 0)) :
    ∃ p ∈ AdjointLimits A, p.2 x ≠ z * p.1 x := by
  have hc : ∃ c > 0, ∃ᶠ n in atTop, c ≤ ‖A n x - z • x‖ := by
    by_contra hc
    push Not at hc
    apply h
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hc ε hε] with n hn
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hn
  obtain ⟨c, hc0, hfr⟩ := hc
  choose f hf1 hf2 using fun n => exists_dual_vector'' 𝕜 (A n x - z • x)
  set u : ℕ → WeakDual 𝕜 X × WeakDual 𝕜 X :=
    fun n => ((f n).toWeakDual, StrongDual.toWeakDual ((f n).comp (A n))) with hu_def
  set φ : WeakDual 𝕜 X × WeakDual 𝕜 X → 𝕜 := fun q => q.2 x - z * q.1 x with hφ_def
  have hφ : Continuous φ :=
    ((WeakDual.eval_continuous x).comp continuous_snd).sub
      (continuous_const.mul ((WeakDual.eval_continuous x).comp continuous_fst))
  set K := ((WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1) ×ˢ
    (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) M)) ∩ {q | c ≤ ‖φ q‖}
    with hK_def
  have hK : IsCompact K :=
    ((WeakDual.isCompact_closedBall 0 1).prod (WeakDual.isCompact_closedBall 0 M)).inter_right
      (isClosed_le continuous_const (continuous_norm.comp hφ))
  set F := atTop ⊓ 𝓟 {n | c ≤ ‖A n x - z • x‖} with hF_def
  have : NeBot F := frequently_iff_neBot.mp hfr
  have hle : map u F ≤ 𝓟 K := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    refine Filter.mem_of_superset (mem_inf_of_right (mem_principal_self _)) ?_
    intro n hn
    simp only [Set.mem_setOf_eq] at hn
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [hu_def, hf1 n]
    · rw [Set.mem_preimage, mem_closedBall_zero_iff]
      show ‖(f n).comp (A n)‖ ≤ M
      calc ‖(f n).comp (A n)‖ ≤ ‖f n‖ * ‖A n‖ := (f n).opNorm_comp_le (A n)
        _ ≤ 1 * M := mul_le_mul (hf1 n) (hM n) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    · have : ((f n).comp (A n)) x - z * f n x = f n (A n x - z • x) := by
        simp [map_sub, map_smul, smul_eq_mul]
      show c ≤ ‖((f n).comp (A n)) x - z * f n x‖
      rw [this, hf2 n, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
      exact hn
  obtain ⟨p, hpK, hp⟩ := hK hle
  refine ⟨p, ⟨f, hf1, ClusterPt.mono hp (Filter.map_mono inf_le_left)⟩, ?_⟩
  intro heq
  have : φ p = 0 := sub_eq_zero.mpr heq
  have h2 := hpK.2
  simp only [Set.mem_setOf_eq, this, norm_zero] at h2
  linarith

lemma quant (z : 𝕜) (r M : ℝ) (hr : 0 < r) (hM : 0 ≤ M) : ∀ k : ℕ, ∃ K : ℝ, 0 ≤ K ∧
    ∀ T : X →L[𝕜] X, ‖T‖ ≤ M → Gap T z r → ∀ l : List 𝕜, l.length ≤ k → ∀ x : X,
      applyFactors T l x = 0 → ‖x‖ ≤ K * ‖T x - z • x‖ := by
  intro k
  induction k with
  | zero =>
    refine ⟨0, le_rfl, fun T _ _ l hl x hx => ?_⟩
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp only [applyFactors] at hx
    simp [hx]
  | succ k ih =>
    obtain ⟨K, hK0, hK⟩ := ih
    refine ⟨K * (1 + (M + ‖z‖) / r) + 1 / r, by positivity, fun T hT hG l hl x hx => ?_⟩
    have hKle : K ≤ K * (1 + (M + ‖z‖) / r) + 1 / r := by
      have : 0 ≤ K * ((M + ‖z‖) / r) := by positivity
      have : 0 ≤ 1 / r := by positivity
      nlinarith
    have he0 : 0 ≤ ‖T x - z • x‖ := norm_nonneg _
    cases l with
    | nil =>
      simp only [applyFactors] at hx
      subst hx
      simp
    | cons a l =>
      simp only [List.length_cons] at hl
      simp only [applyFactors] at hx
      by_cases h0 : applyFactors T l x = 0
      · exact (hK T hT hG l (by omega) x h0).trans (mul_le_mul_of_nonneg_right hKle he0)
      · have hv : T (applyFactors T l x) = a • applyFactors T l x := sub_eq_zero.mp hx
        have hq : r ≤ ‖a - z‖ := by
          by_contra hlt
          push Not at hlt
          exact h0 (gap_vec hG hlt hv)
        set e := T x - z • x with he_def
        set u := T x - a • x with hu_def
        have hu0 : applyFactors T l u = 0 := by rw [hu_def, af_comm]; exact hx
        have hIH := hK T hT hG l (by omega) u hu0
        have hTu : T u - z • u = T e - a • e := by
          simp only [hu_def, he_def, map_sub, map_smul]; module
        have hTu' : ‖T u - z • u‖ ≤ (M + ‖a‖) * ‖e‖ := by
          rw [hTu]
          calc ‖T e - a • e‖ ≤ ‖T e‖ + ‖a • e‖ := norm_sub_le _ _
            _ ≤ M * ‖e‖ + ‖a‖ * ‖e‖ := by
                rw [norm_smul]
                gcongr
                exact (T.le_opNorm e).trans (mul_le_mul_of_nonneg_right hT he0)
            _ = (M + ‖a‖) * ‖e‖ := by ring
        have hx' : (z - a) • x = u - e := by simp only [hu_def, he_def, sub_smul]; abel
        have hxn : ‖a - z‖ * ‖x‖ ≤ ‖u‖ + ‖e‖ := by
          rw [norm_sub_rev, ← norm_smul, hx']; exact norm_sub_le _ _
        have ha : ‖a‖ ≤ ‖a - z‖ + ‖z‖ := by
          calc ‖a‖ = ‖(a - z) + z‖ := by rw [sub_add_cancel]
            _ ≤ _ := norm_add_le _ _
        have hq0 : 0 < ‖a - z‖ := lt_of_lt_of_le hr hq
        have h1 : M + ‖z‖ ≤ ‖a - z‖ * ((M + ‖z‖) / r) := by
          rw [mul_div_assoc', le_div_iff₀ hr]; nlinarith [norm_nonneg z]
        have h2 : 1 ≤ ‖a - z‖ * (1 / r) := by
          rw [mul_one_div, le_div_iff₀ hr]; linarith
        generalize (M + ‖z‖) / r = β at h1 ⊢
        generalize 1 / r = γ at h2 ⊢
        have key : ‖a - z‖ * ‖x‖ ≤ ‖a - z‖ * ((K * (1 + β) + γ) * ‖e‖) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 he0) (sub_nonneg.2 h1),
            mul_nonneg he0 (sub_nonneg.2 h2), mul_nonneg (mul_nonneg hK0 he0) (sub_nonneg.2 ha),
            mul_le_mul_of_nonneg_left hTu' hK0]
        exact le_of_mul_le_mul_left key hq0

end

noncomputable def tt (n : ℕ) : ℝ := ((n % 2 : ℕ) : ℝ)
noncomputable def ee (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

noncomputable def Aex (n : ℕ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ - (1 + tt n) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ee n • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)

noncomputable def Bex (n : ℕ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ee n • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 + tt n) • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma Aex_apply (n : ℕ) (p : ℝ × ℝ) : Aex n p = (p.1 - (1 + tt n) * p.2, ee n * p.1 + p.2) := by
  simp [Aex]

lemma Bex_apply (n : ℕ) (p : ℝ × ℝ) : Bex n p = (p.1, ee n * p.1 + (1 + tt n) * p.2) := by
  simp [Bex]

lemma tt_nonneg (n : ℕ) : 0 ≤ tt n := by unfold tt; positivity
lemma tt_le (n : ℕ) : tt n ≤ 1 := by
  unfold tt
  have : n % 2 ≤ 1 := by omega
  exact_mod_cast this
lemma ee_pos (n : ℕ) : 0 < ee n := by unfold ee; positivity
lemma ee_le (n : ℕ) : ee n ≤ 1 := by
  unfold ee
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := by positivity
  linarith

lemma tt_not_tendsto (v : ℝ) : ¬ Tendsto tt atTop (𝓝 v) := by
  intro h
  have h0 : Tendsto (fun n : ℕ => tt (2 * n)) atTop (𝓝 v) :=
    h.comp (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id)
  have h1 : Tendsto (fun n : ℕ => tt (2 * n + 1)) atTop (𝓝 v) :=
    h.comp (tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id)
  have e0 : ∀ n : ℕ, tt (2 * n) = 0 := by
    intro n; have : (2 * n) % 2 = 0 := by omega
    simp [tt, this]
  have e1 : ∀ n : ℕ, tt (2 * n + 1) = 1 := by
    intro n; have : (2 * n + 1) % 2 = 1 := by omega
    simp [tt, this]
  simp only [e0] at h0
  simp only [e1] at h1
  have a0 := tendsto_nhds_unique h0 tendsto_const_nhds
  have a1 := tendsto_nhds_unique h1 tendsto_const_nhds
  rw [a0] at a1
  norm_num at a1

lemma resA (n : ℕ) : ‖Aex n (1, 0) - (1, 0)‖ = ee n := by
  rw [Aex_apply]
  simp [Prod.norm_def, abs_of_pos (ee_pos n), (ee_pos n).le]

lemma resB (n : ℕ) : ‖Bex n (1, 0) - (1, 0)‖ = ee n := by
  rw [Bex_apply]
  simp [Prod.norm_def, abs_of_pos (ee_pos n), (ee_pos n).le]

lemma normA (n : ℕ) : ‖Aex n‖ ≤ 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun p => ?_)
  rw [Aex_apply, norm_prod_le_iff]
  have h1 : |p.1| ≤ ‖p‖ := by have := norm_fst_le p; rwa [Real.norm_eq_abs] at this
  have h2 : |p.2| ≤ ‖p‖ := by have := norm_snd_le p; rwa [Real.norm_eq_abs] at this
  have := abs_le.mp h1
  have := abs_le.mp h2
  have t0 := tt_nonneg n
  have t1 := tt_le n
  have e0 := (ee_pos n).le
  have e1 := ee_le n
  have hp : 0 ≤ ‖p‖ := norm_nonneg p
  simp only [Real.norm_eq_abs]
  constructor
  · rw [abs_le]; constructor <;>
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + tt n) (by linarith : 0 ≤ ‖p‖ - p.2),
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 + tt n) (by linarith : 0 ≤ ‖p‖ + p.2),
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 - tt n) hp]
  · rw [abs_le]; constructor <;>
      nlinarith [mul_nonneg e0 (by linarith : 0 ≤ ‖p‖ - p.1),
        mul_nonneg e0 (by linarith : 0 ≤ ‖p‖ + p.1),
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 - ee n) hp]

lemma normB (n : ℕ) : ‖Bex n‖ ≤ 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun p => ?_)
  rw [Bex_apply, norm_prod_le_iff]
  have h1 : |p.1| ≤ ‖p‖ := by have := norm_fst_le p; rwa [Real.norm_eq_abs] at this
  have h2 : |p.2| ≤ ‖p‖ := by have := norm_snd_le p; rwa [Real.norm_eq_abs] at this
  have := abs_le.mp h1
  have := abs_le.mp h2
  have t0 := tt_nonneg n
  have t1 := tt_le n
  have e0 := (ee_pos n).le
  have e1 := ee_le n
  have hp : 0 ≤ ‖p‖ := norm_nonneg p
  simp only [Real.norm_eq_abs]
  constructor
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;>
      nlinarith [mul_nonneg e0 (by linarith : 0 ≤ ‖p‖ - p.1),
        mul_nonneg e0 (by linarith : 0 ≤ ‖p‖ + p.1),
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 - ee n) hp,
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 + tt n) (by linarith : 0 ≤ ‖p‖ - p.2),
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 + tt n) (by linarith : 0 ≤ ‖p‖ + p.2),
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 - tt n) hp]

lemma noeigA (n : ℕ) (w : ℝ) : ¬ Module.End.HasEigenvalue (Aex n).toLinearMap w := by
  intro h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hne := (Module.End.hasEigenvector_iff.mp hv).2
  have h1 : Aex n v = w • v := hv.apply_eq_smul
  rw [Aex_apply, Prod.ext_iff] at h1
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1
  obtain ⟨E1, E2⟩ := h1
  have hpos : 0 < (w - 1) ^ 2 + (1 + tt n) * ee n := by
    have := tt_nonneg n; have := ee_pos n; positivity
  have ha : v.1 * ((w - 1) ^ 2 + (1 + tt n) * ee n) = 0 := by
    linear_combination (-(w - 1)) * E1 + (1 + tt n) * E2
  have hv1 : v.1 = 0 := by
    rcases mul_eq_zero.mp ha with h | h
    · exact h
    · linarith
  have hv2 : v.2 = 0 := by
    rw [hv1] at E1
    have : (1 + tt n) * v.2 = 0 := by linarith
    have ht : 1 + tt n ≠ 0 := by have := tt_nonneg n; positivity
    exact (mul_eq_zero.mp this).resolve_left ht
  exact hne (Prod.ext hv1 hv2)

lemma eigB (n : ℕ) : Module.End.HasEigenvalue (Bex n).toLinearMap 1 := by
  refine eig_of (Bex n) (v := (-tt n, ee n)) ?_ ?_
  · intro h
    have := congrArg Prod.snd h
    simp at this
    exact (ee_pos n).ne' this
  · rw [Bex_apply]
    ext <;> simp <;> ring

theorem main_proof :
    (∀ (𝕜 X : Type) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      (A : ℕ → X →L[𝕜] X) (z : 𝕜),
      (∀ n, IsCompactOperator (A n)) → (∃ M : ℝ, ∀ n, ‖A n‖ ≤ M) →
      (((∀ x : X, x ≠ 0 →
        Tendsto (fun n => ‖A n x - z • x‖) atTop (𝓝 0) → Approximated A z) ↔
        DualCriterion A z) ∧ (UniformlySplit A → DualCriterion A z))) ∧
    (∃ (A B : ℕ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (x : ℝ × ℝ), x ≠ 0 ∧
      (∀ T ∈ ({A, B} : Set (ℕ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))),
        (∀ n, IsCompactOperator (T n)) ∧ (∃ M : ℝ, ∀ n, ‖T n‖ ≤ M) ∧
        (∃ y, ¬ ∃ v, Tendsto (fun n => T n y) atTop (𝓝 v)) ∧
        (∀ n, 0 < ‖T n x - x‖) ∧ Tendsto (fun n => ‖T n x - x‖) atTop (𝓝 0)) ∧
      (∀ n, ‖A n x - x‖ = ‖B n x - x‖) ∧
      (∀ n w, ¬ Module.End.HasEigenvalue (A n).toLinearMap w) ∧ Approximated B 1) := by
  refine ⟨?_, ?_⟩
  · intro 𝕜 X _ _ _ _ A z hA hMb
    obtain ⟨M, hM⟩ := hMb
    have hiff : (∀ x : X, x ≠ 0 → Tendsto (fun n => ‖A n x - z • x‖) atTop (𝓝 0) →
        Approximated A z) ↔ DualCriterion A z := by
      constructor
      · intro H r hr hfreq x hx
        by_contra hne
        push Not at hne
        have hT : Tendsto (fun n => ‖A n x - z • x‖) atTop (𝓝 0) := by
          by_contra hT
          obtain ⟨p, hp, hp'⟩ := exists_adj A M hM x z hT
          exact hp' (hne p hp)
        exact not_approx_of_gap A z r hr hfreq (H x hx hT)
      · intro H x hx hT
        by_contra hna
        obtain ⟨r, hr, hfreq⟩ := gap_of_not_approx A z hA hna
        obtain ⟨p, hp, hp'⟩ := H r hr hfreq x hx
        exact hp' (adj_eq A x z hT p hp)
    refine ⟨hiff, fun hS => hiff.mp ?_⟩
    intro x hx hT
    by_contra hna
    obtain ⟨r, hr, hfreq⟩ := gap_of_not_approx A z hA hna
    obtain ⟨D, hD⟩ := hS
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    obtain ⟨K, hK0, hK⟩ := quant (X := X) z r M hr hM0 D
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hev : ∀ᶠ n in atTop, ‖A n x - z • x‖ < ‖x‖ / (K + 1) :=
      (tendsto_order.1 hT).2 _ (by positivity)
    obtain ⟨n, ⟨hG, l, hl, hl0⟩, hsmall⟩ := ((hfreq.and_eventually hD).and_eventually hev).exists
    have h1 := hK (A n) (hM n) hG l hl x (hl0 x)
    have h2 : K * ‖A n x - z • x‖ ≤ K * (‖x‖ / (K + 1)) :=
      mul_le_mul_of_nonneg_left hsmall.le hK0
    have h3 : K * (‖x‖ / (K + 1)) < ‖x‖ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  · refine ⟨Aex, Bex, (1, 0), by simp, ?_, fun n => by rw [resA, resB], noeigA, ?_⟩
    · intro T hT
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
      rcases hT with rfl | rfl
      · refine ⟨fun n => isCompactOperator_of_locallyCompactSpace_dom _, ⟨3, normA⟩,
          ⟨(0, 1), ?_⟩, fun n => by rw [resA]; exact ee_pos n, ?_⟩
        · rintro ⟨v, hv⟩
          have h := (continuous_fst.tendsto v).comp hv
          apply tt_not_tendsto (-v.1 - 1)
          refine (h.neg.sub_const 1).congr (fun n => ?_)
          simp [Aex_apply]
        · simp only [resA]; exact tendsto_one_div_add_atTop_nhds_zero_nat
      · refine ⟨fun n => isCompactOperator_of_locallyCompactSpace_dom _, ⟨3, normB⟩,
          ⟨(0, 1), ?_⟩, fun n => by rw [resB]; exact ee_pos n, ?_⟩
        · rintro ⟨v, hv⟩
          have h := (continuous_snd.tendsto v).comp hv
          apply tt_not_tendsto (v.2 - 1)
          refine (h.sub_const 1).congr (fun n => ?_)
          simp [Bex_apply]
        · simp only [resB]; exact tendsto_one_div_add_atTop_nhds_zero_nat
    · intro ε hε
      exact Filter.Eventually.of_forall fun n => ⟨1, eigB n, by simpa using hε⟩

end OMA.S_mo_488180_c2

theorem OMA.solution : type_of% @OMA.S_mo_488180_c2.main := by
  exact OMA.S_mo_488180_c2.main_proof
