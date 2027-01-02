import OMAStatements.S_mo_451397_c2
import Mathlib

namespace P451397
open OMA.S_mo_451397_c2 MeasureTheory Filter Topology Real

/-! ### One variable -/

lemma sin_int {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (a b : ℝ) :
    IntervalIntegrable (fun x => |sin x| ^ (-α)) volume a b := by
  have hper : Function.Periodic (fun x => |sin x| ^ (-α)) π := fun x => by
    simp only [sin_add_pi, abs_neg]
  have hmeas : AEStronglyMeasurable (fun x => |sin x| ^ (-α)) volume :=
    ((continuous_abs.comp continuous_sin).measurable.pow_const _).aestronglyMeasurable
  have half : IntervalIntegrable (fun x => |sin x| ^ (-α)) volume 0 (π / 2) := by
    have h2 : IntervalIntegrable (fun x : ℝ => (2 / π) ^ (-α) * x ^ (-α)) volume 0 (π / 2) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    refine h2.mono_fun hmeas.restrict ?_
    refine (ae_restrict_mem measurableSet_uIoc).mono fun x hx => ?_
    rw [Set.uIoc_of_le (by positivity)] at hx
    have h3 := mul_abs_le_abs_sin (x := x) (by rw [abs_of_pos hx.1]; exact hx.2)
    rw [abs_of_pos hx.1] at h3
    have h4 : 0 < 2 / π * x := mul_pos (by positivity) hx.1
    change ‖|sin x| ^ (-α)‖ ≤ ‖(2 / π) ^ (-α) * x ^ (-α)‖
    rw [← mul_rpow (by positivity) hx.1.le, norm_of_nonneg (by positivity), norm_of_nonneg (by positivity)]
    exact rpow_le_rpow_of_nonpos h4 h3 (by linarith)
  have other : IntervalIntegrable (fun x => |sin x| ^ (-α)) volume (-(π / 2)) 0 := by
    have := (IntervalIntegrable.iff_comp_neg (f := fun x => |sin x| ^ (-α))).1 half
    simpa using this.symm
  refine hper.intervalIntegrable pi_ne_zero (t := -(π / 2)) ?_ a b
  have e : -(π / 2) + π = π / 2 := by ring
  rw [e]
  exact other.trans half

/-- `h` has the modulus of `sin (k (x - c))`, with `c ∈ [0, π]` -/
def Shape (h : ℝ → ℝ) : Prop := ∃ (k : ℕ) (c : ℝ), 1 ≤ k ∧ c ∈ Set.Icc 0 π ∧ ∀ x, |h x| = |sin (k * (x - c))|

lemma shape_int {h : ℝ → ℝ} (hs : Shape h) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    IntegrableOn (fun x => |h x| ^ (-α)) (Set.Ioo 0 π) := by
  obtain ⟨k, c, hk, hc, he⟩ := hs
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo, ← intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le]
  simp_rw [he]
  have h2 := ((sin_int h0 h1 (k * (0 - c)) (k * (π - c))).comp_mul_left (c := k)).comp_sub_right c
  rw [mul_div_cancel_left₀ _ hk', mul_div_cancel_left₀ _ hk', sub_add_cancel, sub_add_cancel] at h2
  exact h2

lemma shape_nonint {h : ℝ → ℝ} (hs : Shape h) {α : ℝ} (h1 : 1 ≤ α) :
    ¬ IntegrableOn (fun x => |h x| ^ (-α)) (Set.Ioo 0 π) := by
  obtain ⟨k, c, hk, hc, he⟩ := hs
  have hk' : (0 : ℝ) < k := by positivity
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo, ← intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le]
  simp_rw [he]
  refine not_intervalIntegrable_of_sub_inv_isBigO_punctured (c := c) ?_ pi_pos.ne (by rwa [Set.uIcc_of_le pi_pos.le])
  refine Asymptotics.IsBigO.of_bound k ?_
  have hnear : ∀ᶠ x in 𝓝[≠] c, |x - c| < π / k := by
    refine nhdsWithin_le_nhds ?_
    have : Set.Ioo (c - π / k) (c + π / k) ∈ 𝓝 c :=
      Ioo_mem_nhds (by linarith [div_pos pi_pos hk']) (by linarith [div_pos pi_pos hk'])
    filter_upwards [this] with x hx
    rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
  filter_upwards [hnear, self_mem_nhdsWithin] with x hx hne
  have hne' : x - c ≠ 0 := sub_ne_zero.2 hne
  have hlt : |(k : ℝ) * (x - c)| < π := by
    rw [abs_mul, abs_of_pos hk']
    rw [lt_div_iff₀ hk'] at hx; linarith
  have hsin : sin (k * (x - c)) ≠ 0 := by
    intro hz
    rw [abs_lt] at hlt
    exact mul_ne_zero hk'.ne' hne' ((sin_eq_zero_iff_of_lt_of_lt hlt.1 hlt.2).1 hz)
  have hp : 0 < |sin (k * (x - c))| := abs_pos.2 hsin
  have hle : |sin (k * (x - c))| ≤ k * |x - c| := by
    refine (abs_sin_le_abs).trans ?_
    rw [abs_mul, abs_of_pos hk']
  rw [norm_of_nonneg (rpow_nonneg (abs_nonneg _) _), norm_inv, norm_eq_abs]
  have h2 : |sin (k * (x - c))|⁻¹ ≤ |sin (k * (x - c))| ^ (-α) := by
    rw [← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_ge hp (abs_sin_le_one _) (by linarith)
  have h3 : |x - c|⁻¹ ≤ k * |sin (k * (x - c))|⁻¹ := by
    have hq : 0 < |x - c| := abs_pos.2 hne'
    rw [inv_eq_one_div, div_le_iff₀ hq, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hp, one_mul]
    exact hle
  exact h3.trans (mul_le_mul_of_nonneg_left h2 hk'.le)

lemma shape_ae {h : ℝ → ℝ} (hs : Shape h) : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 π)), h x ≠ 0 := by
  obtain ⟨k, c, hk, hc, he⟩ := hs
  have hk' : (k : ℝ) ≠ 0 := by positivity
  apply ae_restrict_of_ae
  have hcount : {x : ℝ | h x = 0}.Countable := by
    refine (Set.countable_range (fun m : ℤ => (m * π) / k + c)).mono ?_
    intro x hx
    have h1 := he x
    rw [show h x = 0 from hx, abs_zero, eq_comm, abs_eq_zero, sin_eq_zero_iff] at h1
    obtain ⟨m, hm⟩ := h1
    refine ⟨m, ?_⟩
    simp only
    rw [hm]; field_simp; ring
  filter_upwards [hcount.ae_notMem volume] with x hx
  exact hx

/-! ### The cube -/

noncomputable abbrev ν : Measure ℝ := volume.restrict (Set.Ioo 0 π)

lemma cube_measure (n : ℕ) : (volume : Measure (Fin n → ℝ)).restrict (cube n) = Measure.pi fun _ => ν := by
  rw [volume_pi, cube, Measure.restrict_pi_pi]

/-- each factor is either of the shape above or constantly `1` -/
def Good (h : ℝ → ℝ) : Prop := Shape h ∨ ∀ x, h x = 1

lemma good_int {h : ℝ → ℝ} (hg : Good h) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Integrable (fun x => |h x| ^ (-α)) ν := by
  rcases hg with hs | h2
  · exact shape_int hs h0 h1
  · simp only [h2, abs_one, one_rpow]
    exact integrable_const _

lemma good_ae {h : ℝ → ℝ} (hg : Good h) : ∀ᵐ x ∂ν, h x ≠ 0 := by
  rcases hg with hs | h2
  · exact shape_ae hs
  · exact Eventually.of_forall fun x => by rw [h2]; exact one_ne_zero

lemma abs_prod_rpow {n : ℕ} (h : Fin n → ℝ → ℝ) (α : ℝ) (x : Fin n → ℝ) :
    |∏ i, h i (x i)| ^ (-α) = ∏ i, |h i (x i)| ^ (-α) := by
  rw [Finset.abs_prod, finsetProd_rpow _ _ fun i _ => abs_nonneg _]

lemma threshold {m : ℕ} (h : Fin (m + 1) → ℝ → ℝ) (hg : ∀ i, Good (h i)) (i : Fin (m + 1)) (hi : Shape (h i))
    {α : ℝ} (h0 : 0 < α) :
    IntegrableOn (fun x : Fin (m + 1) → ℝ => |∏ i, h i (x i)| ^ (-α)) (cube (m + 1)) ↔ α < 1 := by
  simp_rw [abs_prod_rpow]
  rw [IntegrableOn, cube_measure]
  constructor
  · intro hint
    by_contra hα
    refine shape_nonint hi (not_lt.1 hα) ?_
    have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) i).symm
    have h2 := mp.integrable_comp_of_integrable hint
    have h3 := h2.prod_left_ae
    have h4 : ∀ᵐ y ∂(Measure.pi fun _ : Fin m => ν), ∀ j, h (i.succAbove j) (y j) ≠ 0 :=
      eventually_all.2 fun j =>
        (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m => ν) (i := j)).eventually (good_ae (hg (i.succAbove j)))
    have hne : NeBot (ae (Measure.pi fun _ : Fin m => ν)) := by
      have : (ν) Set.univ ≠ 0 := by simp [pi_pos]
      rw [ae_neBot]
      intro hz
      have h5 := congrArg (fun μ => μ Set.univ) hz
      simp only [Measure.pi_univ, Measure.coe_zero, Pi.zero_apply, Finset.prod_const] at h5
      exact pow_ne_zero _ this h5
    obtain ⟨y, hy1, hy2⟩ := (h3.and h4).exists
    have hG : ∏ j, |h (i.succAbove j) (y j)| ^ (-α) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => (rpow_pos_of_pos (abs_pos.2 (hy2 j)) _).ne'
    have h6 := hy1.mul_const (∏ j, |h (i.succAbove j) (y j)| ^ (-α))⁻¹
    refine h6.congr (Eventually.of_forall fun x => ?_)
    simp only [Function.comp, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [mul_assoc, mul_inv_cancel₀ hG, mul_one]
  · intro hα
    exact Integrable.fintype_prod fun i => good_int (hg i) h0 hα

/-! ### The differential equation -/

lemma sep_update {n : ℕ} (φ : ℝ → ℝ) (k : Fin n → ℕ) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    separated φ k (Function.update x i t) = φ (k i * t) * ∏ j ∈ Finset.univ.erase i, φ (k j * x j) := by
  rw [separated, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma partial_sep {n : ℕ} {φ ψ : ℝ → ℝ} (h : ∀ t, HasDerivAt φ (ψ t) t) (k : Fin n → ℕ) (x : Fin n → ℝ) (i : Fin n) :
    partialDeriv i (separated φ k) x = k i * ψ (k i * x i) * ∏ j ∈ Finset.univ.erase i, φ (k j * x j) := by
  unfold partialDeriv
  simp_rw [sep_update]
  have h1 : HasDerivAt (fun t => φ (k i * t)) (ψ (k i * x i) * (k i * 1)) (x i) :=
    (h _).comp (x i) ((hasDerivAt_id (x i)).const_mul (k i : ℝ))
  rw [(h1.mul_const _).deriv]
  ring

lemma lap_sep {n : ℕ} {φ ψ : ℝ → ℝ} (h : ∀ t, HasDerivAt φ (ψ t) t) (h2 : ∀ t, HasDerivAt ψ (-φ t) t)
    (k : Fin n → ℕ) (x : Fin n → ℝ) :
    -laplacian (separated φ k) x = (∑ i, (k i : ℝ) ^ 2) * separated φ k x := by
  have key : ∀ i, partialDeriv i (partialDeriv i (separated φ k)) x = -((k i : ℝ) ^ 2 * separated φ k x) := by
    intro i
    have e : ∀ t, partialDeriv i (separated φ k) (Function.update x i t) =
        k i * ψ (k i * t) * ∏ j ∈ Finset.univ.erase i, φ (k j * x j) := by
      intro t
      rw [partial_sep h, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [partialDeriv]
    simp_rw [e]
    have h1 : HasDerivAt (fun t => ψ (k i * t)) (-φ (k i * x i) * (k i * 1)) (x i) :=
      (h2 _).comp (x i) ((hasDerivAt_id (x i)).const_mul (k i : ℝ))
    rw [((h1.const_mul (k i : ℝ)).mul_const _).deriv, separated,
      ← Finset.mul_prod_erase Finset.univ (fun j => φ (k j * x j)) (Finset.mem_univ i)]
    ring
  rw [laplacian, Finset.sum_congr rfl fun i _ => key i, Finset.sum_neg_distrib, neg_neg, Finset.sum_mul]

lemma shape_sin {k : ℕ} (hk : 1 ≤ k) : Shape fun t => sin (k * t) :=
  ⟨k, 0, hk, ⟨le_rfl, pi_pos.le⟩, fun x => by rw [sub_zero]⟩

lemma shape_cos {k : ℕ} (hk : 1 ≤ k) : Shape fun t => cos (k * t) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk' : (k : ℝ) ≠ 0 := by positivity
  refine ⟨k, π / (2 * k), hk, ⟨by positivity, div_le_self pi_pos.le (by linarith)⟩, fun x => ?_⟩
  have e : (k : ℝ) * (x - π / (2 * k)) = k * x - π / 2 := by field_simp
  rw [e, sin_sub_pi_div_two, abs_neg]

end P451397

open P451397 OMA.S_mo_451397_c2 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_451397_c2.main := by
  intro n k hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  constructor
  · intro hk
    refine ⟨lap_sep Real.hasDerivAt_sin Real.hasDerivAt_cos k, ?_, ?_⟩
    · rintro x ⟨hx, hx2⟩
      simp only [cube, Set.mem_univ_pi, not_forall] at hx2
      obtain ⟨i, hi⟩ := hx2
      have h1 := hx i (Set.mem_univ i)
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have h2 : x i = 0 ∨ x i = Real.pi := by
        by_contra hc
        push Not at hc
        exact hi ⟨lt_of_le_of_ne h1.1 (Ne.symm hc.1), lt_of_le_of_ne h1.2 hc.2⟩
      rcases h2 with h2 | h2
      · rw [h2]; simp
      · rw [h2]; exact Real.sin_nat_mul_pi _
    · intro α hα
      exact threshold (fun i t => Real.sin (k i * t)) (fun i => Or.inl (shape_sin (hk i))) 0 (shape_sin (hk 0)) hα
  · intro hk
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
    refine ⟨lap_sep Real.hasDerivAt_cos (fun t => (Real.hasDerivAt_sin t).neg) k, ?_, ?_⟩
    · intro x _ i hx
      rw [partial_sep Real.hasDerivAt_cos]
      have : Real.sin (k i * x i) = 0 := by
        rcases hx with h2 | h2
        · rw [h2]; simp
        · rw [h2]; exact Real.sin_nat_mul_pi _
      rw [this]; simp
    · intro α hα
      refine threshold (fun i t => Real.cos (k i * t)) (fun j => ?_) i (shape_cos (Nat.one_le_iff_ne_zero.2 hi)) hα
      rcases Nat.eq_zero_or_pos (k j) with h | h
      · right; intro t; simp [h]
      · exact Or.inl (shape_cos h)
