import OMAStatements.S_mo_125813
import Mathlib

namespace OMA.W95C
open MeasureTheory Set Filter Topology

noncomputable def φ (α s : ℝ) : ℝ := s ^ (-α-1) * Real.sin s ^ 2
noncomputable def D (α t : ℝ) : ℝ := if t ≤ 1 then t ^ (1-α) else t ^ (-α-1)

lemma phi_le (α : ℝ) (h1 : 1 < α) (t s : ℝ) (ht : 0 < t) (hts : t ≤ s) :
    ‖φ α s‖ ≤ D α t := by
  have hs : 0 < s := ht.trans_le hts
  rw [Real.norm_of_nonneg (by unfold φ; positivity)]
  unfold φ D
  split_ifs
  · calc _ ≤ s ^ (-α-1) * s ^ 2 := by gcongr ?_ * ?_; exact Real.sin_sq_le_sq
      _ = s ^ (1-α) := by rw [← Real.rpow_add_natCast hs.ne']; ring_nf
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos ht hts (by linarith)
  · exact (mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one _)).trans
      (Real.rpow_le_rpow_of_nonpos ht hts (by linarith))

lemma D_int (α : ℝ) (h1 : 1 < α) (h2 : α < 2) : IntegrableOn (D α) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · exact (intervalIntegral.intervalIntegrable_rpow' (show -1 < 1-α by linarith)).1.congr_fun
      (fun t ht => (if_pos ht.2).symm) measurableSet_Ioc
  · exact (integrableOn_Ioi_rpow_of_lt (show -α-1 < -1 by linarith) zero_lt_one).congr_fun
      (fun t ht => (if_neg (not_le.2 ht)).symm) measurableSet_Ioi

lemma phi_meas (α x : ℝ) : Measurable (fun t : ℝ => φ α (x * ⌈t / x⌉₊)) := by
  unfold φ; fun_prop

lemma bnd (α x : ℝ) (h1 : 1 < α) (hx : 0 < x) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), ‖φ α (x * ⌈t / x⌉₊)‖ ≤ D α t :=
  (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
    phi_le α h1 t _ ht ((div_le_iff₀' hx).1 (Nat.le_ceil _))

lemma sum_eq (α x : ℝ) (h1 : 1 < α) (h2 : α < 2) (hx : 0 < x) :
    ∫ t in Ioi 0, φ α (x * ⌈t / x⌉₊) = ∑' n : ℕ, x * φ α (x * n) := by
  have hm : Measurable fun t : ℝ => ⌈t / x⌉₊ := by fun_prop
  have hI : IntegrableOn (fun t => φ α (x * ⌈t / x⌉₊)) (Ioi 0) :=
    (D_int α h1 h2).mono' (phi_meas α x).aestronglyMeasurable (bnd α x h1 hx)
  rw [← integral_map hm.aemeasurable (f := fun n : ℕ => φ α (x * n)) .of_discrete,
    integral_countable ((integrable_map_measure (g := fun n : ℕ => φ α (x * n))
      .of_discrete hm.aemeasurable).2 hI)]
  congr 1; funext n
  rw [map_measureReal_apply hm (measurableSet_singleton n), smul_eq_mul]
  rcases n with _ | n
  · simp [φ]
  · have e : (fun t : ℝ => ⌈t / x⌉₊) ⁻¹' {n+1} = Ioc (x * n) (x * (n+1 : ℕ)) := by
      ext t
      simp [Nat.ceil_eq_iff, lt_div_iff₀' hx, div_le_iff₀' hx]
    rw [e, measureReal_restrict_apply measurableSet_Ioc,
      inter_eq_left.2 (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by positivity))),
      Real.volume_real_Ioc_of_le (by gcongr; simp)]
    push_cast; ring

lemma summ (α : ℝ) (h1 : 1 < α) (x : ℝ) :
    Summable (fun n : ℕ => (n:ℝ) ^ (-α-1) * Real.sin ((n:ℝ) * x) ^ 2) :=
  .of_nonneg_of_le (fun n => by positivity)
    (fun n => mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one _))
    (Real.summable_nat_rpow.2 (by linarith))

lemma tsum_div (α x : ℝ) (hx : 0 < x) :
    (∑' n : ℕ, (n:ℝ) ^ (-α-1) * Real.sin ((n:ℝ) * x) ^ 2) / x ^ α =
      ∑' n : ℕ, x * φ α (x * n) := by
  rw [← tsum_div_const]
  congr 1; funext n
  have e : x ^ (-α-1) * x = (x ^ α)⁻¹ := by
    rw [← Real.rpow_add_one hx.ne', sub_add_cancel, Real.rpow_neg hx.le]
  rw [φ, Real.mul_rpow hx.le n.cast_nonneg, div_eq_mul_inv, ← e, mul_comm x n]
  ring

lemma lim (α : ℝ) (h1 : 1 < α) (h2 : α < 2) :
    Tendsto (fun x => ∫ t in Ioi 0, φ α (x * ⌈t / x⌉₊)) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi 0, φ α t)) := by
  refine tendsto_integral_filter_of_dominated_convergence (D α)
    (.of_forall fun x => (phi_meas α x).aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun x hx => bnd α x h1 hx) (D_int α h1 h2) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) => ?_
  have hcont : ContinuousAt (φ α) t :=
    (Real.continuousAt_rpow_const _ _ (Or.inl ht.ne')).mul (Real.continuous_sin.pow 2).continuousAt
  refine hcont.tendsto.comp (((tendsto_nat_ceil_mul_div_atTop ht.le).comp
    tendsto_inv_nhdsGT_zero).congr fun x => ?_)
  simp [div_eq_mul_inv, mul_comm]

lemma Cpos (α : ℝ) (h1 : 1 < α) (h2 : α < 2) : 0 < ∫ t in Ioi 0, φ α t := by
  have hI : IntegrableOn (φ α) (Ioi 0) :=
    (D_int α h1 h2).mono' (by unfold φ; fun_prop)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => phi_le α h1 t t ht le_rfl)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) => by unfold φ; positivity) hI]
  refine ((Measure.measure_Ioo_pos volume).2 Real.pi_pos).trans_le (measure_mono fun t ht => ⟨?_, ht.1⟩)
  exact (mul_pos (Real.rpow_pos_of_pos ht.1 _)
    (pow_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2) 2)).ne'

lemma sol : type_of% @OMA.S_mo_125813.main := by
  intro α h1 h2
  refine ⟨fun n => (n:ℝ) ^ (-α-1), fun n => by positivity, summ α h1,
    _, (Cpos α h1 h2).ne', (lim α h1 h2).congr' ?_⟩
  exact eventually_mem_nhdsWithin.mono fun x hx =>
    (sum_eq α x h1 h2 hx).trans (tsum_div α x hx).symm

end OMA.W95C

theorem OMA.solution : type_of% @OMA.S_mo_125813.main := OMA.W95C.sol
