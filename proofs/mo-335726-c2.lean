import OMAStatements.S_mo_335726_c2
import Mathlib

namespace MO335726C2
open OMA.S_mo_335726_c2 MeasureTheory Set Filter Topology

theorem pos_of_thick (μ : Measure ℝ) [IsProbabilityMeasure μ] (q : ℝ) (h : Thick μ q) : 0 < q := by
  obtain ⟨c, hc, h⟩ := h
  by_contra hq
  have hx := h (min c 1 / 2) (by positivity) (by
    have := min_le_left c 1; have : 0 < min c 1 := by positivity
    linarith)
  have h1 : 1 ≤ (min c 1 / 2) ^ q := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity)
    (by have := min_le_right c 1; linarith) (not_lt.1 hq)
  have h2 : μ.real (Iic (min c 1 / 2)) ≤ 1 := measureReal_le_one
  linarith

theorem mono (μ : Measure ℝ) [IsProbabilityMeasure μ] (q q' : ℝ) (h : Thick μ q) (hq : q ≤ q') :
    Thick μ q' := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨min c 1, by positivity, fun x hx hxc => ?_⟩
  have := Real.rpow_le_rpow_of_exponent_ge hx (hxc.trans_le (min_le_right _ _)).le hq
  exact this.trans_lt (h x hx (hxc.trans_le (min_le_left _ _)))

theorem moment (μ : Measure ℝ) [IsProbabilityMeasure μ] (q s : ℝ) (h : Thick μ q) (hs : q < s) :
    ∫⁻ x, ENNReal.ofReal x ^ (-s) ∂μ = ⊤ := by
  have hq := pos_of_thick μ q h
  obtain ⟨c, hc, h⟩ := h
  have key : ∀ x, 0 < x → x < c → ENNReal.ofReal (x ^ (q - s)) ≤ ∫⁻ x, ENNReal.ofReal x ^ (-s) ∂μ := by
    intro x hx hxc
    have h1 : ENNReal.ofReal x ^ (-s) * μ (Iic x) ≤ ∫⁻ y, ENNReal.ofReal y ^ (-s) ∂μ := by
      calc ENNReal.ofReal x ^ (-s) * μ (Iic x) = ∫⁻ _ in Iic x, ENNReal.ofReal x ^ (-s) ∂μ := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ y in Iic x, ENNReal.ofReal y ^ (-s) ∂μ := by
            refine setLIntegral_mono' measurableSet_Iic fun y hy => ?_
            rcases le_or_gt y 0 with hy0 | hy0
            · rw [ENNReal.ofReal_of_nonpos hy0, ENNReal.zero_rpow_of_neg (by linarith)]
              exact le_top
            · rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
              exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hy) (by linarith))
        _ ≤ _ := setLIntegral_le_lintegral _ _
    have h2 : ENNReal.ofReal (x ^ q) ≤ μ (Iic x) := by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (h x hx hxc).le
    calc ENNReal.ofReal (x ^ (q - s)) = ENNReal.ofReal (x ^ (-s)) * ENNReal.ofReal (x ^ q) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hx]; ring_nf
      _ ≤ ENNReal.ofReal x ^ (-s) * μ (Iic x) := by rw [← ENNReal.ofReal_rpow_of_pos hx]; gcongr
      _ ≤ _ := h1
  rw [eq_top_iff]
  refine ENNReal.le_of_forall_pos_nnreal_lt fun r _ _ => ?_
  have ht := tendsto_rpow_neg_nhdsGT_zero (y := q - s) (by linarith)
  have ev := (ht.eventually (eventually_gt_atTop ((r : ℝ) + 1))).and (Ioo_mem_nhdsGT hc)
  obtain ⟨x, hx1, hx2, hx3⟩ := ev.exists
  refine le_trans ?_ (key x hx2 hx3)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem uniform (q : ℝ) : Thick (volume.restrict (Icc (0 : ℝ) 1)) q ↔ 1 < q := by
  have hF : ∀ x : ℝ, 0 < x → x ≤ 1 → (volume.restrict (Icc (0 : ℝ) 1)).real (Iic x) = x := by
    intro x hx hx1
    have hI : Iic x ∩ Icc 0 1 = Icc 0 x := by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hx1⟩
    rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, hI, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), sub_zero]
  constructor
  · rintro ⟨c, hc, h⟩
    by_contra hq
    set x := min c 1 / 2 with hxd
    have hx : 0 < x := by positivity
    have hx1 : x < 1 := by have := min_le_right c 1; linarith
    have hxc : x < c := by have := min_le_left c 1; have : 0 < min c 1 := by positivity
                           linarith
    have := h x hx hxc
    rw [hF x hx hx1.le] at this
    have h2 := Real.rpow_le_rpow_of_exponent_ge hx hx1.le (not_lt.1 hq)
    rw [Real.rpow_one] at h2
    linarith
  · intro hq
    refine ⟨1, one_pos, fun x hx hx1 => ?_⟩
    rw [hF x hx hx1.le]
    have := Real.rpow_lt_rpow_of_exponent_gt hx hx1 hq
    rwa [Real.rpow_one] at this

theorem dirac0 (q : ℝ) : Thick (Measure.dirac 0) q ↔ 0 < q := by
  constructor
  · exact pos_of_thick _ q
  · intro hq
    refine ⟨1, one_pos, fun x hx hx1 => ?_⟩
    rw [measureReal_def, Measure.dirac_apply_of_mem (show (0 : ℝ) ∈ Iic x from hx.le)]
    simpa using Real.rpow_lt_one hx.le hx1 hq

end MO335726C2

open MO335726C2 in
theorem OMA.solution : type_of% @OMA.S_mo_335726_c2.main :=
  ⟨fun μ _ q s _ h hs => moment μ q s h hs, fun μ _ q q' h hq => ⟨pos_of_thick μ q h, mono μ q q' h hq⟩,
    uniform, dirac0⟩
