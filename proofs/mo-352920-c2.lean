import OMAStatements.S_mo_352920_c2
import Mathlib

open MeasureTheory Set OMA.S_mo_352920_c2

theorem OMA.solution : type_of% @OMA.S_mo_352920_c2.main := by
  intro n Ω hOpen hConv hBdd u hu
  have hContFderiv : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hCont : Continuous (fun x => Real.sqrt (1 + ‖fderiv ℝ u x‖ ^ 2)) :=
    (continuous_const.add (hContFderiv.norm.pow 2)).sqrt
  have hVolFin : volume Ω < ⊤ := hBdd.measure_lt_top
  have hInt1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ)) Ω :=
    integrableOn_const hVolFin.ne
  have hIntF : IntegrableOn (fun x => Real.sqrt (1 + ‖fderiv ℝ u x‖ ^ 2)) Ω :=
    (hCont.continuousOn.integrableOn_compact hBdd.isCompact_closure).mono_set subset_closure
  have hge : ∀ x, (1 : ℝ) ≤ Real.sqrt (1 + ‖fderiv ℝ u x‖ ^ 2) := fun x => by
    rw [Real.one_le_sqrt]
    nlinarith [sq_nonneg ‖fderiv ℝ u x‖]
  have hvol : ∫ _x in Ω, (1 : ℝ) = volume.real Ω := by
    simp [setIntegral_const]
  constructor
  · calc volume.real Ω = ∫ _x in Ω, (1 : ℝ) := hvol.symm
      _ ≤ ∫ x in Ω, Real.sqrt (1 + ‖fderiv ℝ u x‖ ^ 2) :=
        setIntegral_mono_on hInt1 hIntF hOpen.measurableSet (fun x _ => hge x)
  · constructor
    · intro heq
      have hsub : ∫ x in Ω, (Real.sqrt (1 + ‖fderiv ℝ u x‖ ^ 2) - 1) = 0 := by
        rw [integral_sub hIntF hInt1, heq, hvol, sub_self]
      have hnn : 0 ≤ᵐ[volume.restrict Ω] fun x => Real.sqrt (1 + ‖fderiv ℝ u x‖ ^ 2) - 1 :=
        Filter.Eventually.of_forall (fun x => sub_nonneg.mpr (hge x))
      have hae : (fun x => Real.sqrt (1 + ‖fderiv ℝ u x‖ ^ 2) - 1) =ᵐ[volume.restrict Ω] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnn (hIntF.sub hInt1)).mp hsub
      have hContSub : Continuous (fun x => Real.sqrt (1 + ‖fderiv ℝ u x‖ ^ 2) - 1) :=
        hCont.sub continuous_const
      have hzero : ∀ x ∈ Ω, Real.sqrt (1 + ‖fderiv ℝ u x‖ ^ 2) - 1 = 0 := by
        intro x hx
        exact Measure.eqOn_open_of_ae_eq hae hOpen hContSub.continuousOn continuous_zero.continuousOn hx
      have hdf0 : ∀ x ∈ Ω, fderiv ℝ u x = 0 := by
        intro x hx
        have h1 : Real.sqrt (1 + ‖fderiv ℝ u x‖ ^ 2) = 1 := by linarith [hzero x hx]
        have h2 : 1 + ‖fderiv ℝ u x‖ ^ 2 = 1 := by
          have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + ‖fderiv ℝ u x‖ ^ 2 by positivity)
          rw [h1] at this
          linarith
        have h3 : ‖fderiv ℝ u x‖ = 0 := by nlinarith [norm_nonneg (fderiv ℝ u x)]
        exact norm_eq_zero.mp h3
      intro x hx y hy
      exact hConv.is_const_of_fderivWithin_eq_zero
        (hu.differentiable one_ne_zero).differentiableOn
        (fun z hz => by rw [fderivWithin_of_isOpen hOpen hz]; exact hdf0 z hz) hx hy
    · intro hconst
      have hdf0 : ∀ x ∈ Ω, fderiv ℝ u x = 0 := by
        intro x hx
        have hev : u =ᶠ[nhds x] fun _ => u x :=
          Filter.eventually_of_mem (hOpen.mem_nhds hx) (fun y hy => hconst y hy x hx)
        simp [hev.fderiv_eq]
      calc ∫ x in Ω, Real.sqrt (1 + ‖fderiv ℝ u x‖ ^ 2)
          = ∫ _x in Ω, (1 : ℝ) := by
            refine setIntegral_congr_fun hOpen.measurableSet fun x hx => ?_
            simp [hdf0 x hx]
        _ = volume.real Ω := hvol
