import OMAStatements.S_oeis_a331404_c2

open OMA.S_oeis_a331404_c2 Filter
open scoped Topology

private noncomputable def d (z : ℂ) := 1 - (-(1 : ℂ) / z ^ 2) - z⁻¹

private theorem hd {z : ℂ} (hz : z ∈ Complex.slitPlane) : HasDerivAt h (d z) z := by
  have H := hasDerivAt_id' z
  exact (H.sub (H.inv (Complex.slitPlane_ne_zero hz))).sub (Complex.hasDerivAt_log hz)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a331404_c2.main) := by
  rintro ⟨a, ha, recu, ⟨F, hf, _, hi⟩, _⟩
  have a1 := recu 1 (by decide)
  rw [show Finset.Icc 1 1 = ({1} : Finset ℕ) by decide] at a1
  norm_num [ha] at a1
  have a2 := recu 2 (by decide)
  rw [show Finset.Icc 1 2 = ({1,2} : Finset ℕ) by decide] at a2
  norm_num [ha, a1, Nat.choose] at a2
  have af := hf.analyticAt
  have eq := hf.eq_formalMultilinearSeries af.hasFPowerSeriesAt
  have c (n : ℕ) := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) eq
  simp only [series, FormalMultilinearSeries.coeff_ofScalars] at c
  have f1 := c 1
  have f2 := c 2
  norm_num [a1, a2, Nat.factorial, iteratedDeriv_succ] at f1 f2
  have h1 : h 1 = 0 := by simp [h]
  have dh : HasDerivAt h 1 1 := by simpa [d] using hd Complex.one_mem_slitPlane
  have dd : HasDerivAt d (-1) 1 := by
    have H := hasDerivAt_id' (1 : ℂ)
    have D := (((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub
      ((hasDerivAt_const (1 : ℂ) (-1 : ℂ)).div (H.pow 2) (by norm_num))).sub
        (H.inv one_ne_zero))
    norm_num at D
    exact D
  have ev : (fun z => deriv F (h z) * d z) =ᶠ[𝓝 1] fun _ => 1 := by
    have t : Tendsto h (𝓝 1) (𝓝 0) := h1 ▸ dh.continuousAt
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane,
      t.eventually af.eventually_analyticAt, hi.eventuallyEq_nhds] with z hz az ez
    exact ((az.differentiableAt.hasDerivAt.comp z (hd hz)).congr_of_eventuallyEq
      ez.symm).unique (hasDerivAt_id z)
  have df := af.deriv.differentiableAt.hasDerivAt
  rw [← h1] at df
  have bad := (((df.comp 1 dh).mul dd).congr_of_eventuallyEq ev.symm).unique
    (hasDerivAt_const (1 : ℂ) (1 : ℂ))
  norm_num [Function.comp_def, h1, d, ← f1] at bad
  have contra : (-2 : ℂ) = 0 := by linear_combination 2 * f2 + bad
  norm_num at contra
