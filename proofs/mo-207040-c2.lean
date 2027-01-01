import OMAStatements.S_mo_207040_c2

open OMA.S_mo_207040_c2 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_207040_c2.main := by
  intro n r X f h B hX hgen hf hh h0 h1 h2 he hs hr
  have f0 : f 0 = 0 := by simp [he.eq_of_nhds, h0]
  have grad : fderiv ℂ f =ᶠ[𝓝 0] (⇑(B + B) + fderiv ℂ h) := by
    refine (he.fderiv (𝕜 := ℂ)).trans ?_
    filter_upwards [hh.eventually_analyticAt] with x hx
    have q : HasFDerivAt (fun y => B y y) ((B + B) x) x := by
      have d := (B.hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id (𝕜 := ℂ) x)
      convert d using 1 <;> try rfl
      ext v
      simp [hs v x]
    exact (q.add hx.differentiableAt.hasFDerivAt).fderiv
  have df : fderiv ℂ f 0 = 0 := by simp [grad.eq_of_nhds, h1]
  have dd : HasFDerivAt (fderiv ℂ f) (B + B) 0 := by
    have d := (B + B).hasFDerivAt (x := 0) |>.add hh.fderiv.differentiableAt.hasFDerivAt
    rw [h2, add_zero] at d
    exact d.congr_of_eventuallyEq grad
  have calcJ (a : Coord n → ℂ) (V : Coord n → Coord n)
      (ha : AnalyticAt ℂ a 0) (hv : AnalyticAt ℂ V 0) (v : Coord n) :
      fderiv ℂ (fun x => a x * f x + fderiv ℂ f x (V x)) 0 v =
        B v (V 0) + B v (V 0) := by
    have d := (ha.differentiableAt.hasFDerivAt.mul hf.differentiableAt.hasFDerivAt).add
      (dd.clm_apply hv.differentiableAt.hasFDerivAt)
    rw [show (fun x => a x * f x + fderiv ℂ f x (V x)) =
      a * f + (fun x => fderiv ℂ f x (V x)) from rfl, d.fderiv]
    simp [df, f0]
  have eqT : singularTangent X = equationTangent f := by
    have hvan : vanishesOnGerm X f :=
      ⟨hf, hX.mono fun _ hx => hx.mp⟩
    refine le_antisymm (iInf₂_le f hvan) ?_
    refine le_iInf₂ fun g hg => ?_
    obtain ⟨b, hb, hgb⟩ := hgen g hg
    unfold equationTangent
    refine le_iInf₂ fun k hk => iInf₂_le k ?_
    obtain ⟨a, V, ha, hV, heq⟩ := hk
    have ev : AnalyticAt ℂ (fun x => fderiv ℂ b x (V x)) 0 :=
      ((ContinuousLinearMap.id ℂ (Coord n →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ hb.fderiv hV
    refine ⟨fun x => a x * b x + fderiv ℂ b x (V x), fun x => b x • V x,
      (ha.mul hb).add ev, hb.smul hV, ?_⟩
    refine heq.trans ?_
    filter_upwards [hgb, hgb.fderiv (𝕜 := ℂ), hb.eventually_analyticAt,
      hf.eventually_analyticAt] with x hx dx bx fx
    rw [hx, dx, (bx.differentiableAt.hasFDerivAt.mul fx.differentiableAt.hasFDerivAt).fderiv]
    simp only [Pi.mul_apply, add_apply,
      smul_apply, map_smul, smul_eq_mul]
    ring
  have ht : singularTangent X = LinearMap.ker B.toLinearMap := by
    rw [eqT]
    ext v
    simp only [equationTangent, Submodule.mem_iInf, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe]
    constructor
    · intro hv
      ext w
      have e := hv (fun x => 0 * f x + fderiv ℂ f x w)
        ⟨fun _ => 0, fun _ => w, analyticAt_const, analyticAt_const, EventuallyEq.rfl⟩
      rw [calcJ (fun _ => 0) (fun _ => w) analyticAt_const analyticAt_const v] at e
      change B v w = 0
      linear_combination (1 / 2 : ℂ) * e
    · rintro hv g ⟨a, V, ha, hV, hg⟩
      rw [(hg.fderiv (𝕜 := ℂ)).eq_of_nhds, calcJ a V ha hV v, hv]
      simp
  refine ⟨hX.self_of_nhds.mpr f0, df, ht, ?_⟩
  rw [ht, ← hr, LinearMap.finrank_range_add_finrank_ker]
  simp [Coord]
