import OMAStatements.S_mo_419901_c2

open OMA.S_mo_419901_c2 Filter
open scoped Topology ContDiff Manifold
noncomputable section
namespace OMA.S_mo_419901_c2
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

/- The Legendre inequality is sharp at the metric momentum. Holding v and b
fixed and differentiating at equality gives the spatial Hamilton equation. -/
private theorem spatial (g : Patch U) (hU : IsOpen U) {x : E} (hx : x ∈ U) (v : E) :
    fderiv ℝ (kinetic g v) x = -fderiv ℝ (G g (g.flat x v)) x := by
  let b := g.flat x v
  have hm : IsLocalMin (kinetic g v + G g b) x := by
    filter_upwards [hU.eventually_mem hx] with y hy
    change g.flat x v v / 2 + b (g.sharp x b) / 2 ≤
      g.flat y v v / 2 + b (g.sharp y b) / 2
    have he : g.sharp x b = v := g.inv x hx v
    rw [he, show g.flat x v v = b v from rfl]
    let w := g.sharp y b
    have hw : g.flat y w = b := g.dualInv y hy b
    have hp : 0 ≤ g.flat y (v - w) (v - w) := by
      by_cases h : v - w = 0
      · simp [h]
      exact (g.pos y hy _ h).le
    rw [map_sub, map_sub (g.flat y), sub_apply, sub_apply,
      g.symm y hy v w, hw] at hp
    change b v / 2 + b v / 2 ≤ g.flat y v v / 2 + b w / 2
    linarith
  have hv : DifferentiableAt ℝ (fun _ : E => v) x := differentiableAt_const _
  have hb : DifferentiableAt ℝ (fun _ : E => b) x := differentiableAt_const _
  have hflat : DifferentiableAt ℝ g.flat x := (g.smoothFlat x hx).differentiableAt (by simp)
  have hsharp : DifferentiableAt ℝ g.sharp x := (g.smoothSharp x hx).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (fun _ : E => (2 : ℝ)⁻¹) x := differentiableAt_const _
  have hl : DifferentiableAt ℝ (kinetic g v) x := by
    change DifferentiableAt ℝ (fun y => g.flat y v v / 2) x
    simp only [div_eq_mul_inv]
    exact ((hflat.clm_apply hv).clm_apply hv).mul hc
  have hd : DifferentiableAt ℝ (G g b) x := by
    change DifferentiableAt ℝ (fun y => b (g.sharp y b) / 2) x
    simp only [div_eq_mul_inv]
    exact (hb.clm_apply (hsharp.clm_apply hb)).mul hc
  exact eq_neg_of_add_eq_zero_left
    ((hl.hasFDerivAt.add hd.hasFDerivAt).fderiv.symm.trans hm.fderiv_eq_zero)

private theorem strict {f : ℝ → ℝ} (hc : ContinuousAt f 0) (hz : f 0 = 0)
    (ht : deriv f 0 = 0) (hn : deriv (deriv f) 0 < 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t < 0 := by
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0 := isLocalMax_of_deriv_deriv_neg hn ht hc
  have hd : DifferentiableAt ℝ (deriv f) 0 := by
    by_contra h
    exact hn.ne (deriv_zero_of_not_differentiableAt h)
  filter_upwards [hm.eventually_nhds.filter_mono nhdsWithin_le_nhds,
    hd.hasDerivAt.tendsto_slope.eventually (gt_mem_nhds hn)] with t h hs
  rw [← hz]
  refine lt_of_le_of_ne h.self_of_nhds ?_
  intro he
  have m : IsLocalMax f t := by
    change ∀ᶠ s in 𝓝 t, f s ≤ f t
    rwa [he]
  change slope (deriv f) 0 t < 0 at hs
  simp [slope_def_field, m.deriv_eq_zero, ht] at hs

private theorem along (g : Patch U) (hU : IsOpen U) (r : E → ℝ)
    (hr : ∀ y ∈ U, ContDiffAt ℝ ∞ r y) (x : ℝ → E) (hx : Geodesic g x)
    (f : ℝ → ℝ) (he : f =ᶠ[𝓝 0] r ∘ x) :
    let z := fun t => (x t, g.flat (x t) (deriv x t))
    ContinuousAt f 0 ∧ deriv f 0 = first g r (z 0) ∧
      deriv (deriv f) 0 = second g r (z 0) := by
  intro z
  unfold Geodesic at hx
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (first g r (z t)) t := by
    filter_upwards [hx, he.eventually_nhds] with t ht het
    have d := ((hr _ ht.1).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ht.2.1.hasDerivAt
    change HasDerivAt f (fderiv ℝ r (x t) (g.sharp (x t) (g.flat (x t) (deriv x t)))) t
    rw [g.inv _ ht.1]
    exact d.congr_of_eventuallyEq het
  refine ⟨h1.self_of_nhds.continuousAt, h1.self_of_nhds.deriv, ?_⟩
  obtain ⟨hu, dx, dp⟩ := hx.self_of_nhds
  have dz : HasDerivAt z (HG g (z 0)) 0 := by
    dsimp [HG, z]
    rw [g.inv _ hu, ← spatial g hU hu]
    exact dx.hasDerivAt.prodMk dp
  have dr : DifferentiableAt ℝ (fderiv ℝ r) (x 0) :=
    ((hr _ hu).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have ds : DifferentiableAt ℝ g.sharp (x 0) :=
    (g.smoothSharp _ hu).differentiableAt (by simp)
  have df : DifferentiableAt ℝ (first g r) (z 0) :=
    (dr.comp (z 0) differentiableAt_fst).clm_apply
      ((ds.comp (z 0) differentiableAt_fst).clm_apply differentiableAt_snd)
  have eq : deriv f =ᶠ[𝓝 0] (first g r) ∘ z := h1.mono fun _ h => h.deriv
  exact ((df.hasFDerivAt.comp_hasDerivAt 0 dz).congr_of_eventuallyEq eq).deriv

end OMA.S_mo_419901_c2

theorem OMA.solution : type_of% @OMA.S_mo_419901_c2.main := by
  intro E _ _ _ _ M _ _ _ _ g X hX _ ρ hr hpos _ hbd hneg γ hp hc hg hv ht
  let p := γ 0
  let e := chartAt E p
  let x := e ∘ γ
  let b := (g.atChart p).flat (x 0) (deriv x 0)
  have he : ρ ∘ γ =ᶠ[𝓝 0] (coord E ρ p) ∘ x := by
    filter_upwards [hc.eventually (e.open_source.eventually_mem (mem_chart_source E p))]
      with t h
    exact congrArg ρ (e.left_inv h).symm
  have hb : b ≠ 0 := by
    intro h
    have hh : (g.atChart p).sharp (x 0) b = deriv x 0 :=
      (g.atChart p).inv _ (e.map_source (mem_chart_source E p)) _
    rw [h, map_zero] at hh
    exact hv hh.symm
  obtain ⟨hc', h1, h2⟩ := along (g.atChart p) e.open_target (coord E ρ p) (hr p)
    x hg (ρ ∘ γ) he
  have hn := h2.trans_lt (hneg p hp b hb (h1.symm.trans ht))
  refine ⟨hn, ?_⟩
  filter_upwards [strict hc' (hbd p hp).1 ht hn] with t h
  intro hcl
  by_cases hi : γ t ∈ X
  · exact (hpos _ hi).not_ge h.le
  · have hf : γ t ∈ frontier X := ⟨hcl, fun hm => hi (interior_subset hm)⟩
    exact h.ne (hbd _ hf).1
end
