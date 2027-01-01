import OMAStatements.S_mo_404460_c2

open OMA.S_mo_404460_c2 Filter Set
open scoped Topology ContDiff

namespace NormalTransition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/- The differential of the augmented endpoint map is a shear. -/
private theorem inverseBranch (H : ℝ × E → ℝ × E) (m A : E)
    (h : ContDiffAt ℝ ∞ H (0, m)) (h0 : H (0, m) = (0, m))
    (ht : HasDerivAt (fun t => H (t, m)) (1, A) 0)
    (hv : ∀ᶠ v in 𝓝 m, H (0, v) = (0, v)) :
    ∃ b : ℝ → ℝ × E, b 0 = (0, m) ∧
      (∀ᶠ t in 𝓝 0, H (b t) = (t, m)) ∧ HasDerivAt b (1, -A) 0 := by
  let := FiniteDimensional.complete ℝ E
  let L := fderiv ℝ H (0, m)
  have hL : HasFDerivAt H L (0, m) := (h.differentiableAt (by simp)).hasFDerivAt
  have line : HasDerivAt (fun t : ℝ => (t, m)) (1, 0) 0 :=
    (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const _ _)
  have first : L (1, 0) = (1, A) :=
    (hL.comp_hasDerivAt_of_eq 0 line rfl).unique ht
  have second (w : E) : L (0, w) = (0, w) := by
    have d : HasDerivAt (fun s : ℝ => m + s • w) w 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add m)
    have c := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk d
    apply (hL.comp_hasDerivAt_of_eq 0 c (by simp)).unique
    apply c.congr_of_eventuallyEq
    have tend : Tendsto (fun s : ℝ => m + s • w) (𝓝 0) (𝓝 m) := by
      simpa using d.continuousAt.tendsto
    exact tend.eventually hv
  have formula (r : ℝ) (w : E) : L (r, w) = (r, r • A + w) := by
    calc
      _ = L (r • ((1, 0) : ℝ × E) + (0, w)) := by simp [Prod.smul_mk, Prod.mk_add_mk]
      _ = _ := by rw [map_add, map_smul, first, second]; simp [Prod.smul_mk, Prod.mk_add_mk]
  let e : (ℝ × E) ≃L[ℝ] (ℝ × E) :=
    LinearEquiv.toContinuousLinearEquiv
      { L.toLinearMap with
        invFun := fun p => (p.1, p.2 - p.1 • A)
        left_inv := by
          rintro ⟨r,w⟩
          change ((L (r,w)).1, (L (r,w)).2 - (L (r,w)).1 • A) = (r,w)
          simp [formula]
        right_inv := by
          rintro ⟨r,w⟩
          change L (r, w - r • A) = (r,w)
          simp [formula] }
  have he : HasStrictFDerivAt H (e : (ℝ × E) →L[ℝ] (ℝ × E)) (0, m) :=
    h.hasStrictFDerivAt (by simp)
  let B := he.localInverse H e (0, m)
  have hb : B (0, m) = (0, m) := by
    simpa only [h0] using he.localInverse_apply_image
  have hr : ∀ᶠ p in 𝓝 ((0,m) : ℝ × E), H (B p) = p := by
    simpa only [h0] using he.eventually_right_inverse
  refine ⟨fun t => B (t,m), hb, line.continuousAt.tendsto.eventually hr, ?_⟩
  have hd := he.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 line h0
  have hi : e.symm (1, 0) = (1, -A) := by
    change ((1 : ℝ), (0 : E) - (1 : ℝ) • A) = _
    simp
  rw [ContinuousLinearEquiv.coe_coe, hi] at hd
  exact hd

end NormalTransition

open NormalTransition

theorem OMA.solution : type_of% @OMA.S_mo_404460_c2.main := by
  intro E _ _ G ε _ P y hy m hm
  constructor
  · intro v
    constructor
    · rintro rfl
      exact hy.2.1 m hm
    · rintro ⟨hd, hx⟩
      exact hx ▸ hy.2.2 v hd
  have hI : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl, P.positive.le⟩
  have hγ := (P.curve 0 hI).2
  have hu := (P.frame 0 hI).2
  let F := fun p : ℝ × E => dataAt P p.1 p.2
  let H := fun p : ℝ × E => (p.1, G.X (F p))
  have f0 (v : E) : F (0,v) = (0,v) := by simp [F, dataAt, P.start, P.initial]
  have hd : (0,m) ∈ G.D := (G.base m).mpr hm
  have hX := G.smoothX.contDiffAt (G.isOpenD.mem_nhds hd)
  have hf : ContDiffAt ℝ ∞ F (0,m) := by
    have fst : ContDiffAt ℝ ∞ (@Prod.fst ℝ E) (0,m) := contDiffAt_fst
    exact (hγ.comp (f := @Prod.fst ℝ E) (0,m) fst).prodMk ((hu.comp (f := @Prod.fst ℝ E) (0,m) fst).clm_apply contDiffAt_snd)
  have hH : ContDiffAt ℝ ∞ H (0,m) := by
    have hXF : ContDiffAt ℝ ∞ G.X (F (0,m)) := by rw [f0]; exact hX
    exact contDiffAt_fst.prodMk (hXF.comp _ hf)
  have hv : ∀ᶠ v in 𝓝 m, H (0,v) = (0,v) := by
    filter_upwards [G.isOpenU.mem_nhds hm] with v hv
    simp only [H, f0, G.normal v hv]
  have ht : HasDerivAt (fun t => H (t,m)) (1, variation P m) 0 := by
    have du := P.parallel 0 hI m
    rw [P.start, P.initial, ContinuousLinearMap.id_apply] at du
    have dp := (hγ.differentiableAt (by simp)).hasDerivAt.prodMk du
    have dx := (hX.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 dp
      (f0 m).symm
    exact (hasDerivAt_id' _).prodMk dx
  obtain ⟨b, hb, hr, db⟩ := inverseBranch H m _ hH hv.self_of_nhds ht hv
  let z := fun t => (b t).2
  have hz : z 0 = m := by simp [z, hb]
  have dz : HasDerivAt z (-variation P m) 0 :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := b 0)).comp_hasDerivAt 0 db
  refine ⟨z, hz, ?_, dz, ?_⟩
  · have hD : F ⁻¹' G.D ∈ 𝓝 ((0,m) : ℝ × E) :=
      hf.continuousAt.preimage_mem_nhds (G.isOpenD.mem_nhds (by rw [f0]; exact hd))
    have tend : Tendsto b (𝓝 0) (𝓝 (0,m)) := hb ▸ db.continuousAt.tendsto
    filter_upwards [hr, tend hD] with t ht hdt
    have hfst : (b t).1 = t := congrArg Prod.fst ht
    have hx : G.X (dataAt P (b t).1 (z t)) = m := congrArg Prod.snd ht
    change dataAt P (b t).1 (z t) ∈ G.D at hdt
    rw [hfst] at hdt hx
    refine ⟨hdt, hx, fun w hw => ?_⟩
    exact hx ▸ hw.2.2 (z t) hdt
  · simpa only [hz, sub_zero, smul_neg, sub_neg_eq_add] using dz.isLittleO
