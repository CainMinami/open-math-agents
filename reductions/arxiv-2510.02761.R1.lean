import OMAStatements.S_arxiv_2510_02761

/-!
# Viscosity normalization and Galilean mean-zero reduction for 3D NSE and 2D KSE

Reduces the joint global well-posedness problem for the unforced 3D Navier–Stokes equations on `𝕋³`
and the 2D vector Kuramoto–Sivashinsky equation on `𝕋²` (arXiv:2510.02761) to two normalized
subproblems:
* `H1`: global well-posedness of 3D NSE on `𝕋³` at unit viscosity `ν = 1` for mean-zero smooth
  divergence-free periodic initial velocity;
* `H2`: global well-posedness of 2D KSE on `𝕋²` for mean-zero smooth periodic initial data.

The reduction establishes three classical PDE symmetries directly on `IsNSESolution` and
`IsKSESolution`:
1. Viscosity rescaling `(v, p) ↦ (ν v(x, ν t), ν² p(x, ν t))` maps unit-viscosity 3D NSE solutions
   bijectively to arbitrary-viscosity (`ν > 0`) solutions.
2. Galilean boosts `(v, p) ↦ (v(x - t c, t) + c, p(x - t c, t))` preserve 3D NSE solutions on
   `ℝ³ × [0, ∞)` and shift the spatial mean of the initial datum on `[0, 2π]³` to `0`.
3. Galilean boosts `u ↦ u(x - t c, t) + c` preserve 2D KSE solutions on `ℝ² × [0, ∞)` (including
   the bi-Laplacian `Δ(Δ u)`) and shift the spatial mean of the initial datum on `[0, 2π]²` to `0`.

Source: Adam Larios, *Burgers equation with a twist: A study on rotational-form equations*,
arXiv:2510.02761.
-/

namespace OMA.R_arxiv_2510_02761_R1

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

open OMA.S_arxiv_2510_02761

/-! ### Private calculus, measure, and PDE symmetry helpers -/

private lemma box_compact (n : ℕ) :
    IsCompact {y : EuclideanSpace ℝ (Fin n) | ∀ i, y i ∈ Set.Icc 0 (2 * Real.pi)} := by
  have hpi : IsCompact (Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) (2 * Real.pi))) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hpre :
      {y : EuclideanSpace ℝ (Fin n) | ∀ i, y i ∈ Set.Icc 0 (2 * Real.pi)} =
        WithLp.toLp 2 ''
          Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    ext y
    constructor
    · intro hy
      refine ⟨WithLp.ofLp y, fun i _ => hy i, ?_⟩
      rfl
    · rintro ⟨z, hz, rfl⟩ i
      exact hz i (Set.mem_univ i)
  rw [hpre]
  exact hpi.image (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))

private lemma box_measure_pos (n : ℕ) :
    0 < volume {y : EuclideanSpace ℝ (Fin n) | ∀ i, y i ∈ Set.Icc 0 (2 * Real.pi)} := by
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    {y | ∀ i, y i ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)}
  have hU_open : IsOpen U := by
    have : U = ⋂ i : Fin n, (fun y : EuclideanSpace ℝ (Fin n) => y i) ⁻¹' Set.Ioo 0 (2 * Real.pi) := by
      ext y; simp [U]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_Ioo.preimage ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)))
  have hU_nonempty : U.Nonempty := by
    refine ⟨WithLp.toLp 2 (fun _ : Fin n => Real.pi), fun i => ?_⟩
    exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hU_sub : U ⊆ {y : EuclideanSpace ℝ (Fin n) | ∀ i, y i ∈ Set.Icc 0 (2 * Real.pi)} :=
    fun y hy i => ⟨(hy i).1.le, (hy i).2.le⟩
  exact lt_of_lt_of_le (hU_open.measure_pos volume hU_nonempty) (measure_mono hU_sub)

private lemma box_toReal_pos (n : ℕ) :
    0 < (volume {y : EuclideanSpace ℝ (Fin n) | ∀ i, y i ∈ Set.Icc 0 (2 * Real.pi)}).toReal :=
  ENNReal.toReal_pos (box_measure_pos n).ne' (box_compact n).measure_lt_top.ne

private lemma exists_zero_mean_shift {n : ℕ}
    (u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hu₀ : ContDiff ℝ ∞ u₀) :
    ∃ c : EuclideanSpace ℝ (Fin n),
      (∫ x in {y : EuclideanSpace ℝ (Fin n) | ∀ i, y i ∈ Set.Icc 0 (2 * Real.pi)},
        (u₀ x - c)) = 0 := by
  let Q : Set (EuclideanSpace ℝ (Fin n)) :=
    {y | ∀ i, y i ∈ Set.Icc 0 (2 * Real.pi)}
  have hQ_comp : IsCompact Q := box_compact n
  have hQ_pos : 0 < (volume Q).toReal := box_toReal_pos n
  have hint_u : IntegrableOn u₀ Q volume := hu₀.continuous.continuousOn.integrableOn_compact hQ_comp
  let c : EuclideanSpace ℝ (Fin n) := (volume Q).toReal⁻¹ • ∫ x in Q, u₀ x
  refine ⟨c, ?_⟩
  have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => c) Q volume :=
    continuousOn_const.integrableOn_compact hQ_comp
  rw [integral_sub hint_u hint_c, setIntegral_const, Measure.real, smul_smul,
    mul_inv_cancel₀ hQ_pos.ne', one_smul, sub_self]

private lemma contDiff_spatial_slice {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : EuclideanSpace ℝ (Fin n) → ℝ → F}
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (univ ×ˢ Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (fun x => v x t) := by
  have hmap : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) => (x, t)) :=
    contDiff_id.prodMk contDiff_const
  have hcomp : ContDiffOn ℝ ∞ (Function.uncurry v ∘ fun x => (x, t)) univ :=
    hv.comp hmap.contDiffOn (fun x _ => ⟨trivial, ht⟩)
  exact contDiffOn_univ.mp hcomp

private lemma contDiffOn_time_slice {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : EuclideanSpace ℝ (Fin n) → ℝ → F}
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (univ ×ˢ Ici 0))
    (x : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ ∞ (fun τ => v x τ) (Ici 0) := by
  have hmap : ContDiff ℝ ∞ (fun τ : ℝ => (x, τ)) := contDiff_const.prodMk contDiff_id
  exact hv.comp hmap.contDiffOn (fun τ hτ => ⟨trivial, hτ⟩)

private lemma fderiv_comp_sub_const {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin n) → F) (a : EuclideanSpace ℝ (Fin n)) (c : F)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y => f (y - a) + c) x = fderiv ℝ f (x - a) := by
  have h1 : (fun y => f (y - a) + c) = (fun y => f (y - a)) + fun _ => c := rfl
  rw [fderiv_add_const]
  exact fderiv_comp_sub a

private lemma gradient_comp_sub {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (a x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y => f (y - a)) x = gradient f (x - a) := by
  unfold gradient
  rw [fderiv_comp_sub a]

private lemma gradient_const_mul {n : ℕ}
    (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hf : DifferentiableAt ℝ f x) :
    gradient (fun y => c * f y) x = c • gradient f x := by
  unfold gradient
  have h : (fun y => c * f y) = c • f := rfl
  rw [h, fderiv_const_smul hf, map_smul]

private lemma iteratedFDeriv_comp_sub_aux {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → F) (a : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ k (fun y => f (y - a)) = fun x => iteratedFDeriv ℝ k f (x - a) := by
  induction k with
  | zero =>
    ext x m
    rfl
  | succ k ih =>
    ext x m
    simp only [iteratedFDeriv_succ_apply_left, ih]
    rw [fderiv_comp_sub a]

private lemma laplacian_comp_sub {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin n) → F) (a x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y => f (y - a)) x = Δ f (x - a) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_sub_aux]

private lemma laplacian_comp_sub_add_const {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin n) → F) (hf : ContDiff ℝ ∞ f)
    (a : EuclideanSpace ℝ (Fin n)) (c : F) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y => f (y - a) + c) x = Δ f (x - a) := by
  have h1 : ContDiffAt ℝ 2 (fun y => f (y - a)) x :=
    (contDiff_infty.mp (hf.comp (contDiff_id.sub contDiff_const)) 2).contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin n) => c) x := contDiffAt_const
  have hadd : (fun y => f (y - a) + c) = (fun y => f (y - a)) + (fun _ => c) := rfl
  rw [hadd, h1.laplacian_add h2, laplacian_const, Pi.zero_apply, add_zero, laplacian_comp_sub]

private lemma divergence_comp_sub_add_const {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a c x : EuclideanSpace ℝ (Fin n)) :
    divergence (fun y => v (y - a) + c) x = divergence v (x - a) := by
  unfold divergence
  rw [fderiv_comp_sub_const]

private lemma divergence_const_smul {n : ℕ} (α : ℝ)
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (hv : DifferentiableAt ℝ v x) :
    divergence (fun y => α • v y) x = α * divergence v x := by
  unfold divergence
  have h : (fun y => α • v y) = α • v := rfl
  rw [h, fderiv_const_smul hv]
  have hlm : (α • fderiv ℝ v x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).toLinearMap =
      α • (fderiv ℝ v x).toLinearMap := by
    ext y
    rfl
  rw [hlm, map_smul, smul_eq_mul]

private lemma derivWithin_time_scale {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : EuclideanSpace ℝ (Fin n) → ℝ → F}
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (univ ×ˢ Ici 0))
    {α : ℝ} (hα : 0 < α) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun τ => α • v x (α * τ)) (Ici 0) t =
      (α ^ 2) • derivWithin (fun τ => v x τ) (Ici 0) (α * t) := by
  have hslice := contDiffOn_time_slice hv x
  have hdiff_at : DifferentiableWithinAt ℝ (fun τ => v x τ) (Ici 0) (α * t) :=
    (hslice.differentiableOn (by simp)) (α * t) (mul_nonneg hα.le ht)
  have hhas : HasDerivWithinAt (fun τ => v x τ)
      (derivWithin (fun τ => v x τ) (Ici 0) (α * t)) (Ici 0) (α * t) :=
    hdiff_at.hasDerivWithinAt
  have hmul : HasDerivWithinAt (fun τ : ℝ => α * τ) α (Ici 0) t := by
    simpa using (hasDerivWithinAt_id t (Ici 0)).const_mul α
  have hcomp : HasDerivWithinAt (fun τ => v x (α * τ))
      (α • derivWithin (fun τ => v x τ) (Ici 0) (α * t)) (Ici 0) t :=
    hhas.scomp t hmul (fun τ hτ => mul_nonneg hα.le hτ)
  have hsmul : HasDerivWithinAt (fun τ => α • v x (α * τ))
      (α • (α • derivWithin (fun τ => v x τ) (Ici 0) (α * t))) (Ici 0) t :=
    hcomp.const_smul α
  have huniq : UniqueDiffWithinAt ℝ (Ici 0) t := uniqueDiffOn_Ici 0 t ht
  rw [hsmul.derivWithin huniq, smul_smul, sq]

private lemma derivWithin_galilean {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (univ ×ˢ Ici 0))
    (c x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun τ => v (x - τ • c) τ + c) (Ici 0) t =
      derivWithin (fun τ => v (x - t • c) τ) (Ici 0) t -
        fderiv ℝ (fun y => v y t) (x - t • c) c := by
  let S : Set (EuclideanSpace ℝ (Fin n) × ℝ) := univ ×ˢ Ici 0
  let p : EuclideanSpace ℝ (Fin n) × ℝ := (x - t • c, t)
  have hp : p ∈ S := ⟨trivial, ht⟩
  have hF_diff : DifferentiableWithinAt ℝ (Function.uncurry v) S p :=
    (hv.differentiableOn (by simp)) p hp
  let L := fderivWithin ℝ (Function.uncurry v) S p
  have hF_has : HasFDerivWithinAt (Function.uncurry v) L S p := hF_diff.hasFDerivWithinAt
  -- Identify L on purely spatial directions: L (w, 0) = fderiv (v · t) (x - t • c) w
  have hL_space : ∀ w : EuclideanSpace ℝ (Fin n),
      L (w, (0 : ℝ)) = fderiv ℝ (fun y => v y t) (x - t • c) w := by
    intro w
    let ιs : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × ℝ := fun y => (y, t)
    have hι : HasFDerivAt ιs
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) (x - t • c) :=
      (hasFDerivAt_id (x - t • c)).prodMk (hasFDerivAt_const t (x - t • c))
    have hmaps : Set.MapsTo ιs univ S := fun y _ => ⟨trivial, ht⟩
    have hc : HasFDerivWithinAt (Function.uncurry v ∘ ιs)
        (L.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) univ (x - t • c) :=
      hF_has.comp (x - t • c) hι.hasFDerivWithinAt hmaps
    have hce : HasFDerivAt (fun y => v y t)
        (L.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) (x - t • c) :=
      hasFDerivWithinAt_univ.mp hc
    rw [hce.fderiv]
    rfl
  -- Identify L on the purely temporal direction: L (0, 1) = derivWithin (v (x - t•c) ·) (Ici 0) t
  have hL_time : L (0, (1 : ℝ)) = derivWithin (fun τ => v (x - t • c) τ) (Ici 0) t := by
    let ιt : ℝ → EuclideanSpace ℝ (Fin n) × ℝ := fun τ => (x - t • c, τ)
    have hι : HasDerivWithinAt ιt ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) (Ici 0) t :=
      (hasDerivWithinAt_const t (Ici 0) (x - t • c)).prodMk (hasDerivWithinAt_id t (Ici 0))
    have hmaps : Set.MapsTo ιt (Ici 0) S := fun τ hτ => ⟨trivial, hτ⟩
    have hc0 : HasDerivWithinAt (Function.uncurry v ∘ ιt)
        ((L.comp (ContinuousLinearMap.toSpanSingleton ℝ ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)))) 1)
        (Ici 0) t :=
      (hF_has.comp t hι.hasFDerivWithinAt hmaps).hasDerivWithinAt
    have hder : (L.comp (ContinuousLinearMap.toSpanSingleton ℝ ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)))) 1 =
        L (0, (1 : ℝ)) := by simp
    rw [hder] at hc0
    exact (hc0.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm
  -- Differentiate τ ↦ (x - τ • c, τ)
  let g : ℝ → EuclideanSpace ℝ (Fin n) × ℝ := fun τ => (x - τ • c, τ)
  have hg : HasDerivWithinAt g (-c, (1 : ℝ)) (Ici 0) t := by
    have hsc : HasDerivWithinAt (fun τ : ℝ => τ • c) ((1 : ℝ) • c) (Ici 0) t :=
      (hasDerivWithinAt_id t (Ici 0)).smul_const c
    have hsub : HasDerivWithinAt (fun τ : ℝ => x - τ • c) (0 - (1 : ℝ) • c) (Ici 0) t :=
      (hasDerivWithinAt_const t (Ici 0) x).sub hsc
    have h1 : HasDerivWithinAt (fun τ : ℝ => x - τ • c) (-c) (Ici 0) t := by
      rwa [zero_sub, one_smul] at hsub
    exact h1.prodMk (hasDerivWithinAt_id t (Ici 0))
  have hmaps_g : Set.MapsTo g (Ici 0) S := fun τ hτ => ⟨trivial, hτ⟩
  have hF_has_g : HasFDerivWithinAt (Function.uncurry v) L S (g t) := hF_has
  have hc0 : HasDerivWithinAt (Function.uncurry v ∘ g)
      ((L.comp (ContinuousLinearMap.toSpanSingleton ℝ (-c, (1 : ℝ)))) 1) (Ici 0) t :=
    (hF_has_g.comp t hg.hasFDerivWithinAt hmaps_g).hasDerivWithinAt
  have hder_g : (L.comp (ContinuousLinearMap.toSpanSingleton ℝ (-c, (1 : ℝ)))) 1 =
      L (-c, (1 : ℝ)) := by simp
  rw [hder_g] at hc0
  have hcomp : HasDerivWithinAt (fun τ => v (x - τ • c) τ + c) (L (-c, (1 : ℝ))) (Ici 0) t := by
    have ha := hc0.add_const c
    exact ha
  rw [hcomp.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  have hsplit : (-c, (1 : ℝ)) = ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) - (c, (0 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_sub, hL_time, hL_space c]

/-! ### Symmetry 1: Viscosity scaling for 3D NSE -/

private lemma isNSESolution_scale {ν : ℝ} (hν : 0 < ν)
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hsol : IsNSESolution 1 (fun x => ν⁻¹ • u₀ x) v p) :
    IsNSESolution ν u₀ (fun x t => ν • v x (ν * t)) (fun x t => ν ^ 2 * p x (ν * t)) := by
  have hmap : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => (z.1, ν * z.2)) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  refine
    { pde := fun x t ht => ?_
      div_free := fun x t ht => ?_
      initial := fun x => ?_
      velocity_smooth := ?_
      pressure_smooth := ?_
      velocity_periodic := fun t ht x i => ?_
      pressure_periodic := fun t ht x i => ?_ }
  · have hνt : 0 ≤ ν * t := mul_nonneg hν.le ht
    have hv_slice : ContDiff ℝ ∞ (fun y => v y (ν * t)) :=
      contDiff_spatial_slice hsol.velocity_smooth hνt
    have hp_slice : ContDiff ℝ ∞ (fun y => p y (ν * t)) :=
      contDiff_spatial_slice hsol.pressure_smooth hνt
    have hdt := derivWithin_time_scale hsol.velocity_smooth hν x ht
    have hadv : fderiv ℝ (fun y => ν • v y (ν * t)) x (ν • v x (ν * t)) =
        (ν ^ 2) • fderiv ℝ (fun y => v y (ν * t)) x (v x (ν * t)) := by
      have h : (fun y => ν • v y (ν * t)) = ν • (fun y => v y (ν * t)) := rfl
      rw [h, fderiv_const_smul (hv_slice.differentiable (by simp) x)]
      simp [smul_smul, sq]
    have hgrad : gradient (fun y => ν ^ 2 * p y (ν * t)) x =
        (ν ^ 2) • gradient (fun y => p y (ν * t)) x :=
      gradient_const_mul (ν ^ 2) (fun y => p y (ν * t)) x (hp_slice.differentiable (by simp) x)
    have hlap : Δ (fun y => ν • v y (ν * t)) x = ν • Δ (fun y => v y (ν * t)) x := by
      have h : (fun y => ν • v y (ν * t)) = ν • (fun y => v y (ν * t)) := rfl
      rw [h]
      exact laplacian_smul ν ((contDiff_infty.mp hv_slice 2).contDiffAt)
    have hpde := hsol.pde x (ν * t) hνt
    rw [one_smul] at hpde
    rw [hdt, hadv, hgrad, hlap, smul_smul, ← sq, ← smul_add, ← smul_add, hpde]
  · have hνt : 0 ≤ ν * t := mul_nonneg hν.le ht
    have hv_slice : ContDiff ℝ ∞ (fun y => v y (ν * t)) :=
      contDiff_spatial_slice hsol.velocity_smooth hνt
    rw [divergence_const_smul ν _ x (hv_slice.differentiable (by simp) x),
      hsol.div_free x (ν * t) hνt, mul_zero]
  · simp [hsol.initial x, smul_smul, mul_inv_cancel₀ hν.ne']
  · have hcomp : ContDiffOn ℝ ∞ (Function.uncurry v ∘ fun z : EuclideanSpace ℝ (Fin 3) × ℝ =>
        (z.1, ν * z.2)) (univ ×ˢ Ici 0) :=
      hsol.velocity_smooth.comp hmap.contDiffOn (fun z hz => ⟨trivial, mul_nonneg hν.le hz.2⟩)
    exact (contDiffOn_const (c := ν)).smul hcomp
  · have hcomp : ContDiffOn ℝ ∞ (Function.uncurry p ∘ fun z : EuclideanSpace ℝ (Fin 3) × ℝ =>
        (z.1, ν * z.2)) (univ ×ˢ Ici 0) :=
      hsol.pressure_smooth.comp hmap.contDiffOn (fun z hz => ⟨trivial, mul_nonneg hν.le hz.2⟩)
    exact (contDiffOn_const (c := ν ^ 2)).mul hcomp
  · exact congrArg (ν • ·) (hsol.velocity_periodic (ν * t) (mul_nonneg hν.le ht) x i)
  · exact congrArg (ν ^ 2 * ·) (hsol.pressure_periodic (ν * t) (mul_nonneg hν.le ht) x i)

private lemma isNSESolution_unscale {ν : ℝ} (hν : 0 < ν)
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hsol : IsNSESolution ν u₀ v p) :
    IsNSESolution 1 (fun x => ν⁻¹ • u₀ x)
      (fun x t => ν⁻¹ • v x (ν⁻¹ * t)) (fun x t => (ν⁻¹) ^ 2 * p x (ν⁻¹ * t)) := by
  have hνi : 0 < ν⁻¹ := inv_pos.mpr hν
  have hmap : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => (z.1, ν⁻¹ * z.2)) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  refine
    { pde := fun x t ht => ?_
      div_free := fun x t ht => ?_
      initial := fun x => ?_
      velocity_smooth := ?_
      pressure_smooth := ?_
      velocity_periodic := fun t ht x i => ?_
      pressure_periodic := fun t ht x i => ?_ }
  · have hνt : 0 ≤ ν⁻¹ * t := mul_nonneg hνi.le ht
    have hv_slice : ContDiff ℝ ∞ (fun y => v y (ν⁻¹ * t)) :=
      contDiff_spatial_slice hsol.velocity_smooth hνt
    have hp_slice : ContDiff ℝ ∞ (fun y => p y (ν⁻¹ * t)) :=
      contDiff_spatial_slice hsol.pressure_smooth hνt
    have hdt := derivWithin_time_scale hsol.velocity_smooth hνi x ht
    have hadv : fderiv ℝ (fun y => ν⁻¹ • v y (ν⁻¹ * t)) x (ν⁻¹ • v x (ν⁻¹ * t)) =
        (ν⁻¹ ^ 2) • fderiv ℝ (fun y => v y (ν⁻¹ * t)) x (v x (ν⁻¹ * t)) := by
      have h : (fun y => ν⁻¹ • v y (ν⁻¹ * t)) = ν⁻¹ • (fun y => v y (ν⁻¹ * t)) := rfl
      rw [h, fderiv_const_smul (hv_slice.differentiable (by simp) x)]
      simp [smul_smul, sq]
    have hgrad : gradient (fun y => (ν⁻¹) ^ 2 * p y (ν⁻¹ * t)) x =
        ((ν⁻¹) ^ 2) • gradient (fun y => p y (ν⁻¹ * t)) x :=
      gradient_const_mul ((ν⁻¹) ^ 2) (fun y => p y (ν⁻¹ * t)) x
        (hp_slice.differentiable (by simp) x)
    have hlap : Δ (fun y => ν⁻¹ • v y (ν⁻¹ * t)) x = ν⁻¹ • Δ (fun y => v y (ν⁻¹ * t)) x := by
      have h : (fun y => ν⁻¹ • v y (ν⁻¹ * t)) = ν⁻¹ • (fun y => v y (ν⁻¹ * t)) := rfl
      rw [h]
      exact laplacian_smul ν⁻¹ ((contDiff_infty.mp hv_slice 2).contDiffAt)
    have hpde := hsol.pde x (ν⁻¹ * t) hνt
    rw [hdt, hadv, hgrad, one_smul, hlap, ← smul_add, ← smul_add, hpde, smul_smul]
    have hcoef : ν⁻¹ ^ 2 * ν = ν⁻¹ := by
      field_simp [hν.ne']
    rw [hcoef]
  · have hνt : 0 ≤ ν⁻¹ * t := mul_nonneg hνi.le ht
    have hv_slice : ContDiff ℝ ∞ (fun y => v y (ν⁻¹ * t)) :=
      contDiff_spatial_slice hsol.velocity_smooth hνt
    rw [divergence_const_smul ν⁻¹ _ x (hv_slice.differentiable (by simp) x),
      hsol.div_free x (ν⁻¹ * t) hνt, mul_zero]
  · simp [hsol.initial x]
  · have hcomp : ContDiffOn ℝ ∞ (Function.uncurry v ∘ fun z : EuclideanSpace ℝ (Fin 3) × ℝ =>
        (z.1, ν⁻¹ * z.2)) (univ ×ˢ Ici 0) :=
      hsol.velocity_smooth.comp hmap.contDiffOn (fun z hz => ⟨trivial, mul_nonneg hνi.le hz.2⟩)
    exact (contDiffOn_const (c := ν⁻¹)).smul hcomp
  · have hcomp : ContDiffOn ℝ ∞ (Function.uncurry p ∘ fun z : EuclideanSpace ℝ (Fin 3) × ℝ =>
        (z.1, ν⁻¹ * z.2)) (univ ×ˢ Ici 0) :=
      hsol.pressure_smooth.comp hmap.contDiffOn (fun z hz => ⟨trivial, mul_nonneg hνi.le hz.2⟩)
    exact (contDiffOn_const (c := (ν⁻¹) ^ 2)).mul hcomp
  · exact congrArg (ν⁻¹ • ·) (hsol.velocity_periodic (ν⁻¹ * t) (mul_nonneg hνi.le ht) x i)
  · exact congrArg ((ν⁻¹) ^ 2 * ·) (hsol.pressure_periodic (ν⁻¹ * t) (mul_nonneg hνi.le ht) x i)

/-! ### Symmetry 2: Galilean boost for 3D NSE -/

private lemma isNSESolution_galilean {ν : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (c : EuclideanSpace ℝ (Fin 3))
    (hsol : IsNSESolution ν u₀ v p) :
    IsNSESolution ν (fun x => u₀ x + c)
      (fun x t => v (x - t • c) t + c) (fun x t => p (x - t • c) t) := by
  have hmap : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => (z.1 - z.2 • c, z.2)) :=
    (contDiff_fst.sub (contDiff_snd.smul contDiff_const)).prodMk contDiff_snd
  refine
    { pde := fun x t ht => ?_
      div_free := fun x t ht => ?_
      initial := fun x => ?_
      velocity_smooth := ?_
      pressure_smooth := ?_
      velocity_periodic := fun t ht x i => ?_
      pressure_periodic := fun t ht x i => ?_ }
  · have hv_slice : ContDiff ℝ ∞ (fun y => v y t) :=
      contDiff_spatial_slice hsol.velocity_smooth ht
    have hdt := derivWithin_galilean hsol.velocity_smooth c x ht
    have hadv : fderiv ℝ (fun y => v (y - t • c) t + c) x (v (x - t • c) t + c) =
        fderiv ℝ (fun y => v y t) (x - t • c) (v (x - t • c) t) +
          fderiv ℝ (fun y => v y t) (x - t • c) c := by
      rw [fderiv_comp_sub_const (fun y => v y t) (t • c) c x, map_add]
    have hgrad : gradient (fun y => p (y - t • c) t) x = gradient (fun y => p y t) (x - t • c) :=
      gradient_comp_sub (fun y => p y t) (t • c) x
    have hlap : Δ (fun y => v (y - t • c) t + c) x = Δ (fun y => v y t) (x - t • c) :=
      laplacian_comp_sub_add_const (fun y => v y t) hv_slice (t • c) c x
    have hpde := hsol.pde (x - t • c) t ht
    rw [hdt, hadv, hgrad, hlap]
    have hcancel :
        derivWithin (fun τ => v (x - t • c) τ) (Ici 0) t -
          fderiv ℝ (fun y => v y t) (x - t • c) c +
        (fderiv ℝ (fun y => v y t) (x - t • c) (v (x - t • c) t) +
          fderiv ℝ (fun y => v y t) (x - t • c) c) +
        gradient (fun y => p y t) (x - t • c) =
        derivWithin (fun τ => v (x - t • c) τ) (Ici 0) t +
          fderiv ℝ (fun y => v y t) (x - t • c) (v (x - t • c) t) +
          gradient (fun y => p y t) (x - t • c) := by
      abel
    rw [hcancel, hpde]
  · rw [divergence_comp_sub_add_const (fun y => v y t) (t • c) c x, hsol.div_free (x - t • c) t ht]
  · simp [hsol.initial x]
  · have hcomp : ContDiffOn ℝ ∞ (Function.uncurry v ∘
        fun z : EuclideanSpace ℝ (Fin 3) × ℝ => (z.1 - z.2 • c, z.2)) (univ ×ˢ Ici 0) :=
      hsol.velocity_smooth.comp hmap.contDiffOn (fun z hz => ⟨trivial, hz.2⟩)
    exact hcomp.add (contDiffOn_const (c := c))
  · exact hsol.pressure_smooth.comp hmap.contDiffOn (fun z hz => ⟨trivial, hz.2⟩)
  · have hper := hsol.velocity_periodic t ht (x - t • c) i
    have heq : x + EuclideanSpace.single i (2 * Real.pi) - t • c =
        (x - t • c) + EuclideanSpace.single i (2 * Real.pi) := by abel
    dsimp only at hper ⊢
    rw [heq, hper]
  · have hper := hsol.pressure_periodic t ht (x - t • c) i
    have heq : x + EuclideanSpace.single i (2 * Real.pi) - t • c =
        (x - t • c) + EuclideanSpace.single i (2 * Real.pi) := by abel
    dsimp only at hper ⊢
    rw [heq, hper]

/-! ### Symmetry 3: Galilean boost for 2D KSE -/

private lemma isKSESolution_galilean {lam : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    (c : EuclideanSpace ℝ (Fin 2))
    (hsol : IsKSESolution lam u₀ u) :
    IsKSESolution lam (fun x => u₀ x + c) (fun x t => u (x - t • c) t + c) := by
  have hmap : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => (z.1 - z.2 • c, z.2)) :=
    (contDiff_fst.sub (contDiff_snd.smul contDiff_const)).prodMk contDiff_snd
  refine
    { pde := fun x t ht => ?_
      initial := fun x => ?_
      smooth := ?_
      periodic := fun t ht x i => ?_ }
  · have hu_slice : ContDiff ℝ ∞ (fun y => u y t) :=
      contDiff_spatial_slice hsol.smooth ht
    have hdt := derivWithin_galilean hsol.smooth c x ht
    have hadv : fderiv ℝ (fun y => u (y - t • c) t + c) x (u (x - t • c) t + c) =
        fderiv ℝ (fun y => u y t) (x - t • c) (u (x - t • c) t) +
          fderiv ℝ (fun y => u y t) (x - t • c) c := by
      rw [fderiv_comp_sub_const (fun y => u y t) (t • c) c x, map_add]
    have hlap_fun : Δ (fun y => u (y - t • c) t + c) =
        fun y => Δ (fun z => u z t) (y - t • c) := by
      funext y
      exact laplacian_comp_sub_add_const (fun z => u z t) hu_slice (t • c) c y
    have hlap : Δ (fun y => u (y - t • c) t + c) x = Δ (fun z => u z t) (x - t • c) :=
      congrFun hlap_fun x
    have hbilap : Δ (Δ (fun y => u (y - t • c) t + c)) x =
        Δ (Δ (fun z => u z t)) (x - t • c) := by
      rw [hlap_fun]
      exact laplacian_comp_sub (Δ (fun z => u z t)) (t • c) x
    have hpde := hsol.pde (x - t • c) t ht
    rw [hdt, hadv, hlap, hbilap]
    have hcancel :
        derivWithin (fun τ => u (x - t • c) τ) (Ici 0) t -
          fderiv ℝ (fun y => u y t) (x - t • c) c +
        (fderiv ℝ (fun y => u y t) (x - t • c) (u (x - t • c) t) +
          fderiv ℝ (fun y => u y t) (x - t • c) c) +
        lam • Δ (fun z => u z t) (x - t • c) +
        Δ (Δ (fun z => u z t)) (x - t • c) =
        derivWithin (fun τ => u (x - t • c) τ) (Ici 0) t +
          fderiv ℝ (fun y => u y t) (x - t • c) (u (x - t • c) t) +
          lam • Δ (fun z => u z t) (x - t • c) +
          Δ (Δ (fun z => u z t)) (x - t • c) := by
      abel
    rw [hcancel, hpde]
  · simp [hsol.initial x]
  · have hcomp : ContDiffOn ℝ ∞ (Function.uncurry u ∘
        fun z : EuclideanSpace ℝ (Fin 2) × ℝ => (z.1 - z.2 • c, z.2)) (univ ×ˢ Ici 0) :=
      hsol.smooth.comp hmap.contDiffOn (fun z hz => ⟨trivial, hz.2⟩)
    exact hcomp.add (contDiffOn_const (c := c))
  · have hper := hsol.periodic t ht (x - t • c) i
    have heq : x + EuclideanSpace.single i (2 * Real.pi) - t • c =
        (x - t • c) + EuclideanSpace.single i (2 * Real.pi) := by abel
    dsimp only at hper ⊢
    rw [heq, hper]

/-! ### Hypotheses and main reduction theorem -/

/-- Global well-posedness of the unforced 3D Navier–Stokes equations on `𝕋³` with unit viscosity
(`ν = 1`) and zero spatial mean initial velocity on `[0, 2π]³`. -/
def H1 : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
    ContDiff ℝ ∞ u₀ → (∀ x, divergence u₀ x = 0) → IsTorusPeriodic u₀ →
    (∫ x in {y : EuclideanSpace ℝ (Fin 3) | ∀ i, y i ∈ Set.Icc 0 (2 * Real.pi)}, u₀ x) = 0 →
      (∃ v p, IsNSESolution 1 u₀ v p) ∧
      ∀ v₁ p₁ v₂ p₂, IsNSESolution 1 u₀ v₁ p₁ → IsNSESolution 1 u₀ v₂ p₂ →
        ∀ x, ∀ t ≥ 0, v₁ x t = v₂ x t

/-- Global well-posedness of the 2D Kuramoto–Sivashinsky equation on `𝕋²` for initial data with
zero spatial mean on `[0, 2π]²`. -/
def H2 : Prop :=
  ∀ lam : ℝ, 0 ≤ lam → ∀ u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
    ContDiff ℝ ∞ u₀ → IsTorusPeriodic u₀ →
    (∫ x in {y : EuclideanSpace ℝ (Fin 2) | ∀ i, y i ∈ Set.Icc 0 (2 * Real.pi)}, u₀ x) = 0 →
      (∃ u, IsKSESolution lam u₀ u) ∧
      ∀ u₁ u₂, IsKSESolution lam u₀ u₁ → IsKSESolution lam u₀ u₂ →
        ∀ x, ∀ t ≥ 0, u₁ x t = u₂ x t

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2510_02761.main := by
  intro hNSE hKSE
  constructor
  · -- Part 1: 3D NSE global well-posedness via viscosity normalization + Galilean boost
    intro ν hν u₀ hu₀ hdiv hper
    let w₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => ν⁻¹ • u₀ x
    have hw₀_smooth : ContDiff ℝ ∞ w₀ := (contDiff_const (c := ν⁻¹)).smul hu₀
    have hw₀_div : ∀ x, divergence w₀ x = 0 := fun x => by
      rw [divergence_const_smul ν⁻¹ u₀ x (hu₀.differentiable (by simp) x), hdiv x, mul_zero]
    have hw₀_per : IsTorusPeriodic w₀ := fun x i => congrArg (ν⁻¹ • ·) (hper x i)
    obtain ⟨c, hc⟩ := exists_zero_mean_shift w₀ hw₀_smooth
    let w0z : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => w₀ x - c
    have hw0z_smooth : ContDiff ℝ ∞ w0z := hw₀_smooth.sub contDiff_const
    have hw0z_div : ∀ x, divergence w0z x = 0 := fun x => by
      have heq : w0z = fun y => w₀ (y - 0) + (-c) := by funext y; simp [w0z, sub_eq_add_neg]
      rw [heq, divergence_comp_sub_add_const w₀ 0 (-c) x, sub_zero, hw₀_div x]
    have hw0z_per : IsTorusPeriodic w0z := fun x i => by
      dsimp only [w0z]
      rw [hw₀_per x i]
    obtain ⟨⟨vz, pz, hvz⟩, huniq⟩ := hNSE w0z hw0z_smooth hw0z_div hw0z_per hc
    constructor
    · -- Existence: Galilean boost back by +c, then rescale viscosity from 1 to ν
      have hboost : IsNSESolution 1 w₀ (fun x t => vz (x - t • c) t + c)
          (fun x t => pz (x - t • c) t) := by
        have hinit : (fun x => w0z x + c) = w₀ := by funext x; simp [w0z]
        rw [← hinit]
        exact isNSESolution_galilean c hvz
      exact ⟨_, _, isNSESolution_scale hν hboost⟩
    · -- Uniqueness: unscale to ν = 1, Galilean boost by -c, apply huniq
      intro v₁ p₁ v₂ p₂ h1 h2 x t ht
      have hu1 := isNSESolution_unscale hν h1
      have hu2 := isNSESolution_unscale hν h2
      have hb1 : IsNSESolution 1 w0z
          (fun y s => ν⁻¹ • v₁ (y - s • (-c)) (ν⁻¹ * s) + (-c))
          (fun y s => (ν⁻¹) ^ 2 * p₁ (y - s • (-c)) (ν⁻¹ * s)) := by
        have hinit : (fun y => ν⁻¹ • u₀ y + (-c)) = w0z := by
          funext y; simp [w0z, w₀, sub_eq_add_neg]
        rw [← hinit]
        exact isNSESolution_galilean (-c) hu1
      have hb2 : IsNSESolution 1 w0z
          (fun y s => ν⁻¹ • v₂ (y - s • (-c)) (ν⁻¹ * s) + (-c))
          (fun y s => (ν⁻¹) ^ 2 * p₂ (y - s • (-c)) (ν⁻¹ * s)) := by
        have hinit : (fun y => ν⁻¹ • u₀ y + (-c)) = w0z := by
          funext y; simp [w0z, w₀, sub_eq_add_neg]
        rw [← hinit]
        exact isNSESolution_galilean (-c) hu2
      have heq := huniq _ _ _ _ hb1 hb2 (x - (ν * t) • c) (ν * t) (mul_nonneg hν.le ht)
      have harg : x - (ν * t) • c - (ν * t) • (-c) = x := by
        rw [smul_neg, sub_neg_eq_add, sub_add_cancel]
      have htarg : ν⁻¹ * (ν * t) = t := by field_simp [hν.ne']
      rw [harg, htarg] at heq
      have hsmul : ν⁻¹ • v₁ x t = ν⁻¹ • v₂ x t := add_right_cancel heq
      have h := congrArg (ν • ·) hsmul
      simpa [smul_smul, mul_inv_cancel₀ hν.ne'] using h
  · -- Part 2: 2D KSE global well-posedness via Galilean boost
    intro lam hlam u₀ hu₀ hper
    obtain ⟨c, hc⟩ := exists_zero_mean_shift u₀ hu₀
    let u0z : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x => u₀ x - c
    have hu0z_smooth : ContDiff ℝ ∞ u0z := hu₀.sub contDiff_const
    have hu0z_per : IsTorusPeriodic u0z := fun x i => by
      dsimp only [u0z]
      rw [hper x i]
    obtain ⟨⟨uz, huz⟩, huniq⟩ := hKSE lam hlam u0z hu0z_smooth hu0z_per hc
    constructor
    · have hboost : IsKSESolution lam u₀ (fun x t => uz (x - t • c) t + c) := by
        have hinit : (fun x => u0z x + c) = u₀ := by funext x; simp [u0z]
        rw [← hinit]
        exact isKSESolution_galilean c huz
      exact ⟨_, hboost⟩
    · intro u₁ u₂ h1 h2 x t ht
      have hb1 : IsKSESolution lam u0z (fun y s => u₁ (y - s • (-c)) s + (-c)) := by
        have hinit : (fun y => u₀ y + (-c)) = u0z := by funext y; simp [u0z, sub_eq_add_neg]
        rw [← hinit]
        exact isKSESolution_galilean (-c) h1
      have hb2 : IsKSESolution lam u0z (fun y s => u₂ (y - s • (-c)) s + (-c)) := by
        have hinit : (fun y => u₀ y + (-c)) = u0z := by funext y; simp [u0z, sub_eq_add_neg]
        rw [← hinit]
        exact isKSESolution_galilean (-c) h2
      have heq := huniq _ _ hb1 hb2 (x - t • c) t ht
      have harg : x - t • c - t • (-c) = x := by
        rw [smul_neg, sub_neg_eq_add, sub_add_cancel]
      rw [harg] at heq
      exact add_right_cancel heq

end OMA.R_arxiv_2510_02761_R1
