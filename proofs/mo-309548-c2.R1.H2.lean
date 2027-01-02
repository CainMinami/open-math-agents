import OMAReductions.R_mo_309548_c2_R1
import Mathlib

/-!
# An injective exponential chart of `G ⧸ H` has open image (`mo-309548-c2.R1.H2`)

Question: https://mathoverflow.net/questions/309548

Let `𝔪` be a complement of the Lie algebra `𝔥` of `H`. If `X ↦ exp X · H` is injective on `𝔪`, its
image is open in `G ⧸ H`. This is a standard consequence of Brouwer's invariance of domain; no novelty
is claimed. It does not settle the question, which asks whether the image is everything.

Proof. The exponential map is continuous, and it is injective on a small ball: in the chart at `1`
the rays solve `c' = w(c) Y` with `w` Lipschitz and `w(1) = id`, so the mean value inequality
recovers `Y` from the endpoint of the ray. Hence `(X, Y) ↦ exp X * exp Y` is a continuous injection
of `𝔪 × (small ball of 𝔥)` into `G`. This is an open subset of the model space of `G`, so the image
is open by invariance of domain. The quotient map is open and sends this image onto the chart.

Cartan's closed subgroup theorem is not needed. The proof does not use that `H` is closed or
connected, nor the `Ad`-invariance of `𝔪`.

Reused from other files of this project, with links at each place: invariance of domain (first
section) and continuity of the exponential map (second section, the proof of step `R1.H1`).
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2998431ea5c9d6c877b07ec9960e2a0ea760658a/proofs/mo-256728.lean#L8-L607 (via LTS Wiki)
section
/-! Brouwer fixed point theorem and invariance of domain -/

namespace IoD
open Set Metric MeasureTheory Filter Topology Function
open scoped NNReal RealInnerProductSpace BigOperators

abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/proofs/mo-104645.R1.H1.lean#L15-L66 (via LTS Wiki)
theorem determinant_integral_polynomial {m : ℕ}
    (A : Eucl m → Eucl m →L[ℝ] Eucl m) {K s : Set (Eucl m)}
    (hK : IsCompact K) (hsub : s ⊆ K) (hA : ContinuousOn A K) :
    ∃ p : Polynomial ℝ, ∀ t : ℝ, p.eval t =
      ∫ x in s, (ContinuousLinearMap.id ℝ (Eucl m) + t • A x).det := by
  classical
  let B := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let M (x : Eucl m) := LinearMap.toMatrix B B (A x : Eucl m →ₗ[ℝ] Eucl m)
  let P (x : Eucl m) : Polynomial ℝ :=
    (1 + (Polynomial.X : Polynomial ℝ) • (M x).map Polynomial.C).det
  have hcM : ContinuousOn M K := by
    let forget : (Eucl m →L[ℝ] Eucl m) →ₗ[ℝ] (Eucl m →ₗ[ℝ] Eucl m) :=
      { toFun := fun f => (f : Eucl m →ₗ[ℝ] Eucl m)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let L : (Eucl m →L[ℝ] Eucl m) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
      (LinearMap.toMatrix B B).toLinearMap.comp forget
    exact L.continuous_of_finiteDimensional.comp_continuousOn hA
  have coeff (k : ℕ) : ContinuousOn (fun x => (P x).coeff k) K := by
    simp only [P, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
    apply continuousOn_finsetSum
    intro I _
    exact (by fun_prop : Continuous (fun Z : Matrix (Fin m) (Fin m) ℝ =>
      (Z.submatrix (Subtype.val : I → Fin m) (Subtype.val : I → Fin m)).det)).comp_continuousOn hcM
  have degree (x : Eucl m) : (P x).natDegree < m + 1 := by
    apply Nat.lt_succ_of_le
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hempty : (Finset.univ : Finset (Fin m)).powersetCard k = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using hk)
    simp [P, Matrix.coeff_det_one_add_X_smul_eq_sum_minors, hempty]
  have eval (t : ℝ) (x : Eucl m) :
      (P x).eval t = (ContinuousLinearMap.id ℝ (Eucl m) + t • A x).det := by
    rw [← Polynomial.coe_evalRingHom]
    dsimp only [P]
    rw [RingHom.map_det]
    change _ = LinearMap.det (1 + t • (A x : Eucl m →ₗ[ℝ] Eucl m))
    rw [← LinearMap.det_toMatrix B]
    simp only [map_add, map_smul, LinearMap.toMatrix_one]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij] <;> exact mul_comm _ _
  refine ⟨∑ k ∈ Finset.range (m + 1),
    Polynomial.C (∫ x in s, (P x).coeff k) * Polynomial.X ^ k, fun t => ?_⟩
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  simp_rw [← eval, Polynomial.eval_eq_sum_range' (degree _) t]
  rw [integral_finsetSum]
  · simp_rw [integral_mul_const]
  · intro k _
    apply Integrable.mul_const
    exact (ContinuousOn.integrableOn_compact hK (coeff k)).mono_set hsub

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/proofs/mo-104645.R1.H1.lean#L68-L120 (via LTS Wiki)
theorem extend_zero_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E} {L : ℝ≥0} (hg : LipschitzOnWith L g (closedBall 0 1))
    (hzero : ∀ x, ‖x‖ = 1 → g x = 0) :
    ∃ f : E → E, LipschitzWith (2 * L) f ∧
      EqOn f g (closedBall 0 1) ∧ ∀ x, x ∉ ball 0 1 → f x = 0 := by
  classical
  let f (x : E) := if x ∈ closedBall (0 : E) 1 then g x else 0
  have same : EqOn f g (closedBall 0 1) := fun x hx => if_pos hx
  have outside : ∀ x, x ∉ ball (0 : E) 1 → f x = 0 := by
    intro x hx
    by_cases h : x ∈ closedBall (0 : E) 1
    · rw [same h]
      apply hzero
      simp only [mem_ball, mem_closedBall, dist_zero_right, not_lt] at *
      exact le_antisymm h hx
    · exact if_neg h
  have cross (x y : E) (hx : x ∈ closedBall (0 : E) 1)
      (hy : y ∉ closedBall (0 : E) 1) :
      dist (f x) (f y) ≤ ((2 * L : ℝ≥0) : ℝ) * dist x y := by
    have hy' : 1 < ‖y‖ := by simpa [not_le] using hy
    have hp : 0 < ‖y‖ := by linarith
    let z : E := ‖y‖⁻¹ • y
    have hz : ‖z‖ = 1 := by
      rw [show z = ‖y‖⁻¹ • y from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    have hyz : dist y z = ‖y‖ - 1 := by
      rw [dist_eq_norm, show y - z = (1 - ‖y‖⁻¹) • y by simp [z, sub_smul],
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hy'.le)),
        sub_mul, one_mul, inv_mul_cancel₀ hp.ne']
    have hnormx : ‖x‖ ≤ 1 := by simpa using hx
    have hd : dist y z ≤ dist x y := by
      rw [hyz, dist_comm x y, dist_eq_norm]
      linarith only [norm_sub_norm_le y x, hnormx]
    have hz' : z ∈ closedBall (0 : E) 1 := by simp [hz]
    rw [same hx, show f y = 0 from if_neg hy, ← hzero z hz]
    calc
      _ ≤ (L : ℝ) * dist x z := hg.dist_le_mul x hx z hz'
      _ ≤ _ := by
        push_cast
        rw [mul_comm (2 : ℝ) (L : ℝ), mul_assoc]
        apply mul_le_mul_of_nonneg_left _ L.2
        linarith only [dist_triangle x y z, hd]
  refine ⟨f, LipschitzWith.of_dist_le_mul fun x y => ?_, same, outside⟩
  by_cases hx : x ∈ closedBall (0 : E) 1
  · by_cases hy : y ∈ closedBall (0 : E) 1
    · rw [same hx, same hy]
      exact (hg.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right
        (by push_cast; linarith only [L.2]) dist_nonneg)
    · exact cross x y hx hy
  · by_cases hy : y ∈ closedBall (0 : E) 1
    · simpa only [dist_comm] using cross y x hy hx
    · simp only [f, if_neg hx, if_neg hy, dist_self]
      positivity

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/proofs/mo-104645.R1.H1.lean#L122-L243 (via LTS Wiki)
set_option maxHeartbeats 1500000 in
/-- N. V. Krylov's change-of-variables argument for the impossibility of a smooth
retraction of the closed unit ball onto its sphere. -/
theorem no_smooth_retraction {m : ℕ} (r : Eucl m → Eucl m)
    (hr : ∀ x ∈ closedBall (0 : Eucl m) 1, ContDiffAt ℝ 1 r x)
    (hnorm : ∀ x ∈ closedBall (0 : Eucl m) 1, ‖r x‖ = 1)
    (hfix : ∀ x, ‖x‖ = 1 → r x = x) : False := by
  let E := Eucl m
  let K := closedBall (0 : E) 1
  let s := ball (0 : E) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hs : MeasurableSet s := isOpen_ball.measurableSet
  have hsub : s ⊆ K := ball_subset_closedBall
  have zero_mem : (0 : E) ∈ K := by simp [K]
  have : Nontrivial E := nontrivial_of_ne (r 0) 0 (by
    intro he
    simpa [he] using hnorm 0 zero_mem)
  let g (x : E) := r x - x
  have hg (x : E) (hx : x ∈ K) : ContDiffAt ℝ 1 g x :=
    (hr x hx).sub contDiffAt_id
  obtain ⟨L, hL⟩ :=
    ContDiffOn.exists_lipschitzOnWith (fun x hx => (hg x hx).contDiffWithinAt)
      one_ne_zero (convex_closedBall (0 : E) 1) hK
  obtain ⟨f, hf, heq, hzero⟩ := extend_zero_ball hL (fun x hx => by simp [g, hfix x hx])
  let A := fderiv ℝ g
  let J := ContinuousLinearMap.id ℝ E
  have hA (x : E) (hx : x ∈ K) : ContinuousAt A x :=
    (hg x hx).continuousAt_fderiv one_ne_zero
  obtain ⟨p, hp⟩ := determinant_integral_polynomial A hK hsub
    (fun x hx => (hA x hx).continuousWithinAt)
  have hdet : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ K, 0 < (J + t • A x).det := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have hc : ContinuousAt (fun z : ℝ × E => (J + z.1 • A z.2).det) (0, x) := by
      exact ContinuousLinearMap.continuous_det.continuousAt.comp
        (continuousAt_const.add (continuousAt_fst.smul ((hA x hx).comp continuousAt_snd)))
    exact continuousAt_const.eventually_lt hc (by simp [J, ContinuousLinearMap.det])
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ * ((2 * L : ℝ≥0) : ℝ) < 1 := by
    apply (show ContinuousAt (fun t : ℝ => ‖t‖ * ((2 * L : ℝ≥0) : ℝ)) 0 by fun_prop).eventually_lt
      continuousAt_const
    simp
  have hvolume : ∀ᶠ t : ℝ in 𝓝 0, p.eval t = (volume : Measure E).real s := by
    filter_upwards [hdet, hsmall] with t ht ht'
    let φ (x : E) := x + t • f x
    let C : ℝ≥0 := ‖t‖₊ * (2 * L)
    let e := ContinuousLinearEquiv.refl ℝ E
    have hC : C < 1 := ht'
    have happrox : ApproximatesLinearOn φ (e : E →L[ℝ] E) univ C := by
      intro x _ y _
      change ‖x + t • f x - (y + t • f y) - (x - y)‖ ≤ (C : ℝ) * ‖x - y‖
      rw [show x + t • f x - (y + t • f y) - (x - y) = t • (f x - f y) by rw [smul_sub]; abel,
        norm_smul]
      simpa only [C, NNReal.coe_mul, coe_nnnorm, mul_assoc] using
        mul_le_mul_of_nonneg_left (lipschitzWith_iff_norm_sub_le.mp hf x y) (norm_nonneg t)
    have hthreshold : C < ‖(e.symm : E →L[ℝ] E)‖₊⁻¹ := by
      change C < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
      rwa [ContinuousLinearMap.nnnorm_id, inv_one]
    have hinj : Injective φ := Set.injOn_univ.mp (happrox.injOn (Or.inr hthreshold))
    have hsurj : Surjective φ := happrox.surjective (Or.inr hthreshold)
    have hφout (x : E) (hx : x ∉ s) : φ x = x := by simp [φ, hzero x hx]
    have image : φ '' s = s := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        by_contra hb
        have he : φ x = x := hinj (hφout (φ x) hb)
        exact hb (by rwa [he])
      · intro x hx
        obtain ⟨y, hy⟩ := hsurj x
        refine ⟨y, ?_, hy⟩
        by_contra hb
        rw [hφout y hb] at hy
        exact hb (hy ▸ hx)
    have hder (x : E) (hx : x ∈ s) : HasFDerivWithinAt φ (J + t • A x) s x := by
      apply HasFDerivAt.hasFDerivWithinAt
      apply ((hasFDerivAt_id x).add
        (((hg x (hsub hx)).differentiableAt one_ne_zero).hasFDerivAt.const_smul t)).congr_of_eventuallyEq
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      simp only [φ, heq (hsub hy), id_eq, Pi.smul_apply, Pi.add_apply]
    have hchange :=
      integral_image_eq_integral_abs_det_fderiv_smul volume hs hder hinj.injOn
        (fun _ : E => (1 : ℝ))
    rw [image] at hchange
    simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one] at hchange
    rw [hp t, hchange]
    exact setIntegral_congr_fun hs fun x hx => (abs_of_pos (ht x (hsub hx))).symm
  obtain ⟨ε, hε, hεvol⟩ := Metric.eventually_nhds_iff_ball.mp hvolume
  -- The change-of-variables identity near zero determines the whole polynomial.
  have poly : p = Polynomial.C ((volume : Measure E).real s) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ioo_infinite hε).mono fun t ht => ?_
    change p.eval t = (Polynomial.C ((volume : Measure E).real s)).eval t
    rw [Polynomial.eval_C]
    exact hεvol t (by simpa [mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2)
  have hsing (x : E) (hx : x ∈ s) : (J + (1 : ℝ) • A x).det = 0 := by
    have dr := ((hr x (hsub hx)).differentiableAt one_ne_zero).hasFDerivAt
    have hder : J + (1 : ℝ) • A x = fderiv ℝ r x := by
      have h := (dr.sub (hasFDerivAt_id x)).fderiv
      rw [one_smul, show A x = fderiv ℝ r x - J from h]
      abel
    rw [hder]
    have hfconst : (fun _ : E => (1 : ℝ)) =ᶠ[𝓝 x] fun y => ‖r y‖ ^ 2 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      simp [hnorm y (hsub hy)]
    have hz := (dr.norm_sq.congr_of_eventuallyEq hfconst).unique
      (hasFDerivAt_const (1 : ℝ) x)
    change LinearMap.det (fderiv ℝ r x : E →ₗ[ℝ] E) = 0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
    simp only [ne_eq, LinearMap.ker_eq_bot, LinearMap.injective_iff_surjective]
    intro hsurj
    obtain ⟨v, hv⟩ := hsurj (r x)
    have he := congrArg (fun l : E →L[ℝ] ℝ => l v) hz
    change (fderiv ℝ r x) v = r x at hv
    simp [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hv,
      hnorm x (hsub hx)] at he
  have hzero' : p.eval 1 = 0 := by
    rw [hp]
    calc
      _ = ∫ _ in s, (0 : ℝ) := setIntegral_congr_fun hs hsing
      _ = 0 := integral_zero _ _
  rw [poly, Polynomial.eval_C] at hzero'
  exact (ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume (0 : E) zero_lt_one))
    measure_ball_lt_top.ne).ne' hzero'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/proofs/mo-104645.R1.H1.lean#L245-L317 (via LTS Wiki)
set_option maxHeartbeats 1500000 in
theorem fixedPoint_unit_ball {m : ℕ} (f : Eucl m → Eucl m) (hf : Continuous f)
    (hbound : ∀ x ∈ closedBall (0 : Eucl m) 1, ‖f x‖ ≤ 1) :
    ∃ x, f x = x := by
  by_contra! hn
  let E := Eucl m
  let K := closedBall (0 : E) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hnK : K.Nonempty := ⟨0, by simp [K]⟩
  have cd : Continuous (fun x => dist (f x) x) := hf.dist continuous_id
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hnK cd.continuousOn
  let δ := dist (f x₀) x₀
  have hδ : 0 < δ := dist_pos.mpr (hn x₀)
  let ε := min (δ / 4) (1 / 2)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε₁ : ε ≤ 1 / 2 := min_le_right _ _
  have hεδ : ε ≤ δ / 4 := min_le_left _ _
  let f₀ (x : E) := (1 - ε) • f x
  have hf₀ : Continuous f₀ := by unfold f₀; fun_prop
  obtain ⟨g, hg, hclose, _⟩ := hf₀.exists_contDiff_approx 1
    (ε := fun _ => ε / 2) continuous_const (fun _ => by positivity)
  have hgNorm (x : E) (hx : x ∈ K) : ‖g x‖ ≤ 1 - ε / 2 := by
    have d := (hclose x).le
    rw [dist_eq_norm] at d
    have hfx : ‖f₀ x‖ ≤ 1 - ε := by
      rw [show ‖f₀ x‖ = (1 - ε) * ‖f x‖ by
        simp only [f₀, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - ε)]]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hbound x hx) (by linarith : 0 ≤ 1 - ε)
    calc
      ‖g x‖ = ‖g x - f₀ x + f₀ x‖ := by rw [sub_add_cancel]
      _ ≤ ‖g x - f₀ x‖ + ‖f₀ x‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [d, hfx]
  have hgNe (x : E) (hx : x ∈ K) : g x ≠ x := by
    have step : dist (f₀ x) (f x) ≤ ε := by
      rw [dist_eq_norm, show f₀ x - f x = (-ε) • f x by
        change (1 - ε) • f x - f x = (-ε) • f x
        rw [sub_smul, one_smul, neg_smul]
        abel, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos hε]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hbound x hx) hε.le
    have close := dist_triangle (g x) (f₀ x) (f x)
    intro eq
    rw [eq, dist_comm x (f x)] at close
    have hcl := hclose x
    rw [eq] at hcl
    have hle : δ ≤ dist (f x) x := hmin hx
    linarith only [hcl, step, close, hle, hεδ, hδ]
  let bump : ContDiffBump (0 : E) := ⟨1 - ε / 2, 1, by linarith, by linarith⟩
  let v (x : E) := x - bump x • g x
  have hv : ContDiff ℝ 1 v := contDiff_id.sub (bump.contDiff.smul hg)
  have hne (x : E) (hx : x ∈ K) : v x ≠ 0 := by
    by_cases h : x ∈ closedBall (0 : E) bump.rIn
    · change x - bump x • g x ≠ 0
      rw [bump.one_of_mem_closedBall h, one_smul]
      exact sub_ne_zero.mpr (hgNe x hx).symm
    · have hlt : 1 - ε / 2 < ‖x‖ := by simpa [bump, not_le] using h
      have hb : ‖bump x • g x‖ ≤ 1 - ε / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg bump.nonneg]
        calc
          _ ≤ 1 * ‖g x‖ := mul_le_mul_of_nonneg_right bump.le_one (norm_nonneg _)
          _ ≤ _ := by simpa using hgNorm x hx
      exact sub_ne_zero.mpr fun eq => (hlt.not_ge (eq ▸ hb))
  let r (x : E) := ‖v x‖⁻¹ • v x
  apply no_smooth_retraction r
  · intro x hx
    exact (((contDiffAt_norm ℝ (hne x hx)).comp x hv.contDiffAt).inv
      (norm_ne_zero_iff.mpr (hne x hx))).smul hv.contDiffAt
  · intro x hx
    have hp := norm_pos_iff.mpr (hne x hx)
    simp only [r, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  · intro x hx
    have hz : bump x = 0 := bump.zero_of_le_dist (by simp [bump, hx])
    simp [r, v, hz, hx]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/reductions/PoincareConjecture.poincare_conjecture.R1.H3.R2.H1.R1.H1.R1.H1.R1.H2.R1.lean#L45-L68 (via LTS Wiki)
theorem radial_push {n : ℕ} (c y : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (hε : 0 < ε)
    (hy : y ≠ c) :
    ‖(c + max (ε / ‖y - c‖) 1 • (y - c)) - y‖ ≤ ε ∧
      ((c + max (ε / ‖y - c‖) 1 • (y - c)) = y ∧ ε ≤ ‖y - c‖ ∨
        (c + max (ε / ‖y - c‖) 1 • (y - c)) ∈ sphere c ε) := by
  have hn : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  by_cases h : ε ≤ ‖y - c‖
  · have hm : max (ε / ‖y - c‖) 1 = 1 := max_eq_right ((div_le_one hn).2 h)
    have e : c + (y - c) = y := by abel
    rw [hm, one_smul, e, sub_self, norm_zero]
    exact ⟨hε.le, Or.inl ⟨rfl, h⟩⟩
  · have h : ‖y - c‖ < ε := not_le.1 h
    have h1 : 1 ≤ ε / ‖y - c‖ := (one_le_div hn).2 h.le
    have hm : max (ε / ‖y - c‖) 1 = ε / ‖y - c‖ := max_eq_left h1
    rw [hm]
    have e1 : c + (ε / ‖y - c‖) • (y - c) - y = (ε / ‖y - c‖ - 1) • (y - c) := by
      rw [sub_smul, one_smul]; abel
    have e2 : c + (ε / ‖y - c‖) • (y - c) - c = (ε / ‖y - c‖) • (y - c) := by abel
    refine ⟨?_, Or.inr ?_⟩
    · rw [e1, norm_smul, Real.norm_of_nonneg (by linarith), sub_mul,
        div_mul_cancel₀ _ hn.ne', one_mul]
      linarith
    · rw [mem_sphere, dist_eq_norm, e2, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hn.ne']

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/reductions/PoincareConjecture.poincare_conjecture.R1.H3.R2.H1.R1.H1.R1.H1.R1.H2.R1.lean#L73-L236 (via LTS Wiki)
theorem center_mem_interior {n : ℕ} [NeZero n]
    (hB : ∀ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContinuousOn g (closedBall 0 1) → MapsTo g (closedBall 0 1) (closedBall 0 1) →
        ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g x = x)
    (hA : ∀ (K : Set (EuclideanSpace ℝ (Fin n)))
      (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      IsCompact K → Continuous G → ∀ η : ℝ, 0 < η →
        ∃ G' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          Differentiable ℝ G' ∧ ∀ y ∈ K, ‖G' y - G y‖ < η)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf : ContinuousOn f (closedBall 0 1)) (hinj : InjOn f (closedBall 0 1)) :
    f 0 ∈ interior (f '' closedBall 0 1) := by
  classical
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
    infer_instance
  have hBc : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := isCompact_closedBall 0 1
  have hSc : IsCompact (f '' closedBall 0 1) := hBc.image_of_continuousOn hf
  -- Step 1: a continuous global extension `G` of the inverse of `f`.
  obtain ⟨G, hG⟩ : ∃ G : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)),
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, G (f x) = x := by
    have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      isCompact_iff_compactSpace.1 hBc
    let e : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ (f '' closedBall 0 1) :=
      hinj.bijOn_image.equiv f
    have he : Continuous e := Continuous.subtype_mk hf.domRestrict _
    let h := he.homeoOfEquivCompactToT2
    let inv : C(f '' closedBall 0 1, EuclideanSpace ℝ (Fin n)) :=
      ⟨fun y => ((h.symm y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
        EuclideanSpace ℝ (Fin n)), continuous_subtype_val.comp h.symm.continuous⟩
    obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hSc.isClosed inv
    refine ⟨g, fun x hx => ?_⟩
    have h1 : g (f x) = inv ⟨f x, mem_image_of_mem f hx⟩ := by
      rw [← hg]; rfl
    rw [h1]
    have h2 : h ⟨x, hx⟩ = ⟨f x, mem_image_of_mem f hx⟩ := Subtype.ext rfl
    show ((h.symm ⟨f x, mem_image_of_mem f hx⟩ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n)) = x
    rw [← h2, h.symm_apply_apply]
  have h0B : (0 : EuclideanSpace ℝ (Fin n)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    mem_closedBall_self zero_le_one
  have hpS : f 0 ∈ f '' closedBall 0 1 := mem_image_of_mem f h0B
  by_contra hint
  -- Step 2: a compact neighbourhood `K` of the image and uniform continuity of `G` on it.
  obtain ⟨R0, hR0⟩ := hSc.isBounded.subset_closedBall (f 0)
  have hR0nn : 0 ≤ R0 := by
    have := hR0 hpS
    rwa [mem_closedBall, dist_self] at this
  have hKc : IsCompact (closedBall (f 0) (R0 + 2)) := isCompact_closedBall _ _
  have hSK : f '' closedBall 0 1 ⊆ closedBall (f 0) (R0 + 2) :=
    hR0.trans (closedBall_subset_closedBall (by linarith))
  obtain ⟨δ0, hδ0, hUC⟩ := Metric.uniformContinuousOn_iff.1
    (hKc.uniformContinuousOn_of_continuous G.continuous.continuousOn) (1 / 3) (by norm_num)
  obtain ⟨ε, hε, hεδ, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < δ0 ∧ ε ≤ 1 :=
    ⟨min (δ0 / 2) 1, lt_min (by linarith) one_pos,
      lt_of_le_of_lt (min_le_left _ _) (by linarith), min_le_right _ _⟩
  -- Step 3: `G` is bounded away from zero on the part of the image away from `f 0`.
  obtain ⟨δ, hδ, hδG⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ f '' closedBall 0 1, ε / 2 ≤ dist y (f 0) → δ ≤ ‖G y‖ := by
    have hTc : IsCompact (f '' closedBall 0 1 ∩ {y | ε / 2 ≤ dist y (f 0)}) :=
      hSc.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
    have hTnz : ∀ y ∈ f '' closedBall 0 1 ∩ {y | ε / 2 ≤ dist y (f 0)}, 0 < ‖G y‖ := by
      rintro y ⟨⟨x, hx, rfl⟩, hy⟩
      rw [norm_pos_iff, hG x hx]
      rintro rfl
      have hy' : ε / 2 ≤ dist (f 0) (f 0) := hy
      rw [dist_self] at hy'
      linarith
    rcases (f '' closedBall 0 1 ∩ {y | ε / 2 ≤ dist y (f 0)}).eq_empty_or_nonempty with hT | hT
    · refine ⟨1, one_pos, fun y hy hyp => ?_⟩
      have hmem : y ∈ f '' closedBall 0 1 ∩ {y | ε / 2 ≤ dist y (f 0)} := ⟨hy, hyp⟩
      rw [hT] at hmem
      exact absurd hmem (by simp)
    · obtain ⟨y0, hy0, hmin⟩ :=
        hTc.exists_isMinOn hT (continuous_norm.comp G.continuous).continuousOn
      exact ⟨‖G y0‖, hTnz y0 hy0, fun y hy hyp => hmin ⟨hy, hyp⟩⟩
  -- Step 4: a point `c` close to `f 0` that is not in the image.
  obtain ⟨c, hc, hcS⟩ : ∃ c ∈ ball (f 0) (ε / 2), c ∉ f '' closedBall 0 1 := by
    by_contra hcon
    have hsub : ball (f 0) (ε / 2) ⊆ f '' closedBall 0 1 := fun z hz =>
      by_contra fun h => hcon ⟨z, hz, h⟩
    exact hint (mem_interior_iff_mem_nhds.2
      (Filter.mem_of_superset (ball_mem_nhds _ (half_pos hε)) hsub))
  have hcS' : ∀ y ∈ f '' closedBall 0 1, y ≠ c := fun y hy h => hcS (h ▸ hy)
  have hcd : dist c (f 0) < ε / 2 := hc
  -- Step 5: a differentiable approximation `G1` of `G` and a small shift `a`.
  obtain ⟨η, hη, hηδ, hη1⟩ : ∃ η : ℝ, 0 < η ∧ 3 * η ≤ δ ∧ 3 * η ≤ 1 :=
    ⟨min δ 1 / 3, div_pos (lt_min hδ one_pos) (by norm_num),
      by linarith [min_le_left δ 1], by linarith [min_le_right δ 1]⟩
  obtain ⟨G1, hG1d, hG1⟩ := hA _ G hKc G.continuous η hη
  obtain ⟨a, ha, haS⟩ : ∃ a ∈ ball (0 : EuclideanSpace ℝ (Fin n)) η, a ∉ G1 '' sphere c ε := by
    by_contra hcon
    have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) η ⊆ G1 '' sphere c ε := fun z hz =>
      by_contra fun h => hcon ⟨z, hz, h⟩
    have h0 : volume (G1 '' sphere c ε) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        hG1d.differentiableOn (Measure.addHaar_sphere volume c ε)
    have hpos := measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) hη
    have hle := measure_mono (μ := volume)
      hsub
    rw [h0] at hle
    exact absurd (lt_of_lt_of_le hpos hle) (lt_irrefl 0)
  have hanorm : ‖a‖ < η := mem_ball_zero_iff.1 ha
  -- Step 6: the radial push-out and the Brouwer map.
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => c + max (ε / ‖y - c‖) 1 • (y - c)
  have hΦc : ContinuousOn Φ {y | y ≠ c} := by
    have hm : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) => max (ε / ‖y - c‖) 1)
        {y | y ≠ c} := by
      have hdv : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) => ε / ‖y - c‖) {y | y ≠ c} := by
        apply continuousOn_const.div
          (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
        intro y hy
        exact norm_ne_zero_iff.2 (sub_ne_zero.2 hy)
      exact (continuous_id.max continuous_const).comp_continuousOn hdv
    have hs : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) => y - c) {y | y ≠ c} :=
      (continuous_id.sub continuous_const).continuousOn
    exact continuousOn_const.add (hm.smul hs)
  have hΦ : ∀ y ∈ f '' closedBall 0 1,
      ‖Φ y - y‖ ≤ ε ∧ (Φ y = y ∧ ε ≤ ‖y - c‖ ∨ Φ y ∈ sphere c ε) :=
    fun y hy => radial_push c y ε hε (hcS' y hy)
  have hΦK : ∀ y ∈ f '' closedBall 0 1, Φ y ∈ closedBall (f 0) (R0 + 2) := by
    intro y hy
    rcases (hΦ y hy).2 with ⟨h1, _⟩ | h1
    · rw [h1]; exact hSK hy
    · rw [mem_closedBall]
      have h2 : dist (Φ y) c = ε := h1
      calc dist (Φ y) (f 0) ≤ dist (Φ y) c + dist c (f 0) := dist_triangle _ _ _
        _ ≤ R0 + 2 := by linarith
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => x - (G1 (Φ (f x)) - a)
  have hgc : ContinuousOn g (closedBall 0 1) := by
    apply continuousOn_id.sub
    apply ContinuousOn.sub _ continuousOn_const
    exact hG1d.continuous.comp_continuousOn
      (hΦc.comp hf (fun x hx => hcS' (f x) (mem_image_of_mem f hx)))
  have hgB : MapsTo g (closedBall 0 1) (closedBall 0 1) := by
    intro x hx
    have hfx : f x ∈ f '' closedBall 0 1 := mem_image_of_mem f hx
    have hd : dist (f x) (Φ (f x)) < δ0 := by
      rw [dist_comm, dist_eq_norm]; exact lt_of_le_of_lt (hΦ _ hfx).1 hεδ
    have h1 := hUC (f x) (hSK hfx) (Φ (f x)) (hΦK _ hfx) hd
    rw [hG x hx, dist_eq_norm] at h1
    have h2 := hG1 (Φ (f x)) (hΦK _ hfx)
    have e : g x = (x - G (Φ (f x))) - (G1 (Φ (f x)) - G (Φ (f x))) + a := by
      simp only [g]; abel
    rw [mem_closedBall, dist_zero_right, e]
    have h3 := norm_add_le ((x - G (Φ (f x))) - (G1 (Φ (f x)) - G (Φ (f x)))) a
    have h4 := norm_sub_le (x - G (Φ (f x))) (G1 (Φ (f x)) - G (Φ (f x)))
    linarith
  -- Step 7: Brouwer's fixed point gives a forbidden zero.
  obtain ⟨x0, hx0, hfix⟩ := hB g hgc hgB
  have hw : G1 (Φ (f x0)) - a = 0 := sub_eq_self.1 hfix
  have hzero : G1 (Φ (f x0)) = a := sub_eq_zero.1 hw
  have hfx0 : f x0 ∈ f '' closedBall 0 1 := mem_image_of_mem f hx0
  rcases (hΦ _ hfx0).2 with ⟨h1, h2⟩ | h1
  · rw [h1] at hzero
    have hfar : ε / 2 ≤ dist (f x0) (f 0) := by
      have h3 := dist_triangle (f x0) (f 0) c
      rw [dist_eq_norm (f x0) c, dist_comm (f 0) c] at h3
      linarith
    have hlow := hδG (f x0) hfx0 hfar
    have h4 := hG1 (f x0) (hSK hfx0)
    rw [hzero] at h4
    have h5 := norm_sub_le a (a - G (f x0))
    rw [sub_sub_cancel] at h5
    linarith
  · exact haS ⟨_, h1, hzero⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/reductions/PoincareConjecture.poincare_conjecture.R1.H3.R2.H1.R1.H1.R1.H1.R1.H2.R1.lean#L239-L278 (via LTS Wiki)
theorem invariance_of_domain {n : ℕ} [NeZero n]
    (hB : ∀ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContinuousOn g (closedBall 0 1) → MapsTo g (closedBall 0 1) (closedBall 0 1) →
        ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g x = x)
    (hA : ∀ (K : Set (EuclideanSpace ℝ (Fin n)))
      (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      IsCompact K → Continuous G → ∀ η : ℝ, 0 < η →
        ∃ G' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          Differentiable ℝ G' ∧ ∀ y ∈ K, ‖G' y - G y‖ < η)
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hU : IsOpen U) (hf : ContinuousOn f U) (hinj : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  have hρ : 0 < r / 2 := half_pos hr
  have hcl : closedBall x (r / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hrU
  let A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => x + (r / 2) • z
  have hAm : MapsTo A (closedBall 0 1) (closedBall x (r / 2)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    have e : x + (r / 2) • z - x = (r / 2) • z := by abel
    rw [mem_closedBall, dist_zero_right] at hz
    simp only [A]
    rw [e, norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le hz
  have hAc : Continuous A := by fun_prop
  have hf' : ContinuousOn (f ∘ A) (closedBall 0 1) := (hf.mono hcl).comp hAc.continuousOn hAm
  have hinj' : InjOn (f ∘ A) (closedBall 0 1) := by
    intro z hz w hw h
    have h1 : A z = A w := hinj (hcl (hAm hz)) (hcl (hAm hw)) h
    have h2 : (r / 2) • z = (r / 2) • w := add_left_cancel h1
    exact smul_right_injective (EuclideanSpace ℝ (Fin n)) hρ.ne' h2
  have hk := center_mem_interior hB hA (f ∘ A) hf' hinj'
  have hA0 : (f ∘ A) 0 = f x := by simp [A]
  rw [hA0] at hk
  have hsub : (f ∘ A) '' closedBall 0 1 ⊆ f '' U := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨A z, hcl (hAm hz), rfl⟩
  exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hk) hsub

/-- Brouwer invariance of domain in `ℝⁿ`. -/
theorem iod {n : ℕ} [NeZero n] (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hU : IsOpen U) (hf : ContinuousOn f U) (hinj : InjOn f U) : IsOpen (f '' U) := by
  refine invariance_of_domain ?_ ?_ U f hU hf hinj
  · intro g hg hm
    have hK : IsClosed (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := isClosed_closedBall
    obtain ⟨g', hg'⟩ := ContinuousMap.exists_restrict_eq hK
      (⟨_, hg.domRestrict⟩ : C(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, EuclideanSpace ℝ (Fin n)))
    have h1 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, g' x = g x := fun x hx =>
      DFunLike.congr_fun hg' ⟨x, hx⟩
    let ρ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => (max 1 ‖x‖)⁻¹ • x
    have hρc : Continuous ρ := by
      refine Continuous.smul (Continuous.inv₀ (continuous_const.max continuous_norm) ?_) continuous_id
      intro x
      exact (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
    have hρm : ∀ x, ρ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      intro x
      have hp : 0 < max 1 ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hp.le,
        inv_mul_le_iff₀ hp, mul_one]
      exact le_max_right _ _
    have hρi : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ρ x = x := by
      intro x hx
      have : max 1 ‖x‖ = 1 := max_eq_left (mem_closedBall_zero_iff.1 hx)
      simp only [ρ, this, inv_one, one_smul]
    obtain ⟨x, hx⟩ := fixedPoint_unit_ball (fun x => g' (ρ x)) (g'.continuous.comp hρc) (by
      intro x _
      simp only [h1 _ (hρm x)]
      exact mem_closedBall_zero_iff.1 (hm (hρm x)))
    have hxB : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [← hx]
      simp only [h1 _ (hρm x)]
      exact hm (hρm x)
    refine ⟨x, hxB, ?_⟩
    have := hx
    simp only [hρi x hxB, h1 x hxB] at this
    exact this
  · intro K G _ hG η hη
    obtain ⟨g, hg, hclose, _⟩ := hG.exists_contDiff_approx 1
      (ε := fun _ => η) continuous_const (fun _ => hη)
    exact ⟨g, hg.differentiable (by norm_num), fun y _ => by
      rw [← dist_eq_norm]; exact hclose y⟩

end IoD
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2998431ea5c9d6c877b07ec9960e2a0ea760658a/proofs/mo-309548-c2.R1.H1.lean (via LTS Wiki)
section
open scoped Manifold ContDiff Topology
open Filter Set Metric

variable {A B P : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace B] [T2Space B] [TopologicalSpace P]

-- For small times the given curves agree with a continuous Picard-Lindelöf flow in a chart:
-- while the flow stays in the coordinate patch, local uniqueness propagates the equality.
private theorem smallTime [CompleteSpace A] (c : OpenPartialHomeomorph B A) (v : A → A)
    (γ : P → ℝ → B) (hγ : ∀ p, Continuous (γ p))
    (hd : ∀ p t, γ p t ∈ c.source → HasDerivAt (c ∘ γ p) (v (c (γ p t))) t)
    (p : P) (h0 : ContinuousAt (fun q => γ q 0) p) (hm : γ p 0 ∈ c.source)
    (hv : ContDiffAt ℝ 1 v (c (γ p 0))) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ContinuousAt (fun q => γ q t) p := by
  let x (q : P) := c (γ q 0)
  have hx : ContinuousAt x p := (c.continuousAt hm).comp (f := fun q => γ q 0) h0
  obtain ⟨ε,hε,a,r,L,K,hr,hpic⟩ := IsPicardLindelof.of_contDiffAt_one hv
  obtain ⟨α,hα,hc⟩ := (hpic 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hball : closedBall (x p) (r : ℝ) ∈ 𝓝 (x p) := closedBall_mem_nhds _ hr
  have htend : Tendsto α (𝓝 (x p,0)) (𝓝 (α (x p,0))) :=
    hc.continuousAt (prod_mem_nhds hball (Icc_mem_nhds (by linarith) (by linarith)))
  rw [(hα _ (mem_of_mem_nhds hball)).1] at htend
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (htend
    ((c.open_target.eventually_mem (c.map_source hm)).and (hv.eventually (by simp))))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hV
    (Ioo_mem_nhds (by linarith : 0-ε < 0) (by linarith : 0 < 0+ε)))
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have hseg (u) (hu : u ∈ Icc 0 t) : u ∈ V ∧ u ∈ Ioo (0-ε) (0+ε) :=
    hsub (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hu.1], by linarith [hu.2, ht.2]⟩)
  have htt : t ∈ Icc 0 t := right_mem_Icc.mpr ht.1.le
  have hgood (q) (hq : x q ∈ U) (u) (hu : u ∈ Icc 0 t) := hUV (mk_mem_prod hq (hseg u hu).1)
  apply ((c.symm.continuousAt (hgood p (mem_of_mem_nhds hU) t htt).1).comp (f := fun q => α (x q,t))
    ((hc.continuousAt (prod_mem_nhds hball (Icc_mem_nhds (hseg t htt).2.1 (hseg t htt).2.2))).comp
      (f := fun q => (x q,t)) (hx.prodMk_nhds continuousAt_const))).congr
  filter_upwards [hx hU, hx hball, h0 (c.open_source.mem_nhds hm)] with q hq hq' hq0
  have hsol (u) (hu : u ∈ Icc 0 t) :
      ∀ᶠ w in 𝓝 u, HasDerivAt (fun s => α (x q,s)) (v (α (x q,w))) w := by
    filter_upwards [Ioo_mem_nhds (hseg u hu).2.1 (hseg u hu).2.2] with w hw
    exact ((hα _ hq').2 w (Ioo_subset_Icc_self hw)).hasDerivAt (Icc_mem_nhds hw.1 hw.2)
  have ha (u) (hu : u ∈ Icc 0 t) := (hsol u hu).self_of_nhds.continuousAt
  symm
  have hclosed : IsClosed ({u | γ q u = c.symm (α (x q,u))} ∩ Icc 0 t) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq (hγ q).continuousOn fun u hu =>
      ((c.symm.continuousAt (hgood q hq u hu).1).comp (f := fun s => α (x q,s)) (ha u hu)).continuousWithinAt
  refine hclosed.Icc_subset_of_forall_mem_nhdsWithin
    ((c.left_inv hq0).symm.trans (congrArg c.symm (hα _ hq').1.symm))
    (fun u ⟨(he : γ q u = _), hu⟩ => ?_) htt
  have hu' := Ico_subset_Icc_self hu
  obtain ⟨hm, hv⟩ := hgood q hq u hu'
  have hg : γ q u ∈ c.source := he ▸ c.map_target hm
  have heq : (c ∘ γ q) u = α (x q,u) := by simp [he, hm]
  obtain ⟨K,s,hs,hK⟩ := hv.exists_lipschitzOnWith
  have hl : ∀ᶠ w in 𝓝 u, γ q w ∈ c.source := (hγ q).continuousAt (c.open_source.mem_nhds hg)
  have hevent := ODE_solution_unique_of_eventually (v := fun _ => v) (s := fun _ => s)
    (.of_forall fun _ => hK)
    ((hl.mono (hd q)).and (((c.continuousAt hg).comp (hγ q).continuousAt).preimage_mem_nhds (heq ▸ hs)))
    ((hsol u hu').and (ha u hu' hs)) heq
  refine mem_nhdsWithin_of_mem_nhds ?_
  filter_upwards [hevent, hl] with w h1 h2
  exact (c.left_inv h2).symm.trans (congrArg c.symm h1)

private theorem exp_continuous : OMA.R_mo_309548_c2_R1.H1 := by
  intro E _ _ _ G _ _ _ _ _ _ _ f hf
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have f0 : f 0 = 1 := by simpa using (hf 0).1 0 0
  have rc (X : E) : Continuous fun t : ℝ => f (t • X) := continuous_of_continuousAt_zero
    (AddMonoidHom.mk' (G := Additive G) (fun t : ℝ => f (t • X)) (hf X).1) (hf X).2.1
  let e := chartAt E (1 : G)
  let m := fun z : E × E => e (e.symm z.1 * e.symm z.2)
  have h1 : (1 : G) ∈ e.source := mem_chart_source E 1
  -- the local product in the chart at the identity is smooth
  have ms (g : G) (hg : g ∈ e.source) : ContDiffAt ℝ 2 m (e g, e 1) :=
    ((contMDiffAt_iff_of_mem_source (I := 𝓘(ℝ, E).prod 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
      (x := ((1 : G), (1 : G))) (x' := (g, 1)) (y := (1 : G)) (mk_mem_prod hg h1) (by simpa)).1
      (contMDiff_mul 𝓘(ℝ, E) 2).contMDiffAt).2.contDiffAt (by simp)
  rw [continuous_iff_continuousAt]
  intro X
  -- Keep X as a constant second coordinate of an autonomous ODE with velocity D₂m(z,e) X.
  have ray : ∀ᶠ t in 𝓝[>] (0 : ℝ), ContinuousAt (fun Y => f (t • Y)) X := by
    let c := e.prod (OpenPartialHomeomorph.refl E)
    let v : E × E → E × E := fun z => (fderiv ℝ m (z.1, e 1) (0, z.2), 0)
    let γ : E → ℝ → G × E := fun Y t => (f (t • Y),Y)
    have hc (Y : E) : Continuous (γ Y) := (rc Y).prodMk continuous_const
    have hm : γ X 0 ∈ c.source := by simp [c, γ, f0, h1]
    have h0 : ContinuousAt (fun Y => γ Y 0) X := by
      simp only [γ, zero_smul]
      fun_prop
    have hv : ContDiffAt ℝ 1 v (c (γ X 0)) := by
      have d : ContDiffAt ℝ 1 (fderiv ℝ m) (e 1, e 1) := (ms 1 h1).fderiv_right (by norm_num)
      rw [show c (γ X 0) = (e 1, X) by simp [c, γ, f0]]
      exact ((d.comp (e 1, X) (f := fun z : E × E => (z.1, e 1)) (by fun_prop)).clm_apply
        (by fun_prop)).prodMk contDiffAt_const
    have hd (Y : E) (t : ℝ) (ht : γ Y t ∈ c.source) : HasDerivAt (c ∘ γ Y) (v (c (γ Y t))) t := by
      have hg : f (t • Y) ∈ e.source := ht.1
      have initial : HasDerivAt (fun u : ℝ => e (f (u • Y))) Y (t-t) := by
        have h := (hf Y).2.2
        simp only [writtenInExtChartAt, zero_smul, f0, modelWithCornersSelf_coe, range_id] at h
        rw [sub_self]
        exact hasDerivAt_iff_hasFDerivAt.2 (h.hasFDerivAt univ_mem)
      have dm := ((ms _ hg).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq t
        ((hasDerivAt_const t (e (f (t • Y)))).prodMk (initial.comp_sub_const t t)) (by simp [f0])
      refine (dm.congr_of_eventuallyEq (f₁ := fun u => e (f (u • Y))) ?_).prodMk (hasDerivAt_const t Y)
      have hh : ContinuousAt (fun u : ℝ => f ((u-t) • Y)) t :=
        ((rc Y).comp (continuous_sub_right t)).continuousAt
      filter_upwards [hh.preimage_mem_nhds
        (e.open_source.mem_nhds (show f ((t-t) • Y) ∈ e.source by simpa [f0]))] with u hu
      simp [m, e.left_inv hg, e.left_inv hu, ← (hf Y).1]
    filter_upwards [smallTime c v γ hc hd X h0 hm hv] with t ht
    exact ht.fst
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and (ht.eventually ray)).exists
  have power (Y : E) (k : ℕ) : f (((k : ℝ) * (n : ℝ)⁻¹) • Y) = f ((n : ℝ)⁻¹ • Y) ^ k := by
    induction k <;> simp [add_mul, (hf _).1, pow_succ, *]
  exact (h.pow n).congr <| .of_forall fun Y => by simp [← power, hn.ne']

end

section
open scoped Manifold ContDiff Topology NNReal
open Filter Set Metric

/-- Two curves with velocities `w (a t) Y` and `w (b t) Z`, where `w` is Lipschitz and close to the
identity, cannot share both endpoints unless `Y = Z`. -/
private theorem velocity_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → E →L[ℝ] E} {K : ℝ≥0} {S : Set E} (hK : LipschitzOnWith K w S)
    (hw : ∀ z ∈ S, ‖w z - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 4) {a b : ℝ → E} {Y Z : E}
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, a t ∈ S ∧ HasDerivAt a (w (a t) Y) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, b t ∈ S ∧ HasDerivAt b (w (b t) Z) t)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) (hZ : K * ‖Z‖ ≤ 1 / 4) : Y = Z := by
  have hd (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t => a t - b t) (w (a t) Y - w (b t) Z) t := (ha t ht).2.sub (hb t ht).2
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt.norm)
  let M := ‖a s - b s‖
  have near (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖w (a t) Y - w (b t) Z - (Y - Z)‖ ≤ 1 / 4 * ‖Y - Z‖ + 1 / 4 * M := by
    have split : w (a t) Y - w (b t) Z - (Y - Z) =
        (w (a t) - ContinuousLinearMap.id ℝ E) (Y - Z) + (w (a t) - w (b t)) Z := by
      simp only [_root_.sub_apply, ContinuousLinearMap.id_apply, map_sub]
      abel
    have e1 := (w (a t) - ContinuousLinearMap.id ℝ E).le_of_opNorm_le (hw _ (ha t ht).1) (Y - Z)
    have e2 := (w (a t) - w (b t)).le_of_opNorm_le (hK.norm_sub_le (ha t ht).1 (hb t ht).1) Z
    have e3 : ‖a t - b t‖ ≤ M := hmax ht
    have e4 : K * ‖a t - b t‖ * ‖Z‖ ≤ 1 / 4 * M := by
      calc K * ‖a t - b t‖ * ‖Z‖ = (K * ‖Z‖) * ‖a t - b t‖ := by ring
        _ ≤ 1 / 4 * M := by gcongr
    rw [split]
    exact (norm_add_le _ _).trans (add_le_add e1 (e2.trans e4))
  have bound : M ≤ 5 / 4 * ‖Y - Z‖ + 1 / 4 * M := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := (0 : ℝ)) (b := 1)
      (C := 5 / 4 * ‖Y - Z‖ + 1 / 4 * M) (fun t ht => (hd t ht).hasDerivWithinAt)
      (fun t ht => by
        have := near t (Ico_subset_Icc_self ht)
        have := norm_le_norm_add_norm_sub (Y - Z) (w (a t) Y - w (b t) Z)
        rw [norm_sub_rev (Y - Z)] at this
        linarith) s hs
    simp only [h0, sub_self, sub_zero] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) hs.2)
  have last := norm_image_sub_le_of_norm_deriv_le_segment' (a := (0 : ℝ)) (b := 1)
    (f := fun t => a t - b t - t • (Y - Z)) (C := 1 / 4 * ‖Y - Z‖ + 1 / 4 * M)
    (fun t ht => by
      have h := (hd t ht).sub ((hasDerivAt_id t).smul_const (Y - Z))
      simp only [one_smul] at h
      exact h.hasDerivWithinAt)
    (fun t ht => near t (Ico_subset_Icc_self ht)) 1 (right_mem_Icc.2 zero_le_one)
  simp only [h0, h1, sub_self, zero_smul, one_smul, zero_sub, sub_zero, norm_neg, mul_one] at last
  have : ‖Y - Z‖ ≤ 0 := by linarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- An exponential map is injective near zero. -/
private theorem exp_injOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (f : E → G)
    (hf : ∀ X : E, (∀ s t : ℝ, f ((s + t) • X) = f (s • X) * f (t • X)) ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => f (t • X)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight X)) :
    ∃ r > 0, InjOn f (ball 0 r) := by
  have cf : Continuous f := exp_continuous E G f hf
  have f0 : f 0 = 1 := by simpa using (hf 0).1 0 0
  let e := chartAt E (1 : G)
  let m := fun z : E × E => e (e.symm z.1 * e.symm z.2)
  have h1 : (1 : G) ∈ e.source := mem_chart_source E 1
  have ms (g : G) (hg : g ∈ e.source) : ContDiffAt ℝ 2 m (e g, e 1) :=
    ((contMDiffAt_iff_of_mem_source (I := 𝓘(ℝ, E).prod 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
      (x := ((1 : G), (1 : G))) (x' := (g, 1)) (y := (1 : G)) (mk_mem_prod hg h1) (by simpa)).1
      (contMDiff_mul 𝓘(ℝ, E) 2).contMDiffAt).2.contDiffAt (by simp)
  let w : E → E →L[ℝ] E := fun z =>
    (fderiv ℝ m (z, e 1)).comp (ContinuousLinearMap.inr ℝ E E)
  have hw : ContDiffAt ℝ 1 w (e 1) := by
    have d : ContDiffAt ℝ 1 (fderiv ℝ m) (e 1, e 1) := (ms 1 h1).fderiv_right (by norm_num)
    exact (d.comp (e 1) (f := fun z : E => (z, e 1)) (by fun_prop)).clm_comp contDiffAt_const
  have w1 : w (e 1) = ContinuousLinearMap.id ℝ E := by
    have d : HasFDerivAt (fun z => m (e 1, z)) (w (e 1)) (e 1) :=
      ((ms 1 h1).differentiableAt (by norm_num)).hasFDerivAt.comp (e 1)
        (hasFDerivAt_prodMk_right (e 1) (e 1))
    refine d.unique ((hasFDerivAt_id (e 1)).congr_of_eventuallyEq ?_)
    filter_upwards [e.open_target.mem_nhds (e.map_source h1)] with z hz
    simp [m, e.left_inv h1, e.right_inv hz]
  -- every ray solves the left-invariant equation in the chart
  have ray (Y : E) (t : ℝ) (hg : f (t • Y) ∈ e.source) :
      HasDerivAt (fun u : ℝ => e (f (u • Y))) (w (e (f (t • Y))) Y) t := by
    have initial : HasDerivAt (fun u : ℝ => e (f (u • Y))) Y (t-t) := by
      have h := (hf Y).2.2
      simp only [writtenInExtChartAt, zero_smul, f0, modelWithCornersSelf_coe, range_id] at h
      rw [sub_self]
      exact hasDerivAt_iff_hasFDerivAt.2 (h.hasFDerivAt univ_mem)
    have dm := ((ms _ hg).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq t
      ((hasDerivAt_const t (e (f (t • Y)))).prodMk (initial.comp_sub_const t t)) (by simp [f0])
    refine dm.congr_of_eventuallyEq (f₁ := fun u => e (f (u • Y))) ?_
    have hh : ContinuousAt (fun u : ℝ => f ((u-t) • Y)) t := by fun_prop
    filter_upwards [hh.preimage_mem_nhds
      (e.open_source.mem_nhds (show f ((t-t) • Y) ∈ e.source by simpa [f0]))] with u hu
    simp [m, e.left_inv hg, e.left_inv hu, ← (hf Y).1]
  obtain ⟨K, S, hS, hK⟩ := hw.exists_lipschitzOnWith
  have close : ∀ᶠ z in 𝓝 (e 1), ‖w z - ContinuousLinearMap.id ℝ E‖ < 1 / 4 := by
    have c : ContinuousAt (fun z => ‖w z - ContinuousLinearMap.id ℝ E‖) (e 1) :=
      (hw.continuousAt.sub continuousAt_const).norm
    exact c.eventually_lt continuousAt_const (by simp [w1])
  have good : ∀ᶠ X in 𝓝 (0 : E), f X ∈ e.source ∧ e (f X) ∈ S ∩
      {z | ‖w z - ContinuousLinearMap.id ℝ E‖ < 1 / 4} := by
    have c : Tendsto f (𝓝 0) (𝓝 1) := f0 ▸ cf.tendsto 0
    exact (c.eventually (e.open_source.mem_nhds h1)).and
      (((e.continuousAt h1).tendsto.comp c).eventually (inter_mem hS close))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 good
  refine ⟨min r (1 / (4 * (K + 1))), by positivity, fun Y hY Z hZ he => ?_⟩
  have stay {X : E} (hX : X ∈ ball (0 : E) (min r (1 / (4 * (K + 1))))) (t : ℝ)
      (ht : t ∈ Icc (0 : ℝ) 1) := hsub (show t • X ∈ ball (0 : E) r by
    rw [mem_ball_zero_iff] at hX ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (hX.trans_le (min_le_left _ _)))
  refine velocity_eq (S := S ∩ {z | ‖w z - ContinuousLinearMap.id ℝ E‖ < 1 / 4})
    (hK.mono inter_subset_left) (fun z hz => hz.2.le)
    (a := fun t => e (f (t • Y))) (b := fun t => e (f (t • Z)))
    (fun t ht => ⟨(stay hY t ht).2, ray Y t (stay hY t ht).1⟩)
    (fun t ht => ⟨(stay hZ t ht).2, ray Z t (stay hZ t ht).1⟩) (by simp) (by simp [he]) ?_
  have small : ‖Z‖ ≤ 1 / (4 * (K + 1)) :=
    (mem_ball_zero_iff.1 hZ).le.trans (min_le_right _ _)
  calc (K : ℝ) * ‖Z‖ ≤ (K + 1) * (1 / (4 * (K + 1))) := by gcongr; linarith
    _ = 1 / 4 := by field_simp

/-- Invariance of domain for a map from a vector space to a space charted on it. -/
private theorem isOpen_image_charted {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {G : Type} [TopologicalSpace G] [ChartedSpace E G]
    {U : Set E} (hU : IsOpen U) {φ : E → G} (hc : ContinuousOn φ U) (hi : InjOn φ U) :
    IsOpen (φ '' U) := by
  have : NeZero (Module.finrank ℝ E) := ⟨Module.finrank_pos.ne'⟩
  let L := toEuclidean (E := E)
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  let c := chartAt E (φ x)
  let V := U ∩ φ ⁻¹' c.source
  have hV : IsOpen V := hc.isOpen_inter_preimage hU c.open_source
  have op : IsOpen ((fun z => L (c (φ (L.symm z)))) '' (L.symm ⁻¹' V)) := by
    refine IoD.iod _ _ (hV.preimage L.symm.continuous) ?_ ?_
    · refine L.continuous.comp_continuousOn (c.continuousOn.comp
        ((hc.mono inter_subset_left).comp L.symm.continuous.continuousOn fun z hz => hz) ?_)
      exact fun z hz => hz.2
    · intro y hy z hz h
      exact L.symm.injective (hi hy.1 hz.1 (c.injOn hy.2 hz.2 (L.injective h)))
  have op' := c.isOpen_inter_preimage (op.preimage L.continuous)
  refine mem_of_superset (op'.mem_nhds ⟨mem_chart_source E (φ x), L x, ?_⟩) ?_
  · exact ⟨by simpa [V] using ⟨hx, mem_chart_source E (φ x)⟩, by simp [c]⟩
  · rintro g ⟨hg, z, hz, h⟩
    exact ⟨L.symm z, hz.1, c.injOn hz.2 hg (L.injective h)⟩

theorem OMA.solution : OMA.R_mo_309548_c2_R1.H2 := by
  intro E _ _ _ G _ _ _ _ _ _ _ H _ _ f hf 𝔥 𝔪 h𝔥 hcompl _ σ hσ
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- in dimension zero the group is discrete
    have : DiscreteTopology G := discreteTopology_iff_isOpen_singleton.2 fun g => by
      have h : (chartAt E g).source = {g} := Subset.antisymm
        (fun x hx => (chartAt E g).injOn hx (mem_chart_source E g) (Subsingleton.elim _ _))
        (singleton_subset_iff.2 (mem_chart_source E g))
      exact h ▸ (chartAt E g).open_source
    have h : IsOpen ((QuotientGroup.mk : G → G ⧸ H) '' (QuotientGroup.mk ⁻¹' range σ)) :=
      QuotientGroup.isOpenMap_coe _ (isOpen_discrete _)
    rwa [image_preimage_eq _ QuotientGroup.mk_surjective] at h
  have cf : Continuous f := exp_continuous E G f hf
  have f0 : f 0 = 1 := by simpa using (hf 0).1 0 0
  have fH (Y : 𝔥) : f Y ∈ H := by simpa using (h𝔥 Y).1 Y.2 1
  have drop (X : 𝔪) (Y : 𝔥) : (QuotientGroup.mk (f X * f Y) : G ⧸ H) = σ X :=
    QuotientGroup.mk_mul_of_mem _ (fH Y)
  obtain ⟨r, hr, inj⟩ := exp_injOn f hf
  let P := Submodule.prodEquivOfIsCompl 𝔥 𝔪 hcompl
  have cP : Continuous P.symm := P.symm.toLinearMap.continuous_of_finiteDimensional
  let φ : E → G := fun z => f (P.symm z).2 * f (P.symm z).1
  let U : Set E := {z | ‖(P.symm z).1‖ < r}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have open_image : IsOpen (φ '' U) := by
    refine isOpen_image_charted hU (by fun_prop) fun y hy z hz h => ?_
    have h2 : (P.symm y).2 = (P.symm z).2 := hσ (by rw [← drop _ (P.symm y).1, ← drop _ (P.symm z).1]; exact congrArg _ h)
    have h1 : f (P.symm y).1 = f (P.symm z).1 := by
      simp only [φ, h2] at h
      exact mul_left_cancel h
    have h1' := inj (mem_ball_zero_iff.2 hy) (mem_ball_zero_iff.2 hz) h1
    exact P.symm.injective (Prod.ext (Subtype.ext h1') h2)
  convert QuotientGroup.isOpenMap_coe (N := H) _ open_image using 1
  ext q
  constructor
  · rintro ⟨X, rfl⟩
    refine ⟨f X, ⟨P (0, X), by simp [U, hr], by simp [φ, f0]⟩, rfl⟩
  · rintro ⟨_, ⟨z, _, rfl⟩, rfl⟩
    exact ⟨_, (drop _ _).symm⟩

end
