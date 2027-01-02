import OMAReductions.R_mo_233002_R1_H2_R1_H1_R1
import Mathlib

/-!
# Lower bound for the asymptotic dimension of a lattice (`mo-233002.R1.H2.R1.H1.R1.H2`)

Question: https://mathoverflow.net/questions/233002

Let `ℝ^d` carry a nilpotent Lie group law and let `Γ` be a discrete cocompact subgroup. If for every finite set of steps
`Γ` has a colouring with `n + 1` colours whose monochromatic components are uniformly bounded, then `d ≤ n`.
No novelty is claimed. The equality of the asymptotic dimension with the Hirsch length is the subject of
A. Dranishnikov and J. Smith, *Asymptotic dimension of discrete groups*, Fund. Math. 189 (2006), arXiv:math/0603055.
The proof below was written for this file. It uses neither nilpotency nor more than a `C¹` group law.
It does not settle the question; the upper bound (`H1` of the same reduction) is a separate step.

Proof.
1. A large ball has translates by `Γ` that cover the group. The colouring turns them into `n + 1` open sets
   `U c`, each with a locally constant choice `p c` of a point of `Γ` at bounded distance.
2. `J p t y = p (1 + t (p⁻¹ y - 1))` is a left-invariant segment from `p` to `y`. Iterated joins of `p 0, ..., p n`, with
   weights that are positive exactly on the `U c`, give a continuous map `g` with `x⁻¹ g(x)` in a fixed compact set.
3. The image of `g` lies in countably many `C¹` images of `ℝ^n`. If `n < d`, Hausdorff dimension shows that `g` is not onto.
4. Brouwer's theorem, applied to `x ↦ w g(x)⁻¹ x`, shows that `g` is onto. So `d ≤ n`.

Reused, with links at the place: Brouwer's fixed point theorem for the unit ball.
-/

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

end IoD
end

namespace OMA.AsdLow
open Set Filter Topology Metric
open scoped Pointwise

section Join
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group E]

/-- The left-invariant segment from `p` to `y`. -/
def J (p : E) (t : ℝ) (y : E) : E := p * (1 + t • (p⁻¹ * y - 1))

@[simp] lemma J_zero (p y : E) : J p 0 y = p := by simp [J]
@[simp] lemma J_one (p y : E) : J p 1 y = y := by simp [J]
lemma J_left (a p y : E) (t : ℝ) : a * J p t y = J (a * p) t (a * y) := by
  simp [J, mul_assoc]

lemma J_cont [IsTopologicalGroup E] : Continuous fun q : E × ℝ × E => J q.1 q.2.1 q.2.2 := by
  unfold J; fun_prop

/-- Iterated joins of `m + 1` points, parametrized by `m` real numbers. -/
def F : (m : ℕ) → (Fin (m+1) → E) → (Fin m → ℝ) → E
  | 0, q, _ => q 0
  | m+1, q, t => J (q 0) (t 0) (F m (Fin.tail q) (Fin.tail t))

lemma F_smooth (hs : ContDiff ℝ 1 fun q : E × E => q.1 * q.2) :
    ∀ (m : ℕ) (q : Fin (m+1) → E), ContDiff ℝ 1 (F m q)
  | 0, q => contDiff_const
  | m+1, q => by
    have ih := F_smooth hs m (Fin.tail q)
    have hl : ∀ a : E, ContDiff ℝ 1 fun x : E => a * x := fun a =>
      hs.comp (contDiff_const.prodMk contDiff_id)
    have ht : ContDiff ℝ 1 fun t : Fin (m+1) → ℝ => (Fin.tail t : Fin m → ℝ) :=
      contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ
    have h0 : ContDiff ℝ 1 fun t : Fin (m+1) → ℝ => t 0 := contDiff_apply ℝ ℝ 0
    exact (hl _).comp (contDiff_const.add (h0.smul (((hl _).comp (ih.comp ht)).sub contDiff_const)))

/-- Gluing locally constant points along a cover: continuous, near the identity, with image in the joins. -/
lemma build [FiniteDimensional ℝ E] [IsTopologicalGroup E] (A : Set E) (K : Set E) (hK : IsCompact K) :
    ∀ (m : ℕ) (φ : Fin (m+1) → E → ℝ) (p : Fin (m+1) → E → E),
      (∀ c, Continuous (φ c)) → (∀ c x, 0 ≤ φ c x) →
      (∀ c x, 0 < φ c x → ∀ᶠ y in 𝓝 x, p c y = p c x) →
      (∀ c x, 0 < φ c x → x⁻¹ * p c x ∈ K ∧ p c x ∈ A) →
      ∃ (g : E → E) (B : Set E), IsCompact B ∧ (∀ x, x⁻¹ * g x ∈ B) ∧
        ∀ x, 0 < ∑ c, φ c x → ContinuousAt g x ∧ ∃ q : Fin (m+1) → E, (∀ i, q i ∈ A) ∧ g x ∈ range (F m q) := by
  intro m
  induction m with
  | zero =>
    intro φ p hc h0 hl hp
    classical
    refine ⟨fun x => if 0 < φ 0 x then p 0 x else x, insert 1 K, hK.insert 1, fun x => ?_, fun x hx => ?_⟩
    · dsimp only
      split_ifs with h
      · exact Or.inr (hp 0 x h).1
      · simp
    · have hx : 0 < φ 0 x := by simpa using hx
      refine ⟨?_, fun _ => p 0 x, fun _ => (hp 0 x hx).2, 0, by simp [F, hx]⟩
      refine (continuousAt_const (y := p 0 x)).congr ?_
      filter_upwards [hl 0 x hx, (hc 0).continuousAt.eventually (lt_mem_nhds hx)] with y h1 h2
      simp [h1, h2]
  | succ m ih =>
    intro φ p hc h0 hl hp
    classical
    obtain ⟨g, B, hB, hgB, hg⟩ := ih (fun c => φ c.succ) (fun c => p c.succ) (fun c => hc _) (fun c => h0 _)
      (fun c => hl _) (fun c => hp _)
    let s : E → ℝ := fun x => ∑ c : Fin (m+1), φ c.succ x
    have sc : Continuous s := continuous_finsetSum _ fun c _ => hc _
    have s0 : ∀ x, 0 ≤ s x := fun x => Finset.sum_nonneg fun c _ => h0 _ _
    let t : E → ℝ := fun x => s x / (φ 0 x + s x)
    have t01 : ∀ x, t x ∈ Icc (0:ℝ) 1 := fun x =>
      ⟨div_nonneg (s0 x) (add_nonneg (h0 _ _) (s0 x)),
        div_le_one_of_le₀ (by linarith [h0 0 x]) (add_nonneg (h0 _ _) (s0 x))⟩
    have tc : ∀ x, 0 < φ 0 x + s x → ContinuousAt t x := fun x hx =>
      sc.continuousAt.div ((hc 0).add sc).continuousAt hx.ne'
    let G : E → E := fun x => if 0 < φ 0 x then J (p 0 x) (t x) (g x) else g x
    have Jc := J_cont (E := E)
    refine ⟨G, B ∪ (fun q : E × ℝ × E => J q.1 q.2.1 q.2.2) '' (K ×ˢ (Icc (0:ℝ) 1 ×ˢ B)),
      hB.union ((hK.prod (isCompact_Icc.prod hB)).image Jc), fun x => ?_, fun x hx => ?_⟩
    · by_cases h : 0 < φ 0 x
      · right
        refine ⟨(x⁻¹ * p 0 x, t x, x⁻¹ * g x), ⟨(hp 0 x h).1, t01 x, hgB x⟩, ?_⟩
        simp only [G, if_pos h, J_left]
      · left; simpa only [G, if_neg h] using hgB x
    · rw [Fin.sum_univ_succ] at hx
      change 0 < φ 0 x + s x at hx
      by_cases h : 0 < φ 0 x
      · have near : ∀ᶠ y in 𝓝 x, G y = J (p 0 x) (t y) (g y) := by
          filter_upwards [hl 0 x h, (hc 0).continuousAt.eventually (lt_mem_nhds h)] with y h1 h2
          simp only [G, if_pos h2, h1]
        rcases (s0 x).eq_or_lt with hs | hs
        · have tx : t x = 0 := by simp [t, ← hs]
          refine ⟨?_, fun _ => p 0 x, fun _ => (hp 0 x h).2, 0, by simp [F, G, h, tx]⟩
          refine ContinuousAt.congr ?_ (near.mono fun y hy => hy.symm)
          -- the value of `g` is only bounded here, but its weight tends to zero
          obtain ⟨Q, hQ, hxQ⟩ := exists_compact_mem_nhds x
          have hQB : IsCompact (Q * B) := hQ.mul hB
          show Tendsto _ _ (𝓝 (J (p 0 x) (t x) (g x)))
          rw [tx, J_zero]
          refine tendsto_iff_forall_eventually_mem.2 fun W hW => ?_
          have key : ∀ᶠ r : ℝ in 𝓝 0, ∀ z ∈ Q * B, J (p 0 x) r z ∈ W := by
            refine hQB.eventually_forall_of_forall_eventually fun z _ => ?_
            have : Continuous fun q : ℝ × E => J (p 0 x) q.1 q.2 :=
              Jc.comp (continuous_const.prodMk continuous_id)
            have h3 := this.tendsto ((0:ℝ), z)
            rw [J_zero] at h3
            exact h3 hW
          have tt := tc x hx
          rw [ContinuousAt, tx] at tt
          filter_upwards [tt.eventually key, hxQ] with y h1 h2
          exact h1 _ ⟨y, h2, _, hgB y, by simp⟩
        · obtain ⟨g1, q, hq, v, hv⟩ := hg x hs
          refine ⟨?_, Fin.cons (p 0 x) q, ?_, Fin.cons (t x) v, ?_⟩
          · refine ContinuousAt.congr ?_ (near.mono fun y hy => hy.symm)
            exact Jc.continuousAt.comp (continuousAt_const.prodMk ((tc x hx).prodMk g1))
          · intro i
            refine Fin.cases ?_ (fun i => ?_) i
            · simpa using (hp 0 x h).2
            · simpa using hq i
          · simp [F, G, h, hv]
      · have h' : φ 0 x = 0 := le_antisymm (not_lt.1 h) (h0 _ _)
        have hs : 0 < s x := by simpa [h'] using hx
        obtain ⟨g1, q, hq, v, hv⟩ := hg x hs
        have tx : t x = 1 := by simp [t, h', hs.ne']
        have Gx : G x = g x := if_neg h
        refine ⟨?_, Fin.cons (q 0) q, ?_, Fin.cons 1 v, ?_⟩
        · obtain ⟨Q, hQ, hxQ⟩ := exists_compact_mem_nhds x
          have hQK : IsCompact (Q * K) := hQ.mul hK
          show Tendsto _ _ (𝓝 _)
          rw [Gx]
          refine tendsto_iff_forall_eventually_mem.2 fun W hW => ?_
          have key : ∀ᶠ r : ℝ × E in 𝓝 (1, g x), ∀ z ∈ Q * K, J z r.1 r.2 ∈ W := by
            refine hQK.eventually_forall_of_forall_eventually fun z _ => ?_
            have : Continuous fun q : (ℝ × E) × E => J q.2 q.1.1 q.1.2 :=
              Jc.comp (continuous_snd.prodMk continuous_fst)
            have h3 := this.tendsto (((1:ℝ), g x), z)
            simp only [J_one] at h3
            exact h3 hW
          have tt := tc x hx
          rw [ContinuousAt, tx] at tt
          filter_upwards [(tt.prodMk_nhds g1).eventually key, hxQ, g1.eventually hW] with y h1 h2 h3
          show G y ∈ W
          by_cases hy : 0 < φ 0 y
          · simp only [G, if_pos hy]
            exact h1 _ ⟨y, h2, _, (hp 0 y hy).1, by simp⟩
          · rw [show G y = g y from if_neg hy]; exact h3
        · intro i
          refine Fin.cases ?_ (fun i => ?_) i
          · simpa using hq 0
          · simpa using hq i
        · simp [F, Gx, hv]

/-- Countably many smooth images of a smaller dimension do not fill the space. -/
lemma small [FiniteDimensional ℝ E] (hs : ContDiff ℝ 1 fun q : E × E => q.1 * q.2) {A : Set E}
    (hA : A.Countable) {m : ℕ} (hm : m < Module.finrank ℝ E) :
    ∃ w : E, ∀ q : Fin (m+1) → E, (∀ i, q i ∈ A) → w ∉ range (F m q) := by
  have := hA.to_subtype
  let S : Set E := ⋃ q : Fin (m+1) → A, range (F m fun i => (q i : E))
  have hS : dimH S < Module.finrank ℝ E := by
    refine lt_of_le_of_lt (b := (m : ENNReal)) ?_ (by exact_mod_cast hm)
    rw [dimH_iUnion]
    refine iSup_le fun q => ?_
    simpa using (F_smooth hs m fun i => (q i : E)).dimH_range_le
  obtain ⟨w, hw⟩ := (dense_compl_of_dimH_lt_finrank hS).nonempty
  exact ⟨w, fun q hq hwq => hw (mem_iUnion.2 ⟨fun i => ⟨q i, hq i⟩, hwq⟩)⟩

end Join

section Top
variable {d : ℕ}

lemma fixed {h : IoD.Eucl d → IoD.Eucl d} (hc : Continuous h) {B : Set (IoD.Eucl d)} (hB : IsCompact B) (hh : ∀ x, h x ∈ B) : ∃ x, h x = x := by
  obtain ⟨R, hR, hBR⟩ := hB.isBounded.subset_closedBall_lt 0 0
  obtain ⟨x, hx⟩ := IoD.fixedPoint_unit_ball (fun x : IoD.Eucl d => R⁻¹ • h (R • x))
    (by fun_prop) (fun x _ => by
      have := mem_closedBall_zero_iff.1 (hBR (hh (R • x)))
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
      exact inv_mul_le_one_of_le₀ this hR.le)
  refine ⟨R • x, ?_⟩
  conv_rhs => rw [← hx]
  rw [smul_inv_smul₀ hR.ne']

/-- A continuous map at bounded distance from the identity is onto. -/
lemma onto [Group (IoD.Eucl d)] [IsTopologicalGroup (IoD.Eucl d)] {g : IoD.Eucl d → IoD.Eucl d} (hg : Continuous g) {B : Set (IoD.Eucl d)} (hB : IsCompact B)
    (h : ∀ x, x⁻¹ * g x ∈ B) (w : IoD.Eucl d) : ∃ x, g x = w := by
  obtain ⟨x, hx⟩ := fixed (h := fun x => w * (x⁻¹ * g x)⁻¹) (by fun_prop) (hB.inv.image (continuous_const_mul w))
    (fun x => mem_image_of_mem _ (inv_mem_inv.2 (h x)))
  refine ⟨x, ?_⟩
  have : w * (g x)⁻¹ * x = x := by simpa [mul_assoc] using hx
  exact (mul_inv_eq_one.1 (mul_eq_right.1 this)).symm

lemma bumpfun {X : Type} [MetricSpace X] (U : Set X) (hU : IsOpen U) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧ ∀ x, 0 < f x ↔ x ∈ U := by
  by_cases h : U = univ
  · exact ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, by simp [h]⟩
  · have hne : Uᶜ.Nonempty := nonempty_compl.2 h
    refine ⟨fun x => infDist x Uᶜ, continuous_infDist_pt _, fun _ => infDist_nonneg, fun x => ?_⟩
    rw [← hU.isClosed_compl.notMem_iff_infDist_pos hne, notMem_compl_iff]

theorem lower [Group (IoD.Eucl d)] [IsTopologicalGroup (IoD.Eucl d)] (hs : ContDiff ℝ 1 fun q : IoD.Eucl d × IoD.Eucl d => q.1 * q.2)
    (Γ : Subgroup (IoD.Eucl d)) (hΓ : DiscreteTopology Γ) (hq : CompactSpace (IoD.Eucl d ⧸ Γ)) (n : ℕ)
    (H : ∀ D : Set Γ, D.Finite → ∃ (c : Γ → Fin (n+1)) (K : Set Γ), K.Finite ∧
      ∀ x y : Γ, Relation.ReflTransGen (fun a b => c a = c b ∧ a⁻¹ * b ∈ D) x y → x⁻¹ * y ∈ K) : d ≤ n := by
  classical
  by_contra! hn
  have hcl : IsClosed (Γ : Set (IoD.Eucl d)) := Subgroup.isClosed_of_discrete
  have fin : ∀ C : Set (IoD.Eucl d), IsCompact C → (Subtype.val ⁻¹' C : Set Γ).Finite := fun C hC =>
    (hcl.isClosedEmbedding_subtypeVal.isCompact_preimage hC).finite_of_discrete
  -- a ball whose translates cover
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ∀ x : IoD.Eucl d, ∃ γ : Γ, (γ:IoD.Eucl d)⁻¹ * x ∈ (ball (0:IoD.Eucl d) r)⁻¹ := by
    have hopen : ∀ k : ℕ, IsOpen ((QuotientGroup.mk : IoD.Eucl d → IoD.Eucl d ⧸ Γ) '' ball 0 k) := fun k =>
      QuotientGroup.isOpenMap_coe _ isOpen_ball
    obtain ⟨r, hr⟩ := isCompact_univ.elim_directed_cover _ hopen (fun z _ => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      exact mem_iUnion.2 ⟨k, x, by simpa using hk, rfl⟩)
      (directed_of_isDirected_le fun a b hab => image_mono (ball_subset_ball (by exact_mod_cast hab)))
    refine ⟨r, fun x => ?_⟩
    obtain ⟨y, hy, hxy⟩ := hr (mem_univ (QuotientGroup.mk x⁻¹))
    refine ⟨⟨_, QuotientGroup.eq.1 hxy⟩⁻¹, ?_⟩
    simpa using hy
  let V : Set (IoD.Eucl d) := (ball (0:IoD.Eucl d) r)⁻¹
  have hV : IsOpen V := isOpen_ball.inv
  let C : Set (IoD.Eucl d) := (closedBall (0:IoD.Eucl d) r)⁻¹
  have hC : IsCompact C := (isCompact_closedBall _ _).inv
  have hVC : V ⊆ C := inv_subset_inv.2 ball_subset_closedBall
  obtain ⟨c, K, hK, hch⟩ := H _ (fin (C * C⁻¹) (hC.mul hC.inv))
  let R : Γ → Γ → Prop := fun a b => c a = c b ∧ a⁻¹ * b ∈ (Subtype.val ⁻¹' (C * C⁻¹) : Set Γ)
  have Rs : ∀ a b, R a b → R b a := by
    rintro a b ⟨h1, u, hu, v, hv, h2⟩
    refine ⟨h1.symm, v⁻¹, hv, u⁻¹, by simpa using hu, ?_⟩
    have : ((b⁻¹ * a : Γ) : IoD.Eucl d) = ((a⁻¹ * b : Γ) : IoD.Eucl d)⁻¹ := by push_cast; group
    show _ = ((b⁻¹ * a : Γ) : IoD.Eucl d)
    rw [this, ← h2]; simp
  have Rt : ∀ a b, Relation.EqvGen R a b → Relation.ReflTransGen R a b := by
    intro a b h
    induction h with
    | rel _ _ h => exact .single h
    | refl _ => exact .refl
    | symm _ _ _ ih => exact (@Relation.ReflTransGen.stdSymm _ R ⟨Rs⟩).symm _ _ ih
    | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  let rep : Γ → Γ := fun a => (Quot.mk R a).out
  have hrep : ∀ a, a⁻¹ * rep a ∈ K := fun a =>
    hch _ _ (Rt _ _ (Quot.eqvGen_exact (Quot.out_eq (Quot.mk R a)).symm))
  let U : Fin (n+1) → Set (IoD.Eucl d) := fun i => {x | ∃ γ : Γ, c γ = i ∧ (γ:IoD.Eucl d)⁻¹ * x ∈ V}
  have hU : ∀ i, IsOpen (U i) := fun i => by
    have : U i = ⋃ γ : Γ, ⋃ _ : c γ = i, (fun x => (γ:IoD.Eucl d)⁻¹ * x) ⁻¹' V := by ext; simp [U]
    rw [this]
    exact isOpen_iUnion fun γ => isOpen_iUnion fun _ => hV.preimage (continuous_const_mul _)
  choose φ hφc hφ0 hφ using fun i => bumpfun (U i) (hU i)
  let p : Fin (n+1) → IoD.Eucl d → IoD.Eucl d := fun i x => if h : x ∈ U i then (rep h.choose : IoD.Eucl d) else 1
  have pe : ∀ i x (γ : Γ), c γ = i → (γ:IoD.Eucl d)⁻¹ * x ∈ V → p i x = rep γ := by
    intro i x γ h1 h2
    have h : x ∈ U i := ⟨γ, h1, h2⟩
    have h3 := h.choose_spec
    simp only [p, dif_pos h]
    have : Quot.mk R h.choose = Quot.mk R γ := Quot.sound ⟨h3.1.trans h1.symm, _, hVC h3.2, _,
      inv_mem_inv.2 (hVC h2), by push_cast; group⟩
    simp only [rep, this]
  obtain ⟨g, B, hB, hgB, hg⟩ := build (Γ : Set (IoD.Eucl d)) (C⁻¹ * (Subtype.val '' K)) (hC.inv.mul (hK.image _).isCompact) n φ p
    hφc hφ0 (fun i x hx => by
      obtain ⟨γ, h1, h2⟩ := (hφ i x).1 hx
      filter_upwards [(hV.preimage (continuous_const_mul (γ:IoD.Eucl d)⁻¹)).mem_nhds h2] with y hy
      rw [pe i x γ h1 h2, pe i y γ h1 hy]) (fun i x hx => by
      obtain ⟨γ, h1, h2⟩ := (hφ i x).1 hx
      rw [pe i x γ h1 h2]
      refine ⟨⟨((γ:IoD.Eucl d)⁻¹ * x)⁻¹, inv_mem_inv.2 (hVC h2), _, ⟨_, hrep γ, rfl⟩, ?_⟩, (rep γ).2⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group)
  have pos : ∀ x, 0 < ∑ i, φ i x := fun x => by
    obtain ⟨γ, hγ⟩ := hr x
    exact Finset.sum_pos' (fun i _ => hφ0 i x) ⟨c γ, Finset.mem_univ _, (hφ _ _).2 ⟨γ, rfl, hγ⟩⟩
  have hcount : (Γ : Set (IoD.Eucl d)).Countable := by
    have : Countable Γ := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
    exact to_countable _
  obtain ⟨w, hw⟩ := small hs hcount (m := n) (by simpa using hn)
  obtain ⟨x, rfl⟩ := onto (continuous_iff_continuousAt.2 fun x => (hg x (pos x)).1) hB hgB w
  obtain ⟨q, hq, hx⟩ := (hg x (pos x)).2
  exact hw q hq hx

end Top
end OMA.AsdLow

open scoped ContDiff Manifold

/-- A lattice in a `d`-dimensional nilpotent Lie group has asymptotic dimension at least `d`. -/
theorem OMA.solution : OMA.R_mo_233002_R1_H2_R1_H1_R1.H2 := by
  intro d op
  dsimp only
  intro hL _ Γ hΓ hq n H
  let _ : Group (EuclideanSpace ℝ (Fin d)) := op
  have := hL
  have : IsTopologicalGroup (EuclideanSpace ℝ (Fin d)) :=
    topologicalGroup_of_lieGroup (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) ∞
  refine OMA.AsdLow.lower ?_ Γ hΓ hq n H
  have h := contMDiff_mul (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) ∞ (G := EuclideanSpace ℝ (Fin d))
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at h
  exact contDiff_infty.1 h 1
