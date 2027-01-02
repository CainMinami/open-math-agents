import OMAStatements.S_mo_45005_c2

open OMA.S_mo_45005_c2 Metric MeasureTheory Set
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section

namespace Tube
variable {n : ℕ} {r R : ℝ}

private lemma net (s : Set (Space n)) (hs : s ⊆ closedBall 0 R) (hr : 0 < r) :
    ∃ t : Finset (Space n), ↑t ⊆ s ∧
      (↑t : Set (Space n)).PairwiseDisjoint (fun x => ball x (r/2)) ∧
      ∀ y ∈ s, ∃ x ∈ t, dist y x ≤ r := by
  let a : ℝ≥0 := ⟨r/2, by positivity⟩
  have ha : a ≠ 0 := by
    have : 0 < a := show 0 < r/2 by positivity
    positivity
  obtain ⟨u, _, hu, hc⟩ := exists_finite_isCover_of_totallyBounded ha
    ((isCompact_closedBall (0 : Space n) R).totallyBounded.subset hs)
  have hp : packingNumber (2*a) s ≠ ⊤ :=
    ((packingNumber_two_mul_le_externalCoveringNumber a s).trans
      hc.externalCoveringNumber_le_encard).trans_lt hu.encard_lt_top |>.ne
  have ht := Set.encard_ne_top_iff.mp ((encard_maximalSeparatedSet hp).trans_ne hp)
  have he : ((2*a : ℝ≥0) : ℝ) = r := by rw [NNReal.coe_mul, NNReal.coe_ofNat]; change 2 * (r/2) = r; ring
  refine ⟨ht.toFinset, ?_, ?_, ?_⟩
  · rw [ht.coe_toFinset]
    exact maximalSeparatedSet_subset
  · rw [ht.coe_toFinset]
    intro x hx y hy hxy
    have hd := isSeparated_maximalSeparatedSet hx hy hxy
    dsimp only at hd
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, he] at hd
    apply ball_disjoint_ball
    linarith [(ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mp hd]
  · intro y hy
    obtain ⟨x, hx, h⟩ := mem_iUnion₂.mp
      ((isCover_iff_subset_iUnion_closedBall.mp (isCover_maximalSeparatedSet hp)) hy)
    exact ⟨x, ht.mem_toFinset.mpr hx, by simpa only [he] using mem_closedBall.mp h⟩

/- 沿单位法向平移约 1/r 次，所得薄层两两不交。 -/
private lemma slab {s : Set (Space n)} {y v : Space n} {L : ℝ}
    (hr : 0 < r) (hL : 0 < L) (hv : ‖v‖ = 1) (hm : MeasurableSet s)
    (hs : ∀ z ∈ s, ‖z - y‖ < L ∧ |⟪z - y, v⟫| < L*r) :
    volume.real s ≤ r * volume.real (ball y (3*L)) := by
  let N := ⌈1 / r⌉₊
  let w (i : ℕ) := ((i : ℝ) * (2*L*r)) • v
  let A (i : ℕ) := (fun z => w i + z) ⁻¹' s
  have hd : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint A := by
    have aux : ∀ i j : ℕ, i < j → Disjoint (A i) (A j) := by
      intro i j hij
      refine Set.disjoint_left.mpr ?_
      intro z hi hj
      have h₁ := (abs_lt.mp (hs (w i + z) hi).2).1
      have h₂ := (abs_lt.mp (hs (w j + z) hj).2).2
      simp only [w, add_sub_assoc, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hv, one_pow, mul_one] at h₁ h₂
      have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ 2*L*r by positivity)]
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with hij | hji
    · exact aux i j hij
    · exact (aux j i hji).symm
  have hsub : ∀ i ∈ Finset.range N, A i ⊆ ball y (3*L) := by
    intro i hi z hz
    have h : (i : ℝ) * r < 1 := (lt_div_iff₀ hr).mp (Nat.lt_ceil.mp (Finset.mem_range.mp hi))
    have hw : ‖w i‖ < 2*L := by
      unfold w
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hv]
      linarith [mul_lt_mul_of_pos_left h (show 0 < 2*L by positivity)]
    rw [mem_ball, dist_eq_norm, show z - y = (w i + z - y) - w i by abel]
    exact (norm_sub_le _ _).trans_lt (by linarith [(hs (w i + z) hz).1])
  have hsum : (N : ℝ) * volume.real s ≤ volume.real (ball y (3*L)) := by
    have h := measureReal_mono (μ := volume) (iUnion₂_subset hsub) (measure_ball_lt_top.ne)
    rw [measureReal_biUnion_finset hd
      (fun i _ => hm.preimage (measurable_const.add measurable_id))
      (fun i hi => (measure_mono (hsub i hi) |>.trans_lt measure_ball_lt_top).ne)] at h
    simpa [measureReal_def, A, measure_preimage_add] using h
  have hN : 1 ≤ (N : ℝ) * r := (div_le_iff₀ hr).mp (Nat.le_ceil _)
  calc
    volume.real s ≤ ((N : ℝ) * r) * volume.real s := le_mul_of_one_le_left measureReal_nonneg hN
    _ = r * ((N : ℝ) * volume.real s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hr.le

private lemma normal (D : Space n →L[ℝ] Space n) (h : ¬ Function.Surjective D) :
    ∃ v : Space n, ‖v‖ = 1 ∧ ∀ z, ⟪D z, v⟫ = 0 := by
  let W := LinearMap.range D.toLinearMap
  have hn : W ≠ ⊤ := fun ht => h (LinearMap.range_eq_top.mp ht)
  have hb : Wᗮ ≠ ⊥ := fun he => hn (Submodule.orthogonal_eq_bot_iff.mp he)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  refine ⟨NormedSpace.normalize v, NormedSpace.norm_normalize hv0, fun z => ?_⟩
  exact (W.mem_orthogonal _).mp (Wᗮ.smul_mem (‖v‖⁻¹ : ℝ) hv) _ ⟨z, rfl⟩

private def patch (f : Space n → Space n) (R r : ℝ) (x : Space n) :=
  thickening (r^2) (f '' (closedBall 0 R ∩ closedBall x r))

/- 在半径 r 的球上沿法向的一阶项为零，二阶余项由两次中值不等式控制。 -/
private lemma local_bound {f : Space n → Space n} {K : ℝ}
    (hf : ContDiff ℝ 2 f) (hK : 0 ≤ K)
    (h₁ : ∀ x ∈ closedBall (0 : Space n) R, ‖fderiv ℝ f x‖ ≤ K)
    (h₂ : ∀ x ∈ closedBall (0 : Space n) R, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ K)
    (hr : 0 < r) (hr' : r ≤ 1) {x : Space n} (hx : x ∈ closedBall 0 R)
    (hc : ¬ Function.Surjective (fderiv ℝ f x)) :
    volume (patch f R r x) ≠ ⊤ ∧
    volume.real (patch f R r x) ≤ r * ((6*(K+1))^n * volume.real (ball x (r/2))) := by
  obtain ⟨v, hv, hperp⟩ := normal _ hc
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have cv := convex_closedBall (0 : Space n) R
  have df := hf.differentiable (by norm_num)
  have ddf := hdf.differentiable (by norm_num)
  have hloc : ∀ z ∈ patch f R r x,
      ‖z - f x‖ < (K+1)*r ∧ |⟪z - f x, v⟫| < (K+1)*r*r := by
    intro z hz
    obtain ⟨_, ⟨y, ⟨hy, hxy⟩, rfl⟩, hz'⟩ := mem_thickening_iff.mp hz
    rw [dist_eq_norm] at hz'
    rw [mem_closedBall, dist_eq_norm] at hxy
    have hnear : ∀ u ∈ closedBall (0 : Space n) R ∩ closedBall x r,
        ‖fderiv ℝ f u - fderiv ℝ f x‖ ≤ K*r := by
      intro u hu
      refine (cv.norm_image_sub_le_of_norm_fderiv_le (fun a _ => ddf a) h₂ hx hu.1).trans ?_
      exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hu.2) hK
    have ht := (cv.inter (convex_closedBall x r)).norm_image_sub_le_of_norm_fderiv_le'
      (fun a _ => df a) hnear ⟨hx, mem_closedBall_self hr.le⟩ ⟨hy, by rwa [mem_closedBall, dist_eq_norm]⟩
    have ht' := ht.trans (mul_le_mul_of_nonneg_left hxy (by positivity))
    have hfy := (cv.norm_image_sub_le_of_norm_fderiv_le (fun a _ => df a) h₁ hx hy).trans
      (mul_le_mul_of_nonneg_left hxy hK)
    rw [show z - f x = (z - f y) + (f y - f x) by abel]
    constructor
    · refine (norm_add_le _ _).trans_lt ?_
      nlinarith [mul_le_mul_of_nonneg_left hr' hr.le]
    · rw [inner_add_left]
      have hproj := abs_real_inner_le_norm (f y - f x - fderiv ℝ f x (y-x)) v
      rw [inner_sub_left, hperp, sub_zero, hv, mul_one] at hproj
      have he := abs_real_inner_le_norm (z - f y) v
      rw [hv, mul_one] at he
      refine (abs_add_le _ _).trans_lt ?_
      linarith
  constructor
  · have hs : patch f R r x ⊆ ball (f x) ((K+1)*r) :=
      fun z hz => by rw [mem_ball, dist_eq_norm]; exact (hloc z hz).1
    exact ((measure_mono hs).trans_lt measure_ball_lt_top).ne
  · refine (slab hr (by positivity) hv isOpen_thickening.measurableSet hloc).trans_eq ?_
    rw [show 3*((K+1)*r) = 6*(K+1)*(r/2) by ring, Measure.addHaar_real_ball_center volume x]
    simp only [measureReal_def, Measure.addHaar_ball_mul_of_pos volume (f x)
      (show 0 < 6*(K+1) by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ (6*(K+1))^n by positivity),
      Space, finrank_euclideanSpace, Fintype.card_fin]

private def constantBound (n : ℕ) (R K : ℝ) :=
  (6*(K+1))^n * volume.real (ball (0 : Space n) (R+1)) + 1

private lemma positive_bound (n : ℕ) (R : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    0 < constantBound n R K := by
  unfold constantBound
  positivity

private lemma estimate {f : Space n → Space n} {K : ℝ}
    (hf : ContDiff ℝ 2 f) (hK : 0 ≤ K)
    (h₁ : ∀ x ∈ closedBall (0 : Space n) R, ‖fderiv ℝ f x‖ ≤ K)
    (h₂ : ∀ x ∈ closedBall (0 : Space n) R, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ K)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    volume (thickening ε (criticalValues R f)) ≤
      ENNReal.ofReal (constantBound n R K * Real.sqrt ε) := by
  let r := Real.sqrt ε
  have hr : 0 < r := Real.sqrt_pos.mpr hε
  have hr' : r ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hε'
  let s := {x ∈ closedBall (0 : Space n) R | ¬ Function.Surjective (fderiv ℝ f x)}
  obtain ⟨t, hsub, hdis, hcover⟩ := net s (fun _ h => h.1) hr
  have hpatch := fun (x : Space n) (hx : x ∈ t) =>
    local_bound hf hK h₁ h₂ hr hr' (hsub hx).1 (hsub hx).2
  have hc : thickening ε (criticalValues R f) ⊆ ⋃ x ∈ t, patch f R r x := by
    intro z hz
    obtain ⟨_, ⟨y, hy, rfl⟩, hz'⟩ := mem_thickening_iff.mp hz
    obtain ⟨x, hx, hxy⟩ := hcover y hy
    refine mem_iUnion₂.mpr ⟨x, hx, mem_thickening_iff.mpr
      ⟨f y, ⟨y, ⟨hy.1, hxy⟩, rfl⟩, ?_⟩⟩
    rwa [show r^2 = ε from Real.sq_sqrt hε.le]
  have hb : (⋃ x ∈ t, ball x (r/2)) ⊆ ball (0 : Space n) (R+1) := by
    intro z hz
    obtain ⟨x,hx,hzx⟩ := mem_iUnion₂.mp hz
    apply mem_ball.mpr
    exact (dist_triangle z x 0).trans_lt
      (by linarith [mem_ball.mp hzx, mem_closedBall.mp (hsub hx).1])
  have hsum := measureReal_mono (μ := volume) hb measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hdis (fun _ _ => measurableSet_ball)] at hsum
  have hfin : volume (⋃ x ∈ t, patch f R r x) ≠ ⊤ :=
    (measure_biUnion_lt_top t.finite_toSet (fun x hx => (hpatch x hx).1.lt_top)).ne
  refine (measure_mono hc).trans ?_
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  refine (measureReal_biUnion_finset_le t (patch f R r) (μ := volume)).trans ?_
  refine (Finset.sum_le_sum (fun x hx => (hpatch x hx).2)).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  unfold constantBound
  calc
    _ ≤ r * ((6*(K+1))^n * volume.real (ball (0 : Space n) (R+1))) := by gcongr
    _ ≤ _ := by change _ ≤ _ * r; nlinarith


section Family

variable {P G : Type} [AddCommGroup P] [Module ℝ P]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  (F : P →ₗ[ℝ] Space n → G) (hF : ∀ p, ContDiff ℝ 1 (F p))

private def derivativeFamily (h : ∀ p, ContDiff ℝ 1 (F p)) :
    P →ₗ[ℝ] Space n → (Space n →L[ℝ] G) where
  toFun p := fderiv ℝ (F p)
  map_add' p q := by
    rw [map_add]
    funext x
    exact fderiv_add ((h p).differentiable one_ne_zero x) ((h q).differentiable one_ne_zero x)
  map_smul' c p := by
    rw [map_smul]
    funext x
    exact fderiv_const_smul ((h p).differentiable one_ne_zero x) c

private def onBall (R : ℝ) (h : ∀ p, Continuous (F p)) :
    P →ₗ[ℝ] C(↥(closedBall (0 : Space n) R), G) where
  toFun p := ⟨fun x => F p x, (h p).comp continuous_subtype_val⟩
  map_add' p q := by ext x; simp
  map_smul' c p := by ext x; simp

private lemma bounded_lift {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ P]
    (A : P →ₗ[ℝ] X) (D : P →ₗ[ℝ] Y) {B : ℝ} (hB : 0 ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p, ‖A p‖ ≤ B → ∃ q, A q = A p ∧ ‖D q‖ ≤ M := by
  obtain ⟨g, hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨C, hC, hc⟩ := (LinearMap.toContinuousLinearMap (D.comp g)).bound
  refine ⟨C * B, by positivity, ?_⟩
  intro p hp
  let u := A.rangeRestrict p
  exact ⟨g u, congrArg Subtype.val (LinearMap.congr_fun hg u),
    (hc u).trans (mul_le_mul_of_nonneg_left hp hC.le)⟩

/- 闭球上限制相同的映射，其导数在整个闭球上也相同。
   因此可从有限维限制空间线性选取代表元，并在该空间使用算子范数。 -/
include hF in
private lemma uniform_derivative [FiniteDimensional ℝ P] (hR : 0 < R) {B : ℝ} (hB : 0 ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p, (∀ x ∈ closedBall (0 : Space n) R, ‖F p x‖ ≤ B) →
      ∀ x ∈ closedBall (0 : Space n) R, ‖fderiv ℝ (F p) x‖ ≤ M := by
  let A := onBall F R (fun p => (hF p).continuous)
  let D := onBall (derivativeFamily F hF) R (fun p => (hF p).continuous_fderiv one_ne_zero)
  obtain ⟨M, hM, h⟩ := bounded_lift A D hB
  refine ⟨M, hM, ?_⟩
  intro p hp x hx
  obtain ⟨q, he, hq⟩ := h p ((ContinuousMap.norm_le (A p) hB).mpr fun y => hp y y.property)
  have heq : EqOn (F q) (F p) (closedBall 0 R) := by
    intro y hy
    exact DFunLike.congr_fun he ⟨y, hy⟩
  have hd : UniqueDiffWithinAt ℝ (closedBall 0 R) x :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hR)⟩ x hx
  have he' := fderivWithin_congr' (𝕜 := ℝ) heq hx
  rw [fderivWithin_eq_fderiv hd ((hF q).differentiable one_ne_zero x),
      fderivWithin_eq_fderiv hd ((hF p).differentiable one_ne_zero x)] at he'
  rw [← he']
  exact ((D q).norm_coe_le_norm ⟨x, hx⟩).trans hq

end Family

private abbrev Coeff (n d : ℕ) := Fin n → MvPolynomial.restrictTotalDegree (Fin n) ℝ d

private def poly (n d : ℕ) : Coeff n d →ₗ[ℝ] Space n → Space n where
  toFun p x := WithLp.toLp 2 (fun i => MvPolynomial.eval (fun j => x j) (p i).val)
  map_add' p q := by
    funext x
    ext i
    change MvPolynomial.eval _ ((p i).val + (q i).val) = _ + _
    rw [map_add]
    rfl
  map_smul' c p := by
    funext x
    ext i
    change MvPolynomial.eval _ (c • (p i).val) = c * _
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    rfl

private lemma poly_smooth {d : ℕ} (p : Coeff n d) : ContDiff ℝ 2 (poly n d p) := by
  have allpoly : ∀ q : MvPolynomial (Fin n) ℝ,
      ContDiff ℝ 2 (fun x : Space n => MvPolynomial.eval (fun j => x j) q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.eval_C]; exact contDiff_const
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact hp.mul (contDiff_piLp_apply 2)
  exact contDiff_euclidean.mpr fun i => allpoly (p i).val

end Tube

open Tube

theorem OMA.solution : type_of% @OMA.S_mo_45005_c2.main := by
  intro n R hR
  constructor
  · intro f hf
    have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    have hc := isCompact_closedBall (0 : Space n) R
    obtain ⟨A, hA⟩ := hc.exists_bound_of_continuousOn hd.continuous.continuousOn
    obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn
      (hd.continuous_fderiv one_ne_zero).continuousOn
    let K := max (max A B) 0
    have hK : 0 ≤ K := le_max_right _ _
    refine ⟨constantBound n R K, positive_bound n R hK, estimate hf hK ?_ ?_⟩
    · exact fun x hx => ((hA x hx).trans (le_max_left _ B)).trans (le_max_left _ _)
    · exact fun x hx => ((hB x hx).trans (le_max_right A _)).trans (le_max_left _ _)
  · intro d B hB
    have hf : ∀ p, ContDiff ℝ 1 (poly n d p) := fun p => (poly_smooth p).of_le (by norm_num)
    obtain ⟨A, hA, ha⟩ := uniform_derivative (poly n d) hf hR hB.le
    have hd : ∀ p, ContDiff ℝ 1 (derivativeFamily (poly n d) hf p) :=
      fun p => (poly_smooth p).fderiv_right (by norm_num)
    obtain ⟨D, _, hd'⟩ := uniform_derivative (derivativeFamily (poly n d) hf) hd hR hA
    have hK : 0 ≤ max A D := hA.trans (le_max_left _ _)
    refine ⟨constantBound n R (max A D), positive_bound n R hK, ?_⟩
    intro f hpoly him
    choose q hq heq using hpoly
    let p : Coeff n d := fun i => ⟨q i, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hq i)⟩
    have he : f = poly n d p := by
      funext x
      ext i
      exact heq i x
    rw [he] at him ⊢
    have hb : ∀ x ∈ closedBall (0 : Space n) R, ‖poly n d p x‖ ≤ B := by
      intro x hx
      simpa only [mem_closedBall, dist_zero_right] using him hx
    have h₁ := ha p hb
    have h₂ := hd' p h₁
    exact estimate (poly_smooth p) hK
      (fun x hx => (h₁ x hx).trans (le_max_left _ _))
      (fun x hx => (h₂ x hx).trans (le_max_right _ _))

end

