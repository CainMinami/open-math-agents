import OMAStatements.S_mo_105910_c2

open scoped RealInnerProductSpace
open Submodule NormedSpace
namespace OMA.S_mo_105910_c2

variable {n k : ℕ} {m p : Pose} {a b : Fin n → V} {r : Fin n}

private lemma size_nn (m : Pose) : 0 ≤ size m :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private lemma side_le (m : Pose) (j : Fin 3) : ‖m j - m 0‖ ≤ size m :=
  Finset.single_le_sum (f := fun l => ‖m l - m 0‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)

private lemma limit_pos (m : Pose) (a : Fin n → V) : 0 < limitB m a := by
  have := size_nn m
  unfold limitB initialBound
  positivity

private lemma radius_pos (m : Pose) (a b : Fin n → V) (r : Fin n) : 0 < radius m a b r := by
  have := limit_pos m a
  unfold radius
  positivity

private lemma proj_le (v x : V) : ‖normalPart v x‖ ≤ ‖x‖ :=
  Submodule.norm_starProjection_apply_le _ _

private lemma centered_le (hp : Rigid m p) (hz : p 0 = 0) (g : Labels n) (b : Fin n → V) :
    cost a b p g ≤ initialBound m a := by
  apply Finset.sum_le_sum
  intro i _
  have hi := hp (g i) 0
  rw [hz, sub_zero] at hi
  exact (proj_le _ _).trans ((norm_sub_le _ _).trans (add_le_add_left
    (hi.le.trans (side_le m (g i))) _))

private lemma bound_proj (hp : Rigid m p) (g : Labels n)
    (hc : cost a b p g ≤ initialBound m a) (i : Fin n) :
    ‖normalPart (b i - a i) (p 0)‖ ≤ limitB m a := by
  let L := normalPart (b i - a i)
  have hi : ‖L (p (g i) - a i)‖ ≤ cost a b p g :=
    Finset.single_le_sum (f := fun t => ‖normalPart (b t - a t) (p (g t) - a t)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have ha : ‖a i‖ ≤ ∑ t, ‖a t‖ :=
    Finset.single_le_sum (f := fun t => ‖a t‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have he : L (p 0) = L (p (g i) - a i) - L (p (g i) - p 0) + L (a i) := by
    simp only [map_sub]
    abel
  change ‖L (p 0)‖ ≤ _
  rw [he]
  apply (norm_add_le _ _).trans
  have hs : ‖L (p (g i) - p 0)‖ ≤ size m :=
    (proj_le _ _).trans ((hp _ _).le.trans (side_le m _))
  have ht : ‖L (a i)‖ ≤ ∑ t, ‖a t‖ := (proj_le _ _).trans ha
  unfold limitB
  linarith [norm_sub_le (L (p (g i) - a i)) (L (p (g i) - p 0))]

/- 将参考点拆为平行、垂直于参考线的两个分量。若所有投影都消去
平行分量，可以将它直接删去。否则任一个非零投影都给出其长度上界。 -/
private lemma bounded_shift (r : Fin n) (x : V)
    (h : ∀ i, ‖normalPart (b i - a i) x‖ ≤ limitB m a) :
    ∃ y : V, ‖y‖ ≤ radius m a b r ∧
      ∀ i, normalPart (b i - a i) y = normalPart (b i - a i) x := by
  let v := b r - a r
  let L := fun i => normalPart (b i - a i)
  let y := L r x
  have hy : ‖y‖ ≤ limitB m a := h r
  let t : ℝ := ⟪v, x⟫ / ‖v‖ ^ 2
  have he : x = y + t • v := by
    change x = (ℝ ∙ v)ᗮ.starProjection x + t • v
    rw [starProjection_orthogonal_val, starProjection_singleton]
    simp [t]
  have hh (i) : L i x = L i y + t • L i v := by
    conv => lhs; rw [he, map_add, map_smul]
  have hB := limit_pos m a
  let f := fun i => (2 * limitB m a / ‖L i v‖) * ‖v‖
  have hf (i) : 0 ≤ f i := by unfold f; positivity
  change ∃ z, ‖z‖ ≤ limitB m a + ∑ i, f i ∧ ∀ i, L i z = L i x
  by_cases hz : ∀ i, L i v = 0
  · refine ⟨y, hy.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hf i)), ?_⟩
    intro i
    simpa only [hz i, smul_zero, add_zero] using (hh i).symm
  push Not at hz
  obtain ⟨i, hi⟩ := hz
  refine ⟨x, ?_, fun _ => rfl⟩
  have ht : |t| ≤ 2 * limitB m a / ‖L i v‖ := by
    rw [le_div_iff₀ (norm_pos_iff.mpr hi), ← Real.norm_eq_abs, ← norm_smul,
      show t • L i v = L i x - L i y by rw [hh i]; abel]
    have hx : ‖L i x‖ ≤ limitB m a := h i
    have hy' : ‖L i y‖ ≤ limitB m a := (proj_le _ _).trans hy
    linarith [norm_sub_le (L i x) (L i y)]
  have htv : ‖t • v‖ ≤ f i := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hy (htv.trans
    (Finset.single_le_sum (f := f) (fun j _ => hf j) (Finset.mem_univ i))))

private lemma reduce_pose (r : Fin n) (hp : Rigid m p) (g : Labels n) (a b : Fin n → V) :
    ∃ q, Rigid m q ∧ ‖q 0‖ ≤ radius m a b r ∧ cost a b q g ≤ cost a b p g := by
  by_cases hc : cost a b p g ≤ initialBound m a
  · obtain ⟨y, hy, he⟩ := bounded_shift r (p 0) (bound_proj hp g hc)
    refine ⟨fun j => y + (p j - p 0), ?_, by simpa using hy, le_of_eq ?_⟩
    · intro i j
      simpa using hp i j
    · unfold cost
      apply Finset.sum_congr rfl
      intro i _
      simp only [map_sub, map_add, he i]
      congr 1
      abel
  · let q : Pose := fun j => m j - m 0
    have hq : Rigid m q := by intro i j; simp [q]
    have hz : q 0 = 0 := sub_self _
    exact ⟨q, hq, by rw [hz, norm_zero]; exact (radius_pos _ _ _ _).le,
      (centered_le hq hz g b).trans (le_of_not_ge hc)⟩

private lemma compact_rigid (m : Pose) (R : ℝ) (hR : 0 < R) :
    IsCompact {q : Pose | Rigid m q ∧ ‖q 0‖ ≤ R} := by
  have hcl : IsClosed {q : Pose | Rigid m q ∧ ‖q 0‖ ≤ R} := by
    apply IsClosed.inter
    · change IsClosed {q : Pose | ∀ i j, ‖q i - q j‖ = ‖m i - m j‖}
      simp only [Set.ofPred_forall]
      apply isClosed_iInter
      intro i
      apply isClosed_iInter
      intro j
      exact isClosed_eq (show Continuous (fun q : Pose => ‖q i - q j‖) by fun_prop) continuous_const
    · exact isClosed_le (show Continuous (fun q : Pose => ‖q 0‖) by fun_prop) continuous_const
  apply (isCompact_closedBall (0 : Pose) (size m + R)).of_isClosed_subset hcl
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (add_nonneg (size_nn m) hR.le)).mpr
  intro j
  have h := hq.1 j 0
  have h0 : ‖q 0‖ ≤ R := hq.2
  linarith [norm_sub_norm_le (q j) (q 0), side_le m j]

private lemma fixed_min (m : Pose) (a b : Fin n → V) (r : Fin n) (g : Labels n) :
    ∃ p, Rigid m p ∧ ‖p 0‖ ≤ radius m a b r ∧
      ∀ q, Rigid m q → cost a b p g ≤ cost a b q g := by
  let R := radius m a b r
  let K := {q : Pose | Rigid m q ∧ ‖q 0‖ ≤ R}
  have hR : 0 < R := radius_pos _ _ _ _
  have hK : IsCompact K := compact_rigid m R hR
  have hne : K.Nonempty := by
    refine ⟨fun j => m j - m 0, ?_, ?_⟩
    · intro i j
      simp
    · simpa using hR.le
  have hct : Continuous (fun p => cost a b p g) := by
    unfold cost
    fun_prop
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hct.continuousOn
  refine ⟨p, hp.1, hp.2, ?_⟩
  intro q hq
  obtain ⟨z, hz, hz0, hzc⟩ := reduce_pose r hq g a b
  exact (hmin (show z ∈ K from ⟨hz, hz0⟩)).trans hzc

private lemma optimal (hn : 200 < n) (m : Pose) (a b : Fin n → V) (r : Fin n) :
    ∃ p g, Rigid m p ∧ ‖p 0‖ ≤ radius m a b r ∧ Function.Surjective g ∧
      ∀ q h, Rigid m q → Function.Surjective h → cost a b p g ≤ cost a b q h := by
  classical
  let G := Finset.univ.filter (fun g : Labels n => Function.Surjective g)
  have hne : G.Nonempty := by
    let e := Fin.castLE (show 3 ≤ n by omega)
    have he : Function.Injective e := Fin.castLE_injective _
    exact ⟨Function.invFun e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Function.leftInverse_invFun he).surjective⟩⟩
  choose p hp hR hmin using fixed_min m a b r
  obtain ⟨g, hg, hm⟩ := G.exists_min_image (fun g => cost a b (p g) g) hne
  refine ⟨p g, g, hp g, hR g, (Finset.mem_filter.mp hg).2, ?_⟩
  intro q h hq hh
  exact (hm h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)).trans (hmin h q hq)

private lemma rigid_place (m : Pose) (R : ℝ) (s : Index n k) : Rigid m (place m R s) := by
  intro i j
  simp only [place, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right,
    LinearIsometryEquiv.norm_map]

/- 第一次反射对准第一条边。由三边相等，第二条边所需的修正
垂直于已经对准的边，因此第二次反射不改变第一条边。 -/
private lemma two_mirrors (hp : Rigid m p) :
    ∃ u v : V, ∀ j, p j = p 0 + mirror v (mirror u (m j - m 0)) := by
  let u := (m 1 - m 0) - (p 1 - p 0)
  let z := mirror u (m 2 - m 0)
  let v := z - (p 2 - p 0)
  have h1 : mirror u (m 1 - m 0) = p 1 - p 0 := reflection_sub (hp 1 0).symm
  have hz : ‖z‖ = ‖p 2 - p 0‖ := by
    unfold z
    rw [LinearIsometryEquiv.norm_map, hp 2 0]
  have h2 : mirror v z = p 2 - p 0 := reflection_sub hz
  have hd : ‖(p 1 - p 0) - z‖ = ‖(p 1 - p 0) - (p 2 - p 0)‖ := by
    unfold z
    rw [← h1, ← map_sub, LinearIsometryEquiv.norm_map, h1,
      sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, hp 1 2]
  have hfix : mirror v (p 1 - p 0) = p 1 - p 0 := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_left]
    unfold v
    rw [inner_sub_right]
    have hs := congrArg (fun t : ℝ => t ^ 2) hd
    rw [norm_sub_sq_real _ z, norm_sub_sq_real _ (p 2 - p 0), hz] at hs
    linarith
  refine ⟨u, v, ?_⟩
  intro j
  fin_cases j
  · simp
  · change p 1 = p 0 + mirror v (mirror u (m 1 - m 0))
    rw [h1, hfix, add_sub_cancel]
  · change p 2 = p 0 + mirror v z
    rw [h2, add_sub_cancel]

private lemma mirror_normalize (u : V) : mirror (normalize u) = mirror u := by
  by_cases h : u = 0
  · simp [h]
  unfold mirror NormedSpace.normalize
  exact congrArg (fun K : Submodule ℝ V => Kᗮ.reflection)
    (span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr h))) u)

private lemma mirror_formula (u x : V) (hu : u = 0 ∨ ‖u‖ = 1) :
    mirror u x = x - (2 : ℝ) • (⟪u, x⟫ • u) := by
  unfold mirror
  rw [reflection_orthogonal_apply, reflection_singleton_apply]
  rcases hu with rfl | h
  · simp
  · simp [h, two_smul, neg_sub]

private lemma grid_scalar (hk : 0 < k) (x : ℝ) (hx : |x| ≤ 1) :
    ∃ i : Fin (2 * k + 1), |((i.val : ℝ) - k) / k - x| ≤ 1 / k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let y := (x + 1) * k
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  have hy : 0 ≤ y := mul_nonneg (by linarith) hk'.le
  have hu' : ⌊y⌋₊ ≤ 2 * k := by
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) hk'.le
  refine ⟨⟨⌊y⌋₊, Nat.lt_succ_of_le hu'⟩, ?_⟩
  change |((⌊y⌋₊ : ℝ) - k) / k - x| ≤ 1 / k
  rw [div_sub' hk'.ne', abs_div, abs_of_pos hk', div_le_div_iff_of_pos_right hk']
  have h₁ := Nat.floor_le hy
  have h₂ := Nat.lt_floor_add_one y
  unfold y at h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma grid_near (hk : 0 < k) (x : V) (hx : ‖x‖ ≤ 1) :
    ∃ u : Grid k, ‖node u - x‖ ≤ 3 / k := by
  have h (i : Fin 3) : |x i| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x i).trans hx
  choose u hu using fun i => grid_scalar hk _ (h i)
  refine ⟨u, ?_⟩
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _i : Fin 3, (1 / (k : ℝ)) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [Real.norm_eq_abs]
      exact hu i
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
      norm_num

private lemma grid_translation (hk : 0 < k) (x : V) {R : ℝ} (hR : 0 < R) (hx : ‖x‖ ≤ R) :
    ∃ u : Grid k, ‖R • node u - x‖ ≤ R * (3 / k) := by
  have hn : ‖R⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_le_iff₀ hR, mul_one]
    exact hx
  obtain ⟨u, hu⟩ := grid_near hk _ hn
  refine ⟨u, ?_⟩
  have h := mul_le_mul_of_nonneg_left hu hR.le
  have he : ‖R • (node u - R⁻¹ • x)‖ ≤ R * (3 / k) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact h
  rwa [smul_sub, smul_inv_smul₀ hR.ne'] at he

private lemma norm_unit_or_zero {u : V} (h : u = 0 ∨ ‖u‖ = 1) : ‖u‖ ≤ 1 := by
  rcases h with rfl | h
  · simp
  · exact h.le

private lemma normalized_cases (x : V) : normalize x = 0 ∨ ‖normalize x‖ = 1 := by
  by_cases h : x = 0
  · left; simp [h]
  · exact Or.inr (norm_normalize h)

private lemma norm_round (x y : V) (hy : ‖y‖ = 1) :
    ‖normalize x - y‖ ≤ 2 * ‖x - y‖ := by
  have hn : ‖normalize x - x‖ ≤ ‖x - y‖ := by
    have he : normalize x - x = (1 - ‖x‖) • normalize x := by
      rw [sub_smul, one_smul, norm_smul_normalize]
    rw [he, norm_smul, Real.norm_eq_abs]
    have h := abs_norm_sub_norm_le x y
    rw [hy, abs_sub_comm] at h
    exact (mul_le_of_le_one_right (abs_nonneg _) (norm_unit_or_zero (normalized_cases x))).trans h
  have h := dist_triangle (normalize x) x y
  simp only [dist_eq_norm] at h
  linarith

private lemma mirror_diff {u v : V} (hu : u = 0 ∨ ‖u‖ = 1) (hv : v = 0 ∨ ‖v‖ = 1) (x : V) :
    ‖mirror u x - mirror v x‖ ≤ 4 * ‖u - v‖ * ‖x‖ := by
  have ha : ‖⟪u, x⟫ • (u - v)‖ ≤ ‖u - v‖ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_unit_or_zero hu))) (norm_nonneg _)
  have hb : ‖⟪u - v, x⟫ • v‖ ≤ ‖u - v‖ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (norm_unit_or_zero hv)).trans
      (abs_real_inner_le_norm _ _)
  have he : ⟪u, x⟫ • u - ⟪v, x⟫ • v =
      ⟪u, x⟫ • (u - v) + ⟪u - v, x⟫ • v := by
    rw [inner_sub_left, smul_sub, sub_smul]
    abel
  rw [mirror_formula u x hu, mirror_formula v x hv, sub_sub_sub_cancel_left,
    norm_sub_rev, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2), he]
  linarith [norm_add_le (⟪u, x⟫ • (u - v)) (⟪u - v, x⟫ • v)]

private lemma grid_mirror (hk : 0 < k) (u : V) :
    ∃ w : Grid k, ∀ x : V, ‖mirror (node w) x - mirror u x‖ ≤ (24 / k) * ‖x‖ := by
  by_cases h : u = 0
  · let w : Grid k := fun _ => ⟨k, by omega⟩
    have hw : node w = 0 := by
      ext i
      simp [node, w]
    refine ⟨w, ?_⟩
    intro x
    rw [hw, h, sub_self, norm_zero]
    positivity
  have hu := norm_normalize h
  obtain ⟨w, hw⟩ := grid_near hk (normalize u) hu.le
  refine ⟨w, ?_⟩
  intro x
  rw [← mirror_normalize (node w), ← mirror_normalize u]
  apply (mirror_diff (normalized_cases _) (normalized_cases _) x).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [show (24 : ℝ) / k = 8 * (3 / k) by ring]
  linarith [norm_round (node w) (normalize u) hu]

private lemma triangle (x y z : V) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

private lemma approximate (hk : 0 < k) (hp : Rigid m p)
    (hR : ‖p 0‖ ≤ radius m a b r) (reps : Fin 3 → Fin n) :
    ∃ s : Index n k, s.2 = reps ∧ ∀ j,
      ‖place m (radius m a b r) s j - p j‖ ≤ (3 * radius m a b r + 48 * size m) / k := by
  let R := radius m a b r
  obtain ⟨u, v, huv⟩ := two_mirrors hp
  obtain ⟨w, hw⟩ := grid_translation hk _ (radius_pos _ _ _ _) hR
  obtain ⟨c, hc⟩ := grid_mirror hk u
  obtain ⟨d, hd⟩ := grid_mirror hk v
  refine ⟨((w, c, d), reps), rfl, ?_⟩
  intro j
  let x := m j - m 0
  have hx : ‖x‖ ≤ size m := side_le m j
  have hrot : ‖mirror (node d) (mirror (node c) x) - mirror v (mirror u x)‖ ≤
      (24 / k) * size m + (24 / k) * size m := by
    apply (triangle _ (mirror (node d) (mirror u x)) _).trans
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    have h₁ := hd (mirror u x)
    rw [LinearIsometryEquiv.norm_map] at h₁
    have h₂ := mul_le_mul_of_nonneg_left hx (show 0 ≤ (24 : ℝ) / k by positivity)
    exact add_le_add ((hc x).trans h₂) (h₁.trans h₂)
  change ‖(R • node w + mirror (node d) (mirror (node c) x)) - p j‖ ≤
    (3 * R + 48 * size m) / k
  rw [huv j]
  have he (z z' t t' : V) : (z + t) - (z' + t') = (z - z') + (t - t') := by abel
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add hw hrot).trans
  change R * (3 / k) + _ ≤ _
  exact le_of_eq (by ring)

private lemma cost_near (a b : Fin n → V) (p q : Pose) (g : Labels n) {D : ℝ}
    (h : ∀ j, ‖q j - p j‖ ≤ D) :
    cost a b q g ≤ cost a b p g + n * D := by
  unfold cost
  calc
    _ ≤ ∑ i, (‖normalPart (b i - a i) (p (g i) - a i)‖ + D) := by
      apply Finset.sum_le_sum
      intro i _
      apply sub_le_iff_le_add'.mp
      apply (norm_sub_norm_le _ _).trans
      rw [← map_sub, sub_sub_sub_cancel_right]
      exact (proj_le _ _).trans (h _)
    _ = _ := by simp [Finset.sum_add_distrib]

private lemma nearest_le (d : Fin 3 → ℝ) (j : Fin 3) : d (nearest d) ≤ d j := by
  unfold nearest
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl <;> split_ifs <;> linarith

private lemma assign_surj (a b : Fin n → V) (p : Pose) {w : Fin 3 → Fin n}
    (hw : Function.Injective w) : Function.Surjective (assign a b p w) := by
  intro j
  refine ⟨w j, ?_⟩
  fin_cases j <;> simp [assign, hw.eq_iff]

/- 任意满射都能选出三条代表线。固定这些线后，逐条取最近顶点不会增大总和。 -/
private lemma assign_le (a b : Fin n → V) (p : Pose) {g : Labels n} {w : Fin 3 → Fin n}
    (hw : ∀ j, g (w j) = j) : cost a b p (assign a b p w) ≤ cost a b p g := by
  apply Finset.sum_le_sum
  intro i _
  unfold assign
  split_ifs with h₀ h₁ h₂
  · rw [h₀, hw]
  · rw [h₁, hw]
  · rw [h₂, hw]
  · exact nearest_le (fun j => ‖normalPart (b i - a i) (p j - a i)‖) (g i)

private lemma winner {s : Index n k} :
    s ∈ search m a b r k ↔ s ∈ candidates n k ∧
      ∀ t ∈ candidates n k, score m a b r s ≤ score m a b r t := by
  simp only [search, Finset.mem_filter, Finset.le_inf_iff, WithTop.coe_le_coe]

private lemma grid_bound (hk : 0 < k) (u : Grid k) : ‖node u‖ ≤ 3 := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hc (i : Fin 3) : ‖node u i‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    change |((u i).val - (k : ℝ)) / k| ≤ 1
    rw [abs_div, abs_of_pos hk', div_le_iff₀ hk', one_mul]
    have hu : ((u i).val : ℝ) ≤ 2 * k := by
      exact_mod_cast Nat.le_of_lt_succ (u i).isLt
    have hl : 0 ≤ ((u i).val : ℝ) := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  calc
    _ ≤ ∑ _i : Fin 3, (1 : ℝ) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hc i) _
    _ ≤ _ := by norm_num

private lemma place_bound (hk : 0 < k) {R : ℝ} (hR : 0 < R) (m : Pose) (s : Index n k) :
    ‖place m R s 0‖ ≤ R * 3 := by
  simp only [place, sub_self, map_zero, add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  exact mul_le_mul_of_nonneg_left (grid_bound hk _) hR.le

open Filter

/- 固定分组。删去最优位姿周围的开球后，剩余的非空紧集上有严格正的
目标值差距。分组只有有限多种，所以可以对所有分组同时应用该结论。 -/
private lemma close_for_label (m : Pose) (a b : Fin n → V) (h : Labels n)
    (R C opt ε : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (hmin : ∀ q, Rigid m q → Function.Surjective h → opt ≤ cost a b q h) :
    ∀ᶠ k : ℕ in atTop, ∀ q, Rigid m q → ‖q 0‖ ≤ R → Function.Surjective h →
      cost a b q h ≤ opt + C / k →
      ∃ z, Rigid m z ∧ cost a b z h = opt ∧ dist q z < ε := by
  let U := {q : Pose | ∃ z, Rigid m z ∧ cost a b z h = opt ∧ dist q z < ε}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro q ⟨z, hz, hz', hd⟩
    exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds
      (show q ∈ Metric.ball z ε from hd)) (fun y hy => ⟨z, hz, hz', hy⟩)
  let K := {q : Pose | Rigid m q ∧ ‖q 0‖ ≤ R} ∩ Uᶜ
  have hK : IsCompact K := (compact_rigid m R hR).inter_right hU.isClosed_compl
  by_cases hn : K.Nonempty
  · have hc : Continuous (fun q => cost a b q h) := by
      unfold cost
      fun_prop
    obtain ⟨y, hy, hleast⟩ := hK.exists_isMinOn hn hc.continuousOn
    by_cases hs : Function.Surjective h
    · have hgap : opt < cost a b y h := by
        apply lt_of_le_of_ne (hmin y hy.1.1 hs)
        intro he
        exact hy.2 ⟨y, hy.1.1, he.symm, by simpa using hε⟩
      have ht := (tendsto_const_div_atTop_nhds_zero_nat C).eventually
        (gt_mem_nhds (sub_pos.mpr hgap))
      filter_upwards [ht] with k hk
      intro q hq hq0 _ hcost
      by_contra hbad
      have hle : cost a b y h ≤ cost a b q h :=
        hleast (show q ∈ K from ⟨⟨hq, hq0⟩, hbad⟩)
      change C / (k : ℝ) < cost a b y h - opt at hk
      linarith
    · exact Eventually.of_forall fun _ _ _ _ hsurj => (hs hsurj).elim
  · filter_upwards with k
    intro q hq hq0 _ _
    by_contra hbad
    exact hn ⟨q, ⟨hq, hq0⟩, hbad⟩

end OMA.S_mo_105910_c2

open OMA.S_mo_105910_c2

theorem OMA.solution : type_of% @OMA.S_mo_105910_c2.main := by
  intro n hn m a b r _ _
  obtain ⟨p, g, hp, hR, hg, hopt⟩ := optimal hn m a b r
  refine ⟨p, g, hp, hg, hopt, ?_⟩
  have hsearch : ∀ k : ℕ, 0 < k → (search m a b r k).Nonempty ∧
      ∀ s ∈ search m a b r k,
        let q := place m (radius m a b r) s
        let h := assign a b q s.2
        Rigid m q ∧ Function.Surjective h ∧
        cost a b q h ≤ cost a b p g + errorCoeff m a b r / k := by
    intro k hk
    let w := Function.surjInv hg
    have hw : ∀ j, g (w j) = j := Function.surjInv_eq hg
    obtain ⟨t, ht, hnear⟩ := approximate hk hp hR w
    have ht' : t ∈ candidates n k := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [ht]
      exact fun j l e => (Function.rightInverse_surjInv hg).injective e
    constructor
    · obtain ⟨s, hs, hmin⟩ := (candidates n k).exists_min_image (score m a b r) ⟨t, ht'⟩
      exact ⟨s, winner.mpr ⟨hs, hmin⟩⟩
    intro s hs
    obtain ⟨hmem, hmin⟩ := winner.mp hs
    have hinj : Function.Injective s.2 := fun {j l} => (Finset.mem_filter.mp hmem).2 j l
    refine ⟨rigid_place _ _ _, assign_surj _ _ _ hinj, ?_⟩
    apply (hmin t ht').trans
    unfold score
    simp only [ht]
    apply (assign_le a b _ hw).trans
    apply (cost_near a b p _ g hnear).trans
    unfold errorCoeff
    exact le_of_eq (by ring)
  refine ⟨hsearch, ?_⟩
  intro ε hε
  let R := radius m a b r
  have hpos : 0 < R := radius_pos _ _ _ _
  have hall : ∀ᶠ k : ℕ in Filter.atTop, ∀ h : Labels n, ∀ q, Rigid m q →
      ‖q 0‖ ≤ R * 3 → Function.Surjective h →
      cost a b q h ≤ cost a b p g + errorCoeff m a b r / k →
      ∃ z, Rigid m z ∧ cost a b z h = cost a b p g ∧ dist q z < ε := by
    apply Filter.eventually_all.mpr
    intro h
    exact close_for_label m a b h _ _ _ _ (by positivity) hε (fun q => hopt q h)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hall
  refine ⟨N + 1, ?_⟩
  intro k hk s hs
  have hk' : 0 < k := by omega
  obtain ⟨hpose, hsurj, hcost⟩ := (hsearch k hk').2 s hs
  exact hN k (by omega) _ _ hpose (place_bound hk' hpos m s) hsurj hcost
