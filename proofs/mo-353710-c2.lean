import OMAStatements.S_mo_353710_c2

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace OMA.S_mo_353710_c2

variable {d : ℕ} {μ : Measure (E d)} [IsProbabilityMeasure μ]

private lemma diff_mul (l : List (E d)) (a : ℝ) (f : E d → ℝ) (v : E d) :
    diff (fun w => f w * a) l v = diff f l v * a := by
  induction l generalizing f with
  | nil => rfl
  | cons u l ih =>
    simp only [diff, ← sub_mul]
    exact ih _

private lemma diff_sum (l : List (E d)) (m : ℕ) (f : ℕ → E d → ℝ) (v : E d) :
    diff (fun w => ∑ k ∈ Finset.range m, f k w) l v =
      ∑ k ∈ Finset.range m, diff (f k) l v := by
  induction l generalizing f with
  | nil => rfl
  | cons u l ih =>
    simp only [diff, ← Finset.sum_sub_distrib]
    exact ih (fun k w => f k (w + u) - f k w)

private def linProd (x : E d) (l : List (E d)) : ℝ :=
  (l.map fun u => ⟪u, x⟫).prod

/- 每次差分使次数下降一次，最高次项贡献阶乘因子。 -/
private lemma polar (x : E d) (l : List (E d)) (n : ℕ) (hn : n ≤ l.length) (v : E d) :
    diff (fun w => ⟪w, x⟫ ^ n) l v =
      if n = l.length then (n.factorial : ℝ) * linProd x l else 0 := by
  induction l generalizing n with
  | nil =>
    have : n = 0 := by simpa using hn
    simp [this, diff, linProd]
  | cons u l ih =>
    rw [List.length_cons] at hn ⊢
    have expand (w : E d) :
        ⟪w + u, x⟫ ^ n - ⟪w, x⟫ ^ n =
        ∑ k ∈ Finset.range n, ⟪w, x⟫ ^ k * (⟪u, x⟫ ^ (n-k) * (n.choose k : ℝ)) := by
      rw [inner_add_left, add_pow, Finset.sum_range_succ]
      simp [mul_assoc]
    rw [diff]
    simp only [expand]
    rw [diff_sum l n (fun k w => ⟪w, x⟫ ^ k * (⟪u, x⟫ ^ (n-k) * (n.choose k : ℝ)))]
    simp only [diff_mul]
    split
    next he =>
      subst n
      rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, ih _ le_rfl]
      · simp [linProd, Nat.choose_succ_self_right, Nat.factorial_succ]
        ring
      · intro k hk
        have h := Finset.mem_range.mp hk
        rw [ih _ h.le, if_neg h.ne, zero_mul]
    next he =>
      apply Finset.sum_eq_zero
      intro k hk
      have h : k < l.length := by have := Finset.mem_range.mp hk; omega
      rw [ih _ h.le, if_neg h.ne, zero_mul]

private lemma integ (hu : IsUniform μ) {f : E d → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  have h := hf.continuousOn.integrableOn_compact (μ := μ) (isCompact_sphere (0 : E d) 1)
  unfold IntegrableOn at h
  rwa [Measure.restrict_eq_self_of_ae_mem (by simpa [Metric.mem_sphere] using hu.1)] at h

omit [IsProbabilityMeasure μ] in
private lemma radial (hu : IsUniform μ) (i : Fin d) (m : ℕ) (w : E d) :
    (∫ x, ⟪w, x⟫ ^ m ∂μ) = ‖w‖ ^ m * ∫ x, ⟪axis i, x⟫ ^ m ∂μ := by
  let v := ‖w‖ • axis i
  have h : ‖v‖ = ‖w‖ := by simp [v, norm_smul, axis]
  let e := (ℝ ∙ (v - w))ᗮ.reflection
  have he : e v = w := Submodule.reflection_sub h
  rw [← (hu.2 e).integral_comp e.toHomeomorph.measurableEmbedding (fun x => ⟪w, x⟫ ^ m),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change ⟪w, e x⟫ ^ m = _
  rw [← he, e.inner_map_map]
  change ⟪‖w‖ • axis i, x⟫ ^ m = ‖e v‖ ^ m * _
  rw [e.norm_map, h, real_inner_smul_left, mul_pow]

private lemma int_diff (hu : IsUniform μ) (l : List (E d))
    (f : E d → E d → ℝ) (hf : ∀ w, Continuous (f w)) (v : E d) :
    diff (fun w => ∫ x, f w x ∂μ) l v =
      ∫ x, diff (fun w => f w x) l v ∂μ := by
  induction l generalizing f with
  | nil => rfl
  | cons u l ih =>
    simp only [diff]
    have h (w : E d) := integral_sub (integ hu (hf (w + u))) (integ hu (hf w))
    simp only [← h]
    exact ih (fun w x => f (w + u) x - f w x) (fun w => (hf _).sub (hf _))

private lemma cont_lin (l : List (E d)) : Continuous (fun x => linProd x l) := by
  induction l with
  | nil => exact continuous_const
  | cons u l ih =>
    change Continuous (fun x => ⟪u, x⟫ * linProd x l)
    exact (continuous_const.inner continuous_id).mul ih

private lemma cont_q (A : Mat d) : Continuous (q A) := by
  unfold q
  fun_prop

private def prodQ (As : List (Mat d)) (x : E d) : ℝ := (As.map fun A => q A x).prod

private lemma cont_prod (As : List (Mat d)) : Continuous (prodQ As) := by
  induction As with
  | nil => exact continuous_const
  | cons A As ih => exact (cont_q A).mul ih

/- 在旋转不变性给出的径向恒等式两边取差分，再将坐标两两配对。 -/
private lemma contract_int (hu : IsUniform μ) (i : Fin d) (m : ℕ) (As : List (Mat d))
    (l : List (E d)) (hl : 2 * As.length + l.length = m) :
    contract (fun us => diff (fun v => ‖v‖ ^ m) us 0) As l *
        (∫ x, ⟪axis i, x⟫ ^ m ∂μ) =
      (m.factorial : ℝ) * ∫ x, prodQ As x * linProd x l ∂μ := by
  induction As generalizing l with
  | nil =>
    simp only [List.length_nil, mul_zero, zero_add] at hl
    rw [contract, ← diff_mul]
    simp only [← radial hu i m]
    rw [int_diff hu l (fun w x => ⟪w, x⟫ ^ m) (by intro w; fun_prop)]
    simp only [polar _ _ _ hl.ge, if_pos hl.symm, integral_const_mul, prodQ,
      List.map_nil, List.prod_nil, one_mul]
  | cons A As ih =>
    rw [List.length_cons] at hl
    have he (x : E d) :
        prodQ (A :: As) x * linProd x l =
        ∑ j, ∑ k, A j k * (prodQ As x * linProd x (axis j :: axis k :: l)) := by
      change q A x * prodQ As x * linProd x l = _
      simp only [q, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      simp [linProd, axis, EuclideanSpace.inner_single_left]
      ring
    have hint (j k : Fin d) : Integrable (fun x =>
        A j k * (prodQ As x * linProd x (axis j :: axis k :: l))) μ :=
      integ hu (continuous_const.mul ((cont_prod As).mul (cont_lin _)))
    simp only [contract, Finset.sum_mul, mul_assoc, he]
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hint j k)),
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ (fun k _ => hint j k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ih _ (by simp only [List.length_cons]; omega), integral_const_mul]
    ring

private lemma q_id (x : E d) : q (1 : Mat d) x = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [q, Matrix.one_apply, Real.norm_eq_abs, ← sq]

private lemma moment_eq (hd : 0 < d) (hu : IsUniform μ) (As : List (Mat d)) :
    moment As = ∫ x, prodQ As x ∂μ := by
  let i : Fin d := ⟨0, hd⟩
  let m := 2 * As.length
  let c := ∫ x, ⟪axis i, x⟫ ^ m ∂μ
  let Is := List.replicate As.length (1 : Mat d)
  have aux (L : List (Mat d)) (h : L.length = As.length) :
      raw L * c = (m.factorial : ℝ) * ∫ x, prodQ L x ∂μ := by
    unfold raw
    rw [h]
    simpa only [linProd, List.map_nil, List.prod_nil, mul_one] using
      contract_int hu i m L [] (by simp [h, m])
  have hI : raw Is * c = (m.factorial : ℝ) := by
    rw [aux Is (by simp [Is])]
    have hone : (∫ x, prodQ Is x ∂μ) = ∫ _ : E d, (1 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hu.1] with x hx
      simp [prodQ, Is, List.map_replicate, List.prod_replicate, q_id, hx]
    simp [hone]
  have hne : raw Is * c ≠ 0 := by rw [hI]; positivity
  change raw As / raw Is = _
  apply (div_eq_iff (left_ne_zero_of_mul hne)).mpr
  apply mul_right_cancel₀ (right_ne_zero_of_mul hne)
  rw [aux As rfl, mul_assoc, hI, mul_comm]

private lemma q_nonneg {A : Mat d} (hA : A.PosSemidef) (x : E d) : 0 ≤ q A x := by
  have he : q A x = star (fun i => x i) ⬝ᵥ A.mulVec (fun i => x i) := by
    simp only [q, dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  exact hA.dotProduct_mulVec_nonneg _

private lemma q_le (A : Mat d) (x : E d) (hx : ‖x‖ = 1) :
    q A x ≤ ∑ i, ∑ j, |A i j| := by
  have he (i : Fin d) : |x i| ≤ 1 := by
    simpa [hx] using PiLp.norm_apply_le x i
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  apply (le_abs_self _).trans
  rw [abs_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ (he i) (abs_nonneg _) (he j))

private lemma tail_pos (n : ℕ) : 0 < tailCoeff n := by
  induction n with
  | zero => simp [tailCoeff]
  | succ n ih => rw [tailCoeff]; positivity

private lemma wpos (n : ℕ) : 0 < weight n := by
  have := tail_pos n
  unfold weight
  positivity

private lemma tail_lim : Tendsto tailCoeff atTop (𝓝 0) := by
  have aux (n : ℕ) : tailCoeff n ^ 2 * ((n : ℝ) + 1) ≤ 1 := by
    induction n with
    | zero => simp [tailCoeff]
    | succ n ih =>
      rw [tailCoeff, Nat.cast_succ]
      apply le_trans _ ih
      rw [div_pow, mul_pow, div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : 0 < (2 * ((n : ℝ) + 1)) ^ 2)).mpr
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith [(Nat.cast_nonneg (α := ℝ) n)]
  have h : Tendsto (fun n => tailCoeff n ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => sq_nonneg _)
      (fun n => (le_div_iff₀ (by positivity : (0:ℝ) < n + 1)).mpr (aux n))
  simpa only [Real.sqrt_sq (tail_pos _).le, Real.sqrt_zero] using h.sqrt

private def P (n : ℕ) (y : ℝ) := 1 - ∑ i ∈ Finset.range n, weight i * (1 - y^2)^(i+1)

/- 截断二项式展开满足一阶微分恒等式。分别考察 P(y)/y 和
   (P(y) − tailCoeff n)/y 的单调性即可控制误差，y = 0 单独求值。 -/
private lemma p_der (n : ℕ) (y : ℝ) : ∃ a : ℝ, HasDerivAt (P n) a y ∧
    y * a = P n y - tailCoeff n * (1 - y^2)^n := by
  induction n with
  | zero =>
    simp only [P, Finset.range_zero, Finset.sum_empty, sub_zero, tailCoeff, pow_zero]
    rw [show P 0 = fun _ => 1 by ext; simp [P]]
    exact ⟨0, hasDerivAt_const _ _, by ring⟩
  | succ n ih =>
    obtain ⟨a, ha, he⟩ := ih
    have eq : P (n+1) = fun t => P n t - weight n * (1 - t^2)^(n+1) := by
      ext t
      simp only [P, Finset.sum_range_succ]
      ring
    rw [eq]
    have h := ((((hasDerivAt_id' y).pow 2).const_sub (1 : ℝ)).pow (n+1)).const_mul (weight n)
    refine ⟨_, ha.sub h, ?_⟩
    simp only [Nat.add_sub_cancel, Nat.cast_succ, Pi.pow_apply, mul_one, tailCoeff,
      weight, pow_succ (1 - y^2) n]
    rw [show P n y = y * a + tailCoeff n * (1-y^2)^n by linarith]
    field_simp
    ring

private lemma p_est (n : ℕ) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    y ≤ P n y ∧ P n y ≤ y + tailCoeff n := by
  have hp := tail_pos n
  rcases hy.eq_or_lt with h | h
  · subst y
    have he : P n 0 = tailCoeff n := by
      obtain ⟨a, _, e⟩ := p_der n 0
      simp at e
      linarith
    exact ⟨by linarith, by linarith⟩
  let D := Set.Icc y 1
  have pos (x : ℝ) (hx : x ∈ D) : 0 < x := lt_of_lt_of_le h hx.1
  have hd (c x : ℝ) (hx : x ∈ D) :
      HasDerivAt (fun t => (P n t - c) / t)
        ((c - tailCoeff n * (1 - x^2)^n) / x^2) x := by
    obtain ⟨a, ha, he⟩ := p_der n x
    have ht := (ha.sub_const c).div (hasDerivAt_id' x) (pos x hx).ne'
    rw [show c - tailCoeff n * (1 - x^2)^n = a * x - (P n x - c) * 1 by linarith]
    exact ht
  have hc (c : ℝ) : ContinuousOn (fun t => (P n t - c) / t) D :=
    fun x hx => (hd c x hx).continuousAt.continuousWithinAt
  have h1 : P n 1 = 1 := by simp [P]
  have h0 : AntitoneOn (fun t => (P n t - 0) / t) D := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc y 1) (hc 0)
      (fun x hx => (hd 0 x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' : x ∈ D := interior_subset hx
    have hz : 0 ≤ 1 - x^2 := by nlinarith [pos x hx', hx'.2]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by positivity)) (sq_nonneg _)
  have hb : MonotoneOn (fun t => (P n t - tailCoeff n) / t) D := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc y 1) (hc _)
      (fun x hx => (hd _ x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hx' : x ∈ D := interior_subset hx
    have hz : 0 ≤ 1 - x^2 := by nlinarith [pos x hx', hx'.2]
    exact div_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right hp.le
      (pow_le_one₀ hz (by nlinarith)))) (sq_nonneg _)
  have l := h0 (Set.left_mem_Icc.mpr hy') (Set.right_mem_Icc.mpr hy') hy'
  have r := hb (Set.left_mem_Icc.mpr hy') (Set.right_mem_Icc.mpr hy') hy'
  simp only [h1, sub_zero, div_one, le_div_iff₀ h, div_le_iff₀ h] at l r
  constructor <;> nlinarith

private lemma p_lim {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Tendsto (fun n => P n x) atTop (𝓝 x) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := x)).add tail_lim :
      Tendsto (fun n => x + tailCoeff n) atTop (𝓝 x))
    (fun n => (p_est n hx hx').1) (fun n => (p_est n hx hx').2)

private lemma sq_sub_comm (a b : ℝ) : (a - b)^2 = (b - a)^2 := by ring

private lemma sq_est (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (P n x - P n y)^2 ≤ (x-y)^2 ∧ (x-y)^2 ≤ (P n x - P n y)^2 + 2 * tailCoeff n := by
  constructor
  · have hm : Monotone fun k => (P k x - P k y)^2 := by
      apply monotone_nat_of_le_succ
      intro k
      have hstep (s : ℝ) : P (k+1) s = P k s - weight k * (1 - s^2)^(k+1) := by
        simp only [P, Finset.sum_range_succ]
        ring
      rw [hstep, hstep]
      have hz : 0 ≤ 1 - x^2 := by nlinarith
      have hw : 0 ≤ 1 - y^2 := by nlinarith
      have cmp {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (i : ℕ) :
          weight i * a^(i+1) ≤ weight i * b^(i+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (wpos i).le
      unfold P
      rcases le_total (1 - x^2) (1 - y^2) with h | h
      · have hs := Finset.sum_le_sum (s := Finset.range k) (fun i _ => cmp hz h i)
        apply pow_le_pow_left₀ <;> linarith [cmp hz h k]
      · have hs := Finset.sum_le_sum (s := Finset.range k) (fun i _ => cmp hw h i)
        rw [sq_sub_comm, sq_sub_comm (_ - _ - _) (_ - _ - _)]
        apply pow_le_pow_left₀ <;> linarith [cmp hw h k]
    exact hm.ge_of_tendsto (((p_lim hx hx').sub (p_lim hy hy')).pow 2) n
  · have a := p_est n hx hx'
    have b := p_est n hy hy'
    have h : (x-y) * ((x-y) - (P n x - P n y)) ≤ tailCoeff n := by
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩))
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [sq_nonneg ((x-y) - (P n x - P n y))]

private lemma scale_pos (A B : Mat d) : 0 < scale A B := by unfold scale; positivity

private lemma shift_q {R : ℝ} (A : Mat d) (x : E d) (hx : ‖x‖ = 1) :
    q (shift R A) x = 1 - q A x / R := by
  calc
    _ = q (1 : Mat d) x - R⁻¹ * q A x := by
      simp only [shift, q, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    _ = _ := by rw [q_id, hx]; ring

private lemma unit_bounds {A B : Mat d} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (x : E d) (hx : ‖x‖ = 1) :
    q A x / scale A B ∈ Set.Icc (0 : ℝ) 1 ∧ q B x / scale A B ∈ Set.Icc (0 : ℝ) 1 := by
  have p := scale_pos A B
  have a := q_nonneg hA x
  have b := q_nonneg hB x
  have h : q A x + q B x ≤ scale A B := by
    unfold scale
    linarith [q_le A x hx, q_le B x hx]
  exact ⟨⟨div_nonneg a p.le, (div_le_one p).mpr (by linarith)⟩,
    ⟨div_nonneg b p.le, (div_le_one p).mpr (by linarith)⟩⟩

private def delta (U V : Mat d) (i : ℕ) (x : E d) :=
  weight i * (q U x ^ (i+1) - q V x ^ (i+1))

private def kernel (A B : Mat d) (i j : ℕ) (x : E d) :=
  let R := scale A B
  R * delta (shift R A) (shift R B) i x * delta (shift R A) (shift R B) j x

private lemma kernel_int (hu : IsUniform μ) (A B : Mat d) (i j : ℕ) :
    Integrable (kernel A B i j) μ := by
  apply integ hu
  unfold kernel delta
  exact (continuous_const.mul (continuous_const.mul (((cont_q _).pow _).sub ((cont_q _).pow _)))).mul (continuous_const.mul (((cont_q _).pow _).sub ((cont_q _).pow _)))

private lemma term_eq (hd : 0 < d) (hu : IsUniform μ) (A B : Mat d) (i j : ℕ) :
    term A B i j = ∫ x, kernel A B i j x ∂μ := by
  let R := scale A B
  let U := shift R A
  let V := shift R B
  let f := fun (S T : Mat d) (x : E d) => q S x ^ (i+1) * q T x ^ (j+1)
  have hf (S T : Mat d) : Integrable (f S T) μ :=
    integ hu (((cont_q S).pow _).mul ((cont_q T).pow _))
  have hm (S T : Mat d) : mixed S T i j = ∫ x, f S T x ∂μ := by
    rw [mixed, moment_eq hd hu]
    simp [f, prodQ, List.map_replicate, List.prod_replicate]
  change R * weight i * weight j *
      (mixed U U i j - mixed U V i j - mixed V U i j + mixed V V i j) = _
  have hsub : Integrable (fun x => f U U x - f U V x) μ := (hf U U).sub (hf U V)
  have hsub' : Integrable (fun x => f U U x - f U V x - f V U x) μ := hsub.sub (hf V U)
  rw [hm, hm, hm, hm, ← integral_sub (hf U U) (hf U V),
    ← integral_sub hsub (hf V U),
    ← integral_add hsub' (hf V V), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [kernel, delta, f, U, V, R]
  ring

private lemma term_pos (hd : 0 < d) (hu : IsUniform μ) {A B : Mat d}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (i j : ℕ) : 0 ≤ term A B i j := by
  rw [term_eq hd hu]
  apply integral_nonneg_of_ae
  filter_upwards [hu.1] with x hx
  obtain ⟨ha,hb⟩ := unit_bounds hA hB x hx
  have h₁ := sub_nonneg.mpr ha.2
  have h₂ := sub_nonneg.mpr hb.2
  simp only [kernel, delta, shift_q _ x hx, mul_assoc]
  apply mul_nonneg (scale_pos A B).le
  apply mul_nonneg (wpos i).le
  rw [mul_left_comm]
  apply mul_nonneg (wpos j).le
  rcases le_total (1 - q A x / scale A B) (1 - q B x / scale A B) with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ h₁ h _))
      (sub_nonpos.mpr (pow_le_pow_left₀ h₁ h _))
  · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ h₂ h _))
      (sub_nonneg.mpr (pow_le_pow_left₀ h₂ h _))

private def box (A B : Mat d) (n : ℕ) (x : E d) :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, kernel A B i j x

private lemma box_int (hu : IsUniform μ) (A B : Mat d) (n : ℕ) :
    Integrable (box A B n) μ :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => kernel_int hu _ _ _ _

private lemma int_box (hd : 0 < d) (hu : IsUniform μ) (A B : Mat d) (n : ℕ) :
    (∫ x, box A B n x ∂μ) = partialSq A B n := by
  unfold box partialSq
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => kernel_int hu A B i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => kernel_int hu A B i j)]
  exact Finset.sum_congr rfl fun j _ => (term_eq hd hu A B i j).symm

private lemma box_eq {A B : Mat d} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (n : ℕ) (x : E d) (hx : ‖x‖ = 1) :
    box A B n x = scale A B * (P n (Real.sqrt (q A x / scale A B)) -
      P n (Real.sqrt (q B x / scale A B)))^2 := by
  let R := scale A B
  let U := shift R A
  let V := shift R B
  obtain ⟨ha,hb⟩ := unit_bounds hA hB x hx
  have he : (∑ i ∈ Finset.range n, delta U V i x) =
      P n (Real.sqrt (q B x / R)) - P n (Real.sqrt (q A x / R)) := by
    simp only [P, delta, U, V, R, shift_q _ x hx, Real.sq_sqrt ha.1, Real.sq_sqrt hb.1,
      mul_sub, Finset.sum_sub_distrib]
    ring
  calc
    _ = R * (∑ i ∈ Finset.range n, delta U V i x)^2 := by
      rw [sq, Finset.sum_mul]
      simp only [box, kernel, R, U, V, Finset.mul_sum, mul_assoc]
    _ = _ := by rw [he, sq_sub_comm]

private lemma bounds (hd : 0 < d) (hu : IsUniform μ) {A B : Mat d}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (n : ℕ) :
    partialSq A B n ≤ squared μ A B ∧
    squared μ A B ≤ partialSq A B n + 2 * scale A B * tailCoeff n := by
  let R := scale A B
  let f := fun x => (Real.sqrt (q A x) - Real.sqrt (q B x)) ^ 2
  let b := 2 * R * tailCoeff n
  have hf : Integrable f μ := integ hu (((cont_q A).sqrt.sub (cont_q B).sqrt).pow 2)
  have hg := box_int hu A B n
  have est : ∀ᵐ x ∂μ, box A B n x ≤ f x ∧ f x ≤ box A B n x + b := by
    filter_upwards [hu.1] with x hx
    obtain ⟨ha,hb⟩ := unit_bounds hA hB x hx
    have hr : 0 < R := scale_pos A B
    have eq : f x = R * (Real.sqrt (q A x / R) - Real.sqrt (q B x / R))^2 := by
      rw [Real.sqrt_div (q_nonneg hA _), Real.sqrt_div (q_nonneg hB _),
        ← sub_div, div_pow, Real.sq_sqrt hr.le]
      unfold f
      field_simp
    have h := sq_est n (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr ha.2)
      (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hb.2)
    rw [eq, box_eq hA hB n x hx]
    refine ⟨mul_le_mul_of_nonneg_left h.1 hr.le, ?_⟩
    apply (mul_le_mul_of_nonneg_left h.2 hr.le).trans
    unfold b R
    exact le_of_eq (by ring)
  unfold squared
  rw [← int_box hd hu A B n]
  refine ⟨integral_mono_ae hg hf (est.mono fun _ h => h.1), ?_⟩
  have he := integral_mono_ae hf (hg.add (integrable_const b)) (est.mono fun _ h => h.2)
  change (∫ x, f x ∂μ) ≤ ∫ x, box A B n x + b ∂μ at he
  rw [integral_add hg (integrable_const b)] at he
  simpa [b, f, R] using he

/- 每个有限指标集都包含在某个正方形里，故方形截断的极限给出无条件和。 -/
private lemma full_sum (A B : Mat d) (s : ℝ) (hp : ∀ i j, 0 ≤ term A B i j)
    (hb : ∀ n, partialSq A B n ≤ s) (hl : Tendsto (partialSq A B) atTop (𝓝 s)) :
    HasSum (fun ij : ℕ × ℕ => term A B ij.1 ij.2) s := by
  let F := fun ij : ℕ × ℕ => term A B ij.1 ij.2
  let rect := fun n => Finset.range n ×ˢ Finset.range n
  have eq (n : ℕ) : (∑ ij ∈ rect n, F ij) = partialSq A B n := by
    rw [Finset.sum_product]
    rfl
  apply hasSum_of_isLUB_of_nonneg s (fun ij => hp _ _)
  constructor
  · rintro _ ⟨t, rfl⟩
    let n := t.sup (fun ij => ij.1 + ij.2) + 1
    have hsub : t ⊆ rect n := by
      intro ij hij
      have h := Finset.le_sup (f := fun p : ℕ × ℕ => p.1 + p.2) hij
      simp only [rect, n, Finset.mem_product, Finset.mem_range]
      omega
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ij _ _ => hp _ _))
    exact (eq n).trans_le (hb n)
  · intro a ha
    apply le_of_tendsto hl
    exact Eventually.of_forall fun n => ha ⟨rect n, eq n⟩

end OMA.S_mo_353710_c2
open OMA.S_mo_353710_c2

theorem OMA.solution : type_of% @OMA.S_mo_353710_c2.main := by
  intro d hd μ inst hu A B hA hB
  have hp := term_pos hd hu hA hB
  have hb := bounds hd hu hA hB
  have ht : Tendsto (fun n => squared μ A B - 2 * scale A B * tailCoeff n)
      atTop (𝓝 (squared μ A B)) := by
    simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := squared μ A B)).sub
      ((tendsto_const_nhds (x := 2 * scale A B)).mul tail_lim)
  have hl : Tendsto (partialSq A B) atTop (𝓝 (squared μ A B)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
      (fun n => sub_le_iff_le_add.mpr (hb n).2) (fun n => (hb n).1)
  exact ⟨hp, full_sum A B _ hp (fun n => (hb n).1) hl, hl, hb⟩

end
