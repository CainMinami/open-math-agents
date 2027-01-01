import OMAStatements.S_mo_438749_c2

open OMA.S_mo_438749_c2 Filter Topology
noncomputable section

/- 长度为 n 的有序单项式序列记录几何级数第 n 项的乘积展开。 -/
private def W : ℕ → Type
  | 0 => Unit
  | n+1 => (ℕ ⊕ ℕ) × W n

private def wt (f : ℕ ⊕ ℕ → ℝ) : (n : ℕ) → W n → ℝ
  | 0, _ => 1
  | n+1, w => f w.1 * wt f n w.2

private lemma wp {f : ℕ ⊕ ℕ → ℝ} {a : ℝ} (h : HasSum f a) (n : ℕ) :
    HasSum (wt f n) (a ^ n) := by
  induction n with
  | zero =>
    change HasSum (fun _ : Unit => (1 : ℝ)) _
    simp
  | succ n ih =>
    rw [pow_succ']
    exact h.mul ih (summable_mul_of_summable_norm h.summable.norm ih.summable.norm)

private lemma geo {f : ℕ ⊕ ℕ → ℝ} {a : ℝ} (h : HasSum f a)
    (hs : ∑' i, ‖f i‖ < 1) :
    HasSum (fun w : Σ n, W n ↦ wt f w.1 w.2) (1 - a)⁻¹ := by
  have ha : ‖a‖ < 1 := by
    rw [← h.tsum_eq]
    exact lt_of_le_of_lt (norm_tsum_le_tsum_norm h.summable.norm) hs
  apply (hasSum_geometric_of_norm_lt_one ha).sigma_of_hasSum (wp h)
  apply Summable.of_norm
  refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).2 ⟨fun n ↦ (wp h n).summable.norm, ?_⟩
  have hn (n : ℕ) (w : W n) : ‖wt f n w‖ = wt (fun i ↦ ‖f i‖) n w := by
    induction n with
    | zero => simp [wt]
    | succ n ih => simp [wt, norm_mul, ih]
  simp only [hn, (wp h.summable.norm.hasSum _).tsum_eq]
  exact summable_geometric_of_lt_one (tsum_nonneg fun _ ↦ norm_nonneg _) hs

/- 左支去掉常数项，右支每次贡献一次第二变量。 -/
private def deg : (n : ℕ) → W n → ℕ × ℕ
  | 0, _ => (0,0)
  | n+1, w => Sum.elim (fun i => (i+1,0)) (fun i => (i,1)) w.1 + deg n w.2

private def indexW (w : Σ n, W n) := deg w.1 w.2

private def seriesC (b : ℕ ⊕ ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  ∑' w : indexW ⁻¹' {p}, wt b w.val.1 w.val.2

private def term (b : ℕ ⊕ ℕ → ℝ) (u v : ℝ) : ℕ ⊕ ℕ → ℝ
  | .inl i => b (.inl i) * u^(i+1)
  | .inr i => b (.inr i) * u^i * v

private lemma grouped {b : ℕ ⊕ ℕ → ℝ} {u v a : ℝ}
    (h : HasSum (term b u v) a) (hs : ∑' i, ‖term b u v i‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ seriesC b p * u^p.1 * v^p.2) (1-a)⁻¹ := by
  have key (n : ℕ) (w : W n) :
      wt (term b u v) n w = wt b n w * u^(deg n w).1 * v^(deg n w).2 := by
    induction n with
    | zero => simp [wt, deg]
    | succ n ih =>
      change (ℕ ⊕ ℕ) × W n at w
      rcases w with ⟨i,w⟩
      cases i <;> simp [wt, deg, term, ih, pow_add] <;> ring
  apply ((geo h hs).tsum_fiberwise indexW).congr_fun
  intro p
  rw [seriesC, ← tsum_mul_right, ← tsum_mul_right]
  apply tsum_congr
  intro w
  have hw : deg w.val.1 w.val.2 = p := w.property
  rw [key, hw]

private lemma sc (s : ℝ) : Summable (coeff s) := by
  apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (1 - s)
  filter_upwards [eventually_ge_atTop N] with n hn
  have ht : 2 ≤ (n : ℝ) + s + 1 := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have he : coeff s (n+1) = (((n : ℝ)+1)*(n+s+1))⁻¹ * coeff s n := by
    unfold coeff
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      show (n : ℝ)+1+s = n+s+1 by ring, Real.Gamma_add_one (by linarith : (n : ℝ)+s+1 ≠ 0)]
    simp only [mul_inv_rev]
    ring
  rw [he, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hd : 2 ≤ ((n : ℝ)+1)*(n+s+1) :=
    ht.trans (le_mul_of_one_le_left (by linarith) (by simp))
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)), one_div]
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hd

private lemma powers (s u : ℝ) (hu : ‖u‖ ≤ 1) :
    Summable (fun i ↦ coeff s i * u^i) := by
  apply Summable.of_norm_bounded (sc s).norm
  intro i
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)

/- 用可和的系数绝对值控制各项，使整个绝对和在零点趋于零。 -/
private lemma small {b : ℕ ⊕ ℕ → ℝ} (hb : Summable b) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in 𝓝 0, ‖(x/2)^2‖ ≤ 1 ∧
      (∑' i, ‖term b ((x/2)^2) ((x/2)^(2*a)) i‖) < 1 := by
  let u := fun x : ℝ => (x/2)^2
  let v := fun x : ℝ => (x/2)^(2*a)
  have hu : Tendsto u (𝓝 0) (𝓝 0) := by
    simpa [u] using! ((continuous_id.continuousAt (x := (0 : ℝ))).div_const 2 |>.pow 2).tendsto
  have hv : Tendsto v (𝓝 0) (𝓝 0) := by
    simpa [v, Real.zero_rpow (by positivity : (2:ℝ)*a ≠ 0)] using
      (((continuous_id.continuousAt (x := (0 : ℝ))).div_const 2).rpow_const
        (p := 2*a) (.inr (by positivity))).tendsto
  have U := hu.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℝ)‖ < 1))
  have V := hv.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℝ)‖ < 1))
  have H : Tendsto (fun x => ∑' i, ‖term b (u x) (v x) i‖) (𝓝 0)
      (𝓝 (∑' _i : ℕ ⊕ ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hb.norm ?_ ?_
    · rintro (i|i)
      · simpa [term] using ((tendsto_const_nhds (x := b (.inl i))).mul (hu.pow (i+1))).norm
      · simpa [term] using (((tendsto_const_nhds (x := b (.inr i))).mul (hu.pow i)).mul hv).norm
    · filter_upwards [U,V] with x hx hy
      change ‖u x‖ < 1 at hx
      change ‖v x‖ < 1 at hy
      have hp (i : ℕ) : ‖u x‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) hx.le
      rintro (i|i) <;> simp only [term, norm_norm, norm_mul, norm_pow]
      · exact mul_le_of_le_one_right (norm_nonneg _) (hp _)
      · exact (mul_le_of_le_one_right (by positivity) hy.le).trans
          (mul_le_of_le_one_right (norm_nonneg _) (hp _))
  filter_upwards [U, H.eventually (gt_mem_nhds (by simp : (∑' _i : ℕ ⊕ ℕ, (0 : ℝ)) < 1))]
    with x hx hy using ⟨le_of_lt hx, hy⟩

private def letters (a d : ℝ) : ℕ ⊕ ℕ → ℝ :=
  Sum.elim (fun i => (-d⁻¹) * coeff (-a) (i+1)) (fun i => d⁻¹ * coeff a i)

private lemma sl (a d : ℝ) : Summable (letters a d) := by
  apply Summable.sum
  · exact ((summable_nat_add_iff 1).2 (sc (-a))).mul_left (-d⁻¹)
  · exact (sc a).mul_left d⁻¹

private def F (s u : ℝ) := ∑' i : ℕ, coeff s i * u^i

private lemma expansion (a d u v : ℝ) (hd : d = coeff (-a) 0) (hu : ‖u‖ ≤ 1) :
    HasSum (term (letters a d) u v)
      ((-d⁻¹) * (F (-a) u - d) + d⁻¹ * F a u * v) := by
  apply HasSum.sum
  · have ht : HasSum (fun i : ℕ => coeff (-a) (i+1) * u^(i+1)) (F (-a) u - d) := by
      have hs := powers (-a) u hu
      have ht := (summable_nat_add_iff 1).2 hs
      unfold F
      rw [hs.tsum_eq_zero_add, hd, pow_zero, mul_one, add_sub_cancel_left]
      exact ht.hasSum
    apply (ht.mul_left (-d⁻¹)).congr_fun
    intro i
    simp [term, letters, mul_assoc]
  · apply (((powers a u hu).hasSum.mul_left d⁻¹).mul_right v).congr_fun
    intro i
    simp [term, letters, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_438749_c2.main := by
  intro ν _ hν
  let a := |ν|
  have ha : 0 < a := abs_pos.mpr (by simpa using hν 0)
  have hi (k : ℤ) : a ≠ k := by
    intro hk
    rcases le_total 0 ν with h|h
    · exact hν k ((abs_of_nonneg h).symm.trans hk)
    · apply hν (-k)
      rw [Int.cast_neg, ← hk]
      simp [a, abs_of_nonpos h]
  let d := coeff (-a) 0
  have hd : d ≠ 0 := by
    simp only [d, coeff, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, zero_add]
    apply inv_ne_zero
    apply Real.Gamma_ne_zero
    intro n hn
    apply hi ((n : ℤ) + 1)
    push_cast
    linarith
  let k := Real.pi / (2 * Real.sin (a * Real.pi))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp (small (sl a d) ha)
  refine ⟨fun p => (k*d)⁻¹ * seriesC (letters a d) p, r, hr, ?_⟩
  intro x hx hxr
  obtain ⟨hu,hs⟩ := hr' (y := x) (by simpa [Real.dist_eq, abs_of_pos hx] using hxr)
  let u := (x/2)^2
  let v := (x/2)^(2*a)
  let z := (x/2)^a
  let q := (-d⁻¹) * (F (-a) u - d) + d⁻¹ * F a u * v
  have hz : z ≠ 0 := by unfold z; positivity
  have hv : v = z^2 := by
    unfold v z
    rw [two_mul, Real.rpow_add (by positivity : 0 < x/2), sq]
  have he : besselK ν x = z⁻¹ * (k*d) * (1-q) := by
    change k * ((x/2)^(-a) * F (-a) u - z * F a u) = _
    rw [Real.rpow_neg (by positivity : 0 ≤ x/2)]
    change k * (z⁻¹ * F (-a) u - z * F a u) = _
    unfold q
    rw [hv]
    field_simp
    <;> ring
  have hinv : (besselK ν x)⁻¹ = z * (k*d)⁻¹ * (1-q)⁻¹ := by
    rw [he, mul_inv_rev, mul_inv_rev z⁻¹ (k*d), inv_inv]
    ring
  rw [hinv]
  have H := (grouped (expansion a d u v rfl hu) hs).mul_left (z * (k*d)⁻¹)
  apply H.congr_fun
  intro p
  change z * ((k*d)⁻¹ * seriesC (letters a d) p) * u^p.1 * v^p.2 =
    z * (k*d)⁻¹ * (seriesC (letters a d) p * u^p.1 * v^p.2)
  ring
