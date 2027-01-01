import OMAStatements.S_oeis_a071102_c2

open Matrix Finset
open scoped Kronecker Real ComplexConjugate
namespace Diamond071102
open OMA.S_oeis_a071102_c2

noncomputable section

variable {m : ℕ}

private def pathM (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (if i.val + 1 = j.val then 1 else 0) +
    (if i.val = j.val + 1 then 1 else 0)

private def gram (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  (4 : ℝ) • 1 + pathM m ⊗ₖ pathM m

private def e (i j : ℕ) : ℂ := if i = j then 1 else 0

private lemma es (i j : ℕ) : e (i+1) (j+1) = e i j := by simp [e]

private lemma ec (i j : ℕ) : conj (e i j) = e i j := by simp [e, apply_ite]

private lemma indicator (i j k l : ℕ) (w : ℂ) :
    (if i = k ∧ j = l then w else 0) = w * e i k * e j l := by
  by_cases h : i = k <;> by_cases g : j = l <;> simp [e, h, g]

private lemma entry (c : Fin m × Fin m) (x y : Fin (m+1)) :
    kasteleyn m c (x,y) =
    e c.1.val x.val * e c.2.val y.val + e (c.1.val+1) x.val * e (c.2.val+1) y.val +
    Complex.I * e c.1.val x.val * e (c.2.val+1) y.val +
    Complex.I * e (c.1.val+1) x.val * e c.2.val y.val := by
  simp only [kasteleyn, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
    indicator, one_mul]

private lemma gram_entry (c d : Fin m × Fin m) :
    (kasteleyn m * (kasteleyn m)ᴴ) c d =
    conj (kasteleyn m d (c.1.castSucc, c.2.castSucc)) +
    conj (kasteleyn m d (c.1.succ, c.2.succ)) +
    Complex.I * conj (kasteleyn m d (c.1.castSucc, c.2.succ)) +
    Complex.I * conj (kasteleyn m d (c.1.succ, c.2.castSucc)) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, kasteleyn, add_mul, ite_mul,
    zero_mul, one_mul, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  rfl

/- 共边方格的两项抵消。只共一个角的方格贡献 1，对应两坐标都相邻。 -/
private lemma gram_matrix (m : ℕ) :
    kasteleyn m * (kasteleyn m)ᴴ = Complex.ofRealHom.mapMatrix (gram m) := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  rw [gram_entry]
  change _ = ((gram m (i,j) (k,l) : ℝ) : ℂ)
  simp only [gram, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_apply,
    kronecker_apply, pathM, Prod.mk.injEq, Fin.ext_iff, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_zero,
    apply_ite Complex.ofReal, entry, Fin.val_succ, Fin.val_castSucc, es,
    map_add, map_mul, ec, Complex.conj_I]
  rw [indicator]
  have ed (a b : ℕ) : (if a = b then (1 : ℂ) else 0) = e a b := rfl
  simp only [ed]
  have he (a b : ℕ) : e a b = e b a := by simp [e, eq_comm]
  rw [he i.val k.val, he j.val l.val, he (i.val+1) k.val, he i.val (k.val+1),
    he (j.val+1) l.val, he j.val (l.val+1)]
  ring_nf
  simp only [Complex.I_sq]
  ring

private def angle (d j : ℕ) : ℝ := ((j : ℝ) + 1) * π / d
private def cval (d j : ℕ) : ℝ := Real.cos (angle d j)

/- 路径的正弦特征向量在两个虚拟端点 0 和 m+1 处都取零。 -/
private def dst (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => Real.sin (((i.val : ℝ) + 1) * angle (m+1) j.val)

private def ev (j : Fin m) : ℝ := 2 * cval (m+1) j.val

private lemma angle_bounds (i : Fin m) :
    0 < angle (m+1) i.val ∧ angle (m+1) i.val < π := by
  unfold angle
  have ha : (i.val : ℝ) + 1 < ((m+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ i.isLt
  refine ⟨by positivity, (div_lt_iff₀ (by positivity : 0 < ((m+1 : ℕ) : ℝ))).2 ?_⟩
  rw [mul_comm π]
  exact mul_lt_mul_of_pos_right ha Real.pi_pos

private lemma ev_inj (m : ℕ) : Function.Injective (@ev m) := by
  intro i j hij
  have hi := angle_bounds i
  have hj := angle_bounds j
  have h := Real.strictAntiOn_cos.injOn
    (show angle (m+1) i.val ∈ Set.Icc 0 π from ⟨hi.1.le, hi.2.le⟩)
    (show angle (m+1) j.val ∈ Set.Icc 0 π from ⟨hj.1.le, hj.2.le⟩)
    (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hij)
  unfold angle at h
  have eq := mul_right_cancel₀ Real.pi_pos.ne'
    ((div_left_inj' (by positivity : ((m+1 : ℕ) : ℝ) ≠ 0)).mp h)
  exact Fin.ext (by exact_mod_cast add_right_cancel eq)

private lemma eig (i j : Fin m) : (pathM m * dst m) i j = ev j * dst m i j := by
  let t := angle (m+1) j.val
  let w := fun k : ℕ => Real.sin (((k : ℝ)+1) * t)
  have top : w m = 0 := by
    have h : ((m : ℝ)+1) * t = ((j.val+1 : ℕ) : ℝ) * π := by
      dsimp [t, angle]
      push_cast
      field_simp
    unfold w
    rw [h, Real.sin_nat_mul_pi]
  have hp : (∑ k : Fin m, if i.val+1 = k.val then w k.val else 0) =
      Real.sin ((((i.val : ℝ)+1)+1) * t) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if i.val+1 = k then w k else 0),
        sum_ite_eq]
    simp only [mem_range]
    have hw : w (i.val+1) = Real.sin ((((i.val : ℝ)+1)+1) * t) := by simp [w]
    rw [← hw]
    split
    · rfl
    · rw [show i.val+1 = m by omega, top]
  have hm : (∑ k : Fin m, if i.val = k.val+1 then w k.val else 0) =
      Real.sin ((i.val : ℝ) * t) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if i.val = k+1 then w k else 0)]
    cases h : i.val with
    | zero => simp
    | succ r =>
      have hr : r < m := by omega
      simp [hr, w]
  simp only [Matrix.mul_apply, pathM, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib]
  change ((∑ k : Fin m, if i.val+1 = k.val then w k.val else 0) +
    (∑ k : Fin m, if i.val = k.val+1 then w k.val else 0)) = _
  rw [hp, hm, Real.sin_add_sin]
  rw [show ((((i.val : ℝ)+1)+1)*t + i.val*t)/2 = (i.val+1)*t by ring,
      show ((((i.val : ℝ)+1)+1)*t - i.val*t)/2 = t by ring]
  change _ = 2 * Real.cos t * Real.sin (((i.val : ℝ)+1)*t)
  ring

private lemma dst_ne (m : ℕ) : (dst m).det ≠ 0 := by
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
  apply Module.End.eigenvectors_linearIndependent' (pathM m).toLin' ev (ev_inj m)
  intro j
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · funext i
    exact eig i j
  · intro h
    have hz := congrFun h (⟨0, Nat.zero_lt_of_lt j.isLt⟩ : Fin m)
    have hb := angle_bounds j
    exact (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2).ne' (by simpa [dst] using hz)

/- 正弦矩阵的 Kronecker 积给出二维特征基，允许二维特征值重复。 -/
private lemma eig2 (m : ℕ) :
    gram m * (dst m ⊗ₖ dst m) =
      (dst m ⊗ₖ dst m) * diagonal (fun p : Fin m × Fin m => 4 + ev p.1 * ev p.2) := by
  rw [gram, add_mul, Matrix.smul_mul, one_mul, ← Matrix.mul_kronecker_mul]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal,
    kronecker_apply, eig]
  ring

private lemma det_formula (m : ℕ) :
    (gram m).det = ∏ i ∈ range m, ∏ j ∈ range m,
        (4 * (1 + cval (m+1) i * cval (m+1) j)) := by
  have hn : (dst m ⊗ₖ dst m).det ≠ 0 := by
    rw [Matrix.det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ (dst_ne m)) (pow_ne_zero _ (dst_ne m))
  have h := congrArg Matrix.det (eig2 m)
  rw [det_mul, det_mul, mul_comm (dst m ⊗ₖ dst m).det, det_diagonal] at h
  rw [mul_right_cancel₀ hn h, Fintype.prod_prod_type,
      ← Fin.prod_univ_eq_prod_range (fun i => ∏ j ∈ range m,
          (4 * (1 + cval (m+1) i * cval (m+1) j)))]
  refine prod_congr rfl fun i _ => ?_
  rw [← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun j _ => ?_
  dsimp [ev]
  ring

/- 按照 j 与 d-j 配对。若中间有 π/2 一项，它的贡献是 g 0 = 1。 -/
private lemma pair_prod {r b d : ℕ} (hd : d = b+r+1) (hb : b = r ∨ b = r+1)
    (g : ℝ → ℝ) (hg : g 0 = 1) :
    (∏ i ∈ range (b+r), g (cval d i)) =
      ∏ i ∈ range r, g (cval d i) * g (-cval d i) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have first : (∏ i ∈ range b, g (cval d i)) = ∏ i ∈ range r, g (cval d i) := by
    rcases hb with h | h
    · rw [h]
    · have mid : angle d r = π / 2 := by
        have hr : (d : ℝ) = 2 * ((r : ℝ)+1) := by
          exact_mod_cast (show d = 2*(r+1) by omega)
        unfold angle
        field_simp
        rw [hr]
        ring
      have hm : cval d r = 0 := by rw [cval, mid, Real.cos_pi_div_two]
      rw [h, prod_range_succ, hm, hg, mul_one]
  rw [prod_range_add, first, prod_mul_distrib]
  congr 1
  rw [← prod_range_reflect (fun i => g (cval d (b+i))) r]
  refine prod_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have hreflect : angle d (b + (r-1-i)) = π - angle d i := by
    have he : ((b + (r-1-i) : ℕ) : ℝ) + 1 + ((i : ℝ)+1) = d := by
      exact_mod_cast (show b + (r-1-i) + 1 + (i+1) = d by omega)
    unfold angle
    field_simp
    linear_combination he
  simp only [cval, hreflect, Real.cos_pi_sub]

/- 内层配对得到 1 - x²y²，外层配对将这个偶函数的乘积平方。 -/
private lemma paired_double {r b d : ℕ} (hd : d = b+r+1) (hb : b = r ∨ b = r+1) :
    (∏ i ∈ range (b+r), ∏ j ∈ range (b+r), (1 + cval d i * cval d j)) =
      trigProduct Real.cos r d ^ 2 := by
  let u : ℝ → ℝ := fun x => ∏ j ∈ range r, (1 - x ^ 2 * cval d j ^ 2)
  have row (x : ℝ) : (∏ j ∈ range (b+r), (1 + x * cval d j)) = u x := by
    rw [pair_prod hd hb (fun y => 1 + x * y) (by simp)]
    refine prod_congr rfl fun j _ => ?_
    ring
  simp_rw [row]
  rw [pair_prod hd hb u (by simp [u])]
  change _ = (∏ i ∈ range r, u (cval d i)) ^ 2
  rw [sq, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp [u]

private lemma raw_formula {r b d : ℕ} (hd : d = b+r+1) (hb : b = r ∨ b = r+1) :
    gramDet d = (((4 : ℝ) ^ ((b+r)*(b+r)) * trigProduct Real.cos r d ^ 2 : ℝ) : ℂ) := by
  unfold gramDet
  rw [show d - 1 = b+r by omega, gram_matrix, ← RingHom.map_det, det_formula, ← hd]
  simp only [prod_mul_distrib, prod_const, card_range, ← pow_mul, paired_double hd hb]
  rfl

private lemma prod_nonneg_cos (r d : ℕ) : 0 ≤ trigProduct Real.cos r d := by
  refine prod_nonneg fun i _ => prod_nonneg fun j _ => sub_nonneg.mpr ?_
  exact mul_le_one₀ (Real.cos_sq_le_one _) (sq_nonneg _) (Real.cos_sq_le_one _)

private lemma sin_cos (n : ℕ) (hn : 1 ≤ n) :
    trigProduct Real.sin (n-1) (2*n) = trigProduct Real.cos (n-1) (2*n) := by
  have swap (i : ℕ) (hi : i ∈ range (n-1)) :
      Real.sin (angle (2*n) (n-1-1-i)) = Real.cos (angle (2*n) i) := by
    have hi' := mem_range.mp hi
    have ha : angle (2*n) (n-1-1-i) = π / 2 - angle (2*n) i := by
      have he : ((n-1-1-i : ℕ) : ℝ) + 1 + ((i : ℝ)+1) = n := by
        exact_mod_cast (show n-1-1-i + 1 + (i+1) = n by omega)
      have hn' : 0 < (n : ℝ) := by positivity
      unfold angle
      push_cast
      field_simp
      linarith
    rw [ha, Real.sin_pi_div_two_sub]
  change (∏ i ∈ range (n-1), ∏ j ∈ range (n-1),
    (1 - Real.sin (angle (2*n) i) ^ 2 * Real.sin (angle (2*n) j) ^ 2)) = _
  unfold trigProduct
  rw [← prod_range_reflect]
  refine prod_congr rfl fun i hi => ?_
  rw [← prod_range_reflect]
  refine prod_congr rfl fun j hj => ?_
  rw [swap i hi, swap j hj]
  rfl

private lemma odd_raw (n : ℕ) : gramDet (2*n+1) = (a340291 n : ℂ) ^ 2 := by
  rw [raw_formula (b := n) (r := n) (by omega) (Or.inl rfl), ← Complex.ofReal_pow]
  congr 1
  rw [a340291, mul_pow, ← pow_mul, show (n+n)*(n+n) = 2*n^2*2 by ring]

private lemma even_scale (n : ℕ) (hn : 1 ≤ n) :
    2 * 4 ^ (2*(n-1)) * a340166 n =
    2 * 4 ^ (2*(n-1)*n) * trigProduct Real.cos (n-1) (2*n) := by
  have he : 2*(n-1) + 2*(n-1)^2 = 2*(n-1)*n := by
    cases n with
    | zero => omega
    | succ k => simp only [Nat.succ_sub_one]; ring
  rw [a340166, sin_cos n hn, ← mul_assoc, mul_assoc (2 : ℝ) _ (4 ^ _), ← pow_add, he]

private lemma even_raw (n : ℕ) (hn : 1 ≤ n) :
    gramDet (2*n) = ((2 * 4 ^ (2*(n-1)) * a340166 n : ℝ) : ℂ) ^ 2 := by
  have he : (n+(n-1))*(n+(n-1)) = 1 + 2*(n-1)*n*2 := by
    cases n with
    | zero => omega
    | succ k => simp only [Nat.succ_sub_one]; ring
  rw [raw_formula (b := n) (r := n-1) (by omega) (Or.inr (by omega)),
      even_scale n hn, ← Complex.ofReal_pow]
  congr 1
  rw [mul_pow, mul_pow, ← pow_mul, he, pow_add, pow_one]
  norm_num

private lemma volume {d : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (h : gramDet d = (x : ℂ) ^ 2) : a d = x := by
  rw [a, h, ← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq hx]

end
end Diamond071102

open Diamond071102 OMA.S_oeis_a071102_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a071102_c2.main := by
  constructor
  · intro n
    exact ⟨odd_raw n, volume (mul_nonneg (by positivity) (prod_nonneg_cos _ _)) (odd_raw n)⟩
  · intro n hn
    have h := even_raw n hn
    have hp : 0 ≤ 2 * 4 ^ (2*(n-1)) * a340166 n := by
      rw [even_scale n hn]
      exact mul_nonneg (by positivity) (prod_nonneg_cos _ _)
    exact ⟨h, volume hp h, (volume hp h).trans (even_scale n hn)⟩
