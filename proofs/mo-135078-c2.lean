import OMAStatements.S_mo_135078_c2

open OMA.S_mo_135078_c2 MeasureTheory Set

namespace CircularIntegral

@[simp] lemma val_nil (x y : ℝ) : value [] x y = 0 := rfl

lemma val_cons (m : Term) (p : Poly) (x y : ℝ) :
    value (m :: p) x y = m.c * (x : ℂ)^m.i * Complex.exp (m.u * x) *
      (y : ℂ)^m.j * Complex.exp (m.v * y) + value p x y := by
  simp only [value, List.map_cons, List.sum_cons]

lemma val_append (p q : Poly) (x y : ℝ) :
    value (p ++ q) x y = value p x y + value q x y := by
  simp only [value, List.map_append, List.sum_append]

lemma val_cont (p : Poly) (x : ℝ) : Continuous (value p x) := by
  induction p with
  | nil => exact continuous_const
  | cons m p ih =>
    simp only [show value (m :: p) x = fun y => _ from funext (val_cons m p x)]
    fun_prop

lemma deriv_mono (k v : ℂ) (n : ℕ) (y : ℝ) :
    HasDerivAt (fun t : ℝ => k * (t : ℂ)^n * Complex.exp (v * t))
      (k * ((n : ℂ) * (y : ℂ)^(n-1)) * Complex.exp (v * y) +
        k * (y : ℂ)^n * (Complex.exp (v * y) * v)) y := by
  simpa only [id_eq, mul_one] using!
    (((hasDerivAt_pow n (y : ℂ)).const_mul k).mul
      ((hasDerivAt_id (y : ℂ)).const_mul v).cexp).comp_ofReal

lemma deriv_term (i : ℕ) (u v : ℂ) (j : ℕ) (c : ℂ) (x y : ℝ) :
    HasDerivAt (value (antiTerm i u v j c) x)
      (c * (x : ℂ)^i * Complex.exp (u * x) * (y : ℂ)^j * Complex.exp (v * y)) y := by
  induction j generalizing c with
  | zero =>
    by_cases hv : v = 0
    · subst v
      rw [antiTerm, if_pos rfl, funext (val_cons _ _ x)]
      simp only [val_nil, add_zero]
      convert! deriv_mono (c * (x : ℂ)^i * Complex.exp (u * x)) 0 1 y using 1
      simp
    · simp only [antiTerm, if_neg hv, funext (val_cons _ _ x), val_nil, add_zero]
      convert! deriv_mono (c / v * (x : ℂ)^i * Complex.exp (u * x)) v 0 y using 1
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, pow_zero]
      field_simp
  | succ j ih =>
    by_cases hv : v = 0
    · subst v
      rw [antiTerm, if_pos rfl, funext (val_cons _ _ x)]
      simp only [val_nil, add_zero]
      convert! deriv_mono (c / (j + 2 : ℂ) * (x : ℂ)^i * Complex.exp (u * x)) 0 (j+2) y using 1
      have h : (j : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : j + 2 ≠ 0)
      simp only [Nat.cast_add, Nat.cast_ofNat, Nat.add_succ_sub_one, mul_zero, add_zero]
      field_simp
    · rw [antiTerm, if_neg hv, funext (val_cons _ _ x)]
      convert! (deriv_mono (c / v * (x : ℂ)^i * Complex.exp (u * x)) v (j+1) y).add
        (ih (-(c / v) * (j + 1 : ℂ))) using 1
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      field_simp
      ring

lemma deriv_poly (p : Poly) (x y : ℝ) :
    HasDerivAt (value (anti p) x) (value p x y) y := by
  induction p with
  | nil => exact hasDerivAt_const y (0 : ℂ)
  | cons m p ih =>
    rw [val_cons, show anti (m :: p) = antiTerm m.i m.u m.v m.j m.c ++ anti p by
      simp only [anti, List.flatMap_cons], funext (val_append _ _ x)]
    exact (deriv_term _ _ _ _ _ _ _).add ih

lemma integrate (p : Poly) (x l h : ℝ) :
    (∫ t in l..h, value p x t) = value (anti p) x h - value (anti p) x l :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv_poly p x t)
    ((val_cont p x).intervalIntegrable _ _)

lemma val_shift (r : ℂ) (p : Poly) (x y : ℝ) :
    value (shift r p) x y = Complex.exp (r * y) * value p x y := by
  induction p with
  | nil => simp [shift]
  | cons m p ih =>
    change value ({m with v := r + m.v} :: shift r p) _ _ = _
    simp only [val_cons, ih, add_mul, Complex.exp_add]
    ring

lemma val_neg (p : Poly) (x y : ℝ) :
    value (p.map fun m => {m with c := -m.c}) x y = -value p x y := by
  induction p with
  | nil => simp
  | cons m p ih =>
    simp only [List.map_cons, val_cons, ih]
    ring

def point (x y : ℝ) : Bound → ℝ
  | .fixed t => t
  | .first => x
  | .second => y

lemma val_subst (d : Bound) (p : Poly) (x y : ℝ) :
    value (substY d p) x y = value p x (point x y d) := by
  cases d with
  | second => rfl
  | fixed t =>
    induction p with
    | nil => rfl
    | cons m p ih =>
      simp only [substY, List.map_cons, val_cons, point, pow_zero, zero_mul,
        Complex.exp_zero, mul_one] at ih ⊢
      rw [ih]
      ring
  | first =>
    induction p with
    | nil => rfl
    | cons m p ih =>
      simp only [substY, List.map_cons, val_cons, point, pow_zero, zero_mul,
        Complex.exp_zero, mul_one, pow_add, add_mul, Complex.exp_add] at ih ⊢
      rw [ih]
      ring

lemma val_diag (p : Poly) (y : ℝ) :
    value (p.map fun m => ⟨m.c, 0, 0, m.i + m.j, m.u + m.v⟩) 0 y = value p y y := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    simp only [List.map_cons, val_cons, ih, pow_zero, zero_mul, Complex.exp_zero,
      mul_one, pow_add, add_mul, Complex.exp_add]
    ring

/-- 同时记录可积性，方便在相邻区间上拼接。 -/
def Area (f : ℝ → ℂ) (l h : ℝ) (z : ℂ) : Prop :=
  IntervalIntegrable f volume l h ∧ (∫ t in l..h, f t) = z

lemma join {f : ℝ → ℂ} {l m h : ℝ} {z w : ℂ}
    (hz : Area f l m z) (hw : Area f m h w) : Area f l h (z + w) := by
  refine ⟨hz.1.trans hw.1, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hz.1 hw.1, hz.2, hw.2]

lemma segment (f : ℝ → ℂ) (x y : ℝ) (s : ℂ) (p : Poly) (r q : ℂ) (lo hi : Bound)
    (hle : point x y lo ≤ point x y hi)
    (he : ∀ t, point x y lo ≤ t → t ≤ point x y hi →
      f t = Complex.exp (s + (r * t + q * y)) * value p x t) :
    Area f (point x y lo) (point x y hi) (Complex.exp s * value (piece p r q lo hi) x y) := by
  have eq : EqOn f (fun t => (Complex.exp s * Complex.exp (q * y)) * value (shift r p) x t)
      (uIcc (point x y lo) (point x y hi)) := by
    rw [uIcc_of_le hle]
    intro t ht
    dsimp only
    rw [he t ht.1 ht.2, val_shift, Complex.exp_add, Complex.exp_add]
    ring
  constructor
  · exact ((continuous_const.mul (val_cont (shift r p) x)).continuousOn.congr eq).intervalIntegrable
  · rw [intervalIntegral.integral_congr eq, intervalIntegral.integral_const_mul, integrate]
    simp only [piece, val_shift, val_append, val_neg, val_subst]
    ring

lemma three {f : ℝ → ℂ} {T : ℝ} (u v : ℝ) {x y : ℝ} {s : ℂ} {p q r : Poly}
    (h₁ : Area f 0 u (Complex.exp s * value p x y))
    (h₂ : Area f u v (Complex.exp s * value q x y))
    (h₃ : Area f v T (Complex.exp s * value r x y)) :
    (∫ t in 0..T, f t) = Complex.exp s * value (p ++ q ++ r) x y := by
  rw [(join (join h₁ h₂) h₃).2, val_append, val_append, mul_add, mul_add]

lemma down (a b : ℂ) {t y : ℝ} (h : t ≤ y) :
    a * t + b * ↑|t - y| = (a - b) * t + b * y := by
  rw [abs_of_nonpos (sub_nonpos.mpr h), Complex.ofReal_neg, Complex.ofReal_sub]
  ring

lemma up (a b : ℂ) {t y : ℝ} (h : y ≤ t) :
    a * t + b * ↑|t - y| = (a + b) * t + -b * y := by
  rw [abs_of_nonneg (sub_nonneg.mpr h), Complex.ofReal_sub]
  ring

/-- 在每一侧，递推给出除去已有指数因子后的剩余积分。
两个区间都包含公共端点，因此也可直接用于对角线。 -/
lemma kernel_eq (T : ℝ) (a b : ℂ) (x : ℝ) (hx : 0 ≤ x) (hxT : x ≤ T) (n : ℕ) :
    (∀ y : ℝ, 0 ≤ y → y ≤ x → ∀ s : ℂ,
      path T a b n x y s = Complex.exp s * value (kernel T a b n).1 x y) ∧
    (∀ y : ℝ, x ≤ y → y ≤ T → ∀ s : ℂ,
      path T a b n x y s = Complex.exp s * value (kernel T a b n).2 x y) := by
  induction n with
  | zero =>
    constructor
    · intro y _ hy s
      simp only [path, kernel, val_cons, val_nil, pow_zero, mul_one, one_mul, add_zero,
        abs_of_nonpos (sub_nonpos.mpr hy), Complex.ofReal_neg, Complex.ofReal_sub]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    · intro y hy _ s
      simp only [path, kernel, val_cons, val_nil, pow_zero, mul_one, one_mul, add_zero,
        abs_of_nonneg (sub_nonneg.mpr hy), Complex.ofReal_sub]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
  | succ n ih =>
    rw [kernel]
    generalize kernel T a b n = k at ih ⊢
    obtain ⟨l, h⟩ := k
    obtain ⟨left, right⟩ := ih
    dsimp only at left right ⊢
    constructor
    · intro y hy hyx s
      rw [path]
      apply three y x
      · refine segment _ x y s l (a-b) b (.fixed 0) .second hy ?_
        intro t ht hty
        rw [left t ht (le_trans hty hyx), down a b (y := y) hty]
      · refine segment _ x y s l (a+b) (-b) .second .first hyx ?_
        intro t hyt htx
        rw [left t (le_trans hy hyt) htx, up a b (y := y) hyt]
      · refine segment _ x y s h (a+b) (-b) .first (.fixed T) hxT ?_
        intro t hxt ht
        rw [right t hxt ht, up a b (le_trans hyx hxt)]
    · intro y hxy hyT s
      rw [path]
      apply three x y
      · refine segment _ x y s l (a-b) b (.fixed 0) .first hx ?_
        intro t ht htx
        rw [left t ht htx, down a b (le_trans htx hxy)]
      · refine segment _ x y s h (a-b) b .first .second hxy ?_
        intro t hxt hty
        rw [right t hxt (le_trans hty hyT), down a b (y := y) hty]
      · refine segment _ x y s h (a+b) (-b) .second (.fixed T) hyT ?_
        intro t hyt ht
        rw [right t (le_trans hxy hyt) ht, up a b (y := y) hyt]

end CircularIntegral

open CircularIntegral

theorem OMA.solution : type_of% @OMA.S_mo_135078_c2.main := by
  intro n T hT a b
  unfold formula
  dsimp only
  rw [← integrate]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hT.le]
  intro x hx
  dsimp only
  rw [(kernel_eq T a b x hx.1 hx.2 n).1 x hx.1 le_rfl, val_shift, val_diag]
