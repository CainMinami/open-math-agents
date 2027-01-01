import OMAStatements.S_mo_271853_c2

/-!
嵌套三分搜索。内层误差通过凸性传递到外层。
对角反例沿用 fedja 的思路，计算改写自 @connoranderson
在 mo-271853 中的证明（MathOverflow 271853）。
-/

namespace OMA.S_mo_271853_c2
open Matrix Finset
open scoped Matrix.Norms.L2Operator

private lemma diag_res_norm {n : ℕ} (d : Fin n → ℂ) (z : ℂ) :
    ‖(1:Mat n n) - z • diagonal d‖ = ‖fun i => 1-z*d i‖ := by
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub,
    Matrix.l2_opNorm_diagonal]
  rfl

private lemma frobeniusCoeff_diagonal {n : ℕ} (d : Fin n → ℂ) :
    frobeniusCoeff (1 : Mat n n) (diagonal d) = (∑ i, star (d i)) / ((∑ i, ‖d i‖^2 : ℝ) : ℂ) := by
  simp [frobeniusCoeff, Matrix.one_apply, Matrix.diagonal_apply, apply_ite, eq_comm]

private lemma example_loss (n : ℕ) (hn : 2 ≤ n) : ∃ Y : Mat n n,
    (1+Real.sqrt n)/2 ≤ ‖(1:Mat n n)-frobeniusCoeff 1 Y • Y‖ := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  let r : ℝ := Real.sqrt (m+2)
  have hr : r^2 = (m:ℝ)+2 := Real.sq_sqrt (by positivity)
  have hrr : 1 < r := by nlinarith [show 0≤r from Real.sqrt_nonneg _]
  let d : Fin (m+2) → ℂ := Fin.cases ((r-1:ℝ):ℂ) (fun _ => -1)
  have hc : frobeniusCoeff (1:Mat (m+2) (m+2)) (diagonal d) = ((-1/2:ℝ):ℂ) := by
    rw [frobeniusCoeff_diagonal]
    have hnum : (∑ i, star (d i)) = (((r-1)-(m+1):ℝ):ℂ) := by
      rw [Fin.sum_univ_succ]
      simp [d]; ring
    have hden : (∑ i, ‖d i‖^2) = (r-1)^2+((m:ℝ)+1) := by
      rw [Fin.sum_univ_succ]
      simp [d]
      rw [←Complex.ofReal_one,←Complex.ofReal_sub]
      simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [hnum,hden,←Complex.ofReal_div]
    apply congrArg Complex.ofReal
    apply (div_eq_iff (by positivity : (r-1)^2+((m:ℝ)+1)≠0)).mpr
    nlinarith
  refine ⟨diagonal d, ?_⟩
  rw [hc,diag_res_norm]
  push_cast
  change (1+r)/2 ≤ ‖fun i => (1:ℂ) - (-1/2)*d i‖
  have hzero : ‖(1:ℂ) - (-1/2)*d 0‖ = (1+r)/2 := by
    have he : (1:ℂ) - (-1/2)*d 0 = (((1+r)/2:ℝ):ℂ) := by simp [d]; ring
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  rw [← hzero]
  exact norm_le_pi_norm (fun i => (1:ℂ) - (-1/2)*d i) 0

private lemma unbounded :
    ¬ ∃ K : ℝ, 0 ≤ K ∧ ∀ (m n : ℕ) (X Y : Mat m n) (z : ℂ),
      objective X Y (frobeniusCoeff X Y) ≤ K * objective X Y z := by
  rintro ⟨K, hK, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ((2*K)^2)
  obtain ⟨Y, hY⟩ := example_loss (m+2) (by omega)
  have ht := h _ _ 1 Y 0
  unfold objective at ht
  rw [zero_smul, sub_zero, norm_one, mul_one] at ht
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ ↑(m+2 : ℕ) by positivity)
  push_cast at hs hY
  nlinarith [Real.sqrt_nonneg ((m:ℝ)+2)]

private noncomputable def search (s : ℝ → Strategy) : ℕ → ℝ → ℝ → Strategy
  | 0, a, _ => s a
  | n+1, a, b => fun f =>
    if f (s ((2*a+b)/3) f) ≤ f (s ((a+2*b)/3) f)
    then search s n a ((a+2*b)/3) f
    else search s n ((2*a+b)/3) b f

private lemma cost {s : ℝ → Strategy} {d : ℕ} (h : ∀ x, Within d (s x))
    (n : ℕ) (a b : ℝ) : Within (n*(2*d+1)+d) (search s n a b) := by
  induction n generalizing a b with
  | zero => simpa [search] using h a
  | succ n ih =>
    rw [search, show (n+1)*(2*d+1)+d = 2*d+1+(n*(2*d+1)+d) by ring]
    exact Within.compare (h _) (h _) (ih _ _) (ih _ _)

private lemma location (s : ℝ → Strategy) (n : ℕ) (a b : ℝ) (hab : a ≤ b)
    (f : ℂ → ℝ) : ∃ x ∈ Set.Icc a b, search s n a b f = s x f := by
  induction n generalizing a b with
  | zero => exact ⟨a, ⟨le_rfl, hab⟩, rfl⟩
  | succ n ih =>
    simp only [search]
    split
    · obtain ⟨x, ⟨hx, hx'⟩, e⟩ := ih a ((a+2*b)/3) (by linarith)
      exact ⟨x, ⟨hx, by linarith⟩, e⟩
    · obtain ⟨x, ⟨hx, hx'⟩, e⟩ := ih ((2*a+b)/3) b (by linarith)
      exact ⟨x, ⟨by linarith, hx'⟩, e⟩

private def AlmostConvex (g : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ u x t : ℝ, 0 ≤ t → t ≤ 1 →
    g ((1-t)*u + t*x) ≤ (1-t)*g u + t*g x + ε

/- 如果被舍弃的点 x 比保留的采样点 u 更好，比较结果和近似凸性
   使它们的函数值之差至多为两倍的内层误差。 -/
private lemma discard {g : ℝ → ℝ} {ε : ℝ} (hc : AlmostConvex g ε)
    {u v x : ℝ} (h : g u ≤ g v)
    (hpos : (u < v ∧ v ≤ x ∧ x ≤ 2*v-u) ∨ (v < u ∧ x ≤ v ∧ 2*v-u ≤ x)) :
    g u ≤ g x + 2*ε := by
  let t := (v-u)/(x-u)
  have ht : 1/2 ≤ t ∧ t ≤ 1 ∧ x-u ≠ 0 := by
    dsimp [t]
    rcases hpos with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
    · have hp : 0 < x-u := by linarith
      exact ⟨(le_div_iff₀ hp).2 (by linarith), (div_le_iff₀ hp).2 (by linarith), hp.ne'⟩
    · have hn : x-u < 0 := by linarith
      exact ⟨(le_div_iff_of_neg hn).2 (by linarith), (div_le_iff_of_neg hn).2 (by linarith), hn.ne⟩
  have e : (1-t)*u+t*x = v := by
    have hmul : t*(x-u) = v-u := div_mul_cancel₀ _ ht.2.2
    linarith
  have hq := hc u x t (by linarith [ht.1]) ht.2.1
  rw [e] at hq
  have he := hc x x 0 le_rfl zero_le_one
  simp at he
  by_cases hle : g u ≤ g x
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr (le_of_not_ge hle))]

private noncomputable def err (n : ℕ) (a b L ε : ℝ) : ℝ :=
  L*(b-a)*(2/3)^n + (2*(n:ℝ)+1)*ε

set_option maxHeartbeats 800000 in
private lemma accuracy (s : ℝ → Strategy) (f : ℂ → ℝ) (g : ℝ → ℝ)
    (hg : ∀ x, f (s x f) = g x)
    {L ε : ℝ} (hL : 0 ≤ L) (he : 0 ≤ ε)
    (hc : AlmostConvex g ε)
    (hl : ∀ a x : ℝ, a ≤ x → g a ≤ g x + L*(x-a) + ε)
    (n : ℕ) (a b x : ℝ) (ha : a ≤ x) (hb : x ≤ b) :
    f (search s n a b f) ≤ g x + err n a b L ε := by
  induction n generalizing a b x with
  | zero =>
    rw [search, hg]
    simp only [err, pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_add, one_mul]
    linarith [hl a x ha, mul_le_mul_of_nonneg_left hb hL]
  | succ n ih =>
    let p := (2*a+b)/3
    let q := (a+2*b)/3
    have hp : 3*p = 2*a+b := by dsimp [p]; ring
    have hq : 3*q = a+2*b := by dsimp [q]; ring
    have el : err (n+1) a b L ε = err n a q L ε + 2*ε := by
      simp only [err, q, pow_succ, Nat.cast_succ]; ring
    have er : err (n+1) a b L ε = err n p b L ε + 2*ε := by
      simp only [err, p, pow_succ, Nat.cast_succ]; ring
    simp only [search, hg]
    split
    · rename_i h
      change g p ≤ g q at h
      rw [el]
      by_cases hx : x ≤ q
      · exact (ih a q x ha hx).trans (by linarith)
      · have hd := discard hc (x := x) h (Or.inl ⟨by linarith, by linarith, by linarith⟩)
        exact (ih a q p (by linarith) (by linarith)).trans (by linarith)
    · rename_i h
      change ¬ g p ≤ g q at h
      rw [er]
      by_cases hx : p ≤ x
      · exact (ih p b x hx hb).trans (by linarith)
      · have hd := discard hc (x := x) (le_of_not_ge h)
          (Or.inr ⟨by linarith, by linarith, by linarith⟩)
        exact (ih p b q (by linarith) (by linarith)).trans (by linarith)

private def point (x y : ℝ) : ℂ := ⟨x,y⟩

private lemma convex_obj {m n : ℕ} (X Y : Mat m n) (a b x y t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    objective X Y (point ((1-t)*a+t*x) ((1-t)*b+t*y)) ≤
    (1-t)*objective X Y (point a b) + t*objective X Y (point x y) := by
  let u : ℂ := ((1-t:ℝ) : ℂ)
  let v : ℂ := t
  have huv : u+v = 1 := by simp [u,v]
  have e : point ((1-t)*a+t*x) ((1-t)*b+t*y) = u*point a b + v*point x y := by
    apply Complex.ext <;> simp [u,v,point]
  have eq : X - (u*point a b + v*point x y) • Y =
      u • (X - point a b • Y) + v • (X - point x y • Y) := by
    rw [smul_sub, smul_sub, smul_smul, smul_smul, sub_add_sub_comm,
      ← add_smul, huv, one_smul, add_smul]
  unfold objective
  rw [e, eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, show ‖u‖ = 1-t by
        rw [show u = ((1-t:ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht')],
      show ‖v‖ = t by simp [v,abs_of_nonneg ht]]

private lemma lip_obj {m n : ℕ} (X Y : Mat m n) (u v : ℂ) :
    objective X Y u ≤ objective X Y v + ‖Y‖*‖v-u‖ := by
  unfold objective
  calc
    _ = ‖(X - v • Y) + (v-u) • Y‖ := by rw [sub_smul, sub_add_sub_cancel]
    _ ≤ _ := by simpa only [norm_smul, mul_comm] using norm_add_le (X - v • Y) ((v-u) • Y)

private lemma vertical (a x y : ℝ) (h : a ≤ y) :
    ‖point x y - point x a‖ = y-a := by
  have he : point x y - point x a = ((y-a:ℝ):ℂ) * Complex.I := by
    apply Complex.ext <;> simp [point]
  rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr h)]

private lemma horizontal (a x y : ℝ) (h : a ≤ x) :
    ‖point x y - point a y‖ = x-a := by
  have he : point x y - point a y = ((x-a:ℝ):ℂ) := by apply Complex.ext <;> simp [point]
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)]

private noncomputable def column (d : ℕ) (R x : ℝ) : Strategy :=
  search (fun y _ => point x y) d (-R) R

private noncomputable def solve (d : ℕ) (R : ℝ) : Strategy :=
  search (column d R) d (-R) R

private lemma solve_cost (d : ℕ) (R : ℝ) :
    Within (d*(2*d+1)+d) (solve d R) := by
  apply cost
  intro x
  simpa [column] using cost (s := fun y _ => point x y) (d := 0)
    (fun y => Within.fixed (point x y)) d (-R) R

private lemma column_spec {m n : ℕ} (X Y : Mat m n) (d : ℕ) (R x y : ℝ)
    (h : y ∈ Set.Icc (-R) R) :
    objective X Y (column d R x (objective X Y)) ≤
    objective X Y (point x y) + err d (-R) R ‖Y‖ 0 := by
  refine accuracy (fun w _ => point x w) (objective X Y)
    (fun w => objective X Y (point x w)) (fun _ => rfl)
    (norm_nonneg Y) le_rfl ?_ ?_ d (-R) R y h.1 h.2
  · intro u v t ht ht'
    have hc := convex_obj X Y x u x v t ht ht'
    rw [show (1-t)*x+t*x = x by ring] at hc
    simpa only [add_zero] using hc
  · intro a b hab
    have hl := lip_obj X Y (point x a) (point x b)
    rw [vertical a x b hab] at hl
    simpa only [add_zero] using hl

set_option maxHeartbeats 600000 in
private lemma solve_spec {m n : ℕ} (X Y : Mat m n) (d : ℕ) (R x y : ℝ)
    (hx : x ∈ Set.Icc (-R) R) (hy : y ∈ Set.Icc (-R) R) :
    objective X Y (solve d R (objective X Y)) ≤
    objective X Y (point x y) + (2*(d:ℝ)+3)*(2*R*‖Y‖)*(2/3)^d := by
  let f := objective X Y
  let g := fun u => f (column d R u f)
  let ε := err d (-R) R ‖Y‖ 0
  have hR : 0 ≤ R := by linarith [hx.1, hx.2]
  have he : 0 ≤ ε := by
    unfold ε err
    have hh : 0 ≤ R - -R := by linarith
    positivity
  have loc (u : ℝ) : ∃ v ∈ Set.Icc (-R) R, g u = f (point u v) := by
    obtain ⟨v,hv,ev⟩ := location (fun w _ => point u w) d (-R) R (by linarith) f
    exact ⟨v, hv, congrArg f ev⟩
  have spec (u v : ℝ) (hv : v ∈ Set.Icc (-R) R) : g u ≤ f (point u v) + ε :=
    column_spec X Y d R u v hv
  have hc : AlmostConvex g ε := by
    intro a b t ht ht'
    obtain ⟨v,hv,ev⟩ := loc a
    obtain ⟨w,hw,ew⟩ := loc b
    have hmem : (1-t)*v+t*w ∈ Set.Icc (-R) R := by
      have hp := sub_nonneg.mpr ht'
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left hv.1 hp, mul_le_mul_of_nonneg_left hw.1 ht]
      · nlinarith [mul_le_mul_of_nonneg_left hv.2 hp, mul_le_mul_of_nonneg_left hw.2 ht]
    rw [ev, ew]
    exact (spec _ _ hmem).trans (add_le_add_left (convex_obj X Y a v b w t ht ht') _)
  have hl (a b : ℝ) (hab : a ≤ b) : g a ≤ g b + ‖Y‖*(b-a) + ε := by
    obtain ⟨w,hw,ew⟩ := loc b
    have hh := lip_obj X Y (point a w) (point b w)
    rw [horizontal a b w hab] at hh
    rw [ew]
    exact (spec a w hw).trans (add_le_add_left hh _)
  have ho := accuracy (column d R) f g (fun _ => rfl) (norm_nonneg Y) he hc hl
    d (-R) R x hx.1 hx.2
  refine ho.trans ?_
  calc
    _ ≤ (f (point x y) + ε) + err d (-R) R ‖Y‖ ε := by gcongr; exact spec x y hy
    _ = _ := by unfold ε err f; ring

private def steps (k : ℕ) := 4*k+16

private lemma decay (k : ℕ) :
    (2*(steps k:ℝ)+3)*4*(2/3)^(steps k) ≤ 1/2^k := by
  induction k with
  | zero => norm_num [steps]
  | succ k ih =>
    have hs : steps (k+1) = steps k + 4 := by unfold steps; omega
    rw [hs, Nat.cast_add, Nat.cast_ofNat, pow_add, pow_succ (2:ℝ) k]
    calc
      _ = ((2*(steps k:ℝ)+11)*4*(2/3)^4)*(2/3)^(steps k) := by ring
      _ ≤ ((2*(steps k:ℝ)+3)*4/2)*(2/3)^(steps k) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h : (16:ℝ) ≤ steps k := by exact_mod_cast (show 16 ≤ steps k by unfold steps; omega)
        linarith
      _ = (2*(steps k:ℝ)+3)*4*(2/3)^(steps k)/2 := by ring
      _ ≤ (1/2^k)/2 := by gcongr
      _ = _ := by ring

private lemma restrict_disk {m n : ℕ} (X Y : Mat m n) (hY : Y ≠ 0) (z : ℂ) :
    ∃ w : ℂ, ‖w‖ ≤ radius X Y ∧ objective X Y w ≤ objective X Y z := by
  have hy := norm_pos_iff.mpr hY
  by_cases hz : ‖z‖ ≤ radius X Y
  · exact ⟨z,hz,le_rfl⟩
  refine ⟨0, by rw [norm_zero]; unfold radius; positivity, ?_⟩
  have hz' := (div_lt_iff₀ hy).mp (lt_of_not_ge hz)
  have h := norm_sub_norm_le (z • Y) X
  rw [norm_smul, norm_sub_rev] at h
  unfold objective
  rw [zero_smul, sub_zero]
  linarith

private lemma guarantee (k m n : ℕ) (X Y : Mat m n) (z : ℂ) :
    objective X Y (solve (steps k) (radius X Y) (objective X Y)) ≤
      objective X Y z + ‖X‖ / 2^k := by
  by_cases hy : Y = 0
  · simp only [hy, objective, smul_zero, sub_zero, le_add_iff_nonneg_right]
    positivity
  obtain ⟨w, hw, hz⟩ := restrict_disk X Y hy z
  have hr := abs_le.mp ((Complex.abs_re_le_norm w).trans hw)
  have hi := abs_le.mp ((Complex.abs_im_le_norm w).trans hw)
  have hR : radius X Y * ‖Y‖ = 2 * ‖X‖ := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy)
  refine (solve_spec X Y (steps k) (radius X Y) w.re w.im hr hi).trans ?_
  apply add_le_add hz
  rw [mul_assoc (2:ℝ) (radius X Y), hR]
  calc
    _ = ‖X‖ * ((2*(steps k:ℝ)+3)*4*(2/3)^(steps k)) := by ring
    _ ≤ ‖X‖ * (1/2^k) := mul_le_mul_of_nonneg_left (decay k) (norm_nonneg X)
    _ = _ := by ring

private lemma work (k : ℕ) : steps k*(2*steps k+1)+steps k ≤ 544*(k+1)^2 := by
  unfold steps
  nlinarith

private lemma attained {m n : ℕ} (X Y : Mat m n) :
    ∃ z : ℂ, ∀ w : ℂ, objective X Y z ≤ objective X Y w := by
  by_cases hy : Y = 0
  · exact ⟨0, fun w => by simp [objective, hy]⟩
  have hR : 0 ≤ radius X Y := by unfold radius; positivity
  have hcont : Continuous (objective X Y) := by
    unfold objective
    fun_prop
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0:ℂ) (radius X Y)).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR⟩ hcont.continuousOn
  refine ⟨z, fun w => ?_⟩
  obtain ⟨v, hv, hvw⟩ := restrict_disk X Y hy w
  exact (hz (show v ∈ Metric.closedBall (0:ℂ) (radius X Y) by
    rwa [Metric.mem_closedBall, dist_zero_right])).trans hvw

/- 把两个坐标的搜索区间都缩放到 [-1,1]，使策略只依赖所需精度。 -/
private lemma scaled {m n : ℕ} (X Y : Mat m n) (z : ℂ) (k : ℕ) :
    objective X Y (estimate (solve (steps k) 1) X Y) ≤
      objective X Y z + ‖X‖ / 2^k := by
  by_cases hx : X = 0
  · simp [hx, estimate, radius, objective]
  by_cases hy : Y = 0
  · simp only [hy, objective, smul_zero, sub_zero, le_add_iff_nonneg_right]
    positivity
  have hX := norm_pos_iff.mpr hx
  have hY := norm_pos_iff.mpr hy
  have hR : 0 < radius X Y := by unfold radius; positivity
  let r : ℂ := radius X Y
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have he : radius X (r • Y) = 1 := by
    have hn : ‖r‖ = radius X Y := by
      rw [show r = ((radius X Y):ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR]
    unfold radius
    rw [norm_smul, hn, radius, div_mul_cancel₀ _ hY.ne', div_self (by positivity)]
  have h := guarantee k m n X (r • Y) (z/r)
  have eq : objective X (r • Y) = fun w => objective X Y (w*r) := by
    funext w
    unfold objective
    rw [mul_smul]
  rw [he, eq] at h
  simp only [div_mul_cancel₀ _ hr] at h
  exact h

end OMA.S_mo_271853_c2

open OMA.S_mo_271853_c2

theorem OMA.solution : type_of% @OMA.S_mo_271853_c2.main := by
  refine ⟨⟨544, fun k => solve (steps k) 1, ?_, ?_⟩, unbounded⟩
  · exact fun k => ⟨_, work k, solve_cost (steps k) 1⟩
  · intro m n X Y
    obtain ⟨z, hz⟩ := attained X Y
    exact ⟨z, hz, scaled X Y z⟩
