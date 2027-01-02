import OMAStatements.S_mo_482623_c2

open Finset ArithmeticFunction intervalIntegral
open MeasureTheory (volume IntegrableOn)
open OMA.S_mo_482623_c2

namespace MobiusTransfer

private noncomputable def a (n : ℕ) : ℝ := moebius n

private theorem a_bound (n : ℕ) : |a n| ≤ 1 := by
  unfold a
  exact_mod_cast (abs_moebius_le_one (n := n))

private theorem double_odd (k : ℕ) : a (2 * (2*k+1)) = -a (2*k+1) := by
  have h : Nat.Coprime 2 (2*k+1) := by
    rw [Nat.coprime_two_left]
    exact ⟨k, rfl⟩
  unfold a
  rw [isMultiplicative_moebius.map_mul_of_coprime h, moebius_apply_prime Nat.prime_two]
  push_cast
  ring

private theorem four (k : ℕ) : a (4*k) = 0 := by
  have hn : ¬Squarefree (4*k) := by
    intro hs
    have h := hs 2 (show 2 * 2 ∣ 4*k from ⟨k, rfl⟩)
    norm_num at h
  simp [a, moebius_eq_zero_of_not_squarefree hn]

private noncomputable def oddSum (m : ℕ) := ∑ k ∈ range m, a (2*k+1)

private theorem oddSucc (m : ℕ) : oddSum (m+1) = oddSum m + a (2*m+1) :=
  sum_range_succ _ _

/- 奇数项和其两倍相消，四的倍数为零，只留下 (n/2,n] 中的奇数项。 -/
private theorem pairSum (n : ℕ) :
    ∑ k ∈ Ioc 0 n, a k = oddSum ((n+1)/2) - oddSum ((n+2)/4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n), ih]
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [show (n+1+1)/2 = k+1 by omega, show (n+1)/2 = k by omega,
          show (n+1+2)/4 = (n+2)/4 by omega, oddSucc, show n+1 = 2*k+1 by omega]
      ring
    · rw [show (n+1+1)/2 = (n+1)/2 by omega]
      rcases Nat.even_or_odd k with ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [show (n+1+2)/4 = i+1 by omega, show (n+2)/4 = i by omega,
            oddSucc, show n+1 = 2*(2*i+1) by omega, double_odd]
        ring
      · rw [show (n+1+2)/4 = (n+2)/4 by omega, show n+1 = 4*(i+1) by omega, four, add_zero]

private theorem odd_diff {m n : ℕ} (hm : m ≤ n) :
    |oddSum n - oddSum m| ≤ (n : ℝ) - m := by
  induction n, hm using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [oddSucc, add_sub_right_comm, Nat.cast_succ]
    exact (abs_add_le _ _).trans (by linarith [a_bound (2*n+1)])

private noncomputable def u (x : ℝ) := (⌊x⌋₊ + 1) / 2
private noncomputable def v (x : ℝ) := (⌊x⌋₊ + 2) / 4

private theorem counts {x : ℝ} (hx : 0 ≤ x) :
    (2 * (u x : ℝ) ≤ x + 1 ∧ x ≤ 2 * (u x : ℝ) + 1) ∧
    (4 * (v x : ℝ) ≤ x + 2 ∧ x ≤ 4 * (v x : ℝ) + 2) := by
  have h₁ : 2 * u x ≤ ⌊x⌋₊ + 1 := by unfold u; omega
  have h₂ : ⌊x⌋₊ + 1 ≤ 2 * u x + 1 := by unfold u; omega
  have h₃ : 4 * v x ≤ ⌊x⌋₊ + 2 := by unfold v; omega
  have h₄ : ⌊x⌋₊ + 1 ≤ 4 * v x + 2 := by unfold v; omega
  have hf := Nat.floor_le hx
  have hg := Nat.lt_floor_add_one x
  constructor <;> constructor
  · exact (show 2 * (u x : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1 by exact_mod_cast h₁).trans (by linarith)
  · exact hg.le.trans (by exact_mod_cast h₂)
  · exact (show 4 * (v x : ℝ) ≤ (⌊x⌋₊ : ℝ) + 2 by exact_mod_cast h₃).trans (by linarith)
  · exact hg.le.trans (by exact_mod_cast h₄)

private theorem paired (x : ℝ) : M x = oddSum (u x) - oddSum (v x) :=
  pairSum ⌊x⌋₊

private theorem cap {x : ℝ} (hx : 0 ≤ x) : |M x| ≤ x / 4 + 1 := by
  rw [paired]
  obtain ⟨⟨h, _⟩, _, g⟩ := counts hx
  exact (odd_diff (show v x ≤ u x by unfold u v; omega)).trans (by linarith)

private theorem increment {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    |M y - M x| ≤ 3 / 4 * (y - x) + 2 := by
  have h := Nat.floor_le_floor hxy
  have h₁ := odd_diff (show u x ≤ u y by unfold u; omega)
  have h₂ := odd_diff (show v x ≤ v y by unfold v; omega)
  obtain ⟨⟨_, ax⟩, _, bx⟩ := counts hx
  obtain ⟨⟨ay, _⟩, by', _⟩ := counts (hx.trans hxy)
  rw [paired, paired, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith)

private theorem sumZero (x : ℝ) : ∑ k ∈ Icc 0 ⌊x⌋₊, a k = M x := by
  rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
  simp [a, M]

private noncomputable def logSum (x : ℝ) :=
  ∑ k ∈ Ioc 0 ⌊x⌋₊, Real.log k * a k

private theorem expand {x : ℝ} (hx : 0 < x) :
    checkM x = Real.log x * M x - logSum x := by
  unfold checkM M logSum
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hp : 0 < n := (mem_Ioc.mp hn).1
  rw [Real.log_div hx.ne' (by positivity)]
  unfold a
  ring

private theorem logSum_sub {l b : ℝ} (hlb : l ≤ b) :
    logSum b - logSum l = ∑ k ∈ Ioc ⌊l⌋₊ ⌊b⌋₊, Real.log k * a k := by
  have h := Nat.floor_le_floor hlb
  have eq : Ioc 0 ⌊b⌋₊ = Ioc 0 ⌊l⌋₊ ∪ Ioc ⌊l⌋₊ ⌊b⌋₊ := by
    ext k
    simp only [mem_union, mem_Ioc]
    omega
  have hd : Disjoint (Ioc 0 ⌊l⌋₊) (Ioc ⌊l⌋₊ ⌊b⌋₊) := by
    apply disjoint_left.mpr
    intro k hk hg
    exact (not_lt_of_ge (mem_Ioc.mp hk).2) (mem_Ioc.mp hg).1
  unfold logSum
  rw [eq, sum_union hd, add_sub_cancel_left]

private noncomputable def F (t : ℝ) := t⁻¹ * M t

private theorem logInt {l b : ℝ} (hl : 0 < l) :
    IntegrableOn (deriv Real.log) (Set.Icc l b) := by
  rw [Real.deriv_log']
  exact (continuousOn_id.inv₀ (fun t ht => (hl.trans_le ht.1).ne')).integrableOn_Icc

private theorem fInt {l b : ℝ} (hl : 0 < l) (hlb : l ≤ b) :
    IntervalIntegrable F volume l b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlb]
  have h := integrableOn_mul_sum_Icc a (m := 0) hl.le (logInt (b := b) hl)
  simp only [Real.deriv_log, sumZero] at h
  exact h

private theorem abel {l b : ℝ} (hl : 0 < l) (hlb : l ≤ b) :
    (∫ t in l..b, F t) = checkM b - checkM l := by
  have h := sum_mul_eq_sub_sub_integral_mul a hl.le hlb
    (fun t ht => Real.differentiableAt_log (hl.trans_le ht.1).ne') (logInt hl)
  rw [← logSum_sub hlb, ← integral_of_le hlb] at h
  simp only [Real.deriv_log, sumZero] at h
  rw [expand (hl.trans_le hlb), expand hl]
  unfold F
  linarith

private theorem signed_le {s : ℝ} (hs : |s| = 1) (b : ℝ) : s * b ≤ |b| := by
  calc
    _ ≤ |s * b| := le_abs_self _
    _ = _ := by rw [abs_mul, hs, one_mul]

private theorem slope {x z s : ℝ} (hx : 0 < x) (hz : 0 < z) (hs : |s| = 1) :
    s * M x - 3 / 4 * |z - x| - 2 ≤ s * M z := by
  have h : |M x - M z| ≤ 3 / 4 * |z - x| + 2 := by
    rcases le_total x z with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact increment hx.le h
    · rw [abs_sub_comm z, abs_of_nonneg (sub_nonneg.mpr h)]
      exact increment hz.le h
  linarith [(signed_le hs _).trans h]

/- 两侧相同高度的下界可配对，因为 1/(y-t) + 1/(y+t) ≥ 2/y。 -/
private theorem pairLower {y t s w : ℝ} (ht : 0 ≤ t) (hyt : t < y)
    (hw : 0 ≤ w) (hl : w ≤ s * M (y - t)) (hr : w ≤ s * M (y + t)) :
    2 / y * w ≤ s * (F (y - t) + F (y + t)) := by
  have hy : 0 < y := ht.trans_lt hyt
  have hm : 0 < y - t := sub_pos.mpr hyt
  have hp : 0 < y + t := by positivity
  have hi : 2 / y ≤ (y - t)⁻¹ + (y + t)⁻¹ := by
    field_simp
    nlinarith [sq_nonneg t]
  calc
    _ ≤ ((y - t)⁻¹ + (y + t)⁻¹) * w := mul_le_mul_of_nonneg_right hi hw
    _ ≤ (y - t)⁻¹ * (s * M (y - t)) + (y + t)⁻¹ * (s * M (y + t)) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hl (by positivity))
        (mul_le_mul_of_nonneg_left hr (by positivity))
    _ = _ := by unfold F; ring

private theorem triangleInt {y h A s : ℝ} (hh : 0 < h) (hy : h < y)
    (H : ∀ t ∈ Set.Icc 0 h,
      2 / y * (A - 3 / 4 * t) ≤ s * (F (y - t) + F (y + t))) :
    2 / y * (h * A - 3 / 4 * (h^2 / 2)) ≤ s * (checkM (y + h) - checkM (y - h)) := by
  have hl := fInt (sub_pos.mpr hy) (show y - h ≤ y by linarith)
  have hr := fInt (hh.trans hy) (show y ≤ y + h by linarith)
  have hi : IntervalIntegrable (fun t => F (y - t)) volume 0 h := by
    simpa using hl.symm.comp_sub_left y
  have hj : IntervalIntegrable (fun t => F (y + t)) volume 0 h := by
    simpa using hr.comp_add_left y
  have hk : IntervalIntegrable (fun t : ℝ => (3 : ℝ) / 4 * t) volume 0 h :=
    (by fun_prop : Continuous (fun t : ℝ => (3 : ℝ) / 4 * t)).intervalIntegrable _ _
  have hd : IntervalIntegrable (fun t => A - 3 / 4 * t) volume 0 h :=
    intervalIntegrable_const.sub hk
  have hb := integral_mono_on hh.le (hd.const_mul (2 / y)) ((hi.add hj).const_mul s) H
  rw [integral_const_mul, integral_sub intervalIntegrable_const hk, integral_const,
    integral_const_mul, integral_id, integral_const_mul, integral_add hi hj,
    integral_comp_sub_left F, integral_comp_add_left F, sub_zero, sub_zero y, add_zero,
    integral_add_adjacent_intervals hl hr, abel (sub_pos.mpr hy) (by linarith)] at hb
  simpa [smul_eq_mul] using hb

/- 如果带符号的 M(x) 过大，增量界会在 y 的两侧给出一个三角形下界，
其加权积分超过两个端点的平滑和所允许的差值。 -/
private theorem transfer {ε x₀ x y h s : ℝ}
    (H : ∀ t : ℝ, x₀ ≤ t → |checkM t| ≤ ε * t)
    (hx : 0 < x) (hxy : x ≤ y) (hh : 0 < h) (hy : h < y) (hl : x₀ ≤ y - h)
    (heq : h^2 = 8 * ε / 3 * y^2) (hs : |s| = 1) :
    s * M x ≤ 3 / 4 * (h + (y - x)) + 2 := by
  by_contra! bad
  let A := s * M x - 3 / 4 * (y - x) - 2
  have hA : 3 / 4 * h < A := by unfold A; linarith
  have lb : 2 / y * (h * A - 3 / 4 * (h^2 / 2)) ≤
      s * (checkM (y + h) - checkM (y - h)) := by
    apply triangleInt hh hy
    intro t ht
    obtain ⟨ht, ht'⟩ := ht
    have htY := ht'.trans_lt hy
    apply pairLower ht htY (by linarith)
    · have e : |y - t - x| ≤ y - x + t := abs_le.mpr ⟨by linarith, by linarith⟩
      unfold A
      linarith [slope hx (sub_pos.mpr htY) hs]
    · have e : |y + t - x| ≤ y - x + t := abs_le.mpr ⟨by linarith, by linarith⟩
      unfold A
      linarith [slope hx (show 0 < y + t by linarith) hs]
  have ub : s * (checkM (y + h) - checkM (y - h)) ≤ 2 * ε * y := by
    apply (signed_le hs _).trans
    apply (abs_sub _ _).trans
    linarith [H (y - h) hl, H (y + h) (by linarith)]
  have hny := hh.trans hy
  have eq := lb.trans ub
  rw [div_mul_eq_mul_div, div_le_iff₀ hny] at eq
  linarith only [eq, heq, mul_lt_mul_of_pos_left hA hh]

private theorem flat {x₀ x : ℝ} (hx : 0 < x) (hx₀ : x₀ ≤ x)
    (H : ∀ t : ℝ, x₀ ≤ t → |checkM t| ≤ 0 * t) : M x = 0 := by
  obtain ⟨b, hxb, hb⟩ := exists_between (Nat.lt_floor_add_one x)
  have hf : ⌊b⌋₊ = ⌊x⌋₊ := Nat.floor_eq_iff (hx.trans hxb).le |>.mpr
    ⟨(Nat.floor_le hx.le).trans hxb.le, hb⟩
  have hm : M b = M x := by simp only [M, hf]
  have hl : logSum b = logSum x := by simp only [logSum, hf]
  have ez (t : ℝ) (ht : x₀ ≤ t) : checkM t = 0 := by
    exact abs_nonpos_iff.mp (by simpa using H t ht)
  have h₁ := ez b (hx₀.trans hxb.le)
  have h₂ := ez x hx₀
  rw [expand (hx.trans hxb), hm, hl] at h₁
  rw [expand hx] at h₂
  have e : (Real.log b - Real.log x) * M x = 0 := by linarith
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (Real.log_lt_log hx hxb).ne')

end MobiusTransfer

open MobiusTransfer

theorem OMA.solution : type_of% @OMA.S_mo_482623_c2.main := by
  intro ε x₀ he H x hx hx₀
  let r := min (1 / 3 : ℝ) (Real.sqrt (8 * ε / 3))
  let y := max x (x₀ / (1 - r))
  change |M x| ≤ min (x / 4 + 1) (Real.sqrt (3 * ε / 2) * y + 3 / 4 * (y - x) + 2)
  have hc := cap hx.le
  refine le_min hc ?_
  have hxy : x ≤ y := le_max_left _ _
  have hy := hx.trans_le hxy
  rcases he.eq_or_lt with h | he
  · subst ε
    rw [flat hx hx₀ H, abs_zero]
    have : 0 ≤ y - x := sub_nonneg.mpr hxy
    positivity
  have hroot : Real.sqrt (3 * ε / 2) = 3 / 4 * Real.sqrt (8 * ε / 3) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3 / 4 by norm_num),
      ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    ring
  have hmain : 3 / 4 * (r * y + (y - x)) + 2 ≤
      Real.sqrt (3 * ε / 2) * y + 3 / 4 * (y - x) + 2 := by
    rw [hroot]
    linarith [mul_le_mul_of_nonneg_right
      (show r ≤ Real.sqrt (8 * ε / 3) from min_le_right _ _) hy.le]
  refine le_trans ?_ hmain
  by_cases hr : (1 : ℝ) / 3 ≤ Real.sqrt (8 * ε / 3)
  · rw [show r = 1 / 3 from min_eq_left hr]
    linarith
  have hr' : r = Real.sqrt (8 * ε / 3) := min_eq_right (le_of_not_ge hr)
  have hr0 : 0 < r := by rw [hr']; positivity
  have hr1 : r < 1 := by linarith [show r ≤ 1 / 3 from min_le_left _ _]
  have hv : r * y < y := mul_lt_of_lt_one_left hy hr1
  have hl : x₀ ≤ y - r * y := by
    have hdiv : x₀ / (1 - r) ≤ y := le_max_right _ _
    linarith [(div_le_iff₀ (sub_pos.mpr hr1)).mp hdiv]
  have heq : (r * y)^2 = 8 * ε / 3 * y^2 := by
    rw [mul_pow, hr', Real.sq_sqrt (by positivity)]
  have T := fun {s : ℝ} (hs : |s| = 1) =>
    transfer H hx hxy (mul_pos hr0 hy) hv hl heq hs
  exact abs_le.mpr ⟨by linarith [T (s := -1) (by simp)], by simpa using T (s := 1) (by simp)⟩
