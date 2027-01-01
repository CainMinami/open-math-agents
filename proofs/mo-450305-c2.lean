import OMAStatements.S_mo_450305_c2
open Real Set OMA.S_mo_450305_c2

namespace CosMaximum

private lemma liftCos (n : ℕ) {x y : ℝ} (h : cos x = cos y) :
    cos (n * x) = cos (n * y) := by
  have e := congrArg (fun z => (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval z) h
  simpa only [Polynomial.Chebyshev.T_real_cos, Int.cast_natCast] using e

/- 用 arccos (cos θ) 将任意相位折回 [0,π]，再按公因数缩放。 -/
private lemma value {a b d : ℕ} (hd : 0 < d) {C : ℝ}
    (upper : ∀ θ : ℝ, |cos (a * θ) - cos (b * θ)| ≤ C)
    (attain : ∃ θ : ℝ, |cos (a * θ) - cos (b * θ)| = C) :
    M (a*d) (b*d) = C := by
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨θ,hθ⟩ := attain
    let z := arccos (cos θ)
    have hz : cos z = cos θ := cos_arccos (neg_one_le_cos _) (cos_le_one _)
    have dp : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have pos : 0 < 2 * (d : ℝ) * π := by positivity
    refine ⟨z / (2 * d * π), ⟨div_nonneg (arccos_nonneg _) pos.le,
      (div_le_iff₀ pos).mpr ?_⟩, ?_⟩
    · unfold z
      nlinarith [arccos_le_pi (cos θ), pi_pos]
    · have eqn (n : ℕ) : 2 * (↑(n*d) : ℝ) * π * (z / (2 * d * π)) = n * z := by
        push_cast
        field_simp
      change |cos _ - cos _| = C
      rw [eqn, eqn, liftCos a hz, liftCos b hz, hθ]
  · rintro _ ⟨x,_,rfl⟩
    have eqn (n : ℕ) : 2 * (↑(n*d) : ℝ) * π * x = n * (2 * d * π * x) := by
      push_cast
      ring
    change |cos _ - cos _| ≤ C
    rw [eqn, eqn]
    exact upper _

private lemma tangent {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π/2)
    (hy : 0 ≤ y) (hy' : y ≤ π/2) :
    cos y ≤ cos x - sin x * (y-x) := by
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope cos (fun z => -sin z) h
      continuous_cos.continuousOn (fun z _ => hasDerivAt_cos z)
    have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(π/2) ≤ x)
      (hc.2.le.trans hy') hc.1.le
    linarith [(eq_div_iff (sub_ne_zero.mpr h.ne')).mp e,
      mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h.le)]
  · simp [h]
  · obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope cos (fun z => -sin z) h
      continuous_cos.continuousOn (fun z _ => hasDerivAt_cos z)
    have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith [hc.1] : -(π/2) ≤ c)
      hx' hc.2.le
    linarith [(eq_div_iff (sub_ne_zero.mpr h.ne')).mp e,
      mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h.le)]

private lemma uniqueRoot {a b : ℕ} (ha : 2 ≤ a) (hb : 0 < b) (hab : b ≤ a) :
    ∃! t : ℝ, root a b t := by
  have a2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have ap : (0 : ℝ) < a := by linarith
  have bp : (0 : ℝ) < b := by positivity
  have ba : (b : ℝ) ≤ a := by exact_mod_cast hab
  let F := fun t : ℝ => a * arcsin (a*t) + b * arcsin (b*t)
  have bound : π ≤ F (1/a) := by
    unfold F
    rw [mul_one_div_cancel ap.ne', arcsin_one]
    nlinarith [pi_pos, mul_nonneg bp.le (arcsin_nonneg.mpr
      (show 0 ≤ (b : ℝ) * (1/a) by positivity))]
  have mono : StrictMonoOn F (Icc 0 (1/a)) := by
    intro x hx y hy h
    have e (c : ℝ) (hc : 0 < c) (hc' : c ≤ a) :
        c * arcsin (c*x) < c * arcsin (c*y) := by
      have cy := (mul_le_mul hc' hy.2 hy.1 ap.le).trans (mul_one_div_cancel ap.ne').le
      have cx : -1 ≤ c*x := by linarith [mul_nonneg hc.le hx.1]
      have lt := mul_lt_mul_of_pos_left h hc
      exact mul_lt_mul_of_pos_left (strictMonoOn_arcsin ⟨cx,lt.le.trans cy⟩
        ⟨cx.trans lt.le,cy⟩ lt) hc
    exact add_lt_add (e a ap le_rfl) (e b bp ba)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/a by positivity)
    (show ContinuousOn F _ by unfold F; fun_prop)
    (show π ∈ Icc (F 0) (F (1/a)) from ⟨by simpa [F] using pi_pos.le, bound⟩)
  exact ⟨t, ⟨ht,he⟩, fun y hy => mono.injOn hy.1 ht (hy.2.trans he.symm)⟩

/- x,y 是两个相位到目标余弦值 1 和 -1 的角距离。
奇性给出 cos (a*x) = cos (π-b*y)，故 a*x+b*y ≥ π。
在第一象限内对两个余弦分别用切线估计，斜率恰为 -a*t 和 -b*t。
超出第一象限时，余弦之和至多为 1。 -/
private lemma upperBound {a b : ℕ} (ha : Odd a) (hb : Odd b)
    (a2 : (2 : ℝ) ≤ a) {u v t : ℝ} (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hu' : u ≤ π/2) (hv : 0 ≤ v) (hv' : v ≤ π/2)
    (su : sin u = a*t) (sv : sin v = b*t) (eq : a*u + b*v = π)
    (θ : ℝ) : |cos (a*θ) - cos (b*θ)| ≤ cos u + cos v := by
  have best (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ π/2) (hy : 0 ≤ y) (hy' : y ≤ π/2)
      (hc : π ≤ a*x + b*y) : cos x + cos y ≤ cos u + cos v := by
    have h₁ := tangent hu hu' hx hx'
    have h₂ := tangent hv hv' hy hy'
    rw [su] at h₁
    rw [sv] at h₂
    linarith [mul_le_mul_of_nonneg_right (eq.le.trans hc) ht]
  have one : 1 ≤ cos u + cos v := by
    simpa using best (π/2) 0 (by positivity) le_rfl le_rfl (by positivity)
      (by nlinarith [pi_pos])
  have aux (z : ℝ) : cos (b*z) - cos (a*z) ≤ cos u + cos v := by
    let x := arccos (cos (b*z))
    let y := arccos (cos (π - a*z))
    have ex : cos x = cos (b*z) := cos_arccos (neg_one_le_cos _) (cos_le_one _)
    have ey : cos y = cos (π - a*z) := cos_arccos (neg_one_le_cos _) (cos_le_one _)
    have e : cos (a*x) = cos (π - b*y) := by
      rw [liftCos a ex, cos_pi_sub, liftCos b ey, mul_sub, cos_nat_mul_pi_sub,
        hb.neg_one_pow, show (a:ℝ)*(b*z) = b*(a*z) by ring]
      ring
    have x0 : 0 ≤ x := arccos_nonneg _
    have y0 : 0 ≤ y := arccos_nonneg _
    have hc : π ≤ a*x + b*y := by
      by_contra! h
      exact (cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ (a:ℝ)*x)
        (sub_le_self π (by positivity : 0 ≤ (b:ℝ)*y)) (by linarith)).ne e.symm
    rw [cos_pi_sub] at ey
    by_cases hx : x ≤ π/2
    · by_cases hy : y ≤ π/2
      · linarith [best x y x0 hx y0 hy hc]
      · have yp : y ≤ π := arccos_le_pi _
        linarith [cos_nonpos_of_pi_div_two_le_of_le (le_of_not_ge hy)
          (show y ≤ π + π/2 by linarith), cos_le_one x]
    · have xp : x ≤ π := arccos_le_pi _
      linarith [cos_nonpos_of_pi_div_two_le_of_le (le_of_not_ge hx)
        (show x ≤ π + π/2 by linarith), cos_le_one y]
  have rev := aux (θ+π)
  rw [mul_add, mul_add, cos_add_nat_mul_pi, cos_add_nat_mul_pi, ha.neg_one_pow,
    hb.neg_one_pow] at rev
  exact abs_le.mpr ⟨by linarith [aux θ], by linarith⟩

/- 由 a*m+b*n=(b-1)/2 同时实现 b*θ=u+2πm 和 a*θ=π-v-2πn。 -/
private lemma attainOdd {a b : ℕ} (co : a.Coprime b) (hb : Odd b)
    {u v : ℝ} (eq : a*u + b*v = π) (h : 0 ≤ cos u + cos v) :
    ∃ θ : ℝ, |cos (a*θ) - cos (b*θ)| = cos u + cos v := by
  obtain ⟨k,hk⟩ := hb
  have bp : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  let m : ℤ := (k : ℤ) * a.gcdA b
  let n : ℤ := (k : ℤ) * a.gcdB b
  have bez : (a:ℝ)*m + (b:ℝ)*n = k := by
    have e := Nat.gcd_eq_gcd_ab a b
    rw [co.gcd_eq_one] at e
    have ez : (a:ℤ)*m + (b:ℤ)*n = k := by
      unfold m n
      push_cast at e
      linear_combination -(k:ℤ) * e
    exact_mod_cast ez
  let θ := (u + m*(2*π)) / b
  have eb : b * θ = u + m*(2*π) := mul_div_cancel₀ _ bp.ne'
  have ea : a * θ = π - v + (-n : ℤ) * (2*π) := by
    have ek : (b:ℝ) = 2*k+1 := by exact_mod_cast hk
    push_cast
    apply mul_left_cancel₀ bp.ne'
    linear_combination (a:ℝ)*eb + eq + 2*π*bez - π*ek
  refine ⟨θ, ?_⟩
  rw [ea, eb, cos_add_int_mul_two_pi, cos_add_int_mul_two_pi, cos_pi_sub,
    show -cos v - cos u = -(cos u + cos v) by ring, abs_neg, abs_of_nonneg h]

private lemma evenCase {a b d : ℕ} (hd : 0 < d) (co : a.Coprime b)
    (he : Even a ∨ Even b) : M (a*d) (b*d) = 2 := by
  apply value hd
  · intro θ
    have h₁ := abs_cos_le_one (a*θ)
    have h₂ := abs_cos_le_one (b*θ)
    exact (abs_sub _ _).trans (by linarith)
  · refine ⟨π, ?_⟩
    rw [cos_nat_mul_pi, cos_nat_mul_pi]
    rcases Nat.even_or_odd a with ea|oa <;> rcases Nat.even_or_odd b with eb|ob
    · have h := Nat.dvd_gcd (even_iff_two_dvd.mp ea) (even_iff_two_dvd.mp eb)
      rw [co.gcd_eq_one] at h
      norm_num at h
    · rw [ea.neg_one_pow, ob.neg_one_pow]
      norm_num
    · rw [oa.neg_one_pow, eb.neg_one_pow]
      norm_num
    · obtain ⟨i,hi⟩ := oa
      obtain ⟨j,hj⟩ := ob
      rcases he with ⟨l,hl⟩ | ⟨l,hl⟩ <;> omega

private lemma oddCase {a b d : ℕ} (hd : 0 < d) (co : a.Coprime b)
    (lt : b < a) (ha : Odd a) (hb : Odd b) :
    (∃! t : ℝ, root a b t) ∧
    ∀ t : ℝ, root a b t →
      M (a*d) (b*d) = √(1 - (a * t) ^ 2) + √(1 - (b * t) ^ 2) ∧ M (a*d) (b*d) < 2 := by
  have bp : 0 < b := by obtain ⟨k,hk⟩ := hb; omega
  have a2 : 2 ≤ a := by omega
  refine ⟨uniqueRoot a2 bp lt.le, ?_⟩
  rintro t ⟨⟨ht,ht'⟩,eq⟩
  have ap : (0:ℝ) < a := by positivity
  have tpos : 0 < t := by
    refine lt_of_le_of_ne ht ?_
    rintro rfl
    simp at eq
    exact pi_pos.ne eq
  have au : (a:ℝ)*t ≤ 1 :=
    (mul_le_mul_of_nonneg_left ht' ap.le).trans (mul_one_div_cancel ap.ne').le
  have bu : (b:ℝ)*t ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show (b:ℝ) ≤ a by exact_mod_cast lt.le) ht).trans au
  let u := arcsin (a*t)
  let v := arcsin (b*t)
  have up : 0 < u := arcsin_pos.mpr (by positivity)
  have vp : 0 < v := arcsin_pos.mpr (by positivity)
  have uh : u ≤ π/2 := arcsin_le_pi_div_two _
  have vh : v ≤ π/2 := arcsin_le_pi_div_two _
  have su : sin u = a*t := sin_arcsin (by linarith [mul_pos ap tpos]) au
  have sv : sin v = b*t := sin_arcsin (by linarith [show 0 < (b:ℝ)*t by positivity]) bu
  have e : M (a*d) (b*d) = cos u + cos v :=
    value hd (upperBound ha hb (by exact_mod_cast a2) ht up.le uh vp.le vh su sv eq)
      (attainOdd co hb eq (add_nonneg (cos_arcsin_nonneg _) (cos_arcsin_nonneg _)))
  rw [e]
  constructor
  · exact congrArg₂ (· + ·) (cos_arcsin _) (cos_arcsin _)
  · have hu := cos_lt_cos_of_nonneg_of_le_pi le_rfl (show u ≤ π by linarith) up
    rw [cos_zero] at hu
    linarith [cos_le_one v]

private lemma swapM (p q : ℕ) : M p q = M q p := by
  unfold M
  simp_rw [abs_sub_comm (cos (2 * (p:ℝ) * π * _))]

end CosMaximum

open CosMaximum

theorem OMA.solution : type_of% @OMA.S_mo_450305_c2.main := by
  intro p q h
  wlog hp : q ≤ p generalizing p q
  · have e := this q p h.symm (by omega)
    rw [max_comm q p, min_comm q p, Nat.gcd_comm q p, swapM q p] at e
    exact e
  dsimp only
  rw [max_eq_left hp, min_eq_right hp]
  let d := Nat.gcd p q
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have co : (p/d).Coprime (q/d) := Nat.coprime_div_gcd_div_gcd hd
  have ep : p/d*d = p := Nat.div_mul_cancel (Nat.gcd_dvd_left p q)
  have eq : q/d*d = q := Nat.div_mul_cancel (Nat.gcd_dvd_right p q)
  have lt : q/d < p/d := by
    by_contra! hh
    have := Nat.mul_le_mul_right d hh
    omega
  constructor
  · intro he
    simpa only [ep, eq] using evenCase hd co he
  · intro ha hb
    simpa only [ep, eq] using oddCase hd co lt ha hb
