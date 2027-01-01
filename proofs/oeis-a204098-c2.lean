import OMAStatements.S_oeis_a204098_c2

open WeierstrassCurve.Affine
open OMA.S_oeis_a204098_c2

/-!
先从三角形得到曲线上的点。对纵坐标非零的点，倍点横坐标为
((x²-1)/(2y))²。用 2 进范数证明非零平方横坐标给出无限阶点。
反向从无限阶点取一次倍点，便可通过正横坐标恢复三角形。
-/

namespace A204098

private lemma two_norm : padicNorm 2 2 = 1/2 := by
  simpa using (padicNorm.padicNorm_p (p := 2) (by decide))

private lemma nsq (q : ℚ) : padicNorm 2 (q^2) = (padicNorm 2 q)^2 := by
  rw [sq, padicNorm.mul, sq]

private lemma gap {q : ℚ} (h : padicNorm 2 q < 1) : padicNorm 2 q ≤ 1/2 := by
  by_cases hq : q = 0
  · rw [hq, padicNorm.zero]; norm_num
  obtain ⟨z,hz⟩ := padicNorm.values_discrete (p := 2) hq
  push_cast at hz
  rw [hz] at h ⊢
  have e : -z < 0 := by
    by_contra! he
    have := zpow_le_zpow_right₀ (by norm_num : (1:ℚ) ≤ 2) he
    rw [zpow_zero] at this
    exact h.not_ge this
  exact (zpow_le_zpow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show -z ≤ -1 by omega)).trans (by norm_num)

private lemma odd_sq (k : ℤ) (hk : ¬2 ∣ k) : 8 ∣ k^2-1 := by
  have h : k = 4*(k/4)+1 ∨ k = 4*(k/4)+3 := by omega
  rcases h with h|h
  · refine ⟨2*(k/4)^2+k/4, ?_⟩
    linear_combination (k + 4*(k/4)+1)*h
  · refine ⟨2*(k/4)^2+3*(k/4)+1, ?_⟩
    linear_combination (k + 4*(k/4)+3)*h

/-- 2 进单位的平方模 8 为 1。 -/
private lemma unit_sq {q : ℚ} (hq : padicNorm 2 q = 1) : padicNorm 2 (q^2-1) ≤ 1/8 := by
  have hd : padicNorm 2 q.den ≠ 0 := padicNorm.nonzero (by exact_mod_cast q.den_ne_zero)
  have he : padicNorm 2 q.num = padicNorm 2 q.den := by
    rw [← Rat.num_div_den q, padicNorm.div, div_eq_iff hd, one_mul] at hq
    exact hq
  have hu : padicNorm 2 q.den = 1 := by
    by_contra h
    have h₁ : 2 ∣ q.den := by
      by_contra hh
      exact h ((padicNorm.nat_eq_one_iff _).mpr hh)
    have h₂ : (2:ℤ) ∣ q.num := by
      by_contra hh
      exact h (he.symm.trans ((padicNorm.int_eq_one_iff _).mpr (by norm_cast)))
    have h₃ : 2 ∣ q.num.natAbs := Int.natAbs_dvd_natAbs.mpr h₂
    have hf := Nat.dvd_gcd h₃ h₁
    rw [q.reduced.gcd_eq_one] at hf
    omega
  have ha : ¬ (2:ℤ) ∣ q.num := by
    simpa using (padicNorm.int_eq_one_iff _).mp (he.trans hu)
  have hb : ¬ (2:ℤ) ∣ (q.den : ℤ) := by
    exact_mod_cast (padicNorm.nat_eq_one_iff _).mp hu
  have hdiv : (8 : ℤ) ∣ q.num^2 - (q.den:ℤ)^2 := by
    simpa using dvd_sub (odd_sq _ ha) (odd_sq _ hb)
  have hh := (padicNorm.dvd_iff_norm_le (p := 2) (n := 3)
    (z := q.num^2 - (q.den:ℤ)^2)).mp (by norm_num; exact hdiv)
  have hden : (q.den:ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [← Rat.num_div_den q, div_pow, div_sub_one (pow_ne_zero 2 hden),
      padicNorm.div, nsq (q.den:ℚ), hu, one_pow, div_one]
  norm_num at hh
  exact hh

private lemma unit_plus {q : ℚ} (hq : padicNorm 2 q = 1) : padicNorm 2 (q^2+1) = 1/2 := by
  have h := unit_sq hq
  rw [show q^2+1 = (q^2-1)+2 by ring,
      padicNorm.add_eq_max_of_ne (by rw [two_norm]; linarith),
      two_norm, max_eq_right (by linarith)]

/-- 两个平方相加，若第一项的底数范数为 1/2，和的范数至少为 1/8。 -/
private lemma sum_bound {a b : ℚ} (ha : padicNorm 2 a = 1/2) : 1/8 ≤ padicNorm 2 (a^2+b^2) := by
  by_cases he : padicNorm 2 b = padicNorm 2 a
  · have h0 : a ≠ 0 := by
      rintro rfl
      rw [padicNorm.zero] at ha
      norm_num at ha
    have hu : padicNorm 2 (b/a) = 1 := by rw [padicNorm.div, he, ha]; norm_num
    rw [show a^2+b^2 = a^2*((b/a)^2+1) by field_simp; ring,
        padicNorm.mul, nsq, ha, unit_plus hu]
    norm_num
  · have hne : padicNorm 2 (a^2) ≠ padicNorm 2 (b^2) := by
      rw [nsq, nsq]
      exact fun h => he (by nlinarith [padicNorm.nonneg (p := 2) b])
    rw [padicNorm.add_eq_max_of_ne hne, nsq, ha]
    exact le_max_of_le_left (by norm_num)

/-- 令 a = |x|₂。横坐标是非零有理平方时，若 a < 1 则 a ≤ 1/4。
倍点使 a = 1 的点进入 a < 1/4 的区域，使 a < 1/4 的点进入 a > 1
的区域，并在 a > 1 时严格增大 a。边界 a = 1/4 的下一步满足 a ≥ 1。 -/
private def score (a : ℚ) : ℚ :=
  if 1 < a then 3+a else if a < 1/4 then 3 else if a = 1 then 2 else 1

private lemma score_small {a b : ℚ} (ha : a < 1) (hb : 1 ≤ b)
    (hc : a < 1/4 → 1 < b) : score a < score b := by
  unfold score
  split_ifs <;> grind

private lemma score_unit {b : ℚ} (hb : b < 1/4) : score 1 < score b := by
  unfold score
  split_ifs <;> linarith

private lemma score_large {a b : ℚ} (ha : 1 < a) (hb : a < b) : score a < score b := by
  simp only [score, if_pos ha, if_pos (ha.trans hb)]
  linarith

private lemma norm_sub_one {x : ℚ} (hx : padicNorm 2 x ≠ 1) : padicNorm 2 (x-1) = max (padicNorm 2 x) 1 := by
  rw [sub_eq_add_neg, padicNorm.add_eq_max_of_ne
    (by rw [padicNorm.neg, padicNorm.one]; exact hx), padicNorm.neg, padicNorm.one]

private def dblRoot (x y : ℚ) := (x^2-1)/(2*y)

private def OnCurve (n : ℕ) (x y : ℚ) :=
  y^2 = x*(x+1)^2 + ((n:ℚ)^2*x/2)^2

private lemma denom_bound {n : ℕ} {x y : ℚ} (h : OnCurve n x y) :
    padicNorm 2 ((2*y)^2) ≤ max (padicNorm 2 x * (max (padicNorm 2 x) 1)^2 / 4) ((padicNorm 2 x)^2) := by
  have hn : padicNorm 2 (n:ℚ) ≤ 1 := padicNorm.of_nat n
  have hn0 : 0 ≤ padicNorm 2 (n:ℚ) := padicNorm.nonneg _
  have hx0 : 0 ≤ padicNorm 2 x := padicNorm.nonneg _
  have hu : padicNorm 2 (x+1) ≤ max (padicNorm 2 x) 1 := by
    simpa only [padicNorm.one] using
      (padicNorm.nonarchimedean (p := 2) (q := x) (r := 1))
  unfold OnCurve at h
  rw [mul_pow, h, mul_add, show (2:ℚ)^2 * ((n:ℚ)^2*x/2)^2 = ((n:ℚ)^2*x)^2 by ring]
  refine padicNorm.nonarchimedean.trans (max_le_max ?_ ?_)
  · rw [padicNorm.mul, nsq, two_norm, padicNorm.mul, nsq]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (padicNorm.nonneg _) hu 2) hx0
    linarith
  · rw [nsq, padicNorm.mul, nsq]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left hx0 (by nlinarith)) 2

set_option maxHeartbeats 800000 in
/-- 在非零平方横坐标上，倍点使 score 严格增加。 -/
private lemma growth {n : ℕ} {r y : ℚ} (h : OnCurve n (r^2) y) (hy : y ≠ 0) :
    score (padicNorm 2 (r^2)) < score (padicNorm 2 ((dblRoot (r^2) y)^2)) := by
  have hd : 0 < padicNorm 2 ((2*y)^2) :=
    lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero (by positivity)).symm
  have hb := denom_bound h
  have hx := padicNorm.nonneg (p := 2) (r^2)
  rw [dblRoot, div_pow, padicNorm.div, nsq (_ - 1)]
  rcases lt_trichotomy (padicNorm 2 (r^2)) 1 with ha|ha|ha
  · have hg : padicNorm 2 (r^2) ≤ 1/4 := by
      rw [nsq] at ha ⊢
      have ht : padicNorm 2 r < 1 := by nlinarith
      nlinarith [gap ht, padicNorm.nonneg (p := 2) r]
    rw [max_eq_right ha.le] at hb
    have hle : padicNorm 2 ((2*y)^2) ≤ padicNorm 2 (r^2)/4 :=
      hb.trans (max_le (by linarith) (by nlinarith))
    have hs : padicNorm 2 ((r^2)^2) < 1 := by rw [nsq]; nlinarith
    rw [norm_sub_one hs.ne, max_eq_right hs.le, one_pow]
    apply score_small ha
    · rw [le_div_iff₀ hd]; linarith
    · intro _
      rw [lt_div_iff₀ hd]; linarith
  · have hr : padicNorm 2 r = 1 := by
      rw [nsq] at ha
      nlinarith [padicNorm.nonneg (p := 2) r]
    have he : padicNorm 2 (r*(r^2+1)) = 1/2 := by rw [padicNorm.mul, hr, unit_plus hr, one_mul]
    have hl : 1/8 ≤ padicNorm 2 (y^2) := by
      rw [show y^2 = (r*(r^2+1))^2 + ((n:ℚ)^2*r^2/2)^2 by
        rw [mul_pow]; exact h]
      exact sum_bound he
    have hs : padicNorm 2 ((r^2)^2-1) ≤ 1/16 := by
      rw [show (r^2)^2-1 = (r^2-1)*(r^2+1) by ring, padicNorm.mul, unit_plus hr]
      linarith [unit_sq hr]
    rw [ha]
    apply score_unit
    rw [div_lt_iff₀ hd, mul_pow, padicNorm.mul, nsq, two_norm]
    nlinarith [padicNorm.nonneg (p := 2) ((r^2)^2-1)]
  · have hs : 1 < padicNorm 2 ((r^2)^2) := by rw [nsq]; nlinarith
    rw [norm_sub_one hs.ne', max_eq_left hs.le, nsq (r^2)]
    rw [max_eq_left ha.le] at hb
    have hc : padicNorm 2 ((2*y)^2) < (padicNorm 2 (r^2))^3 := by
      refine lt_of_le_of_lt hb (max_lt ?_ ?_)
      · linarith [pow_pos (lt_trans zero_lt_one ha) 3]
      · nlinarith [mul_pos (sq_pos_of_pos (lt_trans zero_lt_one ha)) (sub_pos.mpr ha)]
    apply score_large ha
    rw [lt_div_iff₀ hd]
    linarith [mul_lt_mul_of_pos_left hc (lt_trans zero_lt_one ha)]

set_option maxHeartbeats 800000 in
/-- n⁴ + 16 在正整数 n 上不是有理平方。 -/
private lemma not_square {n : ℕ} (hn : 0 < n) (w : ℚ) (hw : w^2 = (n:ℚ)^4+16) : False := by
  have hs : IsSquare ((↑(n^4+16 : ℕ)) : ℚ) := by
    refine ⟨w, ?_⟩
    push_cast
    rw [← hw, sq]
  obtain ⟨k,hk⟩ := Rat.isSquare_natCast_iff.mp hs
  by_cases h : n ≤ 2
  · interval_cases n
    · by_cases h₁ : k ≤ 4 <;> norm_num at hk <;> nlinarith
    · by_cases h₁ : k ≤ 5 <;> norm_num at hk <;> nlinarith
  · have h₁ : 9 ≤ n^2 := by nlinarith
    by_cases h₂ : k ≤ n^2
    · nlinarith [Nat.mul_le_mul h₂ h₂]
    · have h₃ : n^2+1 ≤ k := by omega
      nlinarith [Nat.mul_le_mul h₃ h₃]

private lemma eq_curve {n : ℕ} {x y : ℚ} : (curve n).Equation x y ↔ OnCurve n x y := by
  rw [equation_iff, OnCurve]
  simp only [curve, zero_mul, one_mul, add_zero]
  ring_nf

private lemma regular {n : ℕ} {x y : ℚ} (h : OnCurve n x y) (hy : y ≠ 0) :
    (curve n).Nonsingular x y := by
  rw [nonsingular_iff]
  refine ⟨eq_curve.mpr h, Or.inr ?_⟩
  simp only [curve, zero_mul, sub_zero]
  exact fun he => hy (by linarith)

set_option maxHeartbeats 800000 in
private lemma double {n : ℕ} {x y : ℚ} (h : (curve n).Nonsingular x y) (hy : y ≠ 0) :
    ∃ z : ℚ, ∃ hz : (curve n).Nonsingular ((dblRoot x y)^2) z,
      Point.some x y h + Point.some x y h = Point.some _ z hz := by
  have hne : y ≠ (curve n).negY x y := by
    simp only [negY, curve, zero_mul, sub_zero]
    exact fun he => hy (by linarith)
  have he : OnCurve n x y := eq_curve.mp h.1
  have hx : (curve n).addX x x ((curve n).slope x x y y) = (dblRoot x y)^2 := by
    rw [addX, slope_of_Y_ne rfl hne]
    simp only [curve, negY, dblRoot, zero_mul, add_zero, sub_zero, sub_neg_eq_add]
    rw [← two_mul]
    field_simp
    unfold OnCurve at he
    ring_nf at he ⊢
    rw [he]
    ring
  have hex : ∃ u z : ℚ, ∃ hz : (curve n).Nonsingular u z,
      Point.some x y h + Point.some x y h = Point.some u z hz ∧ u = (dblRoot x y)^2 :=
    ⟨_, _, _, Point.add_self_of_Y_ne (h₁ := h) hne, hx⟩
  obtain ⟨_,z,hz,hz',rfl⟩ := hex
  exact ⟨z,hz,hz'⟩

private def weight {n : ℕ} : (curve n).Point → ℚ
  | .zero => 0
  | .some x _ _ => score (padicNorm 2 x)

set_option maxHeartbeats 800000 in
/-- 若点的横坐标为非零平方，则它的所有倍点不可能落在有限循环群内。 -/
private lemma infinite_order {n : ℕ} (hn : 0 < n) {r y : ℚ} (hr : r ≠ 0)
    (h : (curve n).Nonsingular (r^2) y) : addOrderOf (Point.some _ _ h) = 0 := by
  let P : (curve n).Point := .some _ _ h
  change addOrderOf P = 0
  by_contra ho
  let S : Set (curve n).Point := {Q | (∃ k : ℕ, k • P = Q) ∧
    ∃ s z : ℚ, s ≠ 0 ∧ ∃ hz : (curve n).Nonsingular (s^2) z, Q = Point.some _ _ hz}
  have hf : S.Finite := by
    refine ((Finset.range (addOrderOf P)).finite_toSet.image (fun k : ℕ => k • P)).subset ?_
    intro Q hQ
    obtain ⟨k,rfl⟩ := hQ.1
    exact ⟨_, Finset.mem_range.mpr (Nat.mod_lt k (Nat.pos_of_ne_zero ho)),
      mod_addOrderOf_nsmul P k⟩
  have hne : S.Nonempty := ⟨P, ⟨1, one_smul _ _⟩, r, y, hr, h, rfl⟩
  obtain ⟨Q,⟨⟨k,hk⟩,s,z,hs,hz,rfl⟩,hm⟩ := hf.exists_maximalFor weight S hne
  have hc : OnCurve n (s^2) z := eq_curve.mp hz.1
  have hp : 0 < s^2 := sq_pos_of_ne_zero hs
  have hz0 : z ≠ 0 := by
    intro he
    unfold OnCurve at hc
    rw [he, zero_pow (by decide : 2 ≠ 0)] at hc
    exact (by positivity : 0 < s^2*(s^2+1)^2 + ((n:ℚ)^2*s^2/2)^2).ne hc
  have hd : dblRoot (s^2) z ≠ 0 := by
    refine div_ne_zero ?_ (by positivity)
    intro he
    have he' : s^2 = 1 := by nlinarith
    unfold OnCurve at hc
    rw [he'] at hc
    exact not_square hn (2*z) (by linarith)
  obtain ⟨w,hw,hew⟩ := double hz hz0
  have hmem : Point.some _ w hw ∈ S := by
    exact ⟨⟨k+k, by rw [add_smul, hk, hew]⟩, _, w, hd, hw, rfl⟩
  have hg := growth hc hz0
  exact hg.not_ge (hm hmem hg.le)

set_option maxHeartbeats 800000 in
/-- d 和 e 是两段有向投影乘以底边长，A 和 B 是相应的斜边乘以底边长。 -/
private lemma from_projections {n : ℕ} (hn : 0 < n) {A B d e : ℚ}
    (ha : 0 < A) (hb : 0 < B) (hd : A^2 = d^2+4) (he : B^2 = e^2+4)
    (hsum : d+e = (n:ℚ)^2) : ∃ P : (curve n).Point, addOrderOf P = 0 := by
  let s := (A+d)/2
  let t := (B+e)/2
  have hs : 0 < s := by unfold s; nlinarith
  have ht : 0 < t := by unfold t; nlinarith
  have h₁ : s^2-1 = d*s := by unfold s; linarith
  have h₂ : t^2-1 = e*t := by unfold t; linarith
  have hst : s ≠ t := by
    intro h
    rw [← h] at h₂
    have hde := mul_right_cancel₀ hs.ne' (h₁.symm.trans h₂)
    apply not_square hn (2*A)
    rw [show (n:ℚ)^4 = ((n:ℚ)^2)^2 by ring, ← hsum, ← hde]
    linarith
  let x := -s*t
  let y := (s-t)*(x+1)/2
  have hx : x < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hs) ht
  have hrel : (s+t)*(x+1) = (n:ℚ)^2*x := by
    rw [← hsum]
    unfold x
    linear_combination -t*h₁ - s*h₂
  have hx1 : x+1 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hrel
    exact (mul_ne_zero (by positivity : (n:ℚ)^2 ≠ 0) hx.ne) hrel.symm
  have hy : y ≠ 0 := div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hst) hx1) (by norm_num)
  have hc : OnCurve n x y := by
    unfold OnCurve y
    rw [← hrel]
    unfold x
    ring
  have hroot : dblRoot x y ≠ 0 := by
    refine div_ne_zero ?_ (by positivity)
    rw [show x^2-1 = (x-1)*(x+1) by ring]
    exact mul_ne_zero (by linarith) hx1
  obtain ⟨z,hz,_⟩ := double (regular hc hy) hy
  exact ⟨_, infinite_order hn hroot hz⟩

lemma forward {n : ℕ} (hn : 0 < n) (ht : HasTriangle n) :
    ∃ P : (curve n).Point, addOrderOf P = 0 := by
  obtain ⟨a,b,ha,hb,_,_,_,h⟩ := ht
  refine from_projections hn (A := (n:ℚ)*a) (B := (n:ℚ)*b)
    (d := (a^2+(n:ℚ)^2-b^2)/2) (e := (b^2+(n:ℚ)^2-a^2)/2)
    (by positivity) (by positivity) ?_ ?_ (by ring)
  · linear_combination h/4
  · linear_combination h/4

set_option maxHeartbeats 800000 in
private lemma triangle_of_squares {n : ℕ} (hn : 0 < n) {a b d e : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : ((n:ℚ)*a)^2 = d^2+4) (he : ((n:ℚ)*b)^2 = e^2+4)
    (hsum : d+e = (n:ℚ)^2) : HasTriangle n := by
  have hn' : 0 < (n:ℚ) := by exact_mod_cast hn
  have ha' : 0 < a := ha.lt_of_ne (by
    intro h; rw [← h, mul_zero] at hd; nlinarith [sq_nonneg d])
  have hb' : 0 < b := hb.lt_of_ne (by
    intro h; rw [← h, mul_zero] at he; nlinarith [sq_nonneg e])
  have hproj : a^2+(n:ℚ)^2-b^2 = 2*d := by
    apply mul_left_cancel₀ (show (n:ℚ)^2 ≠ 0 by positivity)
    linear_combination hd - he + (d-e-(n:ℚ)^2)*hsum
  have harea : (a+b+n)*(-a+b+n)*(a-b+n)*(a+b-n) = 16 := by
    calc
      _ = 4*((n:ℚ)*a)^2 - (a^2+(n:ℚ)^2-b^2)^2 := by ring
      _ = 16 := by rw [hproj, hd]; ring
  have hprod : 0 < ((a+b)^2-(n:ℚ)^2)*((n:ℚ)^2-(a-b)^2) := by
    linarith
  have hpos : 0 < (a+b)^2-(n:ℚ)^2 ∧ 0 < (n:ℚ)^2-(a-b)^2 := by
    rcases mul_pos_iff.mp hprod with h|h
    · exact h
    · nlinarith [mul_pos ha' hb']
  refine ⟨a,b,ha',hb',?_,?_,?_,harea⟩
  · nlinarith [hpos.1]
  · nlinarith [hpos.2]
  · nlinarith [hpos.2]

private lemma side_identity {n : ℕ} (hn : 0 < n) {s : ℚ} (hs : s ≠ 0) :
    ((n:ℚ) * (|s + 1/s| / n))^2 = (s - 1/s)^2 + 4 := by
  rw [mul_div_cancel₀ _ (by positivity : (n:ℚ) ≠ 0), sq_abs]
  field_simp
  ring

/-- 逆变换允许参数为负，长度取绝对值。 -/
private lemma from_positive_x {n : ℕ} (hn : 0 < n) {x y : ℚ}
    (hx : 0 < x) (h : OnCurve n x y) : HasTriangle n := by
  let s := ((n:ℚ)^2*x+2*y)/(2*(x+1))
  let t := ((n:ℚ)^2*x-2*y)/(2*(x+1))
  have hx1 : x+1 ≠ 0 := by positivity
  have hp : s*t = -x := by
    unfold s t
    unfold OnCurve at h
    rw [div_mul_div_comm, div_eq_iff (by positivity)]
    linear_combination -4*h
  have hsum : (s+t)*(x+1) = (n:ℚ)^2*x := by
    unfold s t
    field_simp
    ring
  have hp0 : s*t ≠ 0 := hp.symm ▸ neg_ne_zero.mpr hx.ne'
  have hs : s ≠ 0 := left_ne_zero_of_mul hp0
  have ht : t ≠ 0 := right_ne_zero_of_mul hp0
  refine triangle_of_squares hn (by positivity) (by positivity)
    (side_identity hn hs) (side_identity hn ht) ?_
  apply mul_right_cancel₀ hp0
  calc
    _ = (s+t)*(s*t-1) := by field_simp; ring
    _ = _ := by rw [hp]; linarith

private lemma ordinate_ne {n : ℕ} {x y : ℚ} {h : (curve n).Nonsingular x y}
    (hp : Point.some _ _ h + Point.some _ _ h ≠ 0) : y ≠ 0 := by
  intro hy
  apply hp
  apply Point.add_self_of_Y_eq
  simp [negY, curve, hy]

lemma backward {n : ℕ} (hn : 0 < n) (ht : ∃ P : (curve n).Point, addOrderOf P = 0) :
    HasTriangle n := by
  obtain ⟨P,hP⟩ := ht
  have ho := addOrderOf_eq_zero_iff'.mp hP
  have h₂ : P+P ≠ 0 := by rw [← two_nsmul]; exact ho 2 (by decide)
  have h₄ : (P+P)+(P+P) ≠ 0 := by
    rw [← two_nsmul, ← two_nsmul, ← mul_smul]
    exact ho (2*2) (by decide)
  cases P with
  | zero => exact (h₂ (zero_add _)).elim
  | some x y h =>
    obtain ⟨z,hz,he⟩ := double h (ordinate_ne h₂)
    rw [he] at h₄
    have hne := ordinate_ne h₄
    have hc := eq_curve.mp hz.1
    refine from_positive_x hn ?_ hc
    apply sq_pos_of_ne_zero
    intro hd
    unfold OnCurve at hc
    rw [hd] at hc
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, zero_div, add_zero] at hc
    exact hne (sq_eq_zero_iff.mp hc)

end A204098

theorem OMA.solution : type_of% @OMA.S_oeis_a204098_c2.main := by
  intro n hn
  exact ⟨A204098.forward hn, A204098.backward hn⟩
