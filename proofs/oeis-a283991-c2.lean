import OMAStatements.S_oeis_a283991_c2

open Polynomial OMA.S_oeis_a283991_c2
open scoped ComplexConjugate

/-!
素数指标的不可约性见 David Altizio, Zeros of Stern polynomials in the
complex plane (arXiv:2511.03847), Corollary 1。这里给出另一种证明。

若整数因子 g 非常数且 |g(2)| = 1，则 |g(1)| ≥ 1 迫使某根 z 满足
‖2-z‖² ≤ ‖1-z‖。因此只需在倒数坐标 w = 1/z 的小圆盘
‖w - 1/2‖² ≤ 1/12 上证明无根。对相邻两项使用一个随 w 变化的
Hermitian 二次型。下列多项式证书检验两种递推对应的行列式。
-/

namespace SternProof

private theorem concave_pos (a b c t u : ℝ) (ha : 0 < a) (hc : c ≤ 0)
    (ht : 0 ≤ t) (hu : t ≤ u) (hend : 0 < a + b * u + c * u^2) :
    0 < a + b * t + c * t^2 := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simpa using ha
  have hp := mul_pos h hend
  have hq := mul_nonneg (sub_nonneg.mpr hu) ha.le
  have hr := mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr hc) ht)
    (ht.trans hu)) (sub_nonneg.mpr hu)
  apply pos_of_mul_pos_right _ (ht.trans hu)
  linarith only [hp, hq, hr]

/- 以 y² 为变量，各式为凹二次式。端点处将 x 的多项式写成
区间两端距离的非负幂乘积之和（Bernstein 基）。 -/

private theorem initialCert (x y : ℝ) (hd : x^2 + y^2 ≤ 1/12)
    (hl : 0 < 29 + 100 * x) (hr : 0 < 29 - 100 * x) :
    0 < (-9 * x^4/100 + 3 * x^3/100 - x^2/16 + 59 * x/200 + 7/50) + (-9 * x^2/20 - 39 * x/50 + 23/100) * y^2 +
      (-9/25) * (y^2)^2 := by
  refine concave_pos _ _ _ _ (1/12 - x^2) ?_ ?_ (sq_nonneg y) (by linarith) ?_
  · rw [show -9 * x^4/100 + 3 * x^3/100 - x^2/16 + 59 * x/200 + 7/50 =
        2203888671/113164960000000000 * (29 + 100 * x)^4 +
        1830457179/28291240000000000 * (29 - 100 * x)^1 * (29 + 100 * x)^3 +
        4233465913/56582480000000000 * (29 - 100 * x)^2 * (29 + 100 * x)^2 +
        982273879/28291240000000000 * (29 - 100 * x)^3 * (29 + 100 * x)^1 +
        478255271/113164960000000000 * (29 - 100 * x)^4 by ring]
    positivity
  · linarith
  · rw [show (-9 * x^4/100 + 3 * x^3/100 - x^2/16 + 59 * x/200 + 7/50) + (-9 * x^2/20 - 39 * x/50 + 23/100) * (1/12 - x^2) +
        (-9/25) * (1/12 - x^2)^2 =
        81 * x^3/100 - 27 * x^2/100 + 23 * x/100 + 47/300 by ring]
    rw [show 81 * x^3/100 - 27 * x^2/100 + 23 * x/100 + 47/300 =
        66124427/58533600000000 * (29 + 100 * x)^3 +
        50014173/19511200000000 * (29 - 100 * x)^1 * (29 + 100 * x)^2 +
        48527227/19511200000000 * (29 - 100 * x)^2 * (29 + 100 * x)^1 +
        14251373/58533600000000 * (29 - 100 * x)^3 by ring]
    positivity

private theorem leftCert (x y : ℝ) (hd : x^2 + y^2 ≤ 1/12)
    (hl : 0 < 29 + 100 * x) (hr : 0 < 29 - 100 * x) :
    0 < (-4851 * x^5/100000 + 68061 * x^4/500000 + 793 * x^3/100000 - 35687 * x^2/500000 - 63 * x/50000 + 243/31250) + (-5247 * x^3/25000 - 7233 * x^2/125000 + 883 * x/25000 - 10757/125000) * y^2 +
      (-198 * x/3125 - 522/15625) * (y^2)^2 := by
  refine concave_pos _ _ _ _ (1/12 - x^2) ?_ ?_ (sq_nonneg y) (by linarith) ?_
  · rw [show -4851 * x^5/100000 + 68061 * x^4/500000 + 793 * x^3/100000 - 35687 * x^2/500000 - 63 * x/50000 + 243/31250 =
        2464716829021/656356768000000000000000 * (29 + 100 * x)^5 +
        5839408924107/131271353600000000000000 * (29 - 100 * x)^1 * (29 + 100 * x)^4 +
        1791560630153/13127135360000000000000 * (29 - 100 * x)^2 * (29 + 100 * x)^3 +
        9380324226363/65635676800000000000000 * (29 - 100 * x)^3 * (29 + 100 * x)^2 +
        6156251664509/131271353600000000000000 * (29 - 100 * x)^4 * (29 + 100 * x)^1 +
        3007706456619/656356768000000000000000 * (29 - 100 * x)^5 by ring]
    positivity
  · linarith
  · rw [show (-4851 * x^5/100000 + 68061 * x^4/500000 + 793 * x^3/100000 - 35687 * x^2/500000 - 63 * x/50000 + 243/31250) + (-5247 * x^3/25000 - 7233 * x^2/125000 + 883 * x/25000 - 10757/125000) * (1/12 - x^2) +
        (-198 * x/3125 - 522/15625) * (1/12 - x^2)^2 =
        9801 * x^5/100000 + 80289 * x^4/500000 - 429 * x^3/12500 + 3857 * x^2/250000 + 373 * x/300000 + 559/1500000 by ring]
    rcases le_total x 0 with hx | hx
    · have hn := neg_nonneg.mpr hx
      rw [show 9801 * x^5/100000 + 80289 * x^4/500000 - 429 * x^3/12500 + 3857 * x^2/250000 + 373 * x/300000 + 559/1500000 =
          559/30766723500000 * (29 + 100 * x)^5 +
          45083/6153344700000 * (-x)^1 * (29 + 100 * x)^4 +
          8954737/5127787250000 * (-x)^2 * (29 + 100 * x)^3 +
          58994827/192292021875 * (-x)^3 * (29 + 100 * x)^2 +
          1068502456627/30766723500000 * (-x)^4 * (29 + 100 * x)^1 +
          3081333192831/2051114900000 * (-x)^5 by ring]
      positivity
    · rw [show 9801 * x^5/100000 + 80289 * x^4/500000 - 429 * x^3/12500 + 3857 * x^2/250000 + 373 * x/300000 + 559/1500000 =
          7591395326587/6153344700000 * x^5 +
          332988056209/10255574500000 * (29 - 100 * x)^1 * x^4 +
          167728511/384584043750 * (29 - 100 * x)^2 * x^3 +
          48498211/15383361750000 * (29 - 100 * x)^3 * x^2 +
          22239/2051114900000 * (29 - 100 * x)^4 * x^1 +
          559/30766723500000 * (29 - 100 * x)^5 by ring]
      positivity

private theorem rightCert (x y : ℝ) (hd : x^2 + y^2 ≤ 1/12)
    (hl : 0 < 29 + 100 * x) (hr : 0 < 29 - 100 * x) :
    0 < (-16731 * x^5/100000 - 22659 * x^4/500000 + 19609 * x^3/100000 + 89833 * x^2/500000 + 3069 * x/50000 + 243/31250) + (-23067 * x^3/25000 - 212613 * x^2/125000 - 13181 * x/25000 - 3797/125000) * y^2 +
      (-3168 * x/3125 - 8352/15625) * (y^2)^2 := by
  refine concave_pos _ _ _ _ (1/12 - x^2) ?_ ?_ (sq_nonneg y) (by linarith) ?_
  · rw [show -16731 * x^5/100000 - 22659 * x^4/500000 + 19609 * x^3/100000 + 89833 * x^2/500000 + 3069 * x/50000 + 243/31250 =
        44804851972501/656356768000000000000000 * (29 + 100 * x)^5 +
        21057101714067/131271353600000000000000 * (29 - 100 * x)^1 * (29 + 100 * x)^4 +
        1390058584673/13127135360000000000000 * (29 - 100 * x)^2 * (29 + 100 * x)^3 +
        2429532595203/65635676800000000000000 * (29 - 100 * x)^3 * (29 + 100 * x)^2 +
        923493250229/131271353600000000000000 * (29 - 100 * x)^4 * (29 + 100 * x)^1 +
        325918020339/656356768000000000000000 * (29 - 100 * x)^5 by ring]
    positivity
  · linarith
  · rw [show (-16731 * x^5/100000 - 22659 * x^4/500000 + 19609 * x^3/100000 + 89833 * x^2/500000 + 3069 * x/50000 + 243/31250) + (-23067 * x^3/25000 - 212613 * x^2/125000 - 13181 * x/25000 - 3797/125000) * (1/12 - x^2) +
        (-3168 * x/3125 - 8352/15625) * (1/12 - x^2)^2 =
        -25839 * x^5/100000 + 560529 * x^4/500000 + 4077 * x^3/5000 + 39347 * x^2/250000 + 3121 * x/300000 + 2299/1500000 by ring]
    rcases le_total x 0 with hx | hx
    · have hn := neg_nonneg.mpr hx
      rw [show -25839 * x^5/100000 + 560529 * x^4/500000 + 4077 * x^3/5000 + 39347 * x^2/250000 + 3121 * x/300000 + 2299/1500000 =
          2299/30766723500000 * (29 + 100 * x)^5 +
          139391/6153344700000 * (-x)^1 * (29 + 100 * x)^4 +
          41237827/5127787250000 * (-x)^2 * (29 + 100 * x)^3 +
          255706027/307667235000 * (-x)^3 * (29 + 100 * x)^2 +
          518986214947/30766723500000 * (-x)^4 * (29 + 100 * x)^1 +
          324258011991/2051114900000 * (-x)^5 by ring]
      positivity
    · rw [show -25839 * x^5/100000 + 560529 * x^4/500000 + 4077 * x^3/5000 + 39347 * x^2/250000 + 3121 * x/300000 + 2299/1500000 =
          135215392161907/6153344700000 * x^5 +
          5357140191649/10255574500000 * (29 - 100 * x)^1 * x^4 +
          279072749/61533447000 * (29 - 100 * x)^2 * x^3 +
          304731481/15383361750000 * (29 - 100 * x)^3 * x^2 +
          106803/2051114900000 * (29 - 100 * x)^4 * x^1 +
          2299/30766723500000 * (29 - 100 * x)^5 by ring]
      positivity

noncomputable section

open Complex (normSq)

/- 当 Q c a b > 0 时，a+b 非零且 a/(a+b) 到 c 的距离小于 3/10。
相邻项递推后，除去公因子 z 并允许交换两项，新数对是
(a, w*(a+b)) 或 (b, w*(b+a))。交换对应于把圆心 c 换成 1-c。 -/
private def Q (c a b : ℂ) : ℝ :=
  9/100 * normSq (a+b) - normSq (a - c*(a+b))

private def det (k : ℝ) (l m v : ℂ) : ℝ :=
  k * (9/100 * (normSq v + normSq l - 9/100) - normSq m) -
    k^2 * (9/100) - 9/100 * normSq (l*v-m)

private def testDet (k : ℝ) (c d w : ℂ) : ℝ :=
  det k (1-c) ((1-c)*d-c*w) (d+w)

/- 配方验证二次型之差为半正定。 -/
set_option maxHeartbeats 1600000 in
private theorem square_id (k : ℝ) (l m v e s : ℂ) :
    let A := 9/100 - normSq l + k
    A * (9/100 * normSq (e + v*s) - normSq (l*e + m*s) -
      k * (9/100 * normSq s - normSq e)) =
    normSq ((A : ℂ)*e + (9/100*v - conj l*m)*s) + det k l m v * normSq s := by
  simp [det, Complex.normSq_apply]
  ring

private theorem transfer (c d w : ℂ) (k : ℝ) (hk : 0 < k)
    (hA : 0 < 9/100 - normSq (1-c) + k) (hD : 0 < testDet k c d w)
    (a b : ℂ) (hp : 0 < Q d a b) : 0 < Q c a (w*(a+b)) := by
  have hs := square_id k (1-c) ((1-c)*d-c*w) (d+w) (a-d*(a+b)) (a+b)
  dsimp only at hs
  rw [show a - d*(a+b) + (d+w)*(a+b) = a + w*(a+b) by ring,
      show (1-c)*(a-d*(a+b)) + ((1-c)*d-c*w)*(a+b) =
        a - c*(a+w*(a+b)) by ring] at hs
  have h : 0 ≤ (9/100 - normSq (1-c) + k) *
      (Q c a (w*(a+b)) - k * Q d a b) := by
    unfold Q
    rw [hs]
    exact add_nonneg (Complex.normSq_nonneg _)
      (mul_nonneg hD.le (Complex.normSq_nonneg _))
  exact (mul_pos hk hp).trans_le (sub_nonneg.mp (nonneg_of_mul_nonneg_right h hA))

private theorem disk_form (x y : ℝ) (hd : x^2 + y^2 ≤ 1/12) :
    let w : ℂ := ⟨1/2+x, y⟩
    ∃ c : ℂ, 0 < Q c 1 w ∧
      ∀ a b : ℂ, 0 < Q c a b → 0 < Q c a (w*(a+b)) ∧ 0 < Q c b (w*(b+a)) := by
  intro w
  let c : ℂ := ⟨(5-3*x)/10, -6*y/10⟩
  let k : ℝ := (58+110*x)/100
  have hl : 0 < 29 + 100*x := by nlinarith [sq_nonneg y, sq_nonneg (x+29/100)]
  have hr : 0 < 29 - 100*x := by nlinarith [sq_nonneg y, sq_nonneg (x-29/100)]
  have hk : 0 < k := by unfold k; linarith
  have hA : 0 < 9/100 - normSq (1-c) + k := by
    simp [c, k, Complex.normSq_apply]
    nlinarith [sq_nonneg x]
  refine ⟨c, ?_, ?_⟩
  · unfold Q
    convert initialCert x y hd hl hr using 1
    simp [w, c, Complex.normSq_apply]
    ring
  have hL : 0 < testDet k c c w := by
    convert leftCert x y hd hl hr using 1
    simp [testDet, det, w, c, k, Complex.normSq_apply]
    ring
  have hR : 0 < testDet k c (1-c) w := by
    convert rightCert x y hd hl hr using 1
    simp [testDet, det, w, c, k, Complex.normSq_apply]
    ring
  intro a b hp
  refine ⟨transfer c c w k hk hA hL a b hp, transfer c (1-c) w k hk hA hR b a ?_⟩
  unfold Q
  rw [add_comm b a, show b - (1-c)*(a+b) = -(a-c*(a+b)) by ring, Complex.normSq_neg]
  exact hp

private theorem B_one : B 1 = 1 := by rw [B]; simp

private theorem B_even (m : ℕ) (hm : 0 < m) : B (2*m) = X * B m := by
  rw [B, dif_neg (by omega), if_pos (by omega), show 2*m/2 = m by omega]

private theorem B_odd (m : ℕ) (hm : 0 < m) : B (2*m+1) = B m + B (m+1) := by
  rw [B, dif_neg (by omega), if_neg (by omega), show (2*m+1)/2 = m by omega]

private theorem pair_induction (P : ℕ → ℤ[X] → ℤ[X] → Prop)
    (base : P 1 1 X)
    (step : ∀ m f g, P m f g → P (2*m) (X*f) (f+g) ∧ P (2*m+1) (f+g) (X*g))
    (n : ℕ) (hn : 0 < n) : P n (B n) (B (n+1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · subst n
      rw [show 1+1 = 2*1 by rfl, B_even 1 (by decide), B_one, mul_one]
      exact base
    let m := n/2
    have hm : 0 < m := by unfold m; omega
    have hstep := step m _ _ (ih m (by unfold m; omega) hm)
    rcases show n = 2*m ∨ n = 2*m+1 by unfold m; omega with he | he
    · rw [he, B_even m hm, B_odd m hm]
      exact hstep.1
    · rw [he, show 2*m+1+1 = 2*(m+1) by omega, B_even (m+1) (by omega), B_odd m hm]
      exact hstep.2

private theorem values (n : ℕ) (hn : 0 < n) :
    0 < eval 1 (B n) ∧ eval 2 (B n) = (n : ℤ) := by
  have h := pair_induction
    (fun m f g => (0 < eval 1 f ∧ eval 2 f = (m : ℤ)) ∧
      (0 < eval 1 g ∧ eval 2 g = (m : ℤ)+1)) (by norm_num)
    (by
      rintro m f g ⟨⟨hf, ef⟩, hg, eg⟩
      simp [ef, eg, hf, hg, add_pos hf hg]
      ring_nf
      trivial) n hn
  exact h.1

private theorem scaleQ (c a b z : ℂ) (hz : z ≠ 0) (h : 0 < Q c a b) :
    0 < Q c (z*a) (z*b) := by
  unfold Q
  rw [← mul_add, show z*a-c*(z*(a+b)) = z*(a-c*(a+b)) by ring,
    Complex.normSq_mul, Complex.normSq_mul z (a-c*(a+b))]
  unfold Q at h
  linarith only [mul_pos (Complex.normSq_pos.mpr hz) h]

private def good (c a b : ℂ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ (0 < Q c a b ∨ 0 < Q c b a)

private theorem next_pair (c z a b : ℂ) (hz : z ≠ 0)
    (step : ∀ u v, 0 < Q c u v →
      0 < Q c u (z⁻¹*(u+v)) ∧ 0 < Q c v (z⁻¹*(v+u)))
    (h : good c a b) : good c (z*a) (a+b) ∧ good c (a+b) (z*b) := by
  obtain ⟨ha,hb,hq⟩ := h
  have hs : a+b ≠ 0 := by
    intro he
    rcases hq with h | h
    · simp [Q, he] at h
      exact (Complex.normSq_nonneg _).not_gt h
    · simp [Q, add_comm b a, he] at h
      exact (Complex.normSq_nonneg _).not_gt h
  have hh : 0 < Q c a (z⁻¹*(a+b)) ∧ 0 < Q c b (z⁻¹*(b+a)) := by
    rcases hq with h | h
    · exact step a b h
    · exact (step b a h).symm
  have hl := scaleQ _ _ _ z hz hh.1
  have hr := scaleQ _ _ _ z hz hh.2
  rw [mul_inv_cancel_left₀ hz] at hl
  rw [mul_inv_cancel_left₀ hz, add_comm b a] at hr
  exact ⟨⟨mul_ne_zero hz ha, hs, Or.inl hl⟩, ⟨hs, mul_ne_zero hz hb, Or.inr hr⟩⟩

private def liftC (p : ℤ[X]) : ℂ[X] := p.map (Int.castRingHom ℂ)

private theorem no_root (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : z ≠ 0)
    (hd : ((z⁻¹).re-1/2)^2 + (z⁻¹).im^2 ≤ 1/12) :
    eval z (liftC (B n)) ≠ 0 := by
  have h := disk_form _ _ hd
  dsimp only at h
  rw [show (⟨1/2+((z⁻¹).re-1/2), (z⁻¹).im⟩ : ℂ) = z⁻¹ by
    rw [show 1/2+((z⁻¹).re-1/2) = (z⁻¹).re by ring]] at h
  obtain ⟨c,hi,hstep⟩ := h
  have hbase := scaleQ _ _ _ z hz hi
  rw [mul_one, mul_inv_cancel₀ hz] at hbase
  have hp := pair_induction
    (fun _ f g => good c (eval z (liftC f)) (eval z (liftC g)))
    (by simp only [liftC, Polynomial.map_one, Polynomial.map_X, eval_one, eval_X]
        exact ⟨one_ne_zero, hz, Or.inr hbase⟩)
    (by
      intro m f g hg
      simp only [liftC, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X,
        eval_add, eval_mul, eval_X]
      exact next_pair _ _ _ _ hz hstep hg) n hn
  exact hp.1

private theorem separation (n : ℕ) (hn : 0 < n) (z : ℂ)
    (hroot : eval z (liftC (B n)) = 0) : ‖1-z‖ < ‖2-z‖^2 := by
  by_contra! h
  have hz : z ≠ 0 := by
    intro e
    subst z
    norm_num at h
  have hw : ‖1-2*z⁻¹‖^2 ≤ ‖z⁻¹‖ * ‖1-z⁻¹‖ := by
    calc
      _ = ‖2-z‖^2 * ‖z⁻¹‖^2 := by
        rw [← mul_pow, ← norm_mul, show (2-z)*z⁻¹ = -(1-2*z⁻¹) by
          rw [sub_mul, mul_inv_cancel₀ hz]; ring, norm_neg]
      _ ≤ ‖1-z‖ * ‖z⁻¹‖^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = _ := by
        rw [sq, ← mul_assoc, ← norm_mul, show (1-z)*z⁻¹ = -(1-z⁻¹) by
          rw [sub_mul, mul_inv_cancel₀ hz]; ring, norm_neg, mul_comm]
  have he : 2 * ‖1-2*z⁻¹‖^2 ≤ ‖z⁻¹‖^2 + ‖1-z⁻¹‖^2 := by
    nlinarith [sq_nonneg (‖z⁻¹‖ - ‖1-z⁻¹‖)]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.sub_im,
    Complex.one_im, Complex.mul_im] at he
  exact no_root n hn z hz (by linarith only [he]) hroot

private theorem lift_eval (g : ℤ[X]) (r : ℤ) :
    eval (r : ℂ) (liftC g) = ((eval r g : ℤ) : ℂ) := by
  exact (eval_map (p := g) (Int.castRingHom ℂ) _).trans (eval₂_at_apply _ _)

private theorem norm_product (s : Multiset ℂ) (z : ℂ) :
    ‖(s.map (fun t => z-t)).prod‖ = (s.map (fun t => ‖z-t‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private theorem norm_eval (g : ℂ[X]) (z : ℂ) :
    ‖eval z g‖ = ‖g.leadingCoeff‖ * (g.roots.map (fun t => ‖z-t‖)).prod := by
  rw [(IsAlgClosed.splits g).eval_eq_prod_roots, norm_mul, norm_product]

private theorem int_norm_ge {r : ℤ} (hr : r ≠ 0) : 1 ≤ ‖(r : ℂ)‖ := by
  rw [Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hr

/- 非常数因子的每个根都满足 separation。乘遍所有根，利用整数首项
系数的绝对值至少为 1，得到 |g(1)| < |g(2)|²，排除 g(2) 是单位。 -/
private theorem factor_unit (n : ℕ) (hn : 0 < n) (g : ℤ[X])
    (hg : g ∣ B n) (hu : IsUnit (eval 2 g)) : IsUnit g := by
  by_cases hd : g.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd] at hu ⊢
    rw [eval_C] at hu
    exact hu.map C
  have hnz : g ≠ 0 := by
    intro e
    simp [e] at hd
  obtain ⟨q,hq⟩ := hg
  have h1 : eval 1 g ≠ 0 := by
    have hp := (values n hn).1
    rw [hq, eval_mul] at hp
    exact left_ne_zero_of_mul hp.ne'
  let G := liftC g
  have inj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hdeg : G.natDegree ≠ 0 := by
    unfold G liftC
    rwa [natDegree_map_eq_of_injective inj]
  have hG : G ≠ 0 := by
    intro e
    simp [e] at hdeg
  have hroots : G.roots ≠ 0 := by
    rw [(IsAlgClosed.splits G).natDegree_eq_card_roots] at hdeg
    exact fun he => hdeg (by rw [he]; rfl)
  have hlead : 1 ≤ ‖G.leadingCoeff‖ := by
    unfold G liftC
    rw [leadingCoeff_map_of_injective inj]
    exact int_norm_ge (leadingCoeff_ne_zero.mpr hnz)
  have hOne : 1 ≤ ‖eval 1 G‖ := by
    simpa using (show 1 ≤ ‖eval ((1 : ℤ) : ℂ) G‖ by
      rw [show G = liftC g from rfl, lift_eval]
      exact int_norm_ge h1)
  have hTwo : ‖eval 2 G‖ = 1 := by
    have h := Int.isUnit_iff_abs_eq.mp hu
    have e : ‖eval ((2 : ℤ) : ℂ) (liftC g)‖ = 1 := by
      rw [lift_eval, Complex.norm_intCast]
      exact_mod_cast h
    simpa [G] using e
  have hprod := Multiset.prod_map_lt_prod_map hroots (fun z => ‖1-z‖)
    (fun z => ‖2-z‖^2)
    (by
      intro z hz
      apply norm_pos_iff.mpr
      intro he
      have hr : eval z G = 0 := (mem_roots hG).mp hz
      rw [← sub_eq_zero.mp he] at hr
      norm_num [hr] at hOne)
    (by
      intro z hz
      have hr : eval z G = 0 := (mem_roots hG).mp hz
      apply separation n hn
      rw [hq, liftC, Polynomial.map_mul, eval_mul]
      exact mul_eq_zero_of_left hr _)
  rw [Multiset.prod_map_pow] at hprod
  have hlt : ‖eval 1 G‖ < ‖eval 2 G‖^2 := by
    rw [norm_eval, norm_eval, mul_pow]
    exact (mul_lt_mul_of_pos_left hprod (by linarith : 0 < ‖G.leadingCoeff‖)).trans_le
      (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖G.leadingCoeff‖-1)])
        (sq_nonneg _))
  rw [hTwo, one_pow] at hlt
  exact (hOne.not_gt hlt).elim

theorem prime_index (p : ℕ) (hp : p.Prime) : Irreducible (B p) := by
  have h : Irreducible (eval 2 (B p)) := by
    rw [(values p hp.pos).2]
    exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).irreducible
  refine ⟨fun hu => h.not_isUnit (hu.map (evalRingHom (2 : ℤ))), ?_⟩
  intro g q he
  have e : eval 2 (B p) = eval 2 g * eval 2 q := by rw [he, eval_mul]
  rcases h.isUnit_or_isUnit e with hg | hq
  · exact Or.inl (factor_unit p hp.pos g ⟨q, he⟩ hg)
  · exact Or.inr (factor_unit p hp.pos q ⟨g, he.trans (mul_comm _ _)⟩ hq)

end

end SternProof

theorem OMA.solution : type_of% @OMA.S_oeis_a283991_c2.main := by
  intro n hn
  by_cases hp : n.Prime
  · simp [a, A010051, A305892, hp, hp.one_lt, SternProof.prime_index n hp]
  · simp [a, A010051, A305892, hp]
    split_ifs <;> first | rfl | tauto
