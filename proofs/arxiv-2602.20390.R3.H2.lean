import OMAReductions.R_arxiv_2602_20390_R3

namespace PivotFour

lemma pairSum {y a b c z : ℝ} (hy : 0 < y)
    (ha : |a| ≤ y) (hb : |b| ≤ y) (_hc : |c| ≤ y)
    (hz : z * y = c * y - b * a) (bad : 4 < z) :
    4 < c + |a| ∧ 4 < c + |b| ∧ 4 < c + y := by
  have hp : -(b*a) ≤ |b| * |a| := by rw [← abs_mul]; exact neg_le_abs _
  have h : 4 * y < c * y - b * a := hz ▸ mul_lt_mul_of_pos_right bad hy
  have h1 := mul_le_mul_of_nonneg_right hb (abs_nonneg a)
  have h2 := mul_le_mul_of_nonneg_right ha (abs_nonneg b)
  have h3 : 4 < c + |a| := lt_of_mul_lt_mul_right (by nlinarith : 4*y < (c+|a|)*y) hy.le
  exact ⟨h3, lt_of_mul_lt_mul_right (by nlinarith : 4*y < (c+|b|)*y) hy.le, by linarith⟩


lemma unitMul {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans (by norm_num)

lemma gap {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a-b| ≤ 1-a*b := by
  obtain ⟨l,h⟩ := abs_le.mp ha
  obtain ⟨m,k⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma triangle {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    -1 ≤ a*b+b*c+c*a := by
  obtain ⟨l,h⟩ := abs_le.mp ha
  obtain ⟨m,k⟩ := abs_le.mp hb
  obtain ⟨s,t⟩ := abs_le.mp hc
  have p := mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)) (sub_nonneg.mpr t)
  have q := mul_nonneg (mul_nonneg (show 0 ≤ 1+a by linarith) (show 0 ≤ 1+b by linarith))
    (show 0 ≤ 1+c by linarith)
  linarith

lemma three {r s t u d e f g : ℝ}
    (hr : |r| ≤ 1) (hs : |s| ≤ 1) (ht : |t| ≤ 1) (hu : |u| ≤ 1)
    (hd : |d| ≤ 1) (he : |e| ≤ 1) (hf : |f| ≤ 1) (hg : |g| ≤ 1) :
    |(d-r*t)*(g-s*u)-(f-s*t)*(e-r*u)| ≤ 4 := by
  rw [show (d-r*t)*(g-s*u)-(f-s*t)*(e-r*u) =
    (d*g-e*f)+t*(e*s-r*g)+u*(r*f-d*s) by ring]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) (le_refl _)).trans ?_
  rw [abs_mul t, abs_mul u]
  have h := triangle (unitMul hr hs) (unitMul hd hf) (unitMul he hg)
  have h₁ := gap (unitMul hd hg) (unitMul he hf)
  have h₂ := gap (unitMul he hs) (unitMul hr hg)
  have h₃ := gap (unitMul hr hf) (unitMul hd hs)
  linarith only [h, h₁, h₂, h₃, mul_le_mul_of_nonneg_right ht (abs_nonneg (e*s-r*g)),
    mul_le_mul_of_nonneg_right hu (abs_nonneg (r*f-d*s))]

lemma large {x w d p q : ℝ} (hx : 0 < x)
    (hd : |d| ≤ x) (hp : |p| ≤ x) (hq : |q| ≤ x)
    (hw : w*x = d*x-p*q) (h : 2 < |w|) :
    2-x < |p| ∧ 2-x < |q| := by
  have g : 2*x < |d*x-p*q| := by
    rw [← hw, abs_mul, abs_of_pos hx]
    exact mul_lt_mul_of_pos_right h hx
  have j := g.trans_le (abs_sub _ _)
  rw [abs_mul, abs_mul, abs_of_pos hx] at j
  have k := mul_le_mul_of_nonneg_right hd hx.le
  have l := mul_le_mul_of_nonneg_right hp (abs_nonneg q)
  have m := mul_le_mul_of_nonneg_left hq (abs_nonneg p)
  constructor
  · exact lt_of_mul_lt_mul_right (by linarith : (2-x)*x < |p| * x) hx.le
  · exact lt_of_mul_lt_mul_right (by linarith : (2-x)*x < |q| * x) hx.le

lemma forced {x w d p q v : ℝ} (hx : 0 < x) (hx2 : x ≤ 2)
    (hd : |d| ≤ x) (hp : 2-x < |p|) (hq : 2-x < |q|)
    (hw : w*x = d*x-p*q) (hv : |v*x| ≤ 4) (h : 4 < |w|+|v|) :
    w*(p*q) < 0 := by
  rw [abs_mul, abs_of_pos hx] at hv
  have g := mul_lt_mul_of_pos_right h hx
  have k := mul_le_mul_of_nonneg_right hd hx.le
  have l := mul_le_mul hp.le hq.le (sub_nonneg.mpr hx2) (abs_nonneg p)
  by_contra! hn
  have eq : |w*x + p*q| = |w*x| + |p*q| := by
    rcases mul_nonneg_iff.mp hn with ⟨hw', hq'⟩ | ⟨hw', hq'⟩
    · have h' := mul_nonneg hw' hx.le
      rw [abs_of_nonneg (add_nonneg h' hq'), abs_of_nonneg h', abs_of_nonneg hq']
    · have h' := mul_nonpos_of_nonpos_of_nonneg hw' hx.le
      rw [abs_of_nonpos (add_nonpos h' hq'), abs_of_nonpos h', abs_of_nonpos hq', neg_add]
  rw [show w*x+p*q = d*x by linarith, abs_mul, abs_mul, abs_mul, abs_of_pos hx] at eq
  linarith

lemma finish {x y a b c z p q u v d e f g : ℝ} (hx : 0 < x) (hx2 : x ≤ 2)
    (hy : 0 < y) (ha : |a| ≤ y) (hb : |b| ≤ y) (hc : |c| ≤ y)
    (hp : |p| ≤ x) (hq : |q| ≤ x) (hu : |u| ≤ x) (hv : |v| ≤ x)
    (hd : |d| ≤ x) (he : |e| ≤ x) (hf : |f| ≤ x) (hg : |g| ≤ x)
    (ey : y*x = d*x-p*u) (ea : a*x = e*x-p*v)
    (eb : b*x = f*x-q*u) (ec : c*x = g*x-q*v)
    (my : |y*x| ≤ 4) (mc : |c*x| ≤ 4)
    (hz : z*y = c*y-b*a) : z ≤ 4 := by
  by_contra! bad
  obtain ⟨s,t,r⟩ := pairSum hy ha hb hc hz bad
  have cy := (le_abs_self c).trans hc
  have ly : 2 < |y| := by rw [abs_of_pos hy]; linarith
  obtain ⟨lp,lu⟩ := large hx hd hp hu ey ly
  have h1 : 1 < x := by linarith
  have y4 : y ≤ 4 := by
    rw [abs_mul, abs_of_pos hx, abs_of_pos hy] at my
    nlinarith
  have cp : 0 < c := by linarith
  have ⟨lq,lv⟩ : 2-x < |q| ∧ 2-x < |v| := by
    by_cases h : 2 < |c|
    · exact large hx hg hq hv ec h
    · have h' := le_abs_self c
      exact ⟨(large hx hf hq hu eb (by linarith)).1,
        (large hx he hp hv ea (by linarith)).2⟩
  have sy := forced hx hx2 hd lp lu ey mc (by rw [abs_of_pos hy, abs_of_pos cp]; linarith)
  have sc := forced hx hx2 hg lq lv ec my (by rw [abs_of_pos cp, abs_of_pos hy]; linarith)
  have sa := forced hx hx2 he lp lv ea mc (by rw [abs_of_pos cp]; linarith)
  have sb := forced hx hx2 hf lq lu eb mc (by rw [abs_of_pos cp]; linarith)
  have hpu := neg_of_mul_neg_right sy hy.le
  have hqv := neg_of_mul_neg_right sc cp.le
  have hab : 0 < b*a := by
    apply pos_of_mul_pos_left _ (mul_pos_of_neg_of_neg hpu hqv).le
    convert mul_pos_of_neg_of_neg sb sa using 1
    ring
  have hz' := mul_lt_mul_of_pos_right bad hy
  have cl := mul_le_mul_of_nonneg_right (cy.trans y4) hy.le
  linarith only [hz,hz',cl,hab]

end PivotFour

open PivotFour

theorem OMA.solution : OMA.R_arxiv_2602_20390_R3.H2 := by
  intro B h0 dom step
  have bound (k i j : Fin 5) (hk : k.val < 3) (hi : k ≤ i) (hj : k ≤ j)
      (hi' : i.val < 4) (hj' : j.val < 4) : |B k i j| ≤ B k k k :=
    abs_le.mpr ((dom k hk).2 i j hi hj hi' hj')
  have one (i j : Fin 5) (hi : i.val < 4) (hj : j.val < 4) : |B 0 i j| ≤ 1 := by
    rw [← h0]
    exact bound 0 i j (by decide) (Fin.zero_le _) (Fin.zero_le _) hi hj
  have first (i j : Fin 5) (hi : 1 ≤ i) (hj : 1 ≤ j)
      (hi' : i.val < 4) (hj' : j.val < 4) :
      B 1 i j = B 0 i j - B 0 i 0 * B 0 0 j := by
    simpa only [h0,mul_one] using step 0 1 rfl (by decide) i j hi hj hi' hj'
  have second := step 1 2 rfl (by decide)
  have x2 : B 1 1 1 ≤ 2 := by
    rw [first 1 1 le_rfl le_rfl (by decide) (by decide)]
    have h := abs_le.mp (unitMul (one 1 0 (by decide) (by decide)) (one 0 1 (by decide) (by decide)))
    have j := abs_le.mp (one 1 1 (by decide) (by decide))
    linarith
  have minor (i : Fin 5) (hi : 2 ≤ i) (hi' : i.val < 4) :
      |B 2 i i * B 1 1 1| ≤ 4 := by
    have hl := le_trans (show (1 : Fin 5) ≤ 2 by decide) hi
    rw [second i i hi hi hi' hi', mul_comm (B 1 i i),
      first 1 1 le_rfl le_rfl (by decide) (by decide), first i i hl hl hi' hi',
      first 1 i le_rfl hl (by decide) hi', first i 1 hl le_rfl hi' (by decide)]
    exact three (one 1 0 (by decide) (by decide)) (one i 0 hi' (by decide))
      (one 0 1 (by decide) (by decide)) (one 0 i (by decide) hi')
      (one 1 1 (by decide) (by decide)) (one 1 i (by decide) hi')
      (one i 1 hi' (by decide)) (one i i hi' hi')
  exact finish (dom 1 (by decide)).1 x2 (dom 2 (by decide)).1
    (bound 2 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    (bound 2 3 2 (by decide) (by decide) (by decide) (by decide) (by decide))
    (bound 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    (bound 1 2 1 (by decide) (by decide) (by decide) (by decide) (by decide))
    (bound 1 3 1 (by decide) (by decide) (by decide) (by decide) (by decide))
    (bound 1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide))
    (bound 1 1 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    (bound 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide))
    (bound 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    (bound 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide))
    (bound 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    (second 2 2 (by decide) (by decide) (by decide) (by decide))
    (second 2 3 (by decide) (by decide) (by decide) (by decide))
    (second 3 2 (by decide) (by decide) (by decide) (by decide))
    (second 3 3 (by decide) (by decide) (by decide) (by decide))
    (minor 2 le_rfl (by decide)) (minor 3 (by decide) (by decide))
    (step 2 3 rfl (by decide) 3 3 le_rfl le_rfl (by decide) (by decide))
