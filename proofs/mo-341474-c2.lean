import OMAStatements.S_mo_341474_c2

open Real
namespace OMA.S_mo_341474_c2
noncomputable section

def rot (a : ℝ) : ℂ := Complex.exp (↑a * Complex.I)

/-- 有向线段的方向角为 t，长度严格为正。 -/
def Dir (t : ℝ) (p q : ℂ) : Prop :=
  ∃ l : ℝ, 0 < l ∧ q - p = l * rot t

/-- 内角为 a,b,π-a-b 的逆时针三角形，首边方向角为 t。 -/
def Sides (a b t : ℝ) (p q r : ℂ) : Prop :=
  Dir t p q ∧ Dir (t + π - b) q r ∧ Dir (t + π + a) r p

theorem rot_add (a b : ℝ) : rot (a + b) = rot a * rot b := by
  simp [rot, add_mul, Complex.exp_add]

theorem rot_pi : rot π = -1 := Complex.exp_pi_mul_I
theorem rot_nz (a : ℝ) : rot a ≠ 0 := Complex.exp_ne_zero _
theorem rot_im (a : ℝ) : (rot a).im = sin a := by simp [rot, Complex.exp_im]
theorem rot_turn (a : ℝ) : rot (a + 2 * π) = rot a := by
  rw [show a + 2 * π = a + π + π by ring, rot_add, rot_add, rot_pi]; ring

theorem Dir.adjust {a b : ℝ} {p q : ℂ} (h : Dir a p q) (e : a = b) : Dir b p q :=
  e ▸ h

theorem Dir.turn {a : ℝ} {p q : ℂ} (h : Dir a p q) : Dir (a + 2 * π) p q := by
  unfold Dir at *
  rw [rot_turn]
  exact h

theorem Dir.back {a : ℝ} {p q : ℂ} (h : Dir a p q) : Dir (a + π) q p := by
  obtain ⟨l, hl, e⟩ := h
  refine ⟨l, hl, ?_⟩
  rw [rot_add, rot_pi, ← neg_sub q p, e]
  ring

theorem Dir.join {a : ℝ} {p q r : ℂ} (h : Dir a p q) (g : Dir a q r) :
    Dir a p r := by
  obtain ⟨l, hl, e⟩ := h
  obtain ⟨k, hk, f⟩ := g
  refine ⟨l+k, by positivity, ?_⟩
  rw [Complex.ofReal_add, add_mul, ← e, ← f]; ring

theorem cross_rev (p q : ℂ) : crossing q p = -crossing p q := by
  funext z
  simp only [crossing, Pi.neg_apply]
  rw [show (p.im - q.im) * ((p.re - q.re) * (z.im - q.im) - (p.im - q.im) * (z.re - q.re)) =
    (q.im - p.im) * ((q.re - p.re) * (z.im - p.im) - (q.im - p.im) * (z.re - p.re)) by ring]
  split <;> abel

theorem cross_line (p u z : ℂ) (t l : ℝ) (hl : 0 < l) :
    crossing (p + t * u) (p + t * u + l * u) z =
    if 0 < u.im * (u.re * (z.im-p.im) - u.im * (z.re-p.re)) then
      (if (p + t * u).im ≤ z.im then 1 else 0) -
        (if (p + t * u + l * u).im ≤ z.im then 1 else 0)
    else 0 := by
  unfold crossing
  congr 1
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
  rw [show (p.im + t * u.im + l * u.im - (p.im + t * u.im)) *
      ((p.re + t * u.re + l * u.re - (p.re + t * u.re)) * (z.im - (p.im + t * u.im)) -
       (p.im + t * u.im + l * u.im - (p.im + t * u.im)) * (z.re - (p.re + t * u.re))) =
       l^2 * (u.im * (u.re * (z.im-p.im) - u.im * (z.re-p.re))) by ring,
      mul_pos_iff_of_pos_left (sq_pos_of_pos hl)]

theorem cross_add {p q r u : ℂ} {l k : ℝ} (hl : 0 < l) (hk : 0 < k)
    (e : q - p = l * u) (f : r - q = k * u) :
    crossing p q + crossing q r = crossing p r := by
  have eq : q = p + l * u := by rw [← e]; ring
  have er : r = q + k * u := by rw [← f]; ring
  subst r q
  funext z
  have H := cross_line p u z 0 l hl
  have G := cross_line p u z 0 (l+k) (by positivity)
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_add, add_mul, ← add_assoc]
    at H G
  rw [Pi.add_apply, H, cross_line p u z l k hk, G]
  split <;> abel

def Cut (n : ℕ) (P : ℂ → ℤ) : Prop := ∃ k ∈ Counts P, k ≤ n

theorem Cut.add {m n : ℕ} {P Q : ℂ → ℤ} (hp : Cut m P) (hq : Cut n Q) :
    Cut (m+n) (P+Q) := by
  obtain ⟨i, ⟨s, hs, gs, es⟩, hi⟩ := hp
  obtain ⟨j, ⟨t, ht, gt, et⟩, hj⟩ := hq
  refine ⟨i+j, ⟨s ++ t, by simp [hs, ht], ?_, by simp [es, et]⟩, Nat.add_le_add hi hj⟩
  intro T hT
  exact (List.mem_append.mp hT).elim (gs T) (gt T)

/- 同时在全部保向相似变换下记录边的贡献，便于把构造搬到任意给定的三角形。 -/
abbrev FieldFn := ℂ → ℂ → ℂ → ℤ

def E (p q : ℂ) : FieldFn := fun o u => crossing (o + u * p) (o + u * q)
def tri (p q r : ℂ) := E p q + E q r + E r p
def Built (n : ℕ) (P : FieldFn) : Prop := ∀ o u : ℂ, u ≠ 0 → Cut n (P o u)

theorem E_rev (p q : ℂ) : E q p = - E p q := by
  funext o u
  exact cross_rev _ _

theorem E_add {t : ℝ} {p q r : ℂ} (h : Dir t p q) (g : Dir t q r) :
    E p q + E q r = E p r := by
  obtain ⟨l, hl, e⟩ := h
  obtain ⟨k, hk, f⟩ := g
  funext o u
  apply cross_add (u := u * rot t) hl hk
  · calc
      _ = u * (q - p) := by ring
      _ = _ := by rw [e]; ring
  · calc
      _ = u * (r - q) := by ring
      _ = _ := by rw [f]; ring

theorem Built.add {m n : ℕ} {P Q : FieldFn} (h : Built m P) (g : Built n Q) :
    Built (m+n) (P+Q) := fun o u hu => (h o u hu).add (g o u hu)

theorem Built.weaken {m n : ℕ} {P : FieldFn} (h : Built m P) (le : m ≤ n) : Built n P := by
  intro o u hu
  obtain ⟨k, g, l⟩ := h o u hu
  exact ⟨k, g, l.trans le⟩

theorem rot_re (a : ℝ) : (rot a).re = cos a := by simp [rot, Complex.exp_re]

theorem iso_metric {p q r : ℂ} {a : ℝ} (ha : 0 < a) (ha' : a < π/2)
    (hq : q - p ≠ 0) (e : r - p = (q - p) * rot a) : AcuteIso (p,q,r) := by
  have hn := Complex.normSq_pos.mpr hq
  have hlen : ‖r-p‖ = ‖q-p‖ := by
    rw [e, norm_mul, rot, Complex.norm_exp_ofReal_mul_I, mul_one]
  have ho : orient p q r = Complex.normSq (q-p) * sin a := by
    change (q-p).re * (r-p).im - (q-p).im * (r-p).re = _
    rw [e, Complex.mul_im, Complex.mul_re, rot_re, rot_im, Complex.normSq_apply]
    ring
  have hdot : (q-p).re * (r-p).re + (q-p).im * (r-p).im =
      Complex.normSq (q-p) * cos a := by
    rw [e, Complex.mul_im, Complex.mul_re, rot_re, rot_im, Complex.normSq_apply]
    ring
  have hc : 0 < cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha'⟩
  have he : ‖q-r‖ ^ 2 = ‖q-p‖ ^ 2 + ‖r-p‖ ^ 2 - 2 * (Complex.normSq (q-p) * cos a) := by
    rw [← hdot, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  change 0 < orient p q r ∧ dist q p = dist r p ∧ dist q r ^ 2 < 2 * dist q p ^ 2
  rw [ho, dist_eq_norm, dist_eq_norm, dist_eq_norm, he, hlen]
  exact ⟨mul_pos hn (Real.sin_pos_of_pos_of_lt_pi ha (by linarith)), rfl, by linarith [mul_pos hn hc]⟩

/- 水平线与三角形相交时，按单独位于下方或上方的那个顶点分类。 -/
theorem height_id (p q r z : ℂ) :
    orient p q z * (r.im-p.im) =
    orient p q r * (z.im-p.im) + orient p r z * (q.im-p.im) := by
  unfold orient
  ring

def BinaryAt (p q r z : ℂ) : Prop := face (p,q,r) z = 0 ∨ face (p,q,r) z = 1

theorem BinaryAt.cycle {p q r z : ℂ} (h : BinaryAt q r p z) : BinaryAt p q r z := by
  have he : face (p,q,r) = face (q,r,p) := by simp only [face]; abel
  unfold BinaryAt
  rw [he]
  exact h

theorem cross_eq (p q z : ℂ) : crossing p q z =
    if 0 < (q.im - p.im) * orient p q z then
      (if p.im ≤ z.im then 1 else 0) - (if q.im ≤ z.im then 1 else 0)
    else 0 := by rfl

theorem face_low {p q r z : ℂ} (h : 0 < orient p q r)
    (hp : p.im ≤ z.im) (hq : ¬ q.im ≤ z.im) (hr : ¬ r.im ≤ z.im) : BinaryAt p q r z := by
  have hq' : 0 < q.im - p.im := by linarith
  have hr' : 0 < r.im - p.im := by linarith
  have imp : 0 < orient p r z → 0 < orient p q z := by
    intro he
    apply (mul_pos_iff_of_pos_right hr').mp
    rw [height_id]
    exact add_pos_of_nonneg_of_pos (mul_nonneg h.le (sub_nonneg.mpr hp)) (mul_pos he hq')
  unfold BinaryAt
  simp only [face, cross_rev p r, Pi.add_apply, Pi.neg_apply, cross_eq,
    if_pos hp, if_neg hq, if_neg hr, sub_zero, sub_self, ite_self, add_zero,
    mul_pos_iff_of_pos_left hq', mul_pos_iff_of_pos_left hr']
  split_ifs <;> first | omega | tauto

theorem face_high {p q r z : ℂ} (h : 0 < orient p q r)
    (hp : ¬ p.im ≤ z.im) (hq : q.im ≤ z.im) (hr : r.im ≤ z.im) : BinaryAt p q r z := by
  have hq' : q.im - p.im < 0 := by linarith
  have hr' : r.im - p.im < 0 := by linarith
  have negFactor {x y : ℝ} (hx : x < 0) : 0 < x * y ↔ y < 0 := by
    rw [← neg_mul_neg x y, mul_pos_iff_of_pos_left (neg_pos.mpr hx), neg_pos]
  have imp : orient p q z < 0 → orient p r z < 0 := by
    intro he
    by_contra! hx
    have h1 := mul_pos_of_neg_of_neg he hr'
    rw [height_id] at h1
    linarith [mul_neg_of_pos_of_neg h (show z.im-p.im < 0 by linarith),
      mul_nonpos_of_nonneg_of_nonpos hx hq'.le]
  unfold BinaryAt
  simp only [face, cross_rev p r, Pi.add_apply, Pi.neg_apply, cross_eq,
    if_neg hp, if_pos hq, if_pos hr, sub_self, ite_self, add_zero,
    negFactor hq', negFactor hr']
  split_ifs <;> first | omega | tauto

theorem face_binary {p q r : ℂ} (h : 0 < orient p q r) (z : ℂ) : BinaryAt p q r z := by
  have h' : 0 < orient q r p := by rw [show orient q r p = orient p q r by unfold orient; ring]; exact h
  have h'' : 0 < orient r p q := by rw [show orient r p q = orient p q r by unfold orient; ring]; exact h
  by_cases hp : p.im ≤ z.im <;> by_cases hq : q.im ≤ z.im <;> by_cases hr : r.im ≤ z.im
  · left; simp [face, crossing, hp, hq, hr]
  · exact (face_high h'' hr hp hq).cycle.cycle
  · exact (face_high h' hq hr hp).cycle
  · exact face_low h hp hq hr
  · exact face_high h hp hq hr
  · exact (face_low h' hq hr hp).cycle
  · exact (face_low h'' hr hp hq).cycle.cycle
  · left; simp [face, crossing, hp, hq, hr]

theorem one_iso {p q r : ℂ} {a : ℝ} (ha : 0 < a) (ha' : a < π/2)
    (hq : q - p ≠ 0) (e : r - p = (q - p) * rot a) : Built 1 (tri p q r) := by
  intro o u hu
  have h : AcuteIso (o + u*p, o + u*q, o + u*r) := by
    apply iso_metric ha ha'
    · rw [add_sub_add_left_eq_sub, ← mul_sub]
      exact mul_ne_zero hu hq
    · rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← mul_sub, ← mul_sub, e, mul_assoc]
  refine ⟨1, ⟨[(o + u*p, o + u*q, o + u*r)], rfl, by simpa using h, ?_⟩, le_rfl⟩
  rw [List.map_singleton, List.sum_singleton]
  change indicator (o + u*p, o + u*q, o + u*r) = face (o + u*p, o + u*q, o + u*r)
  funext z
  rcases face_binary h.1 z with hz | hz <;> simp [indicator, hz]

theorem rot_pair (t b : ℝ) :
    rot (t-b) + rot (t+b) = ↑(2 * cos b) * rot t := by
  rw [sub_eq_add_neg, rot_add, rot_add, ← mul_add, mul_comm]
  congr 1
  apply Complex.ext <;> simp only [Complex.add_im, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, rot_re, rot_im, cos_neg, sin_neg] <;> ring

/- 在一条有向边右侧接上一个锐角等腰三角形。 -/
theorem cap {p q : ℂ} {t a b : ℝ} (e : Dir t p q)
    (ha : 0 < a) (ha' : a < π/2) (hab : a + 2*b = π) :
    ∃ x : ℂ, Dir (t-b) p x ∧ Dir (t+b) x q ∧ Built 1 (tri x q p) := by
  obtain ⟨s, hs, he⟩ := e
  have hc : 0 < 2 * cos b :=
    mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  let l := s / (2 * cos b)
  have hl : 0 < l := div_pos hs hc
  let x : ℂ := p + l * rot (t-b)
  have L : x - p = l * rot (t-b) := by unfold x; ring
  have R : q - x = l * rot (t+b) := by
    have h : (l : ℂ) * ↑(2 * cos b) = s := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ s hc.ne']
    calc
      _ = (q-p) - (x-p) := by ring
      _ = _ := by rw [he, L, ← h, mul_assoc, ← rot_pair]; ring
  refine ⟨x, ⟨l, hl, L⟩, ⟨l, hl, R⟩, one_iso ha ha' ?_ ?_⟩
  · rw [R]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hl.ne') (rot_nz _)
  · rw [← neg_sub x p, L, R, mul_assoc, ← rot_add,
      show t + b + a = t-b+π by linarith, rot_add, rot_pi]
    ring

/- 单位圆上相邻半径形成一个扇区三角形。 -/
theorem sector (t a : ℝ) (ha : 0 < a) (ha' : a < π/2) :
    Dir (t + π/2 + a/2) (rot t) (rot (t+a)) ∧
    Built 1 (tri 0 (rot t) (rot (t+a))) := by
  have h : 0 < 2 * cos ((π-a)/2) :=
    mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  refine ⟨⟨_, h, ?_⟩, one_iso ha ha' (by rw [sub_zero]; exact rot_nz t) ?_⟩
  · rw [← rot_pair, show t + π/2 + a/2 - (π-a)/2 = t+a by ring,
      show t + π/2 + a/2 + (π-a)/2 = t+π by ring, rot_add t π, rot_pi]
    ring
  · simp [rot_add]

def Model (n : ℕ) (a b c : ℝ) : Prop :=
  a + b + c = π ∧ ∃ p q r : ℂ, ∃ t : ℝ, Sides a b t p q r ∧ Built n (tri p q r)

theorem Model.cycle {n : ℕ} {a b c : ℝ} (h : Model n a b c) : Model n b c a := by
  obtain ⟨hs, p, q, r, t, ⟨hp, hq, hr⟩, g⟩ := h
  refine ⟨by linarith, q, r, p, t+π-b, ⟨hq, hr.adjust (by linarith),
    hp.turn.adjust (by linarith)⟩, ?_⟩
  rw [show tri q r p = tri p q r by unfold tri; abel]
  exact g

theorem Model.weaken {m n : ℕ} {a b c : ℝ} (h : Model m a b c) (le : m ≤ n) :
    Model n a b c := by
  obtain ⟨hs, p, q, r, t, e, g⟩ := h
  exact ⟨hs, p, q, r, t, e, g.weaken le⟩


/- 五个扇区和两个外侧三角形。用有向边消去内部切口。 -/
set_option maxHeartbeats 800000 in
theorem fan_glue {r u v w x p q : ℂ} {t s l : ℝ}
    (hru : Dir t r u) (hup : Dir t u p) (hpv : Dir s p v) (hvw : Dir s v w)
    (hwq : Dir s w q) (hqx : Dir l q x) (hxr : Dir l x r)
    (A : Built 1 (tri 0 r u)) (B : Built 1 (tri 0 u v)) (C : Built 1 (tri 0 v w))
    (D : Built 1 (tri 0 w x)) (F : Built 1 (tri 0 x r))
    (G : Built 1 (tri p v u)) (H : Built 1 (tri q x w)) : Built 7 (tri p q r) := by
  have h := ((((((A.add B).add C).add D).add F).add G).add H)
  unfold tri at *
  rw [E_rev 0 u, E_rev 0 v, E_rev 0 w, E_rev 0 x, E_rev 0 r,
      E_rev u v, E_rev w x] at h
  rw [← E_add (hpv.join hvw) hwq, ← E_add hpv hvw, ← E_add hqx hxr, ← E_add hru hup]
  convert h using 1
  abel

/- c 是钝角，d = π-c。七片构造适用于 a,b 都大于 c-π/2 的情形。 -/
set_option maxHeartbeats 800000 in
theorem fan {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : π/2 < c)
    (hs : a+b+c = π) (hca : c-a < π/2) (hcb : c-b < π/2) : Model 7 a b c := by
  let d := π-c
  let e := c-a
  let f := c-b
  have hd : 0 < d := by unfold d; linarith
  have hd' : d < π/2 := by unfold d; linarith
  have he : 0 < e := by unfold e; linarith
  have hf : 0 < f := by unfold f; linarith
  obtain ⟨ru, A⟩ := sector 0 d hd hd'
  obtain ⟨uv, B⟩ := sector (0+d) e he hca
  obtain ⟨vw, C⟩ := sector (0+d+e) d hd hd'
  obtain ⟨wx, D⟩ := sector (0+d+e+d) f hf hcb
  obtain ⟨xr, F⟩ := sector (0+d+e+d+f) d hd hd'
  have endpt : rot (0+d+e+d+f+d) = rot 0 := by
    rw [show 0+d+e+d+f+d = 0+2*π by unfold d e f; linarith, rot_turn]
  rw [endpt] at xr F
  obtain ⟨p, up, pv, G⟩ := cap (b := (π-a)/2) uv ha (by linarith) (by ring)
  obtain ⟨q, wq, qx, H⟩ := cap (b := (π-b)/2) wx hb (by linarith) (by ring)
  let t := 0+d+e+π/2+d/2
  have hup := up.adjust (b := 0+π/2+d/2) (by unfold d e; linarith)
  have hpv := pv.adjust (b := t) (by unfold t d e; linarith)
  have hwq := wq.adjust (b := t) (by unfold t d e f; linarith)
  have hqx := qx.adjust (b := 0+d+e+d+f+π/2+d/2) (by unfold d e f; linarith)
  refine ⟨hs, p, q, rot 0, t, ⟨(hpv.join vw).join hwq, ?_, ?_⟩,
    fan_glue ru hup hpv vw hwq hqx xr A B C D F G H⟩
  · exact (hqx.join xr).adjust (by unfold t d e f; linarith)
  · exact (ru.join hup).turn.adjust (by unfold t d e; linarith)

theorem iso_model {a b : ℝ} (ha : 0 < a) (ha' : a < π/2) (hs : a+b+b = π) :
    Model 1 a b b := by
  obtain ⟨e, h⟩ := sector 0 a ha ha'
  refine ⟨hs, 0, rot 0, rot (0+a), 0, ⟨?_, e.adjust (by linarith), ?_⟩, h⟩
  · exact ⟨1, by norm_num, by simp⟩
  · have e' : Dir (0+a) 0 (rot (0+a)) := ⟨1, by norm_num, by simp⟩
    exact e'.back.adjust (by ring)


/- 从顶角 a 切下一个等腰三角形。下面反向操作，将其接到余下的三角形上。
两种顺序分别处理顺时针、逆时针排列的角。 -/
theorem peel_left {a b c d : ℝ} {n : ℕ} (ha : 0 < a) (ha' : a < π/2)
    (hd : a + 2*d = π) (h : Model n (π-d) b (c-d)) :
    Model (n+1) a b c := by
  obtain ⟨hs, s, q, r, t, ⟨sq, qr, rs⟩, g⟩ := h
  obtain ⟨p, rp, ps, H⟩ := cap rs ha ha' hd
  have ps' := ps.adjust (b := t+2*π) (by ring)
  refine ⟨by linarith, p, q, r, t+2*π,
    ⟨ps'.join sq.turn, qr.turn.adjust (by ring), rp.turn.adjust (by linarith)⟩, ?_⟩
  have G := g.add H
  unfold tri at *
  rw [E_rev r s] at G
  rw [← E_add ps' sq.turn]
  convert G using 1
  abel

theorem peel_right {a b c d : ℝ} {n : ℕ} (ha : 0 < a) (ha' : a < π/2)
    (hd : a + 2*d = π) (h : Model n (π-d) (b-d) c) :
    Model (n+1) a b c := by
  obtain ⟨hs, s, q, r, t, ⟨sq, qr, rs⟩, g⟩ := h
  obtain ⟨p, sp, pq, H⟩ := cap sq ha ha' hd
  have sp' := sp.turn.adjust (b := t+π+(π-d)) (by ring)
  refine ⟨by linarith, p, q, r, t+d,
    ⟨pq, qr.adjust (by ring), (rs.join sp').adjust (by linarith)⟩, ?_⟩
  have G := g.add H
  unfold tri at *
  rw [E_rev s q] at G
  rw [← E_add rs sp']
  convert G using 1
  abel

def Both (n : ℕ) (a b c : ℝ) : Prop := Model n a b c ∧ Model n a c b

theorem Both.cycle {n : ℕ} {a b c : ℝ} (h : Both n a b c) : Both n b c a :=
  ⟨h.1.cycle, h.2.cycle.cycle⟩

theorem Both.peel {n : ℕ} {a b c d : ℝ} (h : Both n (π-d) b (c-d))
    (ha : 0 < a) (ha' : a < π/2) (hd : a + 2*d = π) :
    Both (n+1) a b c :=
  ⟨peel_left ha ha' hd h.1, peel_right ha ha' hd h.2⟩

/- 任意钝角三角形，先切下最小角处的一片，余下三角形满足七片构造的严格条件。 -/
theorem obtuse {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : π/2 < c)
    (hs : a+b+c = π) : Both 8 a b c := by
  let d := (π-a)/2
  have h : Both 7 b (c-d) (π-d) := by
    unfold d
    exact ⟨fan (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith),
      (fan (a := c-(π-a)/2) (b := b) (c := π-(π-a)/2)
        (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith)).cycle⟩
  exact h.cycle.cycle.peel ha (by linarith) (by unfold d; ring)

/- 锐角或直角的情形，再切一次即可。两个最大角相等时原三角形已经合格。 -/
theorem ordered {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hs : a+b+c = π) : Both 9 a b c := by
  rcases lt_or_ge (π/2) c with hc | hc
  · have h := obtuse ha hab hc hs
    exact ⟨h.1.weaken (by decide), h.2.weaken (by decide)⟩
  rcases hbc.eq_or_lt with e | e
  · subst c
    have h := (iso_model ha (by linarith) hs).weaken (n := 9) (by decide)
    exact ⟨h, h⟩
  let d := (π-a)/2
  have h : Both 8 (c-d) b (π-d) := by
    unfold d
    exact obtuse (by linarith) (by linarith) (by linarith) (by linarith)
  have g : Both 8 (π-d) b (c-d) := ⟨h.2.cycle, h.1.cycle.cycle⟩
  exact g.peel ha (by linarith) (by unfold d; ring)

theorem all_models {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a+b+c = π) : Model 9 a b c := by
  rcases le_total a b with ab | ba
  · rcases le_total b c with bc | cb
    · exact (ordered ha ab bc hs).1
    rcases le_total a c with ac | ca
    · exact (ordered ha ac cb (by linarith)).2
    · exact (ordered hc ca ab (by linarith)).1.cycle
  · rcases le_total a c with ac | ca
    · exact (ordered hb ba ac (by linarith)).2.cycle.cycle
    rcases le_total b c with bc | cb
    · exact (ordered hb bc ca (by linarith)).1.cycle.cycle
    · exact (ordered hc cb ba (by linarith)).2.cycle


/- 给定首边和两个内角，另两条射线的交点唯一。 -/
theorem Sides.unique {p q r s : ℂ} {a b t : ℝ}
    (e : Sides a b t p q r) (f : Sides a b t p q s)
    (hp : 0 < a+b) (hl : a+b < π) : r = s := by
  obtain ⟨_, ⟨l, _, el⟩, ⟨k, _, ek⟩⟩ := e
  obtain ⟨_, ⟨l', _, el'⟩, ⟨k', _, ek'⟩⟩ := f
  have h : (↑(l-l') : ℂ) = ↑(k'-k) * rot (a+b) := by
    apply mul_right_cancel₀ (rot_nz (t+π-b))
    rw [mul_assoc, ← rot_add, show a+b+(t+π-b) = t+π+a by ring,
        Complex.ofReal_sub, Complex.ofReal_sub, sub_mul, sub_mul, ← el, ← el', ← ek', ← ek]
    ring
  have hi := congrArg Complex.im h
  simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero, rot_im] at hi
  have hk := (mul_eq_zero.mp hi.symm).resolve_right (Real.sin_pos_of_pos_of_lt_pi hp hl).ne'
  rw [sub_eq_zero.mp hk, ← ek] at ek'
  linear_combination ek'

theorem Dir.move {p q : ℂ} {t : ℝ} (h : Dir t p q) (o : ℂ) (d l : ℝ) (hl : 0 < l) :
    Dir (t+d) (o + (l * rot d) * p) (o + (l * rot d) * q) := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨l*k, mul_pos hl hk, ?_⟩
  rw [add_sub_add_left_eq_sub, ← mul_sub, e, Complex.ofReal_mul, rot_add]
  ring

theorem fit {a b c t : ℝ} {p q r : ℂ} {n : ℕ}
    (h : Model n a b c) (hp : 0 < a+b) (hl : a+b < π) (e : Sides a b t p q r) :
    Cut n (face (p,q,r)) := by
  obtain ⟨_, x, y, z, s, ⟨⟨k, hk, ek⟩, ey, ez⟩, G⟩ := h
  obtain ⟨j, hj, ej⟩ := e.1
  let l := j/k
  have hpos : 0 < l := div_pos hj hk
  let u : ℂ := l * rot (t-s)
  let o := p - u*x
  have hu : u ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') (rot_nz _)
  have ex : o + u*x = p := sub_add_cancel _ _
  have eq : o + u*y = q := by
    have he : (l : ℂ) * k = j := by
      rw [← Complex.ofReal_mul, div_mul_cancel₀ j hk.ne']
    calc
      _ = p + u*(y-x) := by unfold o; ring
      _ = p + ((l : ℂ)*k) * (rot (t-s) * rot s) := by rw [ek]; unfold u; ring
      _ = q := by rw [he, ← rot_add, sub_add_cancel, ← ej]; ring
  have sh : Sides a b t (o+u*x) (o+u*y) (o+u*z) := by
    refine ⟨by rw [ex, eq]; exact e.1,
      (ey.move o (t-s) l hpos).adjust (by ring),
      (ez.move o (t-s) l hpos).adjust (by ring)⟩
  rw [ex, eq] at sh
  have er := sh.unique e hp hl
  have F := G o u hu
  change Cut n (face (o+u*x, o+u*y, o+u*z)) at F
  rw [ex, eq, er] at F
  exact F

theorem walk_append (q : ℂ) (xs : List ℂ) (r : ℂ) (ys : List ℂ) :
    walk q (xs ++ r :: ys) = walk q (xs ++ [r]) + walk r ys := by
  induction xs generalizing q with
  | nil => simp [walk]; rfl
  | cons x xs ih =>
    simp only [List.cons_append, walk, ih x, add_assoc]

theorem winding_join (p q r : ℂ) (xs ys : List ℂ) :
    winding p q (xs ++ r :: ys) = winding r q xs + winding p r ys + face (p,q,r) := by
  simp only [winding, face, List.append_assoc, List.cons_append]
  rw [walk_append q xs r (ys ++ [p]), cross_rev q r, cross_rev r p]
  abel

/- 从三个顶点的有向面积恢复内角和边的方向。 -/
theorem upper_polar {z : ℂ} (hz : 0 < z.im) :
    ∃ a l : ℝ, 0 < a ∧ a < π ∧ 0 < l ∧ z = l * rot a := by
  have hn : z ≠ 0 := by intro h; rw [h, Complex.zero_im] at hz; exact lt_irrefl _ hz
  have ha : 0 < z.arg :=
    lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le)
      (fun h => hz.ne (Complex.arg_eq_zero_iff.mp h.symm).2.symm)
  exact ⟨z.arg, ‖z‖, ha, Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne'),
    norm_pos_iff.mpr hn, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

theorem polar_order {a b k l : ℝ} (ha : a < π) (hb : 0 < b) (hk : 0 < k) (hl : 0 < l)
    (h : 0 < orient 0 (k * rot a) (l * rot b)) : a < b := by
  have e : orient 0 (k * rot a) (l * rot b) = k*l * sin (b-a) := by
    simp only [orient, Complex.zero_re, Complex.zero_im, sub_zero, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, rot_re, rot_im, Real.sin_sub]
    ring
  rw [e, mul_pos_iff_of_pos_left (mul_pos hk hl)] at h
  by_contra! he
  exact h.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))

theorem Dir.advance {p q : ℂ} {t a l : ℝ} (e : Dir t p q) {x y : ℂ}
    (hl : 0 < l) (h : (y-x)/(q-p) = l * rot a) : Dir (t+a) x y := by
  obtain ⟨k, hk, he⟩ := e
  have hn : q-p ≠ 0 := by rw [he]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne') (rot_nz _)
  refine ⟨k*l, mul_pos hk hl, ?_⟩
  rw [(div_eq_iff hn).mp h, he, Complex.ofReal_mul, rot_add]
  ring

theorem angles {p q r : ℂ} (h : 0 < orient p q r) :
    ∃ a b t : ℝ, 0 < a ∧ 0 < b ∧ a+b < π ∧ Sides a b t p q r := by
  have hn : q - p ≠ 0 := by
    intro hq
    have := sub_eq_zero.mp hq
    simp [orient, this] at h
  let z := (r-p)/(q-p)
  have hz : 0 < z.im := by
    unfold z
    rw [Complex.div_im, ← sub_div]
    apply div_pos _ (Complex.normSq_pos.mpr hn)
    simp only [Complex.sub_re, Complex.sub_im]
    unfold orient at h
    linarith
  have hw : 0 < (z-1).im := by simpa using hz
  obtain ⟨a, k, ha, ha', hk, ek⟩ := upper_polar hz
  obtain ⟨b, l, hb, hb', hl, el⟩ := upper_polar hw
  have hab : a < b := by
    apply polar_order ha' hb hk hl
    rw [← ek, ← el]
    simp only [orient, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im]
    linarith
  have he : (r-q)/(q-p) = l * rot b := by
    rw [← el, show r-q = (r-p)-(q-p) by ring, sub_div, div_self hn]
  have D : Dir (q-p).arg p q :=
    ⟨‖q-p‖, norm_pos_iff.mpr hn, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  exact ⟨a, π-b, (q-p).arg, ha, by linarith, by linarith, D,
    (D.advance hl he).adjust (by ring), (D.advance hk (x := p) (y := r) ek).back.adjust (by ring)⟩

theorem polygon_cut {p q : ℂ} {xs : List ℂ} (h : Polygon p q xs) :
    Cut (9 * xs.length) (winding p q xs) := by
  induction h with
  | edge p q =>
    refine ⟨0, ⟨[], rfl, by simp, ?_⟩, Nat.zero_le _⟩
    simp only [winding, List.nil_append, walk, List.map_nil, List.sum_nil]
    rw [cross_rev p q]
    simp; rfl
  | @join p q r xs ys ho _ _ ih ig =>
    obtain ⟨a, b, t, ha, hb, hab, e⟩ := angles ho
    have M := all_models (c := π-(a+b)) ha hb (by linarith) (by ring)
    have ht := fit M (add_pos ha hb) hab e
    rw [winding_join, List.length_append, List.length_cons,
      show 9 * (xs.length + (ys.length + 1)) =
        9 * xs.length + 9 * ys.length + 9 by ring]
    exact (ih.add ig).add ht

end
end OMA.S_mo_341474_c2

open OMA.S_mo_341474_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_341474_c2.main := by
  classical
  intro N p q xs hn hx h
  obtain ⟨k, hk, hk'⟩ := polygon_cut h
  obtain ⟨j, hj⟩ := Nat.findX (show ∃ n, n ∈ Counts (winding p q xs) from ⟨k, hk⟩)
  have hl : IsLeast (Counts (winding p q xs)) j :=
    ⟨hj.1, fun n hmem => le_of_not_gt (fun e => hj.2 n e hmem)⟩
  have := hl.2 hk
  exact ⟨j, hl, by omega, by omega⟩

