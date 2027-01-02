import OMAReductions.R_mo_145299_R1
-- Credit: @Qwert-ly

namespace OMA.R_mo_145299_R1.Disks

open Filter Topology
open scoped Real

noncomputable section

/- Fractions need no normalization. The denominator field stores its predecessor. -/
abbrev Q := ℕ × ℕ × ℕ
abbrev G := Q × Q
abbrev Disk := G × Q
abbrev Entry := ℕ × Disk

def den (a : Q) := a.2.2 + 1
def v (a : Q) : ℝ := ((a.1 : ℝ) - a.2.1) / den a
def num (n : ℕ) : Q := (n,0,0)
def mesh (k : ℕ) : Q := (1,0,k)
def neg (a : Q) : Q := (a.2.1,a.1,a.2.2)
def plus (a b : Q) : Q :=
  (a.1 * den b + b.1 * den a, a.2.1 * den b + b.2.1 * den a, den a * den b - 1)
def times (a b : Q) : Q :=
  (a.1 * b.1 + a.2.1 * b.2.1, a.1 * b.2.1 + a.2.1 * b.1, den a * den b - 1)
def ltQ (a b : Q) : Bool :=
  decide ((plus b (neg a)).2.1 < (plus b (neg a)).1)
def mag (a : Q) := bif ltQ a (num 0) then neg a else a

lemma den_pos (a : Q) : 0 < den a := Nat.succ_pos _
lemma den_prod (a b : Q) : den a * den b - 1 + 1 = den a * den b :=
  Nat.sub_add_cancel (Nat.mul_pos (den_pos a) (den_pos b))

@[simp] lemma v_num (n : ℕ) : v (num n) = n := by simp [v, num, den]
@[simp] lemma v_mesh (k : ℕ) : v (mesh k) = 1 / ((k : ℝ) + 1) := by simp [v, mesh, den]
@[simp] lemma v_neg (a : Q) : v (neg a) = -v a := by
  simp only [v, neg, den, ← neg_div, neg_sub]
@[simp] lemma v_plus (a b : Q) : v (plus a b) = v a + v b := by
  have ha : (den a : ℝ) ≠ 0 := by exact_mod_cast (den_pos a).ne'
  have hb : (den b : ℝ) ≠ 0 := by exact_mod_cast (den_pos b).ne'
  unfold v
  rw [show den (plus a b) = den a * den b from den_prod a b]
  simp only [plus, Nat.cast_mul, Nat.cast_add]
  field_simp
  ring
@[simp] lemma v_times (a b : Q) : v (times a b) = v a * v b := by
  unfold v
  rw [show den (times a b) = den a * den b from den_prod a b, div_mul_div_comm]
  simp only [times, Nat.cast_mul, Nat.cast_add]
  ring

lemma sign (a : Q) : 0 < v a ↔ a.2.1 < a.1 := by
  have h : (0 : ℝ) < den a := by exact_mod_cast den_pos a
  rw [v, lt_div_iff₀ h, zero_mul, sub_pos, Nat.cast_lt]

@[simp] lemma ltQ_spec (a b : Q) : ltQ a b = true ↔ v a < v b := by
  rw [ltQ, decide_eq_true_eq, ← sign, v_plus, v_neg, ← sub_eq_add_neg, sub_pos]

@[simp] lemma v_mag (a : Q) : v (mag a) = |v a| := by
  by_cases h : v a < 0
  · have e : ltQ a (num 0) = true := by simpa using h
    simp [mag, e, abs_of_neg h]
  · have e : ltQ a (num 0) = false := Bool.eq_false_iff.mpr fun t =>
      h (by simpa only [v_num, Nat.cast_zero] using (ltQ_spec _ _).mp t)
    simp [mag, e, abs_of_nonneg (le_of_not_gt h)]

lemma between {a b : ℝ} (h : a < b) : ∃ q : Q, a < v q ∧ v q < b := by
  obtain ⟨r,hr,hs⟩ := exists_rat_btwn h
  refine ⟨(r.num.toNat,(-r.num).toNat,r.den - 1), ?_⟩
  have e (z : ℤ) : (z.toNat : ℝ) - (-z).toNat = z := by
    simpa only [Int.cast_sub, Int.cast_natCast] using
      congrArg (Int.cast : ℤ → ℝ) (Int.toNat_sub_toNat_neg z)
  change a < ((r.num.toNat : ℝ) - (-r.num).toNat) / (↑(r.den - 1 + 1 : ℕ) : ℝ) ∧
    ((r.num.toNat : ℝ) - (-r.num).toNat) / (↑(r.den - 1 + 1 : ℕ) : ℝ) < b
  rw [e, Nat.sub_add_cancel r.den_pos, ← Rat.cast_def]
  exact ⟨hr,hs⟩

def cv (a : G) : ℂ := ⟨v a.1, v a.2⟩
def size (z : ℂ) : ℝ := |z.re| + |z.im|
def mass (a : G) := plus (mag a.1) (mag a.2)
def diff (a b : G) : G := (plus a.1 (neg b.1), plus a.2 (neg b.2))
def prod (a b : G) : G :=
  (plus (times a.1 b.1) (neg (times a.2 b.2)), plus (times a.1 b.2) (times a.2 b.1))
def power (a : G) (n : ℕ) : G :=
  Nat.rec (motive := fun _ => G) (num 1,num 0) (fun _ x => prod x a) n

@[simp] lemma cv_re (a : G) : (cv a).re = v a.1 := rfl
@[simp] lemma cv_im (a : G) : (cv a).im = v a.2 := rfl
@[simp] lemma v_mass (a : G) : v (mass a) = size (cv a) := by simp [mass, size]
@[simp] lemma cv_diff (a b : G) : cv (diff a b) = cv a - cv b := by
  apply Complex.ext <;> simp [diff, sub_eq_add_neg]
@[simp] lemma cv_prod (a b : G) : cv (prod a b) = cv a * cv b := by
  apply Complex.ext
  · simp [prod, sub_eq_add_neg]
  · simp [prod]
@[simp] lemma cv_power (a : G) (n : ℕ) : cv (power a n) = cv a ^ n := by
  induction n with
  | zero =>
    change cv (num 1,num 0) = cv a ^ 0
    apply Complex.ext <;> simp
  | succ n ih =>
    change cv (prod (power a n) a) = _
    rw [cv_prod, ih, pow_succ]

lemma norm_size (z : ℂ) : ‖z‖ ≤ size z := Complex.norm_le_abs_re_add_abs_im _
lemma size_norm (z : ℂ) : size z ≤ 2 * ‖z‖ := by
  rw [two_mul]
  exact add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
lemma size_nn (z : ℂ) : 0 ≤ size z := (norm_nonneg _).trans (norm_size z)
lemma size_cont : Continuous size :=
  Complex.continuous_re.abs.add Complex.continuous_im.abs

def center (d : Disk) := cv d.1
def rad (d : Disk) := v d.2
def Holds (d : Disk) (z : ℂ) := ‖z - center d‖ ≤ rad d
def point (a : G) : Disk := (a,num 0)
def unitI := point (num 0,num 1)
def mulD (d e : Disk) : Disk :=
  (prod d.1 e.1, plus (times (plus (mass d.1) d.2) e.2) (times (mass e.1) d.2))

@[simp] lemma center_point (a : G) : center (point a) = cv a := rfl
@[simp] lemma rad_point (a : G) : rad (point a) = 0 := by simp [rad, point]
@[simp] lemma center_I : center unitI = Complex.I := by
  rw [unitI, center_point]
  apply Complex.ext <;> simp
@[simp] lemma rad_I : rad unitI = 0 := rad_point _
@[simp] lemma center_mul (d e : Disk) : center (mulD d e) = center d * center e :=
  cv_prod _ _
@[simp] lemma rad_mul (d e : Disk) :
    rad (mulD d e) = (size (center d) + rad d) * rad e + size (center e) * rad d := by
  simp [rad, center, mulD]

variable {d e : Disk} {z w : ℂ}

lemma Holds.nn (h : Holds d z) : 0 ≤ rad d := (norm_nonneg _).trans h
lemma Holds.bound (h : Holds d z) : ‖z‖ ≤ size (center d) + rad d := by
  have t := norm_sub_norm_le z (center d)
  linarith only [t, norm_size (center d), show ‖z - center d‖ ≤ rad d from h]

lemma holds_point (a : G) : Holds (point a) (cv a) := by simp [Holds]

lemma Holds.mul (hz : Holds d z) (hw : Holds e w) : Holds (mulD d e) (z*w) := by
  rw [Holds, center_mul, rad_mul,
    show z*w - center d * center e = z*(w-center e) + center e*(z-center d) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul hz.bound hw (norm_nonneg _) ((norm_nonneg _).trans hz.bound))
    (mul_le_mul (norm_size _) hz (norm_nonneg _) (size_nn _))

/- A rational Euler approximation with an explicit error bound. -/
def geom (x : Q) (n : ℕ) : Q :=
  Nat.rec (motive := fun _ => Q) (num 1) (fun _ y => times y x) n
@[simp] lemma v_geom (x : Q) (n : ℕ) : v (geom x n) = v x ^ n := by
  induction n with
  | zero => change v (num 1) = _; simp
  | succ n ih =>
    change v (times (geom x n) x) = _
    rw [v_times, ih, pow_succ]

def cap (d : Disk) := plus (mass d.1) d.2
def ready (d : Disk) (k : ℕ) := ltQ (times (cap d) (mesh k)) (num 1)
def base (a : G) (t : Q) : G := (plus (num 1) (times a.1 t), times a.2 t)
def width (c s t : Q) (n : ℕ) :=
  times (geom (plus (num 1) (times (num 2) (times c t))) n)
    (plus s (times (times c c) t))
def expo (d : Disk) (k : ℕ) : Disk :=
  (power (base d.1 (mesh k)) (k+1), width (cap d) d.2 (mesh k) (k+1))

lemma cap_eq (d : Disk) : v (cap d) = size (center d) + rad d := by
  simp [cap, center, rad]
lemma ready_iff (d : Disk) (k : ℕ) :
    ready d k = true ↔ v (cap d) * v (mesh k) < 1 := by
  simp only [ready, ltQ_spec, v_times, v_num, Nat.cast_one]
lemma mesh_pos (k : ℕ) : 0 < v (mesh k) := by rw [v_mesh]; positivity
lemma mesh_eq (k : ℕ) : (↑(k+1 : ℕ) : ℝ) * v (mesh k) = 1 := by
  rw [v_mesh, Nat.cast_add, Nat.cast_one, mul_one_div, div_self (by positivity)]
lemma center_expo (d : Disk) (k : ℕ) :
    center (expo d k) = (1 + center d * (v (mesh k) : ℂ)) ^ (k+1) := by
  have h (a : G) (t : Q) : cv (base a t) = 1 + cv a * (v t : ℂ) := by
    apply Complex.ext <;> simp [base]
  change cv (power (base d.1 (mesh k)) (k+1)) = (1 + cv d.1 * (v (mesh k) : ℂ)) ^ (k+1)
  rw [cv_power, h]
lemma rad_expo (d : Disk) (k : ℕ) :
    rad (expo d k) = (1 + 2 * (v (cap d) * v (mesh k))) ^ (k+1) *
      (rad d + v (cap d) * v (cap d) * v (mesh k)) := by
  simp only [rad, expo, width, v_times, v_geom, v_plus, v_num, Nat.cast_one, Nat.cast_ofNat]

lemma pow_error {x y : ℂ} {B E : ℝ} (hB : 1 ≤ B) (hx : ‖x‖ ≤ B)
    (hy : ‖y‖ ≤ B) (he : ‖x-y‖ ≤ E) (n : ℕ) :
    ‖x^n - y^n‖ ≤ (n : ℝ) * B^n * E := by
  have hb : 0 ≤ B := zero_le_one.trans hB
  have hp : 0 ≤ E := (norm_nonneg _).trans he
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x^(n+1) - y^(n+1) = (x^n-y^n)*x + y^n*(x-y) by
      rw [pow_succ, pow_succ]; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    calc
      _ ≤ ((n : ℝ)*B^n*E)*B + B^n*E :=
        add_le_add (mul_le_mul ih hx (norm_nonneg _) (by positivity))
          (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hy _) he (norm_nonneg _) (by positivity))
      _ ≤ ((n : ℝ)*B^n*E)*B + B^n*E*B :=
        add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hB)
      _ = _ := by rw [Nat.cast_succ, pow_succ]; ring

lemma one_step {a z : ℂ} {C s t : ℝ} (ha : ‖a‖ ≤ C) (hz : ‖z‖ ≤ C)
    (hs : ‖z-a‖ ≤ s) (ht : 0 < t) (hc : C*t < 1) (n : ℕ) :
    ‖Complex.exp (z*t) ^ n - (1+a*t)^n‖ ≤
      (n : ℝ) * (1+2*(C*t))^n * ((s+C*C*t)*t) := by
  have hn : 0 ≤ C*t := mul_nonneg ((norm_nonneg _).trans hz) ht.le
  have hu : ‖z*t‖ ≤ C*t := by
    rw [norm_mul, Complex.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_right hz ht.le
  have h := hu.trans hc.le
  refine pow_error ?_ ?_ ?_ ?_ n
  · linarith only [hn]
  · have h₁ := Complex.norm_exp_sub_one_le h
    have h₂ := norm_sub_norm_le (Complex.exp (z*t)) (1 : ℂ)
    rw [norm_one] at h₂
    linarith only [h₁,h₂,hu]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_of_nonneg ht.le]
    linarith only [mul_le_mul_of_nonneg_right ha ht.le,hn]
  · rw [show Complex.exp (z*t) - (1+a*t) =
        (Complex.exp (z*t) - 1 - z*t) + (z-a)*t by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_of_nonneg ht.le,
      show (s+C*C*t)*t = (C*t)^2 + s*t by ring]
    exact add_le_add ((Complex.norm_exp_sub_one_sub_id_le h).trans
      (pow_le_pow_left₀ (norm_nonneg _) hu _)) (mul_le_mul_of_nonneg_right hs ht.le)

lemma Holds.expo_ok (h : Holds d z) {k : ℕ} (hk : ready d k = true) :
    Holds (expo d k) (Complex.exp z) := by
  have ha : ‖center d‖ ≤ v (cap d) := by
    rw [cap_eq]
    exact (norm_size _).trans (le_add_of_nonneg_right h.nn)
  have hz : ‖z‖ ≤ v (cap d) := by rw [cap_eq]; exact h.bound
  have t := one_step ha hz h (mesh_pos k) ((ready_iff d k).mp hk) (k+1)
  have he : (↑(k+1 : ℕ) : ℂ) * (v (mesh k) : ℂ) = 1 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_one] using
      congrArg Complex.ofReal (mesh_eq k)
  rw [← Complex.exp_nat_mul, mul_left_comm, he, mul_one] at t
  rw [Holds, center_expo, rad_expo]
  refine t.trans_eq ?_
  generalize (1 + 2 * (v (cap d) * v (mesh k))) ^ (k+1) = B
  generalize rad d + v (cap d) * v (cap d) * v (mesh k) = S
  calc
    _ = (↑(k+1 : ℕ) : ℝ) * v (mesh k) * (B*S) := by ring
    _ = B*S := by rw [mesh_eq, one_mul]

lemma expo_bound (d : Disk) (k : ℕ) (hs : 0 ≤ rad d) :
    rad (expo d k) ≤ Real.exp (2*v (cap d)) *
      (rad d + v (cap d)*v (cap d)*v (mesh k)) := by
  have hc : 0 ≤ v (cap d) := by rw [cap_eq]; exact add_nonneg (size_nn _) hs
  have ht := mesh_pos k
  rw [rad_expo]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc
    _ ≤ Real.exp (2 * (v (cap d) * v (mesh k))) ^ (k+1) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      rw [← mul_assoc 2, mul_left_comm, mesh_eq, mul_one]

/- Strict tests. A positive disk around exp(iq/2) certifies q < π. -/
def positive (d : Disk) := ltQ d.2 d.1.1
lemma positive_iff (d : Disk) : positive d = true ↔ rad d < (center d).re :=
  ltQ_spec _ _
lemma Holds.pos (h : Holds d z) (p : positive d = true) : 0 < z.re := by
  have t := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re, abs_le] at t
  linarith only [t.1, (positive_iff d).mp p]

def angle (q : Q) : G := (num 0, times q (mesh 1))
def piTest (q : Q) (k : ℕ) :=
  ltQ (num 0) q && (ltQ q (num 4) && (ready (point (angle q)) k &&
    positive (expo (point (angle q)) k)))

lemma angle_re (q : Q) :
    (Complex.exp (cv (angle q))).re = Real.cos (v q / 2) := by
  rw [Complex.exp_re]
  norm_num [angle, div_eq_mul_inv]

lemma pi_sound {q : Q} {k : ℕ} (h : piTest q k = true) : v q < π := by
  simp only [piTest, Bool.and_eq_true, ltQ_spec, v_num, Nat.cast_ofNat] at h
  have p := ((holds_point _).expo_ok h.2.2.1).pos h.2.2.2
  rw [angle_re] at p
  by_contra! hn
  have t : 0 ≤ Real.cos (π - v q / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith⟩
  rw [Real.cos_pi_sub] at t
  linarith

def lower (b : Bool) (q : ℝ) := bif b then (0 : ℝ) else -q
def upper (b : Bool) (q : ℝ) := bif b then 2*q else q
def Strip (b : Bool) (w : ℂ) := lower b π < w.im ∧ w.im < upper b π

lemma strip_unique {b : Bool} {x y : ℂ} (hx : Strip b x) (hy : Strip b y)
    (he : Complex.exp x = Complex.exp y) : x = y := by
  have aux {u v : ℂ} (hu : -π < u.im ∧ u.im < π) (hv : -π < v.im ∧ v.im < π)
      (h : Complex.exp u = Complex.exp v) : u = v := by
    rw [← Complex.log_exp hu.1 hu.2.le, h, Complex.log_exp hv.1 hv.2.le]
  cases b
  · exact aux hx hy he
  · let c : ℂ := ⟨0,π⟩
    have shift (u : ℂ) (h : Strip true u) : -π < (u-c).im ∧ (u-c).im < π := by
      change 0 < u.im ∧ u.im < 2*π at h
      rw [Complex.sub_im]
      change -π < u.im - π ∧ u.im - π < π
      constructor <;> linarith
    exact sub_left_inj.mp
      (aux (shift x hx) (shift y hy) (by rw [Complex.exp_sub, Complex.exp_sub, he]))

def margin (b : Bool) (q : Q) (f : Disk) :=
  ltQ (bif b then num 0 else neg q) (plus f.1.2 (neg f.2)) &&
    ltQ (plus f.1.2 f.2) (bif b then times (num 2) q else q)

lemma margin_iff (b : Bool) (q : Q) (f : Disk) : margin b q f = true ↔
    lower b (v q) < (center f).im - rad f ∧ (center f).im + rad f < upper b (v q) := by
  cases b <;> simp [margin, lower, upper, center, rad, sub_eq_add_neg]

lemma inside {b : Bool} {q : Q} {f : Disk} {u : ℂ} (hq : v q < π)
    (hm : margin b q f = true) (hu : Holds f u) : Strip b u := by
  have h := (margin_iff b q f).mp hm
  have t := (Complex.abs_im_le_norm _).trans hu
  rw [Complex.sub_im, abs_le] at t
  cases b <;> simp only [Strip, lower, upper, cond_true, cond_false] at h ⊢ <;>
    constructor <;> linarith

/- Moving the center by a logarithm of a number near one gives an exact
   preimage. The input disk provides a lower bound on the denominator. -/
lemma correction {a z : ℂ} {r : ℝ} (hz : z ≠ 0) (hr : 0 < r) (hs : r < 1)
    (he : 2 * ‖Complex.exp a - z‖ < ‖z‖ * r) :
    ∃ u : ℂ, Complex.exp u = z ∧ ‖u-a‖ ≤ r := by
  let x := (Complex.exp a - z) / z
  have hx : ‖x‖ < r/2 := by
    unfold x
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hz)]
    linarith only [he]
  have eq : 1 + x = Complex.exp a / z := by
    unfold x
    field_simp
    ring
  have hn : 1 + x ≠ 0 := eq.symm ▸ div_ne_zero (Complex.exp_ne_zero _) hz
  refine ⟨a - Complex.log (1+x), ?_, ?_⟩
  · rw [Complex.exp_sub, Complex.exp_log hn, eq, div_div_eq_mul_div,
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  · rw [sub_right_comm, sub_self, zero_sub, norm_neg]
    refine (Complex.norm_log_one_add_half_le_self (by linarith only [hx,hs])).trans ?_
    linarith only [hr,hx]

def gap (d e : Disk) := plus (plus (mass (diff e.1 d.1)) e.2) d.2
def floorQ (d : Disk) := plus (mass d.1) (neg (times (num 2) d.2))
def closeTest (d e : Disk) (r : Q) :=
  ltQ (times (num 4) (gap d e)) (times (floorQ d) r)

lemma close_iff (d e : Disk) (r : Q) : closeTest d e r = true ↔
    4 * (size (center e - center d) + rad e + rad d) <
      (size (center d) - 2 * rad d) * v r := by
  simp [closeTest, floorQ, gap, center, rad, sub_eq_add_neg]

lemma close_sound {r : Q} (hd : Holds d z) (he : Holds e w)
    (hr : 0 < v r) (hc : closeTest d e r = true) : 2 * ‖w-z‖ < ‖z‖ * v r := by
  have hw : ‖w-z‖ ≤ size (center e - center d) + rad e + rad d := by
    calc
      _ ≤ ‖w-center e‖ + ‖center e-center d‖ + ‖center d-z‖ :=
        (norm_sub_le_norm_sub_add_norm_sub w (center d) z).trans
          (add_le_add (norm_sub_le_norm_sub_add_norm_sub w (center e) (center d)) le_rfl)
      _ ≤ _ := by
        rw [norm_sub_rev (center d) z, add_comm (size _)]
        exact add_le_add (add_le_add he (norm_size _)) hd
  have hlow : size (center d) - 2 * rad d ≤ 2 * ‖z‖ := by
    have h := norm_sub_norm_le (center d) z
    rw [norm_sub_rev] at h
    linarith only [size_norm (center d), h, show ‖z-center d‖ ≤ rad d from hd]
  linarith only [hw, (close_iff d e r).mp hc, mul_le_mul_of_nonneg_right hlow hr.le]

def inverse (b : Bool) (d f : Disk) (q : Q) (j k : ℕ) :=
  piTest q j && (margin b q f && (ltQ (num 0) f.2 && (ltQ f.2 (num 1) &&
    (ready (point f.1) k && closeTest d (expo (point f.1) k) f.2))))

lemma inverse_sound {b : Bool} {f : Disk} {q : Q} {j k : ℕ}
    (hd : Holds d (Complex.exp w)) (hw : Strip b w) (h : inverse b d f q j k = true) :
    Holds f w := by
  simp only [inverse, Bool.and_eq_true, ltQ_spec, v_num, Nat.cast_zero, Nat.cast_one] at h
  obtain ⟨hp,hm,hr,hs,ht,hc⟩ := h
  have he := close_sound hd ((holds_point _).expo_ok ht) hr hc
  obtain ⟨u,hu,hu'⟩ := correction (Complex.exp_ne_zero _) hr hs he
  exact strip_unique (inside (pi_sound hp) hm hu') hw hu ▸ (show Holds f u from hu')

/- The two graphs share the same tags. Derivations only manipulate finite data. -/
def tag (b : Bool) (n : ℕ) := 4*n + (bif b then 4 else 3)

inductive Eval : ℕ → ℂ → Prop
  | leaf : Eval 0 Complex.I
  | exp {n z} : Eval n z → Eval (4*n+1) (Complex.exp z)
  | mul {n m z w} : Eval n z → Eval m w → Eval (4*Nat.pair n m+2) (z*w)
  | inv {n w} (b : Bool) : Eval n (Complex.exp w) → Strip b w → Eval (tag b n) w

inductive Deriv : Entry → Prop
  | leaf : Deriv (0,unitI)
  | exp {n d k} : Deriv (n,d) → ready d k = true → Deriv (4*n+1,expo d k)
  | mul {n m d e} : Deriv (n,d) → Deriv (m,e) → Deriv (4*Nat.pair n m+2,mulD d e)
  | inv {n d b f q j k} : Deriv (n,d) → inverse b d f q j k = true → Deriv (tag b n,f)

lemma tag_bounds (b : Bool) (n : ℕ) : 4*n+3 ≤ tag b n ∧ tag b n ≤ 4*n+4 := by
  cases b <;> simp only [tag, cond_true, cond_false] <;> omega

lemma tag_eq {b c : Bool} {n m : ℕ} (h : tag b n = tag c m) : b = c ∧ n = m := by
  cases b <;> cases c <;> simp [tag] at h ⊢ <;> omega

lemma sound {x : Entry} (hx : Deriv x) : ∀ m z, Eval m z → x.1 = m → Holds x.2 z := by
  induction hx with
  | leaf =>
    intro m z h he
    change 0 = m at he
    cases h with
    | leaf => simp [Holds]
    | exp => omega
    | mul => omega
    | @inv i _ b _ _ => have := tag_bounds b i; omega
  | @exp n d k _ hk ih =>
    intro m z h he
    change 4*n+1 = m at he
    cases h with
    | leaf => omega
    | @exp i _ h => exact (ih _ _ h (by change n = i; omega)).expo_ok hk
    | mul => omega
    | @inv i _ b _ _ => have := tag_bounds b i; omega
  | @mul n m d e _ _ ih jh =>
    intro l z h he
    change 4*Nat.pair n m+2 = l at he
    cases h with
    | leaf => omega
    | exp => omega
    | @mul i j _ _ hi hj =>
      obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp
        (show Nat.pair n m = Nat.pair i j by omega)
      exact (ih _ _ hi rfl).mul (jh _ _ hj rfl)
    | @inv i _ b _ _ => have := tag_bounds b i; omega
  | @inv n d b f q j k _ hk ih =>
    intro l z h he
    change tag b n = l at he
    have := tag_bounds b n
    cases h with
    | leaf => omega
    | exp => omega
    | mul => omega
    | inv c h hw =>
      obtain ⟨rfl,rfl⟩ := tag_eq he
      exact inverse_sound (ih _ _ h rfl) hw hk

/- Convergence is used only to choose finite witnesses. -/
abbrev Lim {α : Type} [TopologicalSpace α] (f : ℕ → α) (x : α) :=
  Tendsto f atTop (𝓝 x)

lemma mesh_lim : Lim (fun k => v (mesh k)) 0 := by
  simpa only [v_mesh] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

lemma from_below (a : ℝ) : ∃ q : ℕ → Q, (∀ k, v (q k) < a) ∧ Lim (fun k => v (q k)) a := by
  choose q hq using fun k => between (sub_lt_self a (mesh_pos k))
  refine ⟨q,fun k => (hq k).2,?_⟩
  have hl : Lim (fun k => a - v (mesh k)) a := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := a)).sub mesh_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun k => (hq k).1.le) (fun k => (hq k).2.le)

lemma gaussian (a : ℂ) : ∃ u : ℕ → G, Lim (fun k => cv (u k)) a := by
  obtain ⟨x,_,hx⟩ := from_below a.re
  obtain ⟨y,_,hy⟩ := from_below a.im
  refine ⟨fun k => (x k,y k),?_⟩
  have t := (Complex.continuous_ofReal.continuousAt.tendsto.comp hx).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hy).mul
      (tendsto_const_nhds (x := Complex.I)))
  have eq (u : G) : (v u.1 : ℂ) + (v u.2 : ℂ) * Complex.I = cv u :=
    Complex.re_add_im (cv u)
  rw [Complex.re_add_im] at t
  exact t.congr (fun k => eq (x k,y k))

lemma center_lim {D : ℕ → Disk} {x : ℕ → ℂ} (hx : Lim x z)
    (hd : ∀ᶠ k in atTop, Holds (D k) (x k)) (hr : Lim (fun k => rad (D k)) 0) :
    Lim (fun k => center (D k)) z := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := hr.add (tendsto_iff_dist_tendsto_zero.mp hx)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hd] with k hk
  refine (dist_triangle _ (x k) _).trans (add_le_add ?_ le_rfl)
  rw [dist_comm, dist_eq_norm]
  exact hk

lemma expo_lim {D : ℕ → Disk} {x : ℕ → ℂ} (hx : Lim x z)
    (hd : ∀ᶠ k in atTop, Holds (D k) (x k)) (hr : Lim (fun k => rad (D k)) 0) :
    (∀ᶠ k in atTop, ready (D k) k = true) ∧
    Lim (fun k => rad (expo (D k) k)) 0 ∧
    Lim (fun k => center (expo (D k) k)) (Complex.exp z) := by
  have ha := center_lim hx hd hr
  have hc : Lim (fun k => v (cap (D k))) (size z) := by
    simpa only [Lim, cap_eq, Function.comp_apply, add_zero] using
      (size_cont.continuousAt.tendsto.comp ha).add hr
  have ok : ∀ᶠ k in atTop, ready (D k) k = true := by
    simp only [ready_iff]
    exact (hc.mul mesh_lim).eventually (gt_mem_nhds (by simp))
  have bound := ((tendsto_const_nhds (x := (2 : ℝ))).mul hc).rexp.mul
    (hr.add ((hc.mul hc).mul mesh_lim))
  rw [mul_zero, add_zero, mul_zero] at bound
  have hs : Lim (fun k => rad (expo (D k) k)) 0 := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound ?_ ?_
    · filter_upwards [hd,ok] with k h ho using (h.expo_ok ho).nn
    · filter_upwards [hd] with k h using expo_bound _ _ h.nn
  refine ⟨ok,hs,center_lim (Complex.continuous_exp.continuousAt.tendsto.comp hx) ?_ hs⟩
  filter_upwards [hd,ok] with k h ho using h.expo_ok ho

lemma point_lim {u : ℕ → G} (hu : Lim (fun k => cv (u k)) z) :
    (∀ᶠ k in atTop, ready (point (u k)) k = true) ∧
    Lim (fun k => rad (expo (point (u k)) k)) 0 ∧
    Lim (fun k => center (expo (point (u k)) k)) (Complex.exp z) :=
  expo_lim (D := fun k => point (u k)) hu (Eventually.of_forall fun _ => holds_point _)
    (by simp only [rad_point]; exact tendsto_const_nhds)

lemma eventually_positive {D : ℕ → Disk} (hr : Lim (fun k => rad (D k)) 0)
    (ha : Lim (fun k => center (D k)) z) (hz : 0 < z.re) :
    ∀ᶠ k in atTop, positive (D k) = true := by
  simp only [positive_iff]
  exact hr.eventually_lt
    (Complex.continuous_re.continuousAt.tendsto.comp ha) hz

lemma pi_complete {q : Q} (h : 0 < v q) (hp : v q < π) : ∃ j, piTest q j = true := by
  have hz : 0 < (Complex.exp (cv (angle q))).re := by
    rw [angle_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  obtain ⟨ok,hr,ha⟩ := point_lim (u := fun _ => angle q) tendsto_const_nhds
  obtain ⟨j,hj,p⟩ := (ok.and (eventually_positive hr ha hz)).exists
  refine ⟨j,?_⟩
  simp only [piTest, Bool.and_eq_true, ltQ_spec, v_num, Nat.cast_zero, Nat.cast_ofNat]
  exact ⟨h,hp.trans Real.pi_lt_four,hj,p⟩

lemma margin_lim {b : Bool} {u : ℕ → G} {q : ℕ → Q} {r : Q}
    (hu : Lim (fun k => cv (u k)) w) (hq : Lim (fun k => v (q k)) π)
    (hl : lower b π < w.im - v r) (hh : w.im + v r < upper b π) :
    ∀ᶠ k in atTop, margin b (q k) (u k,r) = true := by
  have lo : Lim (fun k => lower b (v (q k))) (lower b π) := by
    cases b
    · exact hq.neg
    · exact tendsto_const_nhds
  have hi : Lim (fun k => upper b (v (q k))) (upper b π) := by
    cases b
    · exact hq
    · exact (tendsto_const_nhds (x := (2 : ℝ))).mul hq
  have t := Complex.continuous_im.continuousAt.tendsto.comp hu
  simp only [margin_iff]
  exact (lo.eventually_lt (t.sub tendsto_const_nhds) hl).and
    ((t.add tendsto_const_nhds).eventually_lt hi hh)

lemma close_lim {D E : ℕ → Disk} {r : Q} (hr : 0 < v r) (hz : z ≠ 0)
    (ha : Lim (fun k => center (D k)) z) (hs : Lim (fun k => rad (D k)) 0)
    (hb : Lim (fun k => center (E k)) z) (ht : Lim (fun k => rad (E k)) 0) :
    ∀ᶠ k in atTop, closeTest (D k) (E k) r = true := by
  have hp := (norm_pos_iff.mpr hz).trans_le (norm_size z)
  have left := (tendsto_const_nhds (x := (4 : ℝ))).mul
    (((size_cont.continuousAt.tendsto.comp (hb.sub ha)).add ht).add hs)
  have right := ((size_cont.continuousAt.tendsto.comp ha).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).mul hs)).mul (tendsto_const_nhds (x := v r))
  have zero : size 0 = 0 := by simp [size]
  simp only [close_iff]
  exact left.eventually_lt right (by simpa [zero] using mul_pos hp hr)

def Fine (n : ℕ) := ∀ ε : ℝ, 0 < ε → ∃ d : Disk, Deriv (n,d) ∧ rad d < ε

lemma sequence_of_fine {n : ℕ} (h : Eval n z) (f : Fine n) :
    ∃ D : ℕ → Disk, (∀ k, Deriv (n,D k)) ∧
      Lim (fun k => rad (D k)) 0 ∧ Lim (fun k => center (D k)) z := by
  choose D hd using fun k => f _ (mesh_pos k)
  have ok (k : ℕ) : Holds (D k) z := sound (hd k).1 n z h rfl
  have hr : Lim (fun k => rad (D k)) 0 :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds mesh_lim
      (fun k => (ok k).nn) (fun k => (hd k).2.le)
  exact ⟨D,fun k => (hd k).1,hr,
    center_lim tendsto_const_nhds (Eventually.of_forall ok) hr⟩

lemma fine_exp {n : ℕ} (h : Eval n z) (f : Fine n) : Fine (4*n+1) := by
  obtain ⟨D,hd,hr,_⟩ := sequence_of_fine h f
  have ok (k : ℕ) : Holds (D k) z := sound (hd k) n z h rfl
  obtain ⟨ho,hs,_⟩ := expo_lim (D := D) tendsto_const_nhds (Eventually.of_forall ok) hr
  intro ε hε
  obtain ⟨k,hk,ht⟩ := (ho.and (hs.eventually (gt_mem_nhds hε))).exists
  exact ⟨_,.exp (hd k) hk,ht⟩

lemma fine_mul {n m : ℕ} (h : Eval n z) (g : Eval m w) (f : Fine n) (p : Fine m) :
    Fine (4*Nat.pair n m+2) := by
  obtain ⟨D,hd,hs,ha⟩ := sequence_of_fine h f
  obtain ⟨E,he,ht,hb⟩ := sequence_of_fine g p
  have hr : Lim (fun k => rad (mulD (D k) (E k))) 0 := by
    simpa only [Lim, rad_mul, Function.comp_apply, mul_zero, add_zero] using
      (((size_cont.continuousAt.tendsto.comp ha).add hs).mul ht).add
        ((size_cont.continuousAt.tendsto.comp hb).mul hs)
  intro ε hε
  obtain ⟨k,hk⟩ := (hr.eventually (gt_mem_nhds hε)).exists
  exact ⟨_,.mul (hd k) (he k),hk⟩

lemma fine_inv {n : ℕ} {b : Bool} (h : Eval n (Complex.exp w)) (hw : Strip b w)
    (f : Fine n) : Fine (tag b n) := by
  intro ε hε
  have hmin : 0 < min (min ε 1) (min (w.im - lower b π) (upper b π - w.im)) :=
    lt_min (lt_min hε zero_lt_one) (lt_min (sub_pos.mpr hw.1) (sub_pos.mpr hw.2))
  obtain ⟨r,hr,hr'⟩ := between hmin
  simp only [lt_min_iff] at hr'
  obtain ⟨D,hd,hs,ha⟩ := sequence_of_fine h f
  obtain ⟨u,hu⟩ := gaussian w
  obtain ⟨q,hq,hπ⟩ := from_below π
  obtain ⟨ho,ht,hc⟩ := point_lim hu
  have hm := margin_lim (b := b) (r := r) hu hπ (by linarith [hr'.2.1]) (by linarith [hr'.2.2])
  have he := close_lim hr (Complex.exp_ne_zero w) ha hs hc ht
  obtain ⟨k,hk,hmk,hok,hek⟩ :=
    ((hπ.eventually (lt_mem_nhds Real.pi_pos)).and (hm.and (ho.and he))).exists
  obtain ⟨j,hj⟩ := pi_complete hk (hq k)
  refine ⟨(u k,r),Deriv.inv (b := b) (q := q k) (j := j) (k := k) (hd k) ?_,hr'.1.1⟩
  simp only [inverse, Bool.and_eq_true, ltQ_spec, v_num, Nat.cast_zero, Nat.cast_one]
  exact ⟨hj,hmk,hr,hr'.1.2,hok,hek⟩

lemma fine {n : ℕ} (h : Eval n z) : Fine n := by
  induction h with
  | leaf => exact fun _ hε => ⟨_,.leaf,rad_I.trans_lt hε⟩
  | exp h ih => exact fine_exp h ih
  | mul h g ih jh => exact fine_mul h g ih jh
  | inv b h hw ih => exact fine_inv h hw ih

lemma positive_spec {n : ℕ} (h : Eval n z) :
    (∃ d, Deriv (n,d) ∧ positive d = true) ↔ 0 < z.re := by
  constructor
  · rintro ⟨d,hd,hp⟩
    exact (sound hd n z h rfl).pos hp
  · intro hz
    obtain ⟨D,hd,hr,ha⟩ := sequence_of_fine h (fine h)
    obtain ⟨k,hk⟩ := (eventually_positive hr ha hz).exists
    exact ⟨_,hd k,hk⟩

/- Reverse postfix programs. The first two bits select the rule. The
   remaining fields give the chart, proposed disk and numerical witnesses. -/
abbrev Args := Bool × Disk × Q × ℕ × ℕ
abbrev Instr := Bool × Bool × Args
abbrev Stack := List Entry

def top (s : Stack) := s.head?.getD (0,unitI)
def has (s : Stack) := decide (0 < s.length)
def push (p : Bool) (x : Entry) (s : Stack) : Option Stack :=
  bif p then some (x::s) else none

def checkInv (a : Args) (d : Disk) :=
  inverse a.1 d a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2

def unary (i : Instr) (s : Stack) : Option Stack :=
  let x := top s
  let a := i.2.2
  bif i.2.1 then
    push (has s && checkInv a x.2) (tag a.1 x.1,a.2.1) s.tail
  else
    push (has s && ready x.2 a.2.2.2.2) (4*x.1+1,expo x.2 a.2.2.2.2) s.tail

def binary (s : Stack) : Option Stack :=
  let x := top s
  let y := top s.tail
  push (has s.tail) (4*Nat.pair x.1 y.1+2,mulD x.2 y.2) s.tail.tail

def op (i : Instr) (s : Stack) : Option Stack :=
  bif i.1 then unary i s else
    bif i.2.1 then binary s else some ((0,unitI)::s)

def step (i : Instr) (s : Option Stack) := s.bind (op i)
def run (l : List Instr) := l.foldr step (some [])

def Good (s : Stack) := ∀ x ∈ s, Deriv x

lemma Good.cons {s : Stack} {x : Entry} (h : Good s) (hx : Deriv x) : Good (x::s) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|h'
  · exact hx
  · exact h y h'

lemma Good.top_ok {s : Stack} (h : Good s) : Deriv (top s) := by
  cases s with
  | nil => exact .leaf
  | cons x xs => exact h x (List.mem_cons_self ..)

lemma Good.tail_ok {s : Stack} (h : Good s) : Good s.tail :=
  fun x hx => h x (List.tail_subset s hx)

lemma push_ok {p : Bool} {x : Entry} {s t : Stack} (hs : Good s)
    (hx : p = true → Deriv x) (h : push p x s = some t) : Good t := by
  cases p with
  | false => cases h
  | true =>
    have ht : x::s = t := Option.some.inj h
    exact ht ▸ hs.cons (hx rfl)

lemma unary_ok {i : Instr} {s t : Stack} (hs : Good s) (h : unary i s = some t) :
    Good t := by
  unfold unary at h
  cases hi : i.2.1 <;> rw [hi] at h
  · change push (has s && ready (top s).2 i.2.2.2.2.2.2) _ s.tail = some t at h
    refine push_ok hs.tail_ok ?_ h
    rw [Bool.and_eq_true]
    exact fun hp => .exp hs.top_ok hp.2
  · change push (has s && checkInv i.2.2 (top s).2) _ s.tail = some t at h
    refine push_ok hs.tail_ok ?_ h
    rw [Bool.and_eq_true]
    exact fun hp => .inv (q := i.2.2.2.2.1) (j := i.2.2.2.2.2.1) (k := i.2.2.2.2.2.2)
      hs.top_ok hp.2

lemma op_ok {i : Instr} {s t : Stack} (hs : Good s) (h : op i s = some t) : Good t := by
  rcases i with ⟨_|_,_|_,a⟩
  · exact (Option.some.inj h) ▸ hs.cons .leaf
  · exact push_ok hs.tail_ok.tail_ok (fun _ => .mul hs.top_ok hs.tail_ok.top_ok) h
  · exact unary_ok (i := (true,false,a)) hs h
  · exact unary_ok (i := (true,true,a)) hs h

lemma run_ok {l : List Instr} {s : Stack} (h : run l = some s) : Good s := by
  induction l generalizing s with
  | nil =>
    have he : ([] : Stack) = s := Option.some.inj h
    subst s
    simp [Good]
  | cons i l ih =>
    change (run l).bind (op i) = some s at h
    cases he : run l with
    | none => rw [he] at h; cases h
    | some t =>
      rw [he] at h
      exact op_ok (i := i) (ih he) h

def dummy (k : ℕ) : Args := (false,unitI,num 0,0,k)

lemma compile {x : Entry} (h : Deriv x) :
    ∃ l : List Instr, ∀ s : Stack, l.foldr step (some s) = some (x::s) := by
  induction h with
  | leaf => exact ⟨[(false,false,dummy 0)],fun _ => rfl⟩
  | @exp n d k _ hk ih =>
    obtain ⟨l,hl⟩ := ih
    refine ⟨(true,false,dummy k)::l,fun s => ?_⟩
    rw [List.foldr_cons, hl]
    change push (true && ready d k) _ s = _
    rw [hk]
    rfl
  | mul _ _ ih jh =>
    obtain ⟨l,hl⟩ := ih
    obtain ⟨r,hr⟩ := jh
    refine ⟨(false,true,dummy 0)::(l ++ r),fun s => ?_⟩
    rw [List.foldr_cons, List.foldr_append, hr, hl]
    rfl
  | @inv n d b f q j k _ hk ih =>
    obtain ⟨l,hl⟩ := ih
    refine ⟨(true,true,b,f,q,j,k)::l,fun s => ?_⟩
    rw [List.foldr_cons, hl]
    change push (true && inverse b d f q j k) _ s = _
    rw [hk]
    rfl

open Encodable

def finish (n : ℕ) (s : Stack) :=
  (s.length == 1) && (((top s).1 == n) && positive (top s).2)

def check (p : ℕ × ℕ) : Bool :=
  let l := (@decode (List Instr) _ p.2).getD []
  finish p.1 ((run l).getD [])

lemma check_spec {n : ℕ} : (∃ j, check (n,j) = true) ↔
    ∃ d, Deriv (n,d) ∧ positive d = true := by
  constructor
  · rintro ⟨j,h⟩
    let l := (@decode (List Instr) _ j).getD []
    change finish n ((run l).getD []) = true at h
    cases he : run l with
    | none => rw [he] at h; cases h
    | some s =>
      rw [he] at h
      change finish n s = true at h
      simp only [finish, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨_,hn,hp⟩ := h
      refine ⟨(top s).2,?_,hp⟩
      rw [← hn]
      exact (run_ok he).top_ok
  · rintro ⟨d,hd,hp⟩
    obtain ⟨l,hl⟩ := compile hd
    refine ⟨encode l,?_⟩
    change finish n ((run ((@decode (List Instr) _ (encode l)).getD [])).getD []) = true
    rw [Encodable.encodek]
    change finish n ((l.foldr step (some [])).getD []) = true
    rw [hl]
    change (true && ((n == n) && positive d)) = true
    simp [hp]

/- Primitive recursion on the raw codes. All powers are ordinary folds
   over a natural number. -/
section Computability

variable {α : Type} [Primcodable α]

lemma pr_den : Primrec den :=
  Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)

lemma pr_mesh : Primrec mesh :=
  (Primrec.const 1).pair ((Primrec.const 0).pair Primrec.id)

lemma pr_neg : Primrec neg :=
  (Primrec.fst.comp Primrec.snd).pair (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))

lemma pr_den_prod : Primrec₂ (fun a b : Q => den a * den b - 1) :=
  (Primrec.nat_sub.comp (Primrec.nat_mul.comp (pr_den.comp Primrec.fst)
    (pr_den.comp Primrec.snd)) (Primrec.const 1)).to₂

lemma pr_plus : Primrec₂ plus := by
  have row (f : Q → ℕ) (hf : Primrec f) :
      Primrec (fun p : Q × Q => f p.1 * den p.2 + f p.2 * den p.1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (hf.comp Primrec.fst) (pr_den.comp Primrec.snd))
      (Primrec.nat_mul.comp (hf.comp Primrec.snd) (pr_den.comp Primrec.fst))
  change Primrec (fun p : Q × Q => plus p.1 p.2)
  exact (row _ Primrec.fst).pair ((row _ (Primrec.fst.comp Primrec.snd)).pair
    (pr_den_prod.comp Primrec.fst Primrec.snd))

lemma pr_times : Primrec₂ times := by
  have row (f g : Q → ℕ) (hf : Primrec f) (hg : Primrec g) :
      Primrec (fun p : Q × Q => p.1.1 * f p.2 + p.1.2.1 * g p.2) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (hf.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (hg.comp Primrec.snd))
  change Primrec (fun p : Q × Q => times p.1 p.2)
  have m : Primrec (fun a : Q => a.2.1) := Primrec.fst.comp Primrec.snd
  exact (row _ _ Primrec.fst m).pair ((row _ _ m Primrec.fst).pair
    (pr_den_prod.comp Primrec.fst Primrec.snd))

lemma pr_ltQ : Primrec₂ ltQ := by
  have t : Primrec (fun p : Q × Q => plus p.2 (neg p.1)) :=
    pr_plus.comp Primrec.snd (pr_neg.comp Primrec.fst)
  exact (Primrec.nat_lt.decide.comp (Primrec.fst.comp (Primrec.snd.comp t))
    (Primrec.fst.comp t)).to₂

lemma pr_mag : Primrec mag :=
  Primrec.cond (pr_ltQ.comp Primrec.id (Primrec.const (num 0))) pr_neg Primrec.id

lemma pr_mass : Primrec mass :=
  pr_plus.comp (pr_mag.comp Primrec.fst) (pr_mag.comp Primrec.snd)

lemma pr_diff : Primrec₂ diff := by
  have row (f : G → Q) (hf : Primrec f) :
      Primrec (fun p : G × G => plus (f p.1) (neg (f p.2))) :=
    pr_plus.comp (hf.comp Primrec.fst) (pr_neg.comp (hf.comp Primrec.snd))
  exact ((row _ Primrec.fst).pair (row _ Primrec.snd)).to₂

lemma pr_prod : Primrec₂ prod := by
  have t (f g : G → Q) (hf : Primrec f) (hg : Primrec g) :
      Primrec (fun p : G × G => times (f p.1) (g p.2)) :=
    pr_times.comp (hf.comp Primrec.fst) (hg.comp Primrec.snd)
  exact ((pr_plus.comp (t _ _ Primrec.fst Primrec.fst)
      (pr_neg.comp (t _ _ Primrec.snd Primrec.snd))).pair
    (pr_plus.comp (t _ _ Primrec.fst Primrec.snd) (t _ _ Primrec.snd Primrec.fst))).to₂

lemma pr_power : Primrec₂ power := by
  change Primrec (fun p : G × ℕ => power p.1 p.2)
  exact Primrec.nat_rec' (h := fun (p : G × ℕ) (q : ℕ × G) => prod q.2 p.1)
    Primrec.snd (Primrec.const (num 1,num 0))
    (pr_prod.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).to₂

lemma pr_geom : Primrec₂ geom := by
  change Primrec (fun p : Q × ℕ => geom p.1 p.2)
  exact Primrec.nat_rec' (h := fun (p : Q × ℕ) (q : ℕ × Q) => times q.2 p.1)
    Primrec.snd (Primrec.const (num 1))
    (pr_times.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).to₂

lemma pr_point : Primrec point := Primrec.id.pair (Primrec.const (num 0))

lemma pr_cap : Primrec cap :=
  pr_plus.comp (pr_mass.comp Primrec.fst) Primrec.snd

lemma pr_mulD : Primrec₂ mulD :=
  ((pr_prod.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (pr_plus.comp
      (pr_times.comp (pr_cap.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (pr_times.comp (pr_mass.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst)))).to₂

lemma pr_ready : Primrec₂ ready :=
  (pr_ltQ.comp (pr_times.comp (pr_cap.comp Primrec.fst) (pr_mesh.comp Primrec.snd))
    (Primrec.const (num 1))).to₂

lemma pr_base : Primrec₂ base :=
  ((pr_plus.comp (Primrec.const (num 1))
    (pr_times.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).pair
      (pr_times.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂

lemma pr_width {c s t : α → Q} {n : α → ℕ} (hc : Primrec c) (hs : Primrec s)
    (ht : Primrec t) (hn : Primrec n) :
    Primrec (fun x => width (c x) (s x) (t x) (n x)) :=
  pr_times.comp (pr_geom.comp (pr_plus.comp (Primrec.const (num 1))
    (pr_times.comp (Primrec.const (num 2)) (pr_times.comp hc ht))) hn)
    (pr_plus.comp hs (pr_times.comp (pr_times.comp hc hc) ht))

lemma pr_expo : Primrec₂ expo := by
  have t : Primrec (fun p : Disk × ℕ => mesh p.2) := pr_mesh.comp Primrec.snd
  have n : Primrec (fun p : Disk × ℕ => p.2 + 1) :=
    Primrec.nat_add.comp Primrec.snd (Primrec.const 1)
  exact ((pr_power.comp (pr_base.comp (Primrec.fst.comp Primrec.fst) t) n).pair
    (pr_width (pr_cap.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) t n)).to₂

lemma pr_positive : Primrec positive :=
  pr_ltQ.comp Primrec.snd (Primrec.fst.comp Primrec.fst)

lemma pr_angle : Primrec angle :=
  (Primrec.const (num 0)).pair (pr_times.comp Primrec.id (Primrec.const (mesh 1)))

lemma pr_piTest : Primrec₂ piTest := by
  have t : Primrec (fun p : Q × ℕ => point (angle p.1)) :=
    pr_point.comp (pr_angle.comp Primrec.fst)
  exact (Primrec.and.comp (pr_ltQ.comp (Primrec.const (num 0)) Primrec.fst)
    (Primrec.and.comp (pr_ltQ.comp Primrec.fst (Primrec.const (num 4)))
      (Primrec.and.comp (pr_ready.comp t Primrec.snd)
        (pr_positive.comp (pr_expo.comp t Primrec.snd))))).to₂

lemma pr_margin {b : α → Bool} {q : α → Q} {f : α → Disk}
    (hb : Primrec b) (hq : Primrec q) (hf : Primrec f) :
    Primrec (fun x => margin (b x) (q x) (f x)) := by
  have y := Primrec.snd.comp (Primrec.fst.comp hf)
  have r := Primrec.snd.comp hf
  exact Primrec.and.comp
    (pr_ltQ.comp (Primrec.cond hb (Primrec.const (num 0)) (pr_neg.comp hq))
      (pr_plus.comp y (pr_neg.comp r)))
    (pr_ltQ.comp (pr_plus.comp y r)
      (Primrec.cond hb (pr_times.comp (Primrec.const (num 2)) hq) hq))

lemma pr_gap : Primrec₂ gap :=
  (pr_plus.comp (pr_plus.comp (pr_mass.comp (pr_diff.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.fst.comp Primrec.fst))) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst)).to₂

lemma pr_floorQ : Primrec floorQ :=
  pr_plus.comp (pr_mass.comp Primrec.fst)
    (pr_neg.comp (pr_times.comp (Primrec.const (num 2)) Primrec.snd))

lemma pr_close {d e : α → Disk} {r : α → Q} (hd : Primrec d) (he : Primrec e)
    (hr : Primrec r) : Primrec (fun x => closeTest (d x) (e x) (r x)) :=
  pr_ltQ.comp (pr_times.comp (Primrec.const (num 4)) (pr_gap.comp hd he))
    (pr_times.comp (pr_floorQ.comp hd) hr)

lemma pr_checkInv : Primrec₂ checkInv := by
  have a : Primrec (fun p : Args × Disk => p.1.2) := Primrec.snd.comp Primrec.fst
  have b : Primrec (fun p : Args × Disk => p.1.1) := Primrec.fst.comp Primrec.fst
  have f := Primrec.fst.comp a
  have q := Primrec.fst.comp (Primrec.snd.comp a)
  have t := Primrec.snd.comp (Primrec.snd.comp a)
  have r := Primrec.snd.comp f
  have u := pr_point.comp (Primrec.fst.comp f)
  have k := Primrec.snd.comp t
  exact (Primrec.and.comp (pr_piTest.comp q (Primrec.fst.comp t))
    (Primrec.and.comp (pr_margin b q f)
      (Primrec.and.comp (pr_ltQ.comp (Primrec.const (num 0)) r)
        (Primrec.and.comp (pr_ltQ.comp r (Primrec.const (num 1)))
          (Primrec.and.comp (pr_ready.comp u k)
            (pr_close Primrec.snd (pr_expo.comp u k) r)))))).to₂

lemma pr_top : Primrec top :=
  Primrec.option_getD.comp Primrec.list_head? (Primrec.const (0,unitI))

lemma pr_has : Primrec has :=
  Primrec.nat_lt.decide.comp (Primrec.const 0) Primrec.list_length

lemma pr_push {p : α → Bool} {x : α → Entry} {s : α → Stack}
    (hp : Primrec p) (hx : Primrec x) (hs : Primrec s) :
    Primrec (fun i => push (p i) (x i) (s i)) :=
  Primrec.cond hp (Primrec.option_some.comp (Primrec.list_cons.comp hx hs)) (Primrec.const none)

lemma pr_tag : Primrec₂ tag :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd)
    (Primrec.cond Primrec.fst (Primrec.const 4) (Primrec.const 3))).to₂

lemma pr_unary : Primrec₂ unary := by
  have a : Primrec (fun p : Instr × Stack => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have s : Primrec (fun p : Instr × Stack => p.2) := Primrec.snd
  have n := Primrec.fst.comp (pr_top.comp s)
  have d := Primrec.snd.comp (pr_top.comp s)
  have k := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp a)))
  have tail := Primrec.list_tail.comp s
  have invPush := pr_push (Primrec.and.comp (pr_has.comp s) (pr_checkInv.comp a d))
    ((pr_tag.comp (Primrec.fst.comp a) n).pair (Primrec.fst.comp (Primrec.snd.comp a))) tail
  have expPush := pr_push (Primrec.and.comp (pr_has.comp s) (pr_ready.comp d k))
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) n)
      (Primrec.const 1)).pair (pr_expo.comp d k)) tail
  exact (Primrec.cond (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) invPush expPush).to₂

lemma pr_binary : Primrec binary := by
  have y := pr_top.comp Primrec.list_tail
  have n := Primrec₂.natPair.comp (Primrec.fst.comp pr_top) (Primrec.fst.comp y)
  exact pr_push (pr_has.comp Primrec.list_tail)
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) n) (Primrec.const 2)).pair
      (pr_mulD.comp (Primrec.snd.comp pr_top) (Primrec.snd.comp y)))
    (Primrec.list_tail.comp Primrec.list_tail)

lemma pr_op : Primrec₂ op :=
  (Primrec.cond (Primrec.fst.comp Primrec.fst) (pr_unary.comp Primrec.fst Primrec.snd)
    (Primrec.cond (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (pr_binary.comp Primrec.snd)
      (Primrec.option_some.comp (Primrec.list_cons.comp (Primrec.const (0,unitI))
        Primrec.snd)))).to₂

lemma pr_step : Primrec₂ step := by
  change Primrec (fun p : Instr × Option Stack => p.2.bind (op p.1))
  exact Primrec.option_bind (g := fun (p : Instr × Option Stack) s => op p.1 s)
    Primrec.snd (pr_op.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

lemma pr_run : Primrec run :=
  Primrec.list_foldr (h := fun (_ : List Instr) (q : Instr × Option Stack) => step q.1 q.2)
    Primrec.id (Primrec.const (some []))
    (pr_step.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

lemma pr_finish : Primrec₂ finish := by
  have x : Primrec (fun p : ℕ × Stack => top p.2) := pr_top.comp Primrec.snd
  exact (Primrec.and.comp (Primrec.beq.comp (Primrec.list_length.comp Primrec.snd)
    (Primrec.const 1)) (Primrec.and.comp (Primrec.beq.comp (Primrec.fst.comp x) Primrec.fst)
      (pr_positive.comp (Primrec.snd.comp x)))).to₂

lemma pr_check : Primrec check := by
  have l : Primrec (fun p : ℕ × ℕ => (@decode (List Instr) _ p.2).getD []) :=
    Primrec.option_getD.comp (Primrec.decode.comp Primrec.snd) (Primrec.const [])
  exact pr_finish.comp Primrec.fst (Primrec.option_getD.comp (pr_run.comp l) (Primrec.const []))

end Computability
end

end OMA.R_mo_145299_R1.Disks

open OMA.R_mo_145299_R1.Disks

theorem OMA.solution : OMA.R_mo_145299_R1.H1 := by
  refine ⟨Eval,check,.leaf,fun _ _ => Eval.exp,fun _ _ _ _ => Eval.mul,?_,?_,pr_check,?_⟩
  · rintro n z w h rfl hl hr
    exact Eval.inv false h ⟨hl,hr⟩
  · rintro n z w h rfl hl hr
    exact Eval.inv true h ⟨hl,hr⟩
  · intro n z h
    exact check_spec.trans (positive_spec h)
