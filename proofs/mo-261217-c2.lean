import OMAStatements.S_mo_261217_c2

open OMA.S_mo_261217_c2 Filter Set Topology
noncomputable section

namespace Bailey

/- 从系数的递推式控制收敛，并在收敛区间内逐项求导。
   采用乘法形式的递推，使结论也适用于恒为零的辅助级数。 -/
def Growth (c : ℕ → ℝ) (r : ℝ) : Prop :=
  0 < r ∧ ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 r) ∧ ∀ k, c (k+1) = v k * c k

def S (c : ℕ → ℝ) (x : ℝ) := ∑' k : ℕ, c k * x ^ k
def D (c : ℕ → ℝ) (k : ℕ) := ((k : ℝ) + 1) * c (k+1)

variable {c b : ℕ → ℝ} {r x : ℝ}

lemma linLim (a b : ℝ) :
    Tendsto (fun k : ℕ => (a + k) / (b + k)) atTop (𝓝 1) := by
  simpa using tendsto_add_mul_div_add_mul_atTop_nhds a b 1 (d := 1) one_ne_zero

lemma ratio_next (a b : ℝ) (k : ℕ) :
    ratio a b (k+1) = (a+k)/(b+k) * ratio a b k := by
  simp only [ratio, poch, Finset.prod_range_succ, div_eq_mul_inv, mul_inv_rev]
  ring

lemma ratio_growth (a b : ℝ) : Growth (ratio a b) 1 :=
  ⟨one_pos, _, linLim a b, ratio_next a b⟩

lemma Growth.mul {s : ℝ} (hc : Growth c r) (hb : Growth b s) :
    Growth (fun k => c k * b k) (r*s) := by
  obtain ⟨hr, v, hv, ev⟩ := hc
  obtain ⟨hs, u, hu, eu⟩ := hb
  refine ⟨mul_pos hr hs, _, hv.mul hu, fun k => ?_⟩
  simp only [ev k, eu k]
  ring

lemma Growth.diff (hc : Growth c r) : Growth (D c) r := by
  obtain ⟨hr, v, hv, ev⟩ := hc
  have h := (linLim 2 1).mul (hv.comp (tendsto_add_atTop_nat 1))
  rw [one_mul] at h
  refine ⟨hr, _, h, fun k => ?_⟩
  simp only [D, Function.comp_apply, ev (k+1), Nat.cast_add, Nat.cast_one]
  field_simp
  ring

def aux (c : ℕ → ℝ) (a t : ℝ) (k : ℕ) := t * c k / (a+k)

lemma Growth.auxiliary (hc : Growth c r) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Growth (aux c a t) r := by
  obtain ⟨hr, v, hv, ev⟩ := hc
  have h := (linLim a (a+1)).mul hv
  rw [one_mul] at h
  refine ⟨hr, _, h, fun k => ?_⟩
  simp only [aux, ev k, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

lemma Growth.sum (hc : Growth c r) (hx : r * |x| < 1) :
    HasSum (fun k => c k * x ^ k) (S c x) := by
  obtain ⟨hr, v, hv, ev⟩ := hc
  obtain ⟨q, hq, hq'⟩ := exists_between hx
  have he := hv.abs.mul_const |x|
  rw [abs_of_pos hr] at he
  apply Summable.hasSum
  apply summable_of_ratio_norm_eventually_le hq'
  filter_upwards [he.eventually_lt_const hq] with k hk
  change |v k| * |x| < q at hk
  rw [ev, pow_succ, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_mul, abs_mul]
  exact le_trans (le_of_eq (by ring : _ = |v k| * |x| * (|c k| * |x ^ k|)))
    (mul_le_mul_of_nonneg_right hk.le (by positivity))

lemma S_zero (c : ℕ → ℝ) : S c 0 = c 0 := by
  unfold S
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

lemma Growth.der (hc : Growth c r) (hx : r * |x| < 1) :
    HasDerivAt (S c) (S (D c) x) x := by
  obtain ⟨s, hs, hs'⟩ := exists_between ((lt_div_iff₀' hc.1).mpr hx)
  have sp := lt_of_le_of_lt (abs_nonneg _) hs
  have hds := hc.diff.sum (x := s) (by rw [abs_of_pos sp]; exact (lt_div_iff₀' hc.1).mp hs')
  let g := fun (k : ℕ) (y : ℝ) => c k * ((k : ℝ) * y ^ (k-1))
  have step (y : ℝ) (k : ℕ) : g (k+1) y = D c k * y ^ k := by
    simp only [g, D, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring
  have hbound : Summable (fun k => ‖g k s‖) := by
    rw [← summable_nat_add_iff 1]
    simp only [step]
    exact hds.summable.norm
  have hx' : x ∈ Ioo (-s) s := abs_lt.mp hs
  have hd := hasDerivAt_tsum_of_isPreconnected (g := fun k y => c k * y ^ k)
    (g' := g) hbound isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => (hasDerivAt_pow k y).const_mul (c k))
    (fun k y hy => by
      simp only [g, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos sp]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hy).le _) (abs_nonneg _)) (abs_nonneg _))
    hx' (hc.sum hx).summable hx'
  apply hd.congr_deriv
  apply HasSum.tsum_eq
  rw [← hasSum_nat_add_iff' 1]
  simp only [step, Finset.sum_range_one, show g 0 x = 0 by simp [g], sub_zero]
  exact hc.diff.sum hx

lemma Growth.euler (hc : Growth c r) (hx : r * |x| < 1) :
    HasSum (fun k : ℕ => (k : ℝ) * c k * x ^ k) (x * S (D c) x) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine ((hc.diff.sum hx).mul_left x).congr_fun fun k => ?_
  simp only [Nat.cast_add, Nat.cast_one, D, pow_succ]
  ring

lemma shifted {f g : ℕ → ℝ} {u v : ℝ} (hf : HasSum f u) (hg : HasSum g v)
    (h0 : f 0 = 0) (hs : ∀ k, f (k+1) = x * g k) : u = x * v := by
  apply hf.unique
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, h0, sub_zero]
  exact (hg.mul_left x).congr_fun hs

/- h = α + 1，w = z(1-z)。 -/
def T (h : ℝ) := (h-1)*h
def w (z : ℝ) := z*(1-z)
def d (z : ℝ) := 1-2*z

lemma dw (z : ℝ) : HasDerivAt w (d z) z := by
  apply ((hasDerivAt_id' z).fun_mul ((hasDerivAt_id' z).const_sub 1)).congr_deriv
  unfold d
  ring

lemma dd (z : ℝ) : HasDerivAt d (-2) z :=
  (hasDerivAt_const_mul (x := z) 2).const_sub 1

def G (h m : ℝ) (k : ℕ) := ratio (h-1) m k * ratio h 1 k

lemma G_growth (h m : ℝ) : Growth (G h m) 1 := by
  unfold G
  simpa only [one_mul] using (ratio_growth (h-1) m).mul (ratio_growth h 1)

lemma G_rec (h m : ℝ) (hm : 0 < m) (k : ℕ) :
    (k + m) * D (G h m) k - T h * G h m k =
      (k + 2*h - 1) * k * G h m k := by
  simp only [T, D, G, ratio_next]
  field_simp
  ring

lemma gauss (h m : ℝ) (hm : 0 < m) (hx : 1 * |x| < 1) :
    w x * S (D (D (G h m))) x =
      T h * S (G h m) x - (m - 2*h*x) * S (D (G h m)) x := by
  have g := G_growth h m
  have l := ((g.diff.euler hx).add ((g.diff.sum hx).mul_left m)).sub ((g.sum hx).mul_left (T h))
  have rgt := (g.diff.euler hx).add ((g.diff.sum hx).mul_left (2*h))
  have eq := shifted (x := x) l rgt (by
    have e := G_rec h m hm 0
    simp only [Nat.cast_zero, zero_add, mul_zero, zero_mul, pow_zero, mul_one] at e ⊢
    exact e) (by
    intro k
    have e := G_rec h m hm (k+1)
    simp only [Nat.cast_add, Nat.cast_one, pow_succ] at e ⊢
    unfold D at e ⊢
    push_cast at e ⊢
    linear_combination x * x ^ k * e)
  unfold w
  linear_combination eq

/- 对 Gauss 方程的两组解，记录 f g、f' g、f g'、f' g' 的一阶方程组。
   不在零点除以 w，以保留端点处的正则性。 -/
def Sol (h m n : ℝ) (y i j p : ℝ → ℝ) (z : ℝ) : Prop :=
  ∃ i' j' p' : ℝ,
    HasDerivAt y (i z + j z) z ∧ HasDerivAt i i' z ∧ HasDerivAt j j' z ∧
    HasDerivAt p p' z ∧
    w z * i' = T h * y z - (m - 2*h*z) * i z + w z * p z ∧
    w z * j' = T h * y z - (n - 2*h*z) * j z + w z * p z ∧
    w z * p' = T h * (i z + j z) - 2*h*d z * p z

variable {h m n z : ℝ}

lemma gauss_product (hm : 0 < m) (hn : 0 < n) (he : m+n = 2*h) (hz : 1 * |z| < 1) :
    Sol h m n
      (fun x => S (G h m) x * S (G h n) x)
      (fun x => S (D (G h m)) x * S (G h n) x)
      (fun x => S (G h m) x * S (D (G h n)) x)
      (fun x => S (D (G h m)) x * S (D (G h n)) x) z := by
  have f := (G_growth h m).der hz
  have g := (G_growth h n).der hz
  have f' := (G_growth h m).diff.der hz
  have g' := (G_growth h n).diff.der hz
  refine ⟨_, _, _, f.fun_mul g, f'.fun_mul g, f.fun_mul g', f'.fun_mul g', ?_, ?_, ?_⟩
  · linear_combination S (G h n) z * gauss h m hm hz
  · linear_combination S (G h m) z * gauss h n hn hz
  · unfold d
    linear_combination S (D (G h n)) z * gauss h m hm hz +
      S (D (G h m)) z * gauss h n hn hz -
      S (D (G h m)) z * S (D (G h n)) z * he

/- 将 4 的幂吸收进 ₄F₃ 的系数，使自变量成为 w。 -/
def B (h m n : ℝ) (k : ℕ) :=
  ratio (h-1) (2*h-1) k * ratio h m k * ratio (h-1/2) n k * ratio h 1 k * 4^k

lemma B_growth (h m n : ℝ) : Growth (B h m n) 4 := by
  have four : Growth (fun k => 4 ^ k) 4 :=
    ⟨by norm_num, (fun _ => 4), tendsto_const_nhds, fun k => pow_succ' _ _⟩
  unfold B
  simpa only [one_mul] using ((((ratio_growth (h-1) (2*h-1)).mul (ratio_growth h m)).mul
    (ratio_growth (h-1/2) n)).mul (ratio_growth h 1)).mul four

lemma aux_eq (hc : Growth c r) (hx : r * |x| < 1) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    x * S (D (aux c a t)) x + a * S (aux c a t) x = t * S c x := by
  have g := hc.auxiliary ha t
  apply ((g.euler hx).add ((g.sum hx).mul_left a)).unique
  refine ((hc.sum hx).mul_left t).congr_fun fun k => ?_
  unfold aux
  field_simp
  ring

def R (h m n : ℝ) := aux (D (B h m n)) h (h-m)
def P (h m n : ℝ) := aux (D (B h m n)) (2*h) (T h)

lemma B_rec (hh : 1 < h) (hm : 0 < m) (hn : 0 < n) (he : m+n = 2*h) (k : ℕ) :
    (k + h) * D (B h m n) k + (m-h) * R h m n k - 2*T h * B h m n k =
      (4*(k+h)-2 + 2*T h / (2*h-1+k)) * k * B h m n k := by
  have hh' : 0 < h := by linarith
  have en : n = 2*h-m := by linarith
  have hk : 2*h-1+(k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have recB : (2*h-1+k)*(m+k)*(n+k)*D (B h m n) k =
      4*(h-1+k)*(h+k)^2*(h-1/2+k) * B h m n k := by
    simp only [D, B, ratio_next, pow_succ]
    field_simp [hk]
    ring
  have er : (h+k)*R h m n k = (h-m)*D (B h m n) k := by
    unfold R aux
    field_simp
  have eq : (2*h-1+k) * ((k+h)*D (B h m n) k + (m-h)*R h m n k) =
      4*(h-1+k)*(h+k)*(h-1/2+k) * B h m n k := by
    apply mul_left_cancel₀ (show h+(k : ℝ) ≠ 0 by positivity)
    rw [en] at recB er ⊢
    linear_combination recB + (2*h-1+k)*(m-h)*er
  apply mul_left_cancel₀ hk
  rw [mul_sub, eq]
  conv_rhs => rw [← mul_assoc, ← mul_assoc, mul_add, mul_div_cancel₀ _ hk]
  unfold T
  ring

lemma bailey_eq (hh : 1 < h) (hm : 0 < m) (hn : 0 < n) (he : m+n = 2*h)
    (hx : 4 * |x| < 1) :
    x * (1-4*x) * S (D (D (B h m n))) x +
      (h * (1-4*x) - 2*x) * S (D (B h m n)) x + (m-h) * S (R h m n) x =
        2*T h * S (B h m n) x + 2*x * S (P h m n) x := by
  have bg := B_growth h m n
  have rg : Growth (R h m n) 4 := bg.diff.auxiliary (by linarith) _
  have pg : Growth (P h m n) 4 := bg.diff.auxiliary (by linarith) _
  have l := (((bg.diff.euler hx).add ((bg.diff.sum hx).mul_left h)).add
    ((rg.sum hx).mul_left (m-h))).sub ((bg.sum hx).mul_left (2*T h))
  have rgt := (((bg.diff.euler hx).mul_left 4).add
    ((bg.diff.sum hx).mul_left (4*h+2))).add ((pg.sum hx).mul_left 2)
  have eq := shifted (x := x) l rgt (by
    have e := B_rec hh hm hn he 0
    simp only [Nat.cast_zero, zero_add, mul_zero, zero_mul, pow_zero, mul_one] at e ⊢
    exact e) (by
    intro k
    have e := B_rec hh hm hn he (k+1)
    simp only [Nat.cast_add, Nat.cast_one, pow_succ] at e ⊢
    rw [show 2*h-1+((k : ℝ)+1) = 2*h+k by ring] at e
    unfold P aux
    unfold D at e ⊢
    push_cast at e ⊢
    linear_combination x * x ^ k * e)
  linear_combination eq

/- 对 U(w) = ₄F₃(…;4w)，构造 i+j = d U'，i-j = R，p = P。 -/
lemma bailey_product (hh : 1 < h) (hm : 0 < m) (hn : 0 < n) (he : m+n = 2*h)
    (hz : 4 * |w z| < 1) :
    Sol h m n
      (fun x => S (B h m n) (w x))
      (fun x => (d x * S (D (B h m n)) (w x) + S (R h m n) (w x)) * (1/2))
      (fun x => (d x * S (D (B h m n)) (w x) - S (R h m n) (w x)) * (1/2))
      (fun x => S (P h m n) (w x)) z := by
  have bg := B_growth h m n
  have rg : Growth (R h m n) 4 := bg.diff.auxiliary (by linarith) _
  have pg : Growth (P h m n) 4 := bg.diff.auxiliary (by linarith) _
  have bv := (dd z).fun_mul ((bg.diff.der hz).comp z (dw z))
  have rv := (rg.der hz).comp z (dw z)
  have eq := bailey_eq hh hm hn he hz
  have er : w z * S (D (R h m n)) (w z) + h * S (R h m n) (w z) =
      (h-m) * S (D (B h m n)) (w z) := aux_eq bg.diff hz (by linarith) _
  have ep : w z * S (D (P h m n)) (w z) + 2*h * S (P h m n) (w z) =
      T h * S (D (B h m n)) (w z) := aux_eq bg.diff hz (by linarith) _
  refine ⟨_, _, _, ?_, (bv.fun_add rv).mul_const (1/2), (bv.fun_sub rv).mul_const (1/2),
    (pg.der hz).comp z (dw z), ?_, ?_, ?_⟩
  · apply ((bg.der hz).comp z (dw z)).congr_deriv
    ring
  · simp only [Function.comp_apply, d, w] at eq er ⊢
    linear_combination eq / 2 + (1-2*z)/2 * er
  · simp only [Function.comp_apply, d, w] at eq er ⊢
    linear_combination eq / 2 - (1-2*z)/2 * er +
      ((1-2*z) * S (D (B h m n)) (z*(1-z)) - S (R h m n) (z*(1-z)))/2 * he
  · linear_combination d z * ep

variable {y i j p Y I J Q : ℝ → ℝ}

lemma Sol.sub (u : Sol h m n y i j p z) (v : Sol h m n Y I J Q z) :
    Sol h m n (fun x => y x - Y x) (fun x => i x - I x)
      (fun x => j x - J x) (fun x => p x - Q x) z := by
  obtain ⟨_, _, _, yu, iu, ju, pu, ei, ej, ep⟩ := u
  obtain ⟨_, _, _, yv, iv, jv, pv, fi, fj, fp⟩ := v
  refine ⟨_, _, _, (yu.fun_sub yv).congr_deriv (by ring), iu.fun_sub iv,
    ju.fun_sub jv, pu.fun_sub pv, ?_, ?_, ?_⟩
  · linear_combination ei - fi
  · linear_combination ej - fj
  · linear_combination ep - fp

/- 在 z = 0 处系统有奇点。对两解之差使用加权平方和 E，
   这样只需 y(0) = 0 即有 E(0) = 0。 -/
def energy (y i j p : ℝ → ℝ) (x : ℝ) :=
  y x ^ 2 + w x * (i x ^ 2 + j x ^ 2) + (w x * p x)^2

def rate (h m n z a b c e : ℝ) :=
  2 * (1+T h) * (a+w z*e) * (b+c) +
  (d z - 2*(m-2*h*z)) * b^2 + (d z - 2*(n-2*h*z)) * c^2 -
  2*(2*h-1)*d z*w z*e^2

lemma Sol.energy_der (u : Sol h m n y i j p z) :
    HasDerivAt (energy y i j p) (rate h m n z (y z) (i z) (j z) (p z)) z := by
  obtain ⟨_, _, _, hy, hi, hj, hp, ei, ej, ep⟩ := u
  have e := ((hy.fun_pow 2).fun_add ((dw z).fun_mul
    ((hi.fun_pow 2).fun_add (hj.fun_pow 2)))).fun_add (((dw z).fun_mul hp).fun_pow 2)
  apply e.congr_deriv
  unfold rate
  norm_num
  linear_combination 2 * i z * ei + 2 * j z * ej + 2 * w z * p z * ep

lemma w_nonneg (hz : 0 ≤ z) (hz' : z < 1/2) : 0 ≤ w z :=
  mul_nonneg hz (by linarith)

lemma cross_bound (a b c q t : ℝ) :
    2*t*(a+q)*(b+c) ≤ b^2+c^2 + 4*t^2*(a^2+q^2) := by
  linarith only [sq_nonneg (b-t*(a+q)), sq_nonneg (c-t*(a+q)), sq_nonneg (t*(a-q))]

lemma diag_bound (hh : 1 < h) (hm : 1 ≤ m) (hz : 0 ≤ z) (hz' : z < 1/2) :
    1 + (d z - 2*(m-2*h*z)) ≤ 8*h*w z := by
  have hw : z ≤ 2*w z := by unfold w; nlinarith
  unfold d
  linarith only [hm, hz, mul_le_mul_of_nonneg_left hw (show 0 ≤ h by linarith)]

def C (h : ℝ) := 8*h + 4*(1+T h)^2

lemma rate_bound (hh : 1 < h) (hm : 1 ≤ m) (hn : 1 ≤ n) (hz : 0 ≤ z) (hz' : z < 1/2)
    (a b c e : ℝ) : rate h m n z a b c e ≤
      C h * (a^2 + w z*(b^2+c^2) + (w z*e)^2) := by
  have hw := w_nonneg hz hz'
  have hd : 0 ≤ d z := by unfold d; linarith
  have hh' : 0 ≤ h := by linarith
  have hh'' : 0 ≤ 2*h-1 := by linarith
  have h₁ := mul_le_mul_of_nonneg_right (diag_bound hh hm hz hz') (sq_nonneg b)
  have h₂ := mul_le_mul_of_nonneg_right (diag_bound hh hn hz hz') (sq_nonneg c)
  have h₃ : 0 ≤ 2*(2*h-1)*d z*w z*e^2 := by positivity
  have h₄ : 0 ≤ 8*h*(a^2+(w z*e)^2) := by positivity
  have h₅ : 0 ≤ 4*(1+T h)^2*w z*(b^2+c^2) := by positivity
  unfold rate C
  linarith only [cross_bound a b c (w z*e) (1+T h), h₁, h₂, h₃, h₄, h₅]

lemma zero_of_sol (hh : 1 < h) (hm : 1 ≤ m) (hn : 1 ≤ n) (hz : 0 ≤ z) (hz' : z < 1/2)
    (sol : ∀ x ∈ Icc 0 z, Sol h m n y i j p x) (h0 : y 0 = 0) : y z = 0 := by
  let F := fun x => Real.exp (-C h * x) * energy y i j p x
  have derF (x : ℝ) (hx : x ∈ Icc 0 z) :
      HasDerivAt F (Real.exp (-C h * x) *
        (rate h m n x (y x) (i x) (j x) (p x) - C h * energy y i j p x)) x := by
    apply (((hasDerivAt_const_mul (x := x) (-C h)).exp).fun_mul
      (sol x hx).energy_der).congr_deriv
    ring
  have anti : AntitoneOn F (Icc 0 z) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (derF x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (derF x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Icc 0 z := interior_subset hx
      rw [(derF x hx').deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr
        (rate_bound hh hm hn hx'.1 (lt_of_le_of_lt hx'.2 hz') _ _ _ _))
  have val := anti (left_mem_Icc.mpr hz) (right_mem_Icc.mpr hz) hz
  have fzero : F 0 = 0 := by simp [F, energy, w, h0]
  rw [fzero] at val
  have en : energy y i j p z ≤ 0 :=
    nonpos_of_mul_nonpos_right val (Real.exp_pos _)
  have hw := w_nonneg hz hz'
  have hb : 0 ≤ w z * (i z ^ 2 + j z ^ 2) := by positivity
  unfold energy at en
  nlinarith only [en, hb, sq_nonneg (w z * p z), sq_nonneg (y z)]

lemma series_product (hh : 1 < h) (hm : 1 ≤ m) (hn : 1 ≤ n) (he : m+n = 2*h)
    (hz : 0 ≤ z) (hz' : z < 1/2) :
    S (G h m) z * S (G h n) z = S (B h m n) (w z) := by
  have hm' : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hn' : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hg (x : ℝ) (hx : x ∈ Icc 0 z) : 1 * |x| < 1 := by
    rw [abs_of_nonneg hx.1]
    linarith [hx.2]
  have hb (x : ℝ) (hx : x ∈ Icc 0 z) : 4 * |w x| < 1 := by
    have lt := lt_of_le_of_lt hx.2 hz'
    rw [abs_of_nonneg (w_nonneg hx.1 lt)]
    unfold w
    nlinarith [sq_pos_of_pos (show 0 < 1-2*x by linarith)]
  have eq := zero_of_sol hh hm hn hz hz' (fun x hx =>
    (gauss_product hm' hn' he (hg x hx)).sub
      (bailey_product hh hm' hn' he (hb x hx))) (by simp [w, S_zero, G, B, ratio, poch])
  exact sub_eq_zero.mp eq

lemma product (ha : 0 < x) (hm : 1 ≤ m) (hn : 1 ≤ n) (he : m+n = 2*x+2)
    (hz : 0 ≤ z) (hz' : z < 1/2) :
    F21 x (x+1) m z * F21 x (x+1) n z =
      F43 x (x+1) (x+1/2) (x+1) (2*x+1) m n (4*z*(1-z)) := by
  have eq := series_product (h := x+1) (by linarith) hm hn (by linarith) hz hz'
  unfold G B at eq
  rw [add_sub_cancel_right, show 2*(x+1)-1 = 2*x+1 by ring,
    show x+1-1/2 = x+1/2 by ring] at eq
  refine eq.trans ?_
  unfold S F43 w
  apply tsum_congr
  intro k
  rw [mul_assoc 4 z (1-z), mul_pow (4 : ℝ)]
  ring

end Bailey

theorem OMA.solution : type_of% @OMA.S_mo_261217_c2.main := by
  intro α m n hα hm hn he z hz hz'
  apply Bailey.product _ _ _ he hz.le (by linarith)
  · obtain ⟨j, rfl⟩ := hα
    positivity
  · exact_mod_cast hm
  · exact_mod_cast hn
