import OMAStatements.S_mo_452713_c2

/-!
令 s = 1 - |x|²，a = √(e² + 16t)。取 G 为高斯函数 E 从 0 开始的原函数。
剖面 F 满足 F_s = G(s/a)，F_ss = H，且 F_t = 4H - 4/a。
在速度的第一分量中，压力梯度抵消了时间导数中的空间常数项。
其余各项组成的外力可以用不依赖时间的可积函数控制。
当 e 趋于 0 时，该上界在每个内点趋于 0。另一方面，
t = 3e²/16 时的压力保持为 2x₁。
-/

open MeasureTheory Set Filter Topology Real OMA.S_mo_452713_c2
noncomputable section
namespace Layer

def E (z : ℝ) := Real.exp (-(z ^ 2))
def G (z : ℝ) := ∫ w in (0 : ℝ)..z, E w
def F (a s : ℝ) := s * G (s/a) + a/2 * (E (s/a) - 1)
def H (a s : ℝ) := E (s/a) / a
def A (e t : ℝ) := √(e^2 + 16*t)
def S (x : X) := 1 - rad x
def k (i j : Fin 3) : ℝ := if i = j then 1 else 0
def B (i : Fin 3) (x : X) := x 0 * x i - k i 0 * rad x

-- 速度由径向函数 F 和它对 s 的导数 G 生成，自动满足散度约束。
def V (e a : ℝ) (x : X) (i : Fin 3) :=
  e * (k i 0 * F a (S x) + B i x * G (S x/a))
def U (e t : ℝ) := V e (A e t)
def P (e t : ℝ) (x : X) := e * (4 / A e t) * x 0
def force (e a : ℝ) (x : X) (i : Fin 3) :=
  e * (k i 0 * (10 * G (S x/a) + 4 * S x * H a (S x)) +
       B i x * ((14 - 8 * (S x/a)^2) * H a (S x)))
def W (e t : ℝ) := force e (A e t)

lemma dE (z : ℝ) : HasDerivAt E (-2*z*E z) z := by
  unfold E
  convert ((hasDerivAt_id' z).fun_pow 2).neg.exp using 1 <;> try rfl
  norm_num
  ring!

lemma dG (z : ℝ) : HasDerivAt G (E z) z := by
  have c : Continuous E := by unfold E; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurable.stronglyMeasurableAtFilter) c.continuousAt

lemma smoothG : ContDiff ℝ 2 G := by
  have h : deriv G = E := funext fun z => (dG z).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, h]
  exact ⟨fun z => (dG z).differentiableAt, by simp, by unfold E; fun_prop⟩

lemma contG : Continuous G := smoothG.continuous

lemma posA {e t : ℝ} (he : 0 < e) (ht : 0 ≤ t) : 0 < A e t := by
  unfold A
  positivity

set_option maxHeartbeats 800000 in
lemma regular {e t : ℝ} (he : 0 < e) (ht : 0 ≤ t) (x : X) (i : Fin 3) :
    ContDiffAt ℝ 2 (fun y : ℝ × X => U e y.1 y.2 i) (t, x) ∧
    ContDiffAt ℝ 1 (fun y : ℝ × X => P e y.1 y.2) (t, x) ∧
    ContinuousAt (fun y : ℝ × X => W e y.1 y.2 i) (t, x) := by
  have hn : e^2 + 16*t ≠ 0 := by positivity
  have ha : √(e^2 + 16*t) ≠ 0 := (posA he ht).ne'
  unfold U V P W force F H A B S rad E
  have hg := smoothG
  have hgc := contG
  generalize G = g at hg hgc ⊢
  have hga (z : ℝ) : ContDiffAt ℝ 2 g z := hg.contDiffAt
  refine ⟨?_, ?_, ?_⟩ <;> fun_prop (disch := first | exact hn | exact ha)

lemma dF {a : ℝ} (ha : 0 < a) (s : ℝ) :
    HasDerivAt (F a) (G (s/a)) s := by
  have h := (hasDerivAt_id' s).div_const a
  unfold F
  convert ((hasDerivAt_id' s).fun_mul ((dG _).comp s h)).add
    ((((dE _).comp s h).sub_const 1).const_mul (a/2)) using 1 <;> try rfl
  simp only [Function.comp_apply]
  field_simp
  ring

lemma dH (a s : ℝ) : HasDerivAt (H a) (-2*(s/a)*H a s/a) s := by
  unfold H
  convert ((dE _).comp s ((hasDerivAt_id' s).div_const a)).div_const a using 1 <;> try rfl
  try simp only [Pi.div_apply, Function.comp_apply]
  ring

set_option maxHeartbeats 800000 in
lemma dt {e t : ℝ} (he : 0 < e) (ht : 0 ≤ t) (x : X) (i : Fin 3) :
    deriv (fun r => U e r x i) t =
    e * (k i 0 * (4 * H (A e t) (S x) - 4/A e t) -
      B i x * (8*(S x/A e t)*H (A e t) (S x)/A e t)) := by
  have ha := posA he ht
  have da : HasDerivAt (A e) (8/A e t) t := by
    unfold A
    convert (((hasDerivAt_id' t).const_mul 16).const_add (e^2)).sqrt
      (by dsimp; positivity) using 1
    try simp only [Pi.div_apply, Function.comp_apply]
    ring
  have dz := (hasDerivAt_const t (S x)).div da ha.ne'
  have dg := (dG _).comp t dz
  have df := (dg.const_mul (S x)).add
    ((da.div_const 2).fun_mul (((dE _).comp t dz).sub_const 1))
  unfold U V F H
  refine Eq.trans (((df.const_mul (k i 0)).add (dg.const_mul (B i x))).const_mul e).deriv ?_
  try simp only [Pi.div_apply, Function.comp_apply]
  field_simp
  ring

def line (x : X) (j : Fin 3) (h : ℝ) := x + h • (Pi.single j 1 : X)
@[simp] lemma line_zero (x : X) (j : Fin 3) : line x j 0 = x := by simp [line]

lemma dx (x : X) (j i : Fin 3) :
    HasDerivAt (fun h => line x j h i) (k i j) 0 := by
  simpa [line, Pi.single_apply, k, eq_comm] using
    (((hasDerivAt_id' (0 : ℝ)).mul_const (k i j)).const_add (x i))

lemma dr (x : X) (j : Fin 3) :
    HasDerivAt (fun h => rad (line x j h)) (2*x j) 0 := by
  convert (((dx x j 0).fun_pow 2).add ((dx x j 1).fun_pow 2)).add
    ((dx x j 2).fun_pow 2) using 1 <;> try rfl
  fin_cases j <;> simp +decide [k]

lemma ds (x : X) (j : Fin 3) :
    HasDerivAt (fun h => S (line x j h)) (-2*x j) 0 := by
  simpa [neg_mul] using! (dr x j).const_sub 1

def b (i j : Fin 3) (x : X) :=
  k 0 j * x i + x 0 * k i j - k i 0 * (2*x j)
def l (i j : Fin 3) (x : X) := k i 0 * (-2*x j) + b i j x

lemma dbig (x : X) (j i : Fin 3) :
    HasDerivAt (fun h => B i (line x j h)) (b i j x) 0 := by
  simpa only [line_zero, b] using!
    ((dx x j 0).fun_mul (dx x j i)).sub ((dr x j).const_mul (k i 0))

lemma dl (x : X) (j i : Fin 3) :
    HasDerivAt (fun h => l i j (line x j h)) (2*k 0 j*k i j - 4*k i 0) 0 := by
  convert (((dx x j j).const_mul (-2)).const_mul (k i 0)).add
    ((((dx x j i).const_mul (k 0 j)).add ((dx x j 0).mul_const (k i j))).sub
      (((dx x j j).const_mul 2).const_mul (k i 0))) using 1 <;> try rfl
  rw [show k j j = 1 by simp [k]]
  ring

def J (e a : ℝ) (i j : Fin 3) (x : X) :=
  e * (l i j x * G (S x/a) + B i x * (-2*x j) * H a (S x))

lemma grad (e : ℝ) {a : ℝ} (ha : 0 < a) (i j : Fin 3) :
    D j (fun y => V e a y i) = J e a i j := by
  funext x
  have df := (dF ha _).comp 0 (ds x j)
  have dg := (dG _).comp 0 ((ds x j).div_const a)
  unfold D
  refine Eq.trans (((df.const_mul (k i 0)).add
    ((dbig x j i).fun_mul dg)).const_mul e).deriv ?_
  simp only [J, l, H, Function.comp_apply, line_zero]
  ring

set_option maxHeartbeats 800000 in
lemma second (e a : ℝ) (i j : Fin 3) (x : X) :
    D j (J e a i j) x =
    e * ((2*k 0 j*k i j - 4*k i 0) * G (S x/a) +
      (l i j x * (-2*x j) + b i j x * (-2*x j) - 2*B i x) * H a (S x) -
      8*B i x * (x j)^2 * (S x/a) * H a (S x)/a) := by
  have dh := (dH a _).comp 0 (ds x j)
  have dg := (dG _).comp 0 ((ds x j).div_const a)
  unfold D
  refine Eq.trans ((((dl x j i).fun_mul dg).add
    (((dbig x j i).fun_mul ((dx x j j).const_mul (-2))).fun_mul dh)).const_mul e).deriv ?_
  simp only [Function.comp_apply, line_zero, H, show k j j = 1 by simp [k]]
  ring

lemma divZero (e : ℝ) {a : ℝ} (ha : 0 < a) (x : X) :
    (∑ i, D i (fun y => V e a y i) x) = 0 := by
  simp only [grad e ha, Fin.sum_univ_three, J, l, b, B, rad]
  simp +decide [k]
  ring

set_option maxHeartbeats 800000 in
lemma lap (e : ℝ) {a : ℝ} (ha : 0 < a) (x : X) (i : Fin 3) :
    (∑ j, D j (D j (fun y => V e a y i)) x) =
    e * (k i 0 * (-10*G (S x/a) + 4*rad x * H a (S x)) +
      B i x * (-14*H a (S x) - 8*rad x * (S x/a)*H a (S x)/a)) := by
  simp only [grad e ha, second, Fin.sum_univ_three, l, b, B, rad]
  fin_cases i <;> simp +decide [k] <;> ring

set_option maxHeartbeats 800000 in
lemma momentum {e t : ℝ} (he : 0 < e) (ht : 0 ≤ t) (x : X) (i : Fin 3) :
    deriv (fun r => U e r x i) t + D i (P e t) x =
    (∑ j, D j (D j (fun y => U e t y i)) x) + W e t x i := by
  have dp : D i (P e t) x = e * (4/A e t) * k 0 i :=
    ((dx x i 0).const_mul _).deriv
  rw [dt he ht, dp, U, lap e (posA he ht), show k 0 i = k i 0 by simp [k, eq_comm]]
  unfold W force S
  ring

lemma openBall : IsOpen Ω := isOpen_lt (by unfold rad; fun_prop) continuous_const

lemma normalized (e t : ℝ) : (∫ x in Ω, P e t x) = 0 := by
  let g := Ω.indicator (P e t)
  have odd : (fun x => g (-x)) = fun x => -g x := by
    funext x
    have hm : -x ∈ Ω ↔ x ∈ Ω := by simp [Ω, rad]
    by_cases hx : x ∈ Ω
    · simp [g, hx, hm.mpr hx, P]
    · simp [g, hx, mt hm.mp hx]
  have h := integral_neg_eq_self g volume
  rw [odd, integral_neg] at h
  rw [← integral_indicator openBall.measurableSet]
  change (∫ x, g x) = 0
  linarith

lemma system {e : ℝ} (he : 0 < e) : stokes (U e) (P e) (W e) := by
  refine ⟨?_, ?_, ?_, fun t _ => normalized e t⟩
  · intro t ht x _
    exact ⟨fun i => (regular he ht.1 x i).1, (regular he ht.1 x 0).2.1,
      fun i => (regular he ht.1 x i).2.2⟩
  · intro t _ x hx
    funext i
    simp [U, V, F, S, hx, E, G]
  · intro t ht x _
    exact ⟨divZero e (posA he ht.1.le) x, momentum he ht.1.le x⟩

lemma coord {x : X} (hx : x ∈ Ω) (i : Fin 3) : |x i| ≤ 1 := by
  change rad x < 1 at hx
  unfold rad at hx
  rw [abs_le]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl <;> constructor <;>
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

lemma box : Ω ⊆ Icc (fun _ : Fin 3 => (-1 : ℝ)) (fun _ => 1) := by
  intro x hx
  exact ⟨fun i => (abs_le.mp (coord hx i)).1, fun i => (abs_le.mp (coord hx i)).2⟩

lemma integr {g : X → ℝ} (hg : Continuous g) : IntegrableOn g Ω :=
  (hg.continuousOn.integrableOn_Icc).mono_set box

def c := ∫ x in Ω, |2*x 0|

lemma cpos : 0 < c := by
  unfold c
  apply (integral_pos_iff_support_of_nonneg (fun x => abs_nonneg _)
    (integr (by fun_prop))).mpr
  rw [Measure.restrict_apply (measurableSet_support (by fun_prop))]
  apply IsOpen.measure_pos
  · exact (isOpen_ne_fun (by fun_prop) continuous_const).inter openBall
  · exact ⟨fun _ => 1/2, by norm_num [Function.mem_support, Ω, rad]⟩

lemma large {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    ∃ t ∈ Ioo (0 : ℝ) 1, c ≤ ∫ x in Ω, |P e t x| := by
  refine ⟨3*e^2/16, ⟨by positivity, by nlinarith⟩, ?_⟩
  have ha : A e (3*e^2/16) = 2*e := by
    unfold A
    rw [show e^2 + 16*(3*e^2/16) = (2*e)^2 by ring, Real.sqrt_sq (by positivity)]
  have h : e * (4 / A e (3*e^2/16)) = 2 := by rw [ha]; field_simp; ring
  simp [P, h, c]

-- 高斯剖面的统一估计。分母 e + s 在固定的内点处有正下界。
def K : ℝ := ∫ z : ℝ, ‖E z‖
lemma Kpos : 0 ≤ K := integral_nonneg fun _ => norm_nonneg _

lemma boundG {z : ℝ} (hz : 0 ≤ z) : |G z| ≤ K := by
  have hE : Integrable E := by
    simpa [E] using! (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1))
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hz).trans ?_
  rw [intervalIntegral.integral_of_le hz]
  exact setIntegral_le_integral hE.norm (Eventually.of_forall fun _ => norm_nonneg _)

lemma gaussian (z : ℝ) : (1 + z^2)^2 * E z ≤ 4 := by
  unfold E
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h := Real.add_one_le_exp (z^2 / 2)
  have h2 : (1 + z^2)^2 ≤ (2 * Real.exp (z^2/2))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves] at h2
  norm_num at h2
  exact h2

def rate (e : ℝ) (x : X) := e * (K+1) + 8 * (e / (e + max (S x) 0))

lemma spos {x : X} (hx : x ∈ Ω) : 0 < S x := sub_pos.mpr hx
lemma sle {x : X} : S x ≤ 1 := sub_le_self _ (by unfold rad; positivity)

lemma layerBound {e a s : ℝ} (he : 0 < e) (ha : e ≤ a) (hs : 0 ≤ s) :
    e * ((1 + (s/a)^2) * H a s) ≤ 8 * (e / (e + s)) := by
  have ha' := he.trans_le ha
  have h : e+s ≤ a*(2*(1+(s/a)^2)) := by
    calc
      _ ≤ a * (1 + s/a) := by
        rw [mul_add, mul_one, mul_div_cancel₀ _ ha'.ne']
        linarith
      _ ≤ _ := by
        gcongr
        nlinarith [sq_nonneg (s/a-1)]
  have hp : 0 < H a s := by unfold H E; positivity
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ ≤ e * ((1+(s/a)^2)*H a s) * (a*(2*(1+(s/a)^2))) := by gcongr
    _ = 2 * e * ((1+(s/a)^2)^2*E (s/a)) := by unfold H; field_simp
    _ ≤ 8*e := by nlinarith [mul_le_mul_of_nonneg_left (gaussian (s/a)) he.le]

lemma basic {e a : ℝ} {x : X} (he : 0 < e) (ha : e ≤ a) (hx : x ∈ Ω) :
    e ≤ rate e x ∧ e * |G (S x/a)| ≤ rate e x ∧
    e * |H a (S x)| ≤ rate e x ∧
    e * ((S x/a)^2 * |H a (S x)|) ≤ rate e x := by
  have hs := spos hx
  have ha' := he.trans_le ha
  have hp : 0 < H a (S x) := by unfold H E; positivity
  have hg := mul_le_mul_of_nonneg_left (boundG (show 0 ≤ S x/a by positivity)) he.le
  have hl := layerBound he ha hs.le
  have hk := Kpos
  unfold rate
  rw [max_eq_left hs.le, abs_of_pos hp]
  have hq : 0 ≤ e / (e + S x) := by positivity
  have h1 : 0 ≤ e * ((S x/a)^2 * H a (S x)) := by positivity
  have h2 : 0 ≤ e * H a (S x) := by positivity
  have h3 := mul_nonneg he.le hk
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma boundK (i j : Fin 3) : |k i j| ≤ 1 := by
  unfold k
  split <;> norm_num

lemma boundB {x : X} (hx : x ∈ Ω) (i : Fin 3) : |B i x| ≤ 2 := by
  have hr : |rad x| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ rad x by unfold rad; positivity)]
    exact le_of_lt hx
  unfold B
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ 1*1 + 1*1 := by gcongr <;> first | exact coord hx _ | exact boundK _ _
    _ = (2 : ℝ) := by norm_num

lemma boundL {x : X} (hx : x ∈ Ω) (i j : Fin 3) : |l i j x| ≤ 6 := by
  unfold l b
  refine (abs_add_le _ _).trans ((add_le_add le_rfl
    ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl))).trans ?_)
  norm_num [abs_mul, abs_neg]
  calc
    _ ≤ 1*(2*1) + (1*1+1*1+1*(2*1)) := by
      gcongr <;> first | exact coord hx _ | exact boundK _ _
    _ = (6 : ℝ) := by norm_num

lemma boundV {e a : ℝ} {x : X} (he : 0 < e) (ha : e ≤ a) (ha5 : a ≤ 5)
    (hx : x ∈ Ω) (i : Fin 3) : |V e a x i| ≤ 6 * rate e x := by
  have hs : |S x| ≤ 1 := by rw [abs_of_pos (spos hx)]; exact sle
  have hE : |E (S x/a) - 1| ≤ 1 := by
    unfold E
    rw [abs_le]
    constructor
    · linarith [Real.exp_pos (-((S x/a)^2))]
    · linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg (S x/a)))]
  have hf : |F a (S x)| ≤ 1 * |G (S x/a)| + 5/2 * 1 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < a/2 by linarith)]
    gcongr
  obtain ⟨hm,hg,_⟩ := basic he ha hx
  unfold V
  rw [abs_mul, abs_of_pos he]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) he.le).trans ?_
  rw [abs_mul, abs_mul]
  calc
    _ ≤ e * (1*(1 * |G (S x/a)| + 5/2 * 1) + 2 * |G (S x/a)|) := by
      gcongr <;> first | exact boundK _ _ | exact boundB hx _
    _ ≤ _ := by linarith

lemma boundJ {e a : ℝ} {x : X} (he : 0 < e) (ha : e ≤ a)
    (hx : x ∈ Ω) (i j : Fin 3) : |J e a i j x| ≤ 10 * rate e x := by
  obtain ⟨_,hg,hh,_⟩ := basic he ha hx
  unfold J
  rw [abs_mul, abs_of_pos he]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) he.le).trans ?_
  norm_num [abs_mul, abs_neg]
  calc
    _ ≤ e * (6 * |G (S x/a)| + 2 * (2*1) * |H a (S x)|) := by
      gcongr <;> first | exact boundL hx _ _ | exact boundB hx _ | exact coord hx _
    _ ≤ _ := by linarith

lemma boundW {e a : ℝ} {x : X} (he : 0 < e) (ha : e ≤ a)
    (hx : x ∈ Ω) (i : Fin 3) : |force e a x i| ≤ 58 * rate e x := by
  obtain ⟨_,hg,hh,hz⟩ := basic he ha hx
  have hs : |S x| ≤ 1 := by rw [abs_of_pos (spos hx)]; exact sle
  have h1 : |10 * G (S x/a) + 4 * S x * H a (S x)| ≤
      10 * |G (S x/a)| + 4 * 1 * |H a (S x)| := by
    refine (abs_add_le _ _).trans ?_
    norm_num [abs_mul]
    gcongr
    linarith
  have h2 : |14 - 8 * (S x/a)^2| ≤ 14 + 8 * (S x/a)^2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 14), abs_of_nonneg (by positivity)]
  unfold force
  rw [abs_mul, abs_of_pos he]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) he.le).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  calc
    _ ≤ e * (1 * (10 * |G (S x/a)| + 4 * 1 * |H a (S x)|) +
        2 * ((14 + 8 * (S x/a)^2) * |H a (S x)|)) := by
      gcongr <;> first | exact boundK _ _ | exact boundB hx _
    _ ≤ _ := by linarith

lemma contRate {e : ℝ} (he : 0 < e) : Continuous (rate e) := by
  unfold rate S rad
  fun_prop (disch := intros; positivity)

def total (e : ℝ) := ∫ x in Ω, 174 * rate e x

set_option maxHeartbeats 800000 in
lemma small : Tendsto total (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have hq : ∀ᶠ e : ℝ in 𝓝[>] 0, e < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hk := Kpos
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict Ω) (l := 𝓝[>] (0 : ℝ))
    (F := fun e x => 174 * rate e x) (f := fun _ => (0 : ℝ))
    (fun _ => 174 * ((K+1) + 8))
  have hi : Integrable (fun _ : X => 174 * ((K+1) + 8)) (volume.restrict Ω) :=
    integr continuous_const
  have h0 : (∫ _ : X in Ω, (0 : ℝ)) = 0 := by simp
  suffices h' : Tendsto total (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : X in Ω, (0 : ℝ))) by simpa only [h0] using h'
  refine h ?_ ?_ hi ?_
  · filter_upwards [hp] with e he
    exact (continuous_const.mul (contRate he)).aestronglyMeasurable
  · filter_upwards [hp, hq] with e he he1
    refine Eventually.of_forall fun x => ?_
    have hs : 0 ≤ max (S x) 0 := le_max_right _ _
    have hf : e / (e + max (S x) 0) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold rate; positivity)]
    unfold rate
    nlinarith

  · filter_upwards [ae_restrict_mem openBall.measurableSet] with x hx
    have hS : (0 : ℝ) + max (S x) 0 ≠ 0 := by
      rw [zero_add, max_eq_left (spos hx).le]; exact (spos hx).ne'
    have ht : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa [rate] using (((ht.mul_const (K+1)).add
      ((ht.div (ht.add_const (max (S x) 0)) hS).const_mul 8)).const_mul 174)

def C : ℝ := (10*(K+10))^2

lemma powerBound {v p : ℝ} (hv : |v| ≤ 10*(K+10)) (hp : 1 ≤ p) (hp3 : p ≤ 3) :
    |v| ^ p ≤ |v| * C := by
  have hk := Kpos
  have hm : 1 ≤ 10*(K+10) := by linarith
  have hq : 0 ≤ p - 1 := by linarith
  have ht : p - 1 ≤ 2 := by linarith
  calc
    _ = |v| ^ ((1 : ℝ) + (p-1)) := by rw [show (1 : ℝ) + (p-1) = p by ring]
    _ = |v| * |v| ^ (p-1) := by
      rw [Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num) hq, Real.rpow_one]
    _ ≤ |v| * (10*(K+10)) ^ (p-1) := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hv hq) (abs_nonneg _)
    _ ≤ |v| * (10*(K+10)) ^ (2 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm ht) (abs_nonneg _)
    _ = _ := by rw [Real.rpow_two]; rfl

lemma rateBound {e : ℝ} (he : 0 < e) (he1 : e < 1) (x : X) : rate e x ≤ K+10 := by
  have hk := Kpos
  have hs : 0 ≤ max (S x) 0 := le_max_right _ _
  have hf : e / (e + max (S x) 0) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  unfold rate
  nlinarith

set_option maxHeartbeats 800000 in
lemma estimates {e t : ℝ} (he : 0 < e) (he1 : e < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    L1 (W e t) ≤ total e ∧ ∀ p ∈ Ico (1 : ℝ) (3/2),
      velocitySize p (U e t) ≤ C * total e := by
  have ha := posA he ht.1
  have hsq : A e t ^ 2 = e^2 + 16*t := Real.sq_sqrt (by nlinarith [ht.1])
  have heA : e ≤ A e t := by nlinarith [ht.1]
  have ha5 : A e t ≤ 5 := by nlinarith [ht.2]
  have hint : IntegrableOn (fun x => 174 * rate e x) Ω :=
    integr (continuous_const.mul (contRate he))
  constructor
  · unfold L1 W
    refine setIntegral_mono_on (integr ?_) hint openBall.measurableSet ?_
    · unfold force H B S rad E
      have hg := contG
      generalize G = g at hg ⊢
      fun_prop
    · intro x hx
      calc
        _ ≤ ∑ _i : Fin 3, 58 * rate e x :=
          Finset.sum_le_sum fun i _ => boundW he heA hx i
        _ ≤ _ := by simp only [Fin.sum_univ_three]; linarith
  · intro p hp
    have hp1 := hp.1
    have hp2 := hp.2
    unfold velocitySize U total
    rw [← integral_const_mul]
    simp only [grad e ha]
    refine setIntegral_mono_on (integr ?_) (hint.const_mul C) openBall.measurableSet ?_
    · unfold V F J H B l b S rad E
      have hg := contG
      generalize G = g at hg ⊢
      fun_prop (disch := first | left; positivity | positivity | linarith)
    · intro x hx
      have hm := (basic he heA hx).1
      have hr := rateBound he he1 x
      have hc : 0 ≤ C := sq_nonneg _
      have ht' : 0 ≤ rate e x * C := mul_nonneg (he.le.trans hm) hc
      have hv (i : Fin 3) (q : ℝ) (hq : 1 ≤ q) (hq3 : q ≤ 3) :
          |V e (A e t) x i| ^ q ≤ 6 * rate e x * C := by
        have h := boundV he heA ha5 hx i
        exact (powerBound (h.trans (by linarith)) hq hq3).trans
          (mul_le_mul_of_nonneg_right h hc)
      have hj (i j : Fin 3) : |J e (A e t) i j x| ^ p ≤ 10 * rate e x * C := by
        have h := boundJ he heA hx i j
        exact (powerBound (h.trans (by linarith)) hp1 (by linarith)).trans
          (mul_le_mul_of_nonneg_right h hc)
      calc
        _ ≤ ∑ _i : Fin 3, (6 * rate e x * C + 6 * rate e x * C +
              ∑ _j : Fin 3, 10 * rate e x * C) :=
          Finset.sum_le_sum fun i _ => add_le_add
            (add_le_add (hv i p hp1 (by linarith)) (hv i (2*p) (by linarith) (by linarith)))
            (Finset.sum_le_sum fun j _ => hj i j)
        _ ≤ _ := by simp only [Fin.sum_univ_three]; linarith

end Layer

open Layer

theorem OMA.solution : type_of% @OMA.S_mo_452713_c2.main := by
  refine ⟨c, cpos, ?_⟩
  intro η hη
  have ht : Tendsto (fun e => C * total e) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using small.const_mul C
  have hsmall := (small.eventually (gt_mem_nhds hη)).and (ht.eventually (gt_mem_nhds hη))
  have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have hq : ∀ᶠ e : ℝ in 𝓝[>] 0, e < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨e, he, he1, hm⟩ := (hp.and (hq.and hsmall)).exists
  refine ⟨U e, P e, W e, system he, ?_, large he he1⟩
  intro t ht
  have h := estimates he he1 ht
  exact ⟨h.1.trans_lt hm.1, fun p hp => (h.2 p hp).trans_lt hm.2⟩

end

