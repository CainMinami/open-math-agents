import OMAStatements.S_oeis_a321941_c2

open PowerSeries OMA.S_oeis_a321941_c2
noncomputable section

namespace Expansion

abbrev R := PowerSeries ℚ
def g : R := 1 + 64 * X
def tail (f : R) : R := mk fun i => coeff (i + 1) f

lemma splitF (f : R) : f = X * tail f + C (constantCoeff f) :=
  eq_X_mul_shift_add_const f

lemma split0 {f : R} (h : constantCoeff f = 0) : f = X * tail f := by
  simpa only [h, map_zero, add_zero] using splitF f

@[simp] lemma ct_g : constantCoeff g = 1 := by simp [g]
@[simp] lemma ct_r : constantCoeff rootFactor = 1 := by simp [rootFactor]
@[simp] lemma ct_v : constantCoeff g⁻¹ = 1 := by simp [constantCoeff_inv]
lemma gv : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)

lemma root_sq : rootFactor ^ 2 = g := by
  have h := congrArg (rescale (-16 : ℚ))
    (congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one)
  simp only [map_add, map_mul, map_pow, map_one, map_X, rescale_X, map_neg, map_ofNat] at h
  change H ^ 2 * (-(16 : R) * X) + 1 = H at h
  unfold rootFactor g
  linear_combination -64 * X * h

lemma SX : S X = X * g⁻¹ := substAlgHom_X _
lemma SC (a : ℚ) : S (C a) = C a := by
  rw [C_eq_algebraMap, AlgHom.commutes]

@[simp] lemma ct_S (f : R) : constantCoeff (S f) = constantCoeff f := by
  conv_lhs => rw [splitF f, map_add, map_mul, SX, SC]
  simp

@[simp] lemma ct_T (f : R) : constantCoeff (T f) = constantCoeff f := by simp [T]

lemma coeff1_S (f : R) : coeff 1 (S f) = coeff 1 f := by
  rw [splitF f, map_add, map_mul, SX, SC, mul_assoc]
  simp only [map_add, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, map_mul,
    ct_v, ct_S, one_mul]

/- 平移不变的形式幂级数只能是常数。消去常数项后，每除以一次 X，
   方程右边就多出一个 g 因子。 -/
lemma zero_const (f : R) (k : ℕ) (hk : k ≠ 0) (hf : S f = g^k * f) :
    constantCoeff f = 0 := by
  have h := congrArg (coeff 1) hf
  have hg : coeff 1 g = 64 := by
    rw [show g = 1 + X * 64 from by unfold g; ring]
    simp [map_ofNat]
  rw [coeff1_S, coeff_one_mul, coeff_one_pow, hg, ct_g, one_pow, map_pow, ct_g,
    one_pow, mul_one, mul_one] at h
  have hz : (k : ℚ) * 64 * constantCoeff f = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

lemma no_fixed (f : R) (k : ℕ) (hk : k ≠ 0) (hf : S f = g^k * f) :
    f = 0 := by
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  induction n generalizing f k with
  | zero => exact (coeff_zero_eq_constantCoeff_apply f).trans (zero_const f k hk hf)
  | succ n ih =>
      have hc := zero_const f k hk hf
      have he : S (tail f) = g^(k + 1) * tail f := by
        rw [split0 hc, map_mul, SX] at hf
        apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
        rw [pow_succ]
        linear_combination g * hf - X * S (tail f) * gv
      rw [split0 hc, coeff_succ_X_mul]
      exact ih _ _ (Nat.succ_ne_zero _) he

lemma fixed (f : R) (hf : S f = f) : f = C (constantCoeff f) := by
  have h : S (tail f) = g^1 * tail f := by
    rw [splitF f, map_add, map_mul, SX, SC] at hf
    apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
    rw [pow_one]
    linear_combination g * hf - X * S (tail f) * gv
  simpa only [no_fixed _ _ one_ne_zero h, mul_zero, zero_add] using splitF f

lemma T_mul (a f : R) : T (a * f) = S a * T f := by
  unfold T
  rw [map_mul]
  ring

lemma T_sub (a f : R) : T (a - f) = T a - T f := by
  simp [T, mul_sub]

lemma transfer (P Q : R) : g * S (Q^2 - P * T P) = (T Q)^2 - T P * T (T P) := by
  rw [map_sub, map_pow, map_mul, ← root_sq]
  unfold T
  ring

/-- 去掉常数项并除以 32 X 的平移差。 -/
def E (f : R) : R := C (1/32 : ℚ) * tail (g⁻¹ * T f - f)

lemma E_eq (f : R) : g⁻¹ * T f = f + 32 * X * E f := by
  have h : (32 : R) * C (1/32 : ℚ) = 1 := by
    rw [← map_ofNat (C (R := ℚ)) 32, ← map_mul]
    norm_num
  have he := split0 (f := g⁻¹ * T f - f) (by simp)
  unfold E
  linear_combination he - X * tail (g⁻¹ * T f - f) * h

lemma TX (f : R) : T (X * f) = X * f + 32 * X^2 * E f := by
  rw [T_mul, SX, mul_assoc, E_eq]
  ring

lemma nz (n : ℕ) [NeZero n] : (n : R) ≠ 0 := by
  intro h
  have h' := congrArg (constantCoeff (R := ℚ)) h
  rw [map_natCast, map_zero] at h'
  exact (NeZero.ne n) (by exact_mod_cast h')

lemma T_add (f u : R) : T (f + u) = T f + T u := by simp [T, mul_add]

lemma E_rec (f : R) :
    E f = g⁻¹ * ((H - 2) * C (constantCoeff f) + X * (E (tail f) - 2 * tail f)) := by
  have h : T f = g * (f + 32 * X * E f) := by
    linear_combination g * E_eq f - T f * gv
  have h' : T f = X * tail f + 32 * X^2 * E (tail f) + rootFactor * C (constantCoeff f) := by
    conv_lhs => rw [splitF f, T_add,
      TX, show T (C (constantCoeff f)) = rootFactor * C (constantCoeff f) by rw [T, SC]]
  have hz : g * E f = (H - 2) * C (constantCoeff f) + X * (E (tail f) - 2 * tail f) := by
    apply mul_left_cancel₀ (show (32 : R) * X ≠ 0 from mul_ne_zero (nz 32) X_ne_zero)
    unfold g at h ⊢
    unfold rootFactor at h'
    linear_combination h' - h - (1 + 64 * X) * splitF f
  rw [← hz, ← mul_assoc, mul_comm g⁻¹, gv, one_mul]

def b := S multiplier
def c := S b
@[simp] lemma ct_b : constantCoeff b = 2 := by simp [b, multiplier, map_ofNat]
@[simp] lemma ct_c : constantCoeff c = 2 := by simp [c]

/-- 四项递推等价于二阶递推的对称平方系统。Q 表示相邻两项的交叉积。 -/
lemma linear_iff (P : R) (hp : constantCoeff P = 1) :
    IsExpansion P ↔ ∃ Q : R, T Q = b * T P - Q ∧
      T (T P) = b^2 * T P - 2 * b * Q + P := by
  change (constantCoeff P = 1 ∧ b * T (T (T P)) =
    (b * c - 1) * (c * T (T P) - b * T P) + c * P) ↔ _
  rw [and_iff_right hp]
  have next (Q : R) (h : T (T P) = b^2 * T P - 2 * b * Q + P) :
      T (T (T P)) = c^2 * T (T P) - 2 * c * T Q + T P := by
    have ht := congrArg T h
    simp only [T, map_add, map_sub, map_mul, map_pow, map_ofNat] at ht ⊢
    unfold c
    linear_combination ht
  constructor
  · intro h
    let Q := (2 * b)⁻¹ * (b^2 * T P + P - T (T P))
    have hmul : 2 * b * Q = b^2 * T P + P - T (T P) := by
      unfold Q
      rw [← mul_assoc, PowerSeries.mul_inv_cancel _ (by norm_num [map_ofNat]), one_mul]
    have he : T (T P) = b^2 * T P - 2 * b * Q + P := by linear_combination hmul
    refine ⟨Q, ?_, he⟩
    have hn : 2 * b * c ≠ 0 := by
      intro hz
      have := congrArg (constantCoeff (R := ℚ)) hz
      norm_num [map_ofNat] at this
    apply mul_left_cancel₀ hn
    linear_combination b * next Q he - h + c * he
  · rintro ⟨Q, hq, he⟩
    linear_combination b * next Q he - 2 * b * c * hq + c * he

lemma shift_z : g * S (64 * X) = 64 * X := by
  rw [map_mul, map_ofNat, SX]
  linear_combination 64 * X * gv

/-- J = Q² - P T(P) 满足 g S(J) = J，故 J/X 平移不变。
    一次项给出 J/X = 64。反过来，平移此恒等式即可恢复原系统。 -/
lemma quadratic_iff (P : R) (hp : constantCoeff P = 1) :
    IsExpansion P ↔ ∃ Q : R, T Q = b * T P - Q ∧ Q^2 - P * T P = 64 * X := by
  rw [linear_iff P hp]
  constructor
  · rintro ⟨Q, hq, he⟩
    refine ⟨Q, hq, ?_⟩
    let J := Q^2 - P * T P
    have hj : g * S J = J := by
      unfold J
      rw [transfer, hq]
      linear_combination -T P * he
    have hq0 : constantCoeff Q = 1 := by
      have hu := congrArg (constantCoeff (R := ℚ)) hq
      simp [hp] at hu
      linarith
    have hj0 : constantCoeff J = 0 := by simp [J, hp, hq0]
    have hfix : S (tail J) = tail J := by
      rw [split0 hj0, map_mul, SX] at hj
      apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
      linear_combination hj - X * S (tail J) * gv
    have hj1 : constantCoeff (tail J) = 64 := by
      have hr : coeff 1 rootFactor = 32 := by
        rw [show rootFactor = 1 + X * (32 * H) by unfold rootFactor; ring]
        have hh0 : constantCoeff H = 1 := by
          rw [← coeff_zero_eq_constantCoeff_apply, H, coeff_rescale, coeff_map]
          simp
        simp [map_ofNat, hh0]
      have ht : coeff 1 (T P) = 32 + coeff 1 P := by
        rw [T, coeff_one_mul, ct_S, hp, ct_r, coeff1_S, hr]
        ring
      have hb : coeff 1 b = 64 := by
        rw [b, coeff1_S, show multiplier = 2 + X * 64 from by unfold multiplier; ring,
          map_add, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
        rw [show (2 : R) = 1 + 1 by norm_num, map_add]
        simp [map_ofNat]
      have hu := congrArg (coeff 1) hq
      rw [T, coeff_one_mul, hr, ct_S, hq0, ct_r, coeff1_S, map_sub, coeff_one_mul,
        hb, ct_T, hp, ht, ct_b] at hu
      change coeff 1 (Q^2 - P * T P) = 64
      rw [map_sub, coeff_one_pow, coeff_one_mul, ct_T, hp, ht, hq0]
      norm_num
      linarith
    change J = 64 * X
    calc
      J = X * tail J := split0 hj0
      _ = 64 * X := by rw [fixed _ hfix, hj1, map_ofNat, mul_comm]
  · rintro ⟨Q, hq, hj⟩
    refine ⟨Q, hq, ?_⟩
    have he := transfer P Q
    rw [hj, shift_z, hq] at he
    have hn : T P ≠ 0 := by
      intro hz
      have := congrArg (constantCoeff (R := ℚ)) hz
      simp [hp] at this
    apply mul_left_cancel₀ hn
    linear_combination he + hj

/- P = 1 + 2 X F，Q = (1 + 64 X) P - 16 X L。
   将平移方程和二次不变量分别除以 32 X 和 256 X²。 -/
def series (F : R) := 1 + 2 * (X * F)
def cross (P L : R) := g * P - 16 * (X * L)
def nextL (F L : R) := 2 * series F - H - 2 * (X * E F) - 16 * (X * E L)
def nextF (F L : R) := -(X * F^2) - (L - 4 * series F)^2 - 2 * series F * E L

@[simp] lemma ct_series (F : R) : constantCoeff (series F) = 1 := by simp [series]

lemma T_cross (P L : R) : T (cross P L) =
    b * T P - (T P + 16 * (X * L + 32 * X^2 * E L)) := by
  have he : cross P L = multiplier * P - (P + 16 * (X * L)) := by
    unfold cross multiplier g
    ring
  rw [he, T_sub, T_mul, T_add, T_mul, map_ofNat, TX]
  rfl

lemma T_series (F : R) : T (series F) = rootFactor + 2 * (X * F + 32 * X^2 * E F) := by
  rw [series, T_add, T_mul, map_ofNat, TX, show T 1 = rootFactor by simp [T]]

lemma move_iff (F L : R) :
    T (cross (series F) L) = b * T (series F) - cross (series F) L ↔
      L = nextL F L := by
  rw [T_cross, sub_right_inj, T_series]
  have hn : (32 : R) * X ≠ 0 := mul_ne_zero (nz 32) X_ne_zero
  unfold rootFactor cross g nextL series
  constructor
  · intro h
    apply mul_left_cancel₀ hn
    linear_combination h
  · intro h
    linear_combination 32 * X * h

lemma inv_iff (F L : R)
    (hm : T (cross (series F) L) = b * T (series F) - cross (series F) L) :
    (cross (series F) L)^2 - series F * T (series F) = 64 * X ↔ F = nextF F L := by
  rw [T_cross, sub_right_inj] at hm
  have ht : T (series F) = cross (series F) L - 16 * (X * L + 32 * X^2 * E L) :=
    eq_sub_of_add_eq hm
  have hn : (256 : R) * X^2 ≠ 0 := mul_ne_zero (nz 256) (pow_ne_zero _ X_ne_zero)
  rw [ht]
  constructor
  · intro h
    apply mul_left_cancel₀ hn
    unfold cross g series at h
    unfold nextF series
    linear_combination h
  · intro h
    unfold nextF series at h
    unfold cross g series
    linear_combination 256 * X^2 * h

lemma factor (f : R) (h : constantCoeff f = 0) (n : ℕ) [NeZero n] :
    ∃ l : R, f = (n : R) * (X * l) := by
  refine ⟨C (n : ℚ)⁻¹ * tail f, ?_⟩
  have hmul : (n : R) * C (n : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (C (R := ℚ)) n, ← map_mul, mul_inv_cancel₀, map_one]
    exact_mod_cast (NeZero.ne n)
  linear_combination split0 h - X * tail f * hmul

/-- 先更新 L，再用新的 L 更新 F。这样两个分量都会多确定一项。 -/
def step (w : R × R) : R × R :=
  let L := nextL w.1 w.2
  (nextF w.1 L, L)

lemma characterize (P : R) :
    IsExpansion P ↔ ∃ w : R × R, P = series w.1 ∧ w = step w := by
  constructor
  · intro h
    have hp := h.1
    obtain ⟨Q, hq, hi⟩ := (quadratic_iff P hp).mp h
    have hq0 : constantCoeff Q = 1 := by
      have hu := congrArg (constantCoeff (R := ℚ)) hq
      simp [hp] at hu
      linarith
    obtain ⟨F, hf⟩ := factor (P - 1) (by simp [hp]) 2
    have hp' : P = series F := by
      unfold series
      norm_num at hf
      linear_combination hf
    obtain ⟨L, hl⟩ := factor (g * P - Q) (by simp [hp, hq0]) 16
    have hq' : Q = cross P L := by
      unfold cross
      norm_num at hl
      linear_combination -hl
    rw [hq', hp'] at hq hi
    have hL := (move_iff F L).mp hq
    have hF := (inv_iff F L hq).mp hi
    refine ⟨(F, L), hp', ?_⟩
    change (F, L) = (nextF F (nextL F L), nextL F L)
    rw [← hL, ← hF]
  · rintro ⟨⟨F, L⟩, rfl, hw⟩
    change (F, L) = (nextF F (nextL F L), nextL F L) at hw
    obtain ⟨hf, hl⟩ := Prod.mk.inj hw
    rw [← hl] at hf
    have hq := (move_iff F L).mpr hl
    exact (quadratic_iff _ (ct_series F)).mpr
      ⟨_, hq, (inv_iff F L hq).mpr hf⟩

/- 同时控制两条级数的前 n 项。每对系数来自同一个整数，因而既有
   整性又有相等性。每次应用 step 都会多确定一项。 -/
def diag : Subring (ℚ × ℚ) := (Int.castRingHom (ℚ × ℚ)).range

def Agree (n : ℕ) (u v : R) : Prop :=
  ∀ i : ℕ, i < n → (coeff i u, coeff i v) ∈ diag

namespace Agree

variable {n : ℕ} {u v w y : R}

lemma get (h : Agree n u v) (i : ℕ) (hi : i < n) :
    ∃ z : ℤ, (z : ℚ) = coeff i u ∧ (z : ℚ) = coeff i v := by
  obtain ⟨z, hz⟩ := h i hi
  exact ⟨z, congrArg Prod.fst hz, congrArg Prod.snd hz⟩

lemma eq (h : Agree n u v) (i : ℕ) (hi : i < n) : coeff i u = coeff i v := by
  obtain ⟨_, h1, h2⟩ := h.get i hi
  exact h1.symm.trans h2

lemma start (u v : R) : Agree 0 u v := by intro i hi; omega

lemma add (h : Agree n u v) (k : Agree n w y) : Agree n (u + w) (v + y) := by
  intro i hi
  rw [map_add, map_add]
  exact diag.add_mem (h i hi) (k i hi)

lemma sub (h : Agree n u v) (k : Agree n w y) : Agree n (u - w) (v - y) := by
  intro i hi
  rw [map_sub, map_sub]
  exact diag.sub_mem (h i hi) (k i hi)

lemma neg (h : Agree n u v) : Agree n (-u) (-v) := by
  intro i hi
  rw [map_neg, map_neg]
  exact diag.neg_mem (h i hi)

lemma mul (h : Agree n u v) (k : Agree n w y) : Agree n (u * w) (v * y) := by
  intro i hi
  rw [coeff_mul, coeff_mul, prod_mk_sum]
  apply diag.sum_mem
  intro j hj
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  exact diag.mul_mem (h j.1 (by omega)) (k j.2 (by omega))

lemma sqr (h : Agree n u v) : Agree n (u^2) (v^2) := by
  rw [sq, sq]
  exact h.mul h

lemma push (h : Agree n u v) : Agree (n + 1) (X*u) (X*v) := by
  rintro (_|i) hi
  · rw [coeff_zero_X_mul, coeff_zero_X_mul]
    exact diag.zero_mem
  · rw [coeff_succ_X_mul, coeff_succ_X_mul]
    exact h i (by omega)

lemma const {a d : ℚ} (h : (a, d) ∈ diag) : Agree n (C a) (C d) := by
  intro i _
  rw [coeff_C, coeff_C]
  split
  · exact h
  · exact diag.zero_mem

lemma diagNat (a : ℕ) : ((a : ℚ), (a : ℚ)) ∈ diag := by
  refine ⟨(a : ℤ), ?_⟩
  change (((a : ℤ) : ℚ), ((a : ℤ) : ℚ)) = _
  simp

lemma num (a : ℕ) : Agree n (a : R) (a : R) := by
  rw [← map_natCast (C (R := ℚ)) a]
  exact const (diagNat a)

lemma one : Agree n 1 1 := by simpa using num (n := n) 1
lemma two : Agree n 2 2 := by simpa using num (n := n) 2
lemma four : Agree n 4 4 := by simpa using num (n := n) 4
lemma sixteen : Agree n 16 16 := by simpa using num (n := n) 16

lemma inv_g : Agree n g⁻¹ g⁻¹ := by
  induction n with
  | zero => exact start _ _
  | succ n ih =>
    have h : g⁻¹ = 1 - 64 * (X * g⁻¹) := by
      have hh := gv
      generalize g⁻¹ = v at hh ⊢
      unfold g at hh
      linear_combination hh
    have ht : Agree (n + 1) 64 64 := by simpa using num (n := n + 1) 64
    simpa only [← h] using one.sub (ht.mul ih.push)

lemma catalan : Agree n H H := by
  intro i _
  rw [H, coeff_rescale, coeff_map, catalanSeries_coeff]
  have h : ((16 : ℚ), (16 : ℚ)) ∈ diag := by simpa using diagNat 16
  exact diag.mul_mem (diag.pow_mem (diag.neg_mem h) i)
    (diagNat (_root_.catalan i))

lemma diff (h : Agree n u v) : Agree n (E u) (E v) := by
  induction n generalizing u v with
  | zero => exact start _ _
  | succ n ih =>
    have ht : Agree n (tail u) (tail v) := by
      intro i hi
      simp only [tail, coeff_mk]
      exact h (i + 1) (by omega)
    have hc : (constantCoeff u, constantCoeff v) ∈ diag := by
      simpa using h 0 (by omega)
    rw [E_rec u, E_rec v]
    exact inv_g.mul (((catalan.sub two).mul (const hc)).add
      (((ih ht).sub (two.mul ht)).push))

lemma series' (h : Agree n u v) : Agree (n + 1) (series u) (series v) :=
  one.add (two.mul h.push)

lemma newL (h : Agree n u v) (k : Agree n w y) :
    Agree (n + 1) (nextL u w) (nextL v y) :=
  (((two.mul h.series').sub catalan).sub (two.mul h.diff.push)).sub (sixteen.mul k.diff.push)

lemma newF (h : Agree n u v) (k : Agree (n + 1) w y) :
    Agree (n + 1) (nextF u w) (nextF v y) :=
  (h.sqr.push.neg.sub (k.sub (four.mul h.series')).sqr).sub
    ((two.mul h.series').mul k.diff)

end Agree

def Together (n : ℕ) (w y : R × R) : Prop :=
  Agree n w.1 y.1 ∧ Agree n w.2 y.2

lemma advance {n : ℕ} {w y : R × R} (h : Together n w y) :
    Together (n + 1) (step w) (step y) :=
  let hl := h.1.newL h.2
  ⟨h.1.newF hl, hl⟩

def stage : ℕ → R × R
  | 0 => (0,0)
  | k + 1 => step (stage k)

lemma stable (n k l : ℕ) (hk : n ≤ k) (hl : n ≤ l) :
    Together n (stage k) (stage l) := by
  induction n generalizing k l with
  | zero => exact ⟨Agree.start _ _, Agree.start _ _⟩
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases l with
      | zero => omega
      | succ l => exact advance (ih k l (by omega) (by omega))

/-- 第 i 个系数在第 i + 1 轮起保持不变，可逐项定义不动点。 -/
def limitPair : R × R :=
  (mk fun i => coeff i (stage (i + 1)).1, mk fun i => coeff i (stage (i + 1)).2)

lemma approx (n : ℕ) : Together n limitPair (stage n) := by
  constructor
  · intro i hi
    simp only [limitPair, coeff_mk]
    exact (stable (i + 1) (i + 1) n le_rfl hi).1 i (by omega)
  · intro i hi
    simp only [limitPair, coeff_mk]
    exact (stable (i + 1) (i + 1) n le_rfl hi).2 i (by omega)

lemma fixedPair : limitPair = step limitPair := by
  apply Prod.ext
  · apply PowerSeries.ext
    intro i
    exact ((approx (i + 1)).1.eq i (by omega)).trans
      ((advance (approx i)).1.eq i (by omega)).symm
  · apply PowerSeries.ext
    intro i
    exact ((approx (i + 1)).2.eq i (by omega)).trans
      ((advance (approx i)).2.eq i (by omega)).symm

lemma all_agree {P Q : R} (hp : IsExpansion P) (hq : IsExpansion Q) (n : ℕ) :
    Agree (n + 1) P Q := by
  obtain ⟨w, rfl, hw⟩ := (characterize P).mp hp
  obtain ⟨y, rfl, hy⟩ := (characterize Q).mp hq
  have h : Together n w y := by
    induction n with
    | zero => exact ⟨Agree.start _ _, Agree.start _ _⟩
    | succ n ih =>
      rw [hw, hy]
      exact advance ih
  exact h.1.series'

end Expansion

open Expansion

theorem OMA.solution : type_of% @OMA.S_oeis_a321941_c2.main := by
  constructor
  · have h : IsExpansion (series limitPair.1) :=
      (characterize _).mpr ⟨limitPair, rfl, fixedPair⟩
    refine ⟨_, h, ?_⟩
    intro P hp
    exact PowerSeries.ext fun k => (all_agree hp h k).eq k (by omega)
  · intro P hp k
    obtain ⟨z, hz, _⟩ := (all_agree hp hp k).get k (by omega)
    rw [← hz, Rat.den_intCast]

end
