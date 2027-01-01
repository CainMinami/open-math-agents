import OMAStatements.S_mo_476827_c2

open OMA.S_mo_476827_c2 PowerSeries
noncomputable section
namespace EllipticLift

variable {K : Type} [Field K]

/- 先处理形式对数与形式同态。 -/
lemma bc (E : WeierstrassCurve K) : constantCoeff (B E) = 1 := by
  simp [B]

lemma lc (E : WeierstrassCurve K) : constantCoeff (logE E) = 0 := rfl

lemma l1 (E : WeierstrassCurve K) : coeff 1 (logE E) = 1 := by
  simp [logE, coeff_zero_eq_constantCoeff, bc]

lemma ct_sub {u : PowerSeries K} (hu : constantCoeff u = 0) (f : PowerSeries K) :
    constantCoeff (f.subst u) = constantCoeff f := by
  have h := constantCoeff_subst_eq_zero (a := u) hu (f - C (constantCoeff f)) (by simp)
  rw [subst_sub (HasSubst.of_constantCoeff_zero' hu), subst_C, map_sub,
    MvPowerSeries.constantCoeff_C] at h
  exact sub_eq_zero.mp h

lemma linear_sub {u f : PowerSeries K} (hu : constantCoeff u = 0) (hf : constantCoeff f = 0) :
    coeff 1 (f.subst u) = coeff 1 f * coeff 1 u := by
  obtain ⟨g, rfl⟩ := X_dvd_iff.mpr hf
  have h := HasSubst.of_constantCoeff_zero' hu
  rw [subst_mul h, subst_X h]
  change coeff 1 (u * (g.subst u : PowerSeries K)) = _
  simp [coeff_one_mul, hu, ct_sub hu, mul_comm]

def expE (E : WeierstrassCurve K) : PowerSeries K :=
  (logE E).substInvOfIsUnit (by rw [l1]; exact isUnit_one)

lemma ec (E : WeierstrassCurve K) : constantCoeff (expE E) = 0 := by
  simp [expE]

lemma le_inv (E : WeierstrassCurve K) : (logE E).subst (expE E) = X :=
  subst_substInvOfIsUnit_right _ (lc E) _

lemma el_inv (E : WeierstrassCurve K) : (expE E).subst (logE E) = X :=
  subst_substInvOfIsUnit_left _ (lc E) _

lemma cancel_log (D : WeierstrassCurve K) {h g : PowerSeries K}
    (hh : constantCoeff h = 0) (hg : constantCoeff g = 0)
    (e : (logE D).subst h = (logE D).subst g) : h = g := by
  have ha := HasSubst.of_constantCoeff_zero' hh
  have hb := HasSubst.of_constantCoeff_zero' hg
  have hd := HasSubst.of_constantCoeff_zero' (lc D)
  rw [← subst_X (R := K) ha, ← subst_X (R := K) hb, ← el_inv D,
    subst_comp_subst_apply hd ha, subst_comp_subst_apply hd hb, e]

lemma composable {σ : Type} {h : PowerSeries K} {x : MvPowerSeries σ K}
    (hh : HasSubst h) (hx : HasSubst x) : HasSubst (h.subst x) := by
  rw [← coe_substAlgHom hx]
  exact hh.comp hx

lemma is_formal (E D : WeierstrassCurve K) {h : PowerSeries K} {a : K}
    (hh : constantCoeff h = 0) (e : (logE D).subst h = C a * logE E) :
    FormalHom E D h := by
  have hh' := HasSubst.of_constantCoeff_zero' hh
  refine ⟨hh, ?_⟩
  rintro σ x y z ⟨hx, hy, hz, he⟩
  refine ⟨composable hh' hx, composable hh' hy, composable hh' hz, ?_⟩
  rw [← subst_comp_subst_apply hh' hz, ← subst_comp_subst_apply hh' hx,
    ← subst_comp_subst_apply hh' hy, e, subst_mul hz, subst_mul hx, subst_mul hy,
    subst_C, subst_C, subst_C, he, mul_add]

lemma make_map (E D : WeierstrassCurve K) (a : K) :
    ∃ h, FormalHom E D h ∧ (logE D).subst h = C a * logE E := by
  have hc : constantCoeff (C a * logE E) = 0 := by simp [lc]
  have ha := HasSubst.of_constantCoeff_zero' hc
  have hd := HasSubst.of_constantCoeff_zero' (ec D)
  let h : PowerSeries K := (expE D).subst (C a * logE E)
  have hh : constantCoeff h = 0 := (ct_sub hc _).trans (ec D)
  have e : (logE D).subst h = C a * logE E := by
    unfold h
    rw [← subst_comp_subst_apply hd ha, le_inv, subst_X ha]
  exact ⟨h, is_formal E D hh e, e⟩

lemma slope (E D : WeierstrassCurve K) {h : PowerSeries K} {a : K}
    (hh : constantCoeff h = 0) (e : (logE D).subst h = C a * logE E) :
    coeff 1 h = a := by
  have he := congrArg (coeff 1) e
  rw [linear_sub hh (lc D), coeff_C_mul, l1, l1, one_mul, mul_one] at he
  exact he

/- 在对数坐标中，与倍乘 2 交换的级数是线性的。 -/
lemma linearize [CharZero K] (E : WeierstrassCurve K) (F : PowerSeries K)
    (h0 : constantCoeff F = 0)
    (hadd : ∀ x y z : PowerSeries K, Law E Unit x y z →
      F.subst z = F.subst x + F.subst y) :
    F = C (coeff 1 F) * logE E := by
  let t : PowerSeries K := (2 : K) • (X : PowerSeries K)
  let g : PowerSeries K := F.subst (expE E)
  have ht : HasSubst t := HasSubst.smul_X' _
  have hu := HasSubst.of_constantCoeff_zero' (ec E)
  have he : Law E Unit (expE E) (expE E) ((expE E).subst t) := by
    refine ⟨hu, hu, composable hu ht, ?_⟩
    rw [← subst_comp_subst_apply hu ht, le_inv, subst_X ht]
    exact two_smul K (X : PowerSeries K)
  have h : rescale (2 : K) g = g + g := by
    rw [rescale_eq_subst]
    exact (subst_comp_subst_apply hu ht F).trans (hadd _ _ _ he)
  have hg : g = C (coeff 1 F) * X := by
    ext n
    by_cases hn : n = 1
    · subst n
      have hi := congrArg (coeff 1) (le_inv E)
      rw [linear_sub (ec E) (lc E), l1, one_mul] at hi
      unfold g
      rw [linear_sub (ec E) h0, hi, coeff_C_mul]
    · have hne : (2 : K)^n ≠ 2 := by
        have hne' : (2 : ℕ)^n ≠ 2 := by
          intro hh
          apply hn
          exact (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective
            (hh.trans (pow_one _).symm)
        exact_mod_cast hne'
      have hcf := congrArg (coeff n) h
      rw [coeff_rescale, map_add, ← two_mul] at hcf
      have hz := (mul_eq_zero.mp (show ((2 : K)^n - 2) * coeff n g = 0 by
        rw [sub_mul, hcf, sub_self])).resolve_left (sub_ne_zero.mpr hne)
      simp [hz, coeff_X, hn]
  have hl := HasSubst.of_constantCoeff_zero' (lc E)
  have hg' := congrArg (fun f : PowerSeries K => f.subst (logE E)) hg
  change subst (logE E) g = subst (logE E) (C (coeff 1 F) * X) at hg'
  unfold g at hg'
  rw [subst_comp_subst_apply hu hl, el_inv, X_subst, subst_mul hl, subst_C, subst_X hl] at hg'
  exact hg'

lemma equal_log [CharZero K] (E D : WeierstrassCurve K) (eq : Law E = Law D) :
    logE E = logE D := by
  have he := linearize E (logE D) (lc D) (by
    intro x y z h
    rw [eq] at h
    exact h.2.2.2)
  simpa [l1] using he.symm

lemma criterion [CharZero K] {E D : WeierstrassCurve K} (h : PowerSeries K)
    (hh : FormalHom E D h) (f : Global E D) : Induces f h ↔ coeff 1 h = f.a := by
  refine ⟨fun hi => slope E D hi.1 hi.2, fun hs => ⟨hh.1, ?_⟩⟩
  have h0 : constantCoeff ((logE D).subst h : PowerSeries K) = 0 :=
    (ct_sub hh.1 _).trans (lc D)
  have he := linearize E _ h0 (by
    rintro x y z hxyz
    have hmap := (hh.2 Unit x y z hxyz).2.2.2
    obtain ⟨hx,hy,hz,_⟩ := hxyz
    have ha := HasSubst.of_constantCoeff_zero' hh.1
    rw [subst_comp_subst_apply ha hz, subst_comp_subst_apply ha hx, subst_comp_subst_apply ha hy]
    exact hmap)
  rw [linear_sub hh.1 (lc D), l1, one_mul, hs] at he
  exact he

lemma same_B [CharZero K] (E D : WeierstrassCurve K) (h : logE E = logE D) :
    B E = B D := by
  have he : (B E)⁻¹ = (B D)⁻¹ := by
    ext n
    have he := congrArg (coeff (n+1)) h
    simp only [logE, coeff_mk] at he
    have hn : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact (div_left_inj' hn).mp he
  apply mul_right_cancel₀ (show (B E)⁻¹ ≠ 0 from by simp [PowerSeries.inv_eq_zero, bc])
  calc
    B E * (B E)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [bc])
    _ = B D * (B E)⁻¹ := by rw [he, PowerSeries.mul_inv_cancel _ (by simp [bc])]

lemma coeffShift (f : PowerSeries K) (d : ℕ) :
    coeff d (f * X) = if 1 ≤ d then coeff (d-1) f else 0 := by
  simpa only [pow_one] using coeff_mul_X_pow' f 1 d

/- 在 t = -x/y, w = -1/y 的坐标图中，令 w=t³W。
以下证明对角取出的极限确实满足代入曲线方程后得到的 W = stepW E W。 -/
lemma step_gain (E : WeierstrassCurve K) {u v : PowerSeries K} {n : ℕ}
    (h : X^n ∣ u-v) : X^(n+1) ∣ stepW E u - stepW E v := by
  have he : stepW E u - stepW E v = (u-v)*X * (C E.a₁ + C E.a₂ * X +
      C E.a₃ * (u+v) * X^2 + C E.a₄ * (u+v) * X^3 +
      C E.a₆ * (u^2+u*v+v^2) * X^5) := by
    unfold stepW
    ring
  rw [he, pow_succ]
  exact dvd_mul_of_dvd_left (mul_dvd_mul h dvd_rfl) _

lemma stable (E : WeierstrassCurve K) (n m : ℕ) (h : n ≤ m) :
    X^(n+1) ∣ approx E m - approx E n := by
  induction n generalizing m with
  | zero =>
    rw [pow_one, X_dvd_iff]
    cases m <;> simp [approx, stepW]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => exact step_gain E (ih m (Nat.le_of_succ_le_succ h))

lemma w_eq (E : WeierstrassCurve K) : unitW E = stepW E (unitW E) := by
  have h (n : ℕ) : X^(n+1) ∣ unitW E - approx E n := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    have he := X_pow_dvd_iff.mp (stable E j n (by omega)) j (by omega)
    rw [map_sub, sub_eq_zero] at he
    rw [map_sub, unitW, coeff_mk, he, sub_self]
  ext n
  have h1 := X_pow_dvd_iff.mp (h (n+1)) n (by omega)
  have h2 := X_pow_dvd_iff.mp (step_gain E (h n)) n (by omega)
  rw [map_sub, sub_eq_zero, approx] at h1
  rw [map_sub, sub_eq_zero] at h2
  exact h1.trans h2.symm

lemma w0 (E : WeierstrassCurve K) : constantCoeff (unitW E) = 1 := by
  rw [w_eq]
  simp [stepW]

lemma w1 (E : WeierstrassCurve K) : coeff 1 (unitW E) = E.a₁ := by
  rw [w_eq]
  norm_num [stepW, coeffShift, coeff_mul_X_pow', coeff_zero_eq_constantCoeff, coeff_one, w0]

lemma w2 (E : WeierstrassCurve K) : coeff 2 (unitW E) = E.a₁ * E.a₁ + E.a₂ := by
  rw [w_eq]
  norm_num [stepW, coeffShift, coeff_mul_X_pow', coeff_zero_eq_constantCoeff, coeff_one, w0, w1]

lemma w3 (E : WeierstrassCurve K) : coeff 3 (unitW E) =
    E.a₁ * (E.a₁ * E.a₁ + E.a₂) + E.a₂ * E.a₁ + E.a₃ := by
  rw [w_eq]
  norm_num [stepW, coeffShift, coeff_mul_X_pow', coeff_zero_eq_constantCoeff, coeff_one, w0, w1, w2]

lemma recover [CharZero K] (E D : WeierstrassCurve K) (h : Law E = Law D) : E = D := by
  have he := same_B E D (equal_log E D h)
  have a1 := congrArg (coeff 1) he
  have a2 := congrArg (coeff 2) he
  have a3 := congrArg (coeff 3) he
  have a4 := congrArg (coeff 4) he
  have a6 := congrArg (coeff 6) he
  norm_num [B, coeffShift, coeff_mul_X_pow', coeff_zero_eq_constantCoeff, coeff_one,
    w0, w1, w2, w3, mul_assoc] at a1 a2 a3 a4 a6
  have c3 : E.a₃ = D.a₃ := a3
  rw [a1, c3] at a4
  have c4 : E.a₄ = D.a₄ := by linear_combination -a4 / 2
  rw [a1, a2, c3, c4] at a6
  have c6 : E.a₆ = D.a₆ := by linear_combination -a6 / 3
  exact WeierstrassCurve.ext a1 a2 c3 c4 c6


/- 两个处处有定义的群同态。 -/
def zeroMap (E D : WeierstrassCurve K) : Global E D where
  points := fun _ _ _ => 0
  natural := by intros; rfl
  p := 0
  q := 1
  r := 0
  s := 1
  a := 0
  origin := by simp
  regularQ := by simp
  regularS := by simp
  chart := by
    intro L _ _ P u v _ _ _
    change (_ = 0 ∧ _ = 0)
    simp
  tangent := by simp

open Classical in
def idMap (E : WeierstrassCurve K) : Global E E where
  points := fun _ _ _ => AddMonoidHom.id _
  natural := by intros; rfl
  p := Polynomial.X
  q := 1
  r := 1
  s := 1
  a := 1
  origin := by simp
  regularQ := by simp
  regularS := by simp
  chart := by
    intro L _ _ P u v h _ _
    simpa using h
  tangent := by simp

/- 反例。记 d 为曲线 y² = x³ - x 的 Kummer 倍点映射。 -/
abbrev PS := PowerSeries ℚ
def curve : WeierstrassCurve ℚ := ⟨0,0,0,-1,0⟩

lemma ell : curve.IsElliptic := by
  constructor
  norm_num [isUnit_iff_ne_zero, curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

def num (x : PS) := 4*x*(1-x^2)
def den (x : PS) := (1+x^2)^2
def d (x : PS) := num x * (den x)⁻¹

lemma dc {x : PS} (hx : constantCoeff x = 0) : constantCoeff (d x) = 0 := by
  simp [d, num, hx]

lemma dl {x : PS} (hx : constantCoeff x = 0) : coeff 1 (d x) = 4 * coeff 1 x := by
  simp [d, num, den, coeff_one_mul, hx, coeff_one_pow, map_ofNat, mul_comm]

lemma dden {x : PS} (hx : constantCoeff x = 0) : d x * den x = num x := by
  unfold d
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [den, hx]), mul_one]

lemma d_sub {x y : PS} (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) :
    subst y (d x) = d (x.subst y) := by
  have hs := HasSubst.of_constantCoeff_zero' hy
  have he := congrArg (substAlgHom (R := ℚ) hs) (dden hx)
  simp only [num, den, map_mul, map_pow, map_one, map_add, map_sub, map_ofNat,
    coe_substAlgHom] at he
  unfold d
  refine (PowerSeries.eq_mul_inv_iff_mul_eq ?_).mpr ?_
  · simp [den, ct_sub hy, hx]
  exact he

/-- 对 d(y)-d(x) 清分母后的差商。 -/
def deltaFactor (x y : PS) :=
  4*(1-(y^2+y*x+x^2))*den x - num x*(y+x)*(2+y^2+x^2)

lemma difference {x y : PS} (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) :
    (d y - d x) * (den y * den x) = (y - x) * deltaFactor x y := by
  rw [sub_mul, ← mul_assoc, dden hy, mul_comm (den y), ← mul_assoc, dden hx]
  unfold deltaFactor num den
  ring

/-- H 与 d 交换且线性项为 1，则 H 是恒等映射。
若 H-X 的首项次数为 n，比较交换式首项得到 4^n = 4。 -/
lemma rigid {H : PS} (hc : constantCoeff H = 0) (hl : coeff 1 H = 1)
    (h : H.subst (d X) = d H) : H = X := by
  by_contra hn
  let z : PS := H - X
  let n := z.order.toNat
  let g := z.divXPowOrder
  let b : PS := 4 * (1 - X^2) * (den X)⁻¹
  have hb : d X = X * b := by unfold b d num; ring
  have hg : constantCoeff g ≠ 0 :=
    mt constantCoeff_divXPowOrder_eq_zero_iff.mp (sub_ne_zero.mpr hn)
  have hz : X^n * g = z := X_pow_order_mul_divXPowOrder
  have hd := dc (x := X) constantCoeff_X
  have hs := HasSubst.of_constantCoeff_zero' hd
  have he : (subst (d X) z : PS) * (den H * den X) = z * deltaFactor X H := by
    unfold z
    rw [subst_sub hs, h, subst_X hs]
    exact difference constantCoeff_X hc
  rw [← hz, subst_mul hs, subst_pow hs, subst_X hs] at he
  have he' : b^n * (g.subst (d X) : PS) * (den H * den X) = g * deltaFactor X H := by
    apply X_pow_mul_cancel (k := n)
    rw [hb, mul_pow] at he
    simpa only [mul_assoc, hb] using he
  have ht := congrArg constantCoeff he'
  simp [ct_sub hd, b, deltaFactor, num, den, hc, map_ofNat] at ht
  have hp : (4 : ℚ)^n = 4 := by
    apply mul_right_cancel₀ hg
    simpa [mul_comm] using ht
  have hn1 : n = 1 := (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 4)).injective
    (hp.trans (pow_one _).symm)
  have hc1 := congrArg (coeff 1) hz
  simp [hn1, z, hl] at hc1
  exact hg hc1

/-- 在 d 处代入任意多项式后清分母，同时记录在 u = 1 处的值。 -/
lemma clear_poly (p : Polynomial ℚ) :
    ∃ a b : Polynomial ℚ, (subst (d X) (p : PS) : PS) * (b : PS) = (a : PS) ∧
      b.eval 1 ≠ 0 ∧ a.eval 1 = p.eval 0 * b.eval 1 := by
  have hd := HasSubst.of_constantCoeff_zero' (dc (x := X) constantCoeff_X)
  induction p using Polynomial.induction_on with
  | C c =>
    refine ⟨Polynomial.C c, 1, ?_, by simp, by simp⟩
    rw [Polynomial.coe_C, Polynomial.coe_one, mul_one, subst_C]
    rfl
  | add p q ih jh =>
    obtain ⟨a,b,hab,hb,ha⟩ := ih
    obtain ⟨c,e,hce,he,hc⟩ := jh
    refine ⟨a*e+c*b, b*e, ?_, ?_, ?_⟩
    · simp only [Polynomial.coe_add, Polynomial.coe_mul, subst_add hd]
      rw [← hab, ← hce]
      ring
    · simpa using mul_ne_zero hb he
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, ha, hc]
      ring
  | monomial n r ih =>
    obtain ⟨a,b,hab,hb,ha⟩ := ih
    let P : Polynomial ℚ := 4*Polynomial.X*(1-Polynomial.X^2)
    let Q : Polynomial ℚ := (1+Polynomial.X^2)^2
    have hdq : d X * (Q : PS) = (P : PS) := by
      have h4 : ((4 : Polynomial ℚ) : PS) = 4 := map_ofNat Polynomial.coeToPowerSeries.ringHom 4
      simpa [Q,P,num,den,h4] using dden (x := X) constantCoeff_X
    refine ⟨a*P, b*Q, ?_, ?_, ?_⟩
    · rw [pow_succ, ← mul_assoc, Polynomial.coe_mul, subst_mul hd, Polynomial.coe_X, subst_X hd,
        Polynomial.coe_mul b Q, Polynomial.coe_mul a P, ← hab, ← hdq]
      ring
    · norm_num [Q, hb]
    · simp [P]

lemma no_inverse (p q : Polynomial ℚ) (hp : p.eval 0 = 0) (hq : q.eval 0 ≠ 0)
    (he : subst (d X) ((p : PS) * (q : PS)⁻¹) = X) : False := by
  have hq0 : constantCoeff (q : PS) ≠ 0 := by
    rwa [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
  have heq : ((p : PS) * (q : PS)⁻¹) * (q : PS) = p := by
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hq0, mul_one]
  have hs := HasSubst.of_constantCoeff_zero' (dc (x := X) constantCoeff_X)
  have h := congrArg (PowerSeries.subst (R := ℚ) (d X)) heq
  rw [subst_mul hs, he] at h
  obtain ⟨a,b,hab,hb,ha⟩ := clear_poly p
  obtain ⟨c,e,hce,he',hc⟩ := clear_poly q
  have poly : Polynomial.X*c*b = a*e := by
    apply Polynomial.coe_injective ℚ
    simp only [Polynomial.coe_mul, Polynomial.coe_X]
    rw [← hab, ← hce, ← h]
    ring
  have ev := congrArg (Polynomial.eval 1) poly
  simp [ha,hc,hp,hq,hb,he'] at ev


/- 直接从 Mathlib 曲线上的加法计算倍点。 -/
section Geometry
open WeierstrassCurve.Affine
variable {L : Type} [Field L] [CharZero L]

abbrev EC (L : Type) [Field L] [CharZero L] := curve.baseChange L

lemma eq_curve (x y : L) : (EC L).toAffine.Equation x y ↔ y^2 = x^3 - x := by
  rw [equation_iff]
  simp [EC, curve, WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
    WeierstrassCurve.map, sub_eq_add_neg]

lemma ch_some {x y : L} {h : (EC L).toAffine.Nonsingular x y} {u v : L} :
    Chart (EC L) (.some x y h) u v ↔ x*u = 1 ∧ v = -y*u^2 := by
  simp only [Chart, EC, curve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    map_zero, zero_mul, add_zero]
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨hx, by linear_combination hy / 2⟩
  · rintro ⟨hx,rfl⟩
    exact ⟨hx, by ring⟩

lemma ch_eqn {P : (EC L).toAffine.Point} {u v : L} (h : Chart (EC L) P u v) :
    v^2 = u - u^3 := by
  cases P with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    norm_num
  | some x y hxy =>
    obtain ⟨hx, rfl⟩ := ch_some.mp h
    have he := (eq_curve x y).mp hxy.1
    rw [mul_pow, neg_sq, he]
    calc
      _ = (x*u)^3*u - (x*u)*u^3 := by ring
      _ = _ := by rw [hx]; ring

lemma ch_unique {P : (EC L).toAffine.Point} {u v w z : L}
    (h : Chart (EC L) P u v) (k : Chart (EC L) P w z) : u = w := by
  cases P with
  | zero => exact h.1.trans k.1.symm
  | some x y hxy =>
    have hx := (ch_some.mp h).1
    have hw := (ch_some.mp k).1
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hx) (hx.trans hw.symm)

lemma exists_chart [IsAlgClosed L] (u : L) (hu : u ≠ 0) :
    ∃ (P : (EC L).toAffine.Point) (v : L), Chart (EC L) P u v := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq ((u⁻¹)^3 - u⁻¹) (by decide : 0 < 2)
  have : curve.IsElliptic := ell
  have hE : (EC L).toAffine.IsElliptic := by
    change (curve.map (algebraMap ℚ L)).IsElliptic
    infer_instance
  have hxy : (EC L).toAffine.Nonsingular u⁻¹ y :=
    equation_iff_nonsingular.mp ((eq_curve _ _).mpr hy)
  exact ⟨.some _ _ hxy, -y*u^2, ch_some.mpr ⟨inv_mul_cancel₀ hu, rfl⟩⟩

lemma double_x {x y u : L} (hx : x*u = 1) (he : y^2 = x^3 - x) (hy : y ≠ 0)
    (hd : 1 + u^2 ≠ 0) :
    (((3*x^2-1)/(2*y))^2-x-x) * (4*u*(1-u^2)/(1+u^2)^2) = 1 := by
  have ht : 4*u*(1-u^2) = (4*y^2)*u^4 := by
    rw [he]
    calc
      _ = 4*((x*u)^3*u - (x*u)*u^3) := by rw [hx]; ring
      _ = _ := by ring
  have hv : (( (3*x^2-1)/(2*y))^2-x-x) * (4*y^2) = (x^2+1)^2 := by
    have hj : ((3*x^2-1)/(2*y))^2 * (4*y^2) = (3*x^2-1)^2 := by field_simp; ring
    rw [sub_mul, sub_mul, hj]
    linear_combination -8*x*he
  rw [ht, ← mul_div_assoc, ← mul_assoc, hv, show (4 : ℕ) = 2*2 by decide,
    pow_mul, ← mul_pow]
  have ht' : (x^2+1)*u^2 = 1+u^2 := by rw [add_mul, ← mul_pow, hx]; ring
  rw [ht', div_self (pow_ne_zero 2 hd)]

open Classical in
lemma double_chart {P : (EC L).toAffine.Point} {u v : L} (h : Chart (EC L) P u v)
    (hd : 1 + u^2 ≠ 0) : ∃ w, Chart (EC L) (P+P) (4*u*(1-u^2)/(1+u^2)^2) w := by
  cases P with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨0, by change _ = 0 ∧ (0 : L) = 0; simp⟩
  | some x y hxy =>
    have hx := (ch_some.mp h).1
    have he := (eq_curve x y).mp hxy.1
    have hn : (EC L).toAffine.negY x y = -y := by
      simp [negY, EC, curve, WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
        WeierstrassCurve.map]
    by_cases hy : y = 0
    · have hneg : y = (EC L).toAffine.negY x y := by rw [hn, hy, neg_zero]
      rw [Point.add_self_of_Y_eq hneg]
      have hv := ch_eqn h
      have hz : v = 0 := by rw [(ch_some.mp h).2, hy]; simp
      rw [hz, zero_pow (by decide : 2 ≠ 0)] at hv
      exact ⟨0, by change _ = 0 ∧ (0 : L) = 0
                   rw [show 4*u*(1-u^2) = 4*(u-u^3) by ring, ← hv]; simp⟩
    · have hneg : y ≠ (EC L).toAffine.negY x y := by
        rw [hn]
        exact fun h' => hy (by linear_combination h' / 2)
      rw [Point.add_self_of_Y_ne hneg]
      refine ⟨_, ch_some.mpr ⟨?_, rfl⟩⟩
      rw [slope_of_Y_ne rfl hneg, hn]
      have hden : y - -y = 2*y := by ring
      rw [hden]
      simpa [addX, EC, curve, WeierstrassCurve.toAffine, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, sub_eq_add_neg] using double_x hx he hy hd


/- 令 u 等于形式不定元在分式域代数闭包中的像。在这个点和它的倍点
应用全局映射的同一组坐标公式。 -/
variable (i : PS →ₐ[ℚ] L) (hi : Function.Injective i)

lemma map_poly {x : PS} (hx : constantCoeff x = 0) (p : Polynomial ℚ) :
    Polynomial.aeval (i x) p = i (subst x (p : PS)) := by
  rw [Polynomial.aeval_algHom_apply, subst_coe (HasSubst.of_constantCoeff_zero' hx)]

include hi in
lemma nz_poly {x : PS} (hx : constantCoeff x = 0) {q : Polynomial ℚ} (hq : q.eval 0 ≠ 0) :
    Polynomial.aeval (i x) q ≠ 0 := by
  rw [map_poly i hx]
  intro h
  have e := hi (h.trans (map_zero i).symm)
  apply hq
  simpa [ct_sub hx, Polynomial.coeff_zero_eq_eval_zero] using congrArg constantCoeff e

include hi in
lemma map_frac {x : PS} (hx : constantCoeff x = 0) (p q : Polynomial ℚ)
    (hq : q.eval 0 ≠ 0) :
    Polynomial.aeval (i x) p / Polynomial.aeval (i x) q =
      i (subst x ((p : PS)*(q : PS)⁻¹)) := by
  apply (div_eq_iff (nz_poly i hi hx hq)).mpr
  have hq0 : constantCoeff (q : PS) ≠ 0 := by
    rwa [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
  rw [map_poly i hx, map_poly i hx, ← map_mul, ← subst_mul (HasSubst.of_constantCoeff_zero' hx),
    mul_assoc, PowerSeries.inv_mul_cancel _ hq0, mul_one]

include hi in
lemma map_d {x : PS} (hx : constantCoeff x = 0) :
    1+(i x)^2 ≠ 0 ∧ 4*i x*(1-(i x)^2)/(1+(i x)^2)^2 = i (d x) := by
  have hn : 1+(i x)^2 ≠ 0 := by
    rw [← map_pow, ← map_one i, ← map_add]
    intro h
    have hz := hi (h.trans (map_zero i).symm)
    simpa [hx] using congrArg constantCoeff hz
  refine ⟨hn, (div_eq_iff (pow_ne_zero 2 hn)).mpr ?_⟩
  simpa [den, num, map_ofNat] using congrArg i (dden hx).symm

def R (f : Global curve curve) : PS := (f.p : PS) * (f.q : PS)⁻¹
def S (f : Global curve curve) : PS := (f.r : PS) * (f.s : PS)⁻¹

lemma R0 (f : Global curve curve) : constantCoeff (R f) = 0 := by
  simp [R, Polynomial.coeff_zero_eq_eval_zero, f.origin]

lemma S0 (f : Global curve curve) : constantCoeff (S f) = f.a := by
  simp [S, Polynomial.coeff_zero_eq_eval_zero, f.tangent, f.regularS]

include hi in
lemma image_chart (f : Global curve curve) {x : PS} (hx : constantCoeff x = 0)
    {P : (EC L).toAffine.Point} {v : L} (hc : Chart (EC L) P (i x) v) :
    Chart (EC L) (f.points L P) (i ((R f).subst x)) (v * i ((S f).subst x)) := by
  have h := f.chart L P (i x) v hc (nz_poly i hi hx f.regularQ) (nz_poly i hi hx f.regularS)
  rw [map_frac i hi hx _ _ f.regularQ, mul_div_assoc, map_frac i hi hx _ _ f.regularS] at h
  exact h

include hi in
lemma constraints [IsAlgClosed L] (f : Global curve curve) :
    coeff 1 (R f) = f.a^2 ∧ (R f).subst (d X) = d (R f) := by
  classical
  have hu : i X ≠ 0 := fun h => X_ne_zero (hi (h.trans (map_zero i).symm))
  obtain ⟨P,v,hP⟩ := exists_chart _ hu
  have hc := image_chart i hi f constantCoeff_X hP
  rw [X_subst, X_subst] at hc
  constructor
  · have he : (X - X^3) * (S f)^2 = R f - (R f)^3 := by
      apply hi
      rw [map_mul, map_sub, map_pow, map_pow, map_sub, map_pow, ← ch_eqn hP, ← mul_pow]
      exact ch_eqn hc
    have he' := congrArg (coeff 1) he
    simpa [coeff_one_mul, coeff_one_pow, R0, S0] using he'.symm
  · obtain ⟨hX, eX⟩ := map_d i hi (x := X) constantCoeff_X
    obtain ⟨hR, eR⟩ := map_d i hi (R0 f)
    obtain ⟨w,hw⟩ := double_chart hP hX
    obtain ⟨z,hz⟩ := double_chart hc hR
    rw [eX] at hw
    rw [eR] at hz
    have h := image_chart i hi f (dc constantCoeff_X) hw
    rw [map_add] at h
    exact hi (ch_unique h hz)
lemma constraints_ring [IsAlgClosed L] (j : PS →+* L) (hj : Function.Injective j)
    (f : Global curve curve) :
    coeff 1 (R f) = f.a^2 ∧ (R f).subst (d X) = d (R f) :=
  constraints (L := L) j.toRatAlgHom (fun _ _ h => hj h) f

end Geometry

lemma constraints_over_series (f : Global curve curve) :
    coeff 1 (R f) = f.a^2 ∧ (R f).subst (d X) = d (R f) := by
  let F := FractionRing PS
  let L := AlgebraicClosure F
  let j := algebraMap PS F
  let k := algebraMap F L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  exact constraints_ring (L := L) (k.comp j)
    (fun _ _ h => IsFractionRing.injective PS F (k.injective h)) f

lemma obstruct (f : Global curve curve) (ha : f.a = 1/2) : False := by
  obtain ⟨hl,eq⟩ := constraints_over_series f
  rw [ha] at hl
  have hr := R0 f
  have hd := dc (x := X) constantCoeff_X
  have comm : subst (d X) (d (R f)) = d (d (R f)) := by rw [d_sub hr hd, eq]
  have iden : d (R f) = X := by
    apply rigid (dc hr) _ comm
    rw [dl hr, hl]
    norm_num
  exact no_inverse _ _ f.origin f.regularQ (eq.trans iden)


end EllipticLift

open EllipticLift

theorem OMA.solution : type_of% @OMA.S_mo_476827_c2.main := by
  constructor
  · intro K _ _ E D _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f
      obtain ⟨h, hh, he⟩ := make_map E D f.a
      refine ⟨h, ⟨hh, hh.1, he⟩, ?_⟩
      rintro g ⟨hg, _, ge⟩
      exact cancel_log D hg.1 hh.1 (ge.trans he.symm)
    · exact criterion
    · obtain ⟨h, hh, he⟩ := make_map E D 1
      refine ⟨h, hh, ?_⟩
      have h1 := slope E D hh.1 he
      rintro rfl
      simp at h1
    · obtain ⟨h, hh, he⟩ := make_map E D (zeroMap E D).a
      exact ⟨h, hh, zeroMap E D, hh.1, he⟩
    · constructor
      · rintro ⟨h, hh, hn, f, _, he⟩
        refine ⟨f, fun ha => hn (cancel_log D hh.1 (by simp) ?_)⟩
        rw [he, ha, map_zero, zero_mul, subst_zero_of_constantCoeff_zero (lc D)]
      · rintro ⟨f, hf⟩
        obtain ⟨h, hh, he⟩ := make_map E D f.a
        refine ⟨h, hh, ?_, f, hh.1, he⟩
        have h1 := slope E D hh.1 he
        intro hz
        exact hf (by rw [← h1, hz, map_zero])
    · intro h
      have e := recover E D h
      subst D
      refine ⟨idMap E, ⟨constantCoeff_X, ?_⟩, ?_⟩
      · change (logE E).subst X = C 1 * logE E
        simp
      · exact is_formal E E (a := 1) constantCoeff_X (by simp)
  · obtain ⟨h, hh, he⟩ := make_map curve curve (1/2)
    refine ⟨ell, h, hh, slope curve curve hh.1 he, ?_, ?_⟩
    · have h1 := slope curve curve hh.1 he
      intro hz
      rw [hz, map_zero] at h1
      norm_num at h1
    · rintro ⟨f, _, hf⟩
      exact obstruct f ((slope curve curve hh.1 hf).symm.trans (slope curve curve hh.1 he))
end
