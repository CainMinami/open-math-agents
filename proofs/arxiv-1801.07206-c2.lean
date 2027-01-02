import OMAStatements.S_arxiv_1801_07206_c2
import Mathlib

namespace KdVFeedback

open Set MeasureTheory

lemma ftc {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 L))
    (hd : ∀ x ∈ Ioo 0 L, HasDerivAt f (f' x) x) (hc' : ContinuousOn f' (Icc 0 L)) :
    ∫ x in (0:ℝ)..L, f' x = f L - f 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le hc hd
    (hc'.intervalIntegrable_of_Icc hL.le)

lemma mono {L : ℝ} (hL : 0 < L) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L)) (hg : ContinuousOn g (Icc 0 L))
    (h : ∀ x ∈ Ioo 0 L, f x ≤ g x) : ∫ x in (0:ℝ)..L, f x ≤ ∫ x in (0:ℝ)..L, g x :=
  intervalIntegral.integral_mono_on_of_le_Ioo hL.le (hf.intervalIntegrable_of_Icc hL.le)
    (hg.intervalIntegrable_of_Icc hL.le) h

/-- `u(x)^2 ≤ ∫ (u^2 + p^2)` -/
lemma sup_bound {L : ℝ} {u p : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 L)) (hp : ContinuousOn p (Icc 0 L))
    (hd : ∀ x ∈ Ioo 0 L, HasDerivAt u (p x) x) (h0 : u 0 = 0) :
    ∀ x ∈ Ioo 0 L, u x ^ 2 ≤ (∫ x in (0:ℝ)..L, u x ^ 2) + ∫ x in (0:ℝ)..L, p x ^ 2 := by
  intro x hx
  have hs : Icc 0 x ⊆ Icc 0 L := Icc_subset_Icc le_rfl hx.2.le
  have hL : 0 < L := hx.1.trans hx.2
  have h1 := ftc hx.1 (f := fun y => u y ^ 2) (f' := fun y => 2 * u y * p y) ((hu.mono hs).pow 2)
    (fun y hy => by simpa using (hd y ⟨hy.1, hy.2.trans hx.2⟩).fun_pow 2)
    ((continuousOn_const.mul (hu.mono hs)).mul (hp.mono hs))
  have h2 := mono hx.1 (f := fun y => 2 * u y * p y) (g := fun y => u y ^ 2 + p y ^ 2)
    ((continuousOn_const.mul (hu.mono hs)).mul (hp.mono hs)) (((hu.mono hs).pow 2).add ((hp.mono hs).pow 2))
    (fun y _ => by nlinarith [sq_nonneg (u y - p y)])
  have hup : ContinuousOn (fun y => u y ^ 2 + p y ^ 2) (Icc 0 L) := (hu.pow 2).add (hp.pow 2)
  have h3 : ∫ y in (0:ℝ)..x, (u y ^ 2 + p y ^ 2) ≤ ∫ y in (0:ℝ)..L, (u y ^ 2 + p y ^ 2) :=
    intervalIntegral.integral_mono_interval le_rfl hx.1.le hx.2.le
      (Filter.Eventually.of_forall fun y => by positivity) (hup.intervalIntegrable_of_Icc hL.le)
  have iu : IntervalIntegrable (fun y => u y ^ 2) volume 0 L := (hu.pow 2).intervalIntegrable_of_Icc hL.le
  have ip : IntervalIntegrable (fun y => p y ^ 2) volume 0 L := (hp.pow 2).intervalIntegrable_of_Icc hL.le
  rw [intervalIntegral.integral_add iu ip] at h3
  simp only [h0] at h1
  norm_num at h1
  linarith

/-- `u(L)^4 ≤ 4 ∫ u^2 ∫ p^2` -/
lemma trace_bound {L : ℝ} (hL : 0 < L) {u p : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 L)) (hp : ContinuousOn p (Icc 0 L))
    (hd : ∀ x ∈ Ioo 0 L, HasDerivAt u (p x) x) (h0 : u 0 = 0) :
    (u L ^ 2) ^ 2 ≤ 4 * (∫ x in (0:ℝ)..L, u x ^ 2) * ∫ x in (0:ℝ)..L, p x ^ 2 := by
  have h1 := ftc hL (f := fun y => u y ^ 2) (f' := fun y => 2 * u y * p y) (hu.pow 2)
    (fun y hy => by simpa using (hd y hy).fun_pow 2) ((continuousOn_const.mul hu).mul hp)
  have iu : IntervalIntegrable (fun y => u y ^ 2) volume 0 L := (hu.pow 2).intervalIntegrable_of_Icc hL.le
  have ip : IntervalIntegrable (fun y => p y ^ 2) volume 0 L := (hp.pow 2).intervalIntegrable_of_Icc hL.le
  have iup : IntervalIntegrable (fun y => 2 * u y * p y) volume 0 L :=
    ((continuousOn_const.mul hu).mul hp).intervalIntegrable_of_Icc hL.le
  have key : ∀ s : ℝ, 0 ≤ (∫ x in (0:ℝ)..L, u x ^ 2) * (s * s) + (-(u L ^ 2)) * s + ∫ x in (0:ℝ)..L, p x ^ 2 := by
    intro s
    have h2 : 0 ≤ ∫ x in (0:ℝ)..L, (s * u x - p x) ^ 2 :=
      intervalIntegral.integral_nonneg hL.le fun y _ => sq_nonneg _
    have h3 : ∫ x in (0:ℝ)..L, (s * u x - p x) ^ 2 =
        ∫ x in (0:ℝ)..L, (s ^ 2 * u x ^ 2 - s * (2 * u x * p x) + p x ^ 2) := by
      congr 1; ext y; ring
    rw [h3, intervalIntegral.integral_add ((iu.const_mul _).sub (iup.const_mul _)) ip,
      intervalIntegral.integral_sub (iu.const_mul _) (iup.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, h1] at h2
    simp only [h0] at h2
    nlinarith
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

/-- the weight -/
noncomputable def T (a L x : ℝ) : ℝ := Real.tan (a * (x - L / 2))

lemma cos_pos' {a L x : ℝ} (ha : 0 < a) (haL : a * L < Real.pi) (hx : x ∈ Icc 0 L) :
    0 < Real.cos (a * (x - L / 2)) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [hx.1, hx.2, mul_le_mul_of_nonneg_left hx.1 ha.le, mul_le_mul_of_nonneg_left hx.2 ha.le]

lemma T_deriv {a L x : ℝ} (ha : 0 < a) (haL : a * L < Real.pi) (hx : x ∈ Icc 0 L) :
    HasDerivAt (T a L) (a * (1 + T a L x ^ 2)) x := by
  have hc := cos_pos' ha haL hx
  have h1 : HasDerivAt (fun y => a * (y - L / 2)) (a * 1) x := ((hasDerivAt_id x).sub_const _).const_mul a
  have h2 := (Real.hasDerivAt_tan hc.ne').comp x h1
  refine h2.congr_deriv ?_
  unfold T
  rw [← Real.inv_one_add_tan_sq hc.ne', one_div, inv_inv]
  ring

/-- The basic weighted energy inequality at one time. -/
lemma basic {a L K η κ : ℝ} (ha : 0 < a) (hL : 0 < L) (haL : a * L < Real.pi) (hη : η ≤ 1)
    {u p q r v : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 L)) (hp : ContinuousOn p (Icc 0 L))
    (hq : ContinuousOn q (Icc 0 L)) (hr : ContinuousOn r (Icc 0 L)) (hv : ContinuousOn v (Icc 0 L))
    (hd : ∀ x ∈ Ioo 0 L, HasDerivAt u (p x) x ∧ HasDerivAt p (q x) x ∧ HasDerivAt q (r x) x)
    (he : ∀ x ∈ Ioo 0 L, v x + p x + r x + κ * (u x * p x) = 0)
    (h0 : u 0 = 0) (hpL : p L = 0) (huL : u L = q L) (hφ0 : 0 ≤ K + T a L 0 / a) :
    ∫ x in (0:ℝ)..L, 2 * (K + T a L x / a) * u x * v x ≤
      (-3 * (K + T a L L / a) + (2 - 3 * η) * (2 * a * T a L L * (1 + T a L L ^ 2))) * u L ^ 2
        - 2 / 3 * κ * (K + T a L L / a) * u L ^ 3
      + ∫ x in (0:ℝ)..L, (-3 * η * (1 + T a L x ^ 2) * p x ^ 2
        + ((1 + T a L x ^ 2) * (1 - 4 * a ^ 2) + 6 * η * a ^ 2 * (1 + T a L x ^ 2) ^ 2) * u x ^ 2
        + 2 / 3 * κ * (1 + T a L x ^ 2) * u x ^ 3) := by
  have hT : ContinuousOn (T a L) (Icc 0 L) := fun x hx => (T_deriv ha haL hx).continuousAt.continuousWithinAt
  set F : ℝ → ℝ := fun x => -(K + T a L x / a) * u x ^ 2 - 2 * (K + T a L x / a) * u x * q x
      + (K + T a L x / a) * p x ^ 2 + 2 * (1 + T a L x ^ 2) * u x * p x
      - (2 * a * T a L x * (1 + T a L x ^ 2)) * u x ^ 2 - 2 / 3 * κ * (K + T a L x / a) * u x ^ 3
      + 3 * (1 - η) * (2 * a * T a L x * (1 + T a L x ^ 2)) * u x ^ 2 with hF
  set R : ℝ → ℝ := fun x => -3 * η * (1 + T a L x ^ 2) * p x ^ 2
        + ((1 + T a L x ^ 2) * (1 - 4 * a ^ 2) + 6 * η * a ^ 2 * (1 + T a L x ^ 2) ^ 2) * u x ^ 2
        + 2 / 3 * κ * (1 + T a L x ^ 2) * u x ^ 3 with hR
  set F' : ℝ → ℝ := fun x => 2 * (K + T a L x / a) * u x * (-p x - r x - κ * (u x * p x))
      - R x + 3 * (1 - η) * (1 + T a L x ^ 2) * (p x + 2 * a * T a L x * u x) ^ 2 with hF'
  have hφ : ContinuousOn (fun x => K + T a L x / a) (Icc 0 L) := continuousOn_const.add (hT.div_const a)
  have hRc : ContinuousOn R (Icc 0 L) := by fun_prop
  have hF'c : ContinuousOn F' (Icc 0 L) := by fun_prop
  have hFc : ContinuousOn F (Icc 0 L) := by fun_prop
  have hFd : ∀ x ∈ Ioo 0 L, HasDerivAt F (F' x) x := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hd x hx
    have t := T_deriv ha haL (Ioo_subset_Icc_self hx)
    have f := (t.div_const a).const_add K
    have g := (t.pow 2).const_add 1
    have g' := (t.const_mul (2 * a)).mul g
    have := (((((((f.neg.mul (h1.pow 2)).sub (((f.const_mul 2).mul h1).mul h3)).add (f.mul (h2.pow 2))).add
      (((g.const_mul 2).mul h1).mul h2)).sub (g'.mul (h1.pow 2))).sub ((f.const_mul (2 / 3 * κ)).mul (h1.pow 3))).add
      ((g'.const_mul (3 * (1 - η))).mul (h1.pow 2)))
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    · simp only [hF', hR, Pi.pow_apply, Pi.neg_apply, Pi.mul_apply]
      field_simp
      ring
    · simp only [hF, Pi.pow_apply, Pi.neg_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  have h1 := ftc hL hFc hFd hF'c
  have hle : ∫ x in (0:ℝ)..L, 2 * (K + T a L x / a) * u x * v x ≤ ∫ x in (0:ℝ)..L, (F' x + R x) := by
    apply mono hL (by fun_prop) (hF'c.add hRc)
    intro x hx
    have e := he x hx
    have e' : v x = -p x - r x - κ * (u x * p x) := by linarith
    have : 0 ≤ 3 * (1 - η) * (1 + T a L x ^ 2) * (p x + 2 * a * T a L x * u x) ^ 2 := by
      have : 0 ≤ 1 - η := by linarith
      positivity
    simp only [hF', e', Pi.add_apply]
    linarith
  rw [intervalIntegral.integral_add (hF'c.intervalIntegrable_of_Icc hL.le) (hRc.intervalIntegrable_of_Icc hL.le),
    h1] at hle
  have hFL : F L = (-3 * (K + T a L L / a) + (2 - 3 * η) * (2 * a * T a L L * (1 + T a L L ^ 2))) * u L ^ 2
        - 2 / 3 * κ * (K + T a L L / a) * u L ^ 3 := by
    simp only [hF, hpL, ← huL]; ring
  have hF0 : 0 ≤ F 0 := by
    simp only [hF, h0]
    have : 0 ≤ (K + T a L 0 / a) * p 0 ^ 2 := by positivity
    nlinarith
  linarith

/-- pointwise cubic bound -/
lemma cube {y m s : ℝ} (hs : 0 < s) (hm : y ^ 2 ≤ m) : |y| ^ 3 ≤ (s / 2 + m / (2 * s)) * y ^ 2 := by
  have h1 : |y| ≤ s / 2 + y ^ 2 / (2 * s) := by
    have : s / 2 + y ^ 2 / (2 * s) - |y| = (|y| - s) ^ 2 / (2 * s) := by
      rw [← sq_abs y]; field_simp; ring
    have h : 0 ≤ (|y| - s) ^ 2 / (2 * s) := by positivity
    linarith
  have h2 : y ^ 2 / (2 * s) ≤ m / (2 * s) := by gcongr
  calc |y| ^ 3 = |y| * y ^ 2 := by rw [← sq_abs y]; ring
    _ ≤ _ := by gcongr; linarith

lemma bdry {a G φ t η : ℝ} (ha : 0 < a) (h0 : 0 ≤ η) (h1 : η ≤ 1) (ht : |t| ≤ G) (hG : 1 + t ^ 2 ≤ G)
    (hφ : 1 + 4 * a * G ^ 2 ≤ φ) : -3 * φ + (2 - 3 * η) * (2 * a * t * (1 + t ^ 2)) ≤ -φ := by
  have h3 : |t * (1 + t ^ 2)| ≤ G * G := by
    rw [abs_mul, abs_of_pos (show 0 < 1 + t ^ 2 by positivity)]
    exact mul_le_mul ht hG (by positivity) ((abs_nonneg _).trans ht)
  have h4 : |(2 - 3 * η) * (t * (1 + t ^ 2))| ≤ 2 * (G * G) := by
    rw [abs_mul]
    exact mul_le_mul (by rw [abs_le]; constructor <;> linarith) h3 (abs_nonneg _) (by norm_num)
  have h5 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h4) (show 0 ≤ 2 * a by positivity)
  have h6 : 0 ≤ a * G ^ 2 := by positivity
  linarith

lemma traceCube {φ U P η y : ℝ} (hP : 0 ≤ P) (h : (y ^ 2) ^ 2 ≤ 4 * U * P) (hφ : 0 ≤ φ) (hη : φ * U ≤ η) :
    -(2 / 3 * 1 * φ * y ^ 3) ≤ φ * y ^ 2 + 2 * η * P := by
  have c1 := cube (y := y) (m := y ^ 2) one_pos le_rfl
  have c2 : -(y ^ 3) ≤ |y| ^ 3 := by rw [← abs_pow]; exact neg_le_abs _
  have c3 : -(y ^ 3) ≤ y ^ 2 / 2 + 2 * U * P := by linarith
  have c6 := mul_le_mul_of_nonneg_right hη hP
  have c7 := mul_le_mul_of_nonneg_left c3 (show 0 ≤ 2 / 3 * φ by linarith)
  have c8 : 0 ≤ φ * y ^ 2 := by positivity
  have c9 : 0 ≤ η * P := by
    have : 0 ≤ U * P := by nlinarith [sq_nonneg (y ^ 2)]
    have := mul_nonneg hφ this
    linarith
  linarith

lemma interior {a G g η m X y p B : ℝ} (h0 : 0 ≤ η) (hηe : 6 * η * a ^ 2 * G = m / 2) (hm0 : 0 < m)
    (hm : m = 4 * a ^ 2 - 1) (h1 : g ≤ G) (h2 : 1 ≤ g) (h3 : X ≤ B * y ^ 2) :
    -3 * η * g * p ^ 2 + (g * (1 - 4 * a ^ 2) + 6 * η * a ^ 2 * g ^ 2) * y ^ 2 + X
      ≤ -3 * η * p ^ 2 + (-(m / 2) + B) * y ^ 2 := by
  have h4 : 0 ≤ 3 * η * (g - 1) * p ^ 2 := by
    have : 0 ≤ g - 1 := by linarith
    positivity
  have h5 : 6 * η * a ^ 2 * g ^ 2 ≤ m / 2 * g := by
    rw [← hηe]
    have : 0 ≤ 6 * η * a ^ 2 * g * (G - g) := by
      have : 0 ≤ G - g := by linarith
      positivity
    nlinarith
  have h6 : g * (1 - 4 * a ^ 2) + 6 * η * a ^ 2 * g ^ 2 ≤ -(m / 2) := by
    have : g * (1 - 4 * a ^ 2) = -(m * g) := by rw [hm]; ring
    rw [this]; nlinarith
  have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg y)
  linarith

lemma cubeG {y M s g G : ℝ} (hs : 0 < s) (hg : 0 ≤ g) (hG : g ≤ G) (hM : y ^ 2 ≤ M) :
    2 / 3 * 1 * g * y ^ 3 ≤ 2 / 3 * G * (s / 2 + M / (2 * s)) * y ^ 2 := by
  have h3 := cube hs hM
  have h4 : y ^ 3 ≤ |y| ^ 3 := by rw [← abs_pow]; exact le_abs_self _
  have h0 : 0 ≤ G := hg.trans hG
  calc 2 / 3 * 1 * g * y ^ 3 ≤ 2 / 3 * 1 * g * |y| ^ 3 := by gcongr
    _ ≤ 2 / 3 * 1 * G * ((s / 2 + M / (2 * s)) * y ^ 2) := by gcongr
    _ = _ := by ring

lemma absorb {m G s μ η U P : ℝ} (hm0 : 0 < m) (hG : 0 < G) (hη : 0 < η) (hU0 : 0 ≤ U) (hP0 : 0 ≤ P)
    (hs : s = 3 * m / (8 * G)) (hμ : μ = min (m / 8) η) (e2 : U ≤ 3 * s * μ / G) :
    2 / 3 * G * (s / 2 + (U + P) / (2 * s)) * U ≤ m / 4 * U + η * P := by
  have hs0 : 0 < s := by rw [hs]; positivity
  have e1 : 2 / 3 * G * (s / 2) = m / 8 := by rw [hs]; field_simp
  have e3 : 2 / 3 * G * ((U + P) / (2 * s)) * U ≤ 2 / 3 * G * ((U + P) / (2 * s)) * (3 * s * μ / G) := by gcongr
  have e4 : 2 / 3 * G * ((U + P) / (2 * s)) * (3 * s * μ / G) = μ * (U + P) := by field_simp
  have e5 := mul_le_mul_of_nonneg_right (hμ.le.trans (min_le_left (m / 8) η)) hU0
  have e6 := mul_le_mul_of_nonneg_right (hμ.le.trans (min_le_right (m / 8) η)) hP0
  calc _ = 2 / 3 * G * (s / 2) * U + 2 / 3 * G * ((U + P) / (2 * s)) * U := by ring
    _ ≤ _ := by rw [e1]; linarith

lemma step {L a G m η K s μ δ : ℝ} (hL : 0 < L) (ha : 0 < a) (haL : a * L < Real.pi)
    (hT : ContinuousOn (T a L) (Icc 0 L)) (hG : ∀ x ∈ Icc 0 L, 1 + T a L x ^ 2 ≤ G) (hG1 : 1 ≤ G)
    (hTG : ∀ x ∈ Icc 0 L, |T a L x| ≤ G) (hm : m = 4 * a ^ 2 - 1) (hm0 : 0 < m) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hηe : 6 * η * a ^ 2 * G = m / 2)
    (hφb : ∀ x ∈ Icc 0 L, 1 + 4 * a * G ^ 2 ≤ K + T a L x / a ∧ K + T a L x / a ≤ 2 * K) (hK1 : 1 ≤ K)
    (h4a : 0 ≤ 4 * a * G ^ 2) (hs : s = 3 * m / (8 * G)) (hs0 : 0 < s) (hμ : μ = min (m / 8) η)
    (hδ : δ = min (3 * s * μ / G) (η / (2 * K)))
    (hφ : ContinuousOn (fun x => K + T a L x / a) (Icc 0 L)) :
      ∀ κ : ℝ, (κ = 0 ∨ κ = 1) → ∀ u p q r v : ℝ → ℝ, ContinuousOn u (Icc 0 L) → ContinuousOn p (Icc 0 L) →
        ContinuousOn q (Icc 0 L) → ContinuousOn r (Icc 0 L) → ContinuousOn v (Icc 0 L) →
        (∀ x ∈ Ioo 0 L, HasDerivAt u (p x) x ∧ HasDerivAt p (q x) x ∧ HasDerivAt q (r x) x) →
        (∀ x ∈ Ioo 0 L, v x + p x + r x + κ * (u x * p x) = 0) →
        u 0 = 0 → p L = 0 → u L = q L →
        (κ = 0 ∨ ∫ x in (0:ℝ)..L, (K + T a L x / a) * u x ^ 2 ≤ δ) →
        ∫ x in (0:ℝ)..L, 2 * (K + T a L x / a) * u x * v x ≤
          -(m / (8 * K)) * ∫ x in (0:ℝ)..L, (K + T a L x / a) * u x ^ 2 := by
  intro κ hκ u p q r v hu hp hq hr hv hd he h0 hpL huL hsmall
  have mem0 : (0:ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have memL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hb := basic (K := K) (κ := κ) ha hL haL hη1 hu hp hq hr hv hd he h0 hpL huL
    (by linarith [(hφb 0 mem0).1])
  have iu : IntervalIntegrable (fun y => u y ^ 2) volume 0 L := (hu.pow 2).intervalIntegrable_of_Icc hL.le
  have ip : IntervalIntegrable (fun y => p y ^ 2) volume 0 L := (hp.pow 2).intervalIntegrable_of_Icc hL.le
  set U := ∫ x in (0:ℝ)..L, u x ^ 2 with hU
  set P := ∫ x in (0:ℝ)..L, p x ^ 2 with hP
  have hU0 : 0 ≤ U := intervalIntegral.integral_nonneg hL.le fun y _ => sq_nonneg _
  have hP0 : 0 ≤ P := intervalIntegral.integral_nonneg hL.le fun y _ => sq_nonneg _
  have hV1 : U ≤ ∫ x in (0:ℝ)..L, (K + T a L x / a) * u x ^ 2 :=
    mono hL (by fun_prop) (by fun_prop) fun x hx => by
      have := (hφb x (Ioo_subset_Icc_self hx)).1
      nlinarith [sq_nonneg (u x)]
  have hV2 : ∫ x in (0:ℝ)..L, (K + T a L x / a) * u x ^ 2 ≤ 2 * K * U := by
    rw [hU, ← intervalIntegral.integral_const_mul]
    exact mono hL (by fun_prop) (by fun_prop) fun x hx =>
      mul_le_mul_of_nonneg_right (hφb x (Ioo_subset_Icc_self hx)).2 (sq_nonneg _)
  -- interior
  have hint : ∀ B : ℝ, (∀ x ∈ Ioo 0 L, 2 / 3 * κ * (1 + T a L x ^ 2) * u x ^ 3 ≤ B * u x ^ 2) →
      ∫ x in (0:ℝ)..L, (-3 * η * (1 + T a L x ^ 2) * p x ^ 2
        + ((1 + T a L x ^ 2) * (1 - 4 * a ^ 2) + 6 * η * a ^ 2 * (1 + T a L x ^ 2) ^ 2) * u x ^ 2
        + 2 / 3 * κ * (1 + T a L x ^ 2) * u x ^ 3) ≤ -3 * η * P + (-(m / 2) + B) * U := by
    intro B hB
    rw [hU, hP, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (ip.const_mul _) (iu.const_mul _)]
    refine mono hL (by fun_prop) (by fun_prop) fun x hx => ?_
    have h1 := hG x (Ioo_subset_Icc_self hx)
    have h2 : 1 ≤ 1 + T a L x ^ 2 := by nlinarith [sq_nonneg (T a L x)]
    have h3 := hB x hx
    exact interior hη0.le hηe hm0 hm h1 h2 h3
  -- boundary
  have hbd : (-3 * (K + T a L L / a) + (2 - 3 * η) * (2 * a * T a L L * (1 + T a L L ^ 2))) * u L ^ 2
      ≤ -(K + T a L L / a) * u L ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact bdry ha hη0.le hη1 (hTG L memL) (hG L memL) (hφb L memL).1
  have hc : -(m / (8 * K)) * ∫ x in (0:ℝ)..L, (K + T a L x / a) * u x ^ 2 ≥ -(m / 4) * U := by
    have : m / (8 * K) * ∫ x in (0:ℝ)..L, (K + T a L x / a) * u x ^ 2 ≤ m / (8 * K) * (2 * K * U) := by gcongr
    have e : m / (8 * K) * (2 * K * U) = m / 4 * U := by field_simp; ring
    linarith
  have hφL := (hφb L memL)
  have hφLu : 0 ≤ (K + T a L L / a) * u L ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hηP : 0 ≤ η * P := by positivity
  have hmU : 0 ≤ m * U := by positivity
  rcases hκ with rfl | rfl
  · have h1 := hint 0 (fun x _ => by simp)
    have h2 : 2 / 3 * (0:ℝ) * (K + T a L L / a) * u L ^ 3 = 0 := by ring
    linarith
  · have hUδ : U ≤ δ := by
      rcases hsmall with h | h
      · norm_num at h
      · exact hV1.trans h
    have hsup := sup_bound hu hp (fun x hx => (hd x hx).1) h0
    have htr := trace_bound hL hu hp (fun x hx => (hd x hx).1) h0
    have h1 := hint (2 / 3 * G * (s / 2 + (U + P) / (2 * s))) (fun x hx => by
      exact cubeG hs0 (by positivity) (hG x (Ioo_subset_Icc_self hx)) (hsup x hx))
    have h2 := absorb hm0 (by linarith) hη0 hU0 hP0 hs hμ (hUδ.trans (hδ.le.trans (min_le_left _ _)))
    have h4 : -(2 / 3 * 1 * (K + T a L L / a) * u L ^ 3) ≤ (K + T a L L / a) * u L ^ 2 + 2 * η * P := by
      have c4 : 2 * K * U ≤ η := by
        have := hUδ.trans (hδ.le.trans (min_le_right _ _))
        rw [le_div_iff₀ (by positivity)] at this; linarith
      exact traceCube hP0 htr (by linarith) ((mul_le_mul_of_nonneg_right hφL.2 hU0).trans c4)
    clear_value U P
    linarith

lemma static {L : ℝ} (hL : 0 < L) (hL2 : L < 2 * Real.pi) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 L) ∧ ∃ Φ c δ : ℝ, 0 < Φ ∧ 0 < c ∧ 0 < δ ∧
      (∀ x ∈ Icc 0 L, 1 ≤ φ x ∧ φ x ≤ Φ) ∧
      ∀ κ : ℝ, (κ = 0 ∨ κ = 1) → ∀ u p q r v : ℝ → ℝ, ContinuousOn u (Icc 0 L) → ContinuousOn p (Icc 0 L) →
        ContinuousOn q (Icc 0 L) → ContinuousOn r (Icc 0 L) → ContinuousOn v (Icc 0 L) →
        (∀ x ∈ Ioo 0 L, HasDerivAt u (p x) x ∧ HasDerivAt p (q x) x ∧ HasDerivAt q (r x) x) →
        (∀ x ∈ Ioo 0 L, v x + p x + r x + κ * (u x * p x) = 0) →
        u 0 = 0 → p L = 0 → u L = q L →
        (κ = 0 ∨ ∫ x in (0:ℝ)..L, φ x * u x ^ 2 ≤ δ) →
        ∫ x in (0:ℝ)..L, 2 * φ x * u x * v x ≤ -c * ∫ x in (0:ℝ)..L, φ x * u x ^ 2 := by
  obtain ⟨a, ha1, ha2⟩ : ∃ a, 1 / 2 < a ∧ a < Real.pi / L := by
    apply exists_between
    rw [lt_div_iff₀ hL]; linarith
  have ha : 0 < a := by linarith
  have haL : a * L < Real.pi := (lt_div_iff₀ hL).1 ha2
  have hT : ContinuousOn (T a L) (Icc 0 L) := fun x hx => (T_deriv ha haL hx).continuousAt.continuousWithinAt
  obtain ⟨G, hG⟩ : ∃ G, ∀ x ∈ Icc 0 L, 1 + T a L x ^ 2 ≤ G := by
    obtain ⟨G, hG⟩ := isCompact_Icc.bddAbove_image (f := fun x => 1 + T a L x ^ 2) (K := Icc 0 L) (by fun_prop)
    exact ⟨G, fun x hx => hG (mem_image_of_mem _ hx)⟩
  have hG1 : 1 ≤ G := le_trans (by nlinarith [sq_nonneg (T a L 0)]) (hG 0 ⟨le_rfl, hL.le⟩)
  have hTG : ∀ x ∈ Icc 0 L, |T a L x| ≤ G := fun x hx => by
    have := hG x hx
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (T a L x - 1), sq_nonneg (T a L x + 1)]
  obtain ⟨m, hm⟩ : ∃ z, z = 4 * a ^ 2 - 1 := ⟨_, rfl⟩
  have hm0 : 0 < m := by nlinarith
  obtain ⟨η, hη⟩ : ∃ z, z = m / (12 * a ^ 2 * G) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]; nlinarith [sq_nonneg a, mul_le_mul_of_nonneg_left hG1 (sq_nonneg a)]
  have hηe : 6 * η * a ^ 2 * G = m / 2 := by rw [hη]; field_simp; ring
  obtain ⟨K, hK⟩ : ∃ z, z = 1 + G / a + 4 * a * G ^ 2 := ⟨_, rfl⟩
  have hφb : ∀ x ∈ Icc 0 L, 1 + 4 * a * G ^ 2 ≤ K + T a L x / a ∧ K + T a L x / a ≤ 2 * K := by
    intro x hx
    obtain ⟨h1, h2⟩ := abs_le.1 (hTG x hx)
    have h3 : -G / a ≤ T a L x / a := by gcongr
    have h4 : T a L x / a ≤ G / a := by gcongr
    have h5 : 0 ≤ 4 * a * G ^ 2 := by positivity
    constructor
    · rw [hK]; rw [neg_div] at h3; linarith
    · rw [hK]; linarith
  have hK1 : 1 ≤ K := by rw [hK]; have : 0 ≤ G / a + 4 * a * G ^ 2 := by positivity
                         linarith
  have h4a : 0 ≤ 4 * a * G ^ 2 := by positivity
  -- smallness
  obtain ⟨s, hs⟩ : ∃ z, z = 3 * m / (8 * G) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  obtain ⟨μ, hμ⟩ : ∃ z, z = min (m / 8) η := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; exact lt_min (by positivity) hη0
  obtain ⟨δ, hδ⟩ : ∃ z, z = min (3 * s * μ / G) (η / (2 * K)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (by positivity) (by positivity)
  refine ⟨fun x => K + T a L x / a, continuousOn_const.add (hT.div_const a), 2 * K, m / (8 * K), δ,
    by positivity, by positivity, hδ0, fun x hx => ⟨by linarith [(hφb x hx).1], (hφb x hx).2⟩,
    step hL ha haL hT hG hG1 hTG hm hm0 hη0 hη1 hηe hφb hK1 h4a hs hs0 hμ hδ (continuousOn_const.add (hT.div_const a))⟩
/-- a small quantity with `f' ≤ -c f` while small decays exponentially -/
lemma decay {f f' : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hf : ContinuousOn f (Ici 0))
    (hd : ∀ t > 0, HasDerivAt f (f' t) t) (P : Prop) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t > 0, (P ∨ f t ≤ δ) → f' t ≤ -c * f t) (h0 : P ∨ f 0 < δ) :
    ∀ t ≥ 0, f t ≤ f 0 * Real.exp (-c * t) := by
  have hs : ∀ t > 0, P ∨ f t ≤ δ := by
    intro t ht
    rcases h0 with h0 | h0
    · exact Or.inl h0
    right
    have hc0 : ContinuousWithinAt f (Ici 0) 0 := hf 0 self_mem_Ici
    have h1 : ∀ᶠ y in nhdsWithin 0 (Ioi 0), f y < δ :=
      (hc0.mono Ioi_subset_Ici_self).eventually_lt_const h0
    have h2 : ∀ᶠ y in nhdsWithin (0:ℝ) (Ioi 0), y ∈ Ioo 0 t := Ioo_mem_nhdsGT ht
    obtain ⟨e, he1, he2⟩ := (h1.and h2).exists
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := f) (f' := f') (a := e) (b := t)
      (B := fun _ => δ) (B' := fun _ => 0)
      (hf.mono fun x hx => he2.1.le.trans hx.1)
      (fun x hx => (hd x (he2.1.trans_le hx.1)).hasDerivWithinAt) he1.le continuousOn_const
      (fun x _ => hasDerivWithinAt_const _ _ _) ?_ ⟨he2.2.le, le_rfl⟩
    intro x hx hxe
    have := h x (he2.1.trans_le hx.1) (Or.inr hxe.le)
    rw [hxe] at this
    nlinarith
  have hanti : AntitoneOn (fun t => f t * Real.exp (c * t)) (Ici 0) := by
    have hE : ∀ t, HasDerivAt (fun t => Real.exp (c * t)) (Real.exp (c * t) * (c * 1)) t := fun t =>
      ((hasDerivAt_id t).const_mul c).exp
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) (hf.mul (by fun_prop))
    · intro t ht; rw [interior_Ici] at ht
      exact ((hd t ht).mul (hE t)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      have := ((hd t ht).mul (hE t)).deriv
      have h3 := h t ht (hs t ht)
      have e := Real.exp_pos (c * t)
      change deriv (f * fun t => Real.exp (c * t)) t ≤ 0
      rw [this]
      nlinarith
  intro t ht
  have := hanti self_mem_Ici ht ht
  simp only [mul_zero, Real.exp_zero, mul_one] at this
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact this

lemma solution_decay {L κ c Φ δ : ℝ} (hL : 0 < L) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 L)) (hΦ : 0 < Φ)
    (hc : 0 < c) (hδ : 0 < δ) (hb : ∀ x ∈ Icc 0 L, 1 ≤ φ x ∧ φ x ≤ Φ)
    (H : ∀ u p q r v : ℝ → ℝ, ContinuousOn u (Icc 0 L) → ContinuousOn p (Icc 0 L) →
        ContinuousOn q (Icc 0 L) → ContinuousOn r (Icc 0 L) → ContinuousOn v (Icc 0 L) →
        (∀ x ∈ Ioo 0 L, HasDerivAt u (p x) x ∧ HasDerivAt p (q x) x ∧ HasDerivAt q (r x) x) →
        (∀ x ∈ Ioo 0 L, v x + p x + r x + κ * (u x * p x) = 0) →
        u 0 = 0 → p L = 0 → u L = q L →
        (κ = 0 ∨ ∫ x in (0:ℝ)..L, φ x * u x ^ 2 ≤ δ) →
        ∫ x in (0:ℝ)..L, 2 * φ x * u x * v x ≤ -c * ∫ x in (0:ℝ)..L, φ x * u x ^ 2)
    {u : ℝ → ℝ → ℝ} (hu : OMA.S_arxiv_1801_07206_c2.IsClassicalSolution κ L u)
    (h0 : κ = 0 ∨ ∫ x in (0:ℝ)..L, u 0 x ^ 2 ≤ δ / (2 * Φ)) :
    ∀ t : ℝ, 0 ≤ t → ∫ x in (0 : ℝ)..L, u t x ^ 2 ≤ Φ * Real.exp (-c * t) * ∫ x in (0 : ℝ)..L, u 0 x ^ 2 := by
  obtain ⟨ut, ux, uxx, uxxx, cu, ⟨cut, cux, cuxx, cuxxx⟩, hd, hpde, hbc⟩ := hu
  have slice : ∀ {g : ℝ → ℝ → ℝ} {S : Set ℝ}, ContinuousOn (Function.uncurry g) (S ×ˢ Icc 0 L) → ∀ t ∈ S,
      ContinuousOn (g t) (Icc 0 L) := by
    intro g S hg t ht
    exact hg.comp (f := fun x => (t, x)) (by fun_prop) fun x hx => ⟨ht, hx⟩
  have hlow : ∀ t ≥ 0, ∫ x in (0:ℝ)..L, u t x ^ 2 ≤ ∫ x in (0:ℝ)..L, φ x * u t x ^ 2 := fun t ht => by
    have := slice cu t ht
    exact mono hL (by fun_prop) (by fun_prop) fun x hx => by
      have := (hb x (Ioo_subset_Icc_self hx)).1
      nlinarith [sq_nonneg (u t x)]
  have hupp : ∫ x in (0:ℝ)..L, φ x * u 0 x ^ 2 ≤ Φ * ∫ x in (0:ℝ)..L, u 0 x ^ 2 := by
    have := slice cu 0 self_mem_Ici
    rw [← intervalIntegral.integral_const_mul]
    exact mono hL (by fun_prop) (by fun_prop) fun x hx =>
      mul_le_mul_of_nonneg_right (hb x (Ioo_subset_Icc_self hx)).2 (sq_nonneg _)
  have hVc : ContinuousOn (fun t => ∫ x in (0:ℝ)..L, φ x * u t x ^ 2) (Ici 0) := by
    have e : Continuous (fun z : ℝ × ℝ => φ (max 0 (min z.2 L)) * u (max z.1 0) (max 0 (min z.2 L)) ^ 2) := by
      have m2 : ∀ y : ℝ, max 0 (min y L) ∈ Icc 0 L := fun y =>
        ⟨le_max_left _ _, max_le hL.le (min_le_right _ _)⟩
      have e1 : Continuous (fun z : ℝ × ℝ => φ (max 0 (min z.2 L))) :=
        hφ.comp_continuous (by fun_prop) fun z => m2 _
      have e2 : Continuous (fun z : ℝ × ℝ => Function.uncurry u (max z.1 0, max 0 (min z.2 L))) :=
        cu.comp_continuous (by fun_prop) fun z => ⟨mem_Ici.2 (le_max_right _ _), m2 _⟩
      exact e1.mul (e2.pow 2)
    have e3 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun t x => φ (max 0 (min x L)) * u (max t 0) (max 0 (min x L)) ^ 2) e 0 L
    refine e3.continuousOn.congr fun t ht => ?_
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hL.le] at hx
    simp only [min_eq_left hx.2, max_eq_right hx.1, max_eq_left (mem_Ici.1 ht)]
  have hVd : ∀ t > 0, HasDerivAt (fun t => ∫ x in (0:ℝ)..L, φ x * u t x ^ 2)
      (∫ x in (0:ℝ)..L, 2 * φ x * u t x * ut t x) t := by
    intro t ht
    have hsub : Icc (t / 2) (2 * t) ×ˢ Icc 0 L ⊆ Ioi 0 ×ˢ Icc 0 L :=
      prod_mono (fun s hs => lt_of_lt_of_le (by positivity) hs.1) le_rfl
    have cF : ContinuousOn (fun z : ℝ × ℝ => 2 * φ z.2 * u z.1 z.2 * ut z.1 z.2) (Icc (t / 2) (2 * t) ×ˢ Icc 0 L) := by
      have c1 : ContinuousOn (fun z : ℝ × ℝ => φ z.2) (Icc (t / 2) (2 * t) ×ˢ Icc 0 L) :=
        hφ.comp (by fun_prop) fun z hz => hz.2
      have c2 : ContinuousOn (fun z : ℝ × ℝ => u z.1 z.2) (Icc (t / 2) (2 * t) ×ˢ Icc 0 L) :=
        cu.mono (hsub.trans (prod_mono Ioi_subset_Ici_self le_rfl))
      have c3 : ContinuousOn (fun z : ℝ × ℝ => ut z.1 z.2) (Icc (t / 2) (2 * t) ×ˢ Icc 0 L) := cut.mono hsub
      exact ((continuousOn_const.mul c1).mul c2).mul c3
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn cF
    have hnb : Icc (t / 2) (2 * t) ∈ nhds t := Icc_mem_nhds (by linarith) (by linarith)
    have cs : ∀ s ≥ 0, ContinuousOn (fun x => φ x * u s x ^ 2) (Icc 0 L) := fun s hs => hφ.mul ((slice cu s hs).pow 2)
    have hI : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 L) →
        AEStronglyMeasurable g (volume.restrict (Set.uIoc 0 L)) := fun hg => by
      rw [uIoc_of_le hL.le]
      exact (hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ L := by simp [ae_iff, measure_singleton]
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun s x => φ x * u s x ^ 2) (F' := fun s x => 2 * φ x * u s x * ut s x) (bound := fun _ => B) hnb
      ?_ ((cs t ht.le).intervalIntegrable_of_Icc hL.le) ?_ ?_ intervalIntegrable_const ?_).2
    · filter_upwards [hnb] with s hs
      exact hI (cs s (le_trans (by positivity) hs.1))
    · exact hI (((continuousOn_const.mul hφ).mul (slice cu t (le_of_lt ht))).mul (slice cut t ht))
    · refine Filter.Eventually.of_forall fun x hx s hs => ?_
      rw [uIoc_of_le hL.le] at hx
      exact hB (s, x) ⟨hs, Ioc_subset_Icc_self hx⟩
    · filter_upwards [hne] with x hxL hx s hs
      rw [uIoc_of_le hL.le] at hx
      have h1 := (hd s (lt_of_lt_of_le (by positivity) hs.1) x ⟨hx.1, lt_of_le_of_ne hx.2 hxL⟩).1
      refine ((h1.fun_pow 2).const_mul (φ x)).congr_deriv ?_
      norm_num; ring
  have hmain := decay hc hVc hVd (κ = 0) hδ (fun t ht h => by
      have hb' := hbc t ht
      exact H (u t) (ux t) (uxx t) (uxxx t) (ut t) (slice cu t (le_of_lt ht)) (slice cux t ht) (slice cuxx t ht)
        (slice cuxxx t ht) (slice cut t ht) (fun x hx => (hd t ht x hx).2) (hpde t ht) hb'.1 hb'.2.1 hb'.2.2 h)
    (h0.imp id fun h => by
      refine hupp.trans_lt ?_
      have := mul_le_mul_of_nonneg_left h hΦ.le
      have e : Φ * (δ / (2 * Φ)) = δ / 2 := by field_simp
      linarith)
  intro t ht
  refine (hlow t ht).trans ((hmain t ht).trans ?_)
  have := mul_le_mul_of_nonneg_right hupp (Real.exp_pos (-c * t)).le
  linarith

lemma eig {L : ℝ} (hL : 0 < L) {lam : ℂ} (h : OMA.S_arxiv_1801_07206_c2.IsEigenvalue L lam) : lam.re < 0 := by
  obtain ⟨u, p, q, r, ⟨hu, hp, hq, hr⟩, hd, he, ⟨h0, hpL, huL⟩, x₀, hx₀, hne⟩ := h
  by_contra hre
  push Not at hre
  have e1 := ftc hL (f := fun x => -inner ℝ (u x) (q x) + ‖p x‖ ^ 2 / 2 - ‖u x‖ ^ 2 / 2)
    (f' := fun x => lam.re * ‖u x‖ ^ 2) (by fun_prop) (fun x hx => by
      obtain ⟨d1, d2, d3⟩ := hd x hx
      have := (((d1.inner ℝ d3).neg).add (d2.norm_sq.div_const 2)).sub (d1.norm_sq.div_const 2)
      refine this.congr_deriv ?_
      have hr' : r x = -p x - lam * u x := by rw [← he x hx]; ring
      have hn : ‖u x‖ ^ 2 = (u x).re ^ 2 + (u x).im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hr', hn]
      simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_im]
      ring) (by fun_prop)
  have e2 : 0 ≤ ∫ x in (0:ℝ)..L, lam.re * ‖u x‖ ^ 2 :=
    intervalIntegral.integral_nonneg hL.le fun x _ => by positivity
  have e3 : ‖u L‖ ^ 2 = 0 := by
    rw [e1] at e2
    simp only [h0, hpL, ← huL, real_inner_self_eq_norm_sq, norm_zero, inner_zero_left] at e2
    nlinarith [sq_nonneg ‖p 0‖, sq_nonneg ‖u L‖]
  set N : ℝ → ℝ := fun x => ‖u x‖ ^ 2 + ‖p x‖ ^ 2 + ‖q x‖ ^ 2 with hN
  set M := 4 + ‖lam‖ with hM
  have hM0 : 0 < M := by positivity
  have hmon : MonotoneOn (fun x => N x * Real.exp (M * x)) (Icc 0 L) := by
    have hder : ∀ x ∈ Ioo 0 L, HasDerivAt (fun x => N x * Real.exp (M * x))
        ((2 * inner ℝ (u x) (p x) + 2 * inner ℝ (p x) (q x) + 2 * inner ℝ (q x) (r x)) * Real.exp (M * x)
          + N x * (Real.exp (M * x) * (M * 1))) x := fun x hx =>
      (((hd x hx).1.norm_sq.add (hd x hx).2.1.norm_sq).add (hd x hx).2.2.norm_sq).mul
        (((hasDerivAt_id x).const_mul M).exp)
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 L) (by fun_prop)
    · intro x hx; rw [interior_Icc] at hx
      exact (hder x hx).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hder x hx).deriv]
      have hr' : r x = -p x - lam * u x := by rw [← he x hx]; ring
      have b1 := abs_le.1 (abs_real_inner_le_norm (u x) (p x))
      have b2 := abs_le.1 (abs_real_inner_le_norm (p x) (q x))
      have b3 := abs_le.1 (abs_real_inner_le_norm (q x) (r x))
      have b4 : ‖r x‖ ≤ ‖p x‖ + ‖lam‖ * ‖u x‖ := by
        rw [hr', ← norm_mul]; simpa using norm_sub_le (-p x) (lam * u x)
      have b5 := mul_le_mul_of_nonneg_left b4 (norm_nonneg (q x))
      have b6 : 2 * ‖lam‖ * (‖q x‖ * ‖u x‖) ≤ ‖lam‖ * N x := by
        have : 2 * (‖q x‖ * ‖u x‖) ≤ N x := by
          simp only [hN]; nlinarith [sq_nonneg (‖q x‖ - ‖u x‖), sq_nonneg ‖p x‖]
        nlinarith [norm_nonneg lam]
      have b7 : 2 * (‖u x‖ * ‖p x‖) + 4 * (‖p x‖ * ‖q x‖) ≤ 4 * N x := by
        simp only [hN]
        nlinarith [sq_nonneg (‖u x‖ - ‖p x‖), sq_nonneg (‖p x‖ - ‖q x‖), sq_nonneg ‖u x‖, sq_nonneg ‖q x‖,
          sq_nonneg ‖p x‖]
      have b8 : 0 ≤ 2 * inner ℝ (u x) (p x) + 2 * inner ℝ (p x) (q x) + 2 * inner ℝ (q x) (r x) + N x * M := by
        rw [hM]; nlinarith
      nlinarith [mul_nonneg b8 (Real.exp_pos (M * x)).le]
  have e4 := hmon hx₀ ⟨hL.le, le_rfl⟩ hx₀.2
  have e5 : N L = 0 := by simp only [hN, hpL, ← huL, e3]; simp
  simp only [e5, zero_mul] at e4
  have e6 : 0 < N x₀ := by
    have := norm_pos_iff.2 hne
    simp only [hN]; positivity
  have := mul_pos e6 (Real.exp_pos (M * x₀))
  linarith

end KdVFeedback

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_07206_c2.main := by
  refine ⟨fun L hL lam h => KdVFeedback.eig hL h, fun L hL hL2 => ?_, fun L hL hL2 => ?_⟩
  · obtain ⟨φ, hφ, Φ, c, δ, hΦ, hc, hδ, hb, H⟩ := KdVFeedback.static hL hL2
    exact ⟨Φ, c, hΦ, hc, fun u hu => KdVFeedback.solution_decay hL hφ hΦ hc hδ hb (H 0 (Or.inl rfl)) hu (Or.inl rfl)⟩
  · obtain ⟨φ, hφ, Φ, c, δ, hΦ, hc, hδ, hb, H⟩ := KdVFeedback.static hL hL2
    exact ⟨Φ, c, δ / (2 * Φ), hΦ, hc, by positivity, fun u hu h0 =>
      KdVFeedback.solution_decay hL hφ hΦ hc hδ hb (H 1 (Or.inr rfl)) hu (Or.inr h0)⟩
