import OMAReductions.R_Erdos52_erdos_52_R1_H2_R1_H2_R1_H1_R4
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities

-- Credit: @Qwert-ly

open Finset
open scoped Pointwise

namespace OMA
namespace CoprimeMoment

/-! Interpolate between the first power and the square root. The error
vanishes at both ends of the unit interval. -/

private lemma interpolate {w z u : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hz : 0 ≤ z) (hz' : z ^ 2 = w * (1 - w))
    (hu : 1 / 2 ≤ u) (hu' : u ≤ 1) :
    w ^ u ≤ w + 2 * (1 - u) * z := by
  have he : 0 ≤ 2 * (1 - u) := by linarith
  rcases hw.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith : u ≠ 0), zero_add]
    exact mul_nonneg he hz
  have hs : w ≤ Real.sqrt w := by
    rw [Real.sqrt_eq_rpow]
    exact Real.self_le_rpow_of_le_one hw hw' (by norm_num)
  have hdiff : Real.sqrt w - w ≤ z := by
    have hsq : (Real.sqrt w - w) ^ 2 ≤ z ^ 2 := by
      linarith only [Real.sq_sqrt hw, hz', mul_nonneg hw (sub_nonneg.mpr hs)]
    exact le_of_sq_le_sq hsq hz
  have hc := convexOn_exp.2 (Set.mem_univ (Real.log w))
    (Set.mem_univ (Real.log w * (1 / 2)))
    (show 0 ≤ 1 - 2 * (1 - u) by linarith) he (by ring)
  simp only [smul_eq_mul] at hc
  rw [show (1 - 2 * (1 - u)) * Real.log w +
      2 * (1 - u) * (Real.log w * (1 / 2)) = Real.log w * u by ring,
    Real.exp_log h, ← Real.rpow_def_of_pos h, ← Real.rpow_def_of_pos h,
    ← Real.sqrt_eq_rpow] at hc
  linarith only [hc, mul_le_mul_of_nonneg_left hdiff he]

private lemma normalized {a b z u r K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hz : 0 ≤ z) (hz' : z ^ 2 = a * b)
    (hu : 1 / 2 ≤ u) (hu' : u ≤ 1) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hK : 16 * (1 - u) ≤ K) :
    (a ^ u + b ^ u) ^ r ≤ 1 + K * z := by
  have hza : z ^ 2 = a * (1 - a) := by rw [hz', show 1 - a = b by linarith]
  have hzb : z ^ 2 = b * (1 - b) := by rw [hz', show 1 - b = a by linarith, mul_comm]
  have hsum : a ^ u + b ^ u ≤ 1 + 4 * (1 - u) * z := by
    linarith only [hab, interpolate ha (by linarith) hz hza hu hu',
      interpolate hb (by linarith) hz hzb hu hu']
  have hz1 : z ≤ 1 :=
    le_of_sq_le_sq (by linarith only [hza, sq_nonneg (2 * a - 1)]) zero_le_one
  have he : 0 ≤ (1 - u) * z := mul_nonneg (by linarith) hz
  have he' : (1 - u) * z ≤ 1 / 2 := by
    linarith only [hu, mul_le_mul_of_nonneg_left hz1 (sub_nonneg.mpr hu')]
  calc
    _ ≤ (1 + 4 * (1 - u) * z) ^ r :=
      Real.rpow_le_rpow (by positivity) hsum (by linarith)
    _ ≤ (1 + 4 * (1 - u) * z) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [he]) hr'
    _ ≤ 1 + K * z := by
      rw [Real.rpow_two]
      linarith only [mul_le_mul_of_nonneg_left he' he,
        mul_le_mul_of_nonneg_right hK hz, he]

private lemma square_budget {H d t : ℝ} (hd : 0 ≤ d) (ht : H ^ 2 * d ≤ t) (x : ℝ) :
    H * d * x ≤ d + t * x ^ 2 := by
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg x),
    mul_nonneg hd (sq_nonneg (1 - H * x)), hd, mul_nonneg hd (sq_nonneg (H * x))]

private lemma scaled_bernoulli {T d h : ℝ} (hT : 0 < T) (hd : 0 ≤ d) (hh : 0 ≤ h) :
    T ^ (1 + d) + T ^ d * ((1 + d) * h) ≤ (T + h) ^ (1 + d) := by
  have hb := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ h / T by linarith [div_nonneg hh hT.le]) (show 1 ≤ 1 + d by linarith)
  calc
    _ = T ^ (1 + d) * (1 + (1 + d) * (h / T)) := by
      rw [Real.rpow_add hT, Real.rpow_one]
      field_simp
    _ ≤ T ^ (1 + d) * (1 + h / T) ^ (1 + d) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
      rw [← Real.mul_rpow hT.le (by positivity), mul_add, mul_one, mul_div_cancel₀ _ hT.ne']

private lemma absorb {T z H d c : ℝ} (hT : 0 < T) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hH : 0 ≤ H) (hd : 0 < d) (hc : H ^ 2 * d ≤ c) (hc1 : c ≤ 1)
    (hsmall : c ^ d * (1 + H * d) ≤ 1) :
    1 + T ^ (1 + d) * (1 + H * d * z) ≤ (1 + T + T ^ 2 * z ^ 2) ^ (1 + d) := by
  have hs : 1 ≤ 1 + d := by linarith
  have hpos : 0 ≤ T ^ 2 * z ^ 2 := by positivity
  rcases le_total T c with ht | ht
  · have h : T ^ d * (1 + H * d * z) ≤ 1 := by
      refine le_trans ?_ hsmall
      exact mul_le_mul (Real.rpow_le_rpow hT.le ht hd.le)
        (add_le_add_right (mul_le_of_le_one_right (by positivity) hz1) _)
        (by positivity) (Real.rpow_nonneg (hT.le.trans ht) _)
    rw [Real.rpow_add hT, Real.rpow_one, mul_assoc T]
    refine le_trans ?_ (Real.self_le_rpow_of_one_le (by linarith only [hT, hpos]) hs)
    linarith only [mul_le_mul_of_nonneg_left h hT.le, hpos]
  rcases le_total T 1 with ht1 | ht1
  · have hb := one_add_mul_self_le_rpow_one_add
      (show -1 ≤ T + T ^ 2 * z ^ 2 by linarith) hs
    rw [← add_assoc] at hb
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_le_one hT.le ht1 hs)
      (show 0 ≤ 1 + H * d * z by positivity)) 1) ?_
    linarith only [hb, mul_le_mul_of_nonneg_left (square_budget hd.le (hc.trans ht) z) hT.le,
      mul_nonneg hd.le hpos]
  · have hb := scaled_bernoulli hT hd.le (add_nonneg zero_le_one hpos)
    rw [← add_assoc, add_comm T 1] at hb
    have h := square_budget hd.le (hc.trans hc1) (T * z)
    have h' := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hT.le d)
    have hpow : T ^ (1 + d) = T * T ^ d := by rw [Real.rpow_add hT, Real.rpow_one]
    rw [hpow] at hb ⊢
    linarith only [hb, h', Real.one_le_rpow ht1 hd.le,
      mul_nonneg (Real.rpow_nonneg hT.le d) (mul_nonneg hd.le hpos)]

private lemma scalar {H d c u r : ℝ} (hH : 0 ≤ H) (hd : 0 < d)
    (hc : H ^ 2 * d ≤ c) (hc1 : c ≤ 1) (hsmall : c ^ d * (1 + H * d) ≤ 1)
    (hu : 1 / 2 ≤ u) (hu' : u ≤ 1) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hur : u * r = 1 + d) (hK : 16 * (1 - u) ≤ H * d)
    {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    1 + (X ^ u + Y ^ u) ^ r ≤ (1 + X + Y + X * Y) ^ (1 + d) := by
  let T := X + Y
  have ht : 0 ≤ T := add_nonneg hX hY
  rcases ht.eq_or_lt with h | hT
  · have hx : X = 0 := by dsimp [T] at h; linarith
    have hy : Y = 0 := by dsimp [T] at h; linarith
    simp [hx, hy, Real.zero_rpow (by linarith : u ≠ 0), Real.zero_rpow (by linarith : r ≠ 0)]
  let a := X / T
  let b := Y / T
  let z := Real.sqrt (a * b)
  have ha : 0 ≤ a := div_nonneg hX ht
  have hb : 0 ≤ b := div_nonneg hY ht
  have hab : a + b = 1 := by
    dsimp only [a, b]
    rw [← add_div]
    exact div_self hT.ne'
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hz' : z ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha hb)
  have hz1 : z ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    have hsq : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
    linarith only [hz', sq_nonneg (a - b), hsq]
  have ex : T * a = X := mul_div_cancel₀ _ hT.ne'
  have ey : T * b = Y := mul_div_cancel₀ _ hT.ne'
  have ep : T ^ 2 * z ^ 2 = X * Y := by
    rw [hz', ← ex, ← ey]
    ring
  have es : X ^ u + Y ^ u = T ^ u * (a ^ u + b ^ u) := by
    rw [mul_add, ← Real.mul_rpow ht ha, ← Real.mul_rpow ht hb, ex, ey]
  have hbound := absorb hT hz hz1 hH hd hc hc1 hsmall
  rw [ep, show 1 + T = 1 + X + Y by dsimp [T]; ring] at hbound
  rw [es, Real.mul_rpow (Real.rpow_nonneg ht _) (by positivity), ← Real.rpow_mul ht, hur]
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (normalized ha hb hab hz hz' hu hu' hr hr' hK) (by positivity)) _) hbound

private lemma dyadic (H : ℕ) {d : ℝ} (hd : 0 < d) :
    (((2 : ℝ) ^ (2 * H))⁻¹) ^ d * (1 + H * d) ≤ 1 := by
  rw [Real.inv_rpow (by positivity), inv_mul_le_iff₀ (by positivity), mul_one,
    Real.rpow_def_of_pos (by positivity), Real.log_pow]
  push_cast
  have hlog : 1 / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    rw [inv_eq_one_div] at h
    linarith only [h]
  apply le_trans _ (Real.add_one_le_exp _)
  linarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ (H : ℝ) * d by positivity)]

private structure Exponents (m : ℕ) where
  L : ℕ
  d : ℝ
  r : ℝ
  s : ℝ
  u : ℝ
  hd : 0 < d
  hdL : d * L = 1
  er : r = 1 + (m : ℝ) * (4 * d)
  es : s = 1 + d
  hr : 1 ≤ r
  hr' : r ≤ 2
  hu : 0 < u
  hur : u * r = s
  bound : ∀ {X Y : ℝ}, 0 ≤ X → 0 ≤ Y →
    1 + (X ^ u + Y ^ u) ^ r ≤ (1 + X + Y + X * Y) ^ s

private lemma choose_exponents (m : ℕ) (hm : 1 ≤ m) : Nonempty (Exponents m) := by
  let H := 64 * m
  let L := H ^ 2 * 2 ^ (2 * H)
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hH : (H : ℝ) = 64 * (m : ℝ) := by simp [H]
  have hH0 : 0 < (H : ℝ) := by linarith
  have hL : (L : ℝ) = (H : ℝ) ^ 2 * 2 ^ (2 * H) := by
    simp only [L, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hL0 : 0 < (L : ℝ) := by rw [hL]; positivity
  let d := (L : ℝ)⁻¹
  have hd : 0 < d := inv_pos.mpr hL0
  have hdL : d * L = 1 := inv_mul_cancel₀ hL0.ne'
  let c := ((2 : ℝ) ^ (2 * H))⁻¹
  have hc : (H : ℝ) ^ 2 * d = c := by
    dsimp only [c, d]
    rw [hL, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  let r := 1 + (m : ℝ) * (4 * d)
  have hsr : 1 + d ≤ r := by
    dsimp only [r]
    linarith only [hd, mul_le_mul_of_nonneg_right hm' hd.le]
  have hr : 1 ≤ r := by linarith only [hd, hsr]
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hr' : r ≤ 2 := by
    have hm2 : (m : ℝ) * 4 ≤ (H : ℝ) ^ 2 := by
      rw [hH]
      linarith only [hm', mul_le_mul_of_nonneg_left hm' (zero_le_one.trans hm')]
    dsimp only [r]
    linarith only [mul_le_mul_of_nonneg_right hm2 hd.le, hc, hc1]
  let u := (1 + d) / r
  have hu : 1 / 2 ≤ u := (le_div_iff₀ hr0).mpr (by linarith only [hr', hd])
  have hu' : u ≤ 1 := (div_le_iff₀ hr0).mpr (by linarith only [hsr])
  have hur : u * r = 1 + d := div_mul_cancel₀ _ hr0.ne'
  have hK : 16 * (1 - u) ≤ H * d := by
    have h : 1 - u ≤ (1 - u) * r := le_mul_of_one_le_right (sub_nonneg.mpr hu') hr
    have h' : r = 1 + (m : ℝ) * (4 * d) := rfl
    rw [hH]
    linarith only [h, h', hur, hd]
  exact ⟨⟨L, d, r, 1 + d, u, hd, hdL, rfl, rfl, hr, hr', by linarith only [hu], hur,
    fun hx hy => scalar hH0.le hd hc.le hc1 (dyadic H hd) hu hu' hr hr' hur hK hx hy⟩⟩

variable {m : ℕ}

private lemma Exponents.hs (e : Exponents m) : 1 ≤ e.s := by
  rw [e.es]
  linarith only [e.hd]

private lemma Exponents.power (e : Exponents m) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ e.u) ^ e.r = x ^ e.s := by rw [← Real.rpow_mul hx, e.hur]

-- Clear the denominators in the scalar estimate. Here a is the size
-- of the rectangle avoiding the prime, and b and c are the two wings.
private lemma homogeneous (e : Exponents m) {a b c f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hf : 0 ≤ f) (he : b * c = a * f) :
    a ^ e.s + (b ^ e.u + c ^ e.u) ^ e.r ≤ (a + b + c + f) ^ e.s := by
  have hs : 0 ≤ e.s := zero_le_one.trans e.hs
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul] at he
    rw [← h, Real.zero_rpow (by linarith only [e.hs] : e.s ≠ 0), zero_add, zero_add]
    rcases mul_eq_zero.mp he with h0 | h0
    · rw [h0, Real.zero_rpow e.hu.ne', zero_add, zero_add, e.power hc]
      exact Real.rpow_le_rpow hc (by linarith) hs
    · rw [h0, Real.zero_rpow e.hu.ne', add_zero, add_zero, e.power hb]
      exact Real.rpow_le_rpow hb (by linarith) hs
  have h1 : a * (1 + b / a + c / a + b / a * (c / a)) = a + b + c + f := by
    have h2 : a * (b / a * (c / a)) = f := by
      rw [← mul_assoc, mul_div_cancel₀ _ h.ne', ← mul_div_assoc, he,
        mul_div_cancel_left₀ _ h.ne']
    rw [mul_add, h2, mul_add, mul_add, mul_one, mul_div_cancel₀ _ h.ne',
      mul_div_cancel₀ _ h.ne']
  have h2 : a ^ e.u * ((b / a) ^ e.u + (c / a) ^ e.u) = b ^ e.u + c ^ e.u := by
    rw [mul_add, ← Real.mul_rpow ha (div_nonneg hb ha),
      ← Real.mul_rpow ha (div_nonneg hc ha), mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne']
  have h3 := mul_le_mul_of_nonneg_left (e.bound (div_nonneg hb ha) (div_nonneg hc ha))
    (Real.rpow_nonneg ha e.s)
  rw [← Real.mul_rpow ha (by positivity), h1, mul_add, mul_one,
    ← e.power ha, ← Real.mul_rpow (Real.rpow_nonneg ha _) (by positivity), h2,
    e.power ha] at h3
  exact h3

private lemma rectangle (e : Exponents m) {i j k l : ℝ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    4 * (i * k) ^ e.s + 4 * ((j * k) ^ e.u + (i * l) ^ e.u) ^ e.r ≤
      4 * ((i + j) * (k + l)) ^ e.s := by
  rw [← mul_add, show (i + j) * (k + l) = i * k + j * k + i * l + j * l by ring]
  exact mul_le_mul_of_nonneg_left (homogeneous e (mul_nonneg hi hk) (mul_nonneg hj hk)
    (mul_nonneg hi hl) (mul_nonneg hj hl) (by ring)) (by norm_num)

private lemma combine (e : Exponents m) (Z : Finset ℤ) (f g : ℤ → ℝ)
    (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : ∑ t ∈ Z, (f t) ^ e.r ≤ 4 * x ^ e.s)
    (h2 : ∑ t ∈ Z, (g t) ^ e.r ≤ 4 * y ^ e.s) :
    ∑ t ∈ Z, (f t + g t) ^ e.r ≤ 4 * (x ^ e.u + y ^ e.u) ^ e.r := by
  have hr : 0 < e.r := lt_of_lt_of_le zero_lt_one e.hr
  have hp : 0 < 1 / e.r := by positivity
  have he : e.s * (1 / e.r) = e.u := by
    rw [← e.hur, mul_assoc, mul_one_div, div_self hr.ne', mul_one]
  have h := Real.Lp_add_le_of_nonneg Z (f := f) (g := g) e.hr
    (fun i _ => hf i) (fun i _ => hg i)
  have hfg : 0 ≤ ∑ t ∈ Z, (f t + g t) ^ e.r :=
    sum_nonneg fun i _ => Real.rpow_nonneg (add_nonneg (hf i) (hg i)) e.r
  refine (Real.rpow_le_rpow_iff hfg (by positivity) hp).mp ?_
  refine h.trans ((add_le_add
    (Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _) h1 hp.le)
    (Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (hg i) _) h2 hp.le)).trans ?_)
  apply le_of_eq
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (Real.rpow_nonneg hx _),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (Real.rpow_nonneg hy _),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity),
    ← Real.rpow_mul hx, ← Real.rpow_mul hy, he, ← mul_add,
    ← Real.rpow_mul (by positivity), mul_one_div, div_self hr.ne', Real.rpow_one]

/-! Product fibers of coprime pairs. -/

private def E (B D : Finset ℤ) : Finset (ℤ × ℤ) :=
  (B ×ˢ D).filter fun p => p.1 * p.2 ≠ 0 ∧ Nat.Coprime p.1.natAbs p.2.natAbs

private def fiber (B D : Finset ℤ) (t : ℤ) : Finset (ℤ × ℤ) :=
  (E B D).filter fun p => p.1 * p.2 = t

private noncomputable def F (B D : Finset ℤ) (t : ℤ) : ℝ :=
  ((fiber B D t).card : ℝ)

private lemma F_nonneg (B D : Finset ℤ) (t : ℤ) : 0 ≤ F B D t := Nat.cast_nonneg _

private lemma mem_fiber {B D : Finset ℤ} {t : ℤ} {q : ℤ × ℤ} :
    q ∈ fiber B D t ↔ q.1 ∈ B ∧ q.2 ∈ D ∧ q.1 * q.2 ≠ 0 ∧
      Nat.Coprime q.1.natAbs q.2.natAbs ∧ q.1 * q.2 = t := by
  simp only [fiber, E, mem_filter, mem_product, and_assoc]

private lemma small_fiber {B D : Finset ℤ}
    (h : ∀ x ∈ B, ∀ y ∈ D, Nat.Coprime x.natAbs y.natAbs) (t : ℤ) :
    F B D t ≤ 2 := by
  have bound : (fiber B D t).card ≤ (univ : Finset Bool).card := by
    apply card_le_card_of_injOn (fun q : ℤ × ℤ => decide (0 ≤ q.1))
    · exact fun _ _ => mem_univ _
    intro p hp q hq hs
    obtain ⟨hp1, hp2, hn, _, ep⟩ := mem_fiber.mp hp
    obtain ⟨hq1, hq2, _, _, eq⟩ := mem_fiber.mp hq
    have em := congrArg Int.natAbs (ep.trans eq.symm)
    rw [Int.natAbs_mul, Int.natAbs_mul] at em
    have habs : p.1.natAbs = q.1.natAbs := by
      apply Nat.dvd_antisymm
      · apply (h _ hp1 _ hq2).dvd_of_dvd_mul_right
        rw [← em]
        exact dvd_mul_right _ _
      · apply (h _ hq1 _ hp2).dvd_of_dvd_mul_right
        rw [em]
        exact dvd_mul_right _ _
    have first : p.1 = q.1 := by
      change decide (0 ≤ p.1) = decide (0 ≤ q.1) at hs
      by_cases hp' : 0 ≤ p.1 <;> by_cases hq' : 0 ≤ q.1 <;>
        simp [hp', hq'] at hs <;> omega
    refine Prod.ext first ?_
    apply mul_left_cancel₀ (left_ne_zero_of_mul hn)
    rw [ep, first, eq]
  rw [card_univ, Fintype.card_bool] at bound
  unfold F
  exact_mod_cast bound

private lemma base_moment (e : Exponents m) (B D Z : Finset ℤ)
    (h : ∀ x ∈ B, ∀ y ∈ D, Nat.Coprime x.natAbs y.natAbs) :
    ∑ t ∈ Z, (F B D t) ^ e.r ≤ 4 * ((B.card : ℝ) * D.card) ^ e.s := by
  have mass : ∑ t ∈ Z, F B D t ≤ (B.card : ℝ) * D.card := by
    have hc : ∑ t ∈ Z, (fiber B D t).card ≤ B.card * D.card := by
      unfold fiber
      rw [sum_card_fiberwise_eq_card_filter (E B D) Z (fun q => q.1 * q.2)]
      apply (card_filter_le _ _).trans
      unfold E
      exact (card_filter_le _ _).trans_eq (card_product B D)
    unfold F
    exact_mod_cast hc
  have hs : (B.card : ℝ) * D.card ≤ ((B.card : ℝ) * D.card) ^ e.s := by
    by_cases hz : B.card * D.card = 0
    · have h0 : (B.card : ℝ) * D.card = 0 := by exact_mod_cast hz
      rw [h0]
      exact Real.rpow_nonneg le_rfl _
    have h1 : 1 ≤ B.card * D.card := Nat.pos_of_ne_zero hz
    exact Real.self_le_rpow_of_one_le (by exact_mod_cast h1) e.hs
  calc
    _ ≤ ∑ t ∈ Z, 4 * F B D t := by
      apply sum_le_sum
      intro t _
      have hf := F_nonneg B D t
      have hf2 := small_fiber h t
      rcases le_total (F B D t) 1 with h1 | h1
      · linarith only [Real.rpow_le_self_of_le_one hf h1 e.hr, hf]
      have h2 := Real.rpow_le_rpow_of_exponent_le h1 e.hr'
      rw [Real.rpow_two] at h2
      linarith only [h2, mul_le_mul_of_nonneg_left hf2 hf, hf]
    _ = 4 * ∑ t ∈ Z, F B D t := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (mass.trans hs) (by norm_num)

private def off (p : ℕ) (B : Finset ℤ) := B.filter fun x => ¬ p ∣ x.natAbs
private def onPrime (p : ℕ) (B : Finset ℤ) := B.filter fun x => p ∣ x.natAbs

private lemma off_on_card (p : ℕ) (B : Finset ℤ) :
    ((off p B).card : ℝ) + (onPrime p B).card = B.card := by
  rw [add_comm]
  exact_mod_cast card_filter_add_card_filter_not (s := B) (fun x => p ∣ x.natAbs)

private lemma split_fiber (B D : Finset ℤ) {p : ℕ} (hp : p.Prime) (t : ℤ) :
    F B D t = F (off p B) (off p D) t +
      (F (onPrime p B) (off p D) t + F (off p B) (onPrime p D) t) := by
  have he : fiber B D t = fiber (off p B) (off p D) t ∪
      (fiber (onPrime p B) (off p D) t ∪ fiber (off p B) (onPrime p D) t) := by
    ext q
    simp only [mem_union, mem_fiber, off, onPrime, mem_filter]
    constructor
    · rintro ⟨hx, hy, hn, hc, ht⟩
      by_cases h1 : p ∣ q.1.natAbs
      · have h2 : ¬ p ∣ q.2.natAbs := fun h2 =>
          Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, h1, h2⟩ hc
        exact Or.inr (Or.inl ⟨⟨hx, h1⟩, ⟨hy, h2⟩, hn, hc, ht⟩)
      by_cases h2 : p ∣ q.2.natAbs
      · exact Or.inr (Or.inr ⟨⟨hx, h1⟩, ⟨hy, h2⟩, hn, hc, ht⟩)
      exact Or.inl ⟨⟨hx, h1⟩, ⟨hy, h2⟩, hn, hc, ht⟩
    · rintro (h | h | h) <;> exact ⟨h.1.1, h.2.1.1, h.2.2⟩
  have h1 : Disjoint (fiber (off p B) (off p D) t)
      (fiber (onPrime p B) (off p D) t ∪ fiber (off p B) (onPrime p D) t) := by
    refine disjoint_left.mpr ?_
    intro q hq h
    obtain ⟨hx, hy, _⟩ := mem_fiber.mp hq
    rcases mem_union.mp h with h | h
    · exact (mem_filter.mp hx).2 (mem_filter.mp (mem_fiber.mp h).1).2
    · exact (mem_filter.mp hy).2 (mem_filter.mp (mem_fiber.mp h).2.1).2
  have h2 : Disjoint (fiber (onPrime p B) (off p D) t)
      (fiber (off p B) (onPrime p D) t) := by
    refine disjoint_left.mpr ?_
    intro q h h'
    exact (mem_filter.mp (mem_fiber.mp h').1).2 (mem_filter.mp (mem_fiber.mp h).1).2
  unfold F
  rw [he, card_union_of_disjoint h1, card_union_of_disjoint h2, Nat.cast_add, Nat.cast_add]

private lemma split_power (e : Exponents m) (B D : Finset ℤ) {p : ℕ}
    (hp : p.Prime) (t : ℤ) :
    (F B D t) ^ e.r = (F (off p B) (off p D) t) ^ e.r +
      (F (onPrime p B) (off p D) t + F (off p B) (onPrime p D) t) ^ e.r := by
  have hr : e.r ≠ 0 := by linarith only [e.hr]
  have dvd (q : ℤ × ℤ) (h : q.1 * q.2 = t) :
      p ∣ t.natAbs ↔ p ∣ q.1.natAbs ∨ p ∣ q.2.natAbs := by
    rw [← h, Int.natAbs_mul, hp.dvd_mul]
  rw [split_fiber B D hp t]
  by_cases ht : p ∣ t.natAbs
  · have h0 : fiber (off p B) (off p D) t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q h
      obtain ⟨hx, hy, _, _, he⟩ := mem_fiber.mp h
      exact ((dvd q he).mp ht).elim (mem_filter.mp hx).2 (mem_filter.mp hy).2
    simp only [F, h0, card_empty, Nat.cast_zero, zero_add, Real.zero_rpow hr]
  · have h1 : fiber (onPrime p B) (off p D) t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q h
      obtain ⟨hx, _, _, _, he⟩ := mem_fiber.mp h
      exact ht ((dvd q he).mpr (Or.inl (mem_filter.mp hx).2))
    have h2 : fiber (off p B) (onPrime p D) t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q h
      obtain ⟨_, hy, _, _, he⟩ := mem_fiber.mp h
      exact ht ((dvd q he).mpr (Or.inr (mem_filter.mp hy).2))
    simp only [F, h1, h2, card_empty, Nat.cast_zero, add_zero, Real.zero_rpow hr]

private lemma moment_step (e : Exponents m) (B D Z : Finset ℤ) {p : ℕ} (hp : p.Prime)
    (ih : ∀ B' D' : Finset ℤ, B'.card + D'.card < B.card + D.card →
      ∑ t ∈ Z, (F B' D' t) ^ e.r ≤ 4 * ((B'.card : ℝ) * D'.card) ^ e.s)
    (hb : (off p B).card < B.card) (hd : (off p D).card < D.card) :
    ∑ t ∈ Z, (F B D t) ^ e.r ≤ 4 * ((B.card : ℝ) * D.card) ^ e.s := by
  have hb' : (onPrime p B).card ≤ B.card := card_filter_le _ _
  have hd' : (onPrime p D).card ≤ D.card := card_filter_le _ _
  have h00 := ih (off p B) (off p D) (by omega)
  have h10 := ih (onPrime p B) (off p D) (by omega)
  have h01 := ih (off p B) (onPrime p D) (by omega)
  have hsum := combine e Z (F (onPrime p B) (off p D)) (F (off p B) (onPrime p D))
    (F_nonneg _ _) (F_nonneg _ _) (x := ((onPrime p B).card : ℝ) * (off p D).card)
    (y := ((off p B).card : ℝ) * (onPrime p D).card) (by positivity) (by positivity) h10 h01
  simp_rw [split_power e B D hp]
  rw [sum_add_distrib]
  refine (add_le_add h00 hsum).trans ?_
  have hrect := rectangle e (show 0 ≤ ((off p B).card : ℝ) by positivity)
    (Nat.cast_nonneg (onPrime p B).card) (Nat.cast_nonneg (off p D).card)
    (Nat.cast_nonneg (onPrime p D).card)
  rwa [off_on_card, off_on_card] at hrect

private lemma moment (e : Exponents m) (B D Z : Finset ℤ) :
    ∑ t ∈ Z, (F B D t) ^ e.r ≤ 4 * ((B.card : ℝ) * D.card) ^ e.s := by
  suffices aux : ∀ n : ℕ, ∀ B D : Finset ℤ, B.card + D.card = n →
      ∑ t ∈ Z, (F B D t) ^ e.r ≤ 4 * ((B.card : ℝ) * D.card) ^ e.s from
    aux _ B D rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B D hn
    by_cases h : ∀ x ∈ B, ∀ y ∈ D, Nat.Coprime x.natAbs y.natAbs
    · exact base_moment e B D Z h
    push Not at h
    obtain ⟨x, hx, y, hy, hxy⟩ := h
    obtain ⟨p, hp, hpx, hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hxy
    apply moment_step e B D Z hp
    · intro B' D' hlt
      exact ih _ (hlt.trans_eq hn) B' D' rfl
    · exact card_lt_card (filter_ssubset.mpr ⟨x, hx, not_not.mpr hpx⟩)
    · exact card_lt_card (filter_ssubset.mpr ⟨y, hy, not_not.mpr hpy⟩)

-- Weight each popular pair by the excess power of its full fiber.
private lemma popular (e : Exponents m) (S : Finset ℤ) (P : Finset (ℤ × ℤ))
    (hP : P ⊆ E S S)
    (heavy : ∀ q ∈ P, S.card < (fiber S S (q.1 * q.2)).card ^ m) :
    (P.card : ℝ) * (S.card : ℝ) ^ (4 * e.d) ≤
      4 * ((S.card : ℝ) * S.card) ^ e.s := by
  let prod := fun q : ℤ × ℤ => q.1 * q.2
  let Z := P.image prod
  let g := fun t => (F S S t) ^ ((m : ℝ) * (4 * e.d))
  have hd := e.hd
  have hmap : ∀ q ∈ P, prod q ∈ Z := fun _ h => mem_image_of_mem prod h
  calc
    _ = ∑ _q ∈ P, (S.card : ℝ) ^ (4 * e.d) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ P, g (prod q) := by
      apply sum_le_sum
      intro q hq
      have h : (S.card : ℝ) ≤ (F S S (prod q)) ^ m := by
        unfold F prod
        exact_mod_cast (heavy q hq).le
      dsimp only [g]
      rw [Real.rpow_natCast_mul (F_nonneg S S (prod q))]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) h (by positivity)
    _ = ∑ t ∈ Z, ∑ _q ∈ P with prod _q = t, g t :=
      (sum_fiberwise_of_maps_to' (g := prod) hmap g).symm
    _ ≤ ∑ t ∈ Z, (F S S t) ^ e.r := by
      apply sum_le_sum
      intro t _
      have hc : (P.filter fun q => prod q = t).card ≤ (fiber S S t).card := by
        apply card_le_card
        intro q hq
        obtain ⟨hq, he⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨hP hq, he⟩
      have hc' : ((P.filter fun q => prod q = t).card : ℝ) ≤ F S S t := by
        unfold F
        exact_mod_cast hc
      rw [sum_const, nsmul_eq_mul, e.er, Real.rpow_add_of_nonneg (F_nonneg S S t)
        zero_le_one (by positivity), Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hc' (Real.rpow_nonneg (F_nonneg S S t) _)
    _ ≤ _ := moment e S S Z

private lemma cancel_powers (e : Exponents m) {x : ℝ} (hx : 0 < x)
    (h : x ^ 2 * x ^ (4 * e.d) ≤ 32 * (x * x) ^ e.s) :
    x ^ (2 * e.d) ≤ 32 := by
  have he : x ^ 2 * x ^ (4 * e.d) = x ^ (2 * e.d) * (x * x) ^ e.s := by
    rw [← sq, ← Real.rpow_two, ← Real.rpow_mul hx.le, ← Real.rpow_add hx,
      ← Real.rpow_add hx, e.es]
    congr 1
    ring
  rw [he] at h
  exact le_of_mul_le_mul_right h (by positivity)

private lemma size_bound (e : Exponents m) (S : Finset ℤ) (P : Finset (ℤ × ℤ))
    (hn : 0 < S.card) (hP : P ⊆ E S S)
    (heavy : ∀ q ∈ P, S.card < (fiber S S (q.1 * q.2)).card ^ m)
    (dense : S.card ^ 2 ≤ 8 * P.card) : S.card ^ 2 ≤ 32 ^ e.L := by
  have hd : (S.card : ℝ) ^ 2 ≤ 8 * (P.card : ℝ) := by exact_mod_cast dense
  have hn' : 0 < (S.card : ℝ) := by exact_mod_cast hn
  have h : (S.card : ℝ) ^ (2 * e.d) ≤ 32 := by
    apply cancel_powers e hn'
    linarith only [mul_le_mul_of_nonneg_right hd
      (Real.rpow_nonneg hn'.le (4 * e.d)), popular e S P hP heavy]
  have h' := pow_le_pow_left₀ (Real.rpow_nonneg hn'.le _) h e.L
  rw [← Real.rpow_mul_natCast hn'.le, mul_assoc, e.hdL, mul_one, Real.rpow_two] at h'
  exact_mod_cast h'

end CoprimeMoment
end OMA

open OMA.CoprimeMoment

theorem OMA.solution : OMA.R_Erdos52_erdos_52_R1_H2_R1_H2_R1_H1_R4.H1 := by
  intro m hm
  obtain ⟨e⟩ := choose_exponents m hm
  refine ⟨32 ^ e.L, by positivity, ?_⟩
  intro S M _ _ P _ _ _ _ hM _ _ dense _
  by_cases hz : S.card = 0
  · rw [hz, zero_pow (by omega : 2 * m - 1 ≠ 0)]
    exact Nat.zero_le _
  have hn := Nat.pos_of_ne_zero hz
  have hP : P ⊆ E S S := fun _ h => (mem_filter.mp h).1
  have heavy : ∀ q ∈ P, S.card < (fiber S S (q.1 * q.2)).card ^ m :=
    fun _ h => (mem_filter.mp h).2.2
  have bound := size_bound e S P hn hP heavy dense
  obtain ⟨x, hx⟩ := card_pos.mp hn
  have hm' : 1 ≤ M := (card_pos.mpr
    (show (S * S).Nonempty from ⟨x * x, mem_mul.mpr ⟨x, hx, x, hx, rfl⟩⟩)).trans_le hM
  calc
    S.card ^ (2 * m - 1) ≤ S.card ^ (2 * m) :=
      pow_le_pow_right₀ (show 1 ≤ S.card from hn) (Nat.sub_le _ _)
    _ = (S.card ^ 2) ^ m := pow_mul _ _ _
    _ ≤ (32 ^ e.L * M) ^ m :=
      Nat.pow_le_pow_left (bound.trans (le_mul_of_one_le_right (Nat.zero_le _) hm')) _
