import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Vanishing at the cusps for an imaginary quadratic ray character

At a rational cusp with denominator n, enlarge the modulus to a multiple
of n. Poisson summation shows that the constant term of a lattice class
is a common factor times a phase depending only on its norm modulo n.
Compute the same ideal series with two systems of class representatives:
multiply a fixed system by an ideal B, or by its conjugate. At the enlarged
modulus both systems give the same residue sums and norm denominators,
while the character values of the two multipliers differ. Hence the
constant term must be zero.
-/




open Complex UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical ModularForm MatrixGroups
noncomputable section
namespace BinaryTheta

abbrev Pair := ℤ × ℤ

def delta (a b c : ℤ) : ℤ := 4*a*c-b^2

def Q (a b c : ℤ) (r : Pair) : ℤ := a*r.1^2 + b*r.1*r.2 + c*r.2^2

def dot (u v : Pair) : ℤ := u.1*v.1 + u.2*v.2

def shift (h : Pair) (m : ℕ) (v : Pair) : Pair :=
  (h.1 + (m : ℤ)*v.1, h.2 + (m : ℤ)*v.2)

def res {n : ℕ} (r : ZMod n × ZMod n) : Pair := (r.1.val,r.2.val)

def phase (z : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)

def theta (a b c : ℤ) (m : ℕ) (h : Pair) (z : ℂ) : ℂ :=
  ∑' v : Pair, phase (z * (Q a b c (shift h m v) : ℂ))

def thetaF (a b c : ℤ) (m : ℕ) (h : Pair) (τ : ℍ) : ℂ := theta a b c m h τ

def dualTerm (a b c : ℤ) (m : ℕ) (h : Pair) (w : ℂ) (v : Pair) : ℂ :=
  phase (w * (Q c (-b) a v : ℂ) / ((m : ℂ)^2 * (delta a b c : ℂ)) + (dot v h : ℂ) / (m : ℂ))

def dual (a b c : ℤ) (m : ℕ) (h : Pair) (w : ℂ) : ℂ :=
  ∑' v : Pair, dualTerm a b c m h w v

def gauss (a b c t : ℤ) (n : ℕ) [NeZero n] : ℂ :=
  ∑ r : ZMod n × ZMod n, phase ((t : ℂ) * (Q a b c (res r) : ℂ) / (n : ℂ))

lemma phase_add (z w : ℂ) : phase (z+w) = phase z * phase w := by
  simp only [phase, mul_add, Complex.exp_add]

lemma phase_int (t : ℤ) : phase (t : ℂ) = 1 := by
  apply Complex.exp_eq_one_iff.mpr
  exact ⟨t, by ring⟩


private lemma theta_gaussian {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => Real.exp (-Real.pi * (t * (n : ℝ)^2))) := by
  simpa only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero] using
    summable_pow_mul_jacobiTheta₂_term_bound 0 ht 0

private lemma theta_phase_norm (z : ℂ) (n : ℤ) :
    ‖phase (z * (n : ℂ))‖ = Real.exp (-Real.pi * (2 * z.im * (n : ℝ))) := by
  rw [phase, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im] <;> ring

private lemma theta_majorant {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : Pair) {t : ℝ} (ht : 0 < t) :
    ∃ D : Pair → ℝ, Summable D ∧ ∀ (v : Pair) (z : ℂ), t ≤ z.im →
      ‖phase (z * (Q a b c (shift h m v) : ℂ))‖ ≤ D v := by
  let L : Pair → Pair := fun v =>
    (2*a*(shift h m v).1 + b*(shift h m v).2, (shift h m v).2)
  have hL : Function.Injective L := by
    intro u v huv
    simp only [L, shift, Prod.mk.injEq] at huv
    obtain ⟨hx, hy⟩ := huv
    rw [hy] at hx
    have hm0 : (m : ℤ) ≠ 0 := by positivity
    have hx' := mul_left_cancel₀ (show 2 * a ≠ 0 by positivity) (add_right_cancel hx)
    exact Prod.ext (mul_left_cancel₀ hm0 (add_left_cancel hx'))
      (mul_left_cancel₀ hm0 (add_left_cancel hy))
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hd' : 0 < (delta a b c : ℝ) := by exact_mod_cast hd
  let T := t / (2 * (a : ℝ))
  have hT : 0 < T := by unfold T; positivity
  have hs := (theta_gaussian hT).mul_of_nonneg (theta_gaussian (mul_pos hT hd'))
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine ⟨_, hs.comp_injective hL, ?_⟩
  intro v z hz
  have hsq : 4 * (a : ℝ) * (Q a b c (shift h m v) : ℝ) =
      ((L v).1 : ℝ)^2 + (delta a b c : ℝ) * ((L v).2 : ℝ)^2 := by
    dsimp [L, Q, delta]
    push_cast
    ring
  have hq : 0 ≤ (Q a b c (shift h m v) : ℝ) := by
    refine nonneg_of_mul_nonneg_right ?_ (show 0 < 4 * (a : ℝ) by positivity)
    rw [hsq]
    positivity
  have he : T * ((L v).1 : ℝ)^2 + T * (delta a b c : ℝ) * ((L v).2 : ℝ)^2 =
      2 * t * (Q a b c (shift h m v) : ℝ) := by
    rw [mul_assoc T (delta a b c : ℝ), ← mul_add, ← hsq]
    unfold T
    field_simp <;> ring
  change ‖phase (z * (Q a b c (shift h m v) : ℂ))‖ ≤
    Real.exp (-Real.pi * (T * ((L v).1 : ℝ)^2)) *
      Real.exp (-Real.pi * (T * (delta a b c : ℝ) * ((L v).2 : ℝ)^2))
  rw [theta_phase_norm, ← Real.exp_add, ← mul_add, he, Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num)) hq)
    (neg_nonpos.mpr Real.pi_pos.le)

lemma theta_summable {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : Pair) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun v : Pair => phase (z * (Q a b c (shift h m v) : ℂ))) := by
  obtain ⟨D, hD, hbound⟩ := theta_majorant ha hd hm h hz
  exact hD.of_norm_bounded (fun v => hbound v z le_rfl)

open scoped Manifold in
lemma theta_holo {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : Pair) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (thetaF a b c m h) := by
  intro τ
  let t := (τ : ℂ).im / 2
  have ht : 0 < t := half_pos τ.im_pos
  obtain ⟨D, hD, hbound⟩ := theta_majorant ha hd hm h ht
  let U := {w : ℂ | t < w.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hτ : (τ : ℂ) ∈ U := half_lt_self τ.im_pos
  have hdiff : DifferentiableOn ℂ (theta a b c m h) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun (v : Pair) (w : ℂ) => phase (w * (Q a b c (shift h m v) : ℂ)))
      hD ?_ hU ?_
    · intro v
      unfold phase
      apply Differentiable.differentiableOn
      fun_prop
    · intro v w hw
      exact hbound v w (le_of_lt hw)
  exact (hdiff.differentiableAt (hU.mem_nhds hτ)).mdifferentiableAt.comp τ
    (UpperHalfPlane.mdifferentiable_coe τ)


lemma theta_expansion {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : ZMod m × ZMod m) (τ : ℍ) :
    HasSum (fun n : ℕ => (Nat.card {v : ℤ × ℤ // (v.1 : ZMod m) = h.1 ∧
        (v.2 : ZMod m) = h.2 ∧ Q a b c v = (n : ℤ)} : ℂ) *
        Function.Periodic.qParam 1 τ ^ n) (thetaF a b c m (res h) τ) := by
  letI : NeZero m := ⟨hm.ne'⟩
  have hQ (v : Pair) : 0 ≤ Q a b c v := by
    refine nonneg_of_mul_nonneg_right ?_ (show 0 < 4 * a by positivity)
    rw [show 4 * a * Q a b c v =
        (2 * a * v.1 + b * v.2) ^ 2 + delta a b c * v.2 ^ 2 by
      unfold Q delta
      ring]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hd.le (sq_nonneg _))
  have hinj : Function.Injective (shift (res h) m) := by
    intro v w hvw
    have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    unfold shift at hvw
    obtain ⟨hx, hy⟩ := Prod.mk.inj hvw
    exact Prod.ext (mul_left_cancel₀ hm' (add_left_cancel hx))
      (mul_left_cancel₀ hm' (add_left_cancel hy))
  let k : Pair → ℕ := fun v => (Q a b c (shift (res h) m v)).toNat
  have hs : HasSum (fun v : Pair => phase ((τ : ℂ) * (Q a b c (shift (res h) m v) : ℂ)))
      (thetaF a b c m (res h) τ) :=
    (theta_summable ha hd hm (res h) τ.coe_im_pos).hasSum
  refine (hs.tsum_fiberwise k).congr_fun fun n => ?_
  have hindex (v : Pair) (hv : k v = n) : Q a b c (shift (res h) m v) = (n : ℤ) := by
    change (Q a b c (shift (res h) m v)).toNat = n at hv
    rw [← hv, Int.toNat_of_nonneg (hQ _)]
  let targets : Set Pair := {v | (v.1 : ZMod m) = h.1 ∧ (v.2 : ZMod m) = h.2 ∧
    Q a b c v = (n : ℤ)}
  have himage : shift (res h) m '' (k ⁻¹' {n}) = targets := by
    apply Set.ext
    intro w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(ZMod.intCast_eq_iff m _ h.1).mpr ⟨v.1, rfl⟩,
        (ZMod.intCast_eq_iff m _ h.2).mpr ⟨v.2, rfl⟩, hindex v hv⟩
    · rintro ⟨hw₁, hw₂, hwQ⟩
      obtain ⟨x, hx⟩ := (ZMod.intCast_eq_iff m w.1 h.1).mp hw₁
      obtain ⟨y, hy⟩ := (ZMod.intCast_eq_iff m w.2 h.2).mp hw₂
      have hw : shift (res h) m (x, y) = w := Prod.ext hx.symm hy.symm
      refine ⟨(x, y), ?_, hw⟩
      change (Q a b c (shift (res h) m (x, y))).toNat = n
      rw [hw, hwQ, Int.toNat_natCast]
  have hcard : Nat.card (k ⁻¹' {n}) = Nat.card targets := by
    rw [← himage, Nat.card_image_of_injective hinj]
  symm
  calc
    _ = ∑' _ : k ⁻¹' {n}, Function.Periodic.qParam 1 τ ^ n := by
      refine tsum_congr fun v => ?_
      rw [hindex v.1 v.2, Int.cast_natCast, phase, Function.Periodic.qParam,
        Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
      apply congrArg Complex.exp
      ring
    _ = (Nat.card targets : ℂ) * Function.Periodic.qParam 1 τ ^ n := by
      rw [tsum_const, nsmul_eq_mul, hcard]


private lemma tb_swap {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c) :
    0 < c ∧ 0 < delta c (-b) a := by
  have hac : 0 < 4 * a * c := by
    unfold delta at hd
    exact lt_of_le_of_lt (sq_nonneg b) (sub_pos.mp hd)
  have hs : delta c (-b) a = delta a b c := by unfold delta; ring
  exact ⟨pos_of_mul_pos_right hac (by positivity), hs.symm ▸ hd⟩

private lemma tb_norm (z : ℂ) : ‖phase z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  rw [phase, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im] <;> ring

private lemma tb_mono {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    (v : Pair) {z w : ℂ} (hwz : w.im ≤ z.im) :
    ‖phase (z * (Q a b c v : ℂ))‖ ≤ ‖phase (w * (Q a b c v : ℂ))‖ := by
  have hq : 0 ≤ Q a b c v := by
    refine nonneg_of_mul_nonneg_right ?_ (show 0 < 4 * a by positivity)
    have he : 4 * a * Q a b c v =
        (2*a*v.1 + b*v.2)^2 + delta a b c * v.2^2 := by unfold Q delta; ring
    rw [he]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hd.le (sq_nonneg _))
  rw [tb_norm, tb_norm, Real.exp_le_exp, neg_le_neg_iff]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, mul_zero, zero_add]
  exact mul_le_mul_of_nonneg_right hwz (by exact_mod_cast hq)

private lemma tb_dual_norm (a b c : ℤ) (m : ℕ) (h : Pair) (w : ℂ) (v : Pair) :
    ‖dualTerm a b c m h w v‖ =
      ‖phase ((w / (((m : ℝ)^2 * (delta a b c : ℝ) : ℝ) : ℂ)) * (Q c (-b) a v : ℂ))‖ := by
  have he : (m : ℂ)^2 * (delta a b c : ℂ) =
      (((m : ℝ)^2 * (delta a b c : ℝ) : ℝ) : ℂ) := by simp
  rw [dualTerm, he, tb_norm, tb_norm, div_mul_eq_mul_div]
  simp only [Complex.add_im, Complex.div_natCast_im, Complex.intCast_im, zero_div, add_zero]

lemma dual_summable {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : Pair) {w : ℂ} (hw : 0 < w.im) :
    Summable (dualTerm a b c m h w) := by
  obtain ⟨hc, hs⟩ := tb_swap ha hd
  let D : ℝ := (m : ℝ)^2 * (delta a b c : ℝ)
  have hD : 0 < D := by unfold D; positivity
  have hz : 0 < (w / (D : ℂ)).im := by
    rw [Complex.div_ofReal_im]
    exact div_pos hw hD
  apply Summable.of_norm_bounded (theta_summable hc hs (m := 1) (by decide) (0, 0) hz).norm
  intro v
  have hv : shift (0, 0) 1 v = v := by simp [shift]
  simp only [tb_dual_norm, hv, D, le_refl]

lemma theta_bound {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : Pair) :
    IsBoundedAtImInfty (thetaF a b c m h) := by
  have hs := (theta_summable ha hd hm h (z := Complex.I) (by simp)).norm
  refine isBoundedAtImInfty_iff.mpr
    ⟨∑' v : Pair, ‖phase (Complex.I * (Q a b c (shift h m v) : ℂ))‖, 1, ?_⟩
  intro τ hτ
  unfold thetaF theta
  apply tsum_of_norm_bounded hs.hasSum
  intro v
  exact tb_mono ha hd _ (by simpa only [Complex.I_im, UpperHalfPlane.coe_im] using hτ)

lemma dual_bound {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : Pair) {d : ℕ} (hd' : 0 < d) (j : ℤ) :
    IsBoundedAtImInfty (fun τ : ℍ => dual a b c m h ((d : ℂ) * ((d : ℂ)*τ + (j : ℂ)))) := by
  have hs := (dual_summable ha hd hm h (w := Complex.I) (by simp)).norm
  refine isBoundedAtImInfty_iff.mpr
    ⟨∑' v : Pair, ‖dualTerm a b c m h Complex.I v‖, 1, ?_⟩
  intro τ hτ
  unfold dual
  apply tsum_of_norm_bounded hs.hasSum
  intro v
  change ‖dualTerm a b c m h ((d : ℂ) * ((d : ℂ)*τ + (j : ℂ))) v‖ ≤
    ‖dualTerm a b c m h Complex.I v‖
  rw [tb_dual_norm, tb_dual_norm]
  obtain ⟨hc, hswap⟩ := tb_swap ha hd
  apply tb_mono hc hswap v
  rw [Complex.div_ofReal_im, Complex.div_ofReal_im, Complex.I_im]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.succ_le_iff.mpr hd')
  simpa [Complex.mul_im] using
    one_le_mul_of_one_le_of_one_le hd1 (one_le_mul_of_one_le_of_one_le hd1 hτ)

lemma gaussian_shift (A : ℂ) (hA : 0 < A.re) (x y : ℝ) :
    (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * A * ((n : ℂ) + x)^2 +
      2 * Real.pi * Complex.I * y * ((n : ℂ) + x))) =
    (1 / A ^ (1/2 : ℂ)) * ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) / A * ((k : ℂ) - y)^2 +
      2 * Real.pi * Complex.I * k * x) := by
  have hA0 : A ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hA
    exact lt_irrefl _ hA
  let B : ℂ := Complex.I * y - A * x
  let D : ℂ := -(Real.pi : ℂ) * A * (x : ℂ)^2 + 2 * Real.pi * Complex.I * y * x
  have hB : Complex.I * B = -(y : ℂ) - Complex.I * A * x := by
    dsimp only [B]
    rw [mul_sub, ← mul_assoc, Complex.I_mul_I]
    ring
  calc
    _ = Complex.exp D * ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * A * (n : ℂ)^2 +
          2 * Real.pi * B * (n : ℂ)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [← Complex.exp_add]
      apply congrArg Complex.exp
      dsimp only [B, D]
      push_cast
      ring
    _ = (1 / A ^ (1/2 : ℂ)) * (Complex.exp D * ∑' k : ℤ, Complex.exp
          (-(Real.pi : ℂ) / A * ((k : ℂ) + Complex.I * B)^2)) := by
      rw [Complex.tsum_exp_neg_quadratic hA B]
      exact mul_left_comm _ _ _
    _ = _ := by
      refine congrArg (fun t : ℂ => (1 / A ^ (1/2 : ℂ)) * t) ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [← Complex.exp_add, hB]
      apply congrArg Complex.exp
      dsimp only [D]
      push_cast
      field_simp [hA0]
      ring_nf
      rw [Complex.I_sq]
      ring

lemma gaussian_summable (A : ℂ) (hA : 0 < A.re) (x : ℝ) :
    Summable (fun n : ℤ => Complex.exp (-(Real.pi : ℂ) * A * ((n : ℂ) + x)^2)) := by
  have ht : 0 < (Complex.I * A).im := by rwa [Complex.I_mul_im]
  have hs := (summable_jacobiTheta₂_term_iff (Complex.I * A * x) (Complex.I * A)).mpr ht
  refine (hs.mul_left (Complex.exp (-(Real.pi : ℂ) * A * (x : ℂ)^2))).congr fun n => ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

def directG (A B : ℂ) (l u v : ℝ) (n : Pair) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * A * ((n.1 : ℂ) + u + l * ((n.2 : ℂ) + v)) ^ 2 -
    Real.pi * B * ((n.2 : ℂ) + v) ^ 2)

def dualG (A B : ℂ) (l u v : ℝ) (n : Pair) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) / A * (n.1 : ℂ) ^ 2 -
    Real.pi / B * ((n.2 : ℂ) - l * (n.1 : ℂ)) ^ 2 +
    2 * Real.pi * Complex.I * ((n.1 : ℂ) * u + (n.2 : ℂ) * v))

private def po2_mid (A B : ℂ) (l u v : ℝ) (t s : ℤ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * A⁻¹ * (t : ℂ) ^ 2) *
    Complex.exp (-(Real.pi : ℂ) * B * ((s : ℂ) + v) ^ 2) *
    Complex.exp (((2 * Real.pi * (t : ℝ) * (u + l * ((s : ℝ) + v)) : ℝ) : ℂ) * Complex.I)

private lemma po2_mid_sum (A B : ℂ) (hA : 0 < A.re) (hB : 0 < B.re) (l u v : ℝ) :
    Summable (Function.uncurry (po2_mid A B l u v)) := by
  have hA' : 0 < (A⁻¹).re := by
    rw [Complex.inv_re]
    refine div_pos hA (Complex.normSq_pos.mpr ?_)
    intro he
    rw [he, Complex.zero_re] at hA
    exact lt_irrefl _ hA
  have hs := (gaussian_summable A⁻¹ hA' 0).norm.mul_norm (gaussian_summable B hB v).norm
  apply Summable.of_norm
  simpa only [Function.uncurry, po2_mid, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I,
    mul_one, Complex.ofReal_zero, add_zero] using hs

private lemma po2_lift (A : ℂ) (hA : 0 < A.re) (x y : ℝ) (D : ℂ) (f g : ℤ → ℂ)
    (hf : ∀ n, f n = D * Complex.exp (-(Real.pi : ℂ) * A * ((n : ℂ) + x) ^ 2 +
      2 * Real.pi * Complex.I * y * ((n : ℂ) + x)))
    (hg : ∀ t, g t = D * Complex.exp (-(Real.pi : ℂ) / A * ((t : ℂ) - y) ^ 2 +
      2 * Real.pi * Complex.I * t * x)) :
    (∑' n, f n) = (1 / A ^ (1 / 2 : ℂ)) * ∑' t, g t := by
  rw [funext hf, funext hg, tsum_mul_left, tsum_mul_left, gaussian_shift A hA x y]
  exact mul_left_comm _ _ _

private lemma po2_first (A B : ℂ) (hA : 0 < A.re) (l u v : ℝ) (s : ℤ) :
    (∑' r : ℤ, directG A B l u v (r, s)) =
      (1 / A ^ (1 / 2 : ℂ)) * ∑' t : ℤ, po2_mid A B l u v t s := by
  refine po2_lift A hA (u + l * ((s : ℝ) + v)) 0
    (Complex.exp (-(Real.pi : ℂ) * B * ((s : ℂ) + v) ^ 2))
    (fun r => directG A B l u v (r, s)) (fun t => po2_mid A B l u v t s) ?_ ?_
  · intro r
    simp only [directG, ← Complex.exp_add]
    apply congrArg Complex.exp
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_intCast,
      Complex.ofReal_ofNat, Complex.ofReal_zero]
    ring
  · intro t
    simp only [po2_mid, ← Complex.exp_add]
    apply congrArg Complex.exp
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_intCast,
      Complex.ofReal_ofNat, Complex.ofReal_zero, div_eq_mul_inv]
    ring

private lemma po2_second (A B : ℂ) (hB : 0 < B.re) (l u v : ℝ) (t : ℤ) :
    (∑' s : ℤ, po2_mid A B l u v t s) =
      (1 / B ^ (1 / 2 : ℂ)) * ∑' k : ℤ, dualG A B l u v (t, k) := by
  refine po2_lift B hB v (l * (t : ℝ))
    (Complex.exp (-(Real.pi : ℂ) / A * (t : ℂ) ^ 2 + 2 * Real.pi * Complex.I * t * u))
    (po2_mid A B l u v t) (fun k => dualG A B l u v (t, k)) ?_ ?_
  · intro s
    simp only [po2_mid, ← Complex.exp_add]
    apply congrArg Complex.exp
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_intCast,
      Complex.ofReal_ofNat, div_eq_mul_inv]
    ring
  · intro k
    simp only [dualG, ← Complex.exp_add]
    apply congrArg Complex.exp
    simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat, div_eq_mul_inv]
    ring

lemma gaussian_two (A B : ℂ) (hA : 0 < A.re) (hB : 0 < B.re) (l u v : ℝ)
    (h1 : Summable (directG A B l u v)) (h2 : Summable (dualG A B l u v)) :
    (∑' n, directG A B l u v n) =
      (1 / A ^ (1 / 2 : ℂ)) * (1 / B ^ (1 / 2 : ℂ)) * ∑' n, dualG A B l u v n := by
  have hcomm : (∑' r : ℤ, ∑' s : ℤ, directG A B l u v (r, s)) =
      ∑' s : ℤ, ∑' r : ℤ, directG A B l u v (r, s) := by
    symm
    apply Summable.tsum_comm
    exact h1
  rw [h1.tsum_prod, hcomm, h2.tsum_prod]
  simp_rw [po2_first A B hA l u v]
  rw [tsum_mul_left, (po2_mid_sum A B hA hB l u v).tsum_comm]
  simp_rw [po2_second A B hB l u v]
  rw [tsum_mul_left, mul_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c076728f85313cd3e6ae124000263ff313ecce48/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H2.lean#L39-L49
private lemma cpow_ofReal_mul_half {c : ℝ} (hc : 0 < c) (z : ℂ) :
    ((c : ℂ) * z) ^ (1 / 2 : ℂ) = (Real.sqrt c : ℂ) * z ^ (1 / 2 : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hc0 hz), Complex.cpow_def_of_ne_zero hz,
      Complex.log_ofReal_mul hc hz, add_mul, Complex.exp_add]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hc, Complex.ofReal_exp, Complex.ofReal_mul]
    push_cast
    rfl

private lemma gaussian_factor {A B d m : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : A*B = m^4*d) {w : ℂ} (hw : 0 < w.im) :
    (1 / ((A : ℂ) * (Complex.I/w)) ^ (1/2 : ℂ)) *
        (1 / ((B : ℂ) * (Complex.I/w)) ^ (1/2 : ℂ)) =
      (-Complex.I * w) / ((m : ℂ)^2 * Real.sqrt d) := by
  have hn : w ≠ 0 := ne_of_apply_ne Complex.im (by simp [hw.ne'])
  have hs : ((Real.sqrt A : ℂ) * Real.sqrt B) = (m : ℂ)^2 * Real.sqrt d := by
    have hr : Real.sqrt A * Real.sqrt B = m^2 * Real.sqrt d := by
      rw [← Real.sqrt_mul hA.le, h, show m^4 = (m^2)^2 by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (sq_nonneg m)]
    exact_mod_cast hr
  have hq : (Complex.I/w)^(1/2 : ℂ) * (Complex.I/w)^(1/2 : ℂ) = Complex.I/w := by
    rw [← Complex.cpow_add _ _ (div_ne_zero Complex.I_ne_zero hn), show (1/2 : ℂ) + 1/2 = 1 by norm_num,
      Complex.cpow_one]
  rw [cpow_ofReal_mul_half hA, cpow_ofReal_mul_half hB, div_mul_div_comm, one_mul,
    mul_mul_mul_comm, hs, hq, one_div, mul_inv, inv_div, div_eq_mul_inv w, Complex.inv_I,
    div_eq_mul_inv]
  ring

private lemma reciprocal_im {z : ℂ} (hz : 0 < z.im) : 0 < (-1/z).im := by
  have hz0 : z ≠ 0 := ne_of_apply_ne Complex.im (by simp [hz.ne'])
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im]
  rw [neg_div, neg_neg]
  exact div_pos hz (Complex.normSq_pos.mpr hz0)

set_option maxHeartbeats 1000000 in
lemma theta_reciprocal {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : Pair) {w : ℂ} (hw : 0 < w.im) :
    theta a b c m h (-1/w) =
      ((-Complex.I * w) / ((m : ℂ)^2 * Real.sqrt (delta a b c))) * dual a b c m h w := by
  let A : ℝ := 2*a*(m : ℝ)^2
  let B : ℝ := (delta a b c : ℝ)*(m : ℝ)^2/(2*a)
  let l : ℝ := (b : ℝ)/(2*a)
  let u : ℝ := (h.1 : ℝ)/m
  let v : ℝ := (h.2 : ℝ)/m
  let t := Complex.I/w
  have hn : w ≠ 0 := ne_of_apply_ne Complex.im (by simp [hw.ne'])
  have ht : 0 < t.re := by
    rw [show t = Complex.I * w⁻¹ by rfl, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_sub, Complex.inv_im]
    rw [neg_div, neg_neg]
    exact div_pos hw (Complex.normSq_pos.mpr hn)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hr : A * B = (m : ℝ)^4 * (delta a b c : ℝ) := by
    dsimp [A,B]
    field_simp
  have hA' : 0 < ((A : ℂ) * t).re := by simpa using mul_pos hA ht
  have hB' : 0 < ((B : ℂ) * t).re := by simpa using mul_pos hB ht
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hd' : (delta a b c : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 : directG (A*t) (B*t) l u v =
      (fun n : Pair => phase ((-1/w) * (Q a b c (shift h m n) : ℂ))) := by
    funext n
    dsimp only [directG, phase, A, B, l, t, u, v, Q, shift, delta]
    congr 1
    push_cast
    field_simp
    ring
  have h2 : dualG (A*t) (B*t) l u v = dualTerm a b c m h w := by
    funext n
    dsimp only [dualG, dualTerm, A, B, l, t, u, v, Q, dot, phase]
    congr 1
    push_cast
    field_simp [Complex.I_ne_zero]
    simp only [Complex.I_sq]
    unfold delta
    push_cast
    ring
  have hg := gaussian_two _ _ hA' hB' l u v
    (h1.symm ▸ theta_summable ha hd hm h (reciprocal_im hw))
    (h2.symm ▸ dual_summable ha hd hm h hw)
  rw [h1, h2] at hg
  unfold t at hg
  rw [gaussian_factor hA hB hr hw] at hg
  push_cast at hg
  exact hg

-- The residue representative and the integral quotient parametrise the lattice.
private def ts_class (n : ℕ) [NeZero n] : ZMod n × ℤ ≃ ℤ :=
  Equiv.ofBijective (fun t : ZMod n × ℤ => (t.1.val : ℤ) + (n : ℤ) * t.2) (by
    constructor
    · rintro ⟨u, x⟩ ⟨v, y⟩ e
      change (u.val : ℤ) + (n : ℤ) * x = (v.val : ℤ) + (n : ℤ) * y at e
      have h : u = v := by
        have hu := (ZMod.intCast_eq_iff n ((u.val : ℤ) + (n : ℤ) * x) u).mpr ⟨x, rfl⟩
        have hv := (ZMod.intCast_eq_iff n ((v.val : ℤ) + (n : ℤ) * y) v).mpr ⟨y, rfl⟩
        rw [e] at hu
        exact hu.symm.trans hv
      subst v
      have hn : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      exact Prod.ext rfl (mul_left_cancel₀ hn (add_left_cancel e))
    · intro z
      obtain ⟨x, hx⟩ := (ZMod.intCast_eq_iff n z (z : ZMod n)).mp rfl
      exact ⟨((z : ZMod n), x), hx.symm⟩)

private def ts_pairs (n : ℕ) [NeZero n] : (ZMod n × ZMod n) × Pair ≃ Pair :=
  (Equiv.prodProdProdComm (ZMod n) (ZMod n) ℤ ℤ).trans
    ((ts_class n).prodCongr (ts_class n))

private lemma ts_shift (h : Pair) (m n : ℕ) [NeZero n] (u : ZMod n × ZMod n) (v : Pair) :
    shift h m (ts_pairs n (u, v)) = shift (shift h m (res u)) (m * n) v := by
  change shift h m (shift (res u) n v) = _
  apply Prod.ext <;> simp only [shift, Nat.cast_mul] <;> ring

private lemma ts_phase {q r : ℤ} {n : ℕ} [NeZero n] (s : ℤ)
    (he : (q : ZMod n) = (r : ZMod n)) :
    phase ((s : ℂ) / (n : ℂ) * (q : ℂ)) = phase ((s : ℂ) * (r : ℂ) / (n : ℂ)) := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub r q n).mp he.symm
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have e : (s : ℂ) / (n : ℂ) * (q : ℂ) =
      (s : ℂ) * (r : ℂ) / (n : ℂ) + ((s * t : ℤ) : ℂ) := by
    rw [sub_eq_iff_eq_add.mp ht]
    push_cast
    field_simp <;> ring
  rw [e, phase_add, phase_int, mul_one]

lemma theta_congr {a b c : ℤ} {m : ℕ} {h g : Pair}
    (e1 : (h.1 : ZMod m) = (g.1 : ZMod m))
    (e2 : (h.2 : ZMod m) = (g.2 : ZMod m)) (z : ℂ) :
    theta a b c m h z = theta a b c m g z := by
  obtain ⟨x, hx⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub g.1 h.1 m).mp e1.symm
  obtain ⟨y, hy⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub g.2 h.2 m).mp e2.symm
  let w : Pair := (x, y)
  have hs (v : Pair) : shift h m v = shift g m (w + v) := by
    apply Prod.ext
    · change h.1 + (m : ℤ) * v.1 = g.1 + (m : ℤ) * (x + v.1)
      linear_combination hx
    · change h.2 + (m : ℤ) * v.2 = g.2 + (m : ℤ) * (y + v.2)
      linear_combination hy
  unfold theta
  simp_rw [hs]
  exact (Equiv.addLeft w).tsum_eq (fun v : Pair => phase (z * (Q a b c (shift g m v) : ℂ)))

lemma theta_neg (a b c : ℤ) (m : ℕ) (h : Pair) (z : ℂ) :
    theta a b c m (-h) z = theta a b c m h z := by
  have hs (v : Pair) : Q a b c (shift (-h) m v) = Q a b c (shift h m (-v)) := by
    simp only [Q, shift, Prod.fst_neg, Prod.snd_neg]
    ring
  unfold theta
  simp_rw [hs]
  exact (Equiv.neg Pair).tsum_eq (fun v : Pair => phase (z * (Q a b c (shift h m v) : ℂ)))

lemma theta_split {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m n : ℕ} [NeZero n] (hm : 0 < m) (h : Pair) (s : ℤ) {z : ℂ} (hz : 0 < z.im) :
    theta a b c m h ((s : ℂ) / (n : ℂ) + z) =
      ∑ u : ZMod n × ZMod n, phase ((s : ℂ) * (Q a b c (shift h m (res u)) : ℂ) / (n : ℂ)) *
        theta a b c (m * n) (shift h m (res u)) z := by
  let f := fun v : Pair => phase (((s : ℂ) / (n : ℂ) + z) * (Q a b c (shift h m v) : ℂ))
  have hf : Summable f :=
    theta_summable ha hd hm h (z := (s : ℂ) / (n : ℂ) + z) (by simpa using hz)
  have hprod : Summable (fun t => f (ts_pairs n t)) := hf.comp_injective (ts_pairs n).injective
  change (∑' v, f v) = _
  rw [← (ts_pairs n).tsum_eq f, hprod.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [theta, ← tsum_mul_left]
  apply tsum_congr
  intro v
  dsimp only [f]
  rw [ts_shift, add_mul, phase_add]
  apply congrArg (fun w : ℂ => w * phase (z * (Q a b c
    (shift (shift h m (res u)) (m * n) v) : ℂ)))
  apply ts_phase
  simp only [Q, shift, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul, add_zero]

private lemma th_im (n : ℕ) [NeZero n] (d : ℤ) (τ : ℍ) :
    0 < ((n : ℂ) * ((n : ℂ) * τ + (d : ℂ))).im := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  simpa [Complex.mul_im] using mul_pos hn (mul_pos hn τ.im_pos)

private lemma th_denom (γ : SL(2, ℤ)) (τ : ℍ) :
    UpperHalfPlane.denom γ τ = (γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ) := by
  simp [UpperHalfPlane.denom]

private lemma th_det (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h := γ.prop
  rwa [Matrix.det_fin_two] at h

set_option maxHeartbeats 700000 in
lemma theta_slash_pos {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : Pair) (γ : SL(2, ℤ)) {n : ℕ} [NeZero n]
    (hn : γ 1 0 = (n : ℤ)) (τ : ℍ) :
    (thetaF a b c m h ∣[(1 : ℤ)] mapGL ℝ γ) τ =
      ((-Complex.I) / ((m : ℂ)^2 * n * Real.sqrt (delta a b c))) *
        ∑ u : ZMod n × ZMod n, phase ((γ 0 0 : ℂ) * (Q a b c (shift h m (res u)) : ℂ) / (n : ℂ)) *
          dual a b c (m*n) (shift h m (res u)) ((n : ℂ) * ((n : ℂ)*τ + (γ 1 1 : ℂ))) := by
  have hnp := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hnp.ne'
  have hd0 : (n : ℂ) * τ + (γ 1 1 : ℂ) ≠ 0 := by
    have h := denom_ne_zero (γ : GL (Fin 2) ℝ) τ
    rwa [th_denom, hn, Int.cast_natCast] at h
  have he : ((γ • τ : ℍ) : ℂ) = (γ 0 0 : ℂ) / (n : ℂ) +
      (-1 / ((n : ℂ) * ((n : ℂ) * τ + (γ 1 1 : ℂ)))) := by
    have hdet := th_det γ
    rw [hn] at hdet
    have hdet' : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (n : ℂ) = 1 := by
      exact_mod_cast hdet
    rw [coe_specialLinearGroup_apply, hn]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast, Int.cast_natCast,
      Complex.ofReal_natCast]
    apply (div_eq_iff hd0).mpr
    rw [add_mul, div_mul_eq_div_div, div_mul_cancel₀ _ hd0]
    field_simp [hn0]
    linear_combination -hdet'
  have hw := th_im n (γ 1 1) τ
  change (thetaF a b c m h ∣[(1 : ℤ)] γ) τ = _
  rw [ModularForm.SL_slash_apply, th_denom, hn, Int.cast_natCast, zpow_neg_one, thetaF,
    he, theta_split ha hd hm h (γ 0 0) (reciprocal_im hw), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [theta_reciprocal ha hd (Nat.mul_pos hm hnp) _ hw, Nat.cast_mul]
  have hs : (Real.sqrt (delta a b c) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (show 0 < (delta a b c : ℝ) by exact_mod_cast hd)).ne'
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp [hd0, hs, hm0, hn0] <;> ring

section

open Filter Topology

private lemma cu_q_pos {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {v : Pair} (hv : v ≠ 0) : 0 < Q a b c v := by
  by_cases hy : v.2 = 0
  · have hx : v.1 ≠ 0 := fun hx => hv (Prod.ext hx hy)
    simpa [Q, hy] using mul_pos ha (sq_pos_of_ne_zero hx)
  have he : 4 * a * Q a b c v =
      (2*a*v.1 + b*v.2)^2 + delta a b c * v.2^2 := by unfold Q delta; ring
  refine pos_of_mul_pos_right ?_ (show 0 ≤ 4 * a by positivity)
  rw [he]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy))

-- All nonzero dual lattice vectors decay, leaving just the constant term.
lemma cu_dual_limit {a b c : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    {m : ℕ} (hm : 0 < m) (h : Pair) {n : ℕ} (hn : 0 < n) (j : ℤ) :
    Tendsto (fun τ : ℍ => dual a b c m h ((n : ℂ) * ((n : ℂ)*τ + (j : ℂ))))
      UpperHalfPlane.atImInfty (𝓝 (1 : ℂ)) := by
  let w (τ : ℍ) := (n : ℂ) * ((n : ℂ)*τ + (j : ℂ))
  have hw : Tendsto (fun τ => (w τ).im) atImInfty atTop := by
    have him : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simpa [w, Complex.mul_im] using (him.const_mul_atTop hn').const_mul_atTop hn'
  obtain ⟨hc, hswap⟩ := tb_swap ha hd
  have hD : 0 < (m : ℝ)^2 * (delta a b c : ℝ) := by positivity
  let g (v : Pair) := if v = 0 then (1 : ℂ) else 0
  have hsum : (∑' v : Pair, g v) = 1 := by
    rw [tsum_eq_single (0 : Pair)]
    · simp [g]
    · intro v hv
      simp [g, hv]
  have hg (v : Pair) : Tendsto (fun τ : ℍ => dualTerm a b c m h (w τ) v)
      atImInfty (𝓝 (g v)) := by
    by_cases hv : v = 0
    · subst v
      simpa [dualTerm, g, Q, dot, phase] using
        (tendsto_const_nhds : Tendsto (fun _ : ℍ => (1 : ℂ)) atImInfty (𝓝 1))
    have hq : 0 < (Q c (-b) a v : ℝ) := by exact_mod_cast cu_q_pos hc hswap hv
    rw [show g v = 0 from if_neg hv, tendsto_zero_iff_norm_tendsto_zero]
    simp only [tb_dual_norm, theta_phase_norm, Complex.div_ofReal_im]
    have hlim := (hw.atTop_div_const hD).const_mul_atTop (show (0 : ℝ) < 2 by norm_num)
    exact Real.tendsto_exp_atBot.comp
      ((hlim.atTop_mul_const hq).const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos))
  have hab : ∀ᶠ τ in atImInfty, ∀ v : Pair,
      ‖dualTerm a b c m h (w τ) v‖ ≤ ‖dualTerm a b c m h Complex.I v‖ := by
    filter_upwards [hw.eventually (eventually_ge_atTop 1)] with τ hτ v
    rw [tb_dual_norm, tb_dual_norm]
    apply tb_mono hc hswap v
    rw [Complex.div_ofReal_im, Complex.div_ofReal_im, Complex.I_im]
    exact div_le_div_of_nonneg_right hτ hD.le
  have hs := (dual_summable ha hd hm h (w := Complex.I) (by simp)).norm
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun τ : ℍ => dualTerm a b c m h (w τ)) (g := g) hs hg hab
  rw [hsum] at ht
  exact ht

end

open Filter Topology

def cuspphase (s : ℤ) (n : ℕ) (q : ℤ) : ℂ :=
  phase ((s : ℂ) * (q : ℂ) / (n : ℂ))

lemma cu_phase_congr {m n : ℕ} [NeZero n] (hmn : n ∣ m) (s : ℤ) {q q' : ℤ}
    (he : (q : ZMod m) = (q' : ZMod m)) : cuspphase s n q = cuspphase s n q' := by
  have he' : (q : ZMod n) = (q' : ZMod n) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at he ⊢
    exact (Int.natCast_dvd_natCast.mpr hmn).trans he
  rw [cuspphase, cuspphase, ← ts_phase s he', div_mul_eq_mul_div]

def cuspfactor (m n : ℕ) (D : ℤ) : ℂ :=
  (-Complex.I / ((m : ℂ)^2 * n * Real.sqrt (-D : ℤ))) *
    (Fintype.card (Fin n × Fin n) : ℂ)

lemma cu_limit {a b c D : ℤ} (ha : 0 < a) (hd : 0 < delta a b c)
    (hD : b^2 - 4*a*c = D) {m : ℕ} (hm : 0 < m) (h : Pair) (γ : SL(2, ℤ))
    {n : ℕ} [NeZero n] (hn : γ 1 0 = (n : ℤ)) (hmn : n ∣ m) :
    Tendsto (thetaF a b c m h ∣[(1 : ℤ)] mapGL ℝ γ) atImInfty
      (𝓝 (cuspfactor m n D * cuspphase (γ 0 0) n (Q a b c h))) := by
  have hnp := Nat.pos_of_ne_zero (NeZero.ne n)
  let α := -Complex.I / ((m : ℂ)^2 * n * Real.sqrt (delta a b c))
  let L := cuspphase (γ 0 0) n (Q a b c h)
  let G (u : ZMod n × ZMod n) (τ : ℍ) :=
    cuspphase (γ 0 0) n (Q a b c (shift h m (res u))) *
      dual a b c (m*n) (shift h m (res u)) ((n : ℂ) * ((n : ℂ)*τ + (γ 1 1 : ℂ)))
  have hG (u : ZMod n × ZMod n) : Tendsto (G u) atImInfty (𝓝 L) := by
    have hmn' : (m : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff m n).mpr hmn
    have he : cuspphase (γ 0 0) n (Q a b c (shift h m (res u))) = L := by
      apply cu_phase_congr (dvd_refl n)
      simp only [Q, shift, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
        hmn', zero_mul, add_zero]
    simp only [G, he]
    simpa only [mul_one] using (cu_dual_limit ha hd (Nat.mul_pos hm hnp)
      (shift h m (res u)) hnp (γ 1 1)).const_mul L
  rw [funext (theta_slash_pos ha hd hm h γ hn)]
  have hc : (∑ _u : ZMod n × ZMod n, L) = (Fintype.card (Fin n × Fin n) : ℂ) * L := by
    simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_prod, ZMod.card]
  have hD' : -D = delta a b c := by rw [← hD]; unfold delta; ring
  rw [cuspfactor, hD', mul_assoc _ (Fintype.card (Fin n × Fin n) : ℂ) _, ← hc]
  exact (tendsto_finsetSum Finset.univ (fun i _ => hG i)).const_mul α


end BinaryTheta
end

noncomputable section
namespace RayClassDecomp

open NumberField
open scoped Classical nonZeroDivisors

set_option maxHeartbeats 1200000 in
private lemma exists_imag_quad_basis (F : Subfield ℂ) [NumberField F]
    (hrank : Module.finrank ℚ F = 2)
    (himag : ∃ x : F, starRingEnd ℂ (x : ℂ) ≠ (x : ℂ)) :
    ∃ (b : Module.Basis (Fin 2) ℤ (𝓞 F)) (s t : ℤ),
      b 0 = 1 ∧ (b 1) ^ 2 = s • b 1 + t • 1 ∧
      NumberField.discr F = s ^ 2 + 4 * t ∧
      NumberField.discr F < 0 ∧
      ∀ x y : ℤ, Algebra.norm ℤ (x • b 0 + y • b 1) = x ^ 2 + s * x * y - t * y ^ 2 := by
  let b0 := NumberField.RingOfIntegers.basis F
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank, hrank]
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  let B : Module.Basis (Fin 2) ℤ (𝓞 F) := b0.reindex e
  let r0 : ℤ := B.repr 1 0
  let r1 : ℤ := B.repr 1 1
  have h1_eq : (1 : 𝓞 F) = r0 • B 0 + r1 • B 1 := by
    have hsum := (B.sum_repr 1).symm
    rwa [Fin.sum_univ_two] at hsum
  have hgcd : Int.gcd r0 r1 = 1 := by
    set g : ℕ := Int.gcd r0 r1
    obtain ⟨q0, hq0⟩ := Int.gcd_dvd_left r0 r1
    obtain ⟨q1, hq1⟩ := Int.gcd_dvd_right r0 r1
    let y : 𝓞 F := q0 • B 0 + q1 • B 1
    have h1y : (g : 𝓞 F) * y = 1 := by
      have hsmul : (g : ℤ) • y = 1 := by
        calc
          (g : ℤ) • y = ((g : ℤ) * q0) • B 0 + ((g : ℤ) * q1) • B 1 := by
            simp only [y, smul_add, smul_smul]
          _ = r0 • B 0 + r1 • B 1 := by rw [← hq0, ← hq1]
          _ = 1 := h1_eq.symm
      simpa [zsmul_eq_mul] using hsmul
    have hg_ne : g ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, zero_mul] at h1y
      exact zero_ne_one h1y
    have h1_coe : ((g : ℤ) : F) * (y : F) = 1 := by exact_mod_cast h1y
    have hy_eq : (y : F) = ((g : ℤ) : F)⁻¹ := eq_inv_of_mul_eq_one_right h1_coe
    have hint_inv : IsIntegral ℤ (((g : ℚ)⁻¹ : ℚ)) := by
      have hy_int : IsIntegral ℤ (y : F) := y.2
      rw [hy_eq] at hy_int
      have hmap : algebraMap ℚ F ((g : ℚ)⁻¹) = ((g : ℤ) : F)⁻¹ := by simp [map_inv₀]
      rw [← hmap] at hy_int
      exact (isIntegral_algebraMap_iff (algebraMap ℚ F).injective).mp hy_int
    obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_inv
    have hgk : (g : ℤ) * k = 1 := by
      have hq : ((g : ℤ) : ℚ) * (k : ℚ) = 1 := by
        change (k : ℚ) = (g : ℚ)⁻¹ at hk
        rw [hk, Int.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hg_ne)]
      exact_mod_cast hq
    exact Nat.dvd_one.mp (Int.ofNat_dvd.mp ⟨k, hgk.symm⟩)
  have hbez : r0 * Int.gcdA r0 r1 + r1 * Int.gcdB r0 r1 = 1 := by
    have h := Int.gcd_eq_gcd_ab r0 r1
    rw [hgcd, Nat.cast_one] at h
    exact h.symm
  let u : ℤ := -(Int.gcdB r0 r1)
  let v : ℤ := Int.gcdA r0 r1
  have hdet : r0 * v - r1 * u = 1 := by dsimp only [u, v]; linear_combination hbez
  let P : Matrix (Fin 2) (Fin 2) ℤ := !![r0, u; r1, v]
  have hPdet : P.det = 1 := by rw [Matrix.det_fin_two]; simpa [P, mul_comm u r1] using hdet
  let b : Module.Basis (Fin 2) ℤ (𝓞 F) :=
    B.map (Matrix.toLinearEquiv B P (by rw [hPdet]; exact isUnit_one))
  have hb0 : b 0 = 1 := by
    change Matrix.toLin B B P (B 0) = 1
    rw [Matrix.toLin_self, Fin.sum_univ_two]
    exact h1_eq.symm
  let s : ℤ := b.repr ((b 1) ^ 2) 1
  let t : ℤ := b.repr ((b 1) ^ 2) 0
  have hω2 : (b 1) ^ 2 = s • b 1 + t • 1 := by
    have hsum := (b.sum_repr ((b 1) ^ 2)).symm
    rw [Fin.sum_univ_two, hb0, add_comm] at hsum
    exact hsum
  have hentry (x y : ℤ) :
      Algebra.leftMulMatrix b (x • b 0 + y • b 1) = !![x, t * y; y, x + s * y] := by
    let z := x • b 0 + y • b 1
    have hz0 : z * b 0 = x • b 0 + y • b 1 := by
      change z * b 0 = z
      rw [hb0, mul_one]
    have hz1 : z * b 1 = (t * y) • b 0 + (x + s * y) • b 1 := by
      dsimp only [z]
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, hb0, one_mul, ← sq, hω2]
      simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul]
      ring
    change Algebra.leftMulMatrix b z = _
    ext i j
    simp only [Algebra.leftMulMatrix_apply, Algebra.coe_lmul_eq_mul, LinearMap.toMatrix_apply,
      LinearMap.mul_apply']
    fin_cases i <;> fin_cases j <;> simp
    all_goals
      first | rw [hz0] | rw [hz1]
      rw [map_add, map_smul, map_smul, b.repr_self, b.repr_self]
      simp [Finsupp.single_apply]
  have hnorm : ∀ x y : ℤ, Algebra.norm ℤ (x • b 0 + y • b 1) = x ^ 2 + s * x * y - t * y ^ 2 := by
    intro x y
    rw [Algebra.norm_eq_matrix_det b, hentry, Matrix.det_fin_two_of]
    ring
  have hdiscr : NumberField.discr F = s ^ 2 + 4 * t := by
    have htr (x y : ℤ) : Algebra.trace ℤ (𝓞 F) (x • b 0 + y • b 1) = x + (x + s * y) := by
      rw [Algebra.trace_eq_matrix_trace b, hentry, Matrix.trace_fin_two_of]
    have htr1 : Algebra.trace ℤ (𝓞 F) 1 = 2 := by
      simpa [hb0] using htr 1 0
    have htrω : Algebra.trace ℤ (𝓞 F) (b 1) = s := by
      simpa using htr 0 1
    have htrω2 : Algebra.trace ℤ (𝓞 F) (b 1 * b 1) = s ^ 2 + 2 * t := by
      rw [← sq, hω2, map_add, map_smul, map_smul, htr1, htrω]
      simp only [smul_eq_mul]
      ring
    rw [← NumberField.discr_eq_discr F b, Algebra.discr_def, Matrix.det_fin_two]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hb0, one_mul,
      mul_one, htr1, htrω, htrω2]
    ring
  have hD_neg : NumberField.discr F < 0 := by
    have hn : InfinitePlace.nrComplexPlaces F ≠ 0 := by
      intro h0
      haveI : IsTotallyReal F := nrComplexPlaces_eq_zero_iff.mp h0
      obtain ⟨x, hx⟩ := himag
      apply hx
      exact DFunLike.congr_fun (ComplexEmbedding.isReal_iff.mp
        (IsTotallyReal.complexEmbedding_isReal F.subtype)) x
    have heq := InfinitePlace.card_add_two_mul_card_eq_rank F
    have hn1 : InfinitePlace.nrComplexPlaces F = 1 := by omega
    have h := NumberField.sign_discr F
    rw [hn1, pow_one] at h
    rcases lt_trichotomy (NumberField.discr F) 0 with hlt | h0 | hpos
    · exact hlt
    · simp [h0] at h
    · rw [Int.sign_eq_one_of_pos hpos] at h
      contradiction
  exact ⟨b, s, t, hb0, hω2, hdiscr, hD_neg, hnorm⟩

set_option maxHeartbeats 800000 in
private lemma finite_units_of_imag_quad {F : Subfield ℂ} [NumberField F]
    {b : Module.Basis (Fin 2) ℤ (𝓞 F)} {s t : ℤ}
    (hD_neg : s ^ 2 + 4 * t < 0)
    (hnorm : ∀ x y : ℤ, Algebra.norm ℤ (x • b 0 + y • b 1) = x ^ 2 + s * x * y - t * y ^ 2) :
    Finite (𝓞 F)ˣ := by
  let B : ℤ := 2 + 2 * |s|
  let box : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (-2 : ℤ) 2
  refine Finite.of_injective (f := fun u : (𝓞 F)ˣ =>
      (⟨(b.repr (u : 𝓞 F) 0, b.repr (u : 𝓞 F) 1), ?_⟩ : box)) ?_
  · set x : ℤ := b.repr (u : 𝓞 F) 0
    set y : ℤ := b.repr (u : 𝓞 F) 1
    have hu_eq : (u : 𝓞 F) = x • b 0 + y • b 1 := by
      have := (b.sum_repr (u : 𝓞 F)).symm
      rwa [Fin.sum_univ_two] at this
    have hnu : Algebra.norm ℤ (u : 𝓞 F) = x ^ 2 + s * x * y - t * y ^ 2 := by
      rw [hu_eq, hnorm]
    have hunit_norm : Algebra.norm ℤ (u : 𝓞 F) = 1 ∨ Algebra.norm ℤ (u : 𝓞 F) = -1 :=
      Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ))
    have hpos_form : 4 * (x ^ 2 + s * x * y - t * y ^ 2) =
        (2 * x + s * y) ^ 2 + (-(s ^ 2 + 4 * t)) * y ^ 2 := by ring
    have hnn : 0 ≤ x ^ 2 + s * x * y - t * y ^ 2 := by
      nlinarith [sq_nonneg (2 * x + s * y), sq_nonneg y]
    have h1 : x ^ 2 + s * x * y - t * y ^ 2 = 1 := by
      rcases hunit_norm with h | h <;> linarith
    have hy2 : y ^ 2 ≤ 4 := by
      have : (-(s ^ 2 + 4 * t)) * y ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * x + s * y)]
      have hD1 : 1 ≤ -(s ^ 2 + 4 * t) := by omega
      nlinarith [sq_nonneg y]
    have hy_bd : -2 ≤ y ∧ y ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    have h2xs : (2 * x + s * y) ^ 2 ≤ 4 := by nlinarith [sq_nonneg y]
    have h2xs_bd : -2 ≤ 2 * x + s * y ∧ 2 * x + s * y ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    have hsy_bd : -2 * |s| ≤ s * y ∧ s * y ≤ 2 * |s| := by
      rcases le_total 0 s with hs | hs
      · rw [abs_of_nonneg hs]; constructor <;> nlinarith
      · rw [abs_of_nonpos hs]; constructor <;> nlinarith
    have hx_bd : -B ≤ x ∧ x ≤ B := by
      dsimp only [B]; constructor <;> linarith
    simp only [box, Finset.mem_product, Finset.mem_Icc]
    exact ⟨hx_bd, hy_bd⟩
  · intro u₁ u₂ h
    have hpair : (b.repr (u₁ : 𝓞 F) 0, b.repr (u₁ : 𝓞 F) 1) =
        (b.repr (u₂ : 𝓞 F) 0, b.repr (u₂ : 𝓞 F) 1) := congrArg Subtype.val h
    apply Units.ext
    apply b.repr.injective
    ext i
    fin_cases i
    · exact congrArg Prod.fst hpair
    · exact congrArg Prod.snd hpair

set_option maxHeartbeats 1800000 in
private lemma exists_coprime_class_rep {F : Subfield ℂ} [NumberField F]
    {𝔣 : Ideal (𝓞 F)} (h𝔣 : 𝔣 ≠ ⊥) (hproper : 𝔣 ≠ ⊤) (cl : ClassGroup (𝓞 F)) :
    ∃ (A : Ideal (𝓞 F)) (hA : A ≠ ⊥), IsCoprime A 𝔣 ∧
      ClassGroup.mk0 ⟨A, mem_nonZeroDivisors_of_ne_zero hA⟩ = cl := by
  obtain ⟨B0, hB0⟩ := ClassGroup.mk0_surjective cl⁻¹
  set B : Ideal (𝓞 F) := B0.1
  have hB_ne : B ≠ ⊥ := nonZeroDivisors.coe_ne_zero B0
  have hB𝔣_ne : B * 𝔣 ≠ ⊥ := mul_ne_zero hB_ne h𝔣
  let facs := UniqueFactorizationMonoid.normalizedFactors (B * 𝔣)
  let s : Finset (Ideal (𝓞 F)) := facs.toFinset
  by_cases hs : s.Nonempty
  · have hprime : ∀ P ∈ s, Prime P := fun P hP =>
      UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
    let e : Ideal (𝓞 F) → ℕ := fun P => Multiset.count P (UniqueFactorizationMonoid.normalizedFactors B)
    have hx_ex : ∀ P : s, ∃ x : 𝓞 F, x ∈ P.1 ^ e P.1 ∧ x ∉ P.1 ^ (e P.1 + 1) := by
      intro P
      have hP := hprime P.1 P.2
      exact Ideal.exists_mem_pow_notMem_pow_succ P.1 hP.ne_zero (mt Ideal.isUnit_iff.mpr hP.not_unit) (e P.1)
    choose x hx_mem hx_nmem using hx_ex
    obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (id : Ideal (𝓞 F) → Ideal (𝓞 F))
      (fun P => e P + 1) hprime (fun _ _ _ _ hne => hne) x
    have hy_ne : y ≠ 0 := by
      intro h0
      obtain ⟨P, hPs⟩ := hs
      have hsub := hy P hPs
      rw [h0, zero_sub] at hsub
      exact hx_nmem ⟨P, hPs⟩ (by simpa using (P ^ (e P + 1)).neg_mem hsub)
    have hy_in_pow : ∀ P ∈ s, y ∈ P ^ e P := by
      intro P hPs
      have hsub := hy P hPs
      have hle : P ^ (e P + 1) ≤ P ^ e P := Ideal.pow_le_pow_right (Nat.le_succ _)
      have h1 : y = (y - x ⟨P, hPs⟩) + x ⟨P, hPs⟩ := by ring
      rw [h1]
      exact (P ^ e P).add_mem (hle hsub) (hx_mem ⟨P, hPs⟩)
    have hy_not_in_succ : ∀ P ∈ s, y ∉ P ^ (e P + 1) := by
      intro P hPs hym
      have hsub := hy P hPs
      have h1 : x ⟨P, hPs⟩ = y - (y - x ⟨P, hPs⟩) := by ring
      apply hx_nmem ⟨P, hPs⟩
      rw [h1]
      exact (P ^ (e P + 1)).sub_mem hym hsub
    have hB_dvd_y : B ∣ Ideal.span {y} := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      have hB_eq : B = (UniqueFactorizationMonoid.normalizedFactors B).prod :=
        (Ideal.prod_normalizedFactors_eq_self hB_ne).symm
      rw [hB_eq]
      -- Each prime factor P of B belongs to s, and y ∈ P ^ e P
      have hsub_fac : ∀ P ∈ (UniqueFactorizationMonoid.normalizedFactors B).toFinset, P ∈ s := by
        intro P hPB
        rw [Multiset.mem_toFinset] at hPB ⊢
        have hP_prime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hPB
        have hP_dvd : P ∣ B * 𝔣 := dvd_mul_of_dvd_left (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPB) 𝔣
        obtain ⟨Q, hQ_mem, hQ_assoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hB𝔣_ne hP_prime.irreducible hP_dvd
        rwa [associated_iff_eq.mp hQ_assoc]
      have hprod_eq : (UniqueFactorizationMonoid.normalizedFactors B).prod =
          ∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors B).toFinset, P ^ e P := by
        rw [← Finset.prod_multiset_count]
      rw [hprod_eq]
      -- In a Dedekind domain, pairwise coprime prime powers have product = inf
      have hcop : Set.Pairwise ((UniqueFactorizationMonoid.normalizedFactors B).toFinset : Set (Ideal (𝓞 F)))
          (fun P Q => IsCoprime (P ^ e P) (Q ^ e Q)) := by
        intro P hP Q hQ hPQ
        have hP' := hprime P (hsub_fac P hP)
        have hQ' := hprime Q (hsub_fac Q hQ)
        have hPm : P.IsMaximal := (Ideal.isPrime_of_prime hP').isMaximal hP'.ne_zero
        have hQm : Q.IsMaximal := (Ideal.isPrime_of_prime hQ').isMaximal hQ'.ne_zero
        exact (Ideal.isCoprime_iff_sup_eq.mpr (hPm.coprime_of_ne hQm hPQ)).pow
      rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (J := fun P => P ^ e P) hcop]
      simp only [Submodule.mem_iInf]
      intro P hP
      exact hy_in_pow P (hsub_fac P hP)
    obtain ⟨A, hA_eq⟩ := hB_dvd_y
    have hA_ne : A ≠ ⊥ := by
      intro h0
      rw [h0, Ideal.mul_bot] at hA_eq
      exact hy_ne (Ideal.span_singleton_eq_bot.mp hA_eq)
    have hA_cop : IsCoprime A 𝔣 := by
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne_top
      obtain ⟨P, hP_max, hle⟩ := Ideal.exists_le_maximal (A ⊔ 𝔣) hne_top
      have hP_le_A : A ≤ P := le_trans le_sup_left hle
      have hP_le_𝔣 : 𝔣 ≤ P := le_trans le_sup_right hle
      have hP_ne : P ≠ ⊥ := fun h0 => h𝔣 (le_bot_iff.mp (h0 ▸ hP_le_𝔣))
      have hP_prime : Prime P := (Ideal.prime_iff_isPrime hP_ne).mpr hP_max.isPrime
      have hP_dvd_𝔣 : P ∣ 𝔣 := Ideal.dvd_iff_le.mpr hP_le_𝔣
      have hP_dvd_A : P ∣ A := Ideal.dvd_iff_le.mpr hP_le_A
      have hP_dvd_B𝔣 : P ∣ B * 𝔣 := dvd_mul_of_dvd_right hP_dvd_𝔣 B
      obtain ⟨Q, hQ_mem, hQ_assoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
        hB𝔣_ne hP_prime.irreducible hP_dvd_B𝔣
      have hP_in_s : P ∈ s := by
        rw [Multiset.mem_toFinset]
        rwa [associated_iff_eq.mp hQ_assoc]
      have hPe_dvd_B : P ^ e P ∣ B := by
        have hd : P ^ e P ∣ (UniqueFactorizationMonoid.normalizedFactors B).prod := by
          dsimp only [e]
          rw [Multiset.pow_count]
          exact Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)
        rwa [Ideal.prod_normalizedFactors_eq_self hB_ne] at hd
      have hPe1_dvd_y : P ^ (e P + 1) ∣ Ideal.span {y} := by
        rw [hA_eq, pow_succ]
        exact mul_dvd_mul hPe_dvd_B hP_dvd_A
      have hy_in_succ : y ∈ P ^ (e P + 1) :=
        (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hPe1_dvd_y)
      exact hy_not_in_succ P hP_in_s hy_in_succ
    have hcl : ClassGroup.mk0 ⟨A, mem_nonZeroDivisors_of_ne_zero hA_ne⟩ = cl := by
      have hinv : ClassGroup.mk0 ⟨A, mem_nonZeroDivisors_of_ne_zero hA_ne⟩ = (ClassGroup.mk0 B0)⁻¹ := by
        rw [ClassGroup.mk0_eq_mk0_inv_iff]
        exact ⟨y, hy_ne, by rw [mul_comm]; exact hA_eq.symm⟩
      rw [hinv, hB0, inv_inv]
    exact ⟨A, hA_ne, hA_cop, hcl⟩
  · -- s is empty, so B * 𝔣 is a unit, hence B = ⊤ and 𝔣 = ⊤
    have hfacs_empty : facs = 0 := Multiset.toFinset_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hs)
    have hB𝔣_top : B * 𝔣 = ⊤ := by
      rw [← Ideal.prod_normalizedFactors_eq_self hB𝔣_ne]
      change facs.prod = ⊤
      rw [hfacs_empty, Multiset.prod_zero, Ideal.one_eq_top]
    exact (hproper (eq_top_iff.mpr (hB𝔣_top.ge.trans Ideal.mul_le_right))).elim

private lemma chi_congr_mod_all {F : Subfield ℂ} [NumberField F]
    {𝔣 : Ideal (𝓞 F)} {χ : Ideal (𝓞 F) → ℂ}
    (hχ_mul : ∀ J₁ J₂ : Ideal (𝓞 F), χ (J₁ * J₂) = χ J₁ * χ J₂)
    (hχ_supp : ∀ J : Ideal (𝓞 F), ¬ IsCoprime J 𝔣 → χ J = 0)
    (hχ_root : ∀ J : Ideal (𝓞 F), IsCoprime J 𝔣 → ∃ r : ℕ, 0 < r ∧ (χ J) ^ r = 1)
    (hχ_ray : ∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ 𝔣 → χ (Ideal.span {α}) = 1)
    (h𝔣_ne_top : 𝔣 ≠ ⊤)
    {α β : 𝓞 F} (hdiff : α - β ∈ 𝔣) :
    χ (Ideal.span {α}) = χ (Ideal.span {β}) := by
  have hcop_iff : IsCoprime (Ideal.span {α}) 𝔣 ↔ IsCoprime (Ideal.span {β}) 𝔣 := by
    constructor <;> intro hcop
    · rw [Ideal.isCoprime_iff_sup_eq, eq_top_iff] at hcop ⊢
      intro x hx
      have h1 : (1 : 𝓞 F) ∈ Ideal.span {α} ⊔ 𝔣 := hcop Submodule.mem_top
      rw [Submodule.mem_sup] at h1
      obtain ⟨u, hu, f, hf, huf⟩ := h1
      rw [Ideal.mem_span_singleton] at hu
      obtain ⟨c, rfl⟩ := hu
      have h1' : (1 : 𝓞 F) ∈ Ideal.span {β} ⊔ 𝔣 := by
        rw [Submodule.mem_sup]
        refine ⟨β * c, Ideal.mem_span_singleton.mpr ⟨c, rfl⟩,
          (α - β) * c + f, 𝔣.add_mem (𝔣.mul_mem_right c hdiff) hf, ?_⟩
        linear_combination huf
      simpa using Submodule.smul_mem (Ideal.span {β} ⊔ 𝔣) x h1'
    · rw [Ideal.isCoprime_iff_sup_eq, eq_top_iff] at hcop ⊢
      intro x hx
      have h1 : (1 : 𝓞 F) ∈ Ideal.span {β} ⊔ 𝔣 := hcop Submodule.mem_top
      rw [Submodule.mem_sup] at h1
      obtain ⟨u, hu, f, hf, huf⟩ := h1
      rw [Ideal.mem_span_singleton] at hu
      obtain ⟨c, rfl⟩ := hu
      have h1' : (1 : 𝓞 F) ∈ Ideal.span {α} ⊔ 𝔣 := by
        rw [Submodule.mem_sup]
        refine ⟨α * c, Ideal.mem_span_singleton.mpr ⟨c, rfl⟩,
          -(α - β) * c + f, 𝔣.add_mem (𝔣.mul_mem_right c (𝔣.neg_mem hdiff)) hf, ?_⟩
        linear_combination huf
      simpa using Submodule.smul_mem (Ideal.span {α} ⊔ 𝔣) x h1'
  by_cases hcop : IsCoprime (Ideal.span {β}) 𝔣
  · have hα : α ≠ 0 := by
      intro h0
      have hca := hcop_iff.mpr hcop
      rw [h0, Ideal.span_singleton_zero, Ideal.isCoprime_iff_sup_eq, bot_sup_eq] at hca
      exact h𝔣_ne_top hca
    have hβ : β ≠ 0 := by
      intro h0
      rw [h0, Ideal.span_singleton_zero, Ideal.isCoprime_iff_sup_eq, bot_sup_eq] at hcop
      exact h𝔣_ne_top hcop
    have h1mem : (1 : 𝓞 F) ∈ Ideal.span {β} ⊔ 𝔣 := by
      rw [Ideal.isCoprime_iff_sup_eq.mp hcop]; exact Submodule.mem_top
    rw [Submodule.mem_sup] at h1mem
    obtain ⟨u, hu, f, hf, huf⟩ := h1mem
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨γ, rfl⟩ := hu
    have hβγ_sub : β * γ - 1 ∈ 𝔣 := by
      have : β * γ - 1 = -f := by linear_combination huf
      rw [this]; exact 𝔣.neg_mem hf
    have hαγ_sub : α * γ - 1 ∈ 𝔣 := by
      have : α * γ - 1 = (α - β) * γ + (β * γ - 1) := by ring
      rw [this]; exact 𝔣.add_mem (𝔣.mul_mem_right γ hdiff) hβγ_sub
    have hγ : γ ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_sub] at hβγ_sub
      exact h𝔣_ne_top (Ideal.eq_top_of_isUnit_mem 𝔣 (by simpa using 𝔣.neg_mem hβγ_sub) isUnit_one)
    have h1 : χ (Ideal.span {α * γ}) = 1 := hχ_ray (α * γ) (mul_ne_zero hα hγ) hαγ_sub
    have h2 : χ (Ideal.span {β * γ}) = 1 := hχ_ray (β * γ) (mul_ne_zero hβ hγ) hβγ_sub
    rw [← Ideal.span_singleton_mul_span_singleton, hχ_mul] at h1 h2
    have hcop_γ : IsCoprime (Ideal.span {γ}) 𝔣 := by
      rw [Ideal.isCoprime_iff_sup_eq, eq_top_iff]
      intro x _
      have h1mem' : (1 : 𝓞 F) ∈ Ideal.span {γ} ⊔ 𝔣 := by
        rw [Submodule.mem_sup]
        exact ⟨β * γ, Ideal.mem_span_singleton.mpr ⟨β, mul_comm β γ⟩, f, hf, huf⟩
      simpa using Submodule.smul_mem (Ideal.span {γ} ⊔ 𝔣) x h1mem'
    obtain ⟨r, hr_pos, hr_eq⟩ := hχ_root (Ideal.span {γ}) hcop_γ
    have hχγ_ne : χ (Ideal.span {γ}) ≠ 0 := by
      intro h0
      rw [h0, zero_pow hr_pos.ne'] at hr_eq
      exact zero_ne_one hr_eq
    exact mul_right_cancel₀ hχγ_ne (h1.trans h2.symm)
  · rw [hχ_supp _ (mt hcop_iff.mp hcop), hχ_supp _ hcop]

lemma cu_norm_congr {F : Subfield ℂ} [NumberField F] {m : ℕ} [NeZero m]
    {x y : 𝓞 F} (h : x - y ∈ Ideal.span {(m : 𝓞 F)}) :
    (Algebra.norm ℤ x : ZMod m) = (Algebra.norm ℤ y : ZMod m) := by
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp h
  have hs : x - y = m • z := hz.trans (nsmul_eq_mul m z).symm
  let B := Module.Free.chooseBasis ℤ (𝓞 F)
  let f := Int.castRingHom (ZMod m)
  change f (Algebra.norm ℤ x) = f (Algebra.norm ℤ y)
  rw [Algebra.norm_eq_matrix_det B, Algebra.norm_eq_matrix_det B,
    RingHom.map_det, RingHom.map_det]
  apply congrArg Matrix.det
  apply sub_eq_zero.mp
  rw [← map_sub, ← map_sub, hs, map_nsmul, map_nsmul]
  ext i j
  rw [Matrix.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Matrix.zero_apply]

lemma cu_norm_coprime {F : Subfield ℂ} [NumberField F] {m : ℕ} [NeZero m]
    {A : Ideal (𝓞 F)} (hA : IsCoprime A (Ideal.span {(m : 𝓞 F)})) :
    Nat.Coprime (Ideal.absNorm A) m := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Ideal.isCoprime_iff_exists.mp hA
  have hx1 : x - 1 ∈ Ideal.span {(m : 𝓞 F)} := by
    rw [show x - 1 = -y by rw [← hxy]; ring]
    exact (Ideal.span {(m : 𝓞 F)}).neg_mem hy
  have hn := cu_norm_congr hx1
  obtain ⟨z, hz⟩ := Ideal.absNorm_dvd_norm_of_mem hx
  rw [map_one, Int.cast_one, hz, Int.cast_mul, Int.cast_natCast] at hn
  exact (ZMod.isUnit_iff_coprime _ _).mp (IsUnit.of_mul_eq_one (z : ZMod m) hn)

lemma cu_norm_map {F : Subfield ℂ} [NumberField F]
    (σ : 𝓞 F ≃+* 𝓞 F) (A : Ideal (𝓞 F)) :
    Ideal.absNorm (A.map σ) = Ideal.absNorm A := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv A (A.map σ) σ rfl).symm.toEquiv

private lemma cu_ambient_eq {R : Type*} [CommRing R] (m : ℕ) [NeZero m]
    (A : Ideal R) (hA : IsCoprime A (Ideal.span {(m : R)}))
    (b : Module.Basis (Fin 2) ℤ A) (x y : A) :
    Ideal.Quotient.mk (Ideal.span {(m : R)}) (x : R) =
        Ideal.Quotient.mk (Ideal.span {(m : R)}) (y : R) ↔
      ((b.repr x 0 : ZMod m), (b.repr x 1 : ZMod m)) =
        ((b.repr y 0 : ZMod m), (b.repr y 1 : ZMod m)) := by
  rw [Ideal.Quotient.eq]
  constructor
  · intro h
    have hxy : (x : R) - (y : R) ∈ Ideal.span {(m : R)} * A := by
      rw [Ideal.mul_eq_inf_of_isCoprime hA.symm]
      exact ⟨h, A.sub_mem x.property y.property⟩
    obtain ⟨z, hz, he⟩ := Ideal.mem_span_singleton_mul.mp hxy
    let w : A := ⟨z, hz⟩
    have hw : x - y = (m : ℤ) • w := by
      apply Subtype.ext
      change (x : R) - (y : R) = (m : ℤ) • z
      rw [zsmul_eq_mul, Int.cast_natCast, he]
    have hc (i : Fin 2) : (b.repr x i : ZMod m) = (b.repr y i : ZMod m) := by
      symm
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mpr
      refine ⟨b.repr w i, ?_⟩
      simpa only [map_sub, Finsupp.sub_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
        using congrArg (fun v : A => b.repr v i) hw
    exact Prod.ext (hc 0) (hc 1)
  · intro h
    have hc (i : Fin 2) : (m : ℤ) ∣ b.repr (x - y) i := by
      rw [map_sub, Finsupp.sub_apply]
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp
      fin_cases i
      · exact congrArg Prod.fst h.symm
      · exact congrArg Prod.snd h.symm
    obtain ⟨u, hu⟩ := hc 0
    obtain ⟨v, hv⟩ := hc 1
    have hw : x - y = (m : ℤ) • (u • b 0 + v • b 1) := by
      have he := b.sum_repr (x - y)
      rw [Fin.sum_univ_two, hu, hv, mul_smul, mul_smul, ← smul_add] at he
      exact he.symm
    change ((x - y : A) : R) ∈ Ideal.span {(m : R)}
    rw [hw, Submodule.coe_smul_of_tower, zsmul_eq_mul, Int.cast_natCast]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

lemma cu_ambient (F : Subfield ℂ) [NumberField F] (m : ℕ) [NeZero m]
    (A : Ideal (𝓞 F)) (hA : IsCoprime A (Ideal.span {(m : 𝓞 F)}))
    (b : Module.Basis (Fin 2) ℤ A) :
    Function.Bijective (fun h : ZMod m × ZMod m =>
      Ideal.Quotient.mk (Ideal.span {(m : 𝓞 F)})
        (((h.1.val : ℤ) • (b 0 : 𝓞 F)) + ((h.2.val : ℤ) • (b 1 : 𝓞 F)))) := by
  let s (h : ZMod m × ZMod m) : A := (h.1.val : ℤ) • b 0 + (h.2.val : ℤ) • b 1
  let e (x : A) : ZMod m × ZMod m := ((b.repr x 0 : ZMod m), (b.repr x 1 : ZMod m))
  have hs (h : ZMod m × ZMod m) : e (s h) = h := by
    rcases h with ⟨i, j⟩
    simp only [e, s, map_add, Finsupp.add_apply, map_smul, Finsupp.smul_apply,
      Module.Basis.repr_self_apply, smul_eq_mul]
    simp [ZMod.natCast_zmod_val]
  change Function.Bijective (fun h : ZMod m × ZMod m =>
    Ideal.Quotient.mk (Ideal.span {(m : 𝓞 F)}) (s h : 𝓞 F))
  constructor
  · intro u v huv
    have h : e (s u) = e (s v) := (cu_ambient_eq m A hA b (s u) (s v)).mp huv
    rwa [hs, hs] at h
  · intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hr : r ∈ A ⊔ Ideal.span {(m : 𝓞 F)} := by
      rw [hA.sup_eq]
      exact Submodule.mem_top
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hr
    let w : A := ⟨x, hx⟩
    refine ⟨e w, ?_⟩
    rw [map_add (Ideal.Quotient.mk (Ideal.span {(m : 𝓞 F)})) x y,
      Ideal.Quotient.eq_zero_iff_mem.mpr hy, add_zero]
    exact (cu_ambient_eq m A hA b (s (e w)) w).mpr (hs (e w))


private lemma cu_lift_residue {R : Type*} [CommRing R] [Ring.HasFiniteQuotients R]
    {𝔣 L : Ideal R} (hL : L ≠ ⊥) {α : R} (hα : IsCoprime (Ideal.span {α}) 𝔣) :
    ∃ β : R, β - α ∈ 𝔣 ∧ IsCoprime (Ideal.span {β}) L := by
  classical
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  have hfin := Ring.HasFiniteQuotients.finite_setOfPred_mem x hx0
  let s := hfin.toFinset.filter (fun P => IsCoprime 𝔣 P)
  have hc : IsCoprime 𝔣 (⨅ P ∈ s, P) :=
    Ideal.isCoprime_biInf (J := fun P => P) (s := s)
      (fun _ hP => (Finset.mem_filter.mp hP).2)
  obtain ⟨u, hu, e, he, hue⟩ := Ideal.isCoprime_iff_exists.mp hc
  let β := α + (1 - α)*u
  have hdiff : β - α ∈ 𝔣 := by
    rw [show β - α = (1 - α)*u by dsimp [β]; ring]
    exact 𝔣.mul_mem_left _ hu
  refine ⟨β, hdiff, ?_⟩
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hn
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hn
  have hβP : β ∈ P := (Ideal.span_singleton_le_iff_mem P).mp (le_trans le_sup_left hle)
  have hLP : L ≤ P := le_trans le_sup_right hle
  by_cases hf : 𝔣 ≤ P
  · have hαP : α ∈ P := by
      have ht := P.sub_mem hβP (hf hdiff)
      rwa [sub_sub_cancel] at ht
    apply hP.ne_top
    apply eq_top_iff.mpr
    rw [← Ideal.isCoprime_iff_sup_eq.mp hα]
    exact sup_le ((Ideal.span_singleton_le_iff_mem P).mpr hαP) hf
  · have hcP : IsCoprime 𝔣 P := by
      apply Ideal.isCoprime_iff_sup_eq.mpr
      exact hP.out.2 _ (lt_of_le_not_ge le_sup_right (fun h => hf (le_trans le_sup_left h)))
    have hPs : P ∈ s :=
      Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr (hLP hx), hcP⟩
    have heP : e ∈ P := by
      simp only [Submodule.mem_iInf] at he
      exact he P hPs
    have h1 : (1 : R) ∈ P := by
      have ht : β + (1 - α)*e = 1 := by
        dsimp [β]
        linear_combination (1 - α) * hue
      rw [← ht]
      exact P.add_mem hβP (P.mul_mem_left _ heP)
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)

lemma cu_witness {F : Subfield ℂ} [NumberField F] (σ : 𝓞 F ≃+* 𝓞 F)
    (𝔣 : Ideal (𝓞 F)) (χ : Ideal (𝓞 F) → ℂ)
    (h𝔣_bot : 𝔣 ≠ ⊥) (hproper : 𝔣 ≠ ⊤) (hσ : 𝔣.map σ = 𝔣)
    (_hχ_top : χ ⊤ = 1) (hχ_bot : χ ⊥ = 0)
    (hχ_mul : ∀ J₁ J₂ : Ideal (𝓞 F), χ (J₁ * J₂) = χ J₁ * χ J₂)
    (hχ_supp : ∀ J : Ideal (𝓞 F), ¬ IsCoprime J 𝔣 → χ J = 0)
    (hχ_root : ∀ J : Ideal (𝓞 F), IsCoprime J 𝔣 → ∃ r : ℕ, 0 < r ∧ (χ J) ^ r = 1)
    (hχ_nsc : ∃ J : Ideal (𝓞 F), χ (J.map σ) ≠ χ J)
    (hχ_ray : ∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ 𝔣 → χ (Ideal.span {α}) = 1)
    (L : Ideal (𝓞 F)) (hL : L ≠ ⊥) (hLf : L ≤ 𝔣) :
    ∃ B : Ideal (𝓞 F), B ≠ ⊥ ∧ IsCoprime B L ∧ χ (B.map σ) ≠ χ B := by
  obtain ⟨J, hJχ⟩ := hχ_nsc
  have hJ : J ≠ ⊥ := by
    intro hz
    apply hJχ
    rw [hz, Ideal.map_bot, hχ_bot]
  have hJf : IsCoprime J 𝔣 := by
    by_contra hbad
    have hbad' : ¬ IsCoprime (J.map σ) 𝔣 := by
      intro hc
      apply hbad
      apply Ideal.isCoprime_iff_sup_eq.mpr
      apply (Ideal.map_eq_top_of_bijective σ σ.bijective).mp
      rw [Ideal.map_sup, hσ, Ideal.isCoprime_iff_sup_eq.mp hc]
    exact hJχ ((hχ_supp _ hbad').trans (hχ_supp _ hbad).symm)
  have hLproper : L ≠ ⊤ := by
    intro ht
    apply hproper
    apply eq_top_iff.mpr
    rw [← ht]
    exact hLf
  obtain ⟨A, hA, hAL, hcl⟩ := exists_coprime_class_rep hL hLproper
    (ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩)⁻¹
  by_cases ha : χ (A.map σ) = χ A
  · have hAf : IsCoprime A 𝔣 := by
      apply Ideal.isCoprime_iff_sup_eq.mpr
      apply eq_top_iff.mpr
      rw [← Ideal.isCoprime_iff_sup_eq.mp hAL]
      exact sup_le_sup le_rfl hLf
    obtain ⟨r, hr, hrχ⟩ := hχ_root A hAf
    have hχA : χ A ≠ 0 := by
      intro hz
      rw [hz, zero_pow hr.ne'] at hrχ
      exact zero_ne_one hrχ
    obtain ⟨α, _, hAJ⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp hcl
    change A * J = Ideal.span {α} at hAJ
    have hα : IsCoprime (Ideal.span {α}) 𝔣 := by
      rw [← hAJ]
      exact hAf.mul_left hJf
    have hχa : χ ((Ideal.span {α}).map σ) ≠ χ (Ideal.span {α}) := by
      rw [← hAJ, Ideal.map_mul, hχ_mul, hχ_mul, ha]
      exact fun h => hJχ (mul_left_cancel₀ hχA h)
    obtain ⟨β, hdiff, hβL⟩ := cu_lift_residue hL hα
    have hβ : Ideal.span {β} ≠ ⊥ := by
      intro hz
      rw [hz, Ideal.isCoprime_iff_sup_eq, bot_sup_eq] at hβL
      exact hLproper hβL
    have hdiff' : σ β - σ α ∈ 𝔣 := by
      rw [← map_sub, ← hσ]
      exact Ideal.mem_map_of_mem σ hdiff
    refine ⟨Ideal.span {β}, hβ, hβL, ?_⟩
    intro heq
    apply hχa
    rw [Ideal.map_span, Set.image_singleton] at heq ⊢
    exact ((chi_congr_mod_all hχ_mul hχ_supp hχ_root hχ_ray hproper hdiff').symm.trans heq).trans
      (chi_congr_mod_all hχ_mul hχ_supp hχ_root hχ_ray hproper hdiff)
  · exact ⟨A, hA, hAL, ha⟩

structure Sheet {F : Subfield ℂ} [NumberField F] (χ : Ideal (𝓞 F) → ℂ)
    {k : ℕ} (A : Fin k → Ideal (𝓞 F)) (m : ℕ) [NeZero m] where
  a : Fin k → ℤ
  b : Fin k → ℤ
  c : Fin k → ℤ
  w : Fin k → ZMod m × ZMod m → ℂ
  basis : ∀ i, Module.Basis (Fin 2) ℤ (A i)
  forms : ∀ i, 0 < a i ∧ b i ^ 2 - 4*a i*c i = discr F ∧ b i ^ 2 - 4*a i*c i < 0
  norm : ∀ i (u v : ℤ), (Ideal.absNorm (A i) : ℤ) * (a i * u^2 + b i * u * v + c i * v^2) =
    Algebra.norm ℤ (u • (basis i 0 : 𝓞 F) + v • (basis i 1 : 𝓞 F))
  weights : ∀ i (h : ZMod m × ZMod m), w i h =
    (Nat.card (𝓞 F)ˣ : ℂ)⁻¹ * (χ (A i))⁻¹ *
      χ (Ideal.span {((h.1.val : ℤ) • (basis i 0 : 𝓞 F) + (h.2.val : ℤ) • (basis i 1 : 𝓞 F))})
  coeff : ∀ n : ℕ, (∑' J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n}, χ J.1) =
    ∑ i : Fin k, ∑ h : ZMod m × ZMod m,
      w i h * (Nat.card {v : ℤ × ℤ // (v.1 : ZMod m) = h.1 ∧ (v.2 : ZMod m) = h.2 ∧
        a i * v.1 ^ 2 + b i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} : ℂ)

set_option maxHeartbeats 4000000 in
private lemma make_sheet {F : Subfield ℂ} [NumberField F] {𝔣 : Ideal (𝓞 F)}
    {χ : Ideal (𝓞 F) → ℂ} (hrank : Module.finrank ℚ F = 2)
    (himag : ∃ x : F, starRingEnd ℂ (x : ℂ) ≠ (x : ℂ))
    (hfproper : 𝔣 ≠ ⊤) (hχ_bot : χ ⊥ = 0)
    (hχ_mul : ∀ J₁ J₂ : Ideal (𝓞 F), χ (J₁ * J₂) = χ J₁ * χ J₂)
    (hχ_supp : ∀ J : Ideal (𝓞 F), ¬ IsCoprime J 𝔣 → χ J = 0)
    (hχ_root : ∀ J : Ideal (𝓞 F), IsCoprime J 𝔣 → ∃ r : ℕ, 0 < r ∧ (χ J) ^ r = 1)
    (hχ_ray : ∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ 𝔣 → χ (Ideal.span {α}) = 1)
    {m : ℕ} [NeZero m] (hfm : (m : 𝓞 F) ∈ 𝔣)
    {k : ℕ} (e_cl : ClassGroup (𝓞 F) ≃ Fin k) (A : Fin k → Ideal (𝓞 F))
    (hA_ne : ∀ i, A i ≠ ⊥) (hA_cop : ∀ i, IsCoprime (A i) 𝔣)
    (hA_cl : ∀ i, ClassGroup.mk0 ⟨A i, mem_nonZeroDivisors_of_ne_zero (hA_ne i)⟩ = e_cl.symm i) :
    Nonempty (Sheet χ A m) := by

  obtain ⟨b, s, t, hb0, hω2, hdiscr, hD_neg, hnorm⟩ :=
    RayClassDecomp.exists_imag_quad_basis F hrank himag
  haveI : Finite (𝓞 F)ˣ :=
    RayClassDecomp.finite_units_of_imag_quad (hdiscr ▸ hD_neg) hnorm
  haveI : Fintype (𝓞 F)ˣ := Fintype.ofFinite (𝓞 F)ˣ
  set wF : ℕ := Fintype.card (𝓞 F)ˣ
  have hwF_pos : 0 < wF := Fintype.card_pos
  have hwF_ne : (wF : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hwF_pos.ne'
  have hchiA_ne : ∀ i : Fin k, χ (A i) ≠ 0 := by
    intro i
    obtain ⟨r, hr_pos, hr_eq⟩ := hχ_root (A i) (hA_cop i)
    intro h0
    rw [h0, zero_pow hr_pos.ne'] at hr_eq
    exact zero_ne_one hr_eq
  -- Choose a basis of each integral ideal over the integers.
  have hbasisA : ∀ i : Fin k, ∃ bA : Module.Basis (Fin 2) ℤ (A i), True := fun i => by
    obtain ⟨_, _, bA, _⟩ := Ideal.exists_smith_normal_form b (A i) (hA_ne i)
    exact ⟨bA, trivial⟩
  choose bA hbA using hbasisA
  let e0 : Fin k → 𝓞 F := fun i => (bA i 0 : 𝓞 F)
  let e1 : Fin k → 𝓞 F := fun i => (bA i 1 : 𝓞 F)
  let NA : Fin k → ℕ := fun i => Ideal.absNorm (A i)
  have hNA_pos : ∀ i : Fin k, 0 < NA i := fun i =>
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (hA_ne i))
  have hnorm_formula : ∀ (x : 𝓞 F),
      Algebra.norm ℤ x = (b.repr x 0) ^ 2 + s * (b.repr x 0) * (b.repr x 1) - t * (b.repr x 1) ^ 2 := by
    intro x
    have hx : x = (b.repr x 0) • b 0 + (b.repr x 1) • b 1 := by
      have := (b.sum_repr x).symm; rwa [Fin.sum_univ_two] at this
    conv_lhs => rw [hx]
    exact hnorm _ _
  have hnorm_pos : ∀ x : 𝓞 F, x ≠ 0 → 0 < Algebra.norm ℤ x := by
    intro x hx
    rw [hnorm_formula x]
    set u := b.repr x 0
    set v := b.repr x 1
    have hid : 4 * (u ^ 2 + s * u * v - t * v ^ 2) =
        (2 * u + s * v) ^ 2 + (-(s ^ 2 + 4 * t)) * v ^ 2 := by ring
    have hD_neg' : s ^ 2 + 4 * t < 0 := hdiscr ▸ hD_neg
    have hnn : 0 ≤ u ^ 2 + s * u * v - t * v ^ 2 := by
      have hm := mul_nonneg (neg_nonneg.mpr hD_neg'.le) (sq_nonneg v)
      linarith only [hid, hm, sq_nonneg (2 * u + s * v)]
    refine lt_of_le_of_ne hnn ?_
    change 0 ≠ (b.repr x 0)^2 + s * (b.repr x 0) * (b.repr x 1) - t * (b.repr x 1)^2
    rw [← hnorm_formula x]
    exact Ne.symm (Algebra.norm_ne_zero_iff.mpr hx)
  let a : Fin k → ℤ := fun i => Algebra.norm ℤ (e0 i) / (NA i : ℤ)
  let c : Fin k → ℤ := fun i => Algebra.norm ℤ (e1 i) / (NA i : ℤ)
  let bc : Fin k → ℤ := fun i =>
    (Algebra.norm ℤ (e0 i + e1 i) - Algebra.norm ℤ (e0 i) - Algebra.norm ℤ (e1 i)) / (NA i : ℤ)
  have hNA_dvd_e0 : ∀ i, (NA i : ℤ) ∣ Algebra.norm ℤ (e0 i) :=
    fun i => Ideal.absNorm_dvd_norm_of_mem (bA i 0).2
  have hNA_dvd_e1 : ∀ i, (NA i : ℤ) ∣ Algebra.norm ℤ (e1 i) :=
    fun i => Ideal.absNorm_dvd_norm_of_mem (bA i 1).2
  have hNA_dvd_e01 : ∀ i, (NA i : ℤ) ∣ Algebra.norm ℤ (e0 i + e1 i) :=
    fun i => Ideal.absNorm_dvd_norm_of_mem ((A i).add_mem (bA i 0).2 (bA i 1).2)
  have hQ_eq : ∀ (i : Fin k) (u v : ℤ),
      (NA i : ℤ) * (a i * u ^ 2 + bc i * u * v + c i * v ^ 2) =
        Algebra.norm ℤ (u • e0 i + v • e1 i) := by
    intro i u v
    have ha_mul : (NA i : ℤ) * a i = Algebra.norm ℤ (e0 i) := Int.mul_ediv_cancel' (hNA_dvd_e0 i)
    have hc_mul : (NA i : ℤ) * c i = Algebra.norm ℤ (e1 i) := Int.mul_ediv_cancel' (hNA_dvd_e1 i)
    have hbc_mul : (NA i : ℤ) * bc i =
        Algebra.norm ℤ (e0 i + e1 i) - Algebra.norm ℤ (e0 i) - Algebra.norm ℤ (e1 i) :=
      Int.mul_ediv_cancel' (dvd_sub (dvd_sub (hNA_dvd_e01 i) (hNA_dvd_e0 i)) (hNA_dvd_e1 i))
    have hlin : (NA i : ℤ) * (a i * u ^ 2 + bc i * u * v + c i * v ^ 2) =
        ((NA i : ℤ) * a i) * u ^ 2 + ((NA i : ℤ) * bc i) * u * v + ((NA i : ℤ) * c i) * v ^ 2 := by
      ring
    rw [hlin, ha_mul, hbc_mul, hc_mul, hnorm_formula (u • e0 i + v • e1 i),
      hnorm_formula (e0 i + e1 i), hnorm_formula (e0 i), hnorm_formula (e1 i)]
    simp only [map_add, map_zsmul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hforms : ∀ i : Fin k, 0 < a i ∧ bc i ^ 2 - 4 * a i * c i = discr F ∧
      bc i ^ 2 - 4 * a i * c i < 0 := by
    intro i
    have ha_mul : (NA i : ℤ) * a i = Algebra.norm ℤ (e0 i) := Int.mul_ediv_cancel' (hNA_dvd_e0 i)
    have hc_mul : (NA i : ℤ) * c i = Algebra.norm ℤ (e1 i) := Int.mul_ediv_cancel' (hNA_dvd_e1 i)
    have hbc_mul : (NA i : ℤ) * bc i =
        Algebra.norm ℤ (e0 i + e1 i) - Algebra.norm ℤ (e0 i) - Algebra.norm ℤ (e1 i) :=
      Int.mul_ediv_cancel' (dvd_sub (dvd_sub (hNA_dvd_e01 i) (hNA_dvd_e0 i)) (hNA_dvd_e1 i))
    have he0_ne : e0 i ≠ 0 := by
      intro h0
      have : bA i 0 = 0 := Subtype.ext h0
      exact (bA i).ne_zero 0 this
    have ha_pos : 0 < a i := by
      have hne0 := hnorm_pos (e0 i) he0_ne
      have hNA_int : (0 : ℤ) < (NA i : ℤ) := Nat.cast_pos.mpr (hNA_pos i)
      exact pos_of_mul_pos_right (ha_mul.symm ▸ hne0) hNA_int.le
    have hdet_abs : (b.det ((↑) ∘ bA i)).natAbs = NA i :=
      Ideal.natAbs_det_basis_change b (A i) (bA i)
    have hdet_sq : (b.det ((↑) ∘ bA i)) ^ 2 = (NA i : ℤ) ^ 2 := by
      rw [← Int.natAbs_sq, hdet_abs]
    have hdet_expl : b.det ((↑) ∘ bA i) =
        b.repr (e0 i) 0 * b.repr (e1 i) 1 - b.repr (e1 i) 0 * b.repr (e0 i) 1 := by
      rw [Module.Basis.det_apply, Matrix.det_fin_two]
      simp [Module.Basis.toMatrix_apply, e0, e1]
    have hdisc_mul : (NA i : ℤ) ^ 2 * (bc i ^ 2 - 4 * a i * c i) =
        (b.det ((↑) ∘ bA i)) ^ 2 * (s ^ 2 + 4 * t) := by
      have h1 : (NA i : ℤ) ^ 2 * (bc i ^ 2 - 4 * a i * c i) =
          ((NA i : ℤ) * bc i) ^ 2 - 4 * ((NA i : ℤ) * a i) * ((NA i : ℤ) * c i) := by ring
      rw [h1, hbc_mul, ha_mul, hc_mul, hdet_expl,
        hnorm_formula (e0 i + e1 i), hnorm_formula (e0 i), hnorm_formula (e1 i)]
      simp only [map_add, Finsupp.coe_add, Pi.add_apply]
      ring
    rw [hdet_sq, ← hdiscr] at hdisc_mul
    have hNA2_ne : (NA i : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (hNA_pos i).ne')
    have hdisc_eq : bc i ^ 2 - 4 * a i * c i = discr F := mul_left_cancel₀ hNA2_ne hdisc_mul
    exact ⟨ha_pos, hdisc_eq, hdisc_eq.symm ▸ hD_neg⟩
  -- Define weights w i h
  let w : Fin k → ZMod m × ZMod m → ℂ := fun i h =>
    (wF : ℂ)⁻¹ * (χ (A i))⁻¹ *
      χ (Ideal.span {((h.1.val : ℤ) • e0 i + (h.2.val : ℤ) • e1 i)})
  have hw_eval : ∀ (i : Fin k) (u v : ℤ),
      w i ((u : ZMod m), (v : ZMod m)) =
        (wF : ℂ)⁻¹ * (χ (A i))⁻¹ * χ (Ideal.span {u • e0 i + v • e1 i}) := by
    intro i u v
    dsimp only [w]
    congr 1
    have hdiff : (((u : ZMod m).val : ℤ) • e0 i + ((v : ZMod m).val : ℤ) • e1 i) -
        (u • e0 i + v • e1 i) ∈ 𝔣 := by
      have hdu : (m : ℤ) ∣ (((u : ZMod m).val : ℤ) - u) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simp
      have hdv : (m : ℤ) ∣ (((v : ZMod m).val : ℤ) - v) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simp
      obtain ⟨qu, hqu⟩ := hdu
      obtain ⟨qv, hqv⟩ := hdv
      have hrew : (((u : ZMod m).val : ℤ) • e0 i + ((v : ZMod m).val : ℤ) • e1 i) -
          (u • e0 i + v • e1 i) =
          (m : 𝓞 F) * (qu • e0 i + qv • e1 i) := by
        have h1 : (((u : ZMod m).val : ℤ) • e0 i + ((v : ZMod m).val : ℤ) • e1 i) -
            (u • e0 i + v • e1 i) =
            ((((u : ZMod m).val : ℤ) - u) • e0 i) + ((((v : ZMod m).val : ℤ) - v) • e1 i) := by
          rw [sub_smul, sub_smul]; abel
        rw [h1, hqu, hqv, mul_smul, mul_smul, ← smul_add]
        simp [zsmul_eq_mul, mul_add]
      rw [hrew]
      exact 𝔣.mul_mem_right _ hfm
    exact RayClassDecomp.chi_congr_mod_all hχ_mul hχ_supp hχ_root hχ_ray
      hfproper hdiff
  -- Now prove the exact coefficient identity for all n : ℕ
  have hcoeff : ∀ n : ℕ,
      (∑' J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n}, χ J.1) =
        ∑ i : Fin k, ∑ h : ZMod m × ZMod m,
          w i h * (Nat.card {v : ℤ × ℤ //
            (v.1 : ZMod m) = h.1 ∧ (v.2 : ZMod m) = h.2 ∧
            a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} : ℂ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · -- Case n = 0
      have hlhs : (∑' J : {J : Ideal (𝓞 F) // Ideal.absNorm J = 0}, χ J.1) = 0 := by
        letI : Unique {J : Ideal (𝓞 F) // Ideal.absNorm J = 0} :=
          { default := ⟨⊥, Ideal.absNorm_bot⟩
            uniq := fun ⟨J, hJ⟩ => Subtype.ext (Ideal.absNorm_eq_zero_iff.mp hJ) }
        rw [tsum_fintype, Fintype.sum_unique]
        exact hχ_bot
      rw [hlhs]
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun h _ => ?_
      by_cases hv : ∃ v : ℤ × ℤ, (v.1 : ZMod m) = h.1 ∧ (v.2 : ZMod m) = h.2 ∧
          a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (0 : ℤ)
      · obtain ⟨v, hv1, hv2, hvQ⟩ := hv
        have hnorm0 := hQ_eq i v.1 v.2
        rw [hvQ, mul_zero, eq_comm, Algebra.norm_eq_zero_iff] at hnorm0
        have hw : w i h = 0 := by
          have hh : ((v.1 : ZMod m), (v.2 : ZMod m)) = h := Prod.ext hv1 hv2
          rw [← hh, hw_eval, hnorm0, Ideal.span_singleton_zero, hχ_bot, mul_zero]
        rw [hw, zero_mul]
      · haveI : IsEmpty {v : ℤ × ℤ //
              (v.1 : ZMod m) = h.1 ∧ (v.2 : ZMod m) = h.2 ∧
              a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (0 : ℤ)} :=
          ⟨fun v => hv ⟨v.1, v.2⟩⟩
        simp [Nat.card_of_isEmpty]
    · -- Case n ≥ 1
      haveI : Finite {J : Ideal (𝓞 F) // Ideal.absNorm J = n} :=
        Ideal.finite_setOfPred_absNorm_eq n
      -- Partition the ideals by the inverse of their ideal class.
      haveI : Fintype {J : Ideal (𝓞 F) // Ideal.absNorm J = n} := Fintype.ofFinite _
      rw [tsum_fintype]
      let clsOf : {J : Ideal (𝓞 F) // Ideal.absNorm J = n} → Fin k := fun J =>
        e_cl (ClassGroup.mk0 ⟨J.1, mem_nonZeroDivisors_of_ne_zero (fun h0 => by
          have := J.2; change J.1 = ⊥ at h0; rw [h0, Ideal.absNorm_bot] at this; omega)⟩)⁻¹
      rw [← Finset.sum_fiberwise Finset.univ clsOf (fun J => χ J.1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      -- The units act freely and transitively on the generators of each principal ideal.
      let Ji := Finset.univ.filter (fun J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n} => clsOf J = i)
      -- For each J ∈ Ji, choose a generator α_J with J * A i = span {α_J}
      have hgen : ∀ J : {J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n} // J ∈ Ji},
          ∃ α : 𝓞 F, α ≠ 0 ∧ J.1.1 * A i = Ideal.span {α} := by
        intro ⟨⟨J, hJn⟩, hJmem⟩
        have hJ_ne : J ≠ ⊥ := fun h0 => by rw [h0, Ideal.absNorm_bot] at hJn; omega
        have hci : clsOf ⟨J, hJn⟩ = i := (Finset.mem_filter.mp hJmem).2
        have hcl_eq : ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_of_ne_zero hJ_ne⟩ =
            (ClassGroup.mk0 ⟨A i, mem_nonZeroDivisors_of_ne_zero (hA_ne i)⟩)⁻¹ := by
          rw [hA_cl i, ← hci]
          dsimp only [clsOf]
          rw [e_cl.symm_apply_apply, inv_inv]
        exact ClassGroup.mk0_eq_mk0_inv_iff.mp hcl_eq
      choose αJ hαJ_ne hαJ_eq using hgen
      let αOf (v : ℤ × ℤ) : 𝓞 F := v.1 • e0 i + v.2 • e1 i
      let toS : ({J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n} // J ∈ Ji} × (𝓞 F)ˣ) →
          {v : ℤ × ℤ // a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} := fun p =>
        let α : 𝓞 F := (p.2 : 𝓞 F) * αJ p.1
        have hmem : α ∈ A i := by
          have hle : Ideal.span {αJ p.1} ≤ A i := (hαJ_eq p.1).ge.trans Ideal.mul_le_right
          exact (A i).mul_mem_left (p.2 : 𝓞 F) ((Ideal.span_singleton_le_iff_mem _).mp hle)
        let αSub : A i := ⟨α, hmem⟩
        let v : ℤ × ℤ := ((bA i).repr αSub 0, (bA i).repr αSub 1)
        ⟨v, by
          have hrepr : αOf v = α := by
            have hsum := ((bA i).sum_repr αSub).symm
            rw [Fin.sum_univ_two] at hsum
            simpa [αOf, v, e0, e1, αSub] using (congrArg Subtype.val hsum).symm
          have hspan : Ideal.span {α} = p.1.1.1 * A i := by
            rw [hαJ_eq p.1]
            exact Ideal.span_singleton_mul_left_unit p.2.isUnit (αJ p.1)
          have hnorm_α : Algebra.norm ℤ α = (n : ℤ) * (NA i : ℤ) := by
            have h1 : Ideal.absNorm (Ideal.span {α}) = n * NA i := by
              rw [hspan, map_mul, p.1.1.2]
            rw [Ideal.absNorm_span_singleton] at h1
            have hα_ne : α ≠ 0 := mul_ne_zero p.2.ne_zero (hαJ_ne p.1)
            have h2 : ((Algebra.norm ℤ α).natAbs : ℤ) = (n : ℤ) * (NA i : ℤ) := by
              exact_mod_cast h1
            rwa [Int.natAbs_of_nonneg (hnorm_pos α hα_ne).le] at h2
          have hQ := hQ_eq i v.1 v.2
          change _ = Algebra.norm ℤ (αOf v) at hQ
          rw [hrepr, hnorm_α] at hQ
          rw [mul_comm (n : ℤ)] at hQ
          exact mul_left_cancel₀ (show (NA i : ℤ) ≠ 0 by exact_mod_cast (hNA_pos i).ne') hQ⟩
      have htoS_α : ∀ p, αOf (toS p).1 = (p.2 : 𝓞 F) * αJ p.1 := by
        intro p
        dsimp only [toS]
        have hmem : (p.2 : 𝓞 F) * αJ p.1 ∈ A i :=
          (A i).mul_mem_left _ ((Ideal.span_singleton_le_iff_mem _).mp ((hαJ_eq p.1).ge.trans Ideal.mul_le_right))
        have hsum := ((bA i).sum_repr ⟨(p.2 : 𝓞 F) * αJ p.1, hmem⟩).symm
        rw [Fin.sum_univ_two] at hsum
        simpa [αOf, e0, e1] using (congrArg Subtype.val hsum).symm
      have hbij : Function.Bijective toS := by
        constructor
        · intro p₁ p₂ heq
          have hα : (p₁.2 : 𝓞 F) * αJ p₁.1 = (p₂.2 : 𝓞 F) * αJ p₂.1 := by
            rw [← htoS_α p₁, ← htoS_α p₂, heq]
          have hspan1 : Ideal.span {(p₁.2 : 𝓞 F) * αJ p₁.1} = p₁.1.1.1 * A i := by
            rw [hαJ_eq p₁.1]; exact Ideal.span_singleton_mul_left_unit p₁.2.isUnit _
          have hspan2 : Ideal.span {(p₂.2 : 𝓞 F) * αJ p₂.1} = p₂.1.1.1 * A i := by
            rw [hαJ_eq p₂.1]; exact Ideal.span_singleton_mul_left_unit p₂.2.isUnit _
          have hJeq_val : p₁.1.1.1 = p₂.1.1.1 :=
            mul_right_cancel₀ (hA_ne i) (by rw [← hspan1, ← hspan2, hα])
          have hJeq : p₁.1 = p₂.1 := Subtype.ext (Subtype.ext hJeq_val)
          rcases p₁ with ⟨J₁, u₁⟩
          rcases p₂ with ⟨J₂, u₂⟩
          dsimp only at hJeq hα
          subst J₂
          have hu : (u₁ : 𝓞 F) = (u₂ : 𝓞 F) := mul_right_cancel₀ (hαJ_ne J₁) hα
          exact Prod.ext rfl (Units.ext hu)
        · intro x
          set α : 𝓞 F := αOf x.1
          have hα_ne : α ≠ 0 := by
            intro h0
            have hQ := hQ_eq i x.1.1 x.1.2
            change (NA i : ℤ) * (a i * x.1.1 ^ 2 + bc i * x.1.1 * x.1.2 + c i * x.1.2 ^ 2) =
              Algebra.norm ℤ α at hQ
            rw [x.2, h0, Algebra.norm_zero] at hQ
            have hNA_int : (0 : ℤ) < (NA i : ℤ) := Nat.cast_pos.mpr (hNA_pos i)
            have hn_int : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn_pos
            exact (mul_pos hNA_int hn_int).ne' hQ
          have hmem : α ∈ A i :=
            (x.1.1 • bA i 0 + x.1.2 • bA i 1 : A i).property
          have hdvd : A i ∣ Ideal.span {α} :=
            Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
          obtain ⟨J, hJ_mul'⟩ := hdvd
          have hJ_mul : J * A i = Ideal.span {α} := by rw [mul_comm]; exact hJ_mul'.symm
          have hJ_norm : Ideal.absNorm J = n := by
            have h1 : Ideal.absNorm J * NA i = Ideal.absNorm (Ideal.span {α}) := by
              change Ideal.absNorm J * Ideal.absNorm (A i) = _
              rw [← map_mul, hJ_mul]
            rw [Ideal.absNorm_span_singleton] at h1
            have hQ := hQ_eq i x.1.1 x.1.2
            change (NA i : ℤ) * (a i * x.1.1 ^ 2 + bc i * x.1.1 * x.1.2 + c i * x.1.2 ^ 2) =
              Algebra.norm ℤ α at hQ
            rw [x.2] at hQ
            have h2 : (Algebra.norm ℤ α).natAbs = n * NA i := by
              rw [← hQ, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, mul_comm]
            rw [h2] at h1
            exact Nat.eq_of_mul_eq_mul_right (hNA_pos i) h1
          have hJ_ne : J ≠ ⊥ := fun h0 => by rw [h0, Ideal.absNorm_bot] at hJ_norm; omega
          have hJ_in : (⟨J, hJ_norm⟩ : {J : Ideal (𝓞 F) // Ideal.absNorm J = n}) ∈ Ji := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            dsimp only [clsOf]
            have hcl_eq : ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_of_ne_zero hJ_ne⟩ =
                (ClassGroup.mk0 ⟨A i, mem_nonZeroDivisors_of_ne_zero (hA_ne i)⟩)⁻¹ :=
              ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨α, hα_ne, hJ_mul⟩
            rw [hcl_eq, inv_inv, hA_cl i, e_cl.apply_symm_apply]
          let Jsub : {J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n} // J ∈ Ji} :=
            ⟨⟨J, hJ_norm⟩, hJ_in⟩
          have hassoc : Associated (αJ Jsub) α :=
            Ideal.span_singleton_eq_span_singleton.mp ((hαJ_eq Jsub).symm.trans hJ_mul)
          obtain ⟨u, hu⟩ := hassoc
          refine ⟨(Jsub, u), ?_⟩
          apply Subtype.ext
          have hα_eq : αOf (toS (Jsub, u)).1 = αOf x.1 := by
            rw [htoS_α, mul_comm, hu]
          have hsub_eq : (toS (Jsub, u)).1.1 • bA i 0 + (toS (Jsub, u)).1.2 • bA i 1 =
              x.1.1 • bA i 0 + x.1.2 • bA i 1 :=
            Subtype.ext (by simpa [αOf, e0, e1] using hα_eq)
          have hlin := Fintype.linearIndependent_iff.mp (bA i).linearIndependent
            ![(toS (Jsub, u)).1.1 - x.1.1, (toS (Jsub, u)).1.2 - x.1.2] (by
              simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                sub_smul]
              rw [← add_sub_add_comm, hsub_eq, sub_self])
          ext
          · exact sub_eq_zero.mp (hlin 0)
          · exact sub_eq_zero.mp (hlin 1)
      haveI : Finite {v : ℤ × ℤ // a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} :=
        Finite.of_surjective toS hbij.surjective
      letI : Fintype {v : ℤ × ℤ // a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} :=
        Fintype.ofFinite _
      -- Rewrite RHS inner sum over h as sum over S_i
      have hrhs_i :
          (∑ h : ZMod m × ZMod m,
            w i h * (Nat.card {v : ℤ × ℤ //
              (v.1 : ZMod m) = h.1 ∧ (v.2 : ZMod m) = h.2 ∧
              a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} : ℂ)) =
          ∑ x : {v : ℤ × ℤ // a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)},
            w i ((x.1.1 : ZMod m), (x.1.2 : ZMod m)) := by
        have hcard_eq : ∀ h : ZMod m × ZMod m,
            Nat.card {v : ℤ × ℤ //
              (v.1 : ZMod m) = h.1 ∧ (v.2 : ZMod m) = h.2 ∧
              a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} =
            (Finset.univ.filter (fun x : {v : ℤ × ℤ // a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} =>
              ((x.1.1 : ZMod m), (x.1.2 : ZMod m)) = h)).card := by
          intro h
          let e_fib : {v : ℤ × ℤ //
              (v.1 : ZMod m) = h.1 ∧ (v.2 : ZMod m) = h.2 ∧
              a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} ≃
              {x : {v : ℤ × ℤ // a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} //
                x ∈ Finset.univ.filter (fun x => ((x.1.1 : ZMod m), (x.1.2 : ZMod m)) = h)} :=
            { toFun := fun v => ⟨⟨v.1, v.2.2.2⟩, by simp [Prod.ext_iff, v.2.1, v.2.2.1]⟩
              invFun := fun x => ⟨x.1.1, by
                have hx := (Finset.mem_filter.mp x.2).2
                exact ⟨congrArg Prod.fst hx, congrArg Prod.snd hx, x.1.2⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [Nat.card_congr e_fib, Nat.card_eq_fintype_card]
          exact Fintype.card_coe _
        simp_rw [hcard_eq]
        rw [← Finset.sum_fiberwise_of_maps_to' (s := Finset.univ)
          (g := fun x : {v : ℤ × ℤ // a i * v.1 ^ 2 + bc i * v.1 * v.2 + c i * v.2 ^ 2 = (n : ℤ)} =>
            ((x.1.1 : ZMod m), (x.1.2 : ZMod m))) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _) (w i)]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hrhs_i]
      let e_orb := Equiv.ofBijective toS hbij
      rw [← Equiv.sum_comp e_orb (fun x => w i ((x.1.1 : ZMod m), (x.1.2 : ZMod m)))]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ (Jsub : {J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n} // J ∈ Ji})
          (u : (𝓞 F)ˣ),
          w i (((toS (Jsub, u)).1.1 : ZMod m), ((toS (Jsub, u)).1.2 : ZMod m)) =
            (wF : ℂ)⁻¹ * χ Jsub.1.1 := by
        intro Jsub u
        rw [hw_eval i]
        change (wF : ℂ)⁻¹ * (χ (A i))⁻¹ * χ (Ideal.span {αOf (toS (Jsub, u)).1}) = _
        rw [htoS_α]
        have hspan : Ideal.span {(u : 𝓞 F) * αJ Jsub} = Jsub.1.1 * A i := by
          rw [hαJ_eq Jsub]; exact Ideal.span_singleton_mul_left_unit u.isUnit _
        rw [hspan, hχ_mul, mul_comm (χ Jsub.1.1) (χ (A i)), mul_assoc,
          ← mul_assoc (χ (A i))⁻¹, inv_mul_cancel₀ (hchiA_ne i), one_mul]
      have heq : ∀ Jsub : {J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n} // J ∈ Ji},
          (∑ u : (𝓞 F)ˣ, w i (((e_orb (Jsub, u)).1.1 : ZMod m),
            ((e_orb (Jsub, u)).1.2 : ZMod m))) = χ Jsub.1.1 := by
        intro Jsub
        trans ∑ _ : (𝓞 F)ˣ, (wF : ℂ)⁻¹ * χ Jsub.1.1
        · refine Finset.sum_congr rfl fun u _ => hterm Jsub u
        · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
          change (wF : ℂ) * _ * _ = _
          rw [mul_inv_cancel₀ hwF_ne, one_mul]
      simp_rw [heq]
      symm
      exact Finset.sum_attach Ji (fun J => χ J.1)

  refine ⟨⟨a, bc, c, w, bA, hforms, hQ_eq, ?_, hcoeff⟩⟩
  intro i h
  rw [Nat.card_eq_fintype_card]

open BinaryTheta UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm
open Topology Filter

namespace Sheet
variable {F : Subfield ℂ} [NumberField F] {χ : Ideal (𝓞 F) → ℂ}
  {k m : ℕ} [NeZero m] {A A' : Fin k → Ideal (𝓞 F)}

def point (S : Sheet χ A m) (i : Fin k) (h : ZMod m × ZMod m) : 𝓞 F :=
  (h.1.val : ℤ) • (S.basis i 0 : 𝓞 F) + (h.2.val : ℤ) • (S.basis i 1 : 𝓞 F)

def value (S : Sheet χ A m) (i : Fin k) (h : ZMod m × ZMod m) : ℤ :=
  Q (S.a i) (S.b i) (S.c i) (res h)

lemma norm_value (S : Sheet χ A m) (i : Fin k) (h : ZMod m × ZMod m) :
    (Ideal.absNorm (A i) : ℤ) * S.value i h = Algebra.norm ℤ (S.point i h) :=
  S.norm i _ _

def constant (S : Sheet χ A m) (s : ℤ) (n : ℕ) : ℂ :=
  ∑ i : Fin k, ∑ h : ZMod m × ZMod m,
    S.w i h * (cuspfactor m n (discr F) * cuspphase s n (S.value i h))

private lemma compare {𝔣 : Ideal (𝓞 F)}
    (hfproper : 𝔣 ≠ ⊤)
    (hχ_mul : ∀ J₁ J₂ : Ideal (𝓞 F), χ (J₁ * J₂) = χ J₁ * χ J₂)
    (hχ_supp : ∀ J : Ideal (𝓞 F), ¬ IsCoprime J 𝔣 → χ J = 0)
    (hχ_root : ∀ J : Ideal (𝓞 F), IsCoprime J 𝔣 → ∃ r : ℕ, 0 < r ∧ (χ J) ^ r = 1)
    (hχ_ray : ∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ 𝔣 → χ (Ideal.span {α}) = 1)
    (S : Sheet χ A m) (T : Sheet χ A' m)
    (hL : Ideal.span {(m : 𝓞 F)} ≤ 𝔣)
    (hA : ∀ i, IsCoprime (A i) (Ideal.span {(m : 𝓞 F)}))
    (hA' : ∀ i, IsCoprime (A' i) (Ideal.span {(m : 𝓞 F)}))
    (hnorm : ∀ i, Ideal.absNorm (A i) = Ideal.absNorm (A' i))
    (x y : ℂ) (hscale : ∀ i, x * (χ (A i))⁻¹ = y * (χ (A' i))⁻¹)
    (s : ℤ) (n : ℕ) [NeZero n] (hmn : n ∣ m) :
    x * S.constant s n = y * T.constant s n := by
  rw [constant, constant, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  let L := Ideal.span {(m : 𝓞 F)}
  let eS : ZMod m × ZMod m ≃ (𝓞 F ⧸ L) :=
    Equiv.ofBijective (fun h => Ideal.Quotient.mk L (S.point i h))
      (cu_ambient F m (A i) (hA i) (S.basis i))
  let eT : ZMod m × ZMod m ≃ (𝓞 F ⧸ L) :=
    Equiv.ofBijective (fun h => Ideal.Quotient.mk L (T.point i h))
      (cu_ambient F m (A' i) (hA' i) (T.basis i))
  refine Fintype.sum_equiv (eS.trans eT.symm) _ _ fun h => ?_
  let g := eT.symm (eS h)
  have he : S.point i h - T.point i g ∈ L :=
    Ideal.Quotient.eq.mp (eT.apply_symm_apply (eS h)).symm
  have hw : χ (Ideal.span {S.point i h}) = χ (Ideal.span {T.point i g}) :=
    chi_congr_mod_all hχ_mul hχ_supp hχ_root hχ_ray hfproper (hL he)
  have hq : (S.value i h : ZMod m) = (T.value i g : ZMod m) := by
    have hz := cu_norm_congr he
    rw [← S.norm_value, ← T.norm_value, ← hnorm i, Int.cast_mul, Int.cast_mul,
        Int.cast_natCast] at hz
    exact ((ZMod.isUnit_iff_coprime _ _).mpr (cu_norm_coprime (hA i))).mul_left_cancel hz
  have hwt : x * S.w i h = y * T.w i g := by
    rw [S.weights, T.weights]
    change x * (_ * _ * χ (Ideal.span {S.point i h})) =
      y * (_ * _ * χ (Ideal.span {T.point i g}))
    rw [hw]
    linear_combination (Nat.card (𝓞 F)ˣ : ℂ)⁻¹ * χ (Ideal.span {T.point i g}) * hscale i
  rw [← mul_assoc, ← mul_assoc y, hwt, cu_phase_congr hmn s hq]
  rfl

end Sheet

lemma period {K : ℕ} [NeZero K] :
    (1 : ℝ) ∈ ((Gamma1 K).map (mapGL ℝ)).strictPeriods := by
  have h₁ := ((Gamma1 K).map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
  rwa [strictWidthInfty_Gamma1 K] at h₁

namespace Sheet

variable {F : Subfield ℂ} [NumberField F] {χ : Ideal (𝓞 F) → ℂ}
  {k m : ℕ} [NeZero m] {A : Fin k → Ideal (𝓞 F)} {K : ℕ} [NeZero K]

lemma pos (S : Sheet χ A m) (i : Fin k) : 0 < delta (S.a i) (S.b i) (S.c i) := by
  have h := (S.forms i).2.2
  unfold delta
  linarith

set_option maxHeartbeats 900000 in
lemma expansion (S : Sheet χ A m) (f : ModularForm ((Gamma1 K).map (mapGL ℝ)) 1)
    (hf : ∀ n : ℕ, (qExpansion 1 f).coeff n =
      ∑' J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n}, χ J.1) (τ : ℍ) :
    f τ = ∑ i : Fin k, ∑ h : ZMod m × ZMod m, S.w i h *
      thetaF (S.a i) (S.b i) (S.c i) m (res h) τ := by
  have hs := ModularForm.hasSum_qExpansion f zero_lt_one (period (K := K)) τ
  refine hs.unique ?_
  simp only [hf, S.coeff, Finset.sum_mul, mul_assoc (_ : ℂ)]
  refine hasSum_sum (fun i _ => hasSum_sum (fun h _ => ?_))
  exact (theta_expansion (S.forms i).1 (S.pos i) (Nat.pos_of_ne_zero (NeZero.ne m)) h τ).mul_left _

lemma limit (S : Sheet χ A m) (f : ModularForm ((Gamma1 K).map (mapGL ℝ)) 1)
    (hf : ∀ n : ℕ, (qExpansion 1 f).coeff n =
      ∑' J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n}, χ J.1)
    (γ : SL(2, ℤ)) {n : ℕ} [NeZero n] (hn : γ 1 0 = (n : ℤ)) (hmn : n ∣ m) :
    Tendsto ((f : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) atImInfty (𝓝 (S.constant (γ 0 0) n)) := by
  have eq : ((f : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) =
      fun τ : ℍ => ∑ i : Fin k, ∑ h : ZMod m × ZMod m, S.w i h *
        (thetaF (S.a i) (S.b i) (S.c i) m (res h) ∣[(1 : ℤ)] mapGL ℝ γ) τ := by
    funext τ
    change ((f : ℍ → ℂ) ∣[(1 : ℤ)] γ) τ =
      ∑ i : Fin k, ∑ h : ZMod m × ZMod m, S.w i h *
        (thetaF (S.a i) (S.b i) (S.c i) m (res h) ∣[(1 : ℤ)] γ) τ
    simp only [ModularForm.SL_slash_apply, S.expansion f hf, Finset.sum_mul, mul_assoc]
  rw [eq, constant]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun h _ => ?_
  exact (cu_limit (S.forms i).1 (S.pos i) (S.forms i).2.1
    (Nat.pos_of_ne_zero (NeZero.ne m)) (res h) γ hn hmn).const_mul (S.w i h)

end Sheet

lemma cu_infty {F : Subfield ℂ} [NumberField F] {χ : Ideal (𝓞 F) → ℂ} (hbot : χ ⊥ = 0)
    {K : ℕ} [NeZero K] (f : ModularForm ((Gamma1 K).map (mapGL ℝ)) 1)
    (hf : ∀ n : ℕ, (qExpansion 1 f).coeff n =
      ∑' J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n}, χ J.1) : IsZeroAtImInfty f := by
  apply ModularForm.isZeroAtImInfty_of_valueAtInfty_eq_zero f
  have hp := period (K := K)
  rw [← qExpansion_coeff_zero zero_lt_one (ModularFormClass.analyticAt_cuspFunction_zero f zero_lt_one hp)
    (SlashInvariantFormClass.periodic_comp_ofComplex f hp), hf]
  letI : Unique {J : Ideal (𝓞 F) // Ideal.absNorm J = 0} :=
    { default := ⟨⊥, Ideal.absNorm_bot⟩
      uniq := fun ⟨J, hJ⟩ => Subtype.ext (Ideal.absNorm_eq_zero_iff.mp hJ) }
  rw [tsum_fintype, Fintype.sum_unique]
  exact hbot

private lemma cu_coprime_mono {R : Type*} [CommRing R] {A B C : Ideal R}
    (h : IsCoprime A B) (hle : B ≤ C) : IsCoprime A C := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply eq_top_iff.mpr
  rw [← Ideal.isCoprime_iff_sup_eq.mp h]
  exact sup_le_sup le_rfl hle

private lemma cu_class {F : Subfield ℂ} [NumberField F] {k : ℕ}
    (e : ClassGroup (𝓞 F) ≃ Fin k) (A : Fin k → Ideal (𝓞 F))
    (ha : ∀ i, A i ≠ ⊥)
    (he : ∀ i, ClassGroup.mk0 ⟨A i, mem_nonZeroDivisors_of_ne_zero (ha i)⟩ = e.symm i)
    (B : Ideal (𝓞 F)) (hb : B ≠ ⊥) :
    ∃ e' : ClassGroup (𝓞 F) ≃ Fin k, ∀ i, ClassGroup.mk0
      ⟨A i * B, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (ha i) hb)⟩ = e'.symm i := by
  let B₀ : (Ideal (𝓞 F))⁰ := ⟨B, mem_nonZeroDivisors_of_ne_zero hb⟩
  refine ⟨(Equiv.mulRight (ClassGroup.mk0 B₀)).symm.trans e, fun i => ?_⟩
  let A₀ : (Ideal (𝓞 F))⁰ := ⟨A i, mem_nonZeroDivisors_of_ne_zero (ha i)⟩
  change ClassGroup.mk0 (A₀ * B₀) = e.symm i * ClassGroup.mk0 B₀
  rw [map_mul, ← he i]

set_option maxHeartbeats 1000000 in
private lemma cu_positive {F : Subfield ℂ} [NumberField F] (σ : 𝓞 F ≃+* 𝓞 F)
    (𝔣 : Ideal (𝓞 F)) (χ : Ideal (𝓞 F) → ℂ)
    (h𝔣_bot : 𝔣 ≠ ⊥) (hproper : 𝔣 ≠ ⊤) (hσ : 𝔣.map σ = 𝔣)
    (hχ_top : χ ⊤ = 1) (hχ_bot : χ ⊥ = 0)
    (hχ_mul : ∀ J₁ J₂ : Ideal (𝓞 F), χ (J₁ * J₂) = χ J₁ * χ J₂)
    (hχ_supp : ∀ J : Ideal (𝓞 F), ¬ IsCoprime J 𝔣 → χ J = 0)
    (hχ_root : ∀ J : Ideal (𝓞 F), IsCoprime J 𝔣 → ∃ r : ℕ, 0 < r ∧ (χ J) ^ r = 1)
    (hχ_nsc : ∃ J : Ideal (𝓞 F), χ (J.map σ) ≠ χ J)
    (hχ_ray : ∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ 𝔣 → χ (Ideal.span {α}) = 1)
    (sheets : ∀ {m : ℕ} [NeZero m], (m : 𝓞 F) ∈ 𝔣 →
      ∀ {k : ℕ} (e : ClassGroup (𝓞 F) ≃ Fin k) (A : Fin k → Ideal (𝓞 F))
        (ha : ∀ i, A i ≠ ⊥), (∀ i, IsCoprime (A i) 𝔣) →
        (∀ i, ClassGroup.mk0 ⟨A i, mem_nonZeroDivisors_of_ne_zero (ha i)⟩ = e.symm i) →
        Nonempty (Sheet χ A m))
    {K : ℕ} [NeZero K] (f : ModularForm ((Gamma1 K).map (mapGL ℝ)) 1)
    (hf : ∀ n : ℕ, (qExpansion 1 f).coeff n =
      ∑' J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n}, χ J.1)
    (γ : SL(2, ℤ)) (hγ : 0 < γ 1 0) :
    IsZeroAtImInfty ((f : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) := by
  let n := (γ 1 0).toNat
  have hn : γ 1 0 = (n : ℤ) := (Int.toNat_of_nonneg hγ.le).symm
  haveI : NeZero n := ⟨by omega⟩
  let m := n * Ideal.absNorm 𝔣
  have hm : m ≠ 0 := mul_ne_zero (NeZero.ne n) (mt Ideal.absNorm_eq_zero_iff.mp h𝔣_bot)
  haveI : NeZero m := ⟨hm⟩
  have hmn : n ∣ m := dvd_mul_right n _
  let L : Ideal (𝓞 F) := Ideal.span {(m : 𝓞 F)}
  have hL : L ≠ ⊥ := by
    rw [show L = Ideal.span {(m : 𝓞 F)} by rfl, ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hm
  have hfm : (m : 𝓞 F) ∈ 𝔣 := by
    rw [show (m : 𝓞 F) = n * (Ideal.absNorm 𝔣 : 𝓞 F) by simp [m]]
    exact 𝔣.mul_mem_left _ (Ideal.absNorm_mem 𝔣)
  have hLf : L ≤ 𝔣 := (Ideal.span_singleton_le_iff_mem 𝔣).mpr hfm
  have hLt : L ≠ ⊤ := fun h => hproper (eq_top_iff.mpr (h ▸ hLf))
  have hLσ : L.map σ = L := by simp [L, Ideal.map_span]
  obtain ⟨B, hB, hBL, hχ⟩ := cu_witness σ 𝔣 χ h𝔣_bot hproper hσ hχ_top hχ_bot
    hχ_mul hχ_supp hχ_root hχ_nsc hχ_ray L hL hLf
  let C := B.map σ
  have hCL : IsCoprime C L := by
    have he := congrArg (Ideal.map σ) (Ideal.isCoprime_iff_sup_eq.mp hBL)
    rw [Ideal.map_sup, hLσ, Ideal.map_top] at he
    exact Ideal.isCoprime_iff_sup_eq.mpr he
  have hC : C ≠ ⊥ := by
    intro hz
    rw [hz, Ideal.isCoprime_iff_sup_eq, bot_sup_eq] at hCL
    exact hLt hCL
  letI : Fintype (ClassGroup (𝓞 F)) := Fintype.ofFinite _
  let k := Fintype.card (ClassGroup (𝓞 F))
  let e : ClassGroup (𝓞 F) ≃ Fin k := Fintype.equivFin _
  choose A ha hc he using fun i : Fin k => exists_coprime_class_rep hL hLt (e.symm i)
  have hall (J : Ideal (𝓞 F)) (hJ : J ≠ ⊥) (hcJ : IsCoprime J L) :
      Nonempty (Sheet χ (fun i => A i * J) m) := by
    obtain ⟨e', he'⟩ := cu_class e A ha he J hJ
    exact sheets hfm e' _ (fun i => mul_ne_zero (ha i) hJ)
      (fun i => cu_coprime_mono ((hc i).mul_left hcJ) hLf) he'
  obtain ⟨S⟩ := hall B hB hBL
  obtain ⟨T⟩ := hall C hC hCL
  have hval (J : Ideal (𝓞 F)) (hcJ : IsCoprime J L) (i : Fin k) :
      χ J * (χ (A i * J))⁻¹ = (χ (A i))⁻¹ := by
    obtain ⟨r, hr, heq⟩ := hχ_root _ (cu_coprime_mono hcJ hLf)
    have hj : χ J ≠ 0 := by
      intro hz
      rw [hz, zero_pow hr.ne'] at heq
      exact zero_ne_one heq
    rw [hχ_mul, mul_inv, mul_left_comm, mul_inv_cancel₀ hj, mul_one]
  have hcomp := Sheet.compare hproper hχ_mul hχ_supp hχ_root hχ_ray S T hLf
    (fun i => (hc i).mul_left hBL) (fun i => (hc i).mul_left hCL)
    (fun i => by simp only [map_mul, C, cu_norm_map]) (χ B) (χ C)
    (fun i => (hval B hBL i).trans (hval C hCL i).symm) (γ 0 0) n hmn
  have hs := S.limit f hf γ hn hmn
  have ht := T.limit f hf γ hn hmn
  have eq := tendsto_nhds_unique hs ht
  rw [← eq] at hcomp
  have hz : S.constant (γ 0 0) n = 0 := by
    by_contra hne
    exact hχ (mul_right_cancel₀ hne hcomp.symm)
  rw [hz] at hs
  exact hs


end RayClassDecomp
end

open NumberField UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup RayClassDecomp
open scoped Classical MatrixGroups ModularForm

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro F _ σ_F 𝔣 χ hrank himag _ σ_O h𝔣_bot hσ hχ_top hχ_bot hχ_mul hχ_supp hχ_root
    hχ_nsc hχ_ray K hK f hf x hx
  letI : NeZero K := ⟨hK.ne'⟩
  have hproper : 𝔣 ≠ ⊤ := by
    intro ht
    obtain ⟨r, hr, he⟩ := hχ_root ⊥ (by rw [Ideal.isCoprime_iff_sup_eq, ht, sup_top_eq])
    rw [hχ_bot, zero_pow hr.ne'] at he
    exact zero_ne_one he
  have hp (γ : SL(2, ℤ)) (hγ : 0 < γ 1 0) :
      IsZeroAtImInfty ((f : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) := by
    refine cu_positive σ_O 𝔣 χ h𝔣_bot hproper hσ hχ_top hχ_bot hχ_mul hχ_supp
      hχ_root hχ_nsc hχ_ray ?_ f hf γ hγ
    intro m hm hfm k e A ha hc he
    exact make_sheet hrank himag hproper hχ_bot hχ_mul hχ_supp hχ_root hχ_ray
      hfm e A ha hc he
  have hx' : IsCusp x 𝒮ℒ := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hx
  rw [OnePoint.isZeroAt_iff_forall_SL2Z hx']
  intro γ _
  change IsZeroAtImInfty ((f : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ)
  rcases lt_trichotomy (γ 1 0) 0 with hg | hg | hg
  · have hn : 0 < (-γ) 1 0 := by
      change 0 < -(γ 1 0)
      exact neg_pos.mpr hg
    have h₀ : (mapGL ℝ (-1 : SL(2, ℤ))) 1 0 = 0 := by
      change (((-1 : SL(2, ℤ)) 1 0 : ℤ) : ℝ) = 0
      simp
    have hz := UpperHalfPlane.IsZeroAtImInfty.slash 1 h₀ (hp (-γ) hn)
    rw [← SlashAction.slash_mul, ← map_mul, neg_mul_neg, mul_one] at hz
    exact hz
  · have h₀ : (mapGL ℝ γ) 1 0 = 0 := by
      change ((γ 1 0 : ℤ) : ℝ) = 0
      rw [hg, Int.cast_zero]
    exact UpperHalfPlane.IsZeroAtImInfty.slash 1 h₀ (cu_infty hχ_bot f hf)
  · exact hp γ hg
