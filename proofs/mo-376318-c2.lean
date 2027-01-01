/-
Copyright (c) 2022 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
import OMAStatements.S_mo_376318_c2

/-!
The integral and its integration-by-parts identities through I_one are adapted from
Bhavik Mehta, Mathlib/Analysis/Real/Pi/Irrational.lean (Apache 2.0).
We use them at an arbitrary angle to locate Lambert's lattice vectors in a thin strip.
-/

open OMA.S_mo_376318_c2 Real Filter
open scoped Topology

namespace LambertPicture
noncomputable section

open intervalIntegral MeasureTheory.MeasureSpace Set Polynomial Real
open scoped Nat

/-- The sequence of integrals used for Cartwright's proof of irrationality of `π`. -/
private def I (n : ℕ) (θ : ℝ) : ℝ := ∫ x in (-1)..1, (1 - x ^ 2) ^ n * cos (x * θ)

variable {n : ℕ} {θ : ℝ}

private lemma I_zero : I 0 θ * θ = 2 * sin θ := by
  rw [mul_comm, I]
  simp [mul_integral_comp_mul_right, two_mul]

/--
Auxiliary for the proof that `π` is irrational.
While it is most natural to give the recursive formula for `I (n + 2) θ`, as well as give the second
base case of `I 1 θ`, it is in fact more convenient to give the recursive formula for `I (n + 1) θ`
in terms of `I n θ` and `I (n - 1) θ` (note the natural subtraction!).
Despite the usually inconvenient subtraction, this in fact allows deducing both of the above facts
with significantly fewer analysis computations.
In addition, note the `0 ^ n` on the right-hand side - this is intentional, and again allows
combining the proof of the "usual" recursion formula and the base case `I 1 θ`.
-/
private lemma recursion' (n : ℕ) :
    I (n + 1) θ * θ ^ 2 = - (2 * 2 * ((n + 1) * (0 ^ n * cos θ))) +
      2 * (n + 1) * (2 * n + 1) * I n θ - 4 * (n + 1) * n * I (n - 1) θ := by
  rw [I]
  let f (x : ℝ) : ℝ := 1 - x ^ 2
  let u₁ (x : ℝ) : ℝ := f x ^ (n + 1)
  let u₁' (x : ℝ) : ℝ := - (2 * (n + 1) * x * f x ^ n)
  let v₁ (x : ℝ) : ℝ := sin (x * θ)
  let v₁' (x : ℝ) : ℝ := cos (x * θ) * θ
  let u₂ (x : ℝ) : ℝ := x * (f x) ^ n
  let u₂' (x : ℝ) : ℝ := (f x) ^ n - 2 * n * x ^ 2 * (f x) ^ (n - 1)
  let v₂ (x : ℝ) : ℝ := cos (x * θ)
  let v₂' (x : ℝ) : ℝ := -sin (x * θ) * θ
  have hfd : Continuous f := by fun_prop
  have hu₁d : Continuous u₁' := by fun_prop
  have hv₁d : Continuous v₁' := by fun_prop
  have hu₂d : Continuous u₂' := by fun_prop
  have hv₂d : Continuous v₂' := by fun_prop
  have hu₁_eval_one : u₁ 1 = 0 := by simp only [u₁, f]; simp
  have hu₁_eval_neg_one : u₁ (-1) = 0 := by simp only [u₁, f]; simp
  have t : u₂ 1 * v₂ 1 - u₂ (-1) * v₂ (-1) = 2 * (0 ^ n * cos θ) := by simp [u₂, v₂, f, ← two_mul]
  have hf (x) : HasDerivAt f (- 2 * x) x := by
    convert! (hasDerivAt_pow 2 x).const_sub 1 using 1
    simp
  have hu₁ (x) : HasDerivAt u₁ (u₁' x) x := by
    convert! (hf x).pow _ using 1
    simp only [Nat.add_succ_sub_one, u₁', Nat.cast_add_one]
    ring
  have hv₁ (x) : HasDerivAt v₁ (v₁' x) x := (hasDerivAt_mul_const θ).sin
  have hu₂ (x) : HasDerivAt u₂ (u₂' x) x := by
    convert! (hasDerivAt_id' x).fun_mul ((hf x).fun_pow _) using 1
    simp only [u₂']
    ring
  have hv₂ (x) : HasDerivAt v₂ (v₂' x) x := (hasDerivAt_mul_const θ).cos
  convert_to (∫ (x : ℝ) in (-1)..1, u₁ x * v₁' x) * θ = _ using 1
  · simp_rw [u₁, v₁', f, ← intervalIntegral.integral_mul_const, sq θ, mul_assoc]
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₁ x) (fun x _ => hv₁ x)
    (hu₁d.intervalIntegrable _ _) (hv₁d.intervalIntegrable _ _), hu₁_eval_one, hu₁_eval_neg_one,
    zero_mul, zero_mul, sub_zero, zero_sub, ← integral_neg, ← integral_mul_const]
  convert_to ((-2 : ℝ) * (n + 1)) * ∫ (x : ℝ) in (-1)..1, (u₂ x * v₂' x) = _ using 1
  · rw [← integral_const_mul]
    congr 1 with x
    dsimp [u₁', v₁, u₂, v₂']
    ring
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₂ x) (fun x _ => hv₂ x)
    (hu₂d.intervalIntegrable _ _) (hv₂d.intervalIntegrable _ _),
    mul_sub, t, neg_mul, neg_mul, neg_mul, sub_neg_eq_add]
  have (x : _) : u₂' x = (2 * n + 1) * f x ^ n - 2 * n * f x ^ (n - 1) := by
    cases n with
    | zero => simp [u₂']
    | succ n => ring!
  simp_rw [this, sub_mul, mul_assoc _ _ (v₂ _)]
  have : Continuous v₂ := by fun_prop
  rw [mul_mul_mul_comm, integral_sub, mul_sub, add_sub_assoc]
  · congr 1
    simp_rw [integral_const_mul]
    ring!
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/--
Auxiliary for the proof that `π` is irrational.
The recursive formula for `I (n + 2) θ * θ ^ 2` in terms of `I n θ` and `I (n + 1) θ`.
-/
private lemma recursion (n : ℕ) :
    I (n + 2) θ * θ ^ 2 =
      2 * (n + 2) * (2 * n + 3) * I (n + 1) θ - 4 * (n + 2) * (n + 1) * I n θ := by
  rw [recursion' (n + 1)]
  push_cast
  ring

/--
Auxiliary for the proof that `π` is irrational.
The second base case for the induction on `n`, giving an explicit formula for `I 1 θ`.
-/
private lemma I_one : I 1 θ * θ ^ 3 = 4 * sin θ - 4 * θ * cos θ := by
  rw [_root_.pow_succ, ← mul_assoc, recursion' 0, sub_mul, add_mul, mul_assoc _ (I 0 θ), I_zero]
  ring

private def point (a b n : ℕ) := fraction a b n (1, 0)

variable (a b : ℕ)

private lemma columns (n : ℕ) (p : ℤ × ℤ) :
    fraction a b (n + 1) p =
    (p.1 * (point a b (n + 1)).1 - p.2 * a * (point a b n).1,
     p.1 * (point a b (n + 1)).2 - p.2 * a * (point a b n).2) := by
  induction n generalizing p with
  | zero => ext <;> simp [point, fraction, step] <;> ring
  | succ n ih =>
    have h : point a b (n + 2) = fraction a b (n + 1) (step a b (n + 1) (1,0)) := by
      rw [point, fraction]
    rw [fraction, h, ih, ih]
    ext <;> simp [step] <;> ring

private lemma nextPoint (n : ℕ) :
    point a b (n + 2) =
      (((2 : ℤ) * n + 3) * b * (point a b (n + 1)).1 - (a : ℤ)^2 * (point a b n).1,
       ((2 : ℤ) * n + 3) * b * (point a b (n + 1)).2 - (a : ℤ)^2 * (point a b n).2) := by
  conv => lhs; rw [point, fraction, columns]
  ext <;> simp [step] <;> ring

private lemma wedge (n : ℕ) :
    area (point a b n) (point a b (n + 1)) = (a : ℤ) ^ (2*n+1) := by
  induction n with
  | zero => simp [area, point, fraction, step]
  | succ n ih =>
    rw [nextPoint, show 2 * (n + 1) + 1 = 2*n+1+2 by omega, pow_add, ← ih]
    simp only [area]
    ring

private lemma nextOffset (n : ℕ) :
    offset θ (point a b (n+2)) =
      (2 * (n : ℝ) + 3) * b * offset θ (point a b (n+1)) -
        (a : ℝ)^2 * offset θ (point a b n) := by
  rw [nextPoint]
  simp only [offset]
  push_cast
  ring

/-- The normal coordinate of each lattice point is a scaled cosine moment. -/
private lemma moment (hθ : (a : ℝ) = b * θ) : ∀ n : ℕ,
    I n θ * θ * ((b : ℝ) * θ^2 / 2)^n =
      2 * (n ! : ℝ) * offset θ (point a b n)
  | 0 => by simp [I_zero, offset, point, fraction]
  | 1 => by
    simp [point, fraction, step, offset, hθ]
    linear_combination (b : ℝ) / 2 * (I_one (θ := θ))
  | n + 2 => by
    have h₀ := moment hθ n
    have h₁ := moment hθ (n+1)
    rw [nextOffset, hθ]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h₁ ⊢
    linear_combination
      (θ * ((b : ℝ) * θ^2 / 2)^n * b^2 * θ^2 / 4) * (recursion (θ := θ) n)
      + ((n : ℝ) + 2) * (2*n + 3) * b * h₁
      - ((n : ℝ) + 2) * (n + 1) * b^2 * θ^2 * h₀

private lemma momentBound (n : ℕ) : |I n θ| ≤ 2 := by
  rw [← Real.norm_eq_abs, I]
  refine (norm_integral_le_of_norm_le_const ?_).trans (show (1 : ℝ) * _ ≤ _ by norm_num)
  intro x hx
  simp only [uIoc_of_le, neg_le_self_iff, zero_le_one, mem_Ioc] at hx
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  refine mul_le_one₀ (pow_le_one₀ (abs_nonneg _) ?_) (abs_nonneg _) (abs_cos_le_one _)
  rw [abs_le]
  constructor <;> nlinarith

private lemma thin (hθ : (a : ℝ) = b * θ) :
    Tendsto (fun n => offset θ (point a b n)) atTop (𝓝 0) := by
  let c := (b : ℝ) * θ^2 / 2
  have hlim : Tendsto (fun n : ℕ => |θ| * (|c| ^ n / (n ! : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (FloorSemiring.tendsto_pow_div_factorial_atTop |c|).const_mul |θ|
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ hlim
  refine Eventually.of_forall fun n => ?_
  change |offset θ (point a b n)| ≤ |θ| * (|c| ^ n / (n ! : ℝ))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have h := congrArg abs (moment a b hθ n)
  change |I n θ * θ * c^n| = _ at h
  rw [abs_mul, abs_mul, abs_pow, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * (n ! : ℝ) by positivity)] at h
  have hle := mul_le_mul_of_nonneg_right (momentBound (θ := θ) n)
    (show 0 ≤ |θ| * |c| ^ n by positivity)
  linarith

/-- A strip about a lattice direction has a gap. Its normal coordinates,
after fixed rescaling, are integer areas. -/
private lemma gap {w : ℤ × ℤ} (hw : offset θ w = 0)
    (h : Tendsto (fun n => offset θ (point a b n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, area (point a b n) w = 0 := by
  let d := w.1 * cos θ + w.2 * sin θ
  have hid (p : ℤ × ℤ) : (area p w : ℝ) = offset θ p * d := by
    dsimp [area, offset, d]
    push_cast
    unfold offset at hw
    linear_combination
      ((p.2 : ℝ) * w.1 - (p.1 : ℝ) * w.2) * sin_sq_add_cos_sq θ
      - ((p.1 : ℝ) * cos θ + (p.2 : ℝ) * sin θ) * hw
  have ht : Tendsto (fun n => (area (point a b n) w : ℝ)) atTop (𝓝 0) := by
    simp_rw [hid]
    simpa only [zero_mul] using h.mul_const d
  filter_upwards [ht.abs.eventually_lt_const (by simp : |(0 : ℝ)| < 1)] with n hn
  apply Int.abs_lt_one_iff.mp
  exact_mod_cast hn

private lemma positiveArea (ha : 0 < a) (n : ℕ) :
    area (point a b n) (point a b (n+1)) ≠ 0 := by
  rw [wedge]
  positivity

private lemma avoid (ha : 0 < a)
    (h : Tendsto (fun n => offset θ (point a b n)) atTop (𝓝 0)) :
    ∀ w : ℤ × ℤ, w ≠ (0, 0) → offset θ w ≠ 0 := by
  intro w hw he
  obtain ⟨n, hn⟩ := eventually_atTop.mp (gap a b he h)
  have hp := hn n le_rfl
  have hq := hn (n+1) (by omega)
  have hA := positiveArea a b ha n
  let p := point a b n
  let q := point a b (n+1)
  change area p w = 0 at hp
  change area q w = 0 at hq
  change area p q ≠ 0 at hA
  unfold area at hp hq hA
  apply hw
  apply Prod.ext
  · apply (mul_eq_zero.mp (show (p.1*q.2 - p.2*q.1) * w.1 = 0 by
      linear_combination q.1 * hp - p.1 * hq)).resolve_left hA
  · apply (mul_eq_zero.mp (show (p.1*q.2 - p.2*q.1) * w.2 = 0 by
      linear_combination q.2 * hp - p.2 * hq)).resolve_left hA

private lemma unitBound {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
  exact_mod_cast Int.one_le_abs hz

private lemma finiteSlopes (ha : 0 < a) (hc : cos θ ≠ 0)
    (h : Tendsto (fun n => offset θ (point a b n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (point a b n).1 ≠ 0 := by
  filter_upwards [h.abs.eventually_lt_const (show |(0 : ℝ)| < |cos θ| by
    rw [abs_zero]; exact abs_pos.mpr hc)] with n hn
  intro hx
  have hy : (point a b n).2 ≠ 0 := by
    intro hy
    apply positiveArea a b ha n
    simp [area, hx, hy]
  simp only [offset, hx, Int.cast_zero, zero_mul, zero_sub, abs_neg, abs_mul] at hn
  exact (not_le.mpr hn) (le_mul_of_one_le_left (abs_nonneg _) (unitBound hy))

private lemma slopes (hc : cos θ ≠ 0)
    (h : Tendsto (fun n => offset θ (point a b n)) atTop (𝓝 0))
    (hx : ∀ᶠ n in atTop, (point a b n).1 ≠ 0) :
    Tendsto (fun n => ((point a b n).2 : ℝ) / (point a b n).1) atTop (𝓝 (tan θ)) := by
  have ht : Tendsto (fun n => |offset θ (point a b n) / cos θ|) atTop (𝓝 0) := by
    simpa only [zero_div, abs_zero] using (h.div_const (cos θ)).abs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hx] with n hn
  have hx' : ((point a b n).1 : ℝ) ≠ 0 := by exact_mod_cast hn
  have hid : ((point a b n).2 : ℝ) / (point a b n).1 - tan θ =
      -(offset θ (point a b n) / cos θ) / (point a b n).1 := by
    rw [tan_eq_sin_div_cos, offset]
    field_simp
    ring
  rw [Real.norm_eq_abs, hid, abs_div, abs_neg]
  exact div_le_self (abs_nonneg _) (unitBound hn)

private lemma irrationalSlope (hc : cos θ ≠ 0)
    (hw : ∀ w : ℤ × ℤ, w ≠ (0, 0) → offset θ w ≠ 0) :
    Irrational (tan θ) := by
  rintro ⟨r, hr⟩
  have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hrat : (r.num : ℝ) / r.den = sin θ / cos θ := by
    rw [← tan_eq_sin_div_cos, ← hr]
    exact_mod_cast Rat.num_div_den r
  apply hw (r.den, r.num) (by simp [r.den_ne_zero])
  simp only [offset, Int.cast_natCast]
  linear_combination -(div_eq_div_iff hden hc).mp hrat

private theorem picture (ha : 0 < a) (hb : 0 < b) :
    let θ := (a : ℝ) / b
    let P := fun n => fraction a b n (1, 0)
    (∀ n, area (P n) (P (n + 1)) = (a : ℤ) ^ (2 * n + 1)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |offset θ (P n)| < ε) ∧
    (∀ w : ℤ × ℤ, w ≠ (0, 0) → offset θ w ≠ 0) ∧
    (∀ᶠ n in atTop, (P n).1 ≠ 0) ∧
    Tendsto (fun n => ((P n).2 : ℝ) / (P n).1) atTop (𝓝 (tan θ)) ∧
    Irrational (tan θ) := by
  let t := (a : ℝ) / b
  have he : (a : ℝ) = b * t := by unfold t; field_simp
  have h := thin a b he
  have hw := avoid a b ha h
  have hc : cos t ≠ 0 := by simpa [offset] using hw (0,1) (by simp)
  have hx := finiteSlopes a b ha hc h
  exact ⟨wedge a b, fun ε hε => h.abs.eventually_lt_const (by simpa using hε),
    hw, hx, slopes a b hc h hx, irrationalSlope hc hw⟩

end
end LambertPicture

theorem OMA.solution : type_of% @OMA.S_mo_376318_c2.main := by
  refine ⟨LambertPicture.picture, ?_⟩
  apply Irrational.of_div_natCast 4
  rw [Nat.cast_ofNat]
  rintro ⟨r, hr⟩
  have he : (r.num : ℝ) / r.den = π / 4 := by
    rw [← hr]
    exact_mod_cast Rat.num_div_den r
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hp : (0 : ℝ) < r.num := by
    have h : (0 : ℝ) < (r.num : ℝ) / r.den := he.symm ▸ (by positivity : (0 : ℝ) < π / 4)
    exact (div_pos_iff_of_pos_right hd).mp h
  have hpi : (0 : ℤ) < r.num := by exact_mod_cast hp
  have hn : (r.num.toNat : ℝ) / r.den = π / 4 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hpi.le, he]
  have ht := (LambertPicture.picture r.num.toNat r.den (by omega) r.pos).2.2.2.2.2
  rw [hn, tan_pi_div_four] at ht
  exact ht ⟨1, by simp⟩
