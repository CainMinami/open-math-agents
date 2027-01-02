import OMAStatements.S_oeis_a125054
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

/-! With `D p = ((1+X²)p)'` one has `tan⁽ⁿ⁺¹⁾ = (1+tan²)·(Dⁿ1)(tan)`, so the tangent numbers are the constant terms
of `D²ᵏ1`, their binomial transform is the constant term of `(D²+1)ⁿ1`, and `D` intertwines `D²+1` on even polynomials
with `D²+1` on odd polynomials, the tridiagonal operator of the contracted continued fraction. -/

namespace A125054

open OMA.S_oeis_a125054 Real Finset fwdDiff
open scoped Topology

noncomputable def D : Module.End ℕ (Polynomial ℕ) :=
  Polynomial.derivative ∘ₗ .mulLeft ℕ (1 + .X ^ 2)

theorem D_zero (q : Polynomial ℕ) : (D q).coeff 0 = q.coeff 1 := by
  simp [D, Polynomial.coeff_derivative, add_mul]

theorem D_succ (q : Polynomial ℕ) (j : ℕ) : (D q).coeff (j+1) = (j+2) * (q.coeff j + q.coeff (j+2)) := by
  simp only [D, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, Polynomial.coeff_derivative,
    add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul]
  push_cast
  ring

theorem tan_iter (n : ℕ) : iteratedDeriv (n+1) tan =ᶠ[𝓝 0]
    fun x => Polynomial.aeval (tan x) ((1 + .X ^ 2) * (D^n) 1) := by
  have h : ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt tan (1 + tan x ^ 2) x := by
    filter_upwards [continuous_cos.continuousAt.eventually_ne (y := 0) (by simp)] with x hx
    rw [← inv_inv (1 + tan x ^ 2), inv_one_add_tan_sq hx, ← one_div]
    exact hasDerivAt_tan hx
  induction n with
  | zero =>
    filter_upwards [h] with x hx
    simp [hx.deriv]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    filter_upwards [ih.deriv, h] with x e hx
    refine e.trans (((Polynomial.hasDerivAt_aeval _ _).comp x hx).deriv.trans ?_)
    simp [pow_succ', D]
    ring

noncomputable def g (x : ℝ) := (1 + sin x) / cos x

theorem g_smooth (n : ℕ) : ContDiffAt ℝ n g 0 :=
  (contDiff_const.add contDiff_sin).contDiffAt.div contDiff_cos.contDiffAt (by simp)

theorem diff (j : ℕ) : ∀ m k, k ≤ m → Δ_[1] ^[j] (fun i => (entringer (m+j) i : ℤ)) k =
    (-1)^(j/2) * entringer m (if j % 2 = 1 then m-k else k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro m k hk
    simp only [Function.iterate_succ_apply', fwdDiff]
    rw [show m+(j+1) = m+1+j by omega, ih (m+1) (k+1) (by omega), ih (m+1) k (by omega)]
    obtain h | h := Nat.mod_two_eq_zero_or_one j
    · simp [h, entringer, show (j+1)/2 = j/2 by omega, show (j+1)%2 = 1 by omega]
      ring
    · simp [h, entringer, show (j+1)/2 = j/2+1 by omega, show (j+1)%2 = 0 by omega,
        show m+1-k = (m-k)+1 by omega, show m-(m-k) = k by omega, pow_succ]
      ring

theorem g_iter (n : ℕ) : iteratedDeriv n g 0 = entringer n n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e : g =ᶠ[𝓝 0] fun x => cos x + sin x * g x := by
      filter_upwards [continuous_cos.continuousAt.eventually_ne (y := 0) (by simp)] with x hx
      simp only [g]
      field_simp
      linear_combination -sin_sq_add_cos_sq x
    have N := congrArg (Int.cast : ℤ → ℝ) (shift_eq_sum_fwdDiff_iter 1 (fun i => (entringer n i : ℤ)) n 0)
    simp at N
    rw [e.iteratedDeriv_eq, iteratedDeriv_fun_add contDiff_cos.contDiffAt (contDiff_sin.contDiffAt.mul (g_smooth n)),
      iteratedDeriv_fun_mul contDiff_sin.contDiffAt (g_smooth n), N,
      show iteratedDeriv n cos 0 = ∑ j ∈ range (n+1), if j = n then iteratedDeriv n cos 0 else 0 by simp,
      ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj : j ≤ n := mem_range_succ_iff.1 hj
    have d := diff j (n-j) 0 (Nat.zero_le _)
    rw [Nat.sub_add_cancel hj] at d
    rw [d]
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [if_neg (by omega : ¬2*t % 2 = 1), show 2*t/2 = t by omega]
      split_ifs with h
      · subst h
        simp [iteratedDeriv_even_sin, iteratedDeriv_even_cos, entringer]
      · obtain ⟨r, hr⟩ : ∃ r, n - 2*t = r+1 := ⟨n-2*t-1, by omega⟩
        simp [hr, entringer, iteratedDeriv_even_sin]
    · rw [if_pos (by omega : (2*t+1) % 2 = 1), show (2*t+1)/2 = t by omega, ih (n-(2*t+1)) (by omega), Nat.sub_zero]
      split_ifs with h
      · subst h
        simp
      · simp [mul_assoc]

theorem tangent_eq (k : ℕ) : (((D*D)^k) 1).coeff 0 = tangent k := by
  rw [← sq, ← pow_mul]
  have h : iteratedDeriv (2*k+1) tan 0 = (((D^(2*k)) 1).coeff 0 : ℝ) := by
    rw [(tan_iter (2*k)).eq_of_nhds]
    simp [← Polynomial.coeff_zero_eq_aeval_zero']
  have e : tan = fun x => (g x - g (-x))/2 := by
    funext x
    simp [g, tan_eq_sin_div_cos]
    ring
  have s : ContDiffAt ℝ (2*k+1 : ℕ) (fun x : ℝ => g (-x)) 0 :=
    ContDiffAt.fun_comp (0:ℝ) (g := g) (f := fun x => -x) (by simp only [neg_zero]; exact g_smooth _) contDiffAt_id.neg
  rw [e, iteratedDeriv_div_const, iteratedDeriv_fun_sub (g_smooth _) s, iteratedDeriv_comp_neg, neg_zero,
    (odd_two_mul_add_one k).neg_one_pow, g_iter] at h
  simp at h
  exact_mod_cast h.symm

section
open PowerSeries

noncomputable def F (d h : ℕ) : PowerSeries ℚ := (T (d-h) h)⁻¹

theorem T_const (e j : ℕ) : constantCoeff (T e j) = 1 := by
  cases e <;> simp [T]

theorem F_eq (d h : ℕ) (hh : h < d) : F d h = 1 + (c h : PowerSeries ℚ) * X * F d (h+1) * F d h := by
  have e : T (d-h) h * F d h = 1 := PowerSeries.mul_inv_cancel _ (by simp [T_const])
  rw [show d-h = d-(h+1)+1 by omega, T, map_natCast, sub_mul, one_mul, sub_eq_iff_eq_add] at e
  exact e

noncomputable def H (d : ℕ) : ℕ → PowerSeries ℚ
  | 0 => F d 0
  | k+1 => ((2*k+3)*(2*k+4)) • (X * F d (2*k+1) * F d (2*k+2) * H d k)

theorem row0 (d : ℕ) (hd : 1 < d) : H d 0 = 1 + X * (6 • H d 1 + 9 • H d 0) := by
  have h0 := F_eq d 0 (by omega)
  have h1 := F_eq d 1 hd
  rw [show c 0 = 9 from rfl] at h0
  rw [show c 1 = 8 from rfl] at h1
  show F d 0 = 1 + X * (6 • ((12:ℕ) • (X * F d 1 * F d 2 * F d 0)) + 9 • F d 0)
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h0 h1 ⊢
  linear_combination h0 + 9 * X * F d 0 * h1

theorem co (n : ℕ) : c (2*n+1) = (2*n+2)*(2*n+4) := by
  simp only [c, show (2*n+1)/2 = n by omega, show (2*n+1)%2 = 1 by omega]
  exact Nat.sub_eq_of_eq_add (by ring)

theorem row (d k : ℕ) (hd : 2*k+3 < d) : H d (k+1) = X * (((2*k+4)*(2*k+5)) • H d (k+2) +
    (8*(k+2)^2+1) • H d (k+1) + ((2*k+3)*(2*k+4)) • H d k) := by
  have h1 := F_eq d (2*k+1) (by omega)
  have h2 := F_eq d (2*k+2) (by omega)
  have h3 := F_eq d (2*k+3) hd
  rw [co] at h1
  rw [show c (2*k+2) = (2*k+5)^2 by simp [c]; ring_nf] at h2
  rw [show c (2*k+3) = (2*k+4)*(2*k+6) from co (k+1)] at h3
  rw [show H d (k+2) = ((2*k+5)*(2*k+6)) • (X * F d (2*k+3) * F d (2*k+4) * H d (k+1)) from rfl,
    show H d (k+1) = ((2*k+3)*(2*k+4)) • (X * F d (2*k+1) * F d (2*k+2) * H d k) from rfl]
  simp only [nsmul_eq_mul]
  push_cast at h1 h2 h3 ⊢
  linear_combination (X * (2*k+3) * (2*k+4) * H d k) * h1 +
    (X * (2*k+3) * (2*k+4) * H d k * F d (2*k+1)) * h2 +
    (X * (2*k+3) * (2*k+4) * H d k * F d (2*k+1) * F d (2*k+2) * X * (2*k+5)^2) * h3

theorem key (d m : ℕ) : ∀ k, 2*(m+k)+4 ≤ d → coeff m (H d k) = (((D*D+1)^m) .X).coeff (2*k+1) := by
  induction m with
  | zero =>
    rintro (_|k) -
    · simp [H, F, T_const]
    · simp [H, Polynomial.coeff_X]
  | succ m ih =>
    intro k hk
    rw [pow_succ', Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply, Module.End.mul_apply,
      Polynomial.coeff_add]
    cases k with
    | zero =>
      rw [row0 d (by omega), map_add, coeff_one, if_neg m.succ_ne_zero, zero_add, coeff_succ_X_mul, map_add,
        map_nsmul, map_nsmul, ih 0 (by omega), ih 1 (by omega), show 2*0+1 = 0+1 from rfl, D_succ, D_zero, D_succ]
      push_cast
      ring_nf
    | succ k =>
      rw [row d k (by omega), coeff_succ_X_mul, map_add, map_add, map_nsmul, map_nsmul, map_nsmul, ih k (by omega),
        ih (k+1) (by omega), ih (k+2) (by omega), show 2*(k+1)+1 = (2*k+2)+1 by ring, D_succ, D_succ, D_succ]
      push_cast
      ring_nf

theorem fin (n d : ℕ) (hd : 2*n+4 ≤ d) : ∀ m ≤ n, coeff m (G d) = a m := by
  have e : (1 - X) * G d = 1 + C (2:ℚ) * X * F d 0 := by
    rw [G, ← mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), one_mul]
    rfl
  have ha : ∀ m, a m = (((D*D+1)^m) 1).coeff 0 := by
    intro m
    rw [a, (Commute.one_right (D*D)).add_pow]
    simp only [one_pow, mul_one, LinearMap.sum_apply, Polynomial.finsetSum_coeff, Module.End.mul_apply _ (Nat.cast _),
      Module.End.natCast_apply, map_nsmul, Polynomial.coeff_smul, smul_eq_mul, tangent_eq]
  intro m
  induction m with
  | zero => simp [G, ha]
  | succ m ih =>
    intro hm
    have hD : D (((D*D+1)^m) 1) = 2 • ((D*D+1)^m) .X := by
      rw [← Module.End.mul_apply, ((((Commute.refl D).mul_right (.refl D)).add_right (.one_right D)).pow_right m).eq,
        Module.End.mul_apply, ← map_nsmul]
      congr 1
      simp [D]
    have h := congrArg (coeff (m+1)) e
    rw [sub_mul, one_mul, map_sub, map_add, coeff_succ_X_mul, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_one,
      if_neg m.succ_ne_zero, zero_add, sub_eq_iff_eq_add] at h
    rw [h, ih (by omega), show F d 0 = H d 0 from rfl, key d m 0 (by omega), ha, ha, pow_succ', Module.End.mul_apply]
    simp [D_zero, hD]

end

end A125054

theorem OMA.solution : type_of% @OMA.S_oeis_a125054.main := by
  intro n
  exact ⟨2*n+4, fun d hd => A125054.fin n d hd n le_rfl⟩
