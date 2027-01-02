import OMAStatements.S_arxiv_2010_06996_c2
import Mathlib

/-!
Proof of arxiv-2010.06996-c2. Source of the argument: D. Hernandez, Representations of shifted quantum
affine algebras, https://arxiv.org/abs/2010.06996, Section 12.5 (type B_2, lambda = omega_2^vee, mu = 0):
the necessary condition on the highest l-weight leaves two possibilities, and both are realized by
explicit thin modules. The formal proof realizes both as invariant subspaces of one explicit module
with basis indexed by pairs of integers.
-/

open OMA.S_arxiv_2010_06996_c2

namespace C2

section model

/-- weighted shift on finitely supported functions on `ℤ × ℤ` -/
noncomputable def shf (q : ℂ) (a b : ℤ) (f : ℂ → ℂ → ℂ) : Module.End ℂ (ℤ × ℤ →₀ ℂ) :=
  Finsupp.lsum ℂ fun x => (f (q ^ x.1) (q ^ x.2)) • Finsupp.lsingle (x.1 + a, x.2 + b)

variable {q : ℂ} (hq0 : q ≠ 0)

theorem shf_single (a b : ℤ) (f : ℂ → ℂ → ℂ) (x : ℤ × ℤ) (t : ℂ) :
    shf q a b f (Finsupp.single x t) =
      Finsupp.single (x.1 + a, x.2 + b) (f (q ^ x.1) (q ^ x.2) * t) := by
  simp [shf]

theorem shf_ext {S T : Module.End ℂ (ℤ × ℤ →₀ ℂ)}
    (h : ∀ x, S (Finsupp.single x 1) = T (Finsupp.single x 1)) : S = T := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simpa using h x

include hq0 in
theorem shf_mul (a b a' b' : ℤ) (f f' : ℂ → ℂ → ℂ) :
    shf q a b f * shf q a' b' f' =
      shf q (a' + a) (b' + b) (fun P R => f (P * q ^ a') (R * q ^ b') * f' P R) := by
  refine shf_ext fun x => ?_
  simp only [Module.End.mul_apply, shf_single, zpow_add₀ hq0, mul_one, add_assoc]

theorem shf_smul (k : ℂ) (a b : ℤ) (f : ℂ → ℂ → ℂ) :
    k • shf q a b f = shf q a b (fun P R => k * f P R) := by
  refine shf_ext fun x => ?_
  simp [shf_single]

theorem shf_add (a b : ℤ) (f g : ℂ → ℂ → ℂ) :
    shf q a b f + shf q a b g = shf q a b (fun P R => f P R + g P R) := by
  refine shf_ext fun x => ?_
  simp [shf_single]

theorem shf_sub (a b : ℤ) (f g : ℂ → ℂ → ℂ) :
    shf q a b f - shf q a b g = shf q a b (fun P R => f P R - g P R) := by
  refine shf_ext fun x => ?_
  simp [shf_single, Finsupp.single_sub]

theorem shf_neg (a b : ℤ) (f : ℂ → ℂ → ℂ) :
    -shf q a b f = shf q a b (fun P R => -f P R) := by
  refine shf_ext fun x => ?_
  simp [shf_single, Finsupp.single_neg]

include hq0 in
theorem shf_congr {a b : ℤ} {f g : ℂ → ℂ → ℂ} (h : ∀ P R, P ≠ 0 → R ≠ 0 → f P R = g P R) :
    shf q a b f = shf q a b g := by
  refine shf_ext fun x => ?_
  rw [shf_single, shf_single, h _ _ (zpow_ne_zero _ hq0) (zpow_ne_zero _ hq0)]

include hq0 in
theorem shf_eq_zero {a b : ℤ} {f : ℂ → ℂ → ℂ} (h : ∀ P R, P ≠ 0 → R ≠ 0 → f P R = 0) :
    shf q a b f = 0 := by
  refine shf_ext fun x => ?_
  rw [shf_single, h _ _ (zpow_ne_zero _ hq0) (zpow_ne_zero _ hq0)]; simp

include hq0 in
theorem shf_one {f : ℂ → ℂ → ℂ} (h : ∀ P R, P ≠ 0 → R ≠ 0 → f P R = 1) :
    shf q 0 0 f = 1 := by
  refine shf_ext fun x => ?_
  rw [shf_single, h _ _ (zpow_ne_zero _ hq0) (zpow_ne_zero _ hq0)]; simp

/-- `x ^ (-m)` -/
noncomputable def Pw (x : ℂ) (m : ℤ) : ℂ := x ^ (-m)

theorem Pw_mul (x y : ℂ) (m : ℤ) : Pw (x * y) m = Pw x m * Pw y m := mul_zpow _ _ _
theorem Pw_div (x y : ℂ) (m : ℤ) : Pw (x / y) m = Pw x m / Pw y m := div_zpow _ _ _
theorem Pw_inv (x : ℂ) (m : ℤ) : Pw (x⁻¹) m = (Pw x m)⁻¹ := inv_zpow _ _
theorem Pw_pow (x : ℂ) (n : ℕ) (m : ℤ) : Pw (x ^ n) m = Pw x m ^ n := by
  unfold Pw; rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
theorem Pw_zero (x : ℂ) : Pw x 0 = 1 := by simp [Pw]
theorem Pw_sub {x : ℂ} (hx : x ≠ 0) (m : ℤ) : Pw x (m - 1) = Pw x m * x := by
  unfold Pw; rw [neg_sub, sub_eq_add_neg, zpow_add₀ hx, zpow_one, mul_comm]
theorem Pw_add {x : ℂ} (hx : x ≠ 0) (m n : ℤ) : Pw x (m + n) = Pw x m * Pw x n := by
  unfold Pw; rw [neg_add, zpow_add₀ hx]
theorem Pw_one (x : ℂ) : Pw x 1 = x⁻¹ := by simp [Pw]
theorem Pw_ne {x : ℂ} (hx : x ≠ 0) (m : ℤ) : Pw x m ≠ 0 := zpow_ne_zero _ hx

noncomputable def g0 (q : ℂ) : ℂ := ((1 - (q ^ 4)⁻¹) * (q ^ 2 - (q ^ 2)⁻¹))⁻¹
noncomputable def g1 (q : ℂ) : ℂ := ((1 - (q ^ 2)⁻¹) * (q - q⁻¹))⁻¹

noncomputable def cm (q : ℂ) : Fin 2 → ℤ → ℂ → ℂ → ℂ
  | 0, m => fun P _ => Pw (P ^ 2) m
  | 1, m => fun P R => (P - q ^ 2 * R ^ 2 / P) * Pw (R ^ 2) m

noncomputable def cp (q : ℂ) : Fin 2 → ℤ → ℂ → ℂ → ℂ
  | 0, m => fun P R => -g0 q * ((R ^ 2 * q ^ 4 - P ^ 2) * (R ^ 2 * q ^ 2 - P ^ 2)
      / (P ^ 2 * R ^ 2 * q ^ 6)) * Pw (P ^ 2 / q ^ 4) m
  | 1, m => fun _ R => -g1 q * ((q ^ 2 - R ^ 2) / (q ^ 2 * R ^ 2)) * Pw (R ^ 2 / q ^ 2) m

noncomputable def ck (q : ℂ) : Fin 2 → ℂ → ℂ → ℂ
  | 0 => fun P R => R ^ 2 / P ^ 2
  | 1 => fun P R => P / R ^ 2

noncomputable def cl (q : ℂ) : Fin 2 → ℂ → ℂ → ℂ
  | 0 => fun P R => P ^ 2 / (q ^ 2 * R ^ 2)
  | 1 => fun P R => R ^ 2 / P

/-- eigenvalue of `phi_{i,m}^+ - phi_{i,m}^-` -/
noncomputable def cf (q : ℂ) : Fin 2 → ℤ → ℂ → ℂ → ℂ
  | 0, m => fun P R => (q ^ 2 - (q ^ 2)⁻¹) * (cp q 0 m (P * q ^ 2) R - cp q 0 m P R)
  | 1, m => fun P R => (q - q⁻¹) * (cp q 1 m P (R * q) * cm q 1 0 P R
      - cm q 1 0 P (R / q) * cp q 1 m P R)

noncomputable def dx : Fin 2 → ℤ := ![2, 0]
noncomputable def dy : Fin 2 → ℤ := ![0, 1]

noncomputable def mxm (q : ℂ) (i : Fin 2) (m : ℤ) := shf q (dx i) (dy i) (cm q i m)
noncomputable def mxp (q : ℂ) (i : Fin 2) (m : ℤ) := shf q (-dx i) (-dy i) (cp q i m)
noncomputable def mf (q : ℂ) (i : Fin 2) (m : ℤ) := shf q 0 0 (cf q i m)
noncomputable def mk (q : ℂ) (i : Fin 2) := shf q 0 0 (ck q i)
noncomputable def ml (q : ℂ) (i : Fin 2) := shf q 0 0 (cl q i)

set_option maxHeartbeats 1000000 in
include hq0 in
theorem mf_xm (i j : Fin 2) (a b : ℤ) :
    mf q i a * mxm q j (b - 1) - q ^ (-B i j) • (mf q i (a - 1) * mxm q j b) =
    q ^ (-B i j) • (mxm q j (b - 1) * mf q i a) - mxm q j b * mf q i (a - 1) := by
  simp only [mf, mxm, shf_mul hq0, shf_smul, add_zero, zero_add, shf_sub]
  refine shf_congr hq0 fun P R hP hR => ?_
  have hA := Pw_ne hP a
  have hB := Pw_ne hR a
  have hC := Pw_ne hq0 a
  generalize hg0 : g0 q = g
  generalize hg1 : g1 q = g'
  fin_cases i <;> fin_cases j <;>
  simp [B, rr, cartan, cf, cp, cm, dx, dy, hg0, hg1, Pw_mul, Pw_div, Pw_inv, Pw_pow, Pw_zero,
    Pw_sub hP, Pw_sub hR, Pw_sub hq0] <;> 
  field_simp <;> ring

set_option maxHeartbeats 1000000 in
include hq0 in
theorem mf_xp (i j : Fin 2) (a b : ℤ) :
    mf q i a * mxp q j (b - 1) - q ^ (B i j) • (mf q i (a - 1) * mxp q j b) =
    q ^ (B i j) • (mxp q j (b - 1) * mf q i a) - mxp q j b * mf q i (a - 1) := by
  simp only [mf, mxp, shf_mul hq0, shf_smul, add_zero, zero_add, shf_sub]
  refine shf_congr hq0 fun P R hP hR => ?_
  have hA := Pw_ne hP a
  have hB := Pw_ne hR a
  have hC := Pw_ne hq0 a
  have hA' := Pw_ne hP b
  have hB' := Pw_ne hR b
  have hC' := Pw_ne hq0 b
  generalize hg0 : g0 q = g
  generalize hg1 : g1 q = g'
  fin_cases i <;> fin_cases j <;>
  simp [B, rr, cartan, cf, cp, cm, ck, cl, dx, dy, hg0, hg1, Pw_mul, Pw_div, Pw_inv, Pw_pow, Pw_zero,
    Pw_sub hP, Pw_sub hR, Pw_sub hq0, Pw_add hP, Pw_add hR, Pw_add hq0, Pw_one] <;>
  field_simp <;> ring

set_option maxHeartbeats 1000000 in
include hq0 in
theorem mxm_mxm (i j : Fin 2) (a b : ℤ) :
    mxm q i (a + 1) * mxm q j b - q ^ (-B i j) • (mxm q j b * mxm q i (a + 1)) =
    q ^ (-B i j) • (mxm q i a * mxm q j (b + 1)) - mxm q j (b + 1) * mxm q i a := by
  simp only [mxm, shf_mul hq0, shf_smul, add_comm (dx j) (dx i), add_comm (dy j) (dy i), shf_sub]
  refine shf_congr hq0 fun P R hP hR => ?_
  have hA := Pw_ne hP a
  have hB := Pw_ne hR a
  have hC := Pw_ne hq0 a
  have hA' := Pw_ne hP b
  have hB' := Pw_ne hR b
  have hC' := Pw_ne hq0 b
  generalize hg0 : g0 q = g
  generalize hg1 : g1 q = g'
  fin_cases i <;> fin_cases j <;>
  simp [B, rr, cartan, cf, cp, cm, ck, cl, dx, dy, hg0, hg1, Pw_mul, Pw_div, Pw_inv, Pw_pow, Pw_zero,
    Pw_sub hP, Pw_sub hR, Pw_sub hq0, Pw_add hP, Pw_add hR, Pw_add hq0, Pw_one] <;>
  field_simp <;> ring

set_option maxHeartbeats 1000000 in
include hq0 in
theorem mxp_mxp (i j : Fin 2) (a b : ℤ) :
    mxp q i (a + 1) * mxp q j b - q ^ (B i j) • (mxp q j b * mxp q i (a + 1)) =
    q ^ (B i j) • (mxp q i a * mxp q j (b + 1)) - mxp q j (b + 1) * mxp q i a := by
  simp only [mxp, shf_mul hq0, shf_smul, add_comm (-dx j) (-dx i), add_comm (-dy j) (-dy i), shf_sub]
  refine shf_congr hq0 fun P R hP hR => ?_
  have hA := Pw_ne hP a
  have hB := Pw_ne hR a
  have hC := Pw_ne hq0 a
  have hA' := Pw_ne hP b
  have hB' := Pw_ne hR b
  have hC' := Pw_ne hq0 b
  generalize hg0 : g0 q = g
  generalize hg1 : g1 q = g'
  fin_cases i <;> fin_cases j <;>
  simp [B, rr, cartan, cf, cp, cm, ck, cl, dx, dy, hg0, hg1, Pw_mul, Pw_div, Pw_inv, Pw_pow, Pw_zero,
    Pw_sub hP, Pw_sub hR, Pw_sub hq0, Pw_add hP, Pw_add hR, Pw_add hq0, Pw_one] <;>
  field_simp <;> ring

set_option maxHeartbeats 1000000 in
include hq0 in
theorem mxp_mxm_ne (i j : Fin 2) (hij : i ≠ j) (a b : ℤ) :
    mxp q i a * mxm q j b - mxm q j b * mxp q i a = 0 := by
  simp only [mxp, mxm, shf_mul hq0, shf_smul, add_comm (dx j) (-dx i), add_comm (dy j) (-dy i), shf_sub]
  refine shf_eq_zero hq0 fun P R hP hR => ?_
  have hA := Pw_ne hP a
  have hB := Pw_ne hR a
  have hC := Pw_ne hq0 a
  have hA' := Pw_ne hP b
  have hB' := Pw_ne hR b
  have hC' := Pw_ne hq0 b
  generalize hg0 : g0 q = g
  generalize hg1 : g1 q = g'
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals
    simp [B, rr, cartan, cf, cp, cm, dx, dy, hg0, hg1, Pw_mul, Pw_div, Pw_inv, Pw_pow, Pw_zero,
      Pw_sub hP, Pw_sub hR, Pw_sub hq0, Pw_add hP, Pw_add hR, Pw_add hq0, Pw_one]
    field_simp
    try ring

include hq0 in
theorem mxp_mxm_eq (i : Fin 2) (hqq : qi q i - (qi q i)⁻¹ ≠ 0) (a b : ℤ) :
    mxp q i a * mxm q i b - mxm q i b * mxp q i a = (qi q i - (qi q i)⁻¹)⁻¹ • mf q i (a + b) := by
  simp only [mxp, mxm, mf, shf_mul hq0, shf_smul, add_neg_cancel, neg_add_cancel, shf_sub]
  refine shf_congr hq0 fun P R hP hR => ?_
  have hA := Pw_ne hP a
  have hB := Pw_ne hR a
  have hC := Pw_ne hq0 a
  have hA' := Pw_ne hP b
  have hB' := Pw_ne hR b
  have hC' := Pw_ne hq0 b
  generalize hg0 : g0 q = g
  generalize hg1 : g1 q = g'
  have q0' : qi q 0 = q ^ 2 := by simp [qi, rr]
  have q1' : qi q 1 = q := by simp [qi, rr]
  fin_cases i
  · simp only [Fin.zero_eta, q0'] at hqq ⊢
    simp only [cf, ← mul_assoc, inv_mul_cancel₀ hqq, one_mul]
    simp [cp, cm, dx, dy, hg0, hg1, Pw_mul, Pw_div, Pw_inv, Pw_pow, Pw_zero,
      Pw_add hP, Pw_add hR, Pw_add hq0, Pw_one]
    field_simp
    try ring
  · simp only [Fin.mk_one, q1'] at hqq ⊢
    simp only [cf, ← mul_assoc, inv_mul_cancel₀ hqq, one_mul]
    simp [cp, cm, dx, dy, hg0, hg1, Pw_mul, Pw_div, Pw_inv, Pw_pow, Pw_zero,
      Pw_add hP, Pw_add hR, Pw_add hq0, Pw_one]
    field_simp
    try ring

include hq0 in
theorem mk_xm (i j : Fin 2) (b : ℤ) : mk q i * mxm q j b = q ^ (-B i j) • (mxm q j b * mk q i) := by
  have a := b
  simp only [mk, mxm, shf_mul hq0, shf_smul, add_zero, zero_add]
  refine shf_congr hq0 fun P R hP hR => ?_
  have hA := Pw_ne hP a
  have hB := Pw_ne hR a
  have hC := Pw_ne hq0 a
  have hA' := Pw_ne hP b
  have hB' := Pw_ne hR b
  have hC' := Pw_ne hq0 b
  generalize hg0 : g0 q = g
  generalize hg1 : g1 q = g'
  fin_cases i <;> fin_cases j <;>
  simp [B, rr, cartan, cf, cp, cm, ck, cl, dx, dy, hg0, hg1, Pw_mul, Pw_div, Pw_inv, Pw_pow, Pw_zero,
    Pw_sub hP, Pw_sub hR, Pw_sub hq0, Pw_add hP, Pw_add hR, Pw_add hq0, Pw_one] <;>
  field_simp <;> ring

include hq0 in
theorem mk_xp (i j : Fin 2) (b : ℤ) : mk q i * mxp q j b = q ^ (B i j) • (mxp q j b * mk q i) := by
  have a := b
  simp only [mk, mxp, shf_mul hq0, shf_smul, add_zero, zero_add]
  refine shf_congr hq0 fun P R hP hR => ?_
  have hA := Pw_ne hP a
  have hB := Pw_ne hR a
  have hC := Pw_ne hq0 a
  have hA' := Pw_ne hP b
  have hB' := Pw_ne hR b
  have hC' := Pw_ne hq0 b
  generalize hg0 : g0 q = g
  generalize hg1 : g1 q = g'
  fin_cases i <;> fin_cases j <;>
  simp [B, rr, cartan, cf, cp, cm, ck, cl, dx, dy, hg0, hg1, Pw_mul, Pw_div, Pw_inv, Pw_pow, Pw_zero,
    Pw_sub hP, Pw_sub hR, Pw_sub hq0, Pw_add hP, Pw_add hR, Pw_add hq0, Pw_one] <;>
  field_simp <;> ring

include hq0 in
theorem ml_xm (i j : Fin 2) (b : ℤ) : q ^ (-B i j) • (ml q i * mxm q j b) = mxm q j b * ml q i := by
  have a := b
  simp only [ml, mxm, shf_mul hq0, shf_smul, add_zero, zero_add]
  refine shf_congr hq0 fun P R hP hR => ?_
  have hA := Pw_ne hP a
  have hB := Pw_ne hR a
  have hC := Pw_ne hq0 a
  have hA' := Pw_ne hP b
  have hB' := Pw_ne hR b
  have hC' := Pw_ne hq0 b
  generalize hg0 : g0 q = g
  generalize hg1 : g1 q = g'
  fin_cases i <;> fin_cases j <;>
  simp [B, rr, cartan, cf, cp, cm, ck, cl, dx, dy, hg0, hg1, Pw_mul, Pw_div, Pw_inv, Pw_pow, Pw_zero,
    Pw_sub hP, Pw_sub hR, Pw_sub hq0, Pw_add hP, Pw_add hR, Pw_add hq0, Pw_one] <;>
  field_simp <;> ring

include hq0 in
theorem ml_xp (i j : Fin 2) (b : ℤ) : q ^ (B i j) • (ml q i * mxp q j b) = mxp q j b * ml q i := by
  have a := b
  simp only [ml, mxp, shf_mul hq0, shf_smul, add_zero, zero_add]
  refine shf_congr hq0 fun P R hP hR => ?_
  have hA := Pw_ne hP a
  have hB := Pw_ne hR a
  have hC := Pw_ne hq0 a
  have hA' := Pw_ne hP b
  have hB' := Pw_ne hR b
  have hC' := Pw_ne hq0 b
  generalize hg0 : g0 q = g
  generalize hg1 : g1 q = g'
  fin_cases i <;> fin_cases j <;>
  simp [B, rr, cartan, cf, cp, cm, ck, cl, dx, dy, hg0, hg1, Pw_mul, Pw_div, Pw_inv, Pw_pow, Pw_zero,
    Pw_sub hP, Pw_sub hR, Pw_sub hq0, Pw_add hP, Pw_add hR, Pw_add hq0, Pw_one] <;>
  field_simp <;> ring

include hq0 in
theorem mf_zero (h2 : q ^ 2 - 1 ≠ 0) (h4 : q ^ 4 - 1 ≠ 0) (i : Fin 2) :
    mf q i 0 = mk q i - ml q i := by
  simp only [mk, ml, mf, shf_sub]
  refine shf_congr hq0 fun P R hP hR => ?_
  fin_cases i <;> simp [cf, cp, cm, ck, cl, Pw_zero, g0, g1] <;> field_simp <;> ring

set_option maxHeartbeats 2000000 in
include hq0 in
theorem serre_m0 (a b n : ℤ) : mxm q 0 a * mxm q 0 b * mxm q 1 n
      - (q ^ 2 + (q ^ 2)⁻¹) • (mxm q 0 a * mxm q 1 n * mxm q 0 b)
      + mxm q 1 n * mxm q 0 a * mxm q 0 b = 0 := by
  simp only [mxm, shf_mul hq0, shf_smul, dx, dy, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, add_zero, Int.reduceAdd, shf_sub, shf_add]
  refine shf_eq_zero hq0 fun P R hP hR => ?_
  simp [cp, cm, Pw_mul, Pw_div, Pw_pow]
  field_simp
  try ring

set_option maxHeartbeats 2000000 in
include hq0 in
theorem serre_p0 (a b n : ℤ) : mxp q 0 a * mxp q 0 b * mxp q 1 n
      - (q ^ 2 + (q ^ 2)⁻¹) • (mxp q 0 a * mxp q 1 n * mxp q 0 b)
      + mxp q 1 n * mxp q 0 a * mxp q 0 b = 0 := by
  simp only [mxp, shf_mul hq0, shf_smul, dx, dy, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, add_zero, Int.reduceAdd, Int.reduceNeg, neg_zero, shf_sub, shf_add]
  refine shf_eq_zero hq0 fun P R hP hR => ?_
  have h1 := Pw_ne hq0 a
  have h2 := Pw_ne hq0 b
  have h3 := Pw_ne hq0 n
  generalize hg0 : g0 q = g
  generalize hg1 : g1 q = g'
  simp [cp, cm, Pw_mul, Pw_div, Pw_pow, Pw_inv, hg0, hg1]
  field_simp
  try ring

set_option maxHeartbeats 2000000 in
include hq0 in
theorem serre_m1 (a b c n : ℤ) : mxm q 1 a * mxm q 1 b * mxm q 1 c * mxm q 0 n
      - (q ^ 2 + 1 + (q ^ 2)⁻¹) • (mxm q 1 a * mxm q 1 b * mxm q 0 n * mxm q 1 c)
      + (q ^ 2 + 1 + (q ^ 2)⁻¹) • (mxm q 1 a * mxm q 0 n * mxm q 1 b * mxm q 1 c)
      - mxm q 0 n * mxm q 1 a * mxm q 1 b * mxm q 1 c = 0 := by
  simp only [mxm, shf_mul hq0, shf_smul, dx, dy, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, add_zero, Int.reduceAdd, shf_sub, shf_add]
  refine shf_eq_zero hq0 fun P R hP hR => ?_
  simp [cp, cm, Pw_mul, Pw_div, Pw_pow]
  field_simp
  try ring

set_option maxHeartbeats 2000000 in
include hq0 in
theorem serre_p1 (a b c n : ℤ) : mxp q 1 a * mxp q 1 b * mxp q 1 c * mxp q 0 n
      - (q ^ 2 + 1 + (q ^ 2)⁻¹) • (mxp q 1 a * mxp q 1 b * mxp q 0 n * mxp q 1 c)
      + (q ^ 2 + 1 + (q ^ 2)⁻¹) • (mxp q 1 a * mxp q 0 n * mxp q 1 b * mxp q 1 c)
      - mxp q 0 n * mxp q 1 a * mxp q 1 b * mxp q 1 c = 0 := by
  simp only [mxp, shf_mul hq0, shf_smul, dx, dy, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, add_zero, Int.reduceAdd, Int.reduceNeg, neg_zero, shf_sub, shf_add]
  refine shf_eq_zero hq0 fun P R hP hR => ?_
  have h1 := Pw_ne hq0 a
  have h2 := Pw_ne hq0 b
  have h3 := Pw_ne hq0 c
  have h4 := Pw_ne hq0 n
  generalize hg0 : g0 q = g
  generalize hg1 : g1 q = g'
  simp [cp, cm, Pw_mul, Pw_div, Pw_pow, Pw_inv, hg0, hg1]
  field_simp
  try ring

end model
section basics

variable {q : ℂ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem conv3 (a b : ℕ → Module.End ℂ V) (v : V) (β0 β1 β2 : ℂ) (h0 : b 0 v = β0 • v)
    (h1 : b 1 v = β1 • v) (h2 : b 2 v = β2 • v) (h3 : ∀ k, b (k + 3) v = 0) :
    conv a b 0 v = β0 • a 0 v ∧ conv a b 1 v = β0 • a 1 v + β1 • a 0 v ∧
    ∀ n, conv a b (n + 2) v = β0 • a (n + 2) v + β1 • a (n + 1) v + β2 • a n v := by
  refine ⟨?_, ?_, ?_⟩
  · simp [conv, h0]
  · simp [conv, Finset.sum_range_succ, h0, h1, add_comm]
  · intro n
    have hz : ∑ k ∈ Finset.range n, (a k * b (n + 2 - k)) v = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk' := Finset.mem_range.1 hk
      have : n + 2 - k = (n - 1 - k) + 3 := by omega
      rw [this, Module.End.mul_apply, h3, map_zero]
    have e1 : n + 2 - n = 2 := by omega
    have e2 : n + 2 - (n + 1) = 1 := by omega
    rw [conv, LinearMap.sum_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, hz, e1, e2, Nat.sub_self]
    simp only [Module.End.mul_apply, h0, h1, h2, map_smul, zero_add]
    abel

theorem convAA (a : ℕ → Module.End ℂ V) (s : ℂ) (v : V) (x y : ℂ) (h0 : a 0 v = x • v)
    (h1 : a 1 v = y • v) (hd : ∀ n, 1 < n → a n = 0) :
    conv a (dil s a) 0 v = (x ^ 2) • v ∧ conv a (dil s a) 1 v = ((1 + s) * (x * y)) • v ∧
    conv a (dil s a) 2 v = (s * y ^ 2) • v ∧ ∀ k, conv a (dil s a) (k + 3) v = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [conv, dil, h0, smul_smul, pow_two]
  · simp only [conv, dil, Finset.sum_range_succ, Finset.sum_range_zero, Module.End.mul_apply,
      LinearMap.add_apply, LinearMap.smul_apply, h0, h1, map_smul, smul_smul, LinearMap.zero_apply,
      Nat.sub_zero, Nat.sub_self, zero_add, ← add_smul]
    congr 1; ring
  · simp only [conv, dil, Finset.sum_range_succ, Finset.sum_range_zero, Module.End.mul_apply,
      LinearMap.add_apply, LinearMap.smul_apply, h0, h1, map_smul, smul_smul, LinearMap.zero_apply,
      Nat.sub_zero, Nat.sub_self, zero_add, hd 2 (by norm_num), smul_zero, add_zero, map_zero,
      show 2 - 1 = 1 from rfl]
    congr 1; ring
  · intro k
    rw [conv, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    by_cases h : 1 < j
    · simp [hd j h]
    · have : 1 < k + 3 - j := by omega
      simp [dil, hd _ this]

/-- solution of a three-term recursion -/
noncomputable def sol (β0 β1 β2 : ℂ) (r : ℕ → ℂ) : ℕ → ℂ
  | 0 => r 0 / β0
  | 1 => (r 1 - β1 * (r 0 / β0)) / β0
  | n + 2 => (r (n + 2) - β1 * sol β0 β1 β2 r (n + 1) - β2 * sol β0 β1 β2 r n) / β0

theorem sol_spec (β0 β1 β2 : ℂ) (r : ℕ → ℂ) (hβ : β0 ≠ 0) (a : ℕ → V) (v : V)
    (h0 : β0 • a 0 = r 0 • v) (h1 : β0 • a 1 + β1 • a 0 = r 1 • v)
    (h2 : ∀ n, β0 • a (n + 2) + β1 • a (n + 1) + β2 • a n = r (n + 2) • v) :
    ∀ n, a n = sol β0 β1 β2 r n • v := by
  have key : ∀ (x y : V), β0 • x = y → x = β0⁻¹ • y := by
    intro x y h
    rw [← h, smul_smul, inv_mul_cancel₀ hβ, one_smul]
  have a0 : a 0 = sol β0 β1 β2 r 0 • v := by
    rw [key _ _ h0, smul_smul, sol]; congr 1; field_simp
  have a1 : a 1 = sol β0 β1 β2 r 1 • v := by
    rw [key _ _ (eq_sub_of_add_eq h1), a0, sol, sol]
    rw [smul_smul, ← sub_smul, smul_smul]; congr 1; field_simp
  have : ∀ n, a n = sol β0 β1 β2 r n • v ∧ a (n + 1) = sol β0 β1 β2 r (n + 1) • v := by
    intro n
    induction n with
    | zero => exact ⟨a0, a1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := h2 n
      rw [ih.1, ih.2] at h
      have h' : β0 • a (n + 2) = (r (n + 2) - β1 * sol β0 β1 β2 r (n + 1)
          - β2 * sol β0 β1 β2 r n) • v := by
        rw [sub_smul, sub_smul, ← h, smul_smul, smul_smul]; abel
      rw [show n + 1 + 1 = n + 2 from rfl, key _ _ h', smul_smul, sol]; congr 1; field_simp
  exact fun n => (this n).1

theorem sol_smul (β0 β1 β2 : ℂ) (r r' : ℕ → ℂ) (η : ℂ) (h : ∀ n, r' n = η * r n) :
    ∀ n, sol β0 β1 β2 r' n = η * sol β0 β1 β2 r n := by
  have : ∀ n, sol β0 β1 β2 r' n = η * sol β0 β1 β2 r n ∧
      sol β0 β1 β2 r' (n + 1) = η * sol β0 β1 β2 r (n + 1) := by
    intro n
    induction n with
    | zero => constructor <;> simp only [sol, h] <;> ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 = n + 2 from rfl, sol, sol, ih.1, ih.2, h]; ring
  exact fun n => (this n).1

end basics

/-- right-hand sides for the plus series -/
noncomputable def rp (q : ℂ) (κ : Fin 2 → ℂ) : Fin 2 → ℕ → ℂ
  | 0, 0 => κ 1 ^ 2
  | 0, 1 => -(1 + q ^ 2)
  | 0, 2 => q ^ 2 * (κ 1 ^ 2)⁻¹
  | 0, _ + 3 => 0
  | 1, 0 => κ 0
  | 1, 1 => -(q ^ 2 * (κ 0)⁻¹ + κ 0)
  | 1, 2 => q ^ 2 * (κ 0)⁻¹
  | 1, _ + 3 => 0

/-- right-hand sides for the minus series -/
noncomputable def rm (q : ℂ) (κ : Fin 2 → ℂ) : Fin 2 → ℕ → ℂ
  | 0, 0 => q ^ 2 * (κ 1 ^ 2)⁻¹
  | 0, 1 => -(1 + q ^ 2)
  | 0, 2 => κ 1 ^ 2
  | 0, _ + 3 => 0
  | 1, 0 => q ^ 2 * (κ 0)⁻¹
  | 1, 1 => -(q ^ 2 * (κ 0)⁻¹ + κ 0)
  | 1, 2 => κ 0
  | 1, _ + 3 => 0

/-- eigenvalue of `phi_{i,n}^+` -/
noncomputable def gp (q : ℂ) (κ : Fin 2 → ℂ) (i : Fin 2) : ℕ → ℂ :=
  sol (κ i ^ 2) (-(1 + qi q i ^ 2)) (qi q i ^ 2 * (κ i ^ 2)⁻¹) (rp q κ i)

/-- eigenvalue of `phi_{i,-n}^-` -/
noncomputable def gm (q : ℂ) (κ : Fin 2 → ℂ) (i : Fin 2) : ℕ → ℂ :=
  sol (qi q i ^ 2 * (κ i ^ 2)⁻¹) (-(1 + qi q i ^ 2)) (κ i ^ 2) (rm q κ i)

section desc

variable {q : ℂ} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
variable {V : Type} [AddCommGroup V] [Module ℂ V] {zp : Fin 2 → ℂ} {ρ : Rep q V}
  (D : Descent zp ρ)

include hq0 in
theorem qi_ne (i : Fin 2) : qi q i ≠ 0 := pow_ne_zero _ hq0

include hq0 in
theorem Am_zero' (i : Fin 2) : D.Am i 0 = qi q i • D.Ap i 1 := by
  rw [D.A_match_one, smul_smul, mul_inv_cancel₀ (qi_ne hq0 i), one_smul]

include hq0 in
theorem Am_one' (i : Fin 2) : D.Am i 1 = qi q i • D.Ap i 0 := by
  rw [D.A_match_zero, smul_smul, mul_inv_cancel₀ (qi_ne hq0 i), one_smul]

include hq0 in
theorem Ap_one (i : Fin 2) : D.Ap i 1 = -(D.bp i : Module.End ℂ V) := by
  have h := D.A_norm i
  rw [Am_zero' hq0 D i, D.Ap_zero, mul_smul_comm] at h
  have h2 : (↑(D.bp i)⁻¹ : Module.End ℂ V) * D.Ap i 1 = -1 := by
    have := congrArg (fun t => (qi q i)⁻¹ • t) h
    simpa [smul_smul, inv_mul_cancel₀ (qi_ne hq0 i)] using this
  have := congrArg (fun t => (D.bp i : Module.End ℂ V) * t) h2
  simpa [← mul_assoc] using this

/-- joint eigenvectors of the `A_{i,0}^+` -/
def KEig (κ : Fin 2 → ℂ) (v : V) : Prop := ∀ i, D.Ap i 0 v = κ i • v

variable {κ : Fin 2 → ℂ} (hκ : ∀ i, κ i ≠ 0) {v : V} 

include hq0 hκ in
theorem KEig.one (hv : KEig D κ v) (i : Fin 2) : D.Ap i 1 v = (-(κ i)⁻¹) • v := by
  have h := hv i
  rw [D.Ap_zero] at h
  have h2 := congrArg (D.bp i : Module.End ℂ V) h
  rw [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply, map_smul] at h2
  have h3 : (D.bp i : Module.End ℂ V) v = (κ i)⁻¹ • v := by
    rw [eq_inv_smul_iff₀ (hκ i)]; exact h2.symm
  rw [Ap_one hq0, LinearMap.neg_apply, neg_smul, h3]

include hq0 hκ in
theorem phip_eig (hv : KEig D κ v) (i : Fin 2) (n : ℕ) : ρ.phip i n v = gp q κ i n • v := by
  have h0 := hv
  have h1 := KEig.one hq0 D hκ hv
  have H := fun j => convAA (D.Ap j) (qi q j ^ 2) v (κ j) (-(κ j)⁻¹) (h0 j) (h1 j) (D.Ap_deg j)
  have H' := conv3 (fun k => ρ.phip i k) _ v _ _ _ (H i).1 (H i).2.1 (H i).2.2.1 (H i).2.2.2
  have hi := hκ i
  have q0 : qi q 0 ^ 2 = q ^ 4 := by simp [qi, rr]; ring
  have q1 : qi q 1 ^ 2 = q ^ 2 := by simp [qi, rr]
  have E : ∀ n, conv (fun k => ρ.phip i k) (conv (D.Ap i) (dil (qi q i ^ 2) (D.Ap i))) n v =
      rp q κ i n • v := by
    have h00 := h0 0
    have h01 := h1 0
    have h10 := hκ 0
    have h11 := hκ 1
    fin_cases i
    · intro n
      have := congrArg (fun t => t v) (D.phip_one n)
      simp only [Fin.zero_eta, q0] at this ⊢
      rw [this]
      have H1 := H 1
      rw [q1] at H1
      match n with
      | 0 => rw [H1.1]; simp [rp]
      | 1 => rw [H1.2.1]; simp only [rp]; congr 1; field_simp
      | 2 => rw [H1.2.2.1]; simp only [rp]; congr 1; field_simp
      | n + 3 => rw [H1.2.2.2]; simp [rp]
    · intro n
      have := congrArg (fun t => t v) (D.phip_two n)
      simp only [Fin.mk_one, q1] at this ⊢
      rw [this]
      match n with
      | 0 => simp [rp, shift, dil, h00]
      | 1 => simp only [rp, shift, dil, h00, h01, LinearMap.sub_apply, LinearMap.smul_apply,
               smul_smul, ← sub_smul]; congr 1; ring
      | 2 => simp only [rp, shift, dil, h00, h01, LinearMap.sub_apply, LinearMap.smul_apply,
               smul_smul, ← sub_smul, D.Ap_deg 0 2 (by norm_num), LinearMap.zero_apply, smul_zero,
               zero_sub, ← neg_smul]; congr 1; ring
      | n + 3 => simp [rp, shift, dil, D.Ap_deg 0 (n + 3) (by omega), D.Ap_deg 0 (n + 2) (by omega)]
  refine sol_spec _ _ _ _ (pow_ne_zero 2 (hκ i)) (fun k : ℕ => ρ.phip i k v) v ?_ ?_ ?_ n
  · rw [← E, H'.1]
  · rw [← E, H'.2.1, show -(1 + qi q i ^ 2) = (1 + qi q i ^ 2) * (κ i * -(κ i)⁻¹) by field_simp]
  · intro n
    rw [← E, H'.2.2 n, show -(1 + qi q i ^ 2) = (1 + qi q i ^ 2) * (κ i * -(κ i)⁻¹) by field_simp,
      show qi q i ^ 2 * (κ i ^ 2)⁻¹ = qi q i ^ 2 * (-(κ i)⁻¹) ^ 2 by field_simp]

include hq0 hκ in
theorem phim_eig (hv : KEig D κ v) (i : Fin 2) (n : ℕ) : ρ.phim i (-n) v = gm q κ i n • v := by
  have hQ := qi_ne (q := q) hq0
  have h0 : ∀ j, D.Am j 0 v = (-(qi q j * (κ j)⁻¹)) • v := by
    intro j
    rw [Am_zero' hq0 D, LinearMap.smul_apply, KEig.one hq0 D hκ hv, smul_smul]; congr 1; ring
  have h1 : ∀ j, D.Am j 1 v = (qi q j * κ j) • v := by
    intro j
    rw [Am_one' hq0 D, LinearMap.smul_apply, hv j, smul_smul]
  have H := fun j => convAA (D.Am j) (qi q j ^ 2)⁻¹ v _ _ (h0 j) (h1 j) (D.Am_deg j)
  have H' := conv3 (fun k => ρ.phim i (-k)) _ v _ _ _ (H i).1 (H i).2.1 (H i).2.2.1 (H i).2.2.2
  have hi := hκ i
  have hQi := hQ i
  have q0 : qi q 0 ^ 2 = q ^ 4 := by simp [qi, rr]; ring
  have q1 : qi q 1 ^ 2 = q ^ 2 := by simp [qi, rr]
  have q0' : qi q 0 = q ^ 2 := by simp [qi, rr]
  have q1' : qi q 1 = q := by simp [qi, rr]
  have E : ∀ n, conv (fun k => ρ.phim i (-k)) (conv (D.Am i) (dil (qi q i ^ 2)⁻¹ (D.Am i))) n v =
      rm q κ i n • v := by
    have h00 := h0 0
    have h01 := h1 0
    have h10 := hκ 0
    have h11 := hκ 1
    fin_cases i
    · intro n
      have := congrArg (fun t => t v) (D.phim_one n)
      simp only [Fin.zero_eta, q0] at this ⊢
      rw [this]
      have H1 := H 1
      rw [q1, q1'] at H1
      match n with
      | 0 => rw [H1.1]; simp only [rm]; congr 1; field_simp
      | 1 => rw [H1.2.1]; simp only [rm]; congr 1; field_simp; ring
      | 2 => rw [H1.2.2.1]; simp only [rm]; congr 1; field_simp
      | n + 3 => rw [H1.2.2.2]; simp [rm]
    · intro n
      have := congrArg (fun t => t v) (D.phim_two n)
      simp only [Fin.mk_one, q1] at this ⊢
      rw [this]
      rw [q0'] at h00 h01
      match n with
      | 0 => simp [rm, shift, dil, h00]
      | 1 => simp only [rm, shift, dil, h00, h01, LinearMap.sub_apply, LinearMap.smul_apply,
               smul_smul, ← sub_smul]; congr 1; field_simp; ring
      | 2 => simp only [rm, shift, dil, h00, h01, LinearMap.sub_apply, LinearMap.smul_apply,
               smul_smul, ← sub_smul, D.Am_deg 0 2 (by norm_num), LinearMap.zero_apply, smul_zero,
               sub_zero]; congr 1; field_simp
      | n + 3 => simp [rm, shift, dil, D.Am_deg 0 (n + 3) (by omega), D.Am_deg 0 (n + 2) (by omega)]
  have hne : qi q i ^ 2 * (κ i ^ 2)⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hQi) (inv_ne_zero (pow_ne_zero _ hi))
  have e1 : qi q i ^ 2 * (κ i ^ 2)⁻¹ = (-(qi q i * (κ i)⁻¹)) ^ 2 := by field_simp
  have e2 : -(1 + qi q i ^ 2) = (1 + (qi q i ^ 2)⁻¹) * (-(qi q i * (κ i)⁻¹) * (qi q i * κ i)) := by
    field_simp; ring
  have e3 : κ i ^ 2 = (qi q i ^ 2)⁻¹ * (qi q i * κ i) ^ 2 := by field_simp
  refine sol_spec _ _ _ _ hne (fun k : ℕ => ρ.phim i (-k) v) v ?_ ?_ ?_ n
  · rw [← E, H'.1, e1]
  · rw [← E, H'.2.1, e1, e2]
  · intro n
    rw [← E, H'.2.2 n, e1, e2, ← e3]

end desc
section hw

variable {q : ℂ} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
variable {V : Type} [AddCommGroup V] [Module ℂ V] {zp : Fin 2 → ℂ} {ρ : Rep q V}
  (D : Descent zp ρ)

theorem inv_comm_aux {u : (Module.End ℂ V)ˣ} {x : Module.End ℂ V} {c : ℂ} (hc : c ≠ 0)
    (h : (u : Module.End ℂ V) * x = c • (x * u)) :
    (↑u⁻¹ : Module.End ℂ V) * x = c⁻¹ • (x * (↑u⁻¹ : Module.End ℂ V)) := by
  have h2 : (↑u⁻¹ : Module.End ℂ V) * (u * x) * ↑u⁻¹ = ↑u⁻¹ * (c • (x * u)) * ↑u⁻¹ := by rw [h]
  rw [← mul_assoc, Units.inv_mul, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc,
    Units.mul_inv, mul_one] at h2
  rw [h2, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- raise the i-th coordinate -/
noncomputable def up (q : ℂ) (κ : Fin 2 → ℂ) (i : Fin 2) : Fin 2 → ℂ :=
  fun j => (if j = i then qi q j else 1) * κ j

include hq0 in
theorem KEig.xm {κ : Fin 2 → ℂ} {v : V} (hv : KEig D κ v) (i : Fin 2) (m : ℤ) :
    KEig D (up q κ i) (ρ.xm i m v) := by
  intro j
  have hc : (if j = i then (qi q j)⁻¹ else 1) ≠ 0 := by
    split_ifs
    · exact inv_ne_zero (qi_ne hq0 j)
    · exact one_ne_zero
  have h := congrArg (fun T => T v) (inv_comm_aux hc (D.bp_xm j i m))
  simp only [Module.End.mul_apply, LinearMap.smul_apply] at h
  rw [D.Ap_zero, h, ← D.Ap_zero, hv j, map_smul, smul_smul, up]
  congr 1
  split_ifs <;> simp

include hq0 in
theorem up_ne {κ : Fin 2 → ℂ} (hκ : ∀ i, κ i ≠ 0) (i : Fin 2) : ∀ j, up q κ i j ≠ 0 := by
  intro j
  unfold up
  split_ifs
  · exact mul_ne_zero (qi_ne hq0 j) (hκ j)
  · simpa using hκ j

include hq0 hq in
theorem xm_rec {κ : Fin 2 → ℂ} (hκ : ∀ i, κ i ≠ 0) {v : V} (hv : KEig D κ v) (i : Fin 2) (m : ℤ) :
    ρ.xm i m v = (κ i ^ 2)⁻¹ • ρ.xm i (m - 1) v := by
  have h := congrArg (fun T => T v) (ρ.phip_xm i i 1 m)
  have hu := hv.xm hq0 D i (m - 1)
  have hu' := hv.xm hq0 D i m
  have hκ' := up_ne hq0 hκ i
  have a1 := phip_eig hq0 D hκ hv i 1
  have a0 := phip_eig hq0 D hκ hv i 0
  have b1 := phip_eig hq0 D hκ' hu i 1
  have b0 := phip_eig hq0 D hκ' hu' i 0
  have h2 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (hq 2 (by norm_num))
  have h4 : q ^ 4 - 1 ≠ 0 := sub_ne_zero.2 (hq 4 (by norm_num))
  have h8 : q ^ 8 - 1 ≠ 0 := sub_ne_zero.2 (hq 8 (by norm_num))
  simp only [Nat.cast_one, Nat.cast_zero] at a1 a0 b1 b0
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, sub_self, a1, a0, b1,
    b0, map_smul, smul_smul] at h
  have key : ∀ (A A' C C' : ℂ) (x y : V), A • x - C • y = A' • x - C' • y → C - C' ≠ 0 →
      A - A' = (C - C') * (κ i ^ 2)⁻¹ → y = (κ i ^ 2)⁻¹ • x := by
    intro A A' C C' x y h1 h2 h3
    have : (C - C') • y = (A - A') • x := by
      rw [sub_smul, sub_smul]
      have := h1
      rw [sub_eq_sub_iff_add_eq_add] at this
      rw [sub_eq_sub_iff_add_eq_add, add_comm (C • y), ← this]
    rw [h3, mul_smul] at this
    exact smul_right_injective V h2 this
  have h00 := hκ 0
  have h01 := hκ 1
  refine key _ _ _ _ _ _ h ?_ ?_
  · fin_cases i
    · simp [gp, sol, rp, up, B, rr, cartan, qi]
      have : κ 1 ^ 2 * (1 - q ^ 8) / (κ 0 ^ 2 * q ^ 8) ≠ 0 := by
        apply div_ne_zero (mul_ne_zero (pow_ne_zero _ h01) _) (mul_ne_zero (pow_ne_zero _ h00) (pow_ne_zero _ hq0))
        rw [← neg_sub]; exact neg_ne_zero.2 h8
      convert this using 1
      field_simp
    · simp [gp, sol, rp, up, B, rr, cartan, qi]
      have : κ 0 * (1 - q ^ 4) / (κ 1 ^ 2 * q ^ 4) ≠ 0 := by
        apply div_ne_zero (mul_ne_zero h00 _) (mul_ne_zero (pow_ne_zero _ h01) (pow_ne_zero _ hq0))
        rw [← neg_sub]; exact neg_ne_zero.2 h4
      convert this using 1
      field_simp
  · fin_cases i
    · simp [gp, sol, rp, up, B, rr, cartan, qi]
      field_simp
      try ring
    · simp [gp, sol, rp, up, B, rr, cartan, qi]
      field_simp
      try ring

/-- eigenvalue of `phi_{i,m}^+`, `m` an integer -/
noncomputable def gpz (q : ℂ) (κ : Fin 2 → ℂ) (i : Fin 2) (m : ℤ) : ℂ :=
  if 0 ≤ m then gp q κ i m.toNat else 0

noncomputable def gmz (q : ℂ) (κ : Fin 2 → ℂ) (i : Fin 2) (m : ℤ) : ℂ :=
  if m ≤ 0 then gm q κ i (-m).toNat else 0

include hq0 in
theorem phip_eigz {κ : Fin 2 → ℂ} (hκ : ∀ i, κ i ≠ 0) {v : V} (hv : KEig D κ v) (i : Fin 2) (m : ℤ) :
    ρ.phip i m v = gpz q κ i m • v := by
  unfold gpz
  split_ifs with h
  · have := phip_eig hq0 D hκ hv i m.toNat
    rwa [Int.toNat_of_nonneg h] at this
  · rw [ρ.phip_neg i m (not_le.1 h)]; simp

include hq0 in
theorem phim_eigz {κ : Fin 2 → ℂ} (hκ : ∀ i, κ i ≠ 0) {v : V} (hv : KEig D κ v) (i : Fin 2) (m : ℤ) :
    ρ.phim i m v = gmz q κ i m • v := by
  unfold gmz
  split_ifs with h
  · have := phim_eig hq0 D hκ hv i (-m).toNat
    rwa [Int.toNat_of_nonneg (by omega), neg_neg] at this
  · rw [ρ.phim_pos i m (not_le.1 h)]; simp

include hq0 hq in
theorem qq_ne (i : Fin 2) : qi q i - (qi q i)⁻¹ ≠ 0 := by
  have h2 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (hq 2 (by norm_num))
  have h4 : q ^ 4 - 1 ≠ 0 := sub_ne_zero.2 (hq 4 (by norm_num))
  fin_cases i
  · have : (q ^ 4 - 1) / q ^ 2 ≠ 0 := div_ne_zero h4 (pow_ne_zero _ hq0)
    convert this using 1
    simp [qi, rr]; field_simp
  · have : (q ^ 2 - 1) / q ≠ 0 := div_ne_zero h2 hq0
    convert this using 1
    simp [qi, rr]; field_simp

include hq0 hq in
theorem Phi_rec {κ : Fin 2 → ℂ} (hκ : ∀ i, κ i ≠ 0) {v : V} (hv0 : v ≠ 0) (hv : KEig D κ v)
    (hx : ∀ i m, ρ.xp i m v = 0) (i : Fin 2) (m : ℤ) :
    gpz q κ i m - gmz q κ i m = (κ i ^ 2)⁻¹ * (gpz q κ i (m - 1) - gmz q κ i (m - 1)) := by
  have hc := inv_ne_zero (qq_ne hq0 hq i)
  have H : ∀ n, ρ.xp i 0 (ρ.xm i n v) = ((qi q i - (qi q i)⁻¹)⁻¹ * (gpz q κ i n - gmz q κ i n)) • v := by
    intro n
    have h := congrArg (fun T => T v) (ρ.xp_xm i i 0 n)
    simp only [if_true, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, hx, map_zero,
      sub_zero, zero_add, phip_eigz hq0 D hκ hv, phim_eigz hq0 D hκ hv] at h
    rw [h, ← sub_smul, smul_smul]
  have h1 := H m
  rw [xm_rec hq0 hq D hκ hv i m, map_smul, H (m - 1), smul_smul] at h1
  have h2 := smul_left_injective ℂ hv0 h1
  apply mul_left_cancel₀ hc
  rw [← h2]; ring

include hq0 hq in
theorem kappa_cases {κ : Fin 2 → ℂ} (hκ : ∀ i, κ i ≠ 0) {v : V} (hv0 : v ≠ 0) (hv : KEig D κ v)
    (hx : ∀ i m, ρ.xp i m v = 0) :
    κ 1 ^ 2 = q ^ 2 ∧ (κ 0 ^ 2 = q ^ 6 ∨ κ 0 ^ 2 = q ^ 4) := by
  have h00 := hκ 0
  have h01 := hκ 1
  have h1 := Phi_rec hq0 hq D hκ hv0 hv hx 1 2
  have h0 := Phi_rec hq0 hq D hκ hv0 hv hx 0 2
  have h2 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (hq 2 (by norm_num))
  have h4 : q ^ 4 - 1 ≠ 0 := sub_ne_zero.2 (hq 4 (by norm_num))
  have e1 : (κ 1 ^ 2 - q ^ 2) * (κ 0 ^ 2 - κ 1 ^ 2) = 0 := by
    simp [gpz, gmz, gp, sol, rp, qi, rr] at h1
    field_simp at h1
    apply mul_left_cancel₀ (pow_ne_zero 2 hq0)
    linear_combination -h1
  have e0 : (κ 0 ^ 2 - q ^ 4 * κ 1 ^ 2) * (κ 0 ^ 2 - q ^ 2 * κ 1 ^ 2) = 0 := by
    simp [gpz, gmz, gp, sol, rp, qi, rr] at h0
    field_simp at h0
    apply mul_left_cancel₀ (pow_ne_zero 2 hq0)
    linear_combination h0
  rcases mul_eq_zero.1 e1 with h | h
  · have h' := sub_eq_zero.1 h
    refine ⟨h', ?_⟩
    rw [h'] at e0
    rcases mul_eq_zero.1 e0 with h | h
    · left; linear_combination h
    · right; linear_combination h
  · exfalso
    have h' := sub_eq_zero.1 h
    rw [h'] at e0
    have : κ 1 ^ 4 * (q ^ 4 - 1) * (q ^ 2 - 1) = 0 := by linear_combination e0
    simp [h01, h2, h4] at this

end hw
section labels

open Polynomial

noncomputable def M1 : Mon := Z 0 0 - Z 0 6 - Z 1 2 + Z 1 4
noncomputable def M2 : Mon := Z 0 2 - Z 0 4

theorem prod_M1 {α : Type} [CommMonoid α] (F : Fin 2 × ℤ → ℤ → α) (hF : ∀ x, F x 0 = 1) :
    M1.prod F = F (0, 0) 1 * (F (0, 6) (-1) * (F (1, 2) (-1) * F (1, 4) 1)) := by
  rw [Finsupp.prod_of_support_subset M1 (s := {(0, 0), (0, 6), (1, 2), (1, 4)}) _ F
    (fun x _ => hF x)]
  · simp [M1, Z, Finsupp.single_apply]
  · intro x hx
    by_contra h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    apply Finsupp.mem_support_iff.1 hx
    simp [M1, Z, Finsupp.single_apply, Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2]

theorem prod_M2 {α : Type} [CommMonoid α] (F : Fin 2 × ℤ → ℤ → α) (hF : ∀ x, F x 0 = 1) :
    M2.prod F = F (0, 2) 1 * F (0, 4) (-1) := by
  rw [Finsupp.prod_of_support_subset M2 (s := {(0, 2), (0, 4)}) _ F
    (fun x _ => hF x)]
  · simp [M2, Z, Finsupp.single_apply]
  · intro x hx
    by_contra h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    apply Finsupp.mem_support_iff.1 hx
    simp [M2, Z, Finsupp.single_apply, Ne.symm h.1, Ne.symm h.2]

theorem wt_add (M N : Mon) (i : Fin 2) : wt (M + N) i = wt M i + wt N i := by
  unfold wt
  apply Finsupp.sum_add_index' <;> intros <;> split_ifs <;> simp

theorem wt_neg (M : Mon) (i : Fin 2) : wt (-M) i = -wt M i := by
  have h := wt_add M (-M) i
  rw [add_neg_cancel] at h
  have h0 : wt 0 i = 0 := by simp [wt]
  omega

theorem wt_Z (j : Fin 2) (m : ℤ) (i : Fin 2) : wt (Z j m) i = if j = i then 1 else 0 := by
  unfold wt Z
  rw [Finsupp.sum_single_index] <;> simp

theorem M1_mem : M1 ∈ chiL := by simp [chiL, M1]
theorem M2_mem : M2 ∈ chiL := by simp [chiL, M2]
theorem wt_M1 (i : Fin 2) : wt M1 i = 0 := by
  simp only [M1, sub_eq_add_neg, wt_add, wt_neg, wt_Z]; fin_cases i <;> simp
theorem wt_M2 (i : Fin 2) : wt M2 i = 0 := by
  simp only [M2, sub_eq_add_neg, wt_add, wt_neg, wt_Z]; fin_cases i <;> simp

theorem M1_ne_M2 : M1 ≠ M2 := by
  intro h
  have := DFunLike.congr_fun h (0, 0)
  simp [M1, M2, Z, Finsupp.single_apply] at this

theorem chi_zero {M : Mon} (h : M ∈ chiL) (hw : ∀ i, wt M i = 0) : M = M1 ∨ M = M2 := by
  have h0 := hw 0
  have h1 := hw 1
  simp only [chiL, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h | h | h | h <;> subst h
  · simp [wt_Z] at h1
  · simp [wt_add, wt_neg, wt_Z] at h1
  · exact Or.inl rfl
  · exact Or.inr rfl
  · simp [sub_eq_add_neg, wt_add, wt_neg, wt_Z] at h1
  · simp [wt_neg, wt_Z] at h1

theorem lab {V : Type} [AddCommGroup V] [Module ℂ V] (φ : ℤ → Module.End ℂ V) (P : ℤ → ℂ) (v : V)
    (hφ : ∀ n, φ n v = P n • v) (a b c : ℂ) (ha : a ≠ 0)
    (hP : ∀ n, P n - a * P (n - 1) = if n = 0 then c else if n = 1 then -(c * b) else 0) (n : ℤ) :
    ∑ k ∈ Finset.range ((1 - C a * X : ℂ[X]).natDegree + 1),
      (1 - C a * X : ℂ[X]).coeff k • φ (n - k) v =
      (if 0 ≤ n then c * (1 - C b * X : ℂ[X]).coeff n.toNat else 0) • v := by
  have hd : (1 - C a * X : ℂ[X]).natDegree = 1 := by
    have : (1 - C a * X : ℂ[X]) = C (-a) * X + C 1 := by simp; ring
    rw [this, natDegree_linear (neg_ne_zero.2 ha)]
  have h0 : (1 - C a * X : ℂ[X]).coeff 0 = 1 := by simp
  have h1 : (1 - C a * X : ℂ[X]).coeff 1 = -a := by simp [coeff_one]
  rw [hd, Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
  simp only [hφ, Nat.cast_zero, Nat.cast_one, sub_zero, smul_smul, ← add_smul]
  congr 1
  have h := hP n
  rw [show 1 * P n + -a * P (n - 1) = P n - a * P (n - 1) by ring, h]
  by_cases h2 : n = 0
  · subst h2; simp
  by_cases h3 : n = 1
  · subst h3; simp [coeff_one]
  rw [if_neg h2, if_neg h3]
  split_ifs with h4
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n.toNat = k + 2 := ⟨n.toNat - 2, by omega⟩
    rw [hk]; simp [coeff_one, coeff_X]
  · rfl

theorem lab0 {V : Type} [AddCommGroup V] [Module ℂ V] (φ : ℤ → Module.End ℂ V) (P : ℤ → ℂ) (v : V)
    (hφ : ∀ n, φ n v = P n • v) (c : ℂ)
    (hP : ∀ n, P n = if n = 0 then c else 0) (n : ℤ) :
    ∑ k ∈ Finset.range ((1 : ℂ[X]).natDegree + 1), (1 : ℂ[X]).coeff k • φ (n - k) v =
      (if 0 ≤ n then c * (1 : ℂ[X]).coeff n.toNat else 0) • v := by
  rw [natDegree_one, Finset.sum_range_one]
  simp only [hφ, hP, Nat.cast_zero, sub_zero, coeff_one_zero, one_smul]
  congr 1
  by_cases h2 : n = 0
  · subst h2; simp
  rw [if_neg h2]
  split_ifs with h4
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n.toNat = k + 1 := ⟨n.toNat - 1, by omega⟩
    rw [hk]; simp [coeff_one]
  · rfl

/-- from the recursion for the difference to the recursions for both series -/
theorem tele (P M : ℤ → ℂ) (α : ℂ) (hP : ∀ n, n < 0 → P n = 0) (hM : ∀ n, 0 < n → M n = 0)
    (h : ∀ n, P n - M n = α * (P (n - 1) - M (n - 1))) :
    (∀ n, P n - α * P (n - 1) = if n = 0 then P 0 else if n = 1 then P 1 - α * P 0 else 0) ∧
    (∀ n, M n - α * M (n - 1) = if n = 0 then P 0 else if n = 1 then P 1 - α * P 0 else 0) := by
  constructor <;> intro n <;> have hn := h n
  · by_cases h2 : n = 0
    · subst h2; simp [hP]
    by_cases h3 : n = 1
    · subst h3; simp
    rw [if_neg h2, if_neg h3]
    rcases lt_or_ge n 0 with h4 | h4
    · rw [hP n h4, hP (n - 1) (by omega)]; ring
    · rw [hM n (by omega), hM (n - 1) (by omega)] at hn; linear_combination hn
  · by_cases h2 : n = 0
    · subst h2; rw [hP (0 - 1) (by norm_num)] at hn; simp only [if_true]; linear_combination -hn
    by_cases h3 : n = 1
    · subst h3; rw [hM 1 (by norm_num)] at hn ⊢; simp only [sub_self] at hn ⊢
      simp only [one_ne_zero, if_false, if_true]; linear_combination -hn
    rw [if_neg h2, if_neg h3]
    rcases lt_or_ge n 0 with h4 | h4
    · rw [hP n h4, hP (n - 1) (by omega)] at hn; linear_combination -hn
    · rw [hM n (by omega), hM (n - 1) (by omega)]; ring

theorem tele0 (P M : ℤ → ℂ) (α : ℂ) (hα : α ≠ 0) (hP : ∀ n, n < 0 → P n = 0)
    (hM : ∀ n, 0 < n → M n = 0)
    (h : ∀ n, P n - M n = α * (P (n - 1) - M (n - 1))) (h1 : P 1 = 0) :
    (∀ n, P n = if n = 0 then P 0 else 0) ∧ (∀ n, M n = if n = 0 then P 0 else 0) := by
  have up : ∀ k : ℕ, P (k + 1) = 0 := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      have := h (k + 2)
      rw [hM _ (by omega), hM _ (by omega), show (k : ℤ) + 2 - 1 = k + 1 by ring, ih] at this
      push_cast
      rw [show (k : ℤ) + 1 + 1 = k + 2 by ring]
      linear_combination this
  have h0 : M 0 = P 0 := by
    have := h 1
    rw [h1, hM 1 (by norm_num), sub_self 1] at this
    have h3 : α * (P 0 - M 0) = 0 := by linear_combination -this
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 hα
    · linear_combination -h4
  have dn : ∀ k : ℕ, M (-k - 1) = 0 := by
    intro k
    induction k with
    | zero =>
      have := h 0
      rw [h0, hP (0 - 1) (by norm_num)] at this
      have h3 : α * M (0 - 1) = 0 := by linear_combination this
      simpa [hα] using h3
    | succ k ih =>
      have := h (-k - 1)
      rw [ih, hP _ (by omega), hP _ (by omega)] at this
      have h3 : α * M (-k - 1 - 1) = 0 := by linear_combination this
      push_cast
      rw [show -((k : ℤ) + 1) - 1 = -k - 1 - 1 by ring]
      simpa [hα] using h3
  constructor <;> intro n
  · by_cases h2 : n = 0
    · simp [h2]
    rw [if_neg h2]
    rcases lt_or_ge n 0 with h4 | h4
    · exact hP n h4
    · have := up (n - 1).toNat
      rwa [Int.toNat_of_nonneg (by omega), sub_add_cancel] at this
  · by_cases h2 : n = 0
    · simp [h2, h0]
    rw [if_neg h2]
    rcases lt_or_ge n 0 with h4 | h4
    · have := dn (-n - 1).toNat
      rwa [Int.toNat_of_nonneg (by omega), show -(-n - 1) - 1 = n by ring] at this
    · exact hM n (by omega)

variable {q : ℂ} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
variable {V : Type} [AddCommGroup V] [Module ℂ V] {zp : Fin 2 → ℂ} {ρ : Rep q V}
  (D : Descent zp ρ)

theorem gpz_neg (κ : Fin 2 → ℂ) (i : Fin 2) (n : ℤ) (h : n < 0) : gpz q κ i n = 0 := by
  simp [gpz, not_le.2 h]
theorem gmz_pos (κ : Fin 2 → ℂ) (i : Fin 2) (n : ℤ) (h : 0 < n) : gmz q κ i n = 0 := by
  simp [gmz, not_le.2 h]

include hq0 hq in
theorem label1 {κ : Fin 2 → ℂ} (hκ : ∀ i, κ i ≠ 0) {v : V} (hv0 : v ≠ 0) (hv : KEig D κ v)
    (hx : ∀ i m, ρ.xp i m v = 0) (h1 : κ 1 ^ 2 = q ^ 2) (h0 : κ 0 ^ 2 = q ^ 6) :
    HasLWeight ρ M1 := by
  have n0 : numer q M1 0 = 1 - C 1 * X := by
    unfold numer; rw [prod_M1 _ (by intro x; simp)]; simp
  have d0 : denom q M1 0 = 1 - C ((κ 0 ^ 2)⁻¹) * X := by
    unfold denom; rw [prod_M1 _ (by intro x; simp), h0]; simp <;> try norm_cast
  have n1 : numer q M1 1 = 1 - C ((q ^ 4)⁻¹) * X := by
    unfold numer; rw [prod_M1 _ (by intro x; simp)]; simp <;> try norm_cast
  have d1 : denom q M1 1 = 1 - C ((κ 1 ^ 2)⁻¹) * X := by
    unfold denom; rw [prod_M1 _ (by intro x; simp), h1]; simp <;> try norm_cast
  have h00 := hκ 0
  have h01 := hκ 1
  have T := fun i => tele (gpz q κ i) (gmz q κ i) _ (gpz_neg κ i) (gmz_pos κ i)
    (Phi_rec hq0 hq D hκ hv0 hv hx i)
  have b0 : gpz q κ 0 1 - (κ 0 ^ 2)⁻¹ * gpz q κ 0 0 = -(gpz q κ 0 0 * 1) := by
    simp [gpz, gp, sol, rp, qi, rr, h0, h1]; field_simp; ring
  have b1 : gpz q κ 1 1 - (κ 1 ^ 2)⁻¹ * gpz q κ 1 0 = -(gpz q κ 1 0 * (q ^ 4)⁻¹) := by
    simp [gpz, gp, sol, rp, qi, rr, h1]; field_simp; linear_combination h0
  refine ⟨v, hv0, hx, fun i => gpz q κ i 0, ?_, ?_, ?_⟩
  · intro i
    rw [prod_M1 _ (by intro x; simp)]
    fin_cases i
    · simp [gpz, gp, sol, rp, phiZ, h0, h1]; norm_cast; field_simp
    · simp [gpz, gp, sol, rp, phiZ, h1]; norm_cast; field_simp; linear_combination h0
  · intro i n
    have t := (T i).1
    fin_cases i
    · simp only [Fin.zero_eta] at t ⊢
      rw [d0, n0]
      exact lab _ _ v (phip_eigz hq0 D hκ hv 0) _ _ _ (inv_ne_zero (pow_ne_zero _ h00))
        (by rw [← b0]; exact t) n
    · simp only [Fin.mk_one] at t ⊢
      rw [d1, n1]
      exact lab _ _ v (phip_eigz hq0 D hκ hv 1) _ _ _ (inv_ne_zero (pow_ne_zero _ h01))
        (by rw [← b1]; exact t) n
  · intro i n
    have t := (T i).2
    fin_cases i
    · simp only [Fin.zero_eta] at t ⊢
      rw [d0, n0]
      exact lab _ _ v (phim_eigz hq0 D hκ hv 0) _ _ _ (inv_ne_zero (pow_ne_zero _ h00))
        (by rw [← b0]; exact t) n
    · simp only [Fin.mk_one] at t ⊢
      rw [d1, n1]
      exact lab _ _ v (phim_eigz hq0 D hκ hv 1) _ _ _ (inv_ne_zero (pow_ne_zero _ h01))
        (by rw [← b1]; exact t) n

include hq0 hq in
theorem label2 {κ : Fin 2 → ℂ} (hκ : ∀ i, κ i ≠ 0) {v : V} (hv0 : v ≠ 0) (hv : KEig D κ v)
    (hx : ∀ i m, ρ.xp i m v = 0) (h1 : κ 1 ^ 2 = q ^ 2) (h0 : κ 0 ^ 2 = q ^ 4) :
    HasLWeight ρ M2 := by
  have n0 : numer q M2 0 = 1 - C ((q ^ 2)⁻¹) * X := by
    unfold numer; rw [prod_M2 _ (by intro x; simp)]; simp <;> try norm_cast
  have d0 : denom q M2 0 = 1 - C ((κ 0 ^ 2)⁻¹) * X := by
    unfold denom; rw [prod_M2 _ (by intro x; simp), h0]; simp <;> try norm_cast
  have n1 : numer q M2 1 = 1 := by
    unfold numer; rw [prod_M2 _ (by intro x; simp)]; simp
  have d1 : denom q M2 1 = 1 := by
    unfold denom; rw [prod_M2 _ (by intro x; simp)]; simp
  have h00 := hκ 0
  have h01 := hκ 1
  have T := tele (gpz q κ 0) (gmz q κ 0) _ (gpz_neg κ 0) (gmz_pos κ 0)
    (Phi_rec hq0 hq D hκ hv0 hv hx 0)
  have b0 : gpz q κ 0 1 - (κ 0 ^ 2)⁻¹ * gpz q κ 0 0 = -(gpz q κ 0 0 * (q ^ 2)⁻¹) := by
    simp [gpz, gp, sol, rp, qi, rr, h0, h1]; field_simp; ring
  have b1 : gpz q κ 1 1 = 0 := by
    simp [gpz, gp, sol, rp, qi, rr, h1]; field_simp; left; linear_combination h0
  have T1 := tele0 (gpz q κ 1) (gmz q κ 1) _ (inv_ne_zero (pow_ne_zero 2 h01)) (gpz_neg κ 1)
    (gmz_pos κ 1) (Phi_rec hq0 hq D hκ hv0 hv hx 1) b1
  refine ⟨v, hv0, hx, fun i => gpz q κ i 0, ?_, ?_, ?_⟩
  · intro i
    rw [prod_M2 _ (by intro x; simp)]
    fin_cases i
    · simp [gpz, gp, sol, rp, phiZ, h0, h1]; norm_cast; field_simp
    · have e : gpz q κ 1 0 = κ 0 / κ 1 ^ 2 := by simp [gpz, gp, sol, rp]
      simp only [Fin.mk_one, e, div_pow, h0, h1]; simp [phiZ]; field_simp
  · intro i n
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [d0, n0]
      exact lab _ _ v (phip_eigz hq0 D hκ hv 0) _ _ _ (inv_ne_zero (pow_ne_zero _ h00))
        (by rw [← b0]; exact T.1) n
    · simp only [Fin.mk_one]
      rw [d1, n1]
      exact lab0 _ _ v (phip_eigz hq0 D hκ hv 1) _ T1.1 n
  · intro i n
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [d0, n0]
      exact lab _ _ v (phim_eigz hq0 D hκ hv 0) _ _ _ (inv_ne_zero (pow_ne_zero _ h00))
        (by rw [← b0]; exact T.2) n
    · simp only [Fin.mk_one]
      rw [d1, n1]
      exact lab0 _ _ v (phim_eigz hq0 D hκ hv 1) _ T1.2 n

theorem zero_coef {a : ℤ → Module.End ℂ V} {v : V} {c : ℂ} {N Dn : ℂ[X]} (ha : ∀ m, m < 0 → a m = 0)
    (hN : N.coeff 0 = 1) (hD : Dn.coeff 0 = 1)
    (h : ∀ n : ℤ, ∑ k ∈ Finset.range (Dn.natDegree + 1), Dn.coeff k • a (n - k) v =
        (if 0 ≤ n then c * N.coeff n.toNat else 0) • v) : a 0 v = c • v := by
  have h0 := h 0
  rw [Finset.sum_range_succ', Finset.sum_eq_zero] at h0
  · simpa [hN, hD] using h0
  · intro k _
    rw [ha _ (by push_cast; omega)]; simp

theorem numer_zero (M : Mon) (i : Fin 2) : (numer q M i).coeff 0 = 1 := by
  unfold numer
  rw [Finsupp.prod, coeff_zero_prod]
  apply Finset.prod_eq_one
  intro x _
  split_ifs <;> simp [coeff_zero_eq_eval_zero]

theorem denom_zero (M : Mon) (i : Fin 2) : (denom q M i).coeff 0 = 1 := by
  unfold denom
  rw [Finsupp.prod, coeff_zero_prod]
  apply Finset.prod_eq_one
  intro x _
  split_ifs <;> simp [coeff_zero_eq_eval_zero]

include hq0 in
theorem label_wt {M : Mon} (h : HasLWeight ρ M) : ∃ v : V, v ≠ 0 ∧ (∀ i m, ρ.xp i m v = 0) ∧
    ∃ ω : Fin 2 → ℂˣ, v ∈ wtp ρ ω ∧ ∀ i, (ω i : ℂ) ^ 2 =
      (M.prod fun x e => if x.1 = i then (-q ^ x.2) ^ e else 1) * phiZ q i := by
  obtain ⟨v, hv, hx, c, hc, hp, -⟩ := h
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h0
    have := hc i
    rw [h0, zero_pow two_ne_zero, eq_comm, mul_eq_zero] at this
    rcases this with h1 | h1
    · rw [Finsupp.prod, Finset.prod_eq_zero_iff] at h1
      obtain ⟨x, -, hx⟩ := h1
      split_ifs at hx
      · exact zpow_ne_zero _ (neg_ne_zero.2 (zpow_ne_zero _ hq0)) hx
      · exact one_ne_zero hx
    · fin_cases i <;> simp [phiZ, hq0] at h1
  refine ⟨v, hv, hx, fun i => Units.mk0 (c i) (hc0 i), ?_, fun i => hc i⟩
  simp only [wtp, Submodule.mem_iInf, Module.End.mem_eigenspace_iff, Units.val_mk0]
  exact fun i => zero_coef (ρ.phip_neg i) (numer_zero M i) (denom_zero M i) (hp i)

end labels
section words

variable {q : ℂ} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

include hq0 hq in
theorem qpow_inj {m n : ℕ} (h : q ^ m = q ^ n) : m = n := by
  have key : ∀ a b : ℕ, a < b → q ^ a = q ^ b → False := by
    intro a b hab h
    apply hq (b - a) (by omega)
    have : q ^ b = q ^ a * q ^ (b - a) := by rw [← pow_add]; congr 1; omega
    rw [this] at h
    exact (mul_eq_left₀ (pow_ne_zero a hq0)).1 h.symm
  rcases lt_trichotomy m n with h1 | h1 | h1
  · exact (key _ _ h1 h).elim
  · exact h1
  · exact (key _ _ h1 h.symm).elim

theorem one_op {V : Type} [AddCommGroup V] [Module ℂ V] (W : Submodule ℂ V)
    [FiniteDimensional ℂ W] (hW : W ≠ ⊥) (f : Module.End ℂ V) (hf : ∀ w ∈ W, f w ∈ W) :
    ∃ v ∈ W, v ≠ 0 ∧ ∃ a : ℂ, f v = a • v := by
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (f.restrict hf)
  obtain ⟨w, hw⟩ := ha.exists_hasEigenvector
  refine ⟨w, w.2, fun h => hw.2 (Subtype.ext h), a, ?_⟩
  have := congrArg Subtype.val hw.apply_eq_smul
  simpa using this

variable {V : Type} [AddCommGroup V] [Module ℂ V] {zp : Fin 2 → ℂ} {ρ : Rep q V}
  (D : Descent zp ρ)

theorem mem_wtp {ω : Fin 2 → ℂˣ} {v : V} : v ∈ wtp ρ ω ↔ ∀ i, ρ.phip i 0 v = (ω i : ℂ) • v := by
  simp [wtp, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

include hq0 in
theorem Keig_exists (hO : InO ρ) {v : V} (hv : v ≠ 0) (hx : ∀ i m, ρ.xp i m v = 0)
    {ω : Fin 2 → ℂˣ} (hω : v ∈ wtp ρ ω) :
    ∃ (w : V) (κ : Fin 2 → ℂ), w ≠ 0 ∧ (∀ i m, ρ.xp i m w = 0) ∧ w ∈ wtp ρ ω ∧ KEig D κ w ∧
      ∀ i, κ i ≠ 0 := by
  let H : Submodule ℂ V := wtp ρ ω ⊓ ⨅ i, ⨅ m, LinearMap.ker (ρ.xp i m)
  have mH : ∀ w, w ∈ H ↔ w ∈ wtp ρ ω ∧ ∀ i m, ρ.xp i m w = 0 := by
    intro w; simp [H, Submodule.mem_iInf]
  haveI := hO.2.2.1 ω
  haveI : FiniteDimensional ℂ H := Submodule.finiteDimensional_of_le inf_le_left
  have hH : H ≠ ⊥ := fun h => hv ((Submodule.eq_bot_iff _).1 h v ((mH v).2 ⟨hω, hx⟩))
  have pres : ∀ j, ∀ w ∈ H, D.Ap j 0 w ∈ H := by
    intro j w hw
    rw [mH] at hw ⊢
    rw [D.Ap_zero]
    constructor
    · rw [mem_wtp] at hw ⊢
      intro i
      have hc := ((D.b_phi j i 0).1).units_inv_left
      have := congrArg (fun T => T w) hc.eq
      simp only [Module.End.mul_apply] at this
      rw [← this, hw.1 i, map_smul]
    · intro i m
      have hc : (if j = i then (qi q j) else 1) ≠ 0 := by
        split_ifs
        · exact (qi_ne hq0 j)
        · exact one_ne_zero
      have h := congrArg (fun T => T w) (inv_comm_aux hc (D.bp_xp j i m))
      simp only [Module.End.mul_apply, LinearMap.smul_apply, hw.2, map_zero] at h
      exact (smul_eq_zero.1 h.symm).resolve_left (inv_ne_zero hc)
  obtain ⟨w, hw, hw0, a, ha⟩ := one_op H hH _ (pres 0)
  let H' : Submodule ℂ V := H ⊓ (D.Ap 0 0).eigenspace a
  haveI : FiniteDimensional ℂ H' := Submodule.finiteDimensional_of_le inf_le_left
  have hH' : H' ≠ ⊥ := fun h => hw0 ((Submodule.eq_bot_iff _).1 h w
    ⟨hw, Module.End.mem_eigenspace_iff.2 ha⟩)
  have comm : Commute (D.Ap 0 0) (D.Ap 1 0) := by
    rw [D.Ap_zero, D.Ap_zero]
    have := (D.b_comm 0 1).1
    have h2 := (this.inv_inv).eq
    exact congrArg Units.val h2
  obtain ⟨u, hu, hu0, b, hb⟩ := one_op H' hH' (D.Ap 1 0) (by
    intro w hw
    refine ⟨pres 1 w hw.1, ?_⟩
    have h1 := Module.End.mem_eigenspace_iff.1 hw.2
    apply Module.End.mem_eigenspace_iff.2
    have := congrArg (fun T => T w) comm.eq
    simp only [Module.End.mul_apply] at this
    rw [this, h1, map_smul])
  have hua := Module.End.mem_eigenspace_iff.1 hu.2
  have huH := (mH u).1 hu.1
  refine ⟨u, ![a, b], hu0, huH.2, huH.1, ?_, ?_⟩
  · intro i; fin_cases i
    · simpa using hua
    · simpa using hb
  · have inj : ∀ i, D.Ap i 0 u ≠ 0 := by
      intro i h
      rw [D.Ap_zero] at h
      have := congrArg (D.bp i : Module.End ℂ V) h
      rw [← Module.End.mul_apply, Units.mul_inv] at this
      exact hu0 (by simpa using this)
    intro i; fin_cases i
    · intro h; apply inj 0; have h' : a = 0 := h; rw [hua, h', zero_smul]
    · intro h; apply inj 1; have h' : b = 0 := h; rw [hb, h', zero_smul]

/-- the weight raised by `n` -/
noncomputable def rais (q : ℂ) (hq0 : q ≠ 0) (ω : Fin 2 → ℂˣ) (j : Fin 2) : Fin 2 → ℂˣ :=
  fun i => ω i * Units.mk0 (q ^ (B i j)) (zpow_ne_zero _ hq0)

theorem xp_wt {ω : Fin 2 → ℂˣ} {v : V} (hv : v ∈ wtp ρ ω) (j : Fin 2) (m : ℤ) :
    ρ.xp j m v ∈ wtp ρ (rais q hq0 ω j) := by
  rw [mem_wtp] at hv ⊢
  intro i
  have h := congrArg (fun T => T v) (ρ.phip_xp i j 0 (m + 1))
  simp only [ρ.phip_neg i (0 - 1) (by norm_num), zero_mul, mul_zero, smul_zero, sub_zero,
    add_sub_cancel_right, LinearMap.smul_apply, Module.End.mul_apply, hv i, map_smul, smul_smul] at h
  rw [h, rais]; congr 1; simp [mul_comm]

/-- a character of the weight group that is `q ^ 2` on both simple roots -/
noncomputable def chr (ω : Fin 2 → ℂˣ) : ℂ := (ω 0 : ℂ) ^ 2 * (ω 1 : ℂ) ^ 3

theorem chr_rais (ω : Fin 2 → ℂˣ) (j : Fin 2) : chr (rais q hq0 ω j) = chr ω * q ^ 2 := by
  have h1 := (ω 0).ne_zero
  have h2 := (ω 1).ne_zero
  fin_cases j <;> simp [chr, rais, B, rr, cartan] <;> field_simp

include hq0 in
theorem chr_cone {ω ω₀ : Fin 2 → ℂˣ} {n : Fin 2 → ℕ}
    (h : ∀ i, (ω₀ i : ℂ) = ω i * ∏ j, (q ^ (B i j)) ^ n j) :
    chr ω₀ = chr ω * q ^ (2 * (n 0 + n 1)) := by
  unfold chr
  rw [h 0, h 1]
  have e : ∀ n : ℕ, q ^ n ≠ 0 := fun n => pow_ne_zero n hq0
  have e4 : ∀ n : ℕ, (q ^ 4) ^ n = (q ^ n) ^ 4 := fun n => by rw [← pow_mul, ← pow_mul, mul_comm]
  have e2 : ∀ n : ℕ, (q ^ 2) ^ n = (q ^ n) ^ 2 := fun n => by rw [← pow_mul, ← pow_mul, mul_comm]
  have b00 : q ^ (B 0 0) = q ^ 4 := by simp [B, rr, cartan] <;> try norm_cast
  have b01 : q ^ (B 0 1) = (q ^ 2)⁻¹ := by simp [B, rr, cartan] <;> try norm_cast
  have b10 : q ^ (B 1 0) = (q ^ 2)⁻¹ := by simp [B, rr, cartan] <;> try norm_cast
  have b11 : q ^ (B 1 1) = q ^ 2 := by simp [B, rr, cartan] <;> try norm_cast
  simp only [Fin.prod_univ_two, b00, b01, b10, b11, inv_pow, e2, e4, mul_add, pow_add, pow_mul]
  have e0 := e (n 0)
  have e1 := e (n 1)
  field_simp

include hq0 hq in
theorem hw_exists (hO : InO ρ) [Nontrivial V] : ∃ (v : V) (ω : Fin 2 → ℂˣ), v ≠ 0 ∧
    (∀ i m, ρ.xp i m v = 0) ∧ v ∈ wtp ρ ω := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ω, hω⟩ : ∃ ω, wtp ρ ω ≠ ⊥ := by
    by_contra h
    push Not at h
    have := hO.1
    simp only [h, iSup_bot] at this
    exact bot_ne_top this
  have chain : ∀ N : ℕ, ∃ ω' : Fin 2 → ℂˣ, wtp ρ ω' ≠ ⊥ ∧ chr ω' = chr ω * q ^ (2 * N) := by
    intro N
    induction N with
    | zero => exact ⟨ω, hω, by simp⟩
    | succ N ih =>
      obtain ⟨ω', h1, h2⟩ := ih
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
      have : ∃ i m, ρ.xp i m v ≠ 0 := by
        by_contra h
        push Not at h
        exact hcon v ω' hv0 h hv
      obtain ⟨i, m, him⟩ := this
      refine ⟨rais q hq0 ω' i, ?_, ?_⟩
      · intro h
        exact him ((Submodule.eq_bot_iff _).1 h _ (xp_wt hq0 hv i m))
      · rw [chr_rais, h2]; ring
  obtain ⟨S, hS⟩ := hO.2.2.2.2
  have hc0 : chr ω ≠ 0 := mul_ne_zero (pow_ne_zero _ (ω 0).ne_zero) (pow_ne_zero _ (ω 1).ne_zero)
  have fin : Set.Finite ((fun k : ℕ => chr ω * q ^ (2 * k)) ⁻¹' (chr '' (S : Set (Fin 2 → ℂˣ)))) := by
    apply Set.Finite.preimage
    · intro a _ b _ hab
      have := qpow_inj hq0 hq (mul_left_cancel₀ hc0 hab)
      omega
    · exact (S.finite_toSet).image _
  obtain ⟨b, hb⟩ := fin.bddAbove
  obtain ⟨ω', h1, h2⟩ := chain (b + 1)
  obtain ⟨ω₀, h3, n, h4⟩ := hS ω' (Or.inl h1)
  have h5 := chr_cone hq0 h4
  have : b + 1 + (n 0 + n 1) ≤ b := by
    apply hb
    refine ⟨ω₀, h3, ?_⟩
    rw [h5, h2]; ring
  omega

theorem mem_eig (f : Module.End ℂ V) (μ : ℂ) (s : ℕ → ℂ) {v : V} (hv0 : v ≠ 0) (hv : f v = μ • v)
    (h : v ∈ ⨆ n, f.eigenspace (s n)) : ∃ n, μ = s n := by
  by_contra hc
  push Not at hc
  have hi := (Module.End.eigenspaces_iSupIndep f) μ
  have hle : ⨆ n, f.eigenspace (s n) ≤ ⨆ j, ⨆ (_ : j ≠ μ), f.eigenspace j :=
    iSup_le fun n => le_iSup₂_of_le (s n) (Ne.symm (hc n)) le_rfl
  exact hv0 (Submodule.disjoint_def.1 hi v (Module.End.mem_eigenspace_iff.2 hv) (hle h))

end words

section pairs

variable {q : ℂ} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {zp : Fin 2 → ℂ} {ρ : Rep q V} {ρ' : Rep q V'} (D : Descent zp ρ) (D' : Descent zp ρ')

/-- signs `eta_1 = 1`, `eta_2 = eps_1` -/
noncomputable def et (ε : Fin 2 → ℂ) : Fin 2 → ℂ := ![1, ε 0]

/-- words in the `x^-` applied to `v` -/
noncomputable def wd (ρ : Rep q V) (η : Fin 2 → ℂ) (v : V) : List (Fin 2 × ℤ) → V
  | [] => v
  | x :: l => η x.1 • ρ.xm x.1 x.2 (wd ρ η v l)

noncomputable def kw (q : ℂ) (κ : Fin 2 → ℂ) : List (Fin 2 × ℤ) → Fin 2 → ℂ
  | [] => κ
  | x :: l => up q (kw q κ l) x.1

def dg : List (Fin 2 × ℤ) → ℕ
  | [] => 0
  | x :: l => rr x.1 + dg l

theorem rr_pos (i : Fin 2) : 0 < rr i := by fin_cases i <;> simp [rr]

include hq0 in
theorem kw_ne {κ : Fin 2 → ℂ} (hκ : ∀ i, κ i ≠ 0) : ∀ l i, kw q κ l i ≠ 0
  | [] => hκ
  | x :: l => up_ne hq0 (kw_ne hκ l) x.1

theorem kw_prod (κ : Fin 2 → ℂ) : ∀ l, kw q κ l 0 * kw q κ l 1 = κ 0 * κ 1 * q ^ dg l
  | [] => by simp [kw, dg]
  | (i, m) :: l => by
    have := kw_prod κ l
    have e : up q (kw q κ l) i 0 * up q (kw q κ l) i 1 = qi q i * (kw q κ l 0 * kw q κ l 1) := by
      fin_cases i <;> simp [up] <;> ring
    simp only [kw, dg]
    rw [e, this, qi, pow_add]; ring

theorem kw_eps (κ ε : Fin 2 → ℂ) : ∀ l, kw q (fun i => ε i * κ i) l = fun i => ε i * kw q κ l i
  | [] => rfl
  | x :: l => by
    funext i
    simp only [kw, kw_eps κ ε l, up]; ring

include hq0 in
theorem wd_eig {κ : Fin 2 → ℂ} {v : V} (hv : KEig D κ v) (η : Fin 2 → ℂ) :
    ∀ l, KEig D (kw q κ l) (wd ρ η v l)
  | [] => hv
  | x :: l => by
    intro i
    have := (wd_eig hv η l).xm hq0 D x.1 x.2 i
    simp only [wd, kw, map_smul, this]
    rw [smul_comm]

theorem gp_eps (κ ε : Fin 2 → ℂ) (hε : ∀ i, ε i ^ 2 = 1) (i : Fin 2) (n : ℕ) :
    gp q (fun i => ε i * κ i) i n = et ε i * gp q κ i n := by
  have hi : (ε 0)⁻¹ = ε 0 := by
    have h := hε 0
    have h0 : ε 0 ≠ 0 := by intro h1; rw [h1] at h; norm_num at h
    field_simp; exact h.symm
  unfold gp
  rw [show (ε i * κ i) ^ 2 = κ i ^ 2 by rw [mul_pow, hε, one_mul]]
  apply sol_smul
  intro n
  fin_cases i <;> match n with
  | 0 => simp [rp, et, mul_pow, hε]
  | 1 => simp [rp, et, mul_pow, hε, hi] <;> ring
  | 2 => simp [rp, et, mul_pow, hε, hi] <;> ring
  | n + 3 => simp [rp, et]

theorem gm_eps (κ ε : Fin 2 → ℂ) (hε : ∀ i, ε i ^ 2 = 1) (i : Fin 2) (n : ℕ) :
    gm q (fun i => ε i * κ i) i n = et ε i * gm q κ i n := by
  have hi : (ε 0)⁻¹ = ε 0 := by
    have h := hε 0
    have h0 : ε 0 ≠ 0 := by intro h1; rw [h1] at h; norm_num at h
    field_simp; exact h.symm
  unfold gm
  rw [show (ε i * κ i) ^ 2 = κ i ^ 2 by rw [mul_pow, hε, one_mul]]
  apply sol_smul
  intro n
  fin_cases i <;> match n with
  | 0 => simp [rm, et, mul_pow, hε, hi] <;> ring
  | 1 => simp [rm, et, mul_pow, hε, hi] <;> ring
  | 2 => simp [rm, et, mul_pow, hε, hi]
  | n + 3 => simp [rm, et]

theorem gpz_eps (κ ε : Fin 2 → ℂ) (hε : ∀ i, ε i ^ 2 = 1) (i : Fin 2) (n : ℤ) :
    gpz q (fun i => ε i * κ i) i n = et ε i * gpz q κ i n := by
  unfold gpz; rw [gp_eps κ ε hε]; split_ifs <;> simp

theorem gmz_eps (κ ε : Fin 2 → ℂ) (hε : ∀ i, ε i ^ 2 = 1) (i : Fin 2) (n : ℤ) :
    gmz q (fun i => ε i * κ i) i n = et ε i * gmz q κ i n := by
  unfold gmz; rw [gm_eps κ ε hε]; split_ifs <;> simp

theorem et_sq {ε : Fin 2 → ℂ} (hε : ∀ i, ε i ^ 2 = 1) (i : Fin 2) : et ε i * et ε i = 1 := by
  rw [← pow_two]; fin_cases i <;> simp [et, hε]

/-- span of the pairs of words -/
noncomputable def SS (ρ : Rep q V) (ρ' : Rep q V') (η : Fin 2 → ℂ) (v : V) (v' : V') :
    Submodule ℂ (V × V') :=
  Submodule.span ℂ (Set.range fun l => (wd ρ 1 v l, wd ρ' η v' l))

theorem SS_ind {η : Fin 2 → ℂ} {v : V} {v' : V'} (f : Module.End ℂ V) (g : Module.End ℂ V')
    (h : ∀ l, (f (wd ρ 1 v l), g (wd ρ' η v' l)) ∈ SS ρ ρ' η v v') :
    ∀ x ∈ SS ρ ρ' η v v', (f x.1, g x.2) ∈ SS ρ ρ' η v v' := by
  have : SS ρ ρ' η v v' ≤ (SS ρ ρ' η v v').comap (LinearMap.prodMap f g) := by
    unfold SS
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact h l
  exact fun x hx => this hx

theorem SS_wd {η : Fin 2 → ℂ} {v : V} {v' : V'} (l) :
    (wd ρ 1 v l, wd ρ' η v' l) ∈ SS ρ ρ' η v v' := Submodule.subset_span ⟨l, rfl⟩

theorem SS_xm {η : Fin 2 → ℂ} {v : V} {v' : V'} (i : Fin 2) (m : ℤ) :
    ∀ x ∈ SS ρ ρ' η v v', (ρ.xm i m x.1, (η i • ρ'.xm i m) x.2) ∈ SS ρ ρ' η v v' := by
  apply SS_ind
  intro l
  have := SS_wd (ρ := ρ) (ρ' := ρ') (η := η) (v := v) (v' := v') ((i, m) :: l)
  simpa [wd] using this

theorem SS_scal {η : Fin 2 → ℂ} {v : V} {v' : V'} (f : Module.End ℂ V) (g : Module.End ℂ V')
    (h : ∀ l, ∃ c : ℂ, f (wd ρ 1 v l) = c • wd ρ 1 v l ∧ g (wd ρ' η v' l) = c • wd ρ' η v' l) :
    ∀ x ∈ SS ρ ρ' η v v', (f x.1, g x.2) ∈ SS ρ ρ' η v v' := by
  apply SS_ind
  intro l
  obtain ⟨c, h1, h2⟩ := h l
  rw [h1, h2]
  exact Submodule.smul_mem _ c (SS_wd l)

variable {κ ε : Fin 2 → ℂ} (hκ : ∀ i, κ i ≠ 0) (hε : ∀ i, ε i ^ 2 = 1) {v : V} {v' : V'}
  (hv : KEig D κ v) (hv' : KEig D' (fun i => ε i * κ i) v')

include hε in
theorem eps_ne (i : Fin 2) : ε i ≠ 0 := by
  intro h1; have h := hε i; rw [h1] at h; norm_num at h

include hq0 hκ hε hv hv' in
theorem SS_phip (i : Fin 2) (m : ℤ) : ∀ x ∈ SS ρ ρ' (et ε) v v',
    (ρ.phip i m x.1, (et ε i • ρ'.phip i m) x.2) ∈ SS ρ ρ' (et ε) v v' := by
  have hκ' : ∀ i, ε i * κ i ≠ 0 := fun i => mul_ne_zero (eps_ne hε i) (hκ i)
  apply SS_scal
  intro l
  refine ⟨gpz q (kw q κ l) i m, phip_eigz hq0 D (kw_ne hq0 hκ l) (wd_eig hq0 D hv _ l) i m, ?_⟩
  rw [LinearMap.smul_apply, phip_eigz hq0 D' (kw_ne hq0 hκ' l) (wd_eig hq0 D' hv' _ l) i m, kw_eps,
    gpz_eps _ _ hε, smul_smul, ← mul_assoc, et_sq hε, one_mul]

include hq0 hκ hε hv hv' in
theorem SS_phim (i : Fin 2) (m : ℤ) : ∀ x ∈ SS ρ ρ' (et ε) v v',
    (ρ.phim i m x.1, (et ε i • ρ'.phim i m) x.2) ∈ SS ρ ρ' (et ε) v v' := by
  have hκ' : ∀ i, ε i * κ i ≠ 0 := fun i => mul_ne_zero (eps_ne hε i) (hκ i)
  apply SS_scal
  intro l
  refine ⟨gmz q (kw q κ l) i m, phim_eigz hq0 D (kw_ne hq0 hκ l) (wd_eig hq0 D hv _ l) i m, ?_⟩
  rw [LinearMap.smul_apply, phim_eigz hq0 D' (kw_ne hq0 hκ' l) (wd_eig hq0 D' hv' _ l) i m, kw_eps,
    gmz_eps _ _ hε, smul_smul, ← mul_assoc, et_sq hε, one_mul]

theorem unit_inv_eig {u : (Module.End ℂ V)ˣ} {w : V} {c : ℂ} (hc : c ≠ 0)
    (h : (u : Module.End ℂ V) w = c • w) : (↑u⁻¹ : Module.End ℂ V) w = c⁻¹ • w := by
  have h2 := congrArg (↑u⁻¹ : Module.End ℂ V) h
  rw [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply, map_smul] at h2
  rw [eq_inv_smul_iff₀ hc]; exact h2.symm

include hq0 in
theorem gpz_ne {κ : Fin 2 → ℂ} (hκ : ∀ i, κ i ≠ 0) (i : Fin 2) : gpz q κ i 0 ≠ 0 := by
  have h0 := hκ 0
  have h1 := hκ 1
  fin_cases i <;> simp [gpz, gp, sol, rp, h0, h1]

include hq0 in
theorem gmz_ne {κ : Fin 2 → ℂ} (hκ : ∀ i, κ i ≠ 0) (i : Fin 2) : gmz q κ i 0 ≠ 0 := by
  have h0 := hκ 0
  have h1 := hκ 1
  fin_cases i <;> simp [gmz, gm, sol, rm, h0, h1, qi, hq0]

include hq0 hκ hε hv hv' in
theorem SS_kp (i : Fin 2) : ∀ x ∈ SS ρ ρ' (et ε) v v',
    ((↑(ρ.kp i)⁻¹ : Module.End ℂ V) x.1, (et ε i • (↑(ρ'.kp i)⁻¹ : Module.End ℂ V')) x.2)
      ∈ SS ρ ρ' (et ε) v v' := by
  have hκ' : ∀ i, ε i * κ i ≠ 0 := fun i => mul_ne_zero (eps_ne hε i) (hκ i)
  apply SS_scal
  intro l
  have h1 := phip_eigz hq0 D (kw_ne hq0 hκ l) (wd_eig hq0 D hv 1 l) i 0
  have h2 := phip_eigz hq0 D' (kw_ne hq0 hκ' l) (wd_eig hq0 D' hv' (et ε) l) i 0
  rw [ρ.phip_zero] at h1
  rw [ρ'.phip_zero] at h2
  have e := et_sq hε i
  have e' : (et ε i)⁻¹ = et ε i := inv_eq_of_mul_eq_one_left e
  refine ⟨(gpz q (kw q κ l) i 0)⁻¹, unit_inv_eig (gpz_ne hq0 (kw_ne hq0 hκ l) i) h1, ?_⟩
  rw [LinearMap.smul_apply, unit_inv_eig (gpz_ne hq0 (kw_ne hq0 hκ' l) i) h2, kw_eps,
    gpz_eps _ _ hε, smul_smul, mul_inv, e', ← mul_assoc, et_sq hε, one_mul]

include hq0 hκ hε hv hv' in
theorem SS_km (i : Fin 2) : ∀ x ∈ SS ρ ρ' (et ε) v v',
    ((↑(ρ.km i)⁻¹ : Module.End ℂ V) x.1, (et ε i • (↑(ρ'.km i)⁻¹ : Module.End ℂ V')) x.2)
      ∈ SS ρ ρ' (et ε) v v' := by
  have hκ' : ∀ i, ε i * κ i ≠ 0 := fun i => mul_ne_zero (eps_ne hε i) (hκ i)
  apply SS_scal
  intro l
  have h1 := phim_eigz hq0 D (kw_ne hq0 hκ l) (wd_eig hq0 D hv 1 l) i 0
  have h2 := phim_eigz hq0 D' (kw_ne hq0 hκ' l) (wd_eig hq0 D' hv' (et ε) l) i 0
  rw [ρ.phim_zero] at h1
  rw [ρ'.phim_zero] at h2
  have e := et_sq hε i
  have e' : (et ε i)⁻¹ = et ε i := inv_eq_of_mul_eq_one_left e
  refine ⟨(gmz q (kw q κ l) i 0)⁻¹, unit_inv_eig (gmz_ne hq0 (kw_ne hq0 hκ l) i) h1, ?_⟩
  rw [LinearMap.smul_apply, unit_inv_eig (gmz_ne hq0 (kw_ne hq0 hκ' l) i) h2, kw_eps,
    gmz_eps _ _ hε, smul_smul, mul_inv, e', ← mul_assoc, et_sq hε, one_mul]

variable (hx : ∀ i m, ρ.xp i m v = 0) (hx' : ∀ i m, ρ'.xp i m v' = 0)

include hq0 hκ hε hv hv' hx hx' in
theorem SS_xp (i : Fin 2) (m : ℤ) : ∀ x ∈ SS ρ ρ' (et ε) v v',
    (ρ.xp i m x.1, ρ'.xp i m x.2) ∈ SS ρ ρ' (et ε) v v' := by
  apply SS_ind
  intro l
  induction l with
  | nil => simp only [wd, hx, hx']; exact Submodule.zero_mem _
  | cons x l ih =>
    obtain ⟨j, b⟩ := x
    have h1 := congrArg (fun T => T (wd ρ 1 v l)) (ρ.xp_xm i j m b)
    have h2 := congrArg (fun T => T (wd ρ' (et ε) v' l)) (ρ'.xp_xm i j m b)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, sub_eq_iff_eq_add] at h1 h2
    have a1 := SS_xm j b _ ih
    simp only [wd, Pi.one_apply, one_smul, map_smul, h1, h2]
    by_cases hij : i = j
    · subst hij
      have a2 := SS_phip hq0 D D' hκ hε hv hv' i (m + b) _ (SS_wd l)
      have a3 := SS_phim hq0 D D' hκ hε hv hv' i (m + b) _ (SS_wd l)
      have := Submodule.add_mem _ (Submodule.smul_mem _ (qi q i - (qi q i)⁻¹)⁻¹
        (Submodule.sub_mem _ a2 a3)) a1
      convert this using 1
      simp only [if_true, LinearMap.smul_apply, LinearMap.sub_apply, Prod.mk_sub_mk, Prod.smul_mk,
        Prod.mk_add_mk, smul_add, smul_sub]
      rw [smul_comm (et ε i), smul_comm (et ε i)]
    · simp only [if_neg hij, LinearMap.zero_apply, zero_add]
      exact a1

end pairs
section iso

variable {q : ℂ} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {zp : Fin 2 → ℂ} {ρ : Rep q V} {ρ' : Rep q V'} (D : Descent zp ρ) (D' : Descent zp ρ')
variable {κ ε : Fin 2 → ℂ} (hκ : ∀ i, κ i ≠ 0) (hε : ∀ i, ε i ^ 2 = 1) {v : V} {v' : V'}
  (hv0 : v ≠ 0) (hv0' : v' ≠ 0)
  (hv : KEig D κ v) (hv' : KEig D' (fun i => ε i * κ i) v')
  (hx : ∀ i m, ρ.xp i m v = 0) (hx' : ∀ i m, ρ'.xp i m v' = 0)

include hq0 hq hκ hε hv0 hv0' hv hv' in
theorem top_line (c c' : ℂ) (h : (c • v, c' • v') ∈ SS ρ ρ' (et ε) v v') : c = c' := by
  let K : Module.End ℂ (V × V') := LinearMap.prodMap (D.Ap 0 0 * D.Ap 1 0)
    ((ε 0 * ε 1) • (D'.Ap 0 0 * D'.Ap 1 0))
  have hKw : ∀ l, K (wd ρ 1 v l, wd ρ' (et ε) v' l) =
      (κ 0 * κ 1 * q ^ dg l) • (wd ρ 1 v l, wd ρ' (et ε) v' l) := by
    intro l
    have a := wd_eig hq0 D hv 1 l
    have a' := wd_eig hq0 D' hv' (et ε) l
    rw [kw_eps] at a'
    have e0 := hε 0
    have e1 := hε 1
    simp only [K, LinearMap.prodMap_apply, Module.End.mul_apply, LinearMap.smul_apply, a 0, a 1, a' 0,
      a' 1, map_smul, smul_smul, Prod.smul_mk, ← kw_prod]
    congr 2
    · ring
    · linear_combination (kw q κ l 0 * kw q κ l 1) * (e0 * ε 1 ^ 2 + e1)
  have hS : SS ρ ρ' (et ε) v v' ≤ Submodule.span ℂ {(v, v')} ⊔
      ⨆ n : ℕ, K.eigenspace (κ 0 * κ 1 * q ^ (n + 1)) := by
    unfold SS
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    cases l with
    | nil => exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    | cons x l =>
      apply Submodule.mem_sup_right
      apply Submodule.mem_iSup_of_mem (dg (x :: l) - 1)
      rw [Module.End.mem_eigenspace_iff, hKw]
      have : 0 < dg (x :: l) := by have := rr_pos x.1; simp only [dg]; omega
      rw [Nat.sub_add_cancel this]
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hS h)
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hz2 : z = ((c - t) • v, (c' - t) • v') := by
    rw [eq_sub_of_add_eq' hyz]; simp [sub_smul]
  have hz0 : z = 0 := by
    by_contra hne
    have hnil := hKw []
    simp only [wd, dg, pow_zero, mul_one] at hnil
    have hKz : K z = (κ 0 * κ 1) • z := by
      rw [hz2]
      simp only [K, LinearMap.prodMap_apply, map_smul, Prod.smul_mk] at hnil ⊢
      obtain ⟨h1, h2⟩ := Prod.mk.inj hnil
      rw [h1, h2, smul_comm (c - t), smul_comm (c' - t)]
    obtain ⟨n, hn⟩ := mem_eig K _ _ hne hKz hz
    exact hq (n + 1) (by omega) ((mul_eq_left₀ (mul_ne_zero (hκ 0) (hκ 1))).1 hn.symm)
  rw [hz2, Prod.mk_eq_zero, smul_eq_zero, smul_eq_zero] at hz0
  have h1 := sub_eq_zero.1 (hz0.1.resolve_right hv0)
  have h2 := sub_eq_zero.1 (hz0.2.resolve_right hv0')
  rw [h1, h2]

include hq0 hκ hε hv hv' hx hx' in
theorem fst_stable (W : Submodule ℂ V) (hW : ∀ a, a ∈ W ↔ ∃ b, (a, b) ∈ SS ρ ρ' (et ε) v v') :
    Stable ρ W := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i m w hw; rw [hW] at hw ⊢; obtain ⟨b, hb⟩ := hw
    exact ⟨_, SS_xp hq0 D D' hκ hε hv hv' hx hx' i m _ hb⟩
  · intro i m w hw; rw [hW] at hw ⊢; obtain ⟨b, hb⟩ := hw
    exact ⟨_, SS_xm i m _ hb⟩
  · intro i m w hw; rw [hW] at hw ⊢; obtain ⟨b, hb⟩ := hw
    exact ⟨_, SS_phip hq0 D D' hκ hε hv hv' i m _ hb⟩
  · intro i m w hw; rw [hW] at hw ⊢; obtain ⟨b, hb⟩ := hw
    exact ⟨_, SS_phim hq0 D D' hκ hε hv hv' i m _ hb⟩
  · intro i w hw; rw [hW] at hw ⊢; obtain ⟨b, hb⟩ := hw
    exact ⟨_, SS_kp hq0 D D' hκ hε hv hv' i _ hb⟩
  · intro i w hw; rw [hW] at hw ⊢; obtain ⟨b, hb⟩ := hw
    exact ⟨_, SS_km hq0 D D' hκ hε hv hv' i _ hb⟩

include hε in
theorem unscale {S : Submodule ℂ (V × V')} {a : V} {g : Module.End ℂ V'} {b : V'} {i : Fin 2}
    (h : (a, (et ε i • g) b) ∈ S) : (et ε i • a, g b) ∈ S := by
  have := S.smul_mem (et ε i) h
  rwa [Prod.smul_mk, LinearMap.smul_apply, smul_smul, et_sq hε, one_smul] at this

include hq0 hκ hε hv hv' hx hx' in
theorem snd_stable (W : Submodule ℂ V') (hW : ∀ b, b ∈ W ↔ ∃ a, (a, b) ∈ SS ρ ρ' (et ε) v v') :
    Stable ρ' W := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i m w hw; rw [hW] at hw ⊢; obtain ⟨b, hb⟩ := hw
    exact ⟨_, SS_xp hq0 D D' hκ hε hv hv' hx hx' i m _ hb⟩
  · intro i m w hw; rw [hW] at hw ⊢; obtain ⟨b, hb⟩ := hw
    exact ⟨_, unscale hε (SS_xm i m _ hb)⟩
  · intro i m w hw; rw [hW] at hw ⊢; obtain ⟨b, hb⟩ := hw
    exact ⟨_, unscale hε (SS_phip hq0 D D' hκ hε hv hv' i m _ hb)⟩
  · intro i m w hw; rw [hW] at hw ⊢; obtain ⟨b, hb⟩ := hw
    exact ⟨_, unscale hε (SS_phim hq0 D D' hκ hε hv hv' i m _ hb)⟩
  · intro i w hw; rw [hW] at hw ⊢; obtain ⟨b, hb⟩ := hw
    exact ⟨_, unscale hε (SS_kp hq0 D D' hκ hε hv hv' i _ hb)⟩
  · intro i w hw; rw [hW] at hw ⊢; obtain ⟨b, hb⟩ := hw
    exact ⟨_, unscale hε (SS_km hq0 D D' hκ hε hv hv' i _ hb)⟩

include hq0 hκ hε hv hv' hx hx' in
theorem ker_fst_stable (W : Submodule ℂ V) (hW : ∀ a, a ∈ W ↔ (a, (0 : V')) ∈ SS ρ ρ' (et ε) v v') :
    Stable ρ W := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i m w hw; rw [hW] at hw ⊢
    simpa using SS_xp hq0 D D' hκ hε hv hv' hx hx' i m _ hw
  · intro i m w hw; rw [hW] at hw ⊢
    simpa using SS_xm i m _ hw
  · intro i m w hw; rw [hW] at hw ⊢
    simpa using SS_phip hq0 D D' hκ hε hv hv' i m _ hw
  · intro i m w hw; rw [hW] at hw ⊢
    simpa using SS_phim hq0 D D' hκ hε hv hv' i m _ hw
  · intro i w hw; rw [hW] at hw ⊢
    simpa using SS_kp hq0 D D' hκ hε hv hv' i _ hw
  · intro i w hw; rw [hW] at hw ⊢
    simpa using SS_km hq0 D D' hκ hε hv hv' i _ hw

include hq0 hκ hε hv hv' hx hx' in
theorem ker_snd_stable (W : Submodule ℂ V') (hW : ∀ b, b ∈ W ↔ ((0 : V), b) ∈ SS ρ ρ' (et ε) v v') :
    Stable ρ' W := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i m w hw; rw [hW] at hw ⊢
    simpa using SS_xp hq0 D D' hκ hε hv hv' hx hx' i m _ hw
  · intro i m w hw; rw [hW] at hw ⊢
    simpa using unscale hε (SS_xm i m _ hw)
  · intro i m w hw; rw [hW] at hw ⊢
    simpa using unscale hε (SS_phip hq0 D D' hκ hε hv hv' i m _ hw)
  · intro i m w hw; rw [hW] at hw ⊢
    simpa using unscale hε (SS_phim hq0 D D' hκ hε hv hv' i m _ hw)
  · intro i w hw; rw [hW] at hw ⊢
    simpa using unscale hε (SS_kp hq0 D D' hκ hε hv hv' i _ hw)
  · intro i w hw; rw [hW] at hw ⊢
    simpa using unscale hε (SS_km hq0 D D' hκ hε hv hv' i _ hw)

include hq0 hq hκ hε hv0 hv0' hv hv' hx hx' in
theorem iso_of (hs : Simple ρ) (hs' : Simple ρ') : ∃ T : V ≃ₗ[ℂ] V', ∀ (i : Fin 2) (m : ℤ) (w : V),
    T (ρ.xp i m w) = ρ'.xp i m (T w) ∧ T (ρ.xm i m w) = et ε i • ρ'.xm i m (T w) ∧
    T (ρ.phip i m w) = et ε i • ρ'.phip i m (T w) ∧
    T (ρ.phim i m w) = et ε i • ρ'.phim i m (T w) := by
  let S := SS ρ ρ' (et ε) v v'
  have hvv : (v, v') ∈ S := SS_wd []
  have hA : ∀ b, ((0 : V), b) ∈ S → b = 0 := by
    have := hs'.2 (S.comap (LinearMap.inr ℂ V V'))
      (ker_snd_stable hq0 D D' hκ hε hv hv' hx hx' _ (by intro b; simp [S]))
    rcases this with h | h
    · intro b hb
      exact (Submodule.eq_bot_iff _).1 h b (by simpa using hb)
    · exfalso
      have h1 : v' ∈ S.comap (LinearMap.inr ℂ V V') := by rw [h]; trivial
      have h2 := top_line hq0 hq D D' hκ hε hv0 hv0' hv hv' 0 1 (by simpa [S] using h1)
      exact zero_ne_one h2
  have hB : ∀ a, (a, (0 : V')) ∈ S → a = 0 := by
    have := hs.2 (S.comap (LinearMap.inl ℂ V V'))
      (ker_fst_stable hq0 D D' hκ hε hv hv' hx hx' _ (by intro b; simp [S]))
    rcases this with h | h
    · intro b hb
      exact (Submodule.eq_bot_iff _).1 h b (by simpa using hb)
    · exfalso
      have h1 : v ∈ S.comap (LinearMap.inl ℂ V V') := by rw [h]; trivial
      have h2 := top_line hq0 hq D D' hκ hε hv0 hv0' hv hv' 1 0 (by simpa [S] using h1)
      exact one_ne_zero h2
  have hf : S.map (LinearMap.fst ℂ V V') = ⊤ := by
    refine (hs.2 _ (fst_stable hq0 D D' hκ hε hv hv' hx hx' _ (by intro b; simp [S]))).resolve_left ?_
    intro h
    exact hv0 ((Submodule.eq_bot_iff _).1 h v ⟨(v, v'), hvv, rfl⟩)
  have hg : S.map (LinearMap.snd ℂ V V') = ⊤ := by
    refine (hs'.2 _ (snd_stable hq0 D D' hκ hε hv hv' hx hx' _ (by intro b; simp [S]))).resolve_left ?_
    intro h
    exact hv0' ((Submodule.eq_bot_iff _).1 h v' ⟨(v, v'), hvv, rfl⟩)
  let p1 : S →ₗ[ℂ] V := (LinearMap.fst ℂ V V').comp S.subtype
  let p2 : S →ₗ[ℂ] V' := (LinearMap.snd ℂ V V').comp S.subtype
  have b1 : Function.Bijective p1 := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨⟨a, b⟩, h⟩ h0
      have h0' : a = 0 := h0
      subst h0'
      have := hA b h
      subst this; rfl
    · intro a
      have : a ∈ S.map (LinearMap.fst ℂ V V') := by rw [hf]; trivial
      obtain ⟨x, hx, rfl⟩ := this
      exact ⟨⟨x, hx⟩, rfl⟩
  have b2 : Function.Bijective p2 := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨⟨a, b⟩, h⟩ h0
      have h0' : b = 0 := h0
      subst h0'
      have := hB a h
      subst this; rfl
    · intro a
      have : a ∈ S.map (LinearMap.snd ℂ V V') := by rw [hg]; trivial
      obtain ⟨x, hx, rfl⟩ := this
      exact ⟨⟨x, hx⟩, rfl⟩
  let e1 := LinearEquiv.ofBijective p1 b1
  let e2 := LinearEquiv.ofBijective p2 b2
  have hT : ∀ a b, (a, b) ∈ S → (e1.symm.trans e2) a = b := by
    intro a b h
    have : e1.symm a = ⟨(a, b), h⟩ := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    rw [LinearEquiv.trans_apply, this]; rfl
  have hT' : ∀ a, (a, (e1.symm.trans e2) a) ∈ S := by
    intro a
    have h1 : (e1.symm a).1.1 = a := e1.apply_symm_apply a
    have h2 : (e1.symm a).1 = (a, (e1.symm.trans e2) a) := Prod.ext h1 rfl
    rw [← h2]; exact (e1.symm a).2
  refine ⟨e1.symm.trans e2, fun i m w => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact hT _ _ (SS_xp hq0 D D' hκ hε hv hv' hx hx' i m _ (hT' w))
  · exact hT _ _ (SS_xm i m _ (hT' w))
  · exact hT _ _ (SS_phip hq0 D D' hκ hε hv hv' i m _ (hT' w))
  · exact hT _ _ (SS_phim hq0 D D' hκ hε hv hv' i m _ (hT' w))

include hq0 hκ hv0 hv hx in
/-- any other joint eigenvector has a lower weight -/
theorem weight_le (hs : Simple ρ) {κ' : Fin 2 → ℂ} {w : V} (hw0 : w ≠ 0) (hw : KEig D κ' w) :
    ∃ n : ℕ, κ' 0 * κ' 1 = κ 0 * κ 1 * q ^ n := by
  have hε1 : ∀ i : Fin 2, (fun _ => (1 : ℂ)) i ^ 2 = 1 := by simp
  have hv1 : KEig D (fun i => (fun _ => (1 : ℂ)) i * κ i) v := by simpa using hv
  have hf : (SS ρ ρ (et fun _ => 1) v v).map (LinearMap.fst ℂ V V) = ⊤ := by
    refine (hs.2 _ (fst_stable hq0 D D hκ hε1 hv hv1 hx hx _ (by intro b; simp))).resolve_left ?_
    intro h
    exact hv0 ((Submodule.eq_bot_iff _).1 h v ⟨(v, v), SS_wd [], rfl⟩)
  have hle : (SS ρ ρ (et fun _ => 1) v v).map (LinearMap.fst ℂ V V) ≤
      ⨆ n : ℕ, (D.Ap 0 0 * D.Ap 1 0).eigenspace (κ 0 * κ 1 * q ^ n) := by
    rw [Submodule.map_le_iff_le_comap]
    unfold SS
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    have a := wd_eig hq0 D hv 1 l
    apply Submodule.mem_iSup_of_mem (dg l)
    rw [Module.End.mem_eigenspace_iff]
    simp only [LinearMap.fst_apply, Module.End.mul_apply, a 0, a 1, map_smul, smul_smul, ← kw_prod]
    congr 1; ring
  have hmem : w ∈ ⨆ n : ℕ, (D.Ap 0 0 * D.Ap 1 0).eigenspace (κ 0 * κ 1 * q ^ n) :=
    hle (by rw [hf]; trivial)
  refine mem_eig _ _ _ hw0 ?_ hmem
  simp only [Module.End.mul_apply, hw 0, hw 1, map_smul, smul_smul]
  congr 1; ring

end iso

section final

variable {q : ℂ} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {zp : Fin 2 → ℂ} {ρ : Rep q V} {ρ' : Rep q V'} (D : Descent zp ρ) (D' : Descent zp ρ')

/-- the value of `c_1 ^ 2` for the two monomials -/
theorem val_M1 : (M1.prod fun x e => if x.1 = (0 : Fin 2) then (-q ^ x.2) ^ e else 1) * phiZ q 0 =
    (q ^ 8)⁻¹ := by
  rw [prod_M1 _ (by intro x; simp)]; simp [phiZ]; norm_cast; rw [← mul_inv, ← pow_add]
theorem val_M2 : (M2.prod fun x e => if x.1 = (0 : Fin 2) then (-q ^ x.2) ^ e else 1) * phiZ q 0 =
    q ^ 2 * (q ^ 6)⁻¹ := by
  rw [prod_M2 _ (by intro x; simp)]; simp [phiZ]; norm_cast; rw [mul_assoc, ← mul_inv, ← pow_add]

include hq0 hq in
theorem pick (hO : InO ρ) {v : V} (hv : v ≠ 0) (hx : ∀ i m, ρ.xp i m v = 0)
    {ω : Fin 2 → ℂˣ} (hω : v ∈ wtp ρ ω) :
    ∃ (w : V) (κ : Fin 2 → ℂ), w ≠ 0 ∧ (∀ i m, ρ.xp i m w = 0) ∧ KEig D κ w ∧ (∀ i, κ i ≠ 0) ∧
      κ 1 ^ 2 = q ^ 2 ∧ ((ω 0 : ℂ) ^ 2 = (q ^ 8)⁻¹ → κ 0 ^ 2 = q ^ 6) ∧
      ((ω 0 : ℂ) ^ 2 = q ^ 2 * (q ^ 6)⁻¹ → κ 0 ^ 2 = q ^ 4) := by
  obtain ⟨w, κ, hw0, hwx, hwω, hwK, hκ⟩ := Keig_exists hq0 D hO hv hx hω
  obtain ⟨h1, h0⟩ := kappa_cases hq0 hq D hκ hw0 hwK hwx
  have e := (mem_wtp.1 hwω) 0
  rw [phip_eigz hq0 D hκ hwK 0 0] at e
  have e2 := smul_left_injective ℂ hw0 e
  have h4 := hq 4 (by norm_num)
  have e3 : (ω 0 : ℂ) = κ 1 ^ 2 / κ 0 ^ 2 := by rw [← e2]; simp [gpz, gp, sol, rp]
  refine ⟨w, κ, hw0, hwx, hwK, hκ, h1, ?_, ?_⟩
  · intro h
    refine h0.resolve_right fun h0 => h4 ?_
    rw [e3, h1, h0] at h
    field_simp at h
    linear_combination h
  · intro h
    refine h0.resolve_left fun h0 => h4 ?_
    rw [e3, h1, h0] at h
    field_simp at h
    linear_combination -h

include hq0 hq in
theorem notboth (hs : Simple ρ) {κ κ' : Fin 2 → ℂ} {v w : V} (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hκ : ∀ i, κ i ≠ 0) (hv : KEig D κ v) (hw : KEig D κ' w) (hx : ∀ i m, ρ.xp i m v = 0)
    (h1 : κ 1 ^ 2 = q ^ 2) (h0 : κ 0 ^ 2 = q ^ 6) (h1' : κ' 1 ^ 2 = q ^ 2) (h0' : κ' 0 ^ 2 = q ^ 4) :
    False := by
  obtain ⟨n, hn⟩ := weight_le hq0 D hκ hv0 hv hx hs hw0 hw
  have : q ^ 6 = q ^ (8 + 2 * n) := by
    calc q ^ 6 = (κ' 0 * κ' 1) ^ 2 := by rw [mul_pow, h0', h1']; ring
      _ = (κ 0 ^ 2 * κ 1 ^ 2) * q ^ (2 * n) := by rw [hn]; ring
      _ = _ := by rw [h0, h1]; ring
  have := qpow_inj hq0 hq this
  omega

include hq0 hq D in
theorem notboth' (hO : InO ρ) (hs : Simple ρ) {v w : V} {ω ω' : Fin 2 → ℂˣ} (hv0 : v ≠ 0)
    (hw0 : w ≠ 0) (hx : ∀ i m, ρ.xp i m v = 0) (hx' : ∀ i m, ρ.xp i m w = 0) (hω : v ∈ wtp ρ ω)
    (hω' : w ∈ wtp ρ ω') (h : (ω 0 : ℂ) ^ 2 = (q ^ 8)⁻¹) (h' : (ω' 0 : ℂ) ^ 2 = q ^ 2 * (q ^ 6)⁻¹) :
    False := by
  obtain ⟨v1, κ, a1, a2, a3, a4, a5, a6, -⟩ := pick hq0 hq D hO hv0 hx hω
  obtain ⟨w1, κ', b1, b2, b3, b4, b5, -, b6⟩ := pick hq0 hq D hO hw0 hx' hω'
  exact notboth hq0 hq D hs a1 b1 a4 a3 b3 a2 a5 (a6 h) b5 (b6 h')

include hq0 hq in
theorem partB (h : InTrunc zp ρ) : ∃! M, M ∈ chiL ∧ (∀ i, wt M i = 0) ∧ HasLWeight ρ M := by
  obtain ⟨hO, hs, ⟨D⟩⟩ := h
  have nb : ¬ (HasLWeight ρ M1 ∧ HasLWeight ρ M2) := by
    rintro ⟨h1, h2⟩
    obtain ⟨v, a1, a2, ω, a3, a4⟩ := label_wt hq0 h1
    obtain ⟨w, b1, b2, ω', b3, b4⟩ := label_wt hq0 h2
    exact notboth' hq0 hq D hO hs a1 b1 a2 b2 a3 b3 ((a4 0).trans val_M1) ((b4 0).trans val_M2)
  haveI := hs.1
  obtain ⟨v, ω, hv0, hx, hω⟩ := hw_exists hq0 hq hO
  obtain ⟨w, κ, hw0, hwx, hwω, hwK, hκ⟩ := Keig_exists hq0 D hO hv0 hx hω
  obtain ⟨h1, h0⟩ := kappa_cases hq0 hq D hκ hw0 hwK hwx
  rcases h0 with h0 | h0
  · have L := label1 hq0 hq D hκ hw0 hwK hwx h1 h0
    refine ⟨M1, ⟨M1_mem, wt_M1, L⟩, ?_⟩
    rintro M ⟨m1, m2, m3⟩
    rcases chi_zero m1 m2 with rfl | rfl
    · rfl
    · exact (nb ⟨L, m3⟩).elim
  · have L := label2 hq0 hq D hκ hw0 hwK hwx h1 h0
    refine ⟨M2, ⟨M2_mem, wt_M2, L⟩, ?_⟩
    rintro M ⟨m1, m2, m3⟩
    rcases chi_zero m1 m2 with rfl | rfl
    · exact (nb ⟨m3, L⟩).elim
    · rfl

theorem eta_eq (e : Fin 2 → ℤˣ) (i : Fin 2) :
    (((∏ j, e j ^ cartan j i : ℤˣ) : ℤ) : ℂ) = et (fun j => ((e j : ℤ) : ℂ)) i := by
  have h0 := Int.units_eq_one_or (e 0)
  have h1 := Int.units_eq_one_or (e 1)
  rw [Fin.prod_univ_two]
  fin_cases i <;> rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    simp [h0, h1, cartan, et, zpow_neg]

include hq0 hq in
theorem iso_final (hs : Simple ρ) (hs' : Simple ρ') {κ κ' : Fin 2 → ℂ} {v : V} {v' : V'}
    (hv0 : v ≠ 0) (hv0' : v' ≠ 0) (hκ : ∀ i, κ i ≠ 0) (hv : KEig D κ v) (hv' : KEig D' κ' v')
    (hx : ∀ i m, ρ.xp i m v = 0) (hx' : ∀ i m, ρ'.xp i m v' = 0) (h : ∀ i, κ i ^ 2 = κ' i ^ 2) :
    TwistIso ρ ρ' := by
  have : ∀ i, ∃ e : ℤˣ, κ' i = ((e : ℤ) : ℂ) * κ i := by
    intro i
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h i) with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  choose e he using this
  have hε : ∀ i, (((e i : ℤ) : ℂ)) ^ 2 = 1 := by
    intro i; rcases Int.units_eq_one_or (e i) with h | h <;> simp [h]
  have hv'' : KEig D' (fun i => ((e i : ℤ) : ℂ) * κ i) v' := by
    have : (fun i => ((e i : ℤ) : ℂ) * κ i) = κ' := by funext i; rw [he]
    rw [this]; exact hv'
  obtain ⟨T, hT⟩ := iso_of hq0 hq D D' hκ hε hv0 hv0' hv hv'' hx hx' hs hs'
  refine ⟨e, T, fun i m w => ⟨(hT i m w).1, ?_, ?_, ?_⟩⟩
  · rw [(hT i m w).2.1, ← eta_eq, Int.cast_smul_eq_zsmul]
  · rw [(hT i m w).2.2.1, ← eta_eq, Int.cast_smul_eq_zsmul]
  · rw [(hT i m w).2.2.2, ← eta_eq, Int.cast_smul_eq_zsmul]

theorem transport (h : TwistIso ρ ρ') {v : V} (hv0 : v ≠ 0) (hx : ∀ i m, ρ.xp i m v = 0)
    {ω : Fin 2 → ℂˣ} (hω : v ∈ wtp ρ ω) : ∃ (v' : V') (ω' : Fin 2 → ℂˣ), v' ≠ 0 ∧
      (∀ i m, ρ'.xp i m v' = 0) ∧ v' ∈ wtp ρ' ω' ∧ (ω' 0 : ℂ) ^ 2 = (ω 0 : ℂ) ^ 2 := by
  obtain ⟨e, T, hT⟩ := h
  have hε : ∀ i, (((e i : ℤ) : ℂ)) ^ 2 = 1 := by
    intro i; rcases Int.units_eq_one_or (e i) with h | h <;> simp [h]
  have hs := et_sq (ε := fun i => ((e i : ℤ) : ℂ)) hε
  have hne : ∀ i, et (fun i => ((e i : ℤ) : ℂ)) i ≠ 0 := fun i h => by
    have := hs i; rw [h] at this; simp at this
  refine ⟨T v, fun i => Units.mk0 _ (hne i) * ω i, ?_, ?_, ?_, ?_⟩
  · intro h; exact hv0 (T.map_eq_zero_iff.1 h)
  · intro i m; rw [← (hT i m v).1, hx, map_zero]
  · rw [mem_wtp] at hω ⊢
    intro i
    have h1 := (hT i 0 v).2.2.1
    rw [← Int.cast_smul_eq_zsmul ℂ, eta_eq, hω i, map_smul] at h1
    have h2 := congrArg (fun t => et (fun i => ((e i : ℤ) : ℂ)) i • t) h1
    simp only [smul_smul, hs, one_smul] at h2
    rw [← h2]; simp
  · simp [et]

include hq0 hq in
theorem partC (h : InTrunc zp ρ) (h' : InTrunc zp ρ') {M M' : Mon} (hM : M = M1 ∨ M = M2)
    (hM' : M' = M1 ∨ M' = M2) (hL : HasLWeight ρ M) (hL' : HasLWeight ρ' M') :
    TwistIso ρ ρ' ↔ M = M' := by
  obtain ⟨hO, hs, ⟨D⟩⟩ := h
  obtain ⟨hO', hs', ⟨D'⟩⟩ := h'
  obtain ⟨v, a1, a2, ω, a3, a4⟩ := label_wt hq0 hL
  obtain ⟨v', b1, b2, ω', b3, b4⟩ := label_wt hq0 hL'
  obtain ⟨w, κ, c1, c2, c3, c4, c5, c6, c7⟩ := pick hq0 hq D hO a1 a2 a3
  obtain ⟨w', κ', d1, d2, d3, d4, d5, d6, d7⟩ := pick hq0 hq D' hO' b1 b2 b3
  have a40 := a4 0
  have b40 := b4 0
  constructor
  · intro hT
    obtain ⟨u, ω'', e1, e2, e3, e4⟩ := transport hT a1 a2 a3
    rcases hM with rfl | rfl <;> rcases hM' with rfl | rfl
    · rfl
    · exact (notboth' hq0 hq D' hO' hs' e1 b1 e2 b2 e3 b3 (e4.trans (a40.trans val_M1))
        (b40.trans val_M2)).elim
    · exact (notboth' hq0 hq D' hO' hs' b1 e1 b2 e2 b3 e3 (b40.trans val_M1)
        (e4.trans (a40.trans val_M2))).elim
    · rfl
  · rintro rfl
    apply iso_final hq0 hq D D' hs hs' c1 d1 c4 c3 d3 c2 d2
    intro i
    rcases hM with rfl | rfl
    · fin_cases i
      · exact (c6 (a40.trans val_M1)).trans (d6 (b40.trans val_M1)).symm
      · exact c5.trans d5.symm
    · fin_cases i
      · exact (c7 (a40.trans val_M2)).trans (d7 (b40.trans val_M2)).symm
      · exact c5.trans d5.symm

end final
section restrict

variable {q : ℂ} {V : Type} [AddCommGroup V] [Module ℂ V] {zp : Fin 2 → ℂ}

/-- restriction of an invertible operator -/
noncomputable def ures (W : Submodule ℂ V) (u : (Module.End ℂ V)ˣ)
    (h : ∀ w ∈ W, (u : Module.End ℂ V) w ∈ W) (h' : ∀ w ∈ W, (↑u⁻¹ : Module.End ℂ V) w ∈ W) :
    (Module.End ℂ W)ˣ where
  val := (u : Module.End ℂ V).restrict h
  inv := (↑u⁻¹ : Module.End ℂ V).restrict h'
  val_inv := by
    refine LinearMap.ext fun w => Subtype.ext ?_
    show (u : Module.End ℂ V) ((↑u⁻¹ : Module.End ℂ V) w) = w
    rw [← Module.End.mul_apply, Units.mul_inv]; rfl
  inv_val := by
    refine LinearMap.ext fun w => Subtype.ext ?_
    show (↑u⁻¹ : Module.End ℂ V) ((u : Module.End ℂ V) w) = w
    rw [← Module.End.mul_apply, Units.inv_mul]; rfl

/-- compatibility of an operator on a subspace with an operator on the space -/
def Cp {W : Submodule ℂ V} (f' : Module.End ℂ W) (f : Module.End ℂ V) : Prop :=
  ∀ w : W, ((f' w : W) : V) = f w

theorem Cp.ext {W : Submodule ℂ V} {f' g' : Module.End ℂ W} {f g : Module.End ℂ V} (h : Cp f' f)
    (h2 : Cp g' g) (h3 : f = g) : f' = g' :=
  LinearMap.ext fun w => Subtype.ext (by rw [h w, h2 w, h3])
theorem Cp.mul {W : Submodule ℂ V} {f' g' : Module.End ℂ W} {f g : Module.End ℂ V} (h : Cp f' f)
    (h2 : Cp g' g) : Cp (f' * g') (f * g) := fun w => by
  simp only [Module.End.mul_apply]; rw [h, h2]
theorem Cp.smul {W : Submodule ℂ V} {f' : Module.End ℂ W} {f : Module.End ℂ V} (h : Cp f' f)
    (c : ℂ) : Cp (c • f') (c • f) := fun w => by simp [h w]
theorem Cp.sub {W : Submodule ℂ V} {f' g' : Module.End ℂ W} {f g : Module.End ℂ V} (h : Cp f' f)
    (h2 : Cp g' g) : Cp (f' - g') (f - g) := fun w => by simp [h w, h2 w]
theorem Cp.add {W : Submodule ℂ V} {f' g' : Module.End ℂ W} {f g : Module.End ℂ V} (h : Cp f' f)
    (h2 : Cp g' g) : Cp (f' + g') (f + g) := fun w => by simp [h w, h2 w]
theorem Cp.zero {W : Submodule ℂ V} : Cp (0 : Module.End ℂ W) (0 : Module.End ℂ V) := fun w => by simp
theorem Cp.one {W : Submodule ℂ V} : Cp (1 : Module.End ℂ W) (1 : Module.End ℂ V) := fun w => by simp
theorem Cp.sum {W : Submodule ℂ V} {ι : Type} (s : Finset ι) {f' : ι → Module.End ℂ W}
    {f : ι → Module.End ℂ V} (h : ∀ i, Cp (f' i) (f i)) : Cp (∑ i ∈ s, f' i) (∑ i ∈ s, f i) :=
  fun w => by simp [LinearMap.sum_apply, Submodule.coe_sum, h _ w]
theorem Cp.res {W : Submodule ℂ V} {f : Module.End ℂ V} (h : ∀ w ∈ W, f w ∈ W) :
    Cp (f.restrict h) f := fun w => rfl
theorem Cp.comm {W : Submodule ℂ V} {f' g' : Module.End ℂ W} {f g : Module.End ℂ V} (h : Cp f' f)
    (h2 : Cp g' g) (h3 : Commute f g) : Commute f' g' := (h.mul h2).ext (h2.mul h) h3
theorem Cp.conv {W : Submodule ℂ V} {a' b' : ℕ → Module.End ℂ W} {a b : ℕ → Module.End ℂ V}
    (h : ∀ n, Cp (a' n) (a n)) (h2 : ∀ n, Cp (b' n) (b n)) (n : ℕ) : Cp (conv a' b' n) (conv a b n) :=
  Cp.sum _ fun k => (h k).mul (h2 (n - k))
theorem Cp.dil {W : Submodule ℂ V} {a' : ℕ → Module.End ℂ W} {a : ℕ → Module.End ℂ V}
    (h : ∀ n, Cp (a' n) (a n)) (s : ℂ) (n : ℕ) : Cp (dil s a' n) (dil s a n) := (h n).smul _
theorem Cp.shift {W : Submodule ℂ V} {a' : ℕ → Module.End ℂ W} {a : ℕ → Module.End ℂ V}
    (h : ∀ n, Cp (a' n) (a n)) : ∀ n : ℕ, Cp (shift a' n) (shift a n)
  | 0 => Cp.zero
  | n + 1 => h n
theorem Cp.pow {W : Submodule ℂ V} {f' : Module.End ℂ W} {f : Module.End ℂ V} (h : Cp f' f) :
    ∀ n : ℕ, Cp (f' ^ n) (f ^ n)
  | 0 => by simpa using Cp.one
  | n + 1 => by rw [pow_succ, pow_succ]; exact (Cp.pow h n).mul h

theorem Cp.zpow {W : Submodule ℂ V} {u' : (Module.End ℂ W)ˣ} {u : (Module.End ℂ V)ˣ}
    (h : Cp (u' : Module.End ℂ W) (u : Module.End ℂ V))
    (h' : Cp (↑u'⁻¹ : Module.End ℂ W) (↑u⁻¹ : Module.End ℂ V)) :
    ∀ n : ℤ, Cp (↑(u' ^ n) : Module.End ℂ W) (↑(u ^ n) : Module.End ℂ V)
  | Int.ofNat n => by
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]; exact h.pow n
  | Int.negSucc n => by
    simp only [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]; exact h'.pow (n + 1)

/-- restriction of a representation to a stable subspace -/
noncomputable def resRep (ρ : Rep q V) (W : Submodule ℂ V) (hW : Stable ρ W) : Rep q W where
  xp i m := (ρ.xp i m).restrict (hW.1 i m)
  xm i m := (ρ.xm i m).restrict (hW.2.1 i m)
  phip i m := (ρ.phip i m).restrict (hW.2.2.1 i m)
  phim i m := (ρ.phim i m).restrict (hW.2.2.2.1 i m)
  kp i := ures W (ρ.kp i) (by rw [← ρ.phip_zero]; exact hW.2.2.1 i 0) (hW.2.2.2.2.1 i)
  km i := ures W (ρ.km i) (by rw [← ρ.phim_zero]; exact hW.2.2.2.1 i 0) (hW.2.2.2.2.2 i)
  phip_zero i := (Cp.res _).ext (g := ρ.kp i) (fun _ => rfl) (ρ.phip_zero i)
  phim_zero i := (Cp.res _).ext (g := ρ.km i) (fun _ => rfl) (ρ.phim_zero i)
  phip_neg i m h := (Cp.res _).ext Cp.zero (ρ.phip_neg i m h)
  phim_pos i m h := (Cp.res _).ext Cp.zero (ρ.phim_pos i m h)
  phi_comm i j m n := ⟨(Cp.res _).comm (Cp.res _) (ρ.phi_comm i j m n).1,
    (Cp.res _).comm (Cp.res _) (ρ.phi_comm i j m n).2.1,
    (Cp.res _).comm (Cp.res _) (ρ.phi_comm i j m n).2.2⟩
  phip_xp i j a b := (((Cp.res _).mul (Cp.res _)).sub (((Cp.res _).mul (Cp.res _)).smul _)).ext
    ((((Cp.res _).mul (Cp.res _)).smul _).sub ((Cp.res _).mul (Cp.res _))) (ρ.phip_xp i j a b)
  phip_xm i j a b := (((Cp.res _).mul (Cp.res _)).sub (((Cp.res _).mul (Cp.res _)).smul _)).ext
    ((((Cp.res _).mul (Cp.res _)).smul _).sub ((Cp.res _).mul (Cp.res _))) (ρ.phip_xm i j a b)
  phim_xp i j a b := (((Cp.res _).mul (Cp.res _)).sub (((Cp.res _).mul (Cp.res _)).smul _)).ext
    ((((Cp.res _).mul (Cp.res _)).smul _).sub ((Cp.res _).mul (Cp.res _))) (ρ.phim_xp i j a b)
  phim_xm i j a b := (((Cp.res _).mul (Cp.res _)).sub (((Cp.res _).mul (Cp.res _)).smul _)).ext
    ((((Cp.res _).mul (Cp.res _)).smul _).sub ((Cp.res _).mul (Cp.res _))) (ρ.phim_xm i j a b)
  xp_xm i j a b := by
    have h := ρ.xp_xm i j a b
    split_ifs at h ⊢ with hij
    · exact (((Cp.res _).mul (Cp.res _)).sub ((Cp.res _).mul (Cp.res _))).ext
        (((Cp.res _).sub (Cp.res _)).smul _) h
    · exact (((Cp.res _).mul (Cp.res _)).sub ((Cp.res _).mul (Cp.res _))).ext Cp.zero h
  xp_xp i j a b := (((Cp.res _).mul (Cp.res _)).sub (((Cp.res _).mul (Cp.res _)).smul _)).ext
    ((((Cp.res _).mul (Cp.res _)).smul _).sub ((Cp.res _).mul (Cp.res _))) (ρ.xp_xp i j a b)
  xm_xm i j a b := (((Cp.res _).mul (Cp.res _)).sub (((Cp.res _).mul (Cp.res _)).smul _)).ext
    ((((Cp.res _).mul (Cp.res _)).smul _).sub ((Cp.res _).mul (Cp.res _))) (ρ.xm_xm i j a b)
  serre_xp_one m n := (Cp.sum _ fun σ => ((((Cp.res _).mul (Cp.res _)).mul (Cp.res _)).sub
    ((((Cp.res _).mul (Cp.res _)).mul (Cp.res _)).smul _)).add
    (((Cp.res _).mul (Cp.res _)).mul (Cp.res _))).ext Cp.zero (ρ.serre_xp_one m n)
  serre_xm_one m n := (Cp.sum _ fun σ => ((((Cp.res _).mul (Cp.res _)).mul (Cp.res _)).sub
    ((((Cp.res _).mul (Cp.res _)).mul (Cp.res _)).smul _)).add
    (((Cp.res _).mul (Cp.res _)).mul (Cp.res _))).ext Cp.zero (ρ.serre_xm_one m n)
  serre_xp_two m n := (Cp.sum _ fun σ => (((((Cp.res _).mul (Cp.res _)).mul (Cp.res _)).mul
    (Cp.res _)).sub ((((((Cp.res _).mul (Cp.res _)).mul (Cp.res _)).mul (Cp.res _))).smul _)).add
    ((((((Cp.res _).mul (Cp.res _)).mul (Cp.res _)).mul (Cp.res _))).smul _) |>.sub
    ((((Cp.res _).mul (Cp.res _)).mul (Cp.res _)).mul (Cp.res _))).ext Cp.zero (ρ.serre_xp_two m n)
  serre_xm_two m n := (Cp.sum _ fun σ => (((((Cp.res _).mul (Cp.res _)).mul (Cp.res _)).mul
    (Cp.res _)).sub ((((((Cp.res _).mul (Cp.res _)).mul (Cp.res _)).mul (Cp.res _))).smul _)).add
    ((((((Cp.res _).mul (Cp.res _)).mul (Cp.res _)).mul (Cp.res _))).smul _) |>.sub
    ((((Cp.res _).mul (Cp.res _)).mul (Cp.res _)).mul (Cp.res _))).ext Cp.zero (ρ.serre_xm_two m n)

/-- restriction of a descent structure to a stable subspace -/
noncomputable def resDesc {ρ : Rep q V} (D : Descent zp ρ) (W : Submodule ℂ V) (hW : Stable ρ W)
    (h1 : ∀ i, ∀ w ∈ W, (D.bp i : Module.End ℂ V) w ∈ W)
    (h2 : ∀ i, ∀ w ∈ W, (↑(D.bp i)⁻¹ : Module.End ℂ V) w ∈ W)
    (h3 : ∀ i, ∀ w ∈ W, (D.bm i : Module.End ℂ V) w ∈ W)
    (h4 : ∀ i, ∀ w ∈ W, (↑(D.bm i)⁻¹ : Module.End ℂ V) w ∈ W)
    (h5 : ∀ i n, ∀ w ∈ W, D.Ap i n w ∈ W) (h6 : ∀ i n, ∀ w ∈ W, D.Am i n w ∈ W) :
    Descent zp (resRep ρ W hW) where
  bp i := ures W (D.bp i) (h1 i) (h2 i)
  bm i := ures W (D.bm i) (h3 i) (h4 i)
  bp_prod i := by
    apply Units.ext
    refine Cp.ext (W := W) ((Cp.zpow (u := D.bp 0) (fun _ => rfl) (fun _ => rfl) _).mul
      (Cp.zpow (u := D.bp 1) (fun _ => rfl) (fun _ => rfl) _)) (g := ρ.kp i) (fun _ => rfl) ?_
    rw [← D.bp_prod i]; rfl
  bm_prod i := by
    apply Units.ext
    refine Cp.ext (W := W) ((Cp.zpow (u := D.bm 0) (fun _ => rfl) (fun _ => rfl) _).mul
      (Cp.zpow (u := D.bm 1) (fun _ => rfl) (fun _ => rfl) _)) (g := ρ.km i) (fun _ => rfl) ?_
    rw [← D.bm_prod i]; rfl
  b_comm i j := by
    have h := D.b_comm i j
    refine ⟨Units.ext ?_, Units.ext ?_, Units.ext ?_⟩
    · exact Cp.ext (W := W) (f := D.bp i * D.bp j) (g := D.bp j * D.bp i) (fun _ => rfl)
        (fun _ => rfl) (congrArg Units.val h.1.eq)
    · exact Cp.ext (W := W) (f := D.bp i * D.bm j) (g := D.bm j * D.bp i) (fun _ => rfl)
        (fun _ => rfl) (congrArg Units.val h.2.1.eq)
    · exact Cp.ext (W := W) (f := D.bm i * D.bm j) (g := D.bm j * D.bm i) (fun _ => rfl)
        (fun _ => rfl) (congrArg Units.val h.2.2.eq)
  b_phi i j m := by
    have h := D.b_phi i j m
    exact ⟨Cp.comm (f := (↑(D.bp i) : Module.End ℂ V)) (fun _ => rfl) (fun _ => rfl) h.1,
      Cp.comm (f := (↑(D.bp i) : Module.End ℂ V)) (fun _ => rfl) (fun _ => rfl) h.2.1,
      Cp.comm (f := (↑(D.bm i) : Module.End ℂ V)) (fun _ => rfl) (fun _ => rfl) h.2.2.1,
      Cp.comm (f := (↑(D.bm i) : Module.End ℂ V)) (fun _ => rfl) (fun _ => rfl) h.2.2.2⟩
  bp_xp i j m := Cp.ext (f := (↑(D.bp i) : Module.End ℂ V) * ρ.xp j m) (fun _ => rfl) (Cp.smul (f := ρ.xp j m * (↑(D.bp i) : Module.End ℂ V))
    (fun _ => rfl) _) (D.bp_xp i j m)
  bp_xm i j m := Cp.ext (f := (↑(D.bp i) : Module.End ℂ V) * ρ.xm j m) (fun _ => rfl) (Cp.smul (f := ρ.xm j m * (↑(D.bp i) : Module.End ℂ V))
    (fun _ => rfl) _) (D.bp_xm i j m)
  bm_xp i j m := Cp.ext (f := (↑(D.bm i) : Module.End ℂ V) * ρ.xp j m) (fun _ => rfl) (Cp.smul (f := ρ.xp j m * (↑(D.bm i) : Module.End ℂ V))
    (fun _ => rfl) _) (D.bm_xp i j m)
  bm_xm i j m := Cp.ext (f := (↑(D.bm i) : Module.End ℂ V) * ρ.xm j m) (fun _ => rfl) (Cp.smul (f := ρ.xm j m * (↑(D.bm i) : Module.End ℂ V))
    (fun _ => rfl) _) (D.bm_xm i j m)
  Ap i n := (D.Ap i n).restrict (h5 i n)
  Am i n := (D.Am i n).restrict (h6 i n)
  Ap_zero i := (Cp.res _).ext (g := ↑(D.bp i)⁻¹) (fun _ => rfl) (D.Ap_zero i)
  Am_zero i := (Cp.res _).ext (Cp.smul (f := ↑(D.bm i)⁻¹) (fun _ => rfl) _) (D.Am_zero i)
  phip_one n := (Cp.conv (fun _ _ => rfl) (Cp.conv (fun _ => Cp.res _)
    (Cp.dil (fun _ => Cp.res _) _)) n).ext (Cp.conv (fun _ => Cp.res _)
    (Cp.dil (fun _ => Cp.res _) _) n) (D.phip_one n)
  phip_two n := (Cp.conv (fun _ _ => rfl) (Cp.conv (fun _ => Cp.res _)
    (Cp.dil (fun _ => Cp.res _) _)) n).ext ((Cp.dil (fun _ => Cp.res _) _ n).sub
    (Cp.shift (Cp.dil (fun _ => Cp.res _) _) n)) (D.phip_two n)
  phim_one n := (Cp.conv (fun _ _ => rfl) (Cp.conv (fun _ => Cp.res _)
    (Cp.dil (fun _ => Cp.res _) _)) n).ext (Cp.conv (fun _ => Cp.res _)
    (Cp.dil (fun _ => Cp.res _) _) n) (D.phim_one n)
  phim_two n := (Cp.conv (fun _ _ => rfl) (Cp.conv (fun _ => Cp.res _)
    (Cp.dil (fun _ => Cp.res _) _)) n).ext ((Cp.shift (Cp.dil (fun _ => Cp.res _) _) n).sub
    (Cp.dil (fun _ => Cp.res _) _ n)) (D.phim_two n)
  Ap_deg i n h := (Cp.res _).ext Cp.zero (D.Ap_deg i n h)
  Am_deg i n h := (Cp.res _).ext Cp.zero (D.Am_deg i n h)
  A_norm i := ((Cp.res _).mul (Cp.res _)).ext (Cp.one.smul _) (D.A_norm i)
  A_match_zero i := (Cp.res _).ext ((Cp.res _).smul _) (D.A_match_zero i)
  A_match_one i := (Cp.res _).ext ((Cp.res _).smul _) (D.A_match_one i)

end restrict
section big

variable {q : ℂ} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

/-- diagonal invertible operator -/
noncomputable def dU (f : ℂ → ℂ → ℂ) (hf : ∀ P R, P ≠ 0 → R ≠ 0 → f P R ≠ 0) :
    (Module.End ℂ (ℤ × ℤ →₀ ℂ))ˣ where
  val := shf q 0 0 f
  inv := shf q 0 0 fun P R => (f P R)⁻¹
  val_inv := by
    rw [shf_mul hq0]
    exact shf_one hq0 fun P R hP hR => by simp [mul_inv_cancel₀ (hf P R hP hR)]
  inv_val := by
    rw [shf_mul hq0]
    exact shf_one hq0 fun P R hP hR => by simp [inv_mul_cancel₀ (hf P R hP hR)]

theorem ck_ne (i : Fin 2) (P R : ℂ) (hP : P ≠ 0) (hR : R ≠ 0) : ck q i P R ≠ 0 := by
  fin_cases i <;> simp [ck, hP, hR]

include hq0 in
theorem cl_ne (i : Fin 2) (P R : ℂ) (hP : P ≠ 0) (hR : R ≠ 0) : cl q i P R ≠ 0 := by
  fin_cases i <;> simp [cl, hP, hR, hq0]

noncomputable def pp (q : ℂ) (i : Fin 2) (m : ℤ) : ℂ → ℂ → ℂ :=
  if m < 0 then fun _ _ => 0 else if m = 0 then ck q i else cf q i m
noncomputable def pm (q : ℂ) (i : Fin 2) (m : ℤ) : ℂ → ℂ → ℂ :=
  if 0 < m then fun _ _ => 0 else if m = 0 then cl q i else fun P R => -cf q i m P R

theorem shf_comm0 (f g : ℂ → ℂ → ℂ) (hq0 : q ≠ 0) : Commute (shf q 0 0 f) (shf q 0 0 g) := by
  show _ * _ = _ * _
  rw [shf_mul hq0, shf_mul hq0]
  congr 1; funext P R; simp [mul_comm]

/-- from the relation for the difference to the relations for both series -/
theorem split_rel {A : Type} [Ring A] [Algebra ℂ A] (F : ℤ → A) (K L : A) (x : ℤ → A) (t : ℂ)
    (h0 : F 0 = K - L) (hK : ∀ b, K * x b = t • (x b * K)) (hL : ∀ b, t • (L * x b) = x b * L)
    (hF : ∀ a b, F a * x (b - 1) - t • (F (a - 1) * x b) = t • (x (b - 1) * F a) - x b * F (a - 1))
    (P M : ℤ → A) (hP : ∀ m, P m = if m < 0 then 0 else if m = 0 then K else F m)
    (hM : ∀ m, M m = if 0 < m then 0 else if m = 0 then L else -F m) :
    (∀ a b, P a * x (b - 1) - t • (P (a - 1) * x b) = t • (x (b - 1) * P a) - x b * P (a - 1)) ∧
    (∀ a b, M a * x (b - 1) - t • (M (a - 1) * x b) = t • (x (b - 1) * M a) - x b * M (a - 1)) := by
  constructor
  · intro a b
    rcases lt_trichotomy a 0 with h | h | h
    · rw [hP a, hP (a - 1), if_pos h, if_pos (by omega)]; simp
    · subst h; rw [hP 0, hP (0 - 1)]; simp [hK]
    · rw [hP a, if_neg (by omega), if_neg (by omega)]
      by_cases h1 : a = 1
      · subst h1
        have := hF 1 b
        rw [sub_self, h0, sub_mul, smul_sub, hL, mul_sub] at this
        rw [hP (1 - 1)]; simp only [sub_self, lt_irrefl, if_false, if_true]
        calc _ = F 1 * x (b - 1) - (t • (K * x b) - x b * L) - x b * L := by abel
          _ = _ := by rw [this]; abel
      · rw [hP (a - 1), if_neg (by omega), if_neg (by omega)]; exact hF a b
  · intro a b
    rcases lt_trichotomy a 0 with h | h | h
    · rw [hM a, if_neg (by omega), if_neg (by omega), hM (a - 1), if_neg (by omega), if_neg (by omega)]
      have := congrArg Neg.neg (hF a b)
      simp only [neg_mul, mul_neg, smul_neg]
      calc _ = -(F a * x (b - 1) - t • (F (a - 1) * x b)) := by abel
        _ = _ := by rw [this]; abel
    · subst h
      rw [hM 0, if_neg (by omega), if_pos rfl, hM (0 - 1), if_neg (by omega), if_neg (by omega)]
      have := hF 0 b
      rw [h0, sub_mul, hK, mul_sub, smul_sub] at this
      simp only [neg_mul, mul_neg, smul_neg]
      calc _ = -(t • (x (b - 1) * K) - L * x (b - 1) - t • (F (0 - 1) * x b)) + t • (x (b - 1) * K) := by
            abel
        _ = _ := by rw [this]; abel
    · rw [hM a, if_pos h]
      by_cases h1 : a = 1
      · subst h1
        rw [hM (1 - 1)]; simp [hL]
      · rw [hM (a - 1), if_pos (by omega)]; simp

theorem shf_zero (a b : ℤ) : shf q a b (fun _ _ => 0) = 0 := by
  refine shf_ext fun x => ?_
  rw [shf_single]; simp

theorem pp_eq (i : Fin 2) (m : ℤ) : shf q 0 0 (pp q i m) =
    if m < 0 then 0 else if m = 0 then mk q i else mf q i m := by
  unfold pp; split_ifs
  · exact shf_zero 0 0
  · rfl
  · rfl
theorem pm_eq (i : Fin 2) (m : ℤ) : shf q 0 0 (pm q i m) =
    if 0 < m then 0 else if m = 0 then ml q i else -mf q i m := by
  unfold pm; split_ifs
  · exact shf_zero 0 0
  · rfl
  · rw [mf, shf_neg]

include hq0 hq in
theorem pp_sub_pm (i : Fin 2) (m : ℤ) : shf q 0 0 (pp q i m) - shf q 0 0 (pm q i m) = mf q i m := by
  have h2 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (hq 2 (by norm_num))
  have h4 : q ^ 4 - 1 ≠ 0 := sub_ne_zero.2 (hq 4 (by norm_num))
  rw [pp_eq, pm_eq]
  rcases lt_trichotomy m 0 with h | h | h
  · rw [if_pos h, if_neg (by omega), if_neg (by omega)]
    exact LinearMap.ext fun w => by simp
  · subst h; simp [mf_zero hq0 h2 h4]
  · rw [if_neg (by omega), if_neg (by omega), if_pos h]; exact LinearMap.ext fun w => by simp

/-- the big module on `ℤ × ℤ` -/
noncomputable def bigRep : Rep q (ℤ × ℤ →₀ ℂ) where
  xp := mxp q
  xm := mxm q
  phip i m := shf q 0 0 (pp q i m)
  phim i m := shf q 0 0 (pm q i m)
  kp i := dU hq0 (ck q i) (ck_ne i)
  km i := dU hq0 (cl q i) (cl_ne hq0 i)
  phip_zero i := by simp [pp, dU]
  phim_zero i := by simp [pm, dU]
  phip_neg i m h := by rw [pp_eq, if_pos h]
  phim_pos i m h := by rw [pm_eq, if_pos h]
  phi_comm i j m n := ⟨shf_comm0 _ _ hq0, shf_comm0 _ _ hq0, shf_comm0 _ _ hq0⟩
  phip_xp i j := (split_rel (mf q i) (mk q i) (ml q i) (mxp q j) (q ^ (B i j)) (mf_zero hq0
    (sub_ne_zero.2 (hq 2 (by norm_num))) (sub_ne_zero.2 (hq 4 (by norm_num))) i)
    (mk_xp hq0 i j) (ml_xp hq0 i j) (mf_xp hq0 i j) _ _ (pp_eq i) (pm_eq i)).1
  phip_xm i j := (split_rel (mf q i) (mk q i) (ml q i) (mxm q j) (q ^ (-B i j)) (mf_zero hq0
    (sub_ne_zero.2 (hq 2 (by norm_num))) (sub_ne_zero.2 (hq 4 (by norm_num))) i)
    (mk_xm hq0 i j) (ml_xm hq0 i j) (mf_xm hq0 i j) _ _ (pp_eq i) (pm_eq i)).1
  phim_xp i j := (split_rel (mf q i) (mk q i) (ml q i) (mxp q j) (q ^ (B i j)) (mf_zero hq0
    (sub_ne_zero.2 (hq 2 (by norm_num))) (sub_ne_zero.2 (hq 4 (by norm_num))) i)
    (mk_xp hq0 i j) (ml_xp hq0 i j) (mf_xp hq0 i j) _ _ (pp_eq i) (pm_eq i)).2
  phim_xm i j := (split_rel (mf q i) (mk q i) (ml q i) (mxm q j) (q ^ (-B i j)) (mf_zero hq0
    (sub_ne_zero.2 (hq 2 (by norm_num))) (sub_ne_zero.2 (hq 4 (by norm_num))) i)
    (mk_xm hq0 i j) (ml_xm hq0 i j) (mf_xm hq0 i j) _ _ (pp_eq i) (pm_eq i)).2
  xp_xm i j a b := by
    split_ifs with h
    · subst h
      rw [pp_sub_pm hq0 hq, mxp_mxm_eq hq0 i (qq_ne hq0 hq i)]
    · exact mxp_mxm_ne hq0 i j h a b
  xp_xp i j a b := mxp_mxp hq0 i j a b
  xm_xm i j a b := mxm_mxm hq0 i j a b
  serre_xp_one m n := Finset.sum_eq_zero fun σ _ => serre_p0 hq0 _ _ _
  serre_xm_one m n := Finset.sum_eq_zero fun σ _ => serre_m0 hq0 _ _ _
  serre_xp_two m n := Finset.sum_eq_zero fun σ _ => serre_p1 hq0 _ _ _ _
  serre_xm_two m n := Finset.sum_eq_zero fun σ _ => serre_m1 hq0 _ _ _ _

end big
section bigdesc

variable {q : ℂ} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

noncomputable def kk : Fin 2 → ℂ → ℂ → ℂ
  | 0 => fun P _ => P
  | 1 => fun _ R => R

theorem kk_ne (i : Fin 2) (P R : ℂ) (hP : P ≠ 0) (hR : R ≠ 0) : kk i P R ≠ 0 := by
  fin_cases i <;> simp [kk, hP, hR]

noncomputable def bA (q : ℂ) (i : Fin 2) : ℕ → Module.End ℂ (ℤ × ℤ →₀ ℂ)
  | 0 => shf q 0 0 (kk i)
  | 1 => shf q 0 0 fun P R => -(kk i P R)⁻¹
  | _ + 2 => 0

noncomputable def bAm (q : ℂ) (i : Fin 2) : ℕ → Module.End ℂ (ℤ × ℤ →₀ ℂ)
  | 0 => shf q 0 0 fun P R => -(qi q i * (kk i P R)⁻¹)
  | 1 => shf q 0 0 fun P R => qi q i * kk i P R
  | _ + 2 => 0

theorem dU_ext {f g : ℂ → ℂ → ℂ} (hf hg) (h : ∀ P R, P ≠ 0 → R ≠ 0 → f P R = g P R) :
    dU hq0 f hf = dU hq0 g hg := Units.ext (shf_congr hq0 h)

include hq0 in
theorem shf_mul0 (f g : ℂ → ℂ → ℂ) : shf q 0 0 f * shf q 0 0 g = shf q 0 0 (fun P R => f P R * g P R) := by
  rw [shf_mul hq0]
  exact shf_congr hq0 fun P R hP hR => by simp

theorem dU_mul {f g : ℂ → ℂ → ℂ} (hf hg) : dU hq0 f hf * dU hq0 g hg =
    dU hq0 (fun P R => f P R * g P R) (fun P R hP hR => mul_ne_zero (hf P R hP hR) (hg P R hP hR)) := by
  exact Units.ext (shf_mul0 hq0 f g)

theorem dU_comm {f g : ℂ → ℂ → ℂ} (hf hg) : Commute (dU hq0 f hf) (dU hq0 g hg) := by
  show _ * _ = _ * _
  rw [dU_mul, dU_mul]
  exact dU_ext hq0 _ _ fun P R _ _ => mul_comm _ _

theorem dU_comm_shf {f : ℂ → ℂ → ℂ} (hf) (g : ℂ → ℂ → ℂ) :
    Commute (↑(dU hq0 f hf) : Module.End ℂ (ℤ × ℤ →₀ ℂ)) (shf q 0 0 g) := shf_comm0 f g hq0

theorem dU_rel {f : ℂ → ℂ → ℂ} (hf) (a b : ℤ) (g : ℂ → ℂ → ℂ) (t : ℂ)
    (h : ∀ P R, P ≠ 0 → R ≠ 0 → f (P * q ^ a) (R * q ^ b) * g P R = t * (g P R * f P R)) :
    (↑(dU hq0 f hf) : Module.End ℂ (ℤ × ℤ →₀ ℂ)) * shf q a b g =
      t • (shf q a b g * (↑(dU hq0 f hf) : Module.End ℂ (ℤ × ℤ →₀ ℂ))) := by
  show shf q 0 0 f * shf q a b g = t • (shf q a b g * shf q 0 0 f)
  rw [shf_mul hq0, shf_mul hq0, shf_smul, add_zero, zero_add, add_zero, zero_add]
  exact shf_congr hq0 fun P R hP hR => by simpa using h P R hP hR

theorem dU_inv {f : ℂ → ℂ → ℂ} (hf) : (dU hq0 f hf)⁻¹ =
    dU hq0 (fun P R => (f P R)⁻¹) (fun P R hP hR => inv_ne_zero (hf P R hP hR)) := Units.ext rfl

include hq0 in
theorem shf_pow (f : ℂ → ℂ → ℂ) (n : ℕ) : (shf q 0 0 f) ^ n = shf q 0 0 (fun P R => (f P R) ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact (shf_one hq0 fun P R _ _ => pow_zero _).symm
  | succ n ih =>
    rw [pow_succ, ih, shf_mul hq0]
    exact shf_congr hq0 fun P R hP hR => by simp [pow_succ]

theorem dU_pow {f : ℂ → ℂ → ℂ} (hf) (n : ℕ) : (dU hq0 f hf) ^ n =
    dU hq0 (fun P R => (f P R) ^ n) (fun P R hP hR => pow_ne_zero n (hf P R hP hR)) := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact shf_pow hq0 f n

theorem dU_zpow {f : ℂ → ℂ → ℂ} (hf) (n : ℤ) : (dU hq0 f hf) ^ n =
    dU hq0 (fun P R => (f P R) ^ n) (fun P R hP hR => zpow_ne_zero n (hf P R hP hR)) := by
  cases n with
  | ofNat n => simp only [Int.ofNat_eq_natCast, zpow_natCast, dU_pow]
  | negSucc n => simp only [zpow_negSucc, dU_pow, dU_inv]

theorem shf_diag (f : ℂ → ℂ → ℂ) (x : ℤ × ℤ) :
    shf q 0 0 f (Finsupp.single x 1) = f (q ^ x.1) (q ^ x.2) • Finsupp.single x 1 := by
  rw [shf_single]; simp

theorem rhs_p {V : Type} [AddCommGroup V] [Module ℂ V] (a : Fin 2 → ℕ → Module.End ℂ V) (v : V)
    (κ : Fin 2 → ℂ) (hκ : ∀ i, κ i ≠ 0) (h0 : ∀ i, a i 0 v = κ i • v)
    (h1 : ∀ i, a i 1 v = (-(κ i)⁻¹) • v) (hd : ∀ i n, 1 < n → a i n = 0) :
    (∀ n, conv (a 1) (dil (q ^ 2) (a 1)) n v = rp q κ 0 n • v) ∧
    (∀ n, (dil (q ^ 2) (a 0) n - shift (dil (q ^ 2) (a 0)) n) v = rp q κ 1 n • v) := by
  have h00 := h0 0
  have h01 := h1 0
  have h10 := hκ 0
  have h11 := hκ 1
  constructor
  · intro n
    have H1 := convAA (a 1) (q ^ 2) v _ _ (h0 1) (h1 1) (hd 1)
    match n with
    | 0 => rw [H1.1]; simp [rp]
    | 1 => rw [H1.2.1]; simp only [rp]; congr 1; field_simp
    | 2 => rw [H1.2.2.1]; simp only [rp]; congr 1; field_simp
    | n + 3 => rw [H1.2.2.2]; simp [rp]
  · intro n
    match n with
    | 0 => simp [rp, shift, dil, h00]
    | 1 => simp only [rp, shift, dil, h00, h01, LinearMap.sub_apply, LinearMap.smul_apply,
             smul_smul, ← sub_smul]; congr 1; ring
    | 2 => simp only [rp, shift, dil, h00, h01, LinearMap.sub_apply, LinearMap.smul_apply,
             smul_smul, ← sub_smul, hd 0 2 (by norm_num), LinearMap.zero_apply, smul_zero,
             zero_sub, ← neg_smul]; congr 1; ring
    | n + 3 => simp [rp, shift, dil, hd 0 (n + 3) (by omega), hd 0 (n + 2) (by omega)]

include hq0 in
theorem rhs_m {V : Type} [AddCommGroup V] [Module ℂ V] (a : Fin 2 → ℕ → Module.End ℂ V) (v : V)
    (κ : Fin 2 → ℂ) (hκ : ∀ i, κ i ≠ 0) (h0 : ∀ i, a i 0 v = (-(qi q i * (κ i)⁻¹)) • v)
    (h1 : ∀ i, a i 1 v = (qi q i * κ i) • v) (hd : ∀ i n, 1 < n → a i n = 0) :
    (∀ n, conv (a 1) (dil (q ^ 2)⁻¹ (a 1)) n v = rm q κ 0 n • v) ∧
    (∀ n, (shift (dil (q ^ 2)⁻¹ (a 0)) n - dil (q ^ 2)⁻¹ (a 0) n) v = rm q κ 1 n • v) := by
  have q0' : qi q 0 = q ^ 2 := by simp [qi, rr]
  have q1' : qi q 1 = q := by simp [qi, rr]
  have h00 := h0 0
  have h01 := h1 0
  have h10 := hκ 0
  have h11 := hκ 1
  constructor
  · intro n
    have H1 := convAA (a 1) (q ^ 2)⁻¹ v _ _ (h0 1) (h1 1) (hd 1)
    rw [q1'] at H1
    match n with
    | 0 => rw [H1.1]; simp only [rm]; congr 1; field_simp
    | 1 => rw [H1.2.1]; simp only [rm]; congr 1; field_simp; ring
    | 2 => rw [H1.2.2.1]; simp only [rm]; congr 1; field_simp
    | n + 3 => rw [H1.2.2.2]; simp [rm]
  · intro n
    rw [q0'] at h00 h01
    match n with
    | 0 => simp [rm, shift, dil, h00]
    | 1 => simp only [rm, shift, dil, h00, h01, LinearMap.sub_apply, LinearMap.smul_apply,
             smul_smul, ← sub_smul]; congr 1; field_simp; ring
    | 2 => simp only [rm, shift, dil, h00, h01, LinearMap.sub_apply, LinearMap.smul_apply,
             smul_smul, ← sub_smul, hd 0 2 (by norm_num), LinearMap.zero_apply, smul_zero,
             sub_zero]; congr 1; field_simp
    | n + 3 => simp [rm, shift, dil, hd 0 (n + 3) (by omega), hd 0 (n + 2) (by omega)]

include hq0 in
theorem cf_rec (i : Fin 2) (m : ℤ) (P R : ℂ) (hP : P ≠ 0) (hR : R ≠ 0) :
    kk i P R ^ 2 * cf q i (m + 2) P R - (1 + qi q i ^ 2) * cf q i (m + 1) P R
      + qi q i ^ 2 * (kk i P R ^ 2)⁻¹ * cf q i m P R = 0 := by
  have hA := Pw_ne hP m
  have hB := Pw_ne hR m
  have hC := Pw_ne hq0 m
  have t : ∀ x : ℂ, Pw x 2 = (x ^ 2)⁻¹ := fun x => by unfold Pw; rw [zpow_neg]; norm_cast
  generalize hg0 : g0 q = g
  generalize hg1 : g1 q = g'
  fin_cases i <;>
  simp [cf, cp, cm, kk, qi, rr, hg0, hg1, Pw_mul, Pw_div, Pw_inv, Pw_pow, Pw_zero, Pw_add hP,
    Pw_add hR, Pw_add hq0, Pw_one, t] <;>
  field_simp <;> ring

include hq0 in
theorem cf_zero (h2 : q ^ 2 - 1 ≠ 0) (h4 : q ^ 4 - 1 ≠ 0) (i : Fin 2) (P R : ℂ) (hP : P ≠ 0)
    (hR : R ≠ 0) : cf q i 0 P R = ck q i P R - cl q i P R := by
  fin_cases i <;> simp [cf, cp, cm, ck, cl, Pw_zero, g0, g1] <;> field_simp <;> ring

noncomputable def vec (P R : ℂ) : Fin 2 → ℂ := ![P, R]

include hq0 in
theorem scal_p (h2 : q ^ 2 - 1 ≠ 0) (h4 : q ^ 4 - 1 ≠ 0) (i : Fin 2) (P R : ℂ) (hP : P ≠ 0)
    (hR : R ≠ 0) :
    kk i P R ^ 2 * ck q i P R = rp q (vec P R) i 0 ∧
    kk i P R ^ 2 * cf q i 1 P R - (1 + qi q i ^ 2) * ck q i P R = rp q (vec P R) i 1 ∧
    qi q i ^ 2 * (kk i P R ^ 2)⁻¹ * cl q i P R = rp q (vec P R) i 2 := by
  refine ⟨?_, ?_, ?_⟩
  · fin_cases i <;> simp [kk, ck, rp, vec] <;> field_simp
  · fin_cases i <;> simp [cf, cp, cm, ck, cl, kk, rp, vec, qi, rr, Pw_zero, Pw_one, g0, g1] <;>
      field_simp <;> ring
  · fin_cases i <;> simp [kk, cl, rp, vec, qi, rr] <;> field_simp

include hq0 in
theorem scal_m (h2 : q ^ 2 - 1 ≠ 0) (h4 : q ^ 4 - 1 ≠ 0) (i : Fin 2) (P R : ℂ) (hP : P ≠ 0)
    (hR : R ≠ 0) :
    qi q i ^ 2 * (kk i P R ^ 2)⁻¹ * cl q i P R = rm q (vec P R) i 0 ∧
    -(qi q i ^ 2 * (kk i P R ^ 2)⁻¹ * cf q i (-1) P R) - (1 + qi q i ^ 2) * cl q i P R =
      rm q (vec P R) i 1 ∧
    kk i P R ^ 2 * ck q i P R = rm q (vec P R) i 2 := by
  have t : ∀ x : ℂ, Pw x (-1) = x := fun x => by simp [Pw]
  refine ⟨?_, ?_, ?_⟩
  · fin_cases i <;> simp [kk, cl, rm, vec, qi, rr] <;> field_simp
  · fin_cases i <;> simp [cf, cp, cm, ck, cl, kk, rm, vec, qi, rr, Pw_zero, t, g0, g1] <;>
      field_simp <;> ring
  · fin_cases i <;> simp [kk, ck, rm, vec] <;> field_simp

include hq0 hq in
theorem lhs_p (i : Fin 2) (x : ℤ × ℤ) (n : ℕ) :
    conv (fun k => shf q 0 0 (pp q i k)) (conv (bA q i) (dil (qi q i ^ 2) (bA q i))) n
      (Finsupp.single x 1) = rp q (vec (q ^ x.1) (q ^ x.2)) i n • Finsupp.single x 1 := by
  have h2 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (hq 2 (by norm_num))
  have h4 : q ^ 4 - 1 ≠ 0 := sub_ne_zero.2 (hq 4 (by norm_num))
  have hP : q ^ x.1 ≠ 0 := zpow_ne_zero _ hq0
  have hR : q ^ x.2 ≠ 0 := zpow_ne_zero _ hq0
  have hk := kk_ne i _ _ hP hR
  have H := convAA (bA q i) (qi q i ^ 2) (Finsupp.single x 1) _ _ (shf_diag (kk i) x)
    (shf_diag (fun P R => -(kk i P R)⁻¹) x) (by
      intro n hn; obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩; rfl)
  rw [show kk i (q ^ x.1) (q ^ x.2) * -(kk i (q ^ x.1) (q ^ x.2))⁻¹ = -1 by field_simp,
    show (-(kk i (q ^ x.1) (q ^ x.2))⁻¹) ^ 2 = (kk i (q ^ x.1) (q ^ x.2) ^ 2)⁻¹ by
      rw [neg_sq, inv_pow]] at H
  have H' := conv3 (fun k : ℕ => shf q 0 0 (pp q i k)) _ _ _ _ _ H.1 H.2.1 H.2.2.1 H.2.2.2
  have S := scal_p hq0 h2 h4 i _ _ hP hR
  have T := fun m => cf_rec hq0 i m _ _ hP hR
  have Z := cf_zero hq0 h2 h4 i _ _ hP hR
  have p0 : pp q i ((0 : ℕ) : ℤ) = ck q i := by simp [pp]
  have ps : ∀ k : ℕ, pp q i ((k + 1 : ℕ) : ℤ) = cf q i (k + 1) := by
    intro k; unfold pp; rw [if_neg (by omega), if_neg (by omega)]; push_cast; rfl
  match n with
  | 0 => rw [H'.1]; simp only [shf_diag, p0, smul_smul]; rw [S.1]
  | 1 =>
    rw [H'.2.1]
    have p1 := ps 0
    simp only [Nat.cast_zero, zero_add] at p1
    simp only [shf_diag, p0, p1, smul_smul, ← add_smul]; congr 1; rw [← S.2.1]; ring
  | 2 =>
    have h := H'.2.2 0
    have p1 := ps 0
    have p2 := ps 1
    simp only [Nat.cast_zero, Nat.cast_one, zero_add, Nat.reduceAdd, Int.reduceAdd] at h p1 p2
    rw [h]
    have p0' : pp q i 0 = ck q i := by simp [pp]
    simp only [shf_diag, p0, p0', p1, p2, smul_smul, ← add_smul]; congr 1
    have T0 := T 0
    simp only [zero_add] at T0
    linear_combination T0 + S.2.2 - (qi q i ^ 2 * (kk i (q ^ x.1) (q ^ x.2) ^ 2)⁻¹) * Z
  | n + 3 =>
    have h := H'.2.2 (n + 1)
    have p1 := ps n
    have p2 := ps (n + 1)
    have p3 := ps (n + 2)
    have hz : rp q (vec (q ^ x.1) (q ^ x.2)) i (n + 3) = 0 := by fin_cases i <;> rfl
    rw [show n + 3 = n + 1 + 2 from rfl, h, show n + 1 + 2 = n + 2 + 1 from rfl]
    simp only [shf_diag, p1, p2, p3, smul_smul, ← add_smul]; congr 1
    have T0 := T (n + 1)
    rw [show n + 2 + 1 = n + 3 from rfl, hz]
    push_cast
    rw [show (n : ℤ) + 2 + 1 = n + 1 + 2 by ring]
    linear_combination T0

include hq0 hq in
theorem lhs_m (i : Fin 2) (x : ℤ × ℤ) (n : ℕ) :
    conv (fun k => shf q 0 0 (pm q i (-k))) (conv (bAm q i) (dil (qi q i ^ 2)⁻¹ (bAm q i))) n
      (Finsupp.single x 1) = rm q (vec (q ^ x.1) (q ^ x.2)) i n • Finsupp.single x 1 := by
  have h2 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (hq 2 (by norm_num))
  have h4 : q ^ 4 - 1 ≠ 0 := sub_ne_zero.2 (hq 4 (by norm_num))
  have hP : q ^ x.1 ≠ 0 := zpow_ne_zero _ hq0
  have hR : q ^ x.2 ≠ 0 := zpow_ne_zero _ hq0
  have hk := kk_ne i _ _ hP hR
  have hQ := qi_ne (q := q) hq0 i
  have H := convAA (bAm q i) (qi q i ^ 2)⁻¹ (Finsupp.single x 1) _ _
    (shf_diag (fun P R => -(qi q i * (kk i P R)⁻¹)) x)
    (shf_diag (fun P R => qi q i * kk i P R) x) (by
      intro n hn; obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩; rfl)
  rw [show (-(qi q i * (kk i (q ^ x.1) (q ^ x.2))⁻¹)) ^ 2 =
      qi q i ^ 2 * (kk i (q ^ x.1) (q ^ x.2) ^ 2)⁻¹ by field_simp,
    show (1 + (qi q i ^ 2)⁻¹) * (-(qi q i * (kk i (q ^ x.1) (q ^ x.2))⁻¹) *
      (qi q i * kk i (q ^ x.1) (q ^ x.2))) = -(1 + qi q i ^ 2) by field_simp; ring,
    show (qi q i ^ 2)⁻¹ * (qi q i * kk i (q ^ x.1) (q ^ x.2)) ^ 2 =
      kk i (q ^ x.1) (q ^ x.2) ^ 2 by field_simp] at H
  have H' := conv3 (fun k : ℕ => shf q 0 0 (pm q i (-k))) _ _ _ _ _ H.1 H.2.1 H.2.2.1 H.2.2.2
  have S := scal_m hq0 h2 h4 i _ _ hP hR
  have T := fun m => cf_rec hq0 i m _ _ hP hR
  have Z := cf_zero hq0 h2 h4 i _ _ hP hR
  have p0 : pm q i (-((0 : ℕ) : ℤ)) = cl q i := by simp [pm]
  have ps : ∀ k : ℕ, pm q i (-((k + 1 : ℕ) : ℤ)) = fun P R => -cf q i (-(k + 1)) P R := by
    intro k; unfold pm; rw [if_neg (by omega), if_neg (by omega)]; push_cast; rfl
  match n with
  | 0 => rw [H'.1]; simp only [shf_diag, p0, smul_smul]; rw [S.1]
  | 1 =>
    rw [H'.2.1]
    have p1 := ps 0
    simp only [Nat.cast_zero, zero_add] at p1
    simp only [shf_diag, p0, p1, smul_smul, ← add_smul]; congr 1; rw [← S.2.1]; ring
  | 2 =>
    have h := H'.2.2 0
    have p1 := ps 0
    have p2 := ps 1
    simp only [Nat.cast_zero, Nat.cast_one, zero_add, Nat.reduceAdd, Int.reduceAdd] at h p1 p2
    rw [h]
    have p0' : pm q i (-0) = cl q i := by simp [pm]
    simp only [shf_diag, p0, p0', p1, p2, smul_smul, ← add_smul]; congr 1
    have T0 := T (-2)
    simp only [Int.reduceAdd, Int.reduceNeg, neg_add_cancel] at T0 ⊢
    linear_combination -T0 + S.2.2 + (kk i (q ^ x.1) (q ^ x.2) ^ 2) * Z
  | n + 3 =>
    have h := H'.2.2 (n + 1)
    have p1 := ps n
    have p2 := ps (n + 1)
    have p3 := ps (n + 2)
    have hz : rm q (vec (q ^ x.1) (q ^ x.2)) i (n + 3) = 0 := by fin_cases i <;> rfl
    rw [show n + 3 = n + 1 + 2 from rfl, h, show n + 1 + 2 = n + 2 + 1 from rfl]
    simp only [shf_diag, p1, p2, p3, smul_smul, ← add_smul]; congr 1
    have T0 := T (-(n + 3))
    rw [show n + 2 + 1 = n + 3 from rfl, hz]
    push_cast
    rw [show -((n : ℤ) + 3) + 2 = -(n + 1) by ring, show -((n : ℤ) + 3) + 1 = -(n + 1 + 1) by ring] at T0
    rw [show -((n : ℤ) + 2 + 1) = -(n + 3) by ring]
    linear_combination -T0

theorem dU_inv_val {f : ℂ → ℂ → ℂ} (hf) :
    (↑(dU hq0 f hf)⁻¹ : Module.End ℂ (ℤ × ℤ →₀ ℂ)) = shf q 0 0 (fun P R => (f P R)⁻¹) := rfl

theorem bd1 (i : Fin 2) : bA q i 0 = (↑(dU hq0 (fun P R => (kk i P R)⁻¹) fun P R hP hR =>
    inv_ne_zero (kk_ne i P R hP hR))⁻¹ : Module.End ℂ (ℤ × ℤ →₀ ℂ)) := by
  rw [dU_inv_val]
  exact shf_congr hq0 fun P R hP hR => by simp

theorem bd2 (i : Fin 2) (z : ℂ) (hz : z ≠ 0) : bAm q i 0 =
    z • (↑(dU hq0 (fun P R => -(z * (qi q i)⁻¹ * kk i P R)) fun P R hP hR =>
    neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hz (inv_ne_zero (qi_ne hq0 i)))
      (kk_ne i P R hP hR)))⁻¹ : Module.End ℂ (ℤ × ℤ →₀ ℂ)) := by
  show shf q 0 0 (fun P R => -(qi q i * (kk i P R)⁻¹)) =
    z • shf q 0 0 (fun P R => (-(z * (qi q i)⁻¹ * kk i P R))⁻¹)
  rw [shf_smul]
  refine shf_congr hq0 fun P R hP hR => ?_
  have := kk_ne i P R hP hR
  have := qi_ne (q := q) hq0 i
  field_simp

include hq0 in
theorem bd3 (i : Fin 2) : bA q i 0 * bAm q i 0 = (-qi q i) • (1 : Module.End ℂ (ℤ × ℤ →₀ ℂ)) := by
  have one : (1 : Module.End ℂ (ℤ × ℤ →₀ ℂ)) = shf q 0 0 (fun _ _ => 1) :=
    (shf_one hq0 (fun _ _ _ _ => rfl)).symm
  show shf q 0 0 (kk i) * shf q 0 0 (fun P R => -(qi q i * (kk i P R)⁻¹)) = _
  rw [one, shf_mul0 hq0, shf_smul]
  refine shf_congr hq0 fun P R hP hR => ?_
  have := kk_ne i P R hP hR
  field_simp

include hq0 in
theorem bd4 (i : Fin 2) : bA q i 0 = (qi q i)⁻¹ • bAm q i 1 := by
  show shf q 0 0 (kk i) = (qi q i)⁻¹ • shf q 0 0 (fun P R => qi q i * kk i P R)
  rw [shf_smul]
  refine shf_congr hq0 fun P R hP hR => ?_
  have := qi_ne (q := q) hq0 i
  field_simp

include hq0 in
theorem bd5 (i : Fin 2) : bA q i 1 = (qi q i)⁻¹ • bAm q i 0 := by
  show shf q 0 0 (fun P R => -(kk i P R)⁻¹) =
    (qi q i)⁻¹ • shf q 0 0 (fun P R => -(qi q i * (kk i P R)⁻¹))
  rw [shf_smul]
  refine shf_congr hq0 fun P R hP hR => ?_
  have := qi_ne (q := q) hq0 i
  have := kk_ne i P R hP hR
  field_simp

/-- the truncation structure on the big module -/
noncomputable def bigDesc {zp : Fin 2 → ℂ} (hz : Admissible zp) : Descent zp (bigRep hq0 hq) where
  bp i := dU hq0 (fun P R => (kk i P R)⁻¹) fun P R hP hR => inv_ne_zero (kk_ne i P R hP hR)
  bm i := dU hq0 (fun P R => -(zp i * (qi q i)⁻¹ * kk i P R)) fun P R hP hR =>
    neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (hz.1 i) (inv_ne_zero (qi_ne hq0 i))) (kk_ne i P R hP hR))
  bp_prod i := by
    rw [dU_zpow, dU_zpow, dU_mul]
    refine dU_ext hq0 _ (ck_ne i) fun P R hP hR => ?_
    fin_cases i <;> simp [cartan, kk, ck, zpow_neg] <;> norm_cast <;> field_simp
  bm_prod i := by
    rw [dU_zpow, dU_zpow, dU_mul]
    refine dU_ext hq0 _ (cl_ne hq0 i) fun P R hP hR => ?_
    have z0 := hz.1 0
    have z1 := hz.1 1
    have e0 : zp 0 ^ 2 = zp 1 ^ 2 := by
      have := hz.2.1
      simp [cartan, zpow_neg] at this
      norm_cast at this
      field_simp at this
      exact this
    have e1 : zp 1 ^ 2 = -zp 0 := by
      have : zp 0 ^ (-1 : ℤ) * zp 1 ^ (2 : ℤ) = -1 := hz.2.2
      have t : zp 1 ^ (2 : ℤ) = zp 1 ^ 2 := by norm_cast
      rw [zpow_neg_one, t] at this
      field_simp at this
      linear_combination this
    fin_cases i
    · simp [cartan, kk, cl, zpow_neg, qi, rr]
      norm_cast
      field_simp
      linear_combination e0
    · simp [cartan, kk, cl, zpow_neg, qi, rr]
      norm_cast
      field_simp
      linear_combination -e1
  b_comm i j := ⟨dU_comm hq0 _ _, dU_comm hq0 _ _, dU_comm hq0 _ _⟩
  b_phi i j m := ⟨dU_comm_shf hq0 _ (pp q j m), dU_comm_shf hq0 _ (pm q j m),
    dU_comm_shf hq0 _ (pp q j m), dU_comm_shf hq0 _ (pm q j m)⟩
  bp_xp i j m := by
    refine dU_rel hq0 _ (-dx j) (-dy j) (cp q j m) _ fun P R hP hR => ?_
    fin_cases i <;> fin_cases j <;> simp [kk, dx, dy, qi, rr, zpow_neg] <;> ring
  bp_xm i j m := by
    refine dU_rel hq0 _ (dx j) (dy j) (cm q j m) _ fun P R hP hR => ?_
    fin_cases i <;> fin_cases j <;> simp [kk, dx, dy, qi, rr, zpow_neg] <;> ring
  bm_xp i j m := by
    refine dU_rel hq0 _ (-dx j) (-dy j) (cp q j m) _ fun P R hP hR => ?_
    fin_cases i <;> fin_cases j <;> simp [kk, dx, dy, qi, rr, zpow_neg] <;> ring
  bm_xm i j m := by
    refine dU_rel hq0 _ (dx j) (dy j) (cm q j m) _ fun P R hP hR => ?_
    fin_cases i <;> fin_cases j <;> simp [kk, dx, dy, qi, rr, zpow_neg] <;> ring
  Ap := bA q
  Am := bAm q
  Ap_zero := bd1 hq0
  Am_zero i := bd2 hq0 i (zp i) (hz.1 i)
  phip_one n := by
    refine shf_ext fun x => ?_
    have h := lhs_p hq0 hq 0 x n
    rw [show qi q 0 ^ 2 = q ^ 4 by simp [qi, rr]; ring] at h
    refine h.trans ((rhs_p (bA q) _ (vec (q ^ x.1) (q ^ x.2)) ?_ ?_ ?_ ?_).1 n).symm
    · intro i; fin_cases i <;> exact zpow_ne_zero _ hq0
    · intro i; rw [show bA q i 0 = shf q 0 0 (kk i) from rfl, shf_diag]; fin_cases i <;> rfl
    · intro i; rw [show bA q i 1 = shf q 0 0 (fun P R => -(kk i P R)⁻¹) from rfl, shf_diag]
      fin_cases i <;> rfl
    · intro i n hn; obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩; rfl
  phip_two n := by
    refine shf_ext fun x => ?_
    have h := lhs_p hq0 hq 1 x n
    rw [show qi q 1 ^ 2 = q ^ 2 by simp [qi, rr]] at h
    refine h.trans ((rhs_p (bA q) _ (vec (q ^ x.1) (q ^ x.2)) ?_ ?_ ?_ ?_).2 n).symm
    · intro i; fin_cases i <;> exact zpow_ne_zero _ hq0
    · intro i; rw [show bA q i 0 = shf q 0 0 (kk i) from rfl, shf_diag]; fin_cases i <;> rfl
    · intro i; rw [show bA q i 1 = shf q 0 0 (fun P R => -(kk i P R)⁻¹) from rfl, shf_diag]
      fin_cases i <;> rfl
    · intro i n hn; obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩; rfl
  phim_one n := by
    refine shf_ext fun x => ?_
    have h := lhs_m hq0 hq 0 x n
    rw [show qi q 0 ^ 2 = q ^ 4 by simp [qi, rr]; ring] at h
    refine h.trans ((rhs_m hq0 (bAm q) _ (vec (q ^ x.1) (q ^ x.2)) ?_ ?_ ?_ ?_).1 n).symm
    · intro i; fin_cases i <;> exact zpow_ne_zero _ hq0
    · intro i; rw [show bAm q i 0 = shf q 0 0 (fun P R => -(qi q i * (kk i P R)⁻¹)) from rfl, shf_diag]
      fin_cases i <;> rfl
    · intro i; rw [show bAm q i 1 = shf q 0 0 (fun P R => qi q i * kk i P R) from rfl, shf_diag]
      fin_cases i <;> rfl
    · intro i n hn; obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩; rfl
  phim_two n := by
    refine shf_ext fun x => ?_
    have h := lhs_m hq0 hq 1 x n
    rw [show qi q 1 ^ 2 = q ^ 2 by simp [qi, rr]] at h
    refine h.trans ((rhs_m hq0 (bAm q) _ (vec (q ^ x.1) (q ^ x.2)) ?_ ?_ ?_ ?_).2 n).symm
    · intro i; fin_cases i <;> exact zpow_ne_zero _ hq0
    · intro i; rw [show bAm q i 0 = shf q 0 0 (fun P R => -(qi q i * (kk i P R)⁻¹)) from rfl, shf_diag]
      fin_cases i <;> rfl
    · intro i; rw [show bAm q i 1 = shf q 0 0 (fun P R => qi q i * kk i P R) from rfl, shf_diag]
      fin_cases i <;> rfl
    · intro i n hn; obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩; rfl
  Ap_deg i n hn := by obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩; rfl
  Am_deg i n hn := by obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩; rfl
  A_norm := bd3 hq0
  A_match_zero := bd4 hq0
  A_match_one := bd5 hq0

end bigdesc
section sub

variable {q : ℂ} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

include hq0 hq in
theorem zpow_inj {m n : ℤ} (h : q ^ m = q ^ n) : m = n := by
  have key : ∀ a b : ℤ, a < b → q ^ a = q ^ b → False := by
    intro a b hab h
    apply hq (b - a).toNat (by omega)
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ hq0, h, div_self (zpow_ne_zero _ hq0)]
  rcases lt_trichotomy m n with h1 | h1 | h1
  · exact (key _ _ h1 h).elim
  · exact h1
  · exact (key _ _ h1 h.symm).elim

/-- support of the two modules, `c = 3` and `c = 2` -/
def St (c : ℕ) : Set (ℤ × ℤ) := {x | ∃ α β : ℕ, x.1 = c + 2 * α ∧ x.2 = 1 + β ∧ x.2 < x.1}

noncomputable def WW (c : ℕ) : Submodule ℂ (ℤ × ℤ →₀ ℂ) := Finsupp.supported ℂ ℂ (St c)

theorem single_mem {c : ℕ} {x : ℤ × ℤ} (hx : x ∈ St c) (t : ℂ) : Finsupp.single x t ∈ WW c :=
  Finsupp.single_mem_supported ℂ t hx

theorem WW_le {c : ℕ} {U : Submodule ℂ (ℤ × ℤ →₀ ℂ)} (h : ∀ x ∈ St c, Finsupp.single x 1 ∈ U) :
    WW c ≤ U := by
  unfold WW
  rw [Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

theorem shf_pres {c : ℕ} {a b : ℤ} {f : ℂ → ℂ → ℂ}
    (h : ∀ x ∈ St c, (x.1 + a, x.2 + b) ∈ St c ∨ f (q ^ x.1) (q ^ x.2) = 0) :
    ∀ w ∈ WW c, shf q a b f w ∈ WW c := by
  have : WW c ≤ (WW c).comap (shf q a b f) := by
    apply WW_le
    intro x hx
    rw [Submodule.mem_comap, shf_single]
    rcases h x hx with h | h
    · exact single_mem h _
    · rw [h]; simp
  exact fun w hw => this hw

theorem diag_pres {c : ℕ} (f : ℂ → ℂ → ℂ) : ∀ w ∈ WW c, shf q 0 0 f w ∈ WW c :=
  shf_pres fun x hx => Or.inl (by simpa using hx)

include hq0 in
theorem xm_pres {c : ℕ} (i : Fin 2) (m : ℤ) : ∀ w ∈ WW c, mxm q i m w ∈ WW c := by
  apply shf_pres
  rintro ⟨p, r⟩ ⟨α, β, h1, h2, h3⟩
  simp only at h1 h2 h3
  fin_cases i
  · left
    exact ⟨α + 1, β, by simp [dx, h1]; ring, by simp [dy, h2], by simp [dx, dy]; omega⟩
  · by_cases h : r + 1 < p
    · left
      exact ⟨α, β + 1, by simp [dx, h1], by simp [dy, h2]; ring, by simpa [dx, dy] using h⟩
    · right
      have : p = r + 1 := by omega
      subst this
      have hR : q ^ r ≠ 0 := zpow_ne_zero _ hq0
      simp only [cm, Fin.mk_one, zpow_add₀ hq0, zpow_one]
      field_simp
      ring

include hq0 in
theorem xp_pres {c : ℕ} (hc : c = 2 ∨ c = 3) (i : Fin 2) (m : ℤ) :
    ∀ w ∈ WW c, mxp q i m w ∈ WW c := by
  apply shf_pres
  rintro ⟨p, r⟩ ⟨α, β, h1, h2, h3⟩
  simp only at h1 h2 h3
  fin_cases i
  · by_cases h : r < p - 2
    · left
      have : 0 < α := by omega
      exact ⟨α - 1, β, by simp [dx, h1]; omega, by simp [dy, h2], by simp [dx, dy]; omega⟩
    · right
      have hR : q ^ r ≠ 0 := zpow_ne_zero _ hq0
      have : p = r + 1 ∨ p = r + 2 := by omega
      rcases this with h | h
      · subst h
        have e : (q ^ r) ^ 2 * q ^ 2 - (q ^ (r + 1)) ^ 2 = 0 := by rw [zpow_add₀ hq0, zpow_one]; ring
        simp [cp, e]
      · subst h
        have e : (q ^ r) ^ 2 * q ^ 4 - (q ^ (r + 2)) ^ 2 = 0 := by
          rw [zpow_add₀ hq0]; norm_cast; ring
        simp [cp, e]
  · by_cases h : 1 < r
    · left
      exact ⟨α, β - 1, by simp [dx, h1], by simp [dy, h2]; omega, by simp [dx, dy]; omega⟩
    · right
      have : r = 1 := by omega
      subst this
      simp [cp]

include hq0 in
theorem WW_stable {c : ℕ} (hc : c = 2 ∨ c = 3) : Stable (bigRep hq0 hq) (WW c) :=
  ⟨fun i m => xp_pres hq0 hc i m, fun i m => xm_pres hq0 i m, fun i m => diag_pres (pp q i m),
    fun i m => diag_pres (pm q i m), fun i => diag_pres (fun P R => (ck q i P R)⁻¹),
    fun i => diag_pres (fun P R => (cl q i P R)⁻¹)⟩

theorem shf_apply0 (f : ℂ → ℂ → ℂ) (u : ℤ × ℤ →₀ ℂ) (z : ℤ × ℤ) :
    shf q 0 0 f u z = f (q ^ z.1) (q ^ z.2) * u z := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, Finsupp.add_apply, hu, hv, Finsupp.add_apply, mul_add]
  | single x t =>
    rw [shf_single]
    simp only [add_zero, Prod.mk.eta, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · simp

include hq0 hq in
theorem ck_sep {x y : ℤ × ℤ} (h : ∀ i, ck q i (q ^ x.1) (q ^ x.2) = ck q i (q ^ y.1) (q ^ y.2)) :
    x = y := by
  have h0 := h 0
  have h1 := h 1
  have a1 := zpow_ne_zero x.1 hq0
  have a2 := zpow_ne_zero x.2 hq0
  have b1 := zpow_ne_zero y.1 hq0
  have b2 := zpow_ne_zero y.2 hq0
  have e1 : q ^ x.1 = q ^ y.1 := by
    have := congrArg₂ (· * ·) h0 h1
    simp only [ck] at this
    field_simp at this
    first
      | exact this
      | exact this.symm
      | linear_combination this
      | linear_combination -this
  have c1 := zpow_inj hq0 hq e1
  simp only [ck] at h0
  rw [e1] at h0
  have e2 : q ^ (2 * x.2) = q ^ (2 * y.2) := by
    field_simp at h0
    rw [mul_comm 2 x.2, mul_comm 2 y.2, zpow_mul, zpow_mul]
    norm_cast
  have c2 := zpow_inj hq0 hq e2
  exact Prod.ext c1 (by omega)

include hq0 hq in
theorem cl_sep {x y : ℤ × ℤ} (h : ∀ i, cl q i (q ^ x.1) (q ^ x.2) = cl q i (q ^ y.1) (q ^ y.2)) :
    x = y := by
  have h0 := h 0
  have h1 := h 1
  have a1 := zpow_ne_zero x.1 hq0
  have a2 := zpow_ne_zero x.2 hq0
  have b1 := zpow_ne_zero y.1 hq0
  have b2 := zpow_ne_zero y.2 hq0
  have e1 : q ^ x.1 = q ^ y.1 := by
    have := congrArg₂ (· * ·) h0 h1
    simp only [cl] at this
    field_simp at this
    first
      | exact this
      | exact this.symm
      | linear_combination this
      | linear_combination -this
  have c1 := zpow_inj hq0 hq e1
  simp only [cl] at h1
  rw [e1] at h1
  have e2 : q ^ (2 * x.2) = q ^ (2 * y.2) := by
    field_simp at h1
    rw [mul_comm 2 x.2, mul_comm 2 y.2, zpow_mul, zpow_mul]
    norm_cast
  have c2 := zpow_inj hq0 hq e2
  exact Prod.ext c1 (by omega)

include hq0 hq in
/-- a nonzero subspace stable under the diagonal operators contains a basis vector -/
theorem basis_in {U : Submodule ℂ (ℤ × ℤ →₀ ℂ)} (hU : ∀ i, ∀ u ∈ U, mk q i u ∈ U) :
    ∀ n : ℕ, ∀ u ∈ U, u ≠ 0 → u.support.card ≤ n → ∃ x ∈ u.support, Finsupp.single x 1 ∈ U := by
  intro n
  induction n with
  | zero =>
    intro u hu h0 hc
    exact absurd (Finsupp.card_support_eq_zero.1 (Nat.le_zero.1 hc)) h0
  | succ n ih =>
    intro u hu h0 hc
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.2 h0
    have hux := Finsupp.mem_support_iff.1 hx
    by_cases hall : ∀ y ∈ u.support, y = x
    · refine ⟨x, hx, ?_⟩
      have : Finsupp.single x 1 = (u x)⁻¹ • u := by
        ext z
        by_cases hz : z = x
        · subst hz; simp [hux]
        · have : u z = 0 := by
            by_contra h; exact hz (hall z (Finsupp.mem_support_iff.2 h))
          simp [this, Finsupp.single_apply, Ne.symm hz]
      rw [this]; exact U.smul_mem _ hu
    · push Not at hall
      obtain ⟨y, hy, hyx⟩ := hall
      obtain ⟨i, hi⟩ : ∃ i, ck q i (q ^ x.1) (q ^ x.2) ≠ ck q i (q ^ y.1) (q ^ y.2) := by
        by_contra h; push Not at h; exact hyx (ck_sep hq0 hq h).symm
      let u' := mk q i u - ck q i (q ^ y.1) (q ^ y.2) • u
      have hval : ∀ z, u' z = (ck q i (q ^ z.1) (q ^ z.2) - ck q i (q ^ y.1) (q ^ y.2)) * u z := by
        intro z
        simp only [u', mk, Finsupp.sub_apply, Finsupp.smul_apply, shf_apply0, smul_eq_mul]; ring
      have hsub : u'.support ⊆ u.support.erase y := by
        intro z hz
        rw [Finsupp.mem_support_iff, hval] at hz
        rw [Finset.mem_erase, Finsupp.mem_support_iff]
        refine ⟨?_, right_ne_zero_of_mul hz⟩
        rintro rfl; simp at hz
      obtain ⟨z, hz, hz2⟩ := ih u' (U.sub_mem (hU i u hu) (U.smul_mem _ hu)) (by
          intro h
          have := hval x
          rw [h, Finsupp.zero_apply, eq_comm, mul_eq_zero] at this
          exact this.elim (fun h => hi (sub_eq_zero.1 h)) hux) (by
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hy] at h1
          omega)
      exact ⟨z, Finset.mem_of_mem_erase (hsub hz), hz2⟩

theorem mv {U : Submodule ℂ (ℤ × ℤ →₀ ℂ)} {a b : ℤ} {f : ℂ → ℂ → ℂ} (hU : ∀ u ∈ U, shf q a b f u ∈ U)
    {p r p' r' : ℤ} (h : Finsupp.single (p, r) 1 ∈ U) (hf : f (q ^ p) (q ^ r) ≠ 0)
    (hp : p + a = p') (hr : r + b = r') : Finsupp.single (p', r') 1 ∈ U := by
  have h1 := hU _ h
  rw [shf_single] at h1
  have h2 := U.smul_mem (f (q ^ p) (q ^ r))⁻¹ h1
  simpa [hp, hr, hf] using h2

include hq0 hq in
theorem g_ne : g0 q ≠ 0 ∧ g1 q ≠ 0 := by
  have h2 : q ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (hq 2 (by norm_num))
  have h4 : q ^ 4 - 1 ≠ 0 := sub_ne_zero.2 (hq 4 (by norm_num))
  constructor
  · unfold g0
    apply inv_ne_zero
    have : (q ^ 4 - 1) * (q ^ 4 - 1) / (q ^ 4 * q ^ 2) ≠ 0 :=
      div_ne_zero (mul_ne_zero h4 h4) (mul_ne_zero (pow_ne_zero _ hq0) (pow_ne_zero _ hq0))
    convert this using 1; field_simp
  · unfold g1
    apply inv_ne_zero
    have : (q ^ 2 - 1) * (q ^ 2 - 1) / (q ^ 2 * q) ≠ 0 :=
      div_ne_zero (mul_ne_zero h2 h2) (mul_ne_zero (pow_ne_zero _ hq0) hq0)
    convert this using 1; field_simp

include hq0 hq in
theorem sq_ne {a b : ℤ} (k : ℕ) (h : 2 * a + k ≠ 2 * b) : (q ^ a) ^ 2 * q ^ k - (q ^ b) ^ 2 ≠ 0 := by
  intro h1
  apply h
  apply zpow_inj hq0 hq
  rw [zpow_add₀ hq0, mul_comm 2 a, mul_comm 2 b, zpow_mul, zpow_mul, zpow_natCast]
  norm_cast at h1 ⊢
  linear_combination h1

include hq0 hq in
theorem all_in {c : ℕ} (hc : c = 2 ∨ c = 3) {U : Submodule ℂ (ℤ × ℤ →₀ ℂ)}
    (h1 : ∀ i, ∀ u ∈ U, mxp q i 0 u ∈ U) (h2 : ∀ i, ∀ u ∈ U, mxm q i 0 u ∈ U)
    {x : ℤ × ℤ} (hx : x ∈ St c) (hxU : Finsupp.single x 1 ∈ U) : WW c ≤ U := by
  have G := g_ne hq0 hq
  have nz : ∀ a : ℤ, q ^ a ≠ 0 := fun a => zpow_ne_zero a hq0
  have d1 : ∀ (β : ℕ) (p : ℤ), Finsupp.single (p, (1 : ℤ) + β) 1 ∈ U → Finsupp.single (p, (1 : ℤ)) 1 ∈ U := by
    intro β
    induction β with
    | zero => intro p h; simpa using h
    | succ β ih =>
      intro p h
      apply ih p
      refine mv (h1 1) h ?_ (by simp [dx]) (by simp [dy]; ring)
      have := sq_ne hq0 hq (a := 0) (b := (1 : ℤ) + (β + 1 : ℕ)) 2 (by push_cast; omega)
      simp only [zpow_zero, one_pow, one_mul] at this
      simp only [cp, Pw_zero, mul_one]
      exact mul_ne_zero (neg_ne_zero.2 G.2) (div_ne_zero this
        (mul_ne_zero (pow_ne_zero _ hq0) (pow_ne_zero _ (nz _))))
  have d2 : ∀ α : ℕ, Finsupp.single ((c : ℤ) + 2 * α, (1 : ℤ)) 1 ∈ U →
      Finsupp.single ((c : ℤ), (1 : ℤ)) 1 ∈ U := by
    intro α
    induction α with
    | zero => intro h; simpa using h
    | succ α ih =>
      intro h
      apply ih
      refine mv (h1 0) h ?_ (by simp [dx]; ring) (by simp [dy])
      have a1 := sq_ne hq0 hq (a := 1) (b := (c : ℤ) + 2 * (α + 1 : ℕ)) 4 (by push_cast; omega)
      have a2 := sq_ne hq0 hq (a := 1) (b := (c : ℤ) + 2 * (α + 1 : ℕ)) 2 (by push_cast; omega)
      simp only [cp, Pw_zero, mul_one]
      exact mul_ne_zero (neg_ne_zero.2 G.1) (div_ne_zero (mul_ne_zero a1 a2)
        (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (nz _)) (pow_ne_zero _ (nz _))) (pow_ne_zero _ hq0)))
  have hbase : Finsupp.single ((c : ℤ), (1 : ℤ)) 1 ∈ U := by
    obtain ⟨p, r⟩ := x
    obtain ⟨α, β, e1, e2, e3⟩ := hx
    simp only at e1 e2 e3
    subst e1 e2
    exact d2 α (d1 β _ hxU)
  have u1 : ∀ α : ℕ, Finsupp.single ((c : ℤ) + 2 * α, (1 : ℤ)) 1 ∈ U := by
    intro α
    induction α with
    | zero => simpa using hbase
    | succ α ih =>
      refine mv (h2 0) ih ?_ (by simp [dx]; ring) (by simp [dy])
      simp [cm, Pw_zero]
  have u2 : ∀ (β α : ℕ), (1 : ℤ) + β < c + 2 * α →
      Finsupp.single ((c : ℤ) + 2 * α, (1 : ℤ) + β) 1 ∈ U := by
    intro β
    induction β with
    | zero => intro α _; simpa using u1 α
    | succ β ih =>
      intro α h
      push_cast at h
      refine mv (h2 1) (ih α (by omega)) ?_ (by simp [dx]) (by simp [dy]; ring)
      have a2 := sq_ne hq0 hq (a := (1 : ℤ) + β) (b := (c : ℤ) + 2 * α) 2 (by push_cast; omega)
      simp only [cm, Pw_zero, mul_one]
      have hP := nz ((c : ℤ) + 2 * α)
      intro h0
      apply a2
      field_simp at h0
      linear_combination -h0
  apply WW_le
  rintro ⟨p, r⟩ ⟨α, β, e1, e2, e3⟩
  simp only at e1 e2 e3
  subst e1 e2
  exact u2 β α e3

end sub

section model2

variable {q : ℂ} (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) {c : ℕ} (hc : c = 2 ∨ c = 3)

/-- the simple module -/
noncomputable def mod : Rep q (WW c) := resRep (bigRep hq0 hq) (WW c) (WW_stable hq0 hq hc)

theorem base_mem (hc : c = 2 ∨ c = 3) : ((c : ℤ), (1 : ℤ)) ∈ St c :=
  ⟨0, 0, by simp, by simp, by simp only; omega⟩

theorem mod_simple : Simple (mod hq0 hq hc) := by
  constructor
  · refine ⟨⟨⟨_, single_mem (base_mem hc) 1⟩, 0, ?_⟩⟩
    intro h
    have := congrArg (fun w : WW c => (w : ℤ × ℤ →₀ ℂ) ((c : ℤ), (1 : ℤ))) h
    simp at this
  · intro U hU
    by_cases h : U = ⊥
    · exact Or.inl h
    right
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    let U' := U.map (WW c).subtype
    have t1 : ∀ i, ∀ w ∈ U', mk q i w ∈ U' := by
      rintro i _ ⟨w, hw, rfl⟩
      refine ⟨_, hU.2.2.1 i 0 w hw, ?_⟩
      show shf q 0 0 (pp q i 0) (w : ℤ × ℤ →₀ ℂ) = _
      rw [pp_eq]; simp
    have t2 : ∀ i, ∀ w ∈ U', mxp q i 0 w ∈ U' := by
      rintro i _ ⟨w, hw, rfl⟩
      exact ⟨_, hU.1 i 0 w hw, rfl⟩
    have t3 : ∀ i, ∀ w ∈ U', mxm q i 0 w ∈ U' := by
      rintro i _ ⟨w, hw, rfl⟩
      exact ⟨_, hU.2.1 i 0 w hw, rfl⟩
    have hu0' : (u : ℤ × ℤ →₀ ℂ) ≠ 0 := fun h => hu0 (Subtype.ext h)
    obtain ⟨x, hx, hxU⟩ := basis_in hq0 hq t1 _ u ⟨u, hu, rfl⟩ hu0' le_rfl
    have hxS : x ∈ St c := u.2 hx
    have := all_in hq0 hq hc t2 t3 hxS hxU
    rw [Submodule.eq_top_iff']
    intro w
    obtain ⟨w', hw', e⟩ := this w.2
    have : w' = w := Subtype.ext e
    rwa [← this]

theorem fd_abs {V : Type} [AddCommGroup V] [Module ℂ V] (E : Submodule ℂ V) (e : V)
    (h : ∀ w ∈ E, ∃ t : ℂ, t • e = w) : FiniteDimensional ℂ E := by
  have hle : E ≤ Submodule.span ℂ {e} := fun w hw => Submodule.mem_span_singleton.2 (h w hw)
  exact Submodule.finiteDimensional_of_le hle

theorem fd_gen (d : Fin 2 → ℂ → ℂ → ℂ)
    (sep : ∀ x y : ℤ × ℤ, (∀ i, d i (q ^ x.1) (q ^ x.2) = d i (q ^ y.1) (q ^ y.2)) → x = y)
    (ω : Fin 2 → ℂ) : ∃ e ∈ WW c, ∀ w ∈ WW c, (∀ i, shf q 0 0 (d i) w = ω i • w) →
      ∃ t : ℂ, t • e = w := by
  by_cases h : ∀ w ∈ WW c, (∀ i, shf q 0 0 (d i) w = ω i • w) → w = 0
  · exact ⟨0, Submodule.zero_mem _, fun w hw h1 => ⟨0, by rw [h w hw h1]; simp⟩⟩
  push Not at h
  obtain ⟨u, hu, hu1, hu0⟩ := h
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.2 hu0
  have hxS : x ∈ St c := hu hx
  have ev : ∀ w : ℤ × ℤ →₀ ℂ, (∀ i, shf q 0 0 (d i) w = ω i • w) → ∀ z, w z ≠ 0 →
      ∀ i, d i (q ^ z.1) (q ^ z.2) = ω i := by
    intro w hw z hz i
    have := congrArg (fun t : ℤ × ℤ →₀ ℂ => t z) (hw i)
    simp only [shf_apply0, Finsupp.smul_apply, smul_eq_mul] at this
    exact mul_right_cancel₀ hz this
  refine ⟨_, single_mem hxS 1, fun w _ hw => ⟨w x, ?_⟩⟩
  ext z
  by_cases hz : z = x
  · subst hz; simp
  · have : w z = 0 := by
      by_contra h1
      exact hz (sep z x fun i => (ev w hw z h1 i).trans
        (ev u hu1 x (Finsupp.mem_support_iff.1 hx) i).symm)
    simp [this, Finsupp.single_apply, Ne.symm hz]

theorem top_gen (T : Submodule ℂ (WW c))
    (h : ∀ x (hx : x ∈ St c), (⟨_, single_mem hx 1⟩ : WW c) ∈ T) : T = ⊤ := by
  have : WW c ≤ T.map (WW c).subtype := WW_le fun x hx => ⟨_, h x hx, rfl⟩
  rw [Submodule.eq_top_iff']
  intro w
  obtain ⟨w', hw', e⟩ := this w.2
  have : w' = w := Subtype.ext e
  rwa [← this]

theorem mod_wtp (ω : Fin 2 → ℂˣ) (w : WW c) : w ∈ wtp (mod hq0 hq hc) ω ↔
    ∀ i, shf q 0 0 (ck q i) (w : ℤ × ℤ →₀ ℂ) = (ω i : ℂ) • (w : ℤ × ℤ →₀ ℂ) := by
  rw [mem_wtp]
  refine forall_congr' fun i => ?_
  rw [← Subtype.coe_inj]
  show shf q 0 0 (pp q i 0) (w : ℤ × ℤ →₀ ℂ) = _ ↔ _
  rw [pp_eq]; simp [mk]

theorem mod_wtm (ω : Fin 2 → ℂˣ) (w : WW c) : w ∈ wtm (mod hq0 hq hc) ω ↔
    ∀ i, shf q 0 0 (cl q i) (w : ℤ × ℤ →₀ ℂ) = (ω i : ℂ)⁻¹ • (w : ℤ × ℤ →₀ ℂ) := by
  simp only [wtm, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  refine forall_congr' fun i => ?_
  rw [← Subtype.coe_inj]
  show shf q 0 0 (pm q i 0) (w : ℤ × ℤ →₀ ℂ) = _ ↔ _
  rw [pm_eq]; simp [ml]

theorem cone_gen (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (α β : ℕ) (d e : Fin 2 → ℂ)
    (h0 : d 0 * a ^ 4 = e 0 * b ^ 2) (h1 : d 1 * b ^ 2 = e 1 * a ^ 2)
    (haq : a = q ^ α) (hbq : b = q ^ β) (hq0 : q ≠ 0) :
    ∀ i, e i = d i * ∏ j, (q ^ (B i j)) ^ (![α, β] : Fin 2 → ℕ) j := by
  have e4 : ∀ n : ℕ, (q ^ 4) ^ n = (q ^ n) ^ 4 := fun n => by rw [← pow_mul, ← pow_mul, mul_comm]
  have e2 : ∀ n : ℕ, (q ^ 2) ^ n = (q ^ n) ^ 2 := fun n => by rw [← pow_mul, ← pow_mul, mul_comm]
  have b00 : q ^ (B 0 0) = q ^ 4 := by simp [B, rr, cartan] <;> try norm_cast
  have b01 : q ^ (B 0 1) = (q ^ 2)⁻¹ := by simp [B, rr, cartan] <;> try norm_cast
  have b10 : q ^ (B 1 0) = (q ^ 2)⁻¹ := by simp [B, rr, cartan] <;> try norm_cast
  have b11 : q ^ (B 1 1) = q ^ 2 := by simp [B, rr, cartan] <;> try norm_cast
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.prod_univ_two, b00, b01, inv_pow, e2, e4, Matrix.cons_val_zero,
      Matrix.cons_val_one, ← haq, ← hbq]
    field_simp
    linear_combination -h0
  · simp only [Fin.mk_one, Fin.prod_univ_two, b10, b11, inv_pow, e2, e4, Matrix.cons_val_zero,
      Matrix.cons_val_one, ← haq, ← hbq]
    field_simp
    linear_combination -h1

theorem mod_InO : InO (mod hq0 hq hc) := by
  have nz : ∀ a : ℤ, q ^ a ≠ 0 := fun a => zpow_ne_zero a hq0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply top_gen
    intro x hx
    apply Submodule.mem_iSup_of_mem (fun i => Units.mk0 _ (ck_ne (q := q) i _ _ (nz x.1) (nz x.2)))
    rw [mod_wtp]
    intro i; exact shf_diag (ck q i) x
  · apply top_gen
    intro x hx
    apply Submodule.mem_iSup_of_mem (fun i => (Units.mk0 _ (cl_ne hq0 i _ _ (nz x.1) (nz x.2)))⁻¹)
    rw [mod_wtm]
    intro i; simpa using shf_diag (cl q i) x
  · intro ω
    obtain ⟨e, he, h⟩ := fd_gen (c := c) (ck q) (fun x y h => ck_sep hq0 hq h) (fun i => (ω i : ℂ))
    refine fd_abs _ (⟨e, he⟩ : WW c) fun w hw => ?_
    obtain ⟨t, ht⟩ := h w w.2 ((mod_wtp hq0 hq hc ω w).1 hw)
    exact ⟨t, Subtype.ext ht⟩
  · intro ω
    obtain ⟨e, he, h⟩ := fd_gen (c := c) (cl q) (fun x y h => cl_sep hq0 hq h) (fun i => (ω i : ℂ)⁻¹)
    refine fd_abs _ (⟨e, he⟩ : WW c) fun w hw => ?_
    obtain ⟨t, ht⟩ := h w w.2 ((mod_wtm hq0 hq hc ω w).1 hw)
    exact ⟨t, Subtype.ext ht⟩
  · classical
    refine ⟨{fun i => Units.mk0 _ (ck_ne (q := q) i _ _ (nz c) (nz 1)),
      fun i => (Units.mk0 _ (cl_ne hq0 i _ _ (nz c) (nz 1)))⁻¹}, ?_⟩
    intro ω hω
    have wit : ∀ (d : Fin 2 → ℂ → ℂ → ℂ) (ω' : Fin 2 → ℂ) (w : WW c), w ≠ 0 →
        (∀ i, shf q 0 0 (d i) (w : ℤ × ℤ →₀ ℂ) = ω' i • (w : ℤ × ℤ →₀ ℂ)) →
        ∃ x ∈ St c, ∀ i, ω' i = d i (q ^ x.1) (q ^ x.2) := by
      intro d ω' w hw h
      have hw' : (w : ℤ × ℤ →₀ ℂ) ≠ 0 := fun h => hw (Subtype.ext h)
      obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.2 hw'
      refine ⟨x, w.2 hx, fun i => ?_⟩
      have := congrArg (fun t : ℤ × ℤ →₀ ℂ => t x) (h i)
      simp only [shf_apply0, Finsupp.smul_apply, smul_eq_mul] at this
      exact (mul_right_cancel₀ (Finsupp.mem_support_iff.1 hx) this).symm
    rcases hω with hω | hω
    · obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hω
      obtain ⟨⟨p, r⟩, ⟨α, β, e1, e2, e3⟩, hx⟩ := wit _ _ w hw0 ((mod_wtp hq0 hq hc ω w).1 hw)
      simp only at e1 e2
      subst e1 e2
      refine ⟨_, Finset.mem_insert_self _ _, ![α, β], ?_⟩
      have a1 := nz c
      have a2 := pow_ne_zero α hq0
      have a3 := pow_ne_zero β hq0
      have t1 : q ^ ((c : ℤ) + 2 * α) = q ^ (c : ℤ) * (q ^ α) ^ 2 := by
        rw [zpow_add₀ hq0, mul_comm (2 : ℤ), zpow_mul]; norm_cast
      have t2 : q ^ ((1 : ℤ) + β) = q * q ^ β := by rw [zpow_add₀ hq0, zpow_one, zpow_natCast]
      refine cone_gen (q ^ α) (q ^ β) a2 a3 α β _ _ ?_ ?_ rfl rfl hq0
      · rw [hx 0]; simp only [t1, t2, Units.val_mk0, ck, zpow_one]; field_simp
      · rw [hx 1]; simp only [t1, t2, Units.val_mk0, ck, zpow_one]; field_simp
    · obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hω
      obtain ⟨⟨p, r⟩, ⟨α, β, e1, e2, e3⟩, hx⟩ := wit _ (fun i => (ω i : ℂ)⁻¹) w hw0
        ((mod_wtm hq0 hq hc ω w).1 hw)
      simp only at e1 e2
      subst e1 e2
      refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ![α, β], ?_⟩
      have a1 := nz c
      have a2 := pow_ne_zero α hq0
      have a3 := pow_ne_zero β hq0
      have t1 : q ^ ((c : ℤ) + 2 * α) = q ^ (c : ℤ) * (q ^ α) ^ 2 := by
        rw [zpow_add₀ hq0, mul_comm (2 : ℤ), zpow_mul]; norm_cast
      have t2 : q ^ ((1 : ℤ) + β) = q * q ^ β := by rw [zpow_add₀ hq0, zpow_one, zpow_natCast]
      have hx' : ∀ i, (ω i : ℂ) = (cl q i (q ^ ((c : ℤ) + 2 * α)) (q ^ ((1 : ℤ) + β)))⁻¹ := by
        intro i; rw [← hx i, inv_inv]
      refine cone_gen (q ^ α) (q ^ β) a2 a3 α β _ _ ?_ ?_ rfl rfl hq0
      · rw [hx' 0]; simp only [t1, t2, Units.val_mk0, Units.val_inv_eq_inv_val, cl, zpow_one]; field_simp
      · rw [hx' 1]; simp only [t1, t2, Units.val_mk0, Units.val_inv_eq_inv_val, cl, zpow_one]; field_simp

theorem bA_pres (i : Fin 2) : ∀ n, ∀ w ∈ WW c, bA q i n w ∈ WW c
  | 0 => diag_pres (kk i)
  | 1 => diag_pres (fun P R => -(kk i P R)⁻¹)
  | _ + 2 => fun w _ => (WW c).zero_mem

theorem bAm_pres (i : Fin 2) : ∀ n, ∀ w ∈ WW c, bAm q i n w ∈ WW c
  | 0 => diag_pres (fun P R => -(qi q i * (kk i P R)⁻¹))
  | 1 => diag_pres (fun P R => qi q i * kk i P R)
  | _ + 2 => fun w _ => (WW c).zero_mem

/-- the truncation structure of the simple module -/
noncomputable def modD {zp : Fin 2 → ℂ} (hz : Admissible zp) : Descent zp (mod hq0 hq hc) :=
  resDesc (bigDesc hq0 hq hz) (WW c) (WW_stable hq0 hq hc)
    (fun i => diag_pres (fun P R => (kk i P R)⁻¹))
    (fun i => diag_pres (fun P R => ((kk i P R)⁻¹)⁻¹))
    (fun i => diag_pres (fun P R => -(zp i * (qi q i)⁻¹ * kk i P R)))
    (fun i => diag_pres (fun P R => (-(zp i * (qi q i)⁻¹ * kk i P R))⁻¹))
    (fun i n => bA_pres i n) (fun i n => bAm_pres i n)

theorem mod_hw {zp : Fin 2 → ℂ} (hz : Admissible zp) : ∃ v : WW c, v ≠ 0 ∧
    (∀ i m, (mod hq0 hq hc).xp i m v = 0) ∧ KEig (modD hq0 hq hc hz) (vec (q ^ c) q) v := by
  refine ⟨⟨_, single_mem (base_mem hc) 1⟩, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun w : WW c => (w : ℤ × ℤ →₀ ℂ) ((c : ℤ), (1 : ℤ))) h
    simp at this
  · intro i m
    apply Subtype.ext
    show mxp q i m (Finsupp.single ((c : ℤ), (1 : ℤ)) 1) = 0
    rw [mxp, shf_single]
    have : cp q i m (q ^ (c : ℤ)) (q ^ (1 : ℤ)) = 0 := by
      fin_cases i
      · rcases hc with rfl | rfl
        · have e : q ^ 2 * q ^ 2 - (q ^ 2) ^ 2 = 0 := by ring
          simp only [cp, Fin.zero_eta, zpow_natCast, zpow_one, e]; simp
        · have e : q ^ 2 * q ^ 4 - (q ^ 3) ^ 2 = 0 := by ring
          simp only [cp, Fin.zero_eta, zpow_natCast, zpow_one, e]; simp
      · simp [cp]
    simp only [this]; simp
  · intro i
    apply Subtype.ext
    show shf q 0 0 (kk i) (Finsupp.single ((c : ℤ), (1 : ℤ)) 1) = _
    rw [shf_diag]
    fin_cases i <;> simp [kk, vec]

include hq0 hq in
theorem partA {zp : Fin 2 → ℂ} (hz : Admissible zp) {M : Mon} (hM : M = M1 ∨ M = M2) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (ρ : Rep q V),
      InTrunc zp ρ ∧ HasLWeight ρ M := by
  have hκ : ∀ c : ℕ, ∀ i, vec (q ^ c) q i ≠ 0 := by
    intro c i; fin_cases i <;> simp [vec, hq0]
  rcases hM with rfl | rfl
  · have hc : (3 : ℕ) = 2 ∨ (3 : ℕ) = 3 := Or.inr rfl
    obtain ⟨v, h1, h2, h3⟩ := mod_hw hq0 hq hc hz
    exact ⟨WW 3, inferInstance, inferInstance, mod hq0 hq hc,
      ⟨mod_InO hq0 hq hc, mod_simple hq0 hq hc, ⟨modD hq0 hq hc hz⟩⟩,
      label1 hq0 hq (modD hq0 hq hc hz) (hκ 3) h1 h3 h2 (by simp [vec]) (by simp [vec]; ring)⟩
  · have hc : (2 : ℕ) = 2 ∨ (2 : ℕ) = 3 := Or.inl rfl
    obtain ⟨v, h1, h2, h3⟩ := mod_hw hq0 hq hc hz
    exact ⟨WW 2, inferInstance, inferInstance, mod hq0 hq hc,
      ⟨mod_InO hq0 hq hc, mod_simple hq0 hq hc, ⟨modD hq0 hq hc hz⟩⟩,
      label2 hq0 hq (modD hq0 hq hc hz) (hκ 2) h1 h3 h2 (by simp [vec]) (by simp [vec]; ring)⟩

end model2

end C2

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_06996_c2.main := by
  intro q hq0 hq zp hzp
  refine ⟨?_, ?_, ?_⟩
  · intro M hM hw
    exact C2.partA hq0 hq hzp (C2.chi_zero hM hw)
  · intro V _ _ ρ h
    exact C2.partB hq0 hq h
  · intro V V' _ _ _ _ ρ ρ' h h' M hM M' hM' hw hw' hL hL'
    exact C2.partC hq0 hq h h' (C2.chi_zero hM hw) (C2.chi_zero hM' hw') hL hL'
