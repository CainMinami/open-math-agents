import OMAStatements.S_mo_237233_c2
import Mathlib

namespace MO237233

open OMA.S_mo_237233_c2

/-- A local name for `IsField`, for dot notation. -/
def Fld (u : ℝ → ℝ) : Prop := IsField u

lemma Fld.d {u : ℝ → ℝ} (hu : Fld u) : Fld (deriv u) := by
  refine ⟨?_, fun x => ?_⟩
  · exact (contDiff_infty_iff_deriv.1 hu.1).2
  · have h : (fun y => u (y + 1)) = u := funext hu.2
    rw [← deriv_comp_add_const, h]

lemma Fld.hd {u : ℝ → ℝ} (hu : Fld u) (x : ℝ) : HasDerivAt u (deriv u x) x :=
  ((hu.1.differentiable (by simp)) x).hasDerivAt

lemma Fld.c {u : ℝ → ℝ} (hu : Fld u) : Continuous u := hu.1.continuous

/-- The integral of a derivative over one period vanishes. -/
lemma int_zero {F g : ℝ → ℝ} (h : ∀ x, HasDerivAt F (g x) x) (hg : Continuous g)
    (hF : Function.Periodic F 1) : ∫ x in (0 : ℝ)..1, g x = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (hg.intervalIntegrable _ _)]
  have := hF 0
  rw [zero_add] at this
  rw [this, sub_self]

lemma int_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in (0 : ℝ)..1, f x) + ∫ x in (0 : ℝ)..1, g x = ∫ x in (0 : ℝ)..1, (f x + g x) :=
  (intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm

lemma antisymm {u v : ℝ → ℝ} (hu : Fld u) (hv : Fld v) : omega u v = - omega v u := by
  have c1 := hu.d.c
  have c2 := hu.d.d.c
  have c3 := hv.d.c
  have c4 := hv.d.d.c
  rw [eq_neg_iff_add_eq_zero, omega, omega, int_add (by fun_prop) (by fun_prop)]
  refine int_zero (F := fun x => deriv u x * deriv v x) (fun x => ?_) (by fun_prop) (hu.d.2.mul hv.d.2)
  exact ((hu.d.hd x).mul (hv.d.hd x)).congr_deriv (by ring)

lemma deriv_br {u v : ℝ → ℝ} (hu : Fld u) (hv : Fld v) (x : ℝ) :
    deriv (deriv (br u v)) x = deriv u x * deriv (deriv v) x + u x * deriv (deriv (deriv v)) x
      - deriv (deriv (deriv u)) x * v x - deriv (deriv u) x * deriv v x := by
  have h1 : deriv (br u v) = fun x => u x * deriv (deriv v) x - deriv (deriv u) x * v x := by
    funext y
    exact (((hu.hd y).mul (hv.d.hd y)).sub ((hu.d.hd y).mul (hv.hd y))).congr_deriv (by ring) |>.deriv
  rw [h1]
  exact (((hu.hd x).mul (hv.d.d.hd x)).sub ((hu.d.d.hd x).mul (hv.hd x))).congr_deriv (by ring)
    |>.deriv

lemma cocycle {u v w : ℝ → ℝ} (hu : Fld u) (hv : Fld v) (hw : Fld w) :
    omega (br u v) w + omega (br v w) u + omega (br w u) v = 0 := by
  have u0 := hu.c
  have u1 := hu.d.c
  have u2 := hu.d.d.c
  have u3 := hu.d.d.d.c
  have v0 := hv.c
  have v1 := hv.d.c
  have v2 := hv.d.d.c
  have v3 := hv.d.d.d.c
  have w0 := hw.c
  have w1 := hw.d.c
  have w2 := hw.d.d.c
  have w3 := hw.d.d.d.c
  simp only [omega, deriv_br hu hv, deriv_br hv hw, deriv_br hw hu]
  rw [int_add (by fun_prop) (by fun_prop), int_add (by fun_prop) (by fun_prop)]
  refine int_zero (F := fun x => deriv (deriv u) x * (w x * deriv v x - v x * deriv w x)
    + deriv (deriv v) x * (u x * deriv w x - w x * deriv u x)
    + deriv (deriv w) x * (v x * deriv u x - u x * deriv v x)) (fun x => ?_) (by fun_prop) ?_
  · refine ((((hu.d.d.hd x).mul (((hw.hd x).mul (hv.d.hd x)).sub ((hv.hd x).mul (hw.d.hd x)))).add
      ((hv.d.d.hd x).mul (((hu.hd x).mul (hw.d.hd x)).sub ((hw.hd x).mul (hu.d.hd x))))).add
      ((hw.d.d.hd x).mul (((hv.hd x).mul (hu.d.hd x)).sub ((hu.hd x).mul (hv.d.hd x))))).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply]
    ring
  · intro x
    simp only [hu.2 x, hv.2 x, hw.2 x, hu.d.2 x, hv.d.2 x, hw.d.2 x, hu.d.d.2 x, hv.d.d.2 x,
      hw.d.d.2 x]

lemma hcos (c x : ℝ) : HasDerivAt (fun x => Real.cos (c * x)) (-(c * Real.sin (c * x))) x := by
  refine ((Real.hasDerivAt_cos (c * x)).comp x ((hasDerivAt_id x).const_mul c)).congr_deriv ?_
  ring

lemma hsin (c x : ℝ) : HasDerivAt (fun x => Real.sin (c * x)) (c * Real.cos (c * x)) x := by
  refine ((Real.hasDerivAt_sin (c * x)).comp x ((hasDerivAt_id x).const_mul c)).congr_deriv ?_
  ring

/-- The value of `ω` on `cos (2 π k x)`, `sin (2 π k x)` against a linear functional of the bracket. -/
lemma modes (l : (ℝ → ℝ) →ₗ[ℝ] ℝ)
    (hl : ∀ u v : ℝ → ℝ, Fld u → Fld v → omega u v = l (br u v)) (k : ℕ) (hk : 0 < k) :
    -(2 * Real.pi * k) ^ 2 / 2 = l (fun _ => 1) := by
  set c : ℝ := 2 * Real.pi * k with hc
  have hc0 : c ≠ 0 := by have := Real.pi_pos; positivity
  have hu : Fld (fun x => Real.cos (c * x)) := by
    refine ⟨by fun_prop, fun x => ?_⟩
    have : c * (x + 1) = c * x + k * (2 * Real.pi) := by rw [hc]; ring
    simp only [this, Real.cos_add_nat_mul_two_pi]
  have hv : Fld (fun x => Real.sin (c * x)) := by
    refine ⟨by fun_prop, fun x => ?_⟩
    have : c * (x + 1) = c * x + k * (2 * Real.pi) := by rw [hc]; ring
    simp only [this, Real.sin_add_nat_mul_two_pi]
  have h := hl _ _ hu hv
  have d1 : deriv (fun x => Real.cos (c * x)) = fun x => -(c * Real.sin (c * x)) :=
    funext fun x => (hcos c x).deriv
  have d2 : deriv (fun x => Real.sin (c * x)) = fun x => c * Real.cos (c * x) :=
    funext fun x => (hsin c x).deriv
  have d3 : deriv (fun x => -(c * Real.sin (c * x))) = fun x => -(c * (c * Real.cos (c * x))) :=
    funext fun x => ((hsin c x).const_mul c).neg.deriv
  have hb : br (fun x => Real.cos (c * x)) (fun x => Real.sin (c * x)) = c • fun _ => (1 : ℝ) := by
    funext x
    simp only [br, d1, d2, Pi.smul_apply, smul_eq_mul]
    linear_combination c * Real.sin_sq_add_cos_sq (c * x)
  have hi : ∫ x in (0 : ℝ)..1, -(c * (c * Real.cos (c * x))) * (c * Real.cos (c * x)) = -c ^ 3 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -c ^ 3 / 2 * x - c ^ 2 / 2 * (Real.sin (c * x) * Real.cos (c * x)))]
    · have h1 : Real.sin (c * 1) = 0 := by
        have := hv.2 0
        simpa using this
      have h0 : Real.sin (c * 0) = 0 := by simp
      rw [h1, h0]; ring
    · intro x _
      refine (((hasDerivAt_id x).const_mul (-c ^ 3 / 2)).sub
        (((hsin c x).mul (hcos c x)).const_mul (c ^ 2 / 2))).congr_deriv ?_
      linear_combination (c ^ 3 / 2) * Real.sin_sq_add_cos_sq (c * x)
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hb, map_smul, smul_eq_mul, omega, d1, d2, d3, hi] at h
  have h2 : c * (-c ^ 2 / 2) = c * l (fun _ => 1) := by rw [← h]; ring
  exact mul_left_cancel₀ hc0 h2

lemma not_coboundary : ¬ ∃ l : (ℝ → ℝ) →ₗ[ℝ] ℝ, ∀ u v : ℝ → ℝ, Fld u → Fld v →
    omega u v = l (br u v) := by
  rintro ⟨l, hl⟩
  have h1 := modes l hl 1 one_pos
  have h2 := modes l hl 2 two_pos
  rw [← h1] at h2
  have := Real.pi_pos
  push_cast at h2
  nlinarith [sq_pos_of_pos this]

lemma field_rhs {u : ℝ → ℝ} (a : ℝ) (hu : Fld u) :
    Fld (fun x => -3 * u x * deriv u x - a * deriv (deriv (deriv u)) x) := by
  refine ⟨((contDiff_const.mul hu.1).mul hu.d.1).sub (contDiff_const.mul hu.d.d.d.1), fun x => ?_⟩
  simp only [hu.2 x, hu.d.2 x, hu.d.d.d.2 x]

lemma transpose {u v : ℝ → ℝ} (a : ℝ) (hu : Fld u) (hv : Fld v) :
    ip u (br u v) + a * omega u v =
      ip (fun x => -3 * u x * deriv u x - a * deriv (deriv (deriv u)) x) v := by
  have u0 := hu.c
  have u1 := hu.d.c
  have u2 := hu.d.d.c
  have u3 := hu.d.d.d.c
  have v0 := hv.c
  have v1 := hv.d.c
  rw [ip, ip, omega, ← intervalIntegral.integral_const_mul, ← sub_eq_zero]
  simp only [br]
  rw [int_add (by fun_prop) (by fun_prop), ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine int_zero (F := fun x => u x * u x * v x + a * (deriv (deriv u) x * v x)) (fun x => ?_)
    (by fun_prop) fun x => ?_
  · refine ((((hu.hd x).mul (hu.hd x)).mul (hv.hd x)).add
      (((hu.d.d.hd x).mul (hv.hd x)).const_mul a)).congr_deriv ?_
    simp only [Pi.mul_apply]
    ring
  · simp only [hu.2 x, hv.2 x, hu.d.d.2 x]

lemma unique {w D : ℝ → ℝ} (hw : Fld w) (hD : Fld D)
    (h : ∀ v, Fld v → ip D v = ip w v) (x : ℝ) : w x = D x := by
  have hE : Fld (fun x => w x - D x) := ⟨hw.1.sub hD.1, fun x => by simp only [hw.2 x, hD.2 x]⟩
  have c1 := hw.c
  have c2 := hD.c
  have h0 : ∫ x in (0 : ℝ)..1, (w x - D x) * (w x - D x) = 0 := by
    have := h _ hE
    rw [ip, ip, eq_comm, ← sub_eq_zero, ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)] at this
    refine Eq.trans ?_ this
    congr 1
    funext x
    ring
  obtain ⟨y, hy, hxy⟩ := hE.2.exists_mem_Ico₀ one_pos x
  have hy0 : w y - D y = 0 := by
    by_contra hne
    have := intervalIntegral.integral_pos (a := 0) (b := 1) (f := fun x => (w x - D x) * (w x - D x))
      one_pos (by fun_prop) (fun x _ => mul_self_nonneg _)
      ⟨y, ⟨hy.1, hy.2.le⟩, mul_self_pos.2 hne⟩
    exact this.ne' h0
  exact sub_eq_zero.1 (hxy.trans hy0)

end MO237233

open MO237233 in
theorem OMA.solution : type_of% @OMA.S_mo_237233_c2.main := by
  refine ⟨fun u v w hu hv hw => ⟨antisymm hu hv, cocycle hu hv hw⟩, not_coboundary,
    fun u w a hu hw => ⟨fun h => ?_, fun h v hv => ?_⟩⟩
  · exact unique hw (field_rhs a hu) fun v hv => (transpose a hu hv).symm.trans (h v hv)
  · rw [transpose a hu hv, funext h]
