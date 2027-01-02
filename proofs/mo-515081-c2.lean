import OMAStatements.S_mo_515081_c2
import Mathlib

namespace ConstDens515081

open OMA.S_mo_515081_c2

lemma diffx (v : Spacetime → Space) (hv : ContDiff ℝ 2 v) (i : Fin 3) (t : ℝ) :
    Differentiable ℝ (fun x : Space => v (t, x) i) := by
  have h1 : Differentiable ℝ v := hv.differentiable (by norm_num)
  fun_prop

lemma dx_mul (g h : Spacetime → ℝ) (z : Spacetime) (j : Fin 3)
    (hg : DifferentiableAt ℝ (fun x : Space => g (z.1, x)) z.2)
    (hh : DifferentiableAt ℝ (fun x : Space => h (z.1, x)) z.2) :
    dx j (fun w => g w * h w) z = g z * dx j h z + h z * dx j g z := by
  unfold dx
  show fderiv ℝ (fun x => g (z.1, x) * h (z.1, x)) z.2 _ = _
  rw [fderiv_fun_mul hg hh]
  simp [smul_eq_mul]

lemma dx_const_mul (c : ℝ) (g : Spacetime → ℝ) (z : Spacetime) (j : Fin 3)
    (hg : DifferentiableAt ℝ (fun x : Space => g (z.1, x)) z.2) :
    dx j (fun w => c * g w) z = c * dx j g z := by
  unfold dx
  show fderiv ℝ (fun x => c * g (z.1, x)) z.2 _ = _
  rw [fderiv_const_mul hg]
  simp [smul_eq_mul]

lemma dx_const (c : ℝ) (z : Spacetime) (j : Fin 3) : dx j (fun _ => c) z = 0 := by
  unfold dx
  simp

lemma dt_const (c : ℝ) (z : Spacetime) : dt (fun _ => c) z = 0 := by
  unfold dt
  simp

lemma dt_const_mul (c : ℝ) (g : Spacetime → ℝ) (z : Spacetime) :
    dt (fun w => c * g w) z = c * dt g z := by
  unfold dt
  rw [deriv_const_mul_field']

lemma div_smul (ρ₀ : ℝ) (v : Spacetime → Space) (hv : ContDiff ℝ 2 v) (z : Spacetime) :
    divergence (fun w => ρ₀ • v w) z = ρ₀ * divergence v z := by
  unfold divergence
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have : (fun w => (ρ₀ • v w) j) = fun w => ρ₀ * v w j := by
    funext w; simp [smul_eq_mul]
  rw [this, dx_const_mul _ _ _ _ (diffx v hv j z.1 z.2)]

end ConstDens515081

open ConstDens515081 OMA.S_mo_515081_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_515081_c2.main := by
  intro ν ε ρ₀ T f v hρ hv hE
  -- the divergence vanishes on the whole open slab
  have hdiv : ∀ z : Spacetime, 0 < z.1 → z.1 < T → divergence v z = 0 := by
    intro z h1 h2
    have h := (hE z h1 h2).1
    rw [dt_const, div_smul ρ₀ v hv z, zero_add] at h
    rcases mul_eq_zero.mp h with h0 | h0
    · exact absurd h0 hρ.ne'
    · exact h0
  intro z h1 h2
  refine ⟨hdiv z h1 h2, ?_⟩
  intro i
  have hm := (hE z h1 h2).2 i
  -- `∂ᵢ (div v) = 0` since `div v` vanishes on the time slice
  have hdd : dx i (divergence v) z = 0 := by
    unfold dx
    have : (fun x : Space => divergence v (z.1, x)) = fun _ => 0 := by
      funext x; exact hdiv (z.1, x) h1 h2
    rw [this]; simp
  rw [hdd, dx_const, dt_const_mul] at hm
  have hsum : ∑ j : Fin 3, dx j (fun w => ρ₀ * v w i * v w j) z =
      ρ₀ * (v z i * divergence v z + ∑ j : Fin 3, v z j * dx j (fun w => v w i) z) := by
    unfold divergence
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hfi := diffx v hv i z.1 z.2
    have hfj := diffx v hv j z.1 z.2
    have hprod : DifferentiableAt ℝ (fun x : Space => v (z.1, x) i * v (z.1, x) j) z.2 :=
      hfi.mul hfj
    have e : (fun w => ρ₀ * v w i * v w j) = fun w => ρ₀ * (v w i * v w j) := by
      funext w; ring
    rw [e, dx_const_mul _ (fun w => v w i * v w j) _ _ hprod,
      dx_mul (fun w => v w i) (fun w => v w j) z j hfi hfj]
  rw [hsum, hdiv z h1 h2] at hm
  linear_combination hm
