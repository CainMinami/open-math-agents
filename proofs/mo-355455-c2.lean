import OMAStatements.S_mo_355455_c2
import Mathlib

namespace MO355455K
open OMA.S_mo_355455_c2 Topology

lemma pd_symm {f : E4 → ℝ} {x : E4} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 4) :
    pd i (pd j f) x = pd j (pd i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h : ∀ a b : Fin 4, pd a (pd b f) x
      = fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    have : pd b f = fun y => fderiv ℝ f y (EuclideanSpace.single b 1) := rfl
    rw [pd, this, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]
  exact (hf.isSymmSndFDerivAt (by simp)).eq _ _

lemma pd_diff {f : E4 → ℝ} {x : E4} (hf : ContDiffAt ℝ 2 f x) (i : Fin 4) :
    DifferentiableAt ℝ (pd i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact hd.clm_apply (differentiableAt_const _)

/-- The `l`-th partial derivative of the first equation. -/
lemma D {U : Set E4} (hU : IsOpen U) {α : Fin 4 → Fin 4 → E4 → ℝ} {θ : Fin 4 → E4 → ℝ}
    (hα : ∀ i j, ContDiffOn ℝ 2 (α i j) U) (hθ : ∀ i, ContDiffOn ℝ 1 (θ i) U)
    (h : FirstEq U α θ) {x : E4} (hx : x ∈ U) (l i j k : Fin 4) (hij : i < j) (hjk : j < k) :
    pd l (pd i (α j k)) x - pd l (pd j (α i k)) x + pd l (pd k (α i j)) x
      + ((θ i x * pd l (α j k) x + α j k x * pd l (θ i) x)
        - (θ j x * pd l (α i k) x + α i k x * pd l (θ j) x)
        + (θ k x * pd l (α i j) x + α i j x * pd l (θ k) x)) = 0 := by
  have hn := hU.mem_nhds hx
  have a : ∀ i j, ContDiffAt ℝ 2 (α i j) x := fun i j => (hα i j).contDiffAt hn
  have a' : ∀ i j, DifferentiableAt ℝ (α i j) x := fun i j => (a i j).differentiableAt (by norm_num)
  have t : ∀ i, DifferentiableAt ℝ (θ i) x := fun i =>
    ((hθ i).contDiffAt hn).differentiableAt (by norm_num)
  have H := (((pd_diff (a j k) i).hasFDerivAt.sub (pd_diff (a i k) j).hasFDerivAt).add
    (pd_diff (a i j) k).hasFDerivAt).add
    ((((t i).hasFDerivAt.mul (a' j k).hasFDerivAt).sub
      ((t j).hasFDerivAt.mul (a' i k).hasFDerivAt)).add
      ((t k).hasFDerivAt.mul (a' i j).hasFDerivAt))
  have e : (fun _ : E4 => (0:ℝ)) =ᶠ[𝓝 x] _ :=
    Filter.eventually_of_mem hn fun y hy => (h y hy i j k hij hjk).symm
  have H2 := (H.congr_of_eventuallyEq e).unique (hasFDerivAt_const (0:ℝ) x)
  have H3 := congrArg (fun L : E4 →L[ℝ] ℝ => L (EuclideanSpace.single l 1)) H2
  simpa [pd] using H3

lemma wedge {U : Set E4} (hU : IsOpen U) {α : Fin 4 → Fin 4 → E4 → ℝ} {θ : Fin 4 → E4 → ℝ}
    (hα : ∀ i j, ContDiffOn ℝ 2 (α i j) U) (hθ : ∀ i, ContDiffOn ℝ 1 (θ i) U)
    (h : FirstEq U α θ) {x : E4} (hx : x ∈ U) :
    dOne θ 0 1 x * α 2 3 x - dOne θ 0 2 x * α 1 3 x + dOne θ 0 3 x * α 1 2 x
        + dOne θ 1 2 x * α 0 3 x - dOne θ 1 3 x * α 0 2 x + dOne θ 2 3 x * α 0 1 x = 0 := by
  have a : ∀ i j, ContDiffAt ℝ 2 (α i j) x := fun i j => (hα i j).contDiffAt (hU.mem_nhds hx)
  have D0 := D hU hα hθ h hx 0 1 2 3 (by decide) (by decide)
  have D1 := D hU hα hθ h hx 1 0 2 3 (by decide) (by decide)
  have D2 := D hU hα hθ h hx 2 0 1 3 (by decide) (by decide)
  have D3 := D hU hα hθ h hx 3 0 1 2 (by decide) (by decide)
  have E0 := h x hx 1 2 3 (by decide) (by decide)
  have E1 := h x hx 0 2 3 (by decide) (by decide)
  have E2 := h x hx 0 1 3 (by decide) (by decide)
  have E3 := h x hx 0 1 2 (by decide) (by decide)
  have S01 := pd_symm (a 2 3) 0 1
  have S02 := pd_symm (a 1 3) 0 2
  have S03 := pd_symm (a 1 2) 0 3
  have S12 := pd_symm (a 0 3) 1 2
  have S13 := pd_symm (a 0 2) 1 3
  have S23 := pd_symm (a 0 1) 2 3
  simp only [dOne]
  linear_combination D0 - D1 + D2 - D3 + θ 0 x * E0 - θ 1 x * E1 + θ 2 x * E2 - θ 3 x * E3
    - S01 + S02 - S03 - S12 + S13 - S23

end MO355455K

open MO355455K OMA.S_mo_355455_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_355455_c2.main := by
  intro U hU N hN
  refine ⟨fun α θ hα hθ h1 => ⟨fun x hx => wedge hU hα hθ h1 hx, fun h2 => ?_⟩,
    fun c h01 h02 h03 => ⟨?_, ?_⟩⟩
  · have key : ∀ x ∈ U, (∑ a, sd α x a ^ 2) / N x = ∑ a, asd (dOne θ) x a * asd α x a := by
      intro x hx
      have w := wedge hU hα hθ h1 hx
      have s0 := h2 x hx 0
      have s1 := h2 x hx 1
      have s2 := h2 x hx 2
      rw [Finset.sum_div]
      have e : ∀ a, sd α x a ^ 2 / N x = sd (dOne θ) x a * sd α x a := by
        intro a; rw [h2 x hx a]; ring
      simp only [e]
      simp only [Fin.sum_univ_three, sd, asd, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination w / 2
    refine ⟨key, fun h0 x hx i j hij => ?_⟩
    have k := key x hx
    have z := h0 x hx
    rw [z] at k
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at k
    have hs : ∑ a, sd α x a ^ 2 = 0 := by
      rcases div_eq_zero_iff.1 k with h | h
      · exact h
      · exact absurd h (hN x hx).ne'
    have hs' := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (sd α x a))).1 hs
    have p : ∀ a, sd α x a = 0 := fun a => pow_eq_zero_iff two_ne_zero |>.1 (hs' a (Finset.mem_univ a))
    have p0 := p 0; have p1 := p 1; have p2 := p 2
    have m0 := congrFun z 0; have m1 := congrFun z 1; have m2 := congrFun z 2
    simp only [sd, asd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.zero_apply] at p0 p1 p2 m0 m1 m2
    fin_cases i <;> fin_cases j <;> first | (exact absurd hij (by decide)) | (simp; linarith)
  · intro x hx i j k _ _
    simp [pd]
  · intro x hx a
    fin_cases a <;> simp [sd, dOne, pd, h01, h02, h03]
