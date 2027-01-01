import OMAStatements.S_mo_321137_c2
import Mathlib

namespace CSVarC2

open OMA.S_mo_321137_c2

variable {f g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}

lemma pd_add (i : Fin 3) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd (fun y => f y + g y) i x = pd f i x + pd g i x := by
  unfold pd; rw [fderiv_fun_add hf hg]; rfl

lemma pd_sub (i : Fin 3) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd (fun y => f y - g y) i x = pd f i x - pd g i x := by
  unfold pd; rw [fderiv_fun_sub hf hg]; rfl

lemma pd_mul (i : Fin 3) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd (fun y => f y * g y) i x = pd f i x * g x + f x * pd g i x := by
  unfold pd; rw [fderiv_fun_mul hf hg]
  simp only [ContinuousLinearMap.coe_add', ContinuousLinearMap.coe_smul', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma pd_const_mul (c : ℝ) (i : Fin 3) (hf : DifferentiableAt ℝ f x) :
    pd (fun y => c * f y) i x = c * pd f i x := by
  unfold pd; rw [fderiv_const_mul hf]; rfl

lemma comp_diff {A : (Fin 3 → ℝ) → Fin 3 → ℝ} (hA : Differentiable ℝ A) (j : Fin 3) (x) :
    DifferentiableAt ℝ (comp A j) x :=
  differentiableAt_pi.1 (hA x) j

lemma curl_path (A α : (Fin 3 → ℝ) → Fin 3 → ℝ) (hA : Differentiable ℝ A) (hα : Differentiable ℝ α)
    (s : ℝ) (x : Fin 3 → ℝ) (j : Fin 3) :
    curl (fun y => A y + s • α y) x j = curl A x j + s * curl α x j := by
  have hc : ∀ k, comp (fun y => A y + s • α y) k = fun y => comp A k y + s * comp α k y := by
    intro k; funext y; simp [comp]
  have hp : ∀ k i, pd (comp (fun y => A y + s • α y) k) i x =
      pd (comp A k) i x + s * pd (comp α k) i x := by
    intro k i
    rw [hc, pd_add i (comp_diff hA k x) ((comp_diff hα k x).const_mul s),
      pd_const_mul s i (comp_diff hα k x)]
  fin_cases j <;> simp [curl, hp] <;> ring

lemma div_cross (A α : (Fin 3 → ℝ) → Fin 3 → ℝ) (hA : Differentiable ℝ A) (hα : Differentiable ℝ α)
    (x : Fin 3 → ℝ) :
    div (cross α A) x = ∑ j, A x j * curl α x j - ∑ j, α x j * curl A x j := by
  have h := fun k => comp_diff hA k x
  have g := fun k => comp_diff hα k x
  have e : ∀ k l, (fun y => α y k * A y l) = fun y => comp α k y * comp A l y := fun _ _ => rfl
  have hm : ∀ k l i, pd (fun y => α y k * A y l) i x =
      pd (comp α k) i x * A x l + α x k * pd (comp A l) i x := fun k l i => by
    rw [e, pd_mul i (g k) (h l)]; rfl
  have hd : ∀ k l m n i, pd (fun y => α y k * A y l - α y m * A y n) i x =
      pd (fun y => α y k * A y l) i x - pd (fun y => α y m * A y n) i x := fun k l m n i => by
    rw [e, e]; exact pd_sub i ((g k).mul (h l)) ((g m).mul (h n))
  have c0 : comp (cross α A) 0 = fun y => α y 1 * A y 2 - α y 2 * A y 1 := by
    funext y; simp [comp, cross]
  have c1 : comp (cross α A) 1 = fun y => α y 2 * A y 0 - α y 0 * A y 2 := by
    funext y; simp [comp, cross]
  have c2 : comp (cross α A) 2 = fun y => α y 0 * A y 1 - α y 1 * A y 0 := by
    funext y; simp [comp, cross]
  simp only [div, c0, c1, c2, hd, hm, Fin.sum_univ_three, curl]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

end CSVarC2

open OMA.S_mo_321137_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_321137_c2.main := by
  intro A α hA hα x
  have hfun : (fun s : ℝ => cs (fun y => A y + s • α y) x) =
      fun s => ∑ j, (A x j + s * α x j) * (curl A x j + s * curl α x j) := by
    funext s
    unfold cs
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [CSVarC2.curl_path A α hA hα s x j]
    simp
  have hder : HasDerivAt (fun s : ℝ => cs (fun y => A y + s • α y) x)
      (∑ j, (α x j * curl A x j + A x j * curl α x j)) 0 := by
    rw [hfun]
    have := HasDerivAt.fun_sum (u := Finset.univ) (A := fun j (s : ℝ) =>
        (A x j + s * α x j) * (curl A x j + s * curl α x j))
      (A' := fun j => α x j * curl A x j + A x j * curl α x j) (x := 0) fun j _ => by
      have h1 : HasDerivAt (fun s : ℝ => A x j + s * α x j) (α x j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (α x j)).const_add (A x j)
      have h2 : HasDerivAt (fun s : ℝ => curl A x j + s * curl α x j) (curl α x j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (curl α x j)).const_add (curl A x j)
      have h3 := h1.fun_mul h2
      simp only [zero_mul, add_zero] at h3
      exact h3
    exact this
  have hval : ∑ j, (α x j * curl A x j + A x j * curl α x j) =
      2 * (∑ j, α x j * curl A x j) + div (cross α A) x := by
    rw [CSVarC2.div_cross A α hA hα x, Finset.sum_add_distrib]; ring
  rw [hval] at hder
  refine ⟨hder, fun hflat => ?_⟩
  have : ∑ j, α x j * curl A x j = 0 := by simp [hflat]
  rw [this, mul_zero, zero_add] at hder
  exact hder
