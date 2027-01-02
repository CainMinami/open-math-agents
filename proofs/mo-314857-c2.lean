import OMAStatements.S_mo_314857_c2
import Mathlib

namespace MO314857Aux

open Matrix OMA.S_mo_314857_c2

lemma deriv_quad (g : ℝ → ℝ) (α β γ : ℝ) (h : ∀ t, g t = α + β * t + γ * t ^ 2) :
    deriv g 0 = β := by
  have hg : g = fun t => α + β * t + γ * t ^ 2 := funext h
  subst hg
  have hd : HasDerivAt (fun t : ℝ => α + β * t + γ * t ^ 2) β 0 := by
    have h1 : HasDerivAt (fun t : ℝ => α + β * t) β 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_mul β).const_add α
    have h2 : HasDerivAt (fun t : ℝ => γ * t ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0:ℝ)).const_mul γ
    simpa using h1.fun_add h2
  exact hd.deriv

lemma pd_eq (i : Fin 3) (f : V → ℝ) (x : V) (β γ : ℝ)
    (h : ∀ t : ℝ, f (x + t • Pi.single i 1) = f x + β * t + γ * t ^ 2) : pd i f x = β :=
  deriv_quad _ (f x) β γ h

variable (A : Matrix (Fin 3) (Fin 3) ℝ)

lemma col (i : Fin 3) : A *ᵥ (Pi.single i 1 : V) = fun k => A k i := by
  ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

lemma lin_shift (x : V) (i : Fin 3) (t : ℝ) :
    A *ᵥ (x + t • Pi.single i 1) = A *ᵥ x + t • (fun k => A k i) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, col]

lemma pd_lin (i j : Fin 3) (x : V) : pd i (fun y => (A *ᵥ y) j) x = A j i := by
  apply pd_eq i _ x _ 0
  intro t
  rw [lin_shift]; simp; ring

lemma pd_const (i : Fin 3) (c : ℝ) (x : V) : pd i (fun _ => c) x = 0 := by
  apply pd_eq i _ x _ 0; intro t; ring

lemma pd_prod (i j : Fin 3) (x : V) :
    pd i (fun y => (A *ᵥ y) i * (A *ᵥ y) j) x = A i i * (A *ᵥ x) j + (A *ᵥ x) i * A j i := by
  apply pd_eq i _ x _ (A i i * A j i)
  intro t
  simp only [lin_shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma pd_press (j : Fin 3) (x : V) :
    pd j (fun y => -((A *ᵥ y) ⬝ᵥ (A *ᵥ y)) / 2) x = -∑ k, (A *ᵥ x) k * A k j := by
  apply pd_eq j _ x _ (-(∑ k, A k j * A k j) / 2)
  intro t
  simp only [lin_shift, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

end MO314857Aux

open Matrix OMA.S_mo_314857_c2 MO314857Aux in
theorem OMA.solution : type_of% @OMA.S_mo_314857_c2.main := by
  refine ⟨?_, ?_⟩
  · intro A hA htr
    have hlin : ContDiff ℝ ⊤ (fun x : V => A *ᵥ x) := (Matrix.mulVecLin A).toContinuousLinearMap.contDiff
    refine ⟨hlin, ?_, ?_, ?_⟩
    · have : ContDiff ℝ ⊤ (fun x : V => (A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := by
        simp only [dotProduct]
        apply ContDiff.sum
        intro k _
        have hk : ContDiff ℝ ⊤ (fun x : V => (A *ᵥ x) k) := (contDiff_apply ℝ ℝ k).comp hlin
        exact hk.mul hk
      exact this.neg.div_const 2
    · intro x
      simp only [pd_lin]
      rw [← htr, Matrix.trace]
      rfl
    · intro x j
      have hl : ∀ i, pd i (pd i (fun y => (A *ᵥ y) j)) x = 0 := by
        intro i
        have : pd i (fun y => (A *ᵥ y) j) = fun _ => A j i := funext fun y => pd_lin A i j y
        rw [this, pd_const]
      simp only [hl, pd_prod, pd_press, Finset.sum_const_zero]
      have hsym : ∀ i k, A i k = A k i := fun i k => by
        rw [← Matrix.transpose_apply A k i, hA]
      have ht : ∑ i, A i i = 0 := htr
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ht, zero_mul, zero_add]
      simp only [hsym j]
      ring
  · intro A₀
    refine ⟨?_, ?_, ?_⟩
    · exact Matrix.diagonal_transpose _
    · simp [A₀, Matrix.trace, Fin.sum_univ_three]; norm_num
    · intro h
      have := congrFun (congrFun h (Pi.single 0 1)) 0
      simp [A₀, Matrix.mulVec_diagonal] at this
