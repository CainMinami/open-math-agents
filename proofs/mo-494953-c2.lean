import OMAStatements.S_mo_494953_c2

open OMA.S_mo_494953_c2 Matrix NormedSpace
open scoped Matrix.Norms.Elementwise
variable {k q : ℕ}

private theorem differentiate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (z : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => opExp (s • T) z) (T (opExp (t • T) z)) t := by
  have h := (hasDerivAt_exp_smul_const' T t).clm_apply (hasDerivAt_const t z)
  rw [map_zero, add_zero] at h
  exact h

private theorem atZero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (z : E) : opExp ((0 : ℝ) • T) z = z := by
  simp [opExp]

private theorem evolves (A : Rect k q) (z : Phase k q) :
    Jacobi A (fun t => flow A t z) := fun t => differentiate (generator A) z t

private theorem initial (A : Rect k q) (z : Phase k q) : flow A 0 z = z :=
  atZero (generator A) z

private theorem orth (Q : Ambient k q) (hQ : Qᵀ * Q = 1) (A : Rect k q) (t : ℝ) :
    (frame Q A t)ᵀ * frame Q A t = 1 := by
  let B : Ambient k q := t • fromBlocks 0 (-Aᵀ) A 0
  have skew : Bᵀ = -B := by
    simp [B, fromBlocks_transpose, ← smul_neg, fromBlocks_neg]
  change (Q * exp B)ᵀ * (Q * exp B) = 1
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul,
    ← Matrix.exp_transpose, skew, ← Matrix.exp_add_of_commute _ _ (Commute.refl B).neg_left,
    neg_add_cancel, exp_zero]

private theorem tangent (F : Ambient k q) (hF : Fᵀ * F = 1) (X : Rect k q) :
    let P := F * fromBlocks 1 0 0 0 * Fᵀ
    let J := F * fromBlocks 0 Xᵀ X 0 * Fᵀ
    Pᵀ = P ∧ P * P = P ∧ Jᵀ = J ∧ P * J + J * P = J := by
  have mul (U V : Ambient k q) :
      F * U * Fᵀ * (F * V * Fᵀ) = F * (U * V) * Fᵀ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Fᵀ F, hF, Matrix.one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [transpose_mul, fromBlocks_transpose, Matrix.mul_assoc]
  · rw [mul]
    simp [fromBlocks_multiply]
  · simp [transpose_mul, fromBlocks_transpose, Matrix.mul_assoc]
  · rw [mul, mul, ← Matrix.add_mul, ← Matrix.mul_add]
    simp [fromBlocks_multiply, fromBlocks_add]

theorem OMA.solution : type_of% @OMA.S_mo_494953_c2.main := by
  intro k q _ _ Q A hQ hn u v w Z
  have inj : Function.Injective (endpoint A) := by
    intro x y h
    have hz : endpoint A (x - y) = 0 := by rw [map_sub, h, sub_self]
    have he := hn _ (evolves A (0, x - y)) (by rw [initial]) hz
    have ht := congrFun he 0
    change flow A 0 (0, x - y) = 0 at ht
    rw [initial] at ht
    exact sub_eq_zero.mp (congrArg Prod.snd ht)
  have inv : (endpoint A).IsInvertible := by
    have bij : Function.Bijective (endpoint A).toLinearMap :=
      ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
    exact ⟨(LinearEquiv.ofBijective _ bij).toContinuousLinearEquiv, rfl⟩
  have h0 : Z 0 = (u, w) := initial A _
  have h1 : (Z 1).1 = v := by
    have hw : endpoint A w = v - (flow A 1 (u, 0)).1 := inv.self_apply_inverse _
    change (flow A 1 (0, w)).1 = _ at hw
    change (flow A 1 (u, w)).1 = v
    rw [show (u, w) = (u, (0 : Rect k q)) + (0, w) by simp, map_add, Prod.fst_add, hw]
    abel
  have hj : Jacobi A Z := evolves A _
  refine ⟨inv, hj, h0, h1, fun t => tangent _ (orth Q hQ A t) _, ?_⟩
  intro Y hy hy0 hy1
  apply sub_eq_zero.mp
  apply hn
  · intro t
    change HasDerivAt (Y - Z) (generator A ((Y - Z) t)) t
    rw [Pi.sub_apply, map_sub]
    exact (hy t).sub (hj t)
  · simp [hy0, h0]
  · simp [hy1, h1]
