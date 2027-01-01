import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @Qwert-ly

open scoped Matrix

-- Expand one Gram row at a time. Outside s the rows already come from A.
private theorem gram_det_of_vanishing_minors {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ)
    (h : ∀ f : n → m, (Matrix.of fun i j => A (f i) j).det = 0) :
    (A.transpose * A).det = 0 := by
  let v : n → n → ℝ := fun i => ∑ k : m, A k i • A k
  have hGram : A.transpose * A = Matrix.of v := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, v,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let D : MultilinearMap ℝ (fun _ : n => n → ℝ) ℝ :=
    Matrix.detRowAlternating.toMultilinearMap
  have expand (s : Finset n) (x : n → n → ℝ)
      (hs : ∀ i ∈ s, x i = v i)
      (hr : ∀ i ∉ s, ∃ k : m, x i = A k) : D x = 0 := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
        have hall (i : n) : ∃ k : m, x i = A k := hr i (by simp)
        choose f hf using hall
        rw [show x = (fun i => A (f i)) from funext hf]
        exact h f
    | @insert i s hi ih =>
        let g : (n → ℝ) →ₗ[ℝ] ℝ := D.toLinearMap x i
        have hg (k : m) : g (A k) = 0 := by
          change D (Function.update x i (A k)) = 0
          apply ih
          · intro j hj
            have hji : j ≠ i := fun e => hi (e ▸ hj)
            rw [Function.update_of_ne hji]
            exact hs j (Finset.mem_insert.mpr (Or.inr hj))
          · intro j hj
            by_cases hji : j = i
            · subst j
              exact ⟨k, by simp⟩
            · rw [Function.update_of_ne hji]
              exact hr j (by simp [hji, hj])
        have hz : g (v i) = 0 := by
          simp only [v, map_sum, map_smul, hg, smul_zero, Finset.sum_const_zero]
        change D (Function.update x i (v i)) = 0 at hz
        rw [← hs i (Finset.mem_insert_self i s), Function.update_eq_self] at hz
        exact hz
  rw [hGram]
  exact expand Finset.univ v (fun _ _ => rfl) (fun i hi => (hi (Finset.mem_univ i)).elim)

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro K L hdim hminor
  let b : Module.Basis (Fin 9) ℝ K := (Module.finBasis ℝ K).reindex (finCongr hdim)
  let T (s : Fin 9) : K →ₗ[ℝ] (Fin 21 → ℝ) := (L s).toLin'.comp K.subtype
  let A : Matrix (Fin 9 × Fin 21) (Fin 9) ℝ :=
    Matrix.of fun p j => T p.1 (b j) p.2
  have hdet : (A.transpose * A).det = 0 := by
    apply gram_det_of_vanishing_minors
    intro f
    exact hminor (fun j => (b j : Fin 21 → ℝ)) (fun j => (b j).property)
      (fun a => (f a).1) (fun a => (f a).2)
  obtain ⟨v, hv, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hAv : A *ᵥ v = 0 := by
    apply dotProduct_self_eq_zero.1
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hzero, zero_dotProduct]
  let y : K := ∑ j, v j • b j
  have hy : y ≠ 0 := by
    intro he
    exact hv (funext (Fintype.linearIndependent_iff.mp b.linearIndependent v he))
  refine ⟨(y : Fin 21 → ℝ), y.property, fun e => hy (Subtype.ext e), ?_⟩
  intro s
  change T s (∑ j, v j • b j) = 0
  rw [map_sum]
  funext i
  rw [Finset.sum_apply]
  calc
    _ = (A *ᵥ v) (s, i) := by
      change _ = ∑ j, A (s, i) j * v j
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_comm _ _
    _ = 0 := congrFun hAv (s, i)
