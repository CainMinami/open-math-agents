import OMAStatements.S_mo_259813_c2
import Mathlib

open Matrix Unitary OMA.S_mo_259813_c2

namespace TracePinch
variable {n : Type} [Fintype n] [DecidableEq n]

lemma trU (U : unitary (Matrix n n ℝ)) (X : Matrix n n ℝ) :
    (conjStarAlgAut ℝ _ U X).trace = X.trace := by
  rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]

lemma sqU (U : unitary (Matrix n n ℝ)) (X : Matrix n n ℝ) :
    frobSq (conjStarAlgAut ℝ _ U X) = frobSq X := by
  have eq (Y : Matrix n n ℝ) : frobSq Y = (Y * star Y).trace := by
    simp [frobSq, trace, Matrix.mul_apply, sq]
  rw [eq, eq X, ← map_star, ← map_mul, trU]

lemma spec {X : Matrix n n ℝ} (h : X.PosDef) :
    conjStarAlgAut ℝ _ (star h.isHermitian.eigenvectorUnitary) X =
      diagonal h.isHermitian.eigenvalues := by
  rw [← conjStarAlgAut_symm, StarAlgEquiv.symm_apply_eq]
  simpa using h.isHermitian.spectral_theorem

lemma splitBlock (X : Matrix n n ℝ) (hX : X.PosDef) (p : n → Prop) [DecidablePred p] :
    (Matrix.of fun i j => if p i ↔ p j then X i j else 0).PosDef := by
  let s : n → ℝ := fun i => if p i then 1 else -1
  let S := diagonal s
  have hs : star S = S := by simp [S, star_eq_conjTranspose]
  have hu : IsUnit S := by
    have e : S * S = 1 := by
      rw [show S = diagonal s from rfl, diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst j
        simp [s, apply_ite (fun x : ℝ => x * x)]
      · simp [hij]
    exact ⟨⟨S, S, e, e⟩, rfl⟩
  have hp := (hX.add ((Matrix.IsUnit.posDef_star_left_conjugate_iff hu).2 hX)).smul
    (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [hs] at hp
  convert hp using 1
  ext i j
  by_cases hi : p i <;> by_cases hj : p j <;>
    simp [S, mul_diagonal, diagonal_mul, s, hi, hj] <;> ring

lemma blocks (X : Matrix n n ℝ) (hX : X.PosDef) (a : n → ℝ) (t : Finset n) :
    (Matrix.of fun i j => if ∀ k ∈ t, (a i = a k ↔ a j = a k)
      then X i j else 0).PosDef := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, false_implies, implies_true, if_true]; exact hX
  | @insert k t _ ih =>
    convert splitBlock _ ih (fun i => a i = a k) using 1
    ext i j
    simp [ite_and]

end TracePinch

open TracePinch

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_259813_c2.main := by
  intro n _ _ _ A B hA hB hAn hBn U w a b r
  let F := conjStarAlgAut ℝ _ (star U)
  have ht := hA.trace_pos
  have hm : (F A).PosDef := by
    dsimp only [F]
    rw [conjStarAlgAut_star_apply]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff Unitary.isUnit_coe).2 hA
  have hw : ∀ i, w i = F A i i / A.trace := fun _ => rfl
  have hr : r = ∑ i, w i * b i := by
    have e : F B = diagonal b := spec hB
    unfold r
    rw [← trU (star U) (A * B), map_mul, show conjStarAlgAut ℝ _ (star U) B = _ from e]
    rw [Matrix.trace, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [diag_apply, mul_diagonal, hw, F]
    ring
  refine ⟨fun i => div_pos hm.diag_pos ht, ?_, hr, ?_, ?_, ?_⟩
  · simp only [hw, ← Finset.sum_div]
    exact (div_eq_one_iff_eq ht.ne').2 (trU (star U) A)
  · apply div_le_div_of_nonneg_right _ ht.le
    rw [Matrix.trace]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [diag_apply, Matrix.mul_apply]
    exact Finset.single_le_sum (f := fun j => A i j * B j i)
      (fun j _ => mul_nonneg (hAn i j) (hBn j i)) (Finset.mem_univ i)
  · intro c
    have bound : (∑ i, (w i - c / A.trace) ^ 2) ≤
        frobSq (A - c • 1) / A.trace ^ 2 := by
      rw [← sqU (star U) (A - c • 1), frobSq, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hw, ← sub_div, div_pow]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have e : F (A - c • 1) i i = F A i i - c := by simp
      rw [← e]
      exact Finset.single_le_sum (f := fun j => (F (A - c • 1) i j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    refine ⟨bound, ?_⟩
    rw [hr, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_right bound (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · let V := hA.isHermitian.eigenvectorUnitary
    let G := conjStarAlgAut ℝ _ (star V)
    let X := G B
    let Y : Matrix n n ℝ := Matrix.of fun i j => if a i = a j then X i j else 0
    have hX : X.PosDef := by
      dsimp only [X, G]
      rw [conjStarAlgAut_star_apply]
      exact (Matrix.IsUnit.posDef_star_left_conjugate_iff Unitary.isUnit_coe).2 hB
    have hY : Y.PosDef := by
      convert blocks X hX a Finset.univ using 1
      ext i j
      have iff : (∀ k ∈ (Finset.univ : Finset n), (a i = a k ↔ a j = a k)) ↔ a i = a j :=
        ⟨fun h => (h j (Finset.mem_univ j)).mpr rfl, fun e k _ => by rw [e]⟩
      simp only [Y, of_apply, iff]
    have ea : G A = diagonal a := spec hA
    let C := G.symm Y
    have ec : G C = Y := G.apply_symm_apply _
    refine ⟨C, ?_, ?_, ?_, ?_⟩
    · dsimp only [C, G]
      rw [conjStarAlgAut_symm, star_star, conjStarAlgAut_apply]
      exact (Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe).2 hY
    · apply G.injective
      change G (A * C) = G (C * A)
      rw [map_mul, map_mul, ea, ec]
      ext i j
      simp only [diagonal_mul, mul_diagonal, Y, of_apply]
      split
      · rename_i h
        rw [h, mul_comm]
      · simp
    · have et (Z : Matrix n n ℝ) : (A * Z).trace = (diagonal a * G Z).trace := by
        rw [← ea, ← map_mul]
        exact (trU (star V) _).symm
      unfold r
      rw [et, et B, ec]
      simp [Matrix.trace, diagonal_mul, Y, X]
    · intro g hg gap
      have es (Z : Matrix n n ℝ) : frobSq Z = frobSq (G Z) := (sqU (star V) Z).symm
      rw [es (B - C), es (A * B - B * A), map_sub, map_sub, map_mul, map_mul, ea, ec]
      unfold frobSq
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, Y, of_apply, X]
      split
      · simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
        exact sq_nonneg _
      · rename_i h
        rw [sub_zero, mul_comm (G B i j), ← sub_mul, mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        simpa using pow_le_pow_left₀ hg.le (gap i j h) 2
