import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R5_H3_R1_H2_R1
import Mathlib

/-
# Proof of Bebiano (1986): Determinantal conjecture for 3 x 3 normal matrices

Let `B = U * diagonal d2 * star U` for a `3 x 3` unitary matrix `U`, and let
`M i j = Complex.normSq (U i j)`.
1. `M` is doubly stochastic (`M ∈ Matrix.doublyStochastic ℝ (Fin 3)`), so by Birkhoff-von Neumann
   (`exists_eq_sum_perm_of_mem_doublyStochastic`) we have `M = ∑ σ, w σ • σ.permMatrix ℝ` with
   `w σ >= 0` and `∑ σ, w σ = 1`.
2. `B i i = ∑ j, (M i j : ℂ) * d2 j`.
3. By `adjugate_mul_distrib` and `U.adjugate = U.det • star U`, we obtain
   `B.adjugate = U * (diagonal d2).adjugate * star U`, so
   `B.adjugate i i = ∑ j, (M i j : ℂ) * (∏ l ∈ Finset.univ.erase j, d2 l)`.
4. Expanding `(diagonal d1 + B).det` on `Fin 3` in terms of `B i i`, `B.adjugate i i`, and `B.det`,
   and substituting the Birkhoff decomposition of `M`, yields
   `(diagonal d1 + B).det = ∑ σ, w σ • (∏ i : Fin 3, (d1 i + d2 (σ i)))`,
   which lies in `convexHull ℝ { ∏ i, (d1 i + d2 (σ i)) | σ : Equiv.Perm (Fin 3) }`.
-/

private lemma unitary_adjugate_eq {n : Type} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) :
    U.val.adjugate = U.val.det • star U.val := by
  have h1 : star U.val * U.val = 1 := (Unitary.mem_iff.mp U.prop).1
  have h2 : U.val * U.val.adjugate = U.val.det • (1 : Matrix n n ℂ) := Matrix.mul_adjugate U.val
  calc
    U.val.adjugate = (star U.val * U.val) * U.val.adjugate := by rw [h1, Matrix.one_mul]
    _ = star U.val * (U.val * U.val.adjugate) := by rw [Matrix.mul_assoc]
    _ = star U.val * (U.val.det • (1 : Matrix n n ℂ)) := by rw [h2]
    _ = U.val.det • star U.val := by rw [Matrix.mul_smul, Matrix.mul_one]

private lemma unitary_star_adjugate_eq {n : Type} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) :
    (star U.val).adjugate = (star U.val).det • U.val := by
  have h2 : U.val * star U.val = 1 := (Unitary.mem_iff.mp U.prop).2
  have h3 : star U.val * (star U.val).adjugate = (star U.val).det • (1 : Matrix n n ℂ) :=
    Matrix.mul_adjugate (star U.val)
  calc
    (star U.val).adjugate = (U.val * star U.val) * (star U.val).adjugate := by
      rw [h2, Matrix.one_mul]
    _ = U.val * (star U.val * (star U.val).adjugate) := by rw [Matrix.mul_assoc]
    _ = U.val * ((star U.val).det • (1 : Matrix n n ℂ)) := by rw [h3]
    _ = (star U.val).det • U.val := by rw [Matrix.mul_smul, Matrix.mul_one]

private lemma adjugate_unitary_conj {n : Type} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    (U.val * A * star U.val).adjugate = U.val * A.adjugate * star U.val := by
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
    unitary_star_adjugate_eq U, unitary_adjugate_eq U]
  have hdet : (star U.val).det * U.val.det = 1 := by
    rw [← Matrix.det_mul, (Unitary.mem_iff.mp U.prop).1, Matrix.det_one]
  calc
    (star U.val).det • U.val * (A.adjugate * (U.val.det • star U.val))
        = ((star U.val).det * U.val.det) • (U.val * A.adjugate * star U.val) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
          rw [mul_comm]
    _ = U.val * A.adjugate * star U.val := by rw [hdet, one_smul]

private lemma diag_fin3_adjugate (d : Fin 3 → ℂ) :
    (Matrix.diagonal d).adjugate =
      Matrix.diagonal (fun j : Fin 3 => ∏ l ∈ Finset.univ.erase j, d l) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_three]

private lemma det_diag_add_fin3 (d : Fin 3 → ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) :
    (Matrix.diagonal d + B).det =
      (∏ i : Fin 3, d i) +
      (∑ i : Fin 3, (∏ k ∈ Finset.univ.erase i, d k) * B i i) +
      (∑ i : Fin 3, d i * B.adjugate i i) +
      B.det := by
  have he0 : ∏ k ∈ Finset.univ.erase (0 : Fin 3), d k = d 1 * d 2 := by
    rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.prod_pair (by decide)]
  have he1 : ∏ k ∈ Finset.univ.erase (1 : Fin 3), d k = d 0 * d 2 := by
    rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide, Finset.prod_pair (by decide)]
  have he2 : ∏ k ∈ Finset.univ.erase (2 : Fin 3), d k = d 0 * d 1 := by
    rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide, Finset.prod_pair (by decide)]
  simp [Matrix.det_fin_three, Matrix.adjugate_fin_three,
    Fin.prod_univ_three, Fin.sum_univ_three, he0, he1, he2]
  ring

private lemma prod_add_fin3 (d1 d2 : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)) :
    (∏ i : Fin 3, (d1 i + d2 (σ i))) =
      (∏ i : Fin 3, d1 i) +
      (∑ i : Fin 3, (∏ k ∈ Finset.univ.erase i, d1 k) * d2 (σ i)) +
      (∑ i : Fin 3, d1 i * (∏ l ∈ Finset.univ.erase (σ i), d2 l)) +
      (∏ j : Fin 3, d2 j) := by
  have hprod2 : ∏ i : Fin 3, d2 (σ i) = ∏ j : Fin 3, d2 j :=
    Fintype.prod_equiv σ _ _ (fun _ => rfl)
  have herase : ∀ i : Fin 3,
      (∏ l ∈ Finset.univ.erase (σ i), d2 l) = ∏ k ∈ Finset.univ.erase i, d2 (σ k) := by
    intro i
    refine Finset.prod_bij (fun l _ => σ.symm l) ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_erase] at hl ⊢
      exact ⟨fun h => hl.1 (by rw [← h, Equiv.apply_symm_apply]), Finset.mem_univ _⟩
    · intro a _ b _ hab
      exact σ.symm.injective hab
    · intro k hk
      rw [Finset.mem_erase] at hk
      refine ⟨σ k, Finset.mem_erase.mpr ⟨fun h => hk.1 (σ.injective h), Finset.mem_univ _⟩, ?_⟩
      simp
    · intro l _
      simp
  simp_rw [herase]
  rw [← hprod2]
  simp only [Fin.prod_univ_three, Fin.sum_univ_three]
  have ha0 : ∏ k ∈ Finset.univ.erase (0 : Fin 3), d1 k = d1 1 * d1 2 := by
    rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.prod_pair (by decide)]
  have ha1 : ∏ k ∈ Finset.univ.erase (1 : Fin 3), d1 k = d1 0 * d1 2 := by
    rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide, Finset.prod_pair (by decide)]
  have ha2 : ∏ k ∈ Finset.univ.erase (2 : Fin 3), d1 k = d1 0 * d1 1 := by
    rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide, Finset.prod_pair (by decide)]
  have hb0 : ∏ k ∈ Finset.univ.erase (0 : Fin 3), d2 (σ k) = d2 (σ 1) * d2 (σ 2) := by
    rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.prod_pair (by decide)]
  have hb1 : ∏ k ∈ Finset.univ.erase (1 : Fin 3), d2 (σ k) = d2 (σ 0) * d2 (σ 2) := by
    rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide, Finset.prod_pair (by decide)]
  have hb2 : ∏ k ∈ Finset.univ.erase (2 : Fin 3), d2 (σ k) = d2 (σ 0) * d2 (σ 1) := by
    rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide, Finset.prod_pair (by decide)]
  rw [ha0, ha1, ha2, hb0, hb1, hb2]
  ring

private lemma diag_conj_entry {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (d : n → ℂ) (i : n) :
    (U * Matrix.diagonal d * star U) i i = ∑ j : n, (Complex.normSq (U i j) : ℂ) * d j := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsq : U i j * star (U i j) = (Complex.normSq (U i j) : ℂ) := by
    simpa [Complex.star_def] using Complex.mul_conj (U i j)
  calc
    U i j * d j * star (U i j) = (U i j * star (U i j)) * d j := by ring
    _ = (Complex.normSq (U i j) : ℂ) * d j := by rw [hsq]

private lemma orthostochastic_mem_doublyStochastic {n : Type} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℂ)) :
    (Matrix.of fun i j : n => Complex.normSq (U.val i j)) ∈ doublyStochastic ℝ n := by
  rw [mem_doublyStochastic]
  refine ⟨fun i j => Complex.normSq_nonneg _, ?_, ?_⟩
  · ext i
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Matrix.of_apply]
    have hrow : (U.val * star U.val) i i = 1 := by
      rw [(Unitary.mem_iff.mp U.prop).2, Matrix.one_apply_eq]
    have hsum : (∑ j : n, (Complex.normSq (U.val i j) : ℂ)) = 1 := by
      rw [← hrow, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simpa [Matrix.star_apply, Complex.star_def] using (Complex.mul_conj (U.val i j)).symm
    have hre := congrArg Complex.re hsum
    simpa using hre
  · ext j
    simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, Matrix.of_apply]
    have hcol : (star U.val * U.val) j j = 1 := by
      rw [(Unitary.mem_iff.mp U.prop).1, Matrix.one_apply_eq]
    have hsum : (∑ i : n, (Complex.normSq (U.val i j) : ℂ)) = 1 := by
      rw [← hcol, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.star_apply, Complex.star_def, mul_comm]
      exact (Complex.mul_conj (U.val i j)).symm
    have hre := congrArg Complex.re hsum
    simpa using hre

theorem OMA.solution :
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R5_H3_R1_H2_R1.H1 := by
  intro d1 d2 U
  let B : Matrix (Fin 3) (Fin 3) ℂ := U.val * Matrix.diagonal d2 * star U.val
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => Complex.normSq (U.val i j)
  have hM : M ∈ doublyStochastic ℝ (Fin 3) := orthostochastic_mem_doublyStochastic U
  obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hM_entry : ∀ i j : Fin 3,
      (Complex.normSq (U.val i j) : ℂ) =
        ∑ σ : Equiv.Perm (Fin 3), (w σ : ℂ) * (if σ i = j then (1 : ℂ) else 0) := by
    intro i j
    have hij := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i j) hw_eq.symm
    dsimp only [M] at hij
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hij
    have hperm : ∀ σ : Equiv.Perm (Fin 3),
        (σ.permMatrix ℝ) i j = if σ i = j then (1 : ℝ) else 0 := by
      intro σ
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    simp_rw [hperm] at hij
    rw [hij]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp
  have hB_diag : ∀ i : Fin 3, B i i = ∑ σ : Equiv.Perm (Fin 3), (w σ : ℂ) * d2 (σ i) := by
    intro i
    dsimp only [B]
    rw [diag_conj_entry]
    simp_rw [hM_entry, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp
  have hB_adj_diag : ∀ i : Fin 3,
      B.adjugate i i =
        ∑ σ : Equiv.Perm (Fin 3), (w σ : ℂ) * (∏ l ∈ Finset.univ.erase (σ i), d2 l) := by
    intro i
    have hadj : B.adjugate =
        U.val * Matrix.diagonal (fun j : Fin 3 => ∏ l ∈ Finset.univ.erase j, d2 l) * star U.val := by
      dsimp only [B]
      rw [adjugate_unitary_conj, diag_fin3_adjugate]
    rw [hadj, diag_conj_entry]
    simp_rw [hM_entry, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp
  have hB_det : B.det = ∏ j : Fin 3, d2 j := by
    dsimp only [B]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hu : U.val.det * (star U.val).det = 1 := by
      rw [← Matrix.det_mul, (Unitary.mem_iff.mp U.prop).2, Matrix.det_one]
    calc
      U.val.det * (∏ j : Fin 3, d2 j) * (star U.val).det
          = (U.val.det * (star U.val).det) * (∏ j : Fin 3, d2 j) := by ring
      _ = ∏ j : Fin 3, d2 j := by rw [hu, one_mul]
  have hw_sumC : (∑ σ : Equiv.Perm (Fin 3), (w σ : ℂ)) = 1 := by
    exact_mod_cast hw_sum
  have hdet_eq :
      ∑ σ : Equiv.Perm (Fin 3), w σ • (∏ i : Fin 3, (d1 i + d2 (σ i))) =
        (Matrix.diagonal d1 + B).det := by
    rw [det_diag_add_fin3, hB_det]
    simp_rw [prod_add_fin3, Complex.real_smul, mul_add, Finset.sum_add_distrib]
    have hT1 : (∑ σ : Equiv.Perm (Fin 3), (w σ : ℂ) * (∏ i : Fin 3, d1 i)) = ∏ i : Fin 3, d1 i := by
      rw [← Finset.sum_mul, hw_sumC, one_mul]
    have hT4 : (∑ σ : Equiv.Perm (Fin 3), (w σ : ℂ) * (∏ j : Fin 3, d2 j)) = ∏ j : Fin 3, d2 j := by
      rw [← Finset.sum_mul, hw_sumC, one_mul]
    have hT2 :
        (∑ σ : Equiv.Perm (Fin 3),
          (w σ : ℂ) * (∑ i : Fin 3, (∏ k ∈ Finset.univ.erase i, d1 k) * d2 (σ i))) =
        ∑ i : Fin 3, (∏ k ∈ Finset.univ.erase i, d1 k) * B i i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hB_diag, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by ring
    have hT3 :
        (∑ σ : Equiv.Perm (Fin 3),
          (w σ : ℂ) * (∑ i : Fin 3, d1 i * (∏ l ∈ Finset.univ.erase (σ i), d2 l))) =
        ∑ i : Fin 3, d1 i * B.adjugate i i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hB_adj_diag, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hT1, hT2, hT3, hT4]
  exact mem_convexHull_of_exists_fintype w
    (fun σ : Equiv.Perm (Fin 3) => ∏ i : Fin 3, (d1 i + d2 (σ i)))
    hw_nonneg hw_sum (fun σ => ⟨σ, rfl⟩) hdet_eq
