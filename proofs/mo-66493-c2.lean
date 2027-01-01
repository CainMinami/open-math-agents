import OMAStatements.S_mo_66493_c2
import Mathlib

/-! Adapted from the mo-66493 proof by @connoranderson: twisted Vandermonde determinants over finite fields. -/

namespace OMA.Helpers

open Polynomial

theorem mo66493_repeated {F : Type} [Field F] (n : ℕ) (d : Fin n → ℕ)
    (hd : ¬ Function.Injective d) (K : Type) [Field K] [Algebra F K] (x : Fin n → K) :
    (OMA.S_mo_66493_c2.twisted d (fun _ _ => (1:F)) x).det = 0 := by
  unfold Function.Injective at hd
  push Not at hd
  obtain ⟨i, j, hij, hne⟩ := hd
  apply Matrix.det_zero_of_row_eq hne
  funext k
  simp [OMA.S_mo_66493_c2.twisted, hij]

theorem mo66493_rearr_le {n : ℕ} (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    ∑ i, d i * d (σ i) ≤ ∑ i, d i ^ 2 := by
  simpa only [sq] using (monovary_self d).sum_mul_comp_perm_le_sum_mul (σ := σ)

theorem mo66493_rearr_lt {n : ℕ} (d : Fin n → ℕ) (hd : Function.Injective d)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) :
    ∑ i, d i * d (σ i) < ∑ i, d i ^ 2 := by
  simp only [sq]
  apply (monovary_self d).sum_mul_comp_perm_lt_sum_mul_iff.mpr
  intro h
  -- Order the indices by their exponents. A strictly increasing permutation
  -- of a finite linear order fixes every point.
  let order := LinearOrder.lift' d hd
  have increasing : @StrictMono _ _ order.toPreorder order.toPreorder σ := by
    intro i j hij
    change d (σ i) < d (σ j)
    have hexp : d i < d j := hij
    exact lt_of_le_of_ne (h.symm hexp) (fun e => hexp.ne (congrArg d (σ.injective (hd e))))
  exact hσ (Equiv.ext fun i => @StrictMono.apply_eq _ order _ _ i increasing)

/-- The determinant polynomial. -/
noncomputable def mo66493_detPoly {F : Type} [Field F] {n : ℕ} (d : Fin n → ℕ)
    (R : Matrix (Fin n) (Fin n) F) : F[X] :=
  (Matrix.of fun i j => C (R i j) * X ^ (d j * d i)).det

theorem mo66493_detPoly_eq {F : Type} [Field F] {n : ℕ} (d : Fin n → ℕ)
    (R : Matrix (Fin n) (Fin n) F) :
    mo66493_detPoly d R = ∑ σ : Equiv.Perm (Fin n),
      C (((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, R (σ i) i) * X ^ (∑ i, d i * d (σ i)) := by
  unfold mo66493_detPoly
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [Matrix.of_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, ← map_prod]
  simp only [map_intCast]
  ring

theorem mo66493_detPoly_natDegree {F : Type} [Field F] {n : ℕ} (d : Fin n → ℕ)
    (R : Matrix (Fin n) (Fin n) F) :
    (mo66493_detPoly d R).natDegree ≤ ∑ i, d i ^ 2 := by
  rw [mo66493_detPoly_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  exact (natDegree_C_mul_X_pow_le _ _).trans (mo66493_rearr_le d σ)

theorem mo66493_detPoly_coeff {F : Type} [Field F] {n : ℕ} (d : Fin n → ℕ)
    (hd : Function.Injective d) (R : Matrix (Fin n) (Fin n) F) :
    (mo66493_detPoly d R).coeff (∑ i, d i ^ 2) = ∏ i, R i i := by
  rw [mo66493_detPoly_eq, Polynomial.finsetSum_coeff, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · rw [coeff_C_mul_X_pow]
    simp [sq]
  · intro σ _ hσ
    rw [coeff_C_mul_X_pow, if_neg]
    exact (ne_of_lt (mo66493_rearr_lt d hd σ hσ)).symm
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mo66493_detPoly_ne_zero {F : Type} [Field F] {n : ℕ} (d : Fin n → ℕ)
    (hd : Function.Injective d) (R : Matrix (Fin n) (Fin n) F) (hR : ∀ i j, R i j ≠ 0) :
    mo66493_detPoly d R ≠ 0 := by
  intro h
  have := mo66493_detPoly_coeff d hd R
  rw [h, coeff_zero] at this
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hR i i)) this.symm

theorem mo66493_twisted_det {F K : Type} [Field F] [Field K] [Algebra F K] {n : ℕ}
    (d : Fin n → ℕ) (R : Matrix (Fin n) (Fin n) F) (t : K) :
    (OMA.S_mo_66493_c2.twisted d R (fun j => t ^ (d j))).det = aeval t (mo66493_detPoly d R) := by
  unfold mo66493_detPoly
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp [OMA.S_mo_66493_c2.twisted, AlgHom.mapMatrix_apply, Matrix.map_apply, ← pow_mul]

end OMA.Helpers

open OMA.Helpers OMA.S_mo_66493_c2 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_66493_c2.main := by
  intro F _ _ _ n d
  refine ⟨fun hd => ⟨?_, ?_⟩, fun hd K _ _ x => mo66493_repeated n d hd K x⟩
  · let : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
    let K := FiniteField.Extension F (ringChar F) ((∑ i, d i ^ 2) + 1)
    exact ⟨K, inferInstance, Fintype.ofFinite K, inferInstance, FiniteField.finrank_extension ..⟩
  intro K _ _ _ _ hdim elements hall
  let N := (∑ i, d i ^ 2) + 1
  obtain ⟨u, hu⟩ := Field.exists_primitive_element_of_finite_top F K
  have hdeg : (minpoly F u).natDegree = N :=
    ((Field.primitive_element_iff_minpoly_natDegree_eq F u).mp hu).trans hdim
  have hlin := linearIndependent_pow (K := F) u
  rw [hdeg] at hlin
  have good : passes F N u = true := decide_eq_true (Fintype.linearIndependent_iff.mp hlin)
  cases hs : elements.find? (passes F N) with
  | none => exact False.elim (List.find?_eq_none.mp hs u (hall u) good)
  | some t =>
    refine ⟨fun j => t ^ d j, ?_, ?_⟩
    · unfold points
      rw [hs]
      rfl
    intro R hR hz
    rw [mo66493_twisted_det] at hz
    let p := mo66493_detPoly d R
    have hp : p.natDegree < N := Nat.lt_succ_of_le (mo66493_detPoly_natDegree d R)
    rw [aeval_eq_sum_range' hp, ← Fin.sum_univ_eq_sum_range] at hz
    have ht := List.find?_some hs
    unfold passes at ht
    have hc := of_decide_eq_true ht (fun i => p.coeff i.val) hz
    apply mo66493_detPoly_ne_zero d hd R hR
    change p = 0
    rw [p.as_sum_range_C_mul_X_pow' hp, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_eq_zero fun i _ => by simp [hc i]
