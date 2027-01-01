import OMAStatements.S_mo_273981_c2
import Mathlib

open Matrix Polynomial MvPolynomial DualNumber

namespace Red273981

open OMA.S_mo_273981_c2

variable {R : Type} [CommRing R]

lemma sum_monomial_comp_neg (N : ℕ) (a : Fin (N + 1) → R) :
    (∑ k : Fin (N + 1), monomial k.val (a k)).comp (-Polynomial.X) =
      ∑ k : Fin (N + 1), monomial k.val ((-1) ^ k.val * a k) := by
  rw [Polynomial.comp, Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval₂_monomial, neg_pow, ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

lemma natDeg_sum (N : ℕ) (a : Fin (N + 1) → R) :
    (∑ k : Fin (N + 1), monomial k.val (a k)).natDegree ≤ N :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp k.isLt)

lemma coeff_sum (N : ℕ) (a : Fin (N + 1) → R) :
    (∑ k : Fin (N + 1), monomial k.val (a k)).coeff N = a (Fin.last N) := by
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (Fin.last N)]
  · simp
  · intro b _ hb
    rw [Polynomial.coeff_monomial, if_neg]
    intro h; apply hb; ext; simpa using h
  · simp

lemma eq00 (N : ℕ) : involutionEq 1 N 0 0 =
    (genericMatrix 1 N 0 0).comp (-Polynomial.X) * genericMatrix 1 N 0 0 - 1 := by
  simp [involutionEq, Matrix.mul_apply]

lemma eq_any (N : ℕ) (i j : Fin 1) : involutionEq 1 N i j = involutionEq 1 N 0 0 := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]

/-- The top variable `a_N`. -/
noncomputable def top (N : ℕ) : MvPolynomial (CoeffIdx 1 N) ℂ := MvPolynomial.X (0, 0, Fin.last N)

lemma top_sq_mem (N : ℕ) (hN : Odd N) : top N ^ 2 ∈ involutionIdeal 1 N := by
  have hmem : (involutionEq 1 N 0 0).coeff (N + N) ∈ involutionIdeal 1 N :=
    Ideal.subset_span ⟨0, 0, N + N, rfl⟩
  have hc : (involutionEq 1 N 0 0).coeff (N + N) = - top N ^ 2 := by
    rw [eq00, Polynomial.coeff_sub, genericMatrix]
    rw [sum_monomial_comp_neg, Polynomial.coeff_mul_add_eq_of_natDegree_le (natDeg_sum _ _)
      (natDeg_sum _ _), coeff_sum, coeff_sum, Polynomial.coeff_one]
    have hN0 : N + N ≠ 0 := by obtain ⟨m, rfl⟩ := hN; omega
    rw [if_neg hN0, Fin.val_last, hN.neg_one_pow, top]
    ring
  have := (involutionIdeal 1 N).neg_mem_iff.mpr (hc ▸ hmem)
  simpa using this

/-- The dual-number point `a₀ = 1`, `a_N = ε`, other coefficients `0`. -/
noncomputable def pt (N : ℕ) : CoeffIdx 1 N → DualNumber ℂ := fun x =>
  if x.2.2 = 0 then 1 else if x.2.2 = Fin.last N then ε else 0

lemma hne0 (N : ℕ) (hN : Odd N) : (0 : Fin (N + 1)) ≠ Fin.last N := by
  intro h
  have := congrArg Fin.val h
  simp at this
  obtain ⟨m, rfl⟩ := hN; omega

lemma two_terms (N : ℕ) (hN : Odd N) (c : Fin (N + 1) → DualNumber ℂ)
    (hc : ∀ k, k ≠ 0 ∧ k ≠ Fin.last N → c k = 0) :
    ∑ k : Fin (N + 1), monomial k.val (c k) =
      Polynomial.C (c 0) + Polynomial.C (c (Fin.last N)) * Polynomial.X ^ N := by
  rw [Fintype.sum_eq_add 0 (Fin.last N) (hne0 N hN)]
  · simp [Polynomial.C_mul_X_pow_eq_monomial]
  · intro k hk
    simp [hc k hk]

lemma map_eq (N : ℕ) (hN : Odd N) :
    (involutionEq 1 N 0 0).map (MvPolynomial.aeval (pt N)).toRingHom = 0 := by
  have hne := hne0 N hN
  rw [eq00, genericMatrix, sum_monomial_comp_neg, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.map_sum, Polynomial.map_sum]
  simp only [Polynomial.map_monomial]
  rw [two_terms N hN, two_terms N hN]
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_neg, MvPolynomial.aeval_X, pt, Fin.val_zero,
      Fin.val_last, if_neg hne.symm, hN.neg_one_pow, pow_zero, one_mul, neg_one_mul, ite_true,
      Polynomial.C_1]
    have h2 : (Polynomial.C ε : Polynomial (DualNumber ℂ)) * Polynomial.C ε = 0 := by
      rw [← Polynomial.C_mul, eps_mul_eps, Polynomial.C_0]
    linear_combination -((Polynomial.X : Polynomial (DualNumber ℂ)) ^ N) ^ 2 * h2
  · intro k hk; simp [pt, hk.1, hk.2]
  · intro k hk; simp [pt, hk.1, hk.2]

lemma ideal_le_ker (N : ℕ) (hN : Odd N) :
    involutionIdeal 1 N ≤ RingHom.ker (MvPolynomial.aeval (pt N)).toRingHom := by
  rw [involutionIdeal, Ideal.span_le]
  rintro z ⟨i, j, d, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, eq_any, ← Polynomial.coeff_map, map_eq N hN,
    Polynomial.coeff_zero]

end Red273981

open Red273981 in
theorem OMA.solution : type_of% @OMA.S_mo_273981_c2.main := by
  intro N hN hred
  set x := Ideal.Quotient.mk (OMA.S_mo_273981_c2.involutionIdeal 1 N) (top N) with hx
  have hnil : IsNilpotent x := ⟨2, by
    rw [hx, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact top_sq_mem N hN⟩
  have hx0 : x = 0 := hred.eq_zero x hnil
  have hval := congrArg (Ideal.Quotient.lift _ (MvPolynomial.aeval (pt N)).toRingHom
    (fun a ha => (RingHom.mem_ker).mp (ideal_le_ker N hN ha))) hx0
  rw [hx, Ideal.Quotient.lift_mk, map_zero] at hval
  have hne : (Fin.last N) ≠ 0 := (hne0 N hN).symm
  have : (MvPolynomial.aeval (pt N)).toRingHom (top N) = ε := by
    simp [top, pt, hne]
  rw [this] at hval
  have := congrArg TrivSqZeroExt.snd hval
  simp at this
