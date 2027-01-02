import OMAStatements.S_mo_298142_c2
import Mathlib

-- Upstream: lefttosolve statements/mo-298142-c2.lean (declaration OMA.S_mo_298142_c2.main)

-- Credit: @TataSatyaPratheek
-- Proof (the argument sketched in review issue #259065). Only the factor j = i of
-- ∏_j (x - x_j) involves x_i, so ∂_i g = -∏_{j ≠ i} (X - x_j) and
-- -formula = Σ_i f(x_i)/g'(x_i) · ∏_{j ≠ i} (X - x_j), where g'(x_i) = ∏_{j ≠ i} (x_i - x_j) ≠ 0.
-- This polynomial has degree < n and takes the value f(x_i) at every x_i; so does f mod g, since
-- g is monic of degree n and vanishes at the x_i. Two polynomials of degree < n agreeing at n
-- distinct points are equal.

namespace W73mo298142

open Polynomial OMA.S_mo_298142_c2

theorem partialG_eq {n : ℕ} (x : Fin n → ℚ) (i : Fin n) :
    partialG x i = -∏ j ∈ Finset.univ.erase i, (X - C (x j)) := by
  have hsplit : G n = (MvPolynomial.X none - MvPolynomial.X (some i)) *
      ∏ j ∈ Finset.univ.erase i, (MvPolynomial.X none - MvPolynomial.X (some j)) := by
    rw [G, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hzero : MvPolynomial.pderiv (some i) (∏ j ∈ Finset.univ.erase i,
      (MvPolynomial.X none - MvPolynomial.X (some j) : MvPolynomial (Option (Fin n)) ℚ)) = 0 := by
    refine Finset.prod_induction _ (fun q => MvPolynomial.pderiv (some i) q = 0) ?_ ?_ ?_
    · intro a b ha hb
      rw [MvPolynomial.pderiv_mul, ha, hb, zero_mul, mul_zero, add_zero]
    · exact Derivation.map_one_eq_zero _
    · intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have h1 : (none : Option (Fin n)) ≠ some i := (Option.some_ne_none i).symm
      have h2 : (some j : Option (Fin n)) ≠ some i := fun h => hji (Option.some_injective _ h)
      rw [map_sub, MvPolynomial.pderiv_X_of_ne h1, MvPolynomial.pderiv_X_of_ne h2, sub_zero]
  have hlin : MvPolynomial.pderiv (some i)
      (MvPolynomial.X none - MvPolynomial.X (some i) : MvPolynomial (Option (Fin n)) ℚ) = -1 := by
    rw [map_sub, MvPolynomial.pderiv_X_of_ne (Option.some_ne_none i).symm,
      MvPolynomial.pderiv_X_self, zero_sub]
  rw [partialG, hsplit, MvPolynomial.pderiv_mul, hzero, hlin, mul_zero, add_zero, neg_one_mul,
    map_neg, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp

end W73mo298142

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_298142_c2.main := by
  intro n x hn hx f
  classical

  have hmonic : (OMA.S_mo_298142_c2.g x).Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (x j)
  have hnat_g : (OMA.S_mo_298142_c2.g x).natDegree = n := by
    rw [OMA.S_mo_298142_c2.g, natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C (x j)]
    simp
  have hgx : ∀ i, (OMA.S_mo_298142_c2.g x).eval (x i) = 0 := by
    intro i
    rw [OMA.S_mo_298142_c2.g, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hder : ∀ i, (derivative (OMA.S_mo_298142_c2.g x)).eval (x i) =
      ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
    intro i
    rw [OMA.S_mo_298142_c2.g, derivative_prod_finset, eval_finset_sum, Finset.sum_eq_single i]
    · simp [eval_prod]
    · intro k _ hki
      rw [eval_mul, eval_prod,
        Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hki, Finset.mem_univ i⟩) (by simp),
        zero_mul]
    · simp
  have hne : ∀ i, ∏ j ∈ Finset.univ.erase i, (x i - x j) ≠ 0 := by
    intro i
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.2 (hx.ne (Finset.ne_of_mem_erase hj).symm)
  have hform : -OMA.S_mo_298142_c2.formula x f = ∑ i, C (f.eval (x i) /
      (derivative (OMA.S_mo_298142_c2.g x)).eval (x i)) * ∏ j ∈ Finset.univ.erase i, (X - C (x j)) := by
    rw [OMA.S_mo_298142_c2.formula, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [W73mo298142.partialG_eq, mul_neg, neg_neg]
  have hevalF : ∀ i, (-OMA.S_mo_298142_c2.formula x f).eval (x i) = f.eval (x i) := by
    intro i
    rw [hform, eval_finset_sum, Finset.sum_eq_single i]
    · rw [eval_mul, eval_C, eval_prod, hder]
      simp only [eval_sub, eval_X, eval_C]
      exact div_mul_cancel₀ _ (hne i)
    · intro k _ hki
      rw [eval_mul, eval_prod,
        Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hki, Finset.mem_univ i⟩) (by simp),
        mul_zero]
    · simp
  have hdegF : (-OMA.S_mo_298142_c2.formula x f).degree < n := by
    rw [← mem_degreeLT, hform]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← smul_eq_C_mul]
    refine Submodule.smul_mem _ _ ?_
    rw [mem_degreeLT]
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C (x j)]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.sub_lt hn one_pos
  have hdegR : (f %ₘ OMA.S_mo_298142_c2.g x).degree < n := by
    have := degree_modByMonic_lt f hmonic
    rwa [degree_eq_natDegree hmonic.ne_zero, hnat_g] at this
  have hevalR : ∀ i, (f %ₘ OMA.S_mo_298142_c2.g x).eval (x i) = f.eval (x i) := by
    intro i
    have h := congrArg (eval (x i)) (modByMonic_add_div f (OMA.S_mo_298142_c2.g x))
    rw [eval_add, eval_mul, hgx, zero_mul, add_zero] at h
    exact h
  have hs : (Finset.univ.image x).card = n := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  refine eq_of_degree_sub_lt_of_eval_finset_eq (Finset.univ.image x) ?_ ?_
  · rw [hs]
    exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt hdegR hdegF)
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
    rw [hevalR, hevalF]
