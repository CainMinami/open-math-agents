import OMAStatements.S_mo_300436_c2
import Mathlib

namespace MO300436

open MvPolynomial OMA.S_mo_300436_c2

lemma euler_ne_zero (k : ℕ) : euler k ≠ 0 := by
  unfold euler
  exact Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero i

lemma prod_signs {k : ℕ} (ε : Fin k → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    ∏ i, ε i = (-1) ^ (Finset.univ.filter fun i => ε i = -1).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => ε i = -1)]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i => ε i = -1), ε i =
      ∏ i ∈ Finset.univ.filter (fun i => ε i = -1), (-1 : ℤ) :=
    Finset.prod_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
  have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ ε i = -1), ε i =
      ∏ i ∈ Finset.univ.filter (fun i => ¬ ε i = -1), (1 : ℤ) :=
    Finset.prod_congr rfl fun i hi => ((hε i).resolve_right (Finset.mem_filter.mp hi).2)
  rw [h1, h2, Finset.prod_const, Finset.prod_const_one, mul_one]

end MO300436

open MO300436 MvPolynomial OMA.S_mo_300436_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_300436_c2.main := by
  intro k
  refine ⟨fun σ => ?_, fun ε hε => ?_⟩
  · unfold euler
    rw [map_prod]
    simp only [rename_X]
    exact Equiv.prod_comp σ (fun i => (X i : MvPolynomial (Fin k) ℤ))
  · have hmain : signChange ε (euler k) = C (∏ i, ε i) * euler k := by
      unfold euler signChange
      rw [map_prod]
      simp only [aeval_X]
      rw [Finset.prod_mul_distrib, map_prod]
    refine ⟨hmain, ?_⟩
    rw [hmain, prod_signs ε hε]
    constructor
    · intro h
      have h' : (C ((-1 : ℤ) ^ (Finset.univ.filter fun i => ε i = -1).card) - 1) * euler k = 0 := by
        rw [sub_mul, one_mul, h, sub_self]
      rcases mul_eq_zero.mp h' with h0 | h0
      · have h1 : ((-1 : ℤ) ^ (Finset.univ.filter fun i => ε i = -1).card) = 1 := by
          have hc : (C ((-1 : ℤ) ^ (Finset.univ.filter fun i => ε i = -1).card) :
              MvPolynomial (Fin k) ℤ) = C 1 := by
            rw [map_one]; exact sub_eq_zero.mp h0
          exact MvPolynomial.C_injective _ _ hc
        exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp h1
      · exact absurd h0 (euler_ne_zero k)
    · intro h
      rw [h.neg_one_pow, map_one, one_mul]
