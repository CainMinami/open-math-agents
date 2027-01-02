import OMAStatements.S_mo_117552_c2
import Mathlib

open Polynomial

namespace P2_mo_117552

variable {K : Type} [Field K]

lemma aux (n : ℕ) : ∀ x y z w : K[X], z.natDegree = n → x + w = X → x * w - y * z = 1 →
    ∃ (γ : Matrix (Fin 2) (Fin 2) K[X]) (c : K), c ≠ 0 ∧ γ.det = C c ∧
      γ * !![x, y; z, w] = OMA.S_mo_117552_c2.steinberg K * γ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y z w hn htr hdet
  have hw : w = X - x := by rw [← htr]; ring
  by_cases hz0 : z = 0
  · exfalso
    subst hz0
    have hxw : x * w = 1 := by simpa using hdet
    have hx := natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one w hxw)
    have hw' := natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one_right x hxw)
    have h1 := natDegree_add_le x w
    rw [htr, natDegree_X] at h1
    omega
  by_cases hd : z.natDegree = 0
  · subst hw
    refine ⟨!![z, X - x; 0, 1], z.coeff 0, ?_, ?_, ?_⟩
    · intro h
      apply hz0
      rw [eq_C_of_natDegree_eq_zero hd, h, C_0]
    · rw [Matrix.det_fin_two_of, ← eq_C_of_natDegree_eq_zero hd]; ring
    · unfold OMA.S_mo_117552_c2.steinberg
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first
        | ring1
        | linear_combination (-1 : K[X]) * hdet
  · set q := x / z with hq
    set x' := x % z with hx'
    have hxq : x = q * z + x' := by
      rw [hq, hx', mul_comm]; exact (EuclideanDomain.div_add_mod x z).symm
    set y1 := q * x' + y - q * w with hy1
    have hlt : x'.natDegree < z.natDegree := natDegree_mod_lt x hd
    have hrel : z * y1 = x' * (X - x') - 1 := by
      rw [hy1]; rw [hw] at hdet ⊢; rw [hxq] at hdet ⊢; linear_combination (-1 : K[X]) * hdet
    have hy1lt : (-y1).natDegree < n := by
      rw [natDegree_neg, ← hn]
      by_cases hy0 : y1 = 0
      · rw [hy0, natDegree_zero]; omega
      have h1 : (z * y1).natDegree = z.natDegree + y1.natDegree := natDegree_mul hz0 hy0
      have h2 : (x' * (X - x') - 1).natDegree ≤ x'.natDegree + max 1 x'.natDegree := by
        refine (natDegree_sub_le _ _).trans ?_
        rw [natDegree_one]
        refine max_le ((natDegree_mul_le).trans ?_) (Nat.zero_le _)
        have := natDegree_sub_le (X : K[X]) x'
        rw [natDegree_X] at this
        omega
      rw [hrel] at h1
      omega
    obtain ⟨γ, c, hc, hdetγ, hγ⟩ := ih _ hy1lt (w + q * z) (-z) (-y1) x' rfl
      (by rw [hxq] at htr; linear_combination htr)
      (by rw [hy1]; linear_combination hdet - w * hxq)
    refine ⟨γ * !![0, 1; -1, q], c, hc, ?_, ?_⟩
    · rw [Matrix.det_mul, hdetγ, Matrix.det_fin_two_of]; ring
    · have hN : !![(0 : K[X]), 1; -1, q] * !![x, y; z, w] =
          !![w + q * z, -z; -y1, x'] * !![(0 : K[X]), 1; -1, q] := by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hy1] <;>
          first | ring1 | (rw [hxq]; ring1)
      rw [Matrix.mul_assoc, hN, ← Matrix.mul_assoc, hγ, Matrix.mul_assoc]

end P2_mo_117552

theorem OMA.solution : type_of% @OMA.S_mo_117552_c2.main := by
  intro K _ σ htr hdet
  rw [Matrix.eta_fin_two σ] at htr hdet ⊢
  rw [Matrix.trace_fin_two_of] at htr
  rw [Matrix.det_fin_two_of] at hdet
  exact P2_mo_117552.aux _ _ _ _ _ rfl htr (by linear_combination hdet)
