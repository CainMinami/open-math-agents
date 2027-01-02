import OMAStatements.S_mo_368182_c2

open Finset MvPolynomial
open OMA.S_mo_368182_c2

namespace OMA.S_mo_368182_c2

variable {R : Type} [CommRing R] {m n d : ℕ}

private theorem moments_eq (x : Fin m → Fin d → R) (y : Fin n → Fin d → R) (r : ℕ) :
    contraction x y r =
      ∑ a : Fin m × Fin n, (∑ k, x a.1 k * y a.2 k) ^ r := by
  rw [Fintype.sum_prod_type]
  simp only [contraction, moment, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h := Fintype.prod_sum (κ := fun _ : Fin r => Fin d)
    (fun _ k => x i k * y j k)
  simpa only [prod_const, card_univ, Fintype.card_fin, prod_mul_distrib] using h.symm

variable {σ : Type} [Fintype σ] (z : σ → R)

private noncomputable def elem (k : ℕ) := eval z (esymm σ R k)

private theorem elem_zero : elem z 0 = 1 := by
  simp [elem]

variable [Algebra ℚ R] {N : ℕ}

private theorem step_eq (k : Fin (N + 1)) (hk : k.val ≠ 0) :
    (∑ i : Fin (N + 1) with i.val < k.val,
      newtonMatrix N (fun r => ∑ a, z a ^ r) k i * elem z i.val) = elem z k.val := by
  have h := congrArg (eval z) (mul_esymm_eq_sum σ R k.val)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, psum,
    eval_X, ← elem.eq_def] at h
  have hinv : algebraMap ℚ R (k.val : ℚ)⁻¹ * (k.val : R) = 1 := by
    simpa using congrArg (algebraMap ℚ R) (inv_mul_cancel₀
      (show (k.val : ℚ) ≠ 0 by exact_mod_cast hk))
  have he := congrArg (fun u => algebraMap ℚ R (k.val : ℚ)⁻¹ * u) h
  rw [← mul_assoc, hinv, one_mul] at he
  rw [he, mul_sum, mul_sum]
  refine sum_bij (fun i _ => (i.val, k.val - i.val)) ?_ ?_ ?_ ?_
  · intro i hi
    have hi' := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_sub_of_le hi'.le), hi'⟩
  · intro i _ j _ hij
    exact Fin.ext (congrArg Prod.fst hij)
  · rintro ⟨a,b⟩ hab
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at hab
    exact ⟨⟨a, by omega⟩, mem_filter.mpr ⟨mem_univ _, hab.2⟩, Prod.ext rfl
      (show k.val - a = b by omega)⟩
  · intro i hi
    simp only [newtonMatrix, Matrix.of_apply, if_neg hk, if_pos (mem_filter.mp hi).2]
    ring

private theorem column_eq (t : ℕ) (k : Fin (N + 1)) (ht : k.val ≤ t) :
    (newtonMatrix N (fun r => ∑ a, z a ^ r) ^ t) k 0 = elem z k.val := by
  induction t generalizing k with
  | zero =>
    have : k = 0 := Fin.ext (Nat.eq_zero_of_le_zero ht)
    simp [this, elem_zero]
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]
    by_cases hk : k.val = 0
    · rw [sum_eq_single (0 : Fin (N + 1))]
      · rw [ih 0 (Nat.zero_le t)]
        simp only [newtonMatrix, Matrix.of_apply, hk, Fin.val_zero, if_true, one_mul]
      · intro i _ hi
        have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp only [newtonMatrix, Matrix.of_apply, if_pos hk, if_neg hi', zero_mul]
      · simp
    · refine Eq.trans ?_ (step_eq z k hk)
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i.val < k.val
      · rw [if_pos hi, ih i (by omega)]
      · simp only [newtonMatrix, Matrix.of_apply, if_neg hk, if_neg hi, zero_mul]

private theorem product_eq (hN : Fintype.card σ = N) :
    (∏ a, (1 + z a)) =
      ∑ k, (newtonMatrix N (fun r => ∑ a, z a ^ r) ^ N) k 0 := by
  rw [prod_one_add, sum_powerset, card_univ, hN]
  symm
  calc
    _ = ∑ k : Fin (N + 1), elem z k.val :=
      sum_congr rfl fun k _ => column_eq z N k (Nat.le_of_lt_succ k.isLt)
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range]
      simp [elem, esymm]

end OMA.S_mo_368182_c2

theorem OMA.solution : type_of% @OMA.S_mo_368182_c2.main := by
  intro R _ _ m n d x y
  have h := product_eq (fun a : Fin m × Fin n => ∑ k, x a.1 k * y a.2 k)
    (N := m * n) (by simp)
  rw [Fintype.prod_prod_type] at h
  rw [show contraction x y = _ from funext (moments_eq x y)]
  exact h
