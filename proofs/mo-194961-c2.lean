import OMAStatements.S_mo_194961_c2

open Finset MvPolynomial FiniteField

private theorem moment (K : Type) [Field K] [Fintype K] [DecidableEq K] (m : ℕ) :
    ∑ a : K, a ^ m = if m ≠ 0 ∧ Fintype.card K - 1 ∣ m then (-1 : K) else 0 := by
  by_cases h : m = 0
  · simp [h, FiniteField.cast_card_eq_zero]
  let e : Kˣ ↪ K := ⟨Units.val, Units.val_injective⟩
  have he : univ.map e = univ \ {0} := by
    ext a
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, e] using! isUnit_iff_ne_zero
  rw [← sum_sdiff ({0} : Finset K).subset_univ, sum_singleton, zero_pow h, add_zero,
    ← he, sum_map]
  simpa [e, h] using sum_pow_units K m

theorem OMA.solution : type_of% @OMA.S_mo_194961_c2.main := by
  intro K _ _ _ n r f F
  let S := univ.filter fun x : Fin n → K => ∀ j, eval x (f j) = 0
  have hs : ∀ x, x ∈ S ↔ ∀ j, eval x (f j) = 0 := by simp [S]
  have ind (x : Fin n → K) : eval x F = if x ∈ S then 1 else 0 := by
    simp only [F, map_prod, map_sub, map_one, map_pow]
    split_ifs with hx
    · apply prod_eq_one
      intro j _
      rw [(hs x).mp hx j, zero_pow (Nat.sub_pos_of_lt (Fintype.one_lt_card : 1 < Fintype.card K)).ne', sub_zero]
    · rw [hs] at hx
      obtain ⟨j, hj⟩ := not_forall.mp hx
      apply prod_eq_zero (mem_univ j)
      rw [pow_card_sub_one_eq_one _ hj, sub_self]
  have count : (∑ x, eval x F) =
      (Fintype.card {x : Fin n → K // ∀ j, eval x (f j) = 0} : K) := by
    rw [Fintype.card_of_subtype S hs, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
      ← Fintype.sum_extend_by_zero S, sum_congr rfl fun x _ => ind x]
  rw [← count]
  simp only [eval_eq']
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sum]
  congr 1
  simpa only [Fintype.piFinset_univ, moment] using
    (Finset.sum_prod_piFinset (univ : Finset K) (fun (i : Fin n) (a : K) => a ^ d i))
