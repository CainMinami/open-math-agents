import OMAStatements.S_arxiv_2103_07411_c2
import Mathlib

namespace WE04H

open MvPolynomial OMA.S_arxiv_2103_07411_c2

variable {n r : ℕ}

/-- The linear form through the `ℙ¹` point `x k`. -/
noncomputable def lin (a : Fin 2 → ℂ) : MvPolynomial (Fin 2 ⊕ Fin (n + 1)) ℂ :=
  C (a 1) * X (Sum.inl 0) - C (a 0) * X (Sum.inl 1)

theorem lin_hom (a : Fin 2 → ℂ) :
    (lin (n := n) a).IsWeightedHomogeneous blockWeight (1, 0) := by
  unfold lin
  have h0 := (isWeightedHomogeneous_X ℂ (blockWeight (m := 2) (n := n + 1)) (Sum.inl 0)).C_mul (a 1)
  have h1 := (isWeightedHomogeneous_X ℂ (blockWeight (m := 2) (n := n + 1)) (Sum.inl 1)).C_mul (a 0)
  simp only [blockWeight, Sum.elim_inl] at h0 h1
  rw [← mem_weightedHomogeneousSubmodule] at h0 h1 ⊢
  exact Submodule.sub_mem _ h0 h1

theorem lin_eval (a b : Fin 2 → ℂ) (c : Fin (n + 1) → ℂ) :
    eval (Sum.elim b c) (lin (n := n) a) = a 1 * b 0 - a 0 * b 1 := by
  simp [lin]

/-- The product of the linear forms through all points but `j`. -/
noncomputable def sep (x : Fin r → Fin 2 → ℂ) (j : Fin r) : MvPolynomial (Fin 2 ⊕ Fin (n + 1)) ℂ :=
  ∏ k ∈ Finset.univ.erase j, lin (x k)

theorem sep_hom (x : Fin r → Fin 2 → ℂ) (j : Fin r) :
    (sep (n := n) x j).IsWeightedHomogeneous blockWeight (r - 1, 0) := by
  have h := IsWeightedHomogeneous.prod (Finset.univ.erase j) (fun k => lin (n := n) (x k))
    (fun _ => ((1, 0) : ℕ × ℕ)) (fun k _ => lin_hom (x k))
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin] at h
  simpa [sep] using h

theorem sep_eval (x : Fin r → Fin 2 → ℂ) (y : Fin r → Fin (n + 1) → ℂ) (j i : Fin r) :
    eval (Sum.elim (x i) (y i)) (sep x j) = if i = j then
      eval (Sum.elim (x j) (y j)) (sep x j) else 0 := by
  split_ifs with h
  · rw [h]
  · rw [sep, map_prod]
    apply Finset.prod_eq_zero (i := i) (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩)
    rw [lin_eval]
    ring

theorem sep_ne (x : Fin r → Fin 2 → ℂ) (y : Fin r → Fin (n + 1) → ℂ)
    (hx : ∀ i j, i ≠ j → x i 0 * x j 1 - x i 1 * x j 0 ≠ 0) (j : Fin r) :
    eval (Sum.elim (x j) (y j)) (sep x j) ≠ 0 := by
  rw [sep, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
  rw [lin_eval]
  have := hx j k (Finset.ne_of_mem_erase hk).symm
  intro h; apply this; linear_combination h

end WE04H

open MvPolynomial OMA.S_arxiv_2103_07411_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_07411_c2.main := by
  intro n r x y hx v
  let c : Fin r → ℂ := fun j => v j / eval (Sum.elim (x j) (y j)) (WE04H.sep x j)
  refine ⟨∑ j, C (c j) * WE04H.sep x j, ?_, fun i => ?_⟩
  · rw [← mem_weightedHomogeneousSubmodule]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [mem_weightedHomogeneousSubmodule]
    exact (WE04H.sep_hom x j).C_mul (c j)
  · rw [map_sum]
    simp only [map_mul, eval_C]
    rw [Finset.sum_eq_single i]
    · simp only [c]
      field_simp [WE04H.sep_ne x y hx i]
    · intro j _ hj
      rw [WE04H.sep_eval x y j i, if_neg (Ne.symm hj), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
