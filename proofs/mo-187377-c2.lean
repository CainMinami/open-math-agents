import OMAStatements.S_mo_187377_c2
open Polynomial Finset OMA.S_mo_187377_c2

private noncomputable def facSq (k : ℕ) : ℤ[X] := 1 - X ^ (k ^ 2)

private theorem six (t : ℕ) :
    facSq (3*t) * facSq (4*t) * facSq (5*t) =
    ∑ j : Fin 6, C (signTerm j) * X ^ (weight j * t^2) := by
  simp [facSq, Fin.sum_univ_succ, signTerm, weight, mul_pow, pow_mul' (X : ℤ[X])]
  ring

private theorem grouped (r : ℕ) :
    (∏ k ∈ groupIndices r, facSq k) =
    ∑ a : Fin r → Fin 6, C (∏ i, signTerm (a i)) *
      X ^ (∑ i, weight (a i) * scale i.val ^ 2) := by
  unfold groupIndices
  rw [prod_union, prod_union, prod_image, prod_image, prod_image,
      ← prod_mul_distrib, ← prod_mul_distrib]
  · simp_rw [six]
    rw [Fintype.prod_sum]
    simp only [prod_mul_distrib, prod_pow_eq_pow_sum, map_prod]
  all_goals
    simp [Set.InjOn, Finset.disjoint_left, scale]
    intros
    omega

private theorem restSq (u : Finset ℕ) :
    (∏ k ∈ u, facSq k) =
    ∑ s ∈ u.powerset, C ((-1 : ℤ) ^ s.card) * X ^ (∑ k ∈ s, k^2) := by
  unfold facSq
  simp only [sub_eq_add_neg, prod_one_add]
  apply sum_congr rfl
  intro s _
  simp only [prod_neg, prod_pow_eq_pow_sum, map_pow, map_neg, map_one]

private theorem atDegree (n : ℕ) :
    (∏ k ∈ Icc 1 n, facSq k).coeff n = signedSum n := by
  have h : groupIndices (n / 50) ⊆ Icc 1 n := by
    intro k hk
    simp [groupIndices, scale] at hk
    simp only [mem_Icc]
    rcases hk with ((⟨i, hi⟩ | ⟨i, hi⟩) | ⟨i, hi⟩) <;> omega
  rw [← prod_sdiff h, grouped, restSq]
  simp only [signedSum, sum_mul, mul_sum, finsetSum_coeff]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro a _
  rw [mul_mul_mul_comm, ← map_mul, ← pow_add, coeff_C_mul_X_pow]

theorem OMA.solution : type_of% @OMA.S_mo_187377_c2.main := by
  intro n M h
  change (∏ k ∈ Icc 1 M, facSq k).coeff n = signedSum n
  induction M, h using Nat.le_induction with
  | base => exact atDegree n
  | succ m hm ih =>
    have he : Icc 1 (m+1) = insert (m+1) (Icc 1 m) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    have hn : ¬ (m+1)^2 ≤ n := by nlinarith
    rw [he, prod_insert (by simp), mul_comm, facSq, mul_sub, mul_one, coeff_sub,
        coeff_mul_X_pow', if_neg hn, sub_zero, ih]
