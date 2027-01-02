import OMAStatements.S_mo_333962_c2

open OMA.S_mo_333962_c2 MvPolynomial Finset

private theorem expandCover {n : ℕ} (W : Finset (Fin n) → Bool)
    (w : Finset (Fin n) → ℝ) :
    (if ∀ i : Fin n, ∃ A, W A = true ∧ i ∈ A then ∏ A, w A else 0) =
    ∑ T : Finset (Fin n), (-1 : ℝ) ^ T.card *
      ∏ A, (if W A = true → Disjoint A T then w A else 0) := by
  let f := fun i : Fin n => if ∃ A, W A = true ∧ i ∈ A then (0 : ℝ) else -1
  calc
    _ = (∏ i, (1 + f i)) * ∏ A, w A := by
      split
      next h => simp [f, h]
      next h =>
        obtain ⟨i, hi⟩ := not_forall.mp h
        rw [prod_eq_zero (mem_univ i) (by simp [f, hi]), zero_mul]
    _ = _ := by
      rw [prod_one_add, powerset_univ, sum_mul]
      refine sum_congr rfl fun T _ => ?_
      by_cases h : ∀ A, W A = true → Disjoint A T
      · have hf : ∀ i ∈ T, f i = -1 := by
          intro i hi
          exact if_neg fun ⟨A, hA, ha⟩ => disjoint_left.mp (h A hA) ha hi
        rw [prod_congr rfl hf, prod_const]
        rw [Fintype.prod_ite_zero, if_pos h]
      · push Not at h
        obtain ⟨A, hA, hd⟩ := h
        obtain ⟨i, ha, hi⟩ := not_disjoint_iff.mp hd
        have hz : f i = 0 := if_pos ⟨A, hA, ha⟩
        rw [prod_eq_zero hi hz, zero_mul, prod_eq_zero (mem_univ A) (by simp [hA, hd]), mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_333962_c2.main := by
  intro n
  have value : ∀ p : Finset (Fin n) → ℝ, coverProb n p = eval₂ (Int.castRingHom ℝ) p (coverPoly n) := by
    intro p
    change coverProb n p = eval₂Hom (Int.castRingHom ℝ) p (coverPoly n)
    unfold coverProb coverPoly
    simp_rw [expandCover]
    rw [sum_comm, map_sum]
    refine sum_congr rfl fun T _ => ?_
    let g := fun (A : Finset (Fin n)) (b : Bool) =>
      if b = true → Disjoint A T then (if b = true then p A else 1 - p A) else 0
    rw [← mul_sum, ← Fintype.prod_sum g, map_mul, map_pow, map_neg, map_one, map_prod]
    congr 1
    refine prod_congr rfl fun A _ => ?_
    by_cases h : Disjoint A T <;> simp [g, h]
  refine ⟨fun p _ => value p, ?_, ?_⟩
  · intro e
    unfold coverPoly
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun T => ?_
    rw [map_mul, map_pow, map_neg, map_one, map_prod]
    apply congrArg₂ (· * ·)
    · simp [Equiv.finsetCongr]
    · refine Fintype.prod_equiv (Equiv.finsetCongr e) _ _ fun A => ?_
      change _ = if Disjoint (A.map e.toEmbedding) (T.map e.toEmbedding) then 1
        else 1 - X (A.map e.toEmbedding)
      by_cases h : Disjoint A T <;> simp [disjoint_map, h]
  · intro q _
    rw [value]
    change eval₂Hom (Int.castRingHom ℝ) (fun _ => q) (coverPoly n) = _
    unfold coverPoly
    rw [map_sum]
    let f := fun k : ℕ => (-1 : ℝ) ^ k * (1 - q) ^ (2 ^ n - 2 ^ (n - k) : ℕ)
    trans ∑ T ∈ (univ : Finset (Fin n)).powerset, f T.card
    · rw [powerset_univ]
      refine sum_congr rfl fun T _ => ?_
      rw [map_mul, map_pow, map_neg, map_one, map_prod]
      unfold f
      congr 1
      trans ∏ _A ∈ ((Tᶜ).powerset)ᶜ, (1 - q)
      · have hh : ((Tᶜ).powerset)ᶜ = univ.filter (fun A => ¬ Disjoint A T) := by
          ext A
          simp [subset_compl_iff_disjoint_right]
        rw [hh, prod_filter]
        refine prod_congr rfl fun A _ => ?_
        by_cases h : Disjoint A T <;> simp [h]
      · simp [prod_const, card_compl, card_powerset, Fintype.card_finset]
    · rw [sum_powerset_apply_card]
      simp [f, nsmul_eq_mul]
