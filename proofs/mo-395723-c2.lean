import OMAStatements.S_mo_395723_c2

open OMA.S_mo_395723_c2 in
private theorem exists_good_slope {r : ℕ} (v : Fin r → Fin 2 → ℂ) (hv : ∀ i, v i ≠ 0) :
    ∃ c : ℂ, ∀ i, v i 0 + c * v i 1 ≠ 0 := by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
    ((Finset.univ : Finset (Fin r)).image (fun i => - v i 0 / v i 1))
  refine ⟨c, fun i h => ?_⟩
  by_cases h1 : v i 1 = 0
  · rw [h1, mul_zero, add_zero] at h
    apply hv i
    funext k
    fin_cases k
    · exact h
    · exact h1
  · apply hc
    rw [Finset.mem_image]
    refine ⟨i, Finset.mem_univ _, ?_⟩
    rw [div_eq_iff h1]
    linear_combination (-1 : ℂ) * h

private theorem two_case (f : Fin 2 → MvPolynomial (Fin 2) ℂ) :
    ∃ (N : ℕ) (c : Fin N → ℂ) (pts : Fin N → Fin 2 → ℂ),
      (∃ h : MvPolynomial (Fin 2) ℂ, ∑ j, c j * MvPolynomial.eval (pts j) h ≠ 0) ∧
      ∀ (i : Fin 2) (m : ℕ), ∑ j, c j * MvPolynomial.eval (pts j) (f i ^ m) = 0 := by
  set F : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun v i => MvPolynomial.eval v (f i) with hF
  by_cases hinj : Function.Injective F
  · have hsurj : Function.Surjective F := ax_grothendieck_univ f hinj
    obtain ⟨P00, h00⟩ := hsurj ![0, 0]
    obtain ⟨P10, h10⟩ := hsurj ![1, 0]
    obtain ⟨P01, h01⟩ := hsurj ![0, 1]
    obtain ⟨P11, h11⟩ := hsurj ![1, 1]
    have e : ∀ P (i : Fin 2), MvPolynomial.eval P (f i) = F P i := fun P i => rfl
    have a000 : F P00 0 = 0 := by rw [h00]; rfl
    have a001 : F P00 1 = 0 := by rw [h00]; rfl
    have a100 : F P10 0 = 1 := by rw [h10]; rfl
    have a101 : F P10 1 = 0 := by rw [h10]; rfl
    have a010 : F P01 0 = 0 := by rw [h01]; rfl
    have a011 : F P01 1 = 1 := by rw [h01]; rfl
    have a110 : F P11 0 = 1 := by rw [h11]; rfl
    have a111 : F P11 1 = 1 := by rw [h11]; rfl
    refine ⟨4, ![1, -1, -1, 1], ![P00, P10, P01, P11], ⟨f 0 * f 1, ?_⟩, ?_⟩
    · simp only [Fin.sum_univ_four, map_mul, e]
      simp [a000, a001, a100, a101, a010, a011, a110, a111]
    · intro i m
      simp only [Fin.sum_univ_four, map_pow, e]
      fin_cases i <;> simp [a000, a001, a100, a101, a010, a011, a110, a111]
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨p, q, hpq, hne⟩ := hinj
    have hk : ∃ k, p k ≠ q k := by
      by_contra hcon
      push Not at hcon
      exact hne (funext hcon)
    obtain ⟨k, hk⟩ := hk
    refine ⟨2, ![1, -1], ![p, q], ⟨MvPolynomial.X k, ?_⟩, ?_⟩
    · simp only [Fin.sum_univ_two, MvPolynomial.eval_X]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_one_mul]
      rw [← sub_eq_add_neg, sub_ne_zero]
      exact hk
    · intro i m
      have : MvPolynomial.eval p (f i) = MvPolynomial.eval q (f i) := congrFun hpq i
      simp only [Fin.sum_univ_two, map_pow, Matrix.cons_val_zero, Matrix.cons_val_one, this]
      ring

open OMA.S_mo_395723_c2 in
private theorem ridge_case : ∀ (r : ℕ) (f : Fin r → MvPolynomial (Fin 2) ℂ),
      (∀ i, ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ConstAlong (f i) v) →
      ∃ (N : ℕ) (c : Fin N → ℂ) (pts : Fin N → Fin 2 → ℂ),
        (∃ h : MvPolynomial (Fin 2) ℂ, ∑ j, c j * MvPolynomial.eval (pts j) h ≠ 0) ∧
        ∀ (i : Fin r) (m : ℕ), ∑ j, c j * MvPolynomial.eval (pts j) (f i ^ m) = 0 := by
  intro r f hf
  choose v hv0 hconst using hf
  obtain ⟨c, hc⟩ := exists_good_slope v hv0
  let ell : (Fin 2 → ℂ) → ℂ := fun p => p 0 + c * p 1
  let w : Fin r → Fin 2 → ℂ := fun i => (ell (v i))⁻¹ • v i
  have hw1 : ∀ i, ell (w i) = 1 := by
    intro i
    simp only [ell, w, Pi.smul_apply, smul_eq_mul]
    have := hc i
    field_simp
  have hwc : ∀ i (t : ℂ) (p : Fin 2 → ℂ),
      MvPolynomial.eval (p + t • w i) (f i) = MvPolynomial.eval p (f i) := by
    intro i t p
    have : t • w i = (t * (ell (v i))⁻¹) • v i := by
      simp only [w, smul_smul]
    rw [this]
    exact hconst i _ p
  let q : Finset (Fin r) → Fin 2 → ℂ := fun S => ∑ i ∈ S, w i
  have hellq : ∀ S, ell (q S) = (S.card : ℂ) := by
    intro S
    have hlin : ∀ (a b : Fin 2 → ℂ), ell (a + b) = ell a + ell b := by
      intro a b; simp only [ell, Pi.add_apply]; ring
    induction S using Finset.induction_on with
    | empty => simp [q, ell]
    | insert a S ha ih =>
      simp only [q, Finset.sum_insert ha] at ih ⊢
      rw [hlin, ih, hw1, Finset.card_insert_of_notMem ha]
      push_cast; ring
  let e := Fintype.equivFin (Finset (Fin r))
  refine ⟨Fintype.card (Finset (Fin r)), fun j => (-1 : ℂ) ^ (e.symm j).card,
    fun j => q (e.symm j), ?_, ?_⟩
  · let lp : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1
    refine ⟨∏ k ∈ Finset.range r, (lp - MvPolynomial.C (k : ℂ)), ?_⟩
    rw [(e.symm).sum_comp (fun S => (-1 : ℂ) ^ S.card * MvPolynomial.eval (q S)
      (∏ k ∈ Finset.range r, (lp - MvPolynomial.C (k : ℂ))))]
    have heval : ∀ S, MvPolynomial.eval (q S)
        (∏ k ∈ Finset.range r, (lp - MvPolynomial.C (k : ℂ)))
        = ∏ k ∈ Finset.range r, ((S.card : ℂ) - k) := by
      intro S
      rw [map_prod]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      rw [← hellq S]
      simp [lp, ell]
    simp_rw [heval]
    rw [Finset.sum_eq_single Finset.univ]
    · rw [Finset.card_univ, Fintype.card_fin]
      apply mul_ne_zero (pow_ne_zero _ (by norm_num))
      rw [Finset.prod_ne_zero_iff]
      intro k hk
      rw [Finset.mem_range] at hk
      rw [sub_ne_zero]
      exact_mod_cast (ne_of_gt hk)
    · intro S _ hS
      have hlt : S.card < r := by
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hS)
        simpa using this
      rw [Finset.prod_eq_zero (i := S.card) (Finset.mem_range.mpr hlt) (by simp), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i m
    rw [(e.symm).sum_comp (fun S => (-1 : ℂ) ^ S.card * MvPolynomial.eval (q S) (f i ^ m))]
    have key : ∀ S : Finset (Fin r), i ∉ S →
        MvPolynomial.eval (q (insert i S)) (f i ^ m) = MvPolynomial.eval (q S) (f i ^ m) := by
      intro S hS
      simp only [q, Finset.sum_insert hS, map_pow]
      congr 1
      rw [add_comm]
      have := hwc i 1 (∑ x ∈ S, w x)
      rwa [one_smul] at this
    refine Finset.sum_involution (fun S _ => if i ∈ S then S.erase i else insert i S) ?_ ?_ ?_ ?_
    · intro S _
      by_cases hS : i ∈ S
      · simp only [hS, if_true]
        have hS' : i ∉ S.erase i := Finset.notMem_erase i S
        have h1 := key (S.erase i) hS'
        rw [Finset.insert_erase hS] at h1
        rw [h1]
        have hc1 : S.card = (S.erase i).card + 1 := (Finset.card_erase_add_one hS).symm
        rw [hc1, pow_succ]; ring
      · simp only [hS, if_false]
        rw [key S hS, Finset.card_insert_of_notMem hS, pow_succ]; ring
    · intro S _ _
      by_cases hS : i ∈ S
      · simp only [hS, if_true]
        intro h
        have := Finset.notMem_erase i S
        rw [h] at this
        exact this hS
      · simp only [hS, if_false]
        intro h
        apply hS
        rw [← h]
        exact Finset.mem_insert_self i S
    · intro S _; exact Finset.mem_univ _
    · intro S _
      by_cases hS : i ∈ S
      · simp [hS, Finset.insert_erase hS]
      · simp [hS]

theorem OMA.solution : type_of% @OMA.S_mo_395723_c2.main :=
  ⟨ridge_case, two_case⟩
