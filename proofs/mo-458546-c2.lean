import OMAStatements.S_mo_458546_c2
open OMA.S_mo_458546_c2
open Finset hiding val
variable {n : ℕ} (A : Square n) (p q : Equiv.Perm (Fin n))

private lemma bounds (hp : ∀ r, weight A p ≤ weight A r)
    (hq : ∀ r, weight A r ≤ weight A q)
    (M : Matrix (Fin n) (Fin n) ℝ) (hm : M ∈ doublyStochastic ℝ (Fin n)) :
    (∑ i, ∑ j, M i j * val A i j) ∈ Set.Icc (weight A p) (weight A q) := by
  let F : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun X => ∑ i, ∑ j, X i j * val A i j
      map_add' := by intros; simp [add_mul, sum_add_distrib]
      map_smul' := by intros; simp [mul_sum, mul_assoc] }
  change M ∈ (doublyStochastic ℝ (Fin n) : Set _) at hm
  rw [doublyStochastic_eq_convexHull_permMatrix] at hm
  apply convexHull_min _ ((convex_Icc (weight A p) (weight A q)).linear_preimage F) hm
  rintro _ ⟨r, rfl⟩
  have e : F (r.permMatrix ℝ) = weight A r := by
    simp [F, Equiv.Perm.permMatrix, weight]
  change F _ ∈ Set.Icc _ _
  rw [e]
  exact ⟨hp r, hq r⟩

private lemma exchange (i j : Fin n) :
    weight A ((Equiv.swap i j).trans p) + val A i (p i) + val A j (p j) =
    weight A p + val A i (p j) + val A j (p i) := by
  by_cases h : i = j
  · subst j; simp
  have e (k : Fin n) :
      val A k (p (Equiv.swap i j k)) =
      val A k (p k) + (if k = i then val A i (p j) - val A i (p i) else 0) +
        (if k = j then val A j (p i) - val A j (p j) else 0) := by
    by_cases hi : k = i
    · subst k; simp [h]
    by_cases hj : k = j
    · subst k; simp [hi]
    simp [hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
  simp only [weight, Equiv.trans_apply, e, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  ring

private lemma moment (m : ℕ) :
    ∑ k : Fin m, (k.val : ℝ) * (k.val + 1 : ℝ) =
      (m : ℝ) * (m - 1) * (m + 1) / 3 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ) * (k + 1))]
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma scaled (hp : ∀ r, weight A p ≤ weight A r)
    (hq : ∀ r, weight A r ≤ weight A q)
    (B : Fin n → Fin n → ℝ) (d : ℝ) (hd : 0 < d)
    (hb : ∀ i j, 0 ≤ B i j) (hr : ∀ i, ∑ j, B i j = d)
    (hc : ∀ j, ∑ i, B i j = d) :
    weight A p * d ≤ (∑ i, ∑ j, B i j * val A i j) ∧
    (∑ i, ∑ j, B i j * val A i j) ≤ weight A q * d := by
  let M := Matrix.of fun i j => B i j / d
  have hm : M ∈ doublyStochastic ℝ (Fin n) := by
    apply mem_doublyStochastic_iff_sum.mpr
    refine ⟨fun i j => div_nonneg (hb i j) hd.le, ?_, ?_⟩
    · intro i; simp [M, ← sum_div, hr, hd.ne']
    · intro j; simp [M, ← sum_div, hc, hd.ne']
  have h := bounds A p q hp hq M hm
  simp only [M, Matrix.of_apply, div_mul_eq_mul_div, ← sum_div, Set.mem_Icc] at h
  exact ⟨(le_div_iff₀ hd).mp h.1, (div_le_iff₀ hd).mp h.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_458546_c2.main := by
  intro n A hn ha p q hp hq
  obtain ⟨hr, hc, _, _⟩ := ha
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  let d := (n : ℝ) * ((n : ℝ)^2 - 1) / 2
  have hd : 0 < d := by
    have : 0 < (n : ℝ)^2 - 1 := by nlinarith
    unfold d
    positivity
  have hu := scaled A p q hp hq (fun i j => val A i j - 1) d hd
    (by intros; simp [val])
    (by intro i; rw [sum_sub_distrib, hr]; simp [d]; ring)
    (by intro j; rw [sum_sub_distrib, hc]; simp [d]; ring)
  have hl := scaled A p q hp hq (fun i j => (n : ℝ)^2 - val A i j) d hd
    (by
      intro i j
      apply sub_nonneg.mpr
      unfold val
      rw [sq]
      exact_mod_cast (show (A (i,j)).val + 1 ≤ n * n from (A (i,j)).isLt))
    (by intro i; rw [sum_sub_distrib, hr]; simp [d]; ring)
    (by intro j; rw [sum_sub_distrib, hc]; simp [d]; ring)
  have he : (∑ i, ∑ j, (val A i j - 1) * val A i j) =
      (n : ℝ)^2 * ((n : ℝ)^2 - 1) * ((n : ℝ)^2 + 1) / 3 := by
    have e := A.sum_comp (fun k => (k.val : ℝ) * (k.val + 1 : ℝ))
    rw [Fintype.sum_prod_type, moment] at e
    simpa [val, sq] using e
  have ht : (∑ i, ∑ j, ((n : ℝ)^2 - val A i j) * val A i j) +
      (∑ i, ∑ j, (val A i j - 1) * val A i j) =
      ((n : ℝ)^2 - 1) * (n * ((n : ℝ) * (n^2 + 1) / 2)) := by
    have e (x : ℝ) : ((n : ℝ)^2 - x) * x + (x - 1) * x = ((n : ℝ)^2 - 1) * x := by ring
    simp only [← sum_add_distrib, e, ← mul_sum, hr, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have lo : 3 * weight A p ≤ (n : ℝ) * (n^2 + 1) := by
    apply le_of_mul_le_mul_right _ hd
    unfold d at *
    linarith only [hl.1, ht, he]
  have hi : 2 * (n : ℝ) * (n^2 + 1) ≤ 3 * weight A q := by
    apply le_of_mul_le_mul_right _ hd
    unfold d at *
    linarith only [hu.2, he]
  refine ⟨lo, hi, ?_, ?_, ?_, ?_⟩
  · intro i
    have e (j : Fin n) : val A i (p i) + val A j (p j) ≤ val A i (p j) + val A j (p i) := by
      linarith only [exchange A p i j, hp ((Equiv.swap i j).trans p)]
    have h := sum_le_sum (s := univ) (fun j _ => e j)
    rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp p (val A i), hr, hc] at h
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    unfold weight
    linarith only [h]
  · intro i
    have e (j : Fin n) : val A i (q j) + val A j (q i) ≤ val A i (q i) + val A j (q j) := by
      linarith only [exchange A q i j, hq ((Equiv.swap i j).trans q)]
    have h := sum_le_sum (s := univ) (fun j _ => e j)
    rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp q (val A i), hr, hc] at h
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    unfold weight
    linarith only [h]
  · by_contra! h
    have : NeZero n := ⟨by omega⟩
    have e := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Fin n)).Nonempty)
      (fun i _ => h i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at e
    exact (not_lt_of_ge lo) e
  · by_contra! h
    have : NeZero n := ⟨by omega⟩
    have e := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Fin n)).Nonempty)
      (fun i _ => h i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at e
    unfold weight at hi
    linarith only [hi, e]
