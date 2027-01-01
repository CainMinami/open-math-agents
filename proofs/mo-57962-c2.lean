import OMAStatements.S_mo_57962_c2
open Finset Filter Topology OMA.S_mo_57962_c2
variable {m n : ℕ} [NeZero m] [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}

omit [NeZero m] in
private lemma den (h : ∀ i j, 0 < M i j) {x : Fin m → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin m)) (j : Fin n) :
    0 < (n : ℝ) * ∑ i, x i * M i j := by
  have e : (∑ _i : Fin m, (0 : ℝ)) < ∑ i, x i := by rw [hx.2]; simp
  obtain ⟨i, hi, hp⟩ := exists_lt_of_sum_lt e
  exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)) (sum_pos' (fun k _ => mul_nonneg (hx.1 k) (h k j).le)
    ⟨i, hi, mul_pos hp (h i j)⟩)

private lemma rc (h : ∀ i j, 0 < M i j) {x : Fin m → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin m)) (i : Fin m) :
    ContinuousAt (fun y => row M y i) x := by
  unfold ContinuousAt row
  refine tendsto_finsetSum (f := fun j (y : Fin m → ℝ) => y i * M i j * col M y j)
    (a := fun j => x i * M i j * col M x j) univ fun j _ => ?_
  have cd : Continuous (fun y : Fin m → ℝ => (n : ℝ) * ∑ l, y l * M l j) := by
    fun_prop
  have cm : Continuous (fun y : Fin m → ℝ => y i * M i j) := by fun_prop
  exact cm.continuousAt.tendsto.mul (tendsto_const_nhds.div cd.continuousAt.tendsto
    (den h hx j).ne')

omit [NeZero n] in
private lemma bound {x : Fin m → ℝ} (hm : IsMaxOn (score M) (stdSimplex ℝ (Fin m)) x)
    (y : Fin m → ℝ) (hy : ∀ i, 0 < y i) : score M y ≤ score M x := by
  let a := (∑ i, y i)⁻¹
  have ha : 0 < a := inv_pos.mpr (sum_pos (fun i _ => hy i) univ_nonempty)
  let z := fun i => a * y i
  have hz : z ∈ stdSimplex ℝ (Fin m) := by
    refine ⟨fun i => (mul_pos ha (hy i)).le, ?_⟩
    simp only [z, ← mul_sum]
    exact inv_mul_cancel₀ (sum_pos (fun i _ => hy i) univ_nonempty).ne'
  have eq : row M z = row M y := by
    funext i
    unfold row col
    apply sum_congr rfl
    intro j _
    simp only [z, mul_assoc, ← mul_sum]
    rw [← mul_assoc (n : ℝ), mul_comm (n : ℝ) a, mul_assoc a (n : ℝ)]
    simp only [one_div, mul_inv]
    field_simp
  have es : score M z = score M y := by unfold score; rw [eq]
  rw [← es]
  exact hm hz

theorem OMA.solution : type_of% @OMA.S_mo_57962_c2.main := by
  intro m n instm instn M h
  have pm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have pn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let u := fun _ : Fin m => 1 / (m : ℝ)
  have hu : u ∈ stdSimplex ℝ (Fin m) := by
    refine ⟨fun i => (one_div_pos.mpr pm).le, ?_⟩
    simp [u, pm.ne']
  constructor
  · have c : ContinuousOn (score M) (stdSimplex ℝ (Fin m)) := by
      have cc := ContinuousOn.finset_inf' (s := univ) (f := fun i y => row M y i)
        univ_nonempty (t := stdSimplex ℝ (Fin m))
        (fun i _ x hx => (rc h hx i).continuousWithinAt)
      have eq : score M = univ.inf' univ_nonempty (fun i y => row M y i) := by
        funext y
        rw [Finset.inf'_apply]
        rfl
      rw [eq]
      exact cc
    obtain ⟨x,hx,hm⟩ := (isCompact_stdSimplex ℝ (Fin m)).exists_isMaxOn ⟨u,hu⟩ c
    exact ⟨x,hm,hx⟩
  intro x hx hm
  have sp : 0 < score M x := by
    apply lt_of_lt_of_le _ (show score M u ≤ score M x from hm hu)
    apply (lt_inf'_iff _).mpr
    intro i _
    exact sum_pos (fun j _ => mul_pos (mul_pos (one_div_pos.mpr pm) (h i j))
      (one_div_pos.mpr (den h hu j))) univ_nonempty
  have low (i) : score M x ≤ row M x i := inf'_le _ (mem_univ i)
  have px (i) : 0 < x i := by
    by_contra! hi
    have e := le_antisymm hi (hx.1 i)
    have := sp.trans_le (low i)
    simp [row,e] at this
  have same (k) : row M x k = score M x := by
    refine le_antisymm ?_ (low k)
    by_contra! hk
    let y := fun (t : ℝ) (i : Fin m) => if i = k then t else x i
    have ey : y (x k) = x := by funext i; by_cases hi : i = k <;> simp [y, hi]
    have cy : Continuous y := by
      apply continuous_pi
      intro i
      by_cases hi : i = k <;> simp [y, hi] <;> fun_prop
    have cr : ContinuousAt (fun t => row M (y t) k) (x k) :=
      ContinuousAt.comp (f := y) (g := fun w => row M w k)
        (by rw [ey]; exact rc h hx k) cy.continuousAt
    have ev : ∀ᶠ t in 𝓝[<] (x k), score M x < row M (y t) k :=
      (cr.eventually (lt_mem_nhds (show score M x < row M (y (x k)) k by rwa [ey]))).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨t, ht, pt, lt⟩ := (ev.and ((eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds (px k))).and (show ∀ᶠ t in 𝓝[<] (x k), t < x k from self_mem_nhdsWithin))).exists
    have py (i) : 0 < y t i := by unfold y; split <;> [exact pt; exact px i]
    apply (bound hm (y t) py).not_gt
    apply (lt_inf'_iff _).mpr
    intro i _
    by_cases hi : i = k
    · exact hi.symm ▸ ht
    apply lt_of_le_of_lt (low i)
    unfold row
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro j _
    rw [show y t i = x i by simp [y, hi]]
    apply mul_lt_mul_of_pos_left _ (mul_pos (px i) (h i j))
    apply div_lt_div_of_pos_left one_pos (mul_pos pn
      (sum_pos (fun l _ => mul_pos (py l) (h l j)) univ_nonempty))
    apply mul_lt_mul_of_pos_left _ pn
    apply sum_lt_sum
    · intro l _
      apply mul_le_mul_of_nonneg_right _ (h l j).le
      by_cases hl : l = k
      · subst l; simpa [y] using lt.le
      simp [y, hl]
    · exact ⟨k, mem_univ _, mul_lt_mul_of_pos_right (by simpa [y] using lt) (h k j)⟩
  have cols (j) : (∑ i, x i * M i j * col M x j) = 1 / (n : ℝ) := by
    rw [← sum_mul, col]
    have d := (pos_of_mul_pos_right (den h hx j) pn.le).ne'
    field_simp
  have total : (∑ i, row M x i) = 1 := by
    unfold row
    rw [sum_comm]
    simp [cols, pn.ne']
  simp only [same, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  refine ⟨px, fun j => one_div_pos.mpr (den h hx j), fun i => ?_, cols⟩
  rw [same, eq_div_iff pm.ne', mul_comm]
  exact total
