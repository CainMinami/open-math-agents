import OMAStatements.S_mo_404602_c2

open OMA.S_mo_404602_c2

variable {n : ℕ}

private theorem sylvester (k : ℕ) :
    ∃ X : Fin (2 ^ k) → Fin (2 ^ k) → ℝ, hadamard X := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine ⟨fun _ _ => 1, fun _ _ => Or.inl rfl, ?_⟩
    intro i l h
    exact (h (Subsingleton.elim i l)).elim
  | succ k ih =>
    obtain ⟨X, hs, ho⟩ := ih
    rw [pow_succ, mul_two]
    let I := Fin (2 ^ k)
    let e : Fin (2 ^ k + 2 ^ k) ≃ I ⊕ I := finSumFinEquiv.symm
    let B : I ⊕ I → I ⊕ I → ℝ :=
      Sum.elim (fun i => Sum.elim (X i) (X i))
        (fun i => Sum.elim (X i) (fun j => -X i j))
    refine ⟨fun i j => B (e i) (e j), ?_, ?_⟩
    · intro i j
      change B (e i) (e j) = 1 ∨ B (e i) (e j) = -1
      cases e i with
      | inl a => cases e j <;> exact hs a _
      | inr a =>
        cases e j with
        | inl b => exact hs a b
        | inr b =>
          change -X a b = 1 ∨ -X a b = -1
          rcases hs a b with h | h <;> simp [h]
    · intro i l h
      have hn := e.injective.ne h
      change ∑ j, B (e i) (e j) * B (e l) (e j) = 0
      rw [e.sum_comp (fun j => B (e i) j * B (e l) j), Fintype.sum_sum_type]
      revert hn
      cases e i <;> cases e l <;> simp only [B, Sum.elim_inl, Sum.elim_inr,
        neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib, add_neg_cancel] <;>
        intro hne
      · rw [ho _ _ (fun he => hne (congrArg Sum.inl he)), add_zero]
      · trivial
      · trivial
      · rw [ho _ _ (fun he => hne (congrArg Sum.inr he)), add_zero]

private theorem sign_mem (r : Fin n → ℝ) (h : ∀ j, r j = 1 ∨ r j = -1) :
    r ∈ signs n := by
  refine Finset.mem_image.mpr ⟨fun j => decide (r j = 1), Finset.mem_univ _, ?_⟩
  funext j
  rcases h j with hj | hj <;> norm_num [hj]

private theorem candidate [NeZero n] (w : Fin n → ℝ)
    {X : Fin n → Fin n → ℝ} (hx : hadamard X) : value w X ∈ thresholds w := by
  classical
  have inj : Function.Injective X := by
    intro i l he
    by_contra hn
    have hz := hx.2 i l hn
    rw [he] at hz
    have sq : ∀ j, X l j * X l j = 1 := by
      intro j
      rcases hx.1 l j with hj | hj <;> simp [hj]
    simp [sq, NeZero.ne n] at hz
  have sub : Finset.univ.image X ⊆ signs n := by
    intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact sign_mem _ (hx.1 i)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => score w (X i))
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨X i, sign_mem _ (hx.1 i), hi.symm⟩, Finset.univ.image X,
    Finset.mem_powerset.mpr sub, ?_, ?_, ?_⟩
  · intro r hr
    refine Finset.mem_filter.mpr ⟨sub hr, ?_⟩
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.inf'_le (fun j => score w (X j)) hl
  · simp [Finset.card_image_of_injective _ inj]
  · intro r hr s hs hn
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hs
    exact hx.2 a b (fun h => hn (congrArg X h))

theorem OMA.solution : type_of% @OMA.S_mo_404602_c2.main := by
  classical
  intro k w
  obtain ⟨A, ha⟩ := sylvester k
  have h : (thresholds w).Nonempty := ⟨_, candidate w ha⟩
  refine ⟨h, ?_, ?_⟩
  · obtain ⟨C, _, hc⟩ := (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
    exact ⟨C, hc⟩
  intro C hc
  let e : Fin (2 ^ k) ≃ ↥C := (Fintype.equivFinOfCardEq
    (by rw [Fintype.card_coe, hc.2.1])).symm
  let X := fun i => (e i).val
  have row (i) := Finset.mem_filter.mp (hc.1 (e i).property)
  have hx : hadamard X := by
    constructor
    · intro i j
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (row i).1
      change (e i).val j = 1 ∨ (e i).val j = -1
      rw [← hb]
      cases hbj : b j <;> simp [hbj]
    · intro i l hn
      exact hc.2.2 _ (e i).property _ (e l).property
        (fun he => hn (e.injective (Subtype.ext he)))
  have hv : value w X = (thresholds w).max' h :=
    le_antisymm (Finset.le_max' _ _ (candidate w hx))
      (Finset.le_inf' _ _ (fun i _ => (row i).2))
  refine ⟨X, ?_, hx, hv, ?_⟩
  · ext r
    constructor
    · intro hr
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      exact (e i).property
    · intro hr
      exact Finset.mem_image.mpr ⟨e.symm ⟨r, hr⟩, Finset.mem_univ _,
        congrArg Subtype.val (e.apply_symm_apply ⟨r, hr⟩)⟩
  · intro Y hy
    rw [hv]
    exact Finset.le_max' _ _ (candidate w hy)
