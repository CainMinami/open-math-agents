import OMAStatements.S_mo_435151_c2

open OMA.S_mo_435151_c2

variable {k n : ℕ} {x : Fin n → Fin (k + 1) → ℝ}

private theorem memFeasible (S : Finset (Fin n)) :
    S ∈ feasible x ↔ ∃ v, trial x S v := by
  classical
  simp [feasible]

private theorem upper (u : Fin (k + 1) → ℝ) (hu : unitVector u) :
    (covered x u).card ≤ (feasible x).sup Finset.card := by
  apply Finset.le_sup (f := Finset.card)
  apply (memFeasible _).mpr
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! hz
    simp [unitVector, hz] at hu
  refine ⟨fun l => u l / |u j|, ⟨j, ?_⟩, ?_⟩
  · rcases lt_or_gt_of_ne hj with h | h
    · right
      simp only [abs_of_neg h, div_neg, div_self hj]
    · left
      simp only [abs_of_pos h, div_self hj]
  · intro i hi
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_nonneg (Finset.mem_filter.mp hi).2 (abs_nonneg _)

private theorem recover {S : Finset (Fin n)} {v : Fin (k + 1) → ℝ}
    (hs : S.card = (feasible x).sup Finset.card) (hv : trial x S v) :
    unitVector (unitNormal v) ∧ covered x (unitNormal v) = S := by
  obtain ⟨⟨j, hj⟩, hS⟩ := hv
  have hp : 0 < ∑ l, v l ^ 2 := by
    apply Finset.sum_pos' (fun l _ => sq_nonneg (v l))
    exact ⟨j, Finset.mem_univ _, by rcases hj with h | h <;> simp [h]⟩
  have hu : unitVector (unitNormal v) := by
    unfold unitVector unitNormal
    simp only [div_pow, Real.sq_sqrt hp.le, ← Finset.sum_div, div_self hp.ne']
  refine ⟨hu, Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [unitNormal, div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_nonneg (hS i hi) (Real.sqrt_nonneg _)
  · rw [hs]
    exact upper _ hu

theorem OMA.solution : type_of% @OMA.S_mo_435151_c2.main := by
  intro k n x _hx
  dsimp only
  have hn : (feasible x).Nonempty := by
    refine ⟨∅, (memFeasible _).mpr ⟨fun _ => 1, ⟨0, Or.inl rfl⟩, ?_⟩⟩
    simp
  obtain ⟨S, hS, he⟩ := Finset.exists_mem_eq_sup (feasible x) hn Finset.card
  obtain ⟨v, hv⟩ := (memFeasible _).mp hS
  obtain ⟨hu, hc⟩ := recover he.symm hv
  refine ⟨⟨S, hS, he.symm⟩, ⟨⟨unitNormal v, hu, by rw [hc, he]⟩, ?_⟩, ?_⟩
  · rintro c ⟨u, h, rfl⟩
    exact upper u h
  · intro T ht w hw
    exact recover ht hw
