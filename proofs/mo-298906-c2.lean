import OMAStatements.S_mo_298906_c2

open NumberField OMA.S_mo_298906_c2

private theorem count_image {α β : Type} [DecidableEq β] (f : α → β)
    (same : α → α → Bool) (h : ∀ a b, same a b = true ↔ f a = f b)
    (xs : List α) : countDistinct same xs = (xs.map f).toFinset.card := by
  induction xs with
  | nil => simp [countDistinct]
  | cons a xs ih =>
    have e : xs.any (same a) = true ↔ f a ∈ (xs.map f).toFinset := by
      simp only [List.any_eq_true, h, List.mem_toFinset, List.mem_map]
      exact exists_congr fun b => and_congr_right fun _ => eq_comm
    rw [countDistinct, ih, List.map_cons, List.toFinset_cons, if_congr e rfl rfl]
    by_cases ha : f a ∈ (xs.map f).toFinset
    · rw [if_pos ha, Nat.add_zero, Finset.insert_eq_of_mem ha]
    · rw [if_neg ha, Finset.card_insert_of_notMem ha]

theorem OMA.solution : type_of% @OMA.S_mo_298906_c2.main := by
  classical
  intro K _ _
  constructor
  · have hf : {I : Candidate K | Ideal.absNorm (I : Ideal (𝓞 K)) ≤
        normLimit K}.Finite :=
      Ideal.finite_setOf_absNorm_le₀ (S := 𝓞 K) (normLimit K)
    refine ⟨hf.toFinset.toList, fun I => ?_⟩
    rw [Finset.mem_toList, Set.Finite.mem_toFinset]
    rfl
  intro xs hx same hs
  let f : Candidate K → ClassGroup (𝓞 K) := ClassGroup.mk0
  have he : ∀ I J, same I J = true ↔ f I = f J := by
    intro I J
    rw [hs, show f I = f J ↔ _ from ClassGroup.mk0_eq_mk0_iff]
    simp only [exists_prop]
  have hall : (xs.map f).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro C
    obtain ⟨I, hI, hB⟩ := NumberField.exists_ideal_in_class_of_norm_le C
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨I, (hx I).mpr (Nat.le_floor hB), hI⟩)
  rw [count_image f same he, hall, Finset.card_univ]
  rfl
