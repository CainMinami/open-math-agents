import OMAStatements.S_mo_181034_c2

theorem OMA.solution : type_of% @OMA.S_mo_181034_c2.main := by
  intro T _ _ p hp ht hm F _ _ _
  have proper (K : Subgroup T) [Finite K] : K ≠ ⊤ := by
    intro h
    subst K
    have : Finite T := Finite.of_surjective (fun x : (⊤ : Subgroup T) => x.val)
      (fun t => ⟨⟨t, trivial⟩, rfl⟩)
    exact not_finite T
  have fin (K : Subgroup T) [Finite K] : Finite (K.prod (⊤ : Subgroup F)) :=
    Finite.of_equiv _ (Subgroup.prodEquiv K (⊤ : Subgroup F)).toEquiv.symm
  have size (K : Subgroup T) :
      Nat.card (K.prod (⊤ : Subgroup F)) = Nat.card K * Nat.card F := by
    rw [Nat.card_congr (Subgroup.prodEquiv K (⊤ : Subgroup F)).toEquiv,
      Nat.card_prod, Nat.card_congr (Subgroup.topEquiv (G := F)).toEquiv]
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, f⟩
    obtain ⟨m, hm', he⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht t)
    obtain ⟨n, hn, hf⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite f)
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨m * n, Nat.mul_pos hm' hn, ?_⟩
    apply Prod.ext
    · change t ^ (m * n) = 1
      rw [pow_mul, he, one_pow]
    · change f ^ (m * n) = 1
      rw [Nat.mul_comm, pow_mul, hf, one_pow]
  · let L := (⊤ : Subgroup T).prod (⊥ : Subgroup F)
    refine ⟨L, ?_, Infinite.of_injective (fun t : T => (⟨(t, 1), trivial, by simp⟩ : L))
      (fun _ _ h => congrArg (fun x : L => x.val.1) h)⟩
    obtain ⟨f, hf⟩ := exists_ne (1 : F)
    intro h
    have hx : ((1 : T), f) ∈ L := h.symm ▸ Subgroup.mem_top _
    exact hf (Subgroup.mem_bot.mp hx.2)
  · intro H hH
    let K := H.map (MonoidHom.fst T F)
    have : Finite K := Set.finite_coe_iff.mpr
      ((Set.toFinite (H : Set (T × F))).image (MonoidHom.fst T F))
    have hk : Nat.card K ≤ p := by
      by_cases h : K = ⊥
      · rw [h, Subgroup.card_bot]
        exact hp.one_le
      exact (hm K h (proper K)).le
    have sub : H ≤ K.prod (⊤ : Subgroup F) :=
      fun x hx => ⟨⟨x, hx, rfl⟩, trivial⟩
    have := fin K
    calc
      _ ≤ Nat.card (K.prod (⊤ : Subgroup F)) := Subgroup.card_le_of_le sub
      _ = _ := size K
      _ ≤ _ := Nat.mul_le_mul_right _ hk
  · obtain ⟨t, ht1⟩ := exists_ne (1 : T)
    let K := Subgroup.zpowers t
    have : Finite K := (ht t).finite_zpowers
    have hk : K ≠ ⊥ := by
      intro h
      have hx : t ∈ K := Subgroup.mem_zpowers t
      rw [h] at hx
      exact ht1 (Subgroup.mem_bot.mp hx)
    refine ⟨K.prod (⊤ : Subgroup F), fin K, ?_⟩
    rw [size, hm K hk (proper K)]
