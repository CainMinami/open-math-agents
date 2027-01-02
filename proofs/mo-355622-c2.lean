import OMAStatements.S_mo_355622_c2
open Module LinearMap OMA.S_mo_355622_c2

private lemma project {l m : ℕ} (S : Submodule ℝ (V l)) (hm : m ≤ l)
    (hs : finrank ℝ S ≤ l - m) :
    ∃ f : V l →ₗ[ℝ] V m, Function.Surjective f ∧ S ≤ ker f := by
  let q := finrank ℝ (V l ⧸ S)
  have h : m ≤ q := by
    have e := S.finrank_quotient_add_finrank
    rw [finrank_pi, Fintype.card_fin] at e
    unfold q
    omega
  let b := (Module.finBasis ℝ (V l ⧸ S)).equivFun
  let p : V q →ₗ[ℝ] V m := LinearMap.pi fun i => LinearMap.proj (Fin.castLE h i)
  have hp : Function.Surjective p := by
    intro y
    refine ⟨Function.extend (Fin.castLE h) y 0, ?_⟩
    funext i
    exact (Fin.castLE_injective h).extend_apply y 0 i
  refine ⟨p.comp (b.toLinearMap.comp S.mkQ), hp.comp (b.surjective.comp S.mkQ_surjective), ?_⟩
  intro x hx
  have hz : S.mkQ x = 0 := by
    rw [← mem_ker, Submodule.ker_mkQ]
    exact hx
  rw [mem_ker, comp_apply, comp_apply, hz, map_zero, map_zero]

theorem OMA.solution : type_of% @OMA.S_mo_355622_c2.main := by
  intro n l k _ _ hk m hm
  apply Filter.Eventually.of_forall
  intro H _
  let D : Set ℕ := {a | ∃ T : Submodule ℝ (V k), finrank ℝ T = a ∧
    ∀ i, finrank ℝ (T.map (block H i)) ≤ l - m i}
  have hb : BddAbove D := by
    refine ⟨k, ?_⟩
    rintro a ⟨T, rfl, _⟩
    simpa [V] using T.finrank_le
  have hn : D.Nonempty := by
    refine ⟨_, ⊥, rfl, ?_⟩
    intro i
    rw [Submodule.map_bot, finrank_bot]
    exact Nat.zero_le _
  let d := sSup D
  have hd : IsGreatest D d := ⟨Nat.sSup_mem hn hb, fun _ ha => le_csSup hb ha⟩
  refine ⟨d, hd, ?_, ?_⟩
  · let P := fun W : Blocks l m => LinearMap.pi fun i => (W i).comp (block H i)
    have nullity (W : Blocks l m) :
        finrank ℝ (range (P W)) + finrank ℝ (ker (P W)) = k := by
      simpa [V] using (P W).finrank_range_add_finrank_ker
    have bound (W : Blocks l m) (hw : ∀ i, Function.Surjective (W i)) :
        finrank ℝ (ker (P W)) ≤ d := by
      apply hd.2
      refine ⟨ker (P W), rfl, ?_⟩
      intro i
      have sub : (ker (P W)).map (block H i) ≤ ker (W i) := by
        apply Submodule.map_le_iff_le_comap.mpr
        intro x hx
        exact mem_ker.mpr (congrFun (mem_ker.mp hx) i)
      apply (Submodule.finrank_mono sub).trans
      have e := (W i).finrank_range_add_finrank_ker
      rw [range_eq_top.mpr (hw i)] at e
      rw [finrank_top, finrank_pi, Fintype.card_fin, finrank_pi, Fintype.card_fin] at e
      omega
    constructor
    · obtain ⟨T, ht, hT⟩ := hd.1
      choose W hw hsub using fun i => project (T.map (block H i)) (hm i).2 (hT i)
      have incl : T ≤ ker (P W) := by
        intro x hx
        apply mem_ker.mpr
        funext i
        exact mem_ker.mp (hsub i (Submodule.mem_map_of_mem hx))
      refine ⟨W, hw, ?_⟩
      have hlo := Submodule.finrank_mono incl
      have hhi := bound W hw
      have he := nullity W
      change finrank ℝ (range (P W)) = k - d
      omega
    · rintro r ⟨W, hw, rfl⟩
      change k - d ≤ finrank ℝ (range (P W))
      have hhi := bound W hw
      have he := nullity W
      omega
  · intro _ h
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    apply le_trans (b := (k : ℝ))
    · exact_mod_cast Nat.sub_le k d
    · rw [le_div_iff₀ hk', ← pow_two]
      exact h
