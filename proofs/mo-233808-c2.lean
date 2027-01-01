import OMAStatements.S_mo_233808_c2

open OMA.S_mo_233808_c2 Set Filter

private theorem dim_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S Z : Set E} {d : ℕ} {x : E} (p : Piece S d) (sub : S ⊆ Z)
    (hx : x ∈ S) (iso : IsolatedIn Z x) : d = 0 := by
  obtain ⟨V,g,π,ho,_,ha,hl,rfl⟩ := p
  obtain ⟨a,haV,rfl⟩ := hx
  by_contra hd
  let : NeZero d := ⟨hd⟩
  apply not_isOpen_singleton a
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro b (rfl : b = a)
  have hn := (ha b haV).continuousAt.preimage_mem_nhds
    (isClosed_closure.isOpen_compl.mem_nhds (show g b ∈ (closure (Z \ {g b}))ᶜ from iso.2))
  refine mem_of_superset (inter_mem (ho.mem_nhds haV) hn) ?_
  intro c hc
  apply hl.injOn hc.1 haV
  by_contra he
  exact hc.2 (subset_closure ⟨sub ⟨c,hc.1,rfl⟩, he⟩)

theorem OMA.solution : type_of% @OMA.S_mo_233808_c2.main := by
  constructor
  · intro E _ _ _ U _ f _ I _ s i x hx
    have sub (j : I) : s.layer j ⊆ zeros f U :=
      (subset_iUnion s.layer j).trans (le_of_eq s.cover)
    constructor
    · intro h
      refine ⟨dim_zero (s.graph i) (sub i) hx h, ?_⟩
      intro j hj inc
      apply h.2
      apply closure_mono _ (inc hx)
      intro y hy
      refine ⟨sub j hy, ?_⟩
      rintro (rfl : y = x)
      exact disjoint_left.mp (s.separate (ne_of_lt hj ∘ congrArg s.dim)) hx hy
    · rintro ⟨hd,h⟩
      refine ⟨sub i hx, ?_⟩
      rw [← s.cover, iUnion_sdiff, closure_iUnion_of_finite]
      intro hc
      obtain ⟨j,hj⟩ := mem_iUnion.mp hc
      by_cases he : i = j
      · subst j
        have p := s.graph i
        rw [hd] at p
        obtain ⟨V,g,π,_,_,_,_,hg⟩ := p
        rw [← hg] at hx hj
        obtain ⟨a,_,rfl⟩ := hx
        have hem : g '' V \ {g a} = ∅ := by
          apply eq_empty_of_forall_notMem
          rintro _ ⟨⟨b,_,rfl⟩,hn⟩
          exact hn (congrArg g (Subsingleton.elim b a))
        simp [hem] at hj
      · obtain ⟨inc,lt⟩ := s.frontier i j he ⟨x,hx,closure_mono sdiff_subset hj⟩
        exact h j lt inc
  · dsimp only
    have hz : zeros (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) univ = {0} := by
      ext ⟨x,y⟩
      simp [zeros, Prod.ext_iff]
      constructor
      · intro h
        constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
      · rintro ⟨rfl,rfl⟩
        norm_num
    refine ⟨?_, hz, ?_, ?_⟩
    · intro x _
      have h₁ : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1) x := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt x
      have h₂ : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2) x := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt x
      simp only [pow_two]
      exact (h₁.mul h₁).add (h₂.mul h₂)
    · simp [hz, IsolatedIn]
    · rw [hz]
      have hp : Piece ({0} : Set (ℝ × ℝ)) 0 := by
        refine ⟨univ, fun _ => 0, 0, isOpen_univ, isConnected_univ,
          fun _ _ => analyticAt_const, fun a _ => Subsingleton.elim _ _, ?_⟩
        simp
      exact ⟨{ layer := fun _ => {0}
               dim := fun _ => 0
               graph := fun _ => hp
               cover := by simp
               separate := fun i j h => (h (Subsingleton.elim i j)).elim
               frontier := fun i j h => (h (Subsingleton.elim i j)).elim }, rfl⟩
