import OMAStatements.S_mo_241877_c2
open OMA.S_mo_241877_c2

private def base : DGA ℚ ℚ where
  part i := if i = 0 then ⊤ else ⊥
  span := top_unique (by simpa using (le_iSup (fun i : ℤ => if i = 0 then (⊤ : Submodule ℚ ℚ) else ⊥) 0))
  split := by
    intro i
    by_cases h : i = 0
    · subst i
      refine ⟨LinearMap.id, fun _ _ => rfl, ?_⟩
      intro j hj x hx
      simpa [hj] using hx
    · exact ⟨0, by simp [h], by simp⟩
  d := 0
  lower := by simp
  square := by simp
  unit_mem := by simp
  mul_mem := by
    intro i j
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0 <;> simp [hj]
    · simp [hi]
  rule := by simp

private abbrev Plane := ℚ × ℚ
private def piece (i : ℤ) : Submodule ℚ Plane :=
  if i = 0 then LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)
  else if i = 1 then LinearMap.ker (LinearMap.fst ℚ ℚ ℚ) else ⊥

private noncomputable def symmetry (n : ℕ) : FreeSym ℚ n (piece n) where
  act := 1
  free := by
    let b := Module.Free.chooseBasis ℚ (piece n)
    refine ⟨_, b, fun _ i => ⟨i, rfl⟩, ?_⟩
    intro g i _
    by_cases h : n ≤ 1
    · apply Equiv.ext
      intro j
      apply Fin.ext
      have := (g j).isLt
      omega
    · have hz : piece n = ⊥ := by
        unfold piece
        split_ifs <;> first | rfl | omega
      apply False.elim
      apply b.ne_zero i
      apply Subtype.ext
      have hi := (b i).property
      exact (show piece n ≤ ⊥ from hz.le) hi

private noncomputable def disk : DG base Plane where
  part := piece
  span := by
    apply top_unique
    rintro ⟨a,b⟩ _
    have h₀ : (a,0) ∈ ⨆ i, piece i :=
      (le_iSup piece 0) (by simp [piece] : (a,0) ∈ piece 0)
    have h₁ : (0,b) ∈ ⨆ i, piece i :=
      (le_iSup piece 1) (by simp [piece] : (0,b) ∈ piece 1)
    simpa using Submodule.add_mem (⨆ i, piece i) h₀ h₁
  split := by
    intro i
    by_cases hi : i = 0
    · subst i
      refine ⟨(LinearMap.fst ℚ ℚ ℚ).prod 0, ?_, ?_⟩
      · rintro ⟨a,b⟩ h
        simp [piece] at h
        simp [h]
      · rintro j hj ⟨a,b⟩ h
        by_cases hj' : j = 1 <;> simp [piece,hj,hj'] at h <;> simp [h, Prod.ext_iff] <;> aesop
    by_cases hi' : i = 1
    · subst i
      refine ⟨(0 : Plane →ₗ[ℚ] ℚ).prod (LinearMap.snd ℚ ℚ ℚ), ?_, ?_⟩
      · rintro ⟨a,b⟩ h
        simp [piece] at h
        simp [h]
      · rintro j hj ⟨a,b⟩ h
        by_cases hj' : j = 0 <;> simp [piece,hj,hj'] at h <;> simp [h, Prod.ext_iff] <;> aesop
    exact ⟨0, by simp [piece, hi, hi'], by simp⟩
  d := (LinearMap.snd ℚ ℚ ℚ).prod 0
  lower := by
    intro i
    by_cases hi : i = 0
    · subst i
      rintro ⟨a,b⟩ h
      simp [piece] at h
      simp [h]
      exact (piece (-1)).zero_mem
    by_cases hi' : i = 1
    · subst i
      simp [piece]
    · simp [show piece i = ⊥ by simp [piece,hi,hi']]
      exact (piece (i - 1)).zero_mem
  square := by simp [Prod.ext_iff]
  positive := by
    intro i h
    simp [piece, show i ≠ 0 by omega, show i ≠ 1 by omega]
  sym := symmetry
  action := by
    intro i j a ha x hx
    by_cases hi : i = 0
    · subst i
      rw [zero_add]
      exact Submodule.smul_mem _ a hx
    · simp [base,hi] at ha
      simp [ha]
  rule := by
    intro i a ha x
    by_cases hi : i = 0
    · subst i
      simp [base, OMA.S_mo_241877_c2.sign]
    · simp [base,hi] at ha
      simp [ha]

private theorem obstruction {k A V W : Type} [CommRing k] [Nontrivial k]
    [Ring A] [Algebra k A] {R : DGA k A}
    [AddCommGroup V] [Module k V] [Module A V]
    [AddCommGroup W] [Module k W] [Module A W]
    {M : DG R V} {N : DG R W} (e : Extension M N) (hp : PointHomology N)
    (bound : ∀ x ∈ M.part 0, ∃ z ∈ M.part 1, M.d z = x) : False := by
  obtain ⟨⟨ε, onto, exact₀⟩, _⟩ := hp
  obtain ⟨y, hy, he⟩ := onto 1
  obtain ⟨x, hx, hf⟩ := e.ontoZero y hy
  obtain ⟨z, h₁, hd⟩ := bound x hx
  have hz := (exact₀ y hy).mpr
    ⟨e.f z, e.graded 1 z h₁, by rw [e.chain, hd, hf]⟩
  exact one_ne_zero (he.symm.trans hz)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_241877_c2.main) := by
  intro h
  obtain ⟨W, aw, kw, rw', _, N, ⟨e⟩, hp⟩ := h ℚ ℚ base Plane disk
  refine @obstruction ℚ ℚ Plane W _ _ _ _ base _ _ _ aw kw rw' disk N e hp ?_
  rintro ⟨a,b⟩ hab
  simp [disk, piece] at hab
  subst b
  exact ⟨(0,a), by simp [disk,piece], rfl⟩
