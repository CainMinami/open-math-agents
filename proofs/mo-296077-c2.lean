import OMAStatements.S_mo_296077_c2

theorem OMA.solution : type_of% @OMA.S_mo_296077_c2.main := by
  intro R M _ _ _ _ _ I krull N
  let D := (⨅ j : ℕ, I ^ (j + 1) • ⊤ : Submodule R M)
  obtain ⟨r, hr, fixD⟩ :=
    Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I D
      (IsNoetherian.noetherian D) krull.ge
  let A := I.stableFiltration (⊤ : Submodule R M)
  let F := A ⊓ I.trivialFiltration N
  let f := D.mkQ
  let B := I.stableFiltration (⊤ : Submodule R (M ⧸ D))
  have commute (P : Submodule R M) : (I • P).map f = I • P.map f := by
    apply le_antisymm
    · apply Submodule.map_le_iff_le_comap.mpr
      apply Submodule.smul_le.mpr
      intro a ha x hx
      change f (a • x) ∈ I • P.map f
      rw [map_smul]
      exact Submodule.smul_mem_smul ha (show f x ∈ P.map f from ⟨x, hx, rfl⟩)
    · apply Submodule.smul_le.mpr
      rintro a ha _ ⟨x, hx, rfl⟩
      exact ⟨a • x, Submodule.smul_mem_smul ha hx, map_smul f a x⟩
  let G : I.Filtration (M ⧸ D) :=
    { N := fun i => (F.N i).map f
      mono := fun i => Submodule.map_mono (F.mono i)
      smul_le := fun i => (commute _).ge.trans (Submodule.map_mono (F.smul_le i)) }
  have hGA : G ≤ B := by
    intro i
    refine (Submodule.map_mono (show F.N i ≤ A.N i from inf_le_left)).trans ?_
    induction i with
    | zero => simp [B]
    | succ i ih =>
      have e : A.N (i+1) = I • A.N i := by simp [A, pow_succ', mul_smul]
      rw [e, commute]
      exact (smul_mono_right _ ih).trans (B.smul_le i)
  -- Finite generation inside the ambient Rees module.
  have stable : G.Stable := by
    have hA : B.Stable := I.stableFiltration_stable ⊤
    rw [← Ideal.Filtration.submodule_fg_iff_stable] at hA ⊢
    any_goals intro i; exact IsNoetherian.noetherian _
    have h := isNoetherian_of_fg_of_noetherian _ hA
    rw [isNoetherian_submodule] at h
    exact h _ (OrderHomClass.mono (Ideal.Filtration.submoduleInfHom (M ⧸ D) I) hGA)
  obtain ⟨b, hb⟩ := stable
  have step (n : ℕ) (hn : b ≤ n) : I • F.N n = F.N (n + 1) := by
    refine (F.smul_le n).antisymm ?_
    intro x hx
    have hx' : f x ∈ I • G.N n := by
      rw [hb n hn]
      exact ⟨x, hx, rfl⟩
    change f x ∈ I • (F.N n).map f at hx'
    rw [← commute] at hx'
    obtain ⟨y, hy, eq⟩ := hx'
    have hd : x - y ∈ D := by
      apply (Submodule.Quotient.mk_eq_zero D).mp
      change f (x - y) = 0
      rw [map_sub, eq, sub_self]
    have hz := (F.N n).sub_mem (F.mono n hx) (F.mono n (F.smul_le n hy))
    have hu := (I • F.N n).add_mem (Submodule.smul_mem_smul hr hz) hy
    rwa [fixD _ hd, sub_add_cancel] at hu
  refine ⟨b + 1, by omega, ?_⟩
  intro n hn
  change F.N n = I ^ (n - (b + 1)) • F.N (b + 1)
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [← step n (by omega), ih, Nat.succ_sub hn, pow_succ', mul_smul]
