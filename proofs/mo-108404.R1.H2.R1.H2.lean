import OMAReductions.R_mo_108404_R1_H2_R1

-- Step mo-108404.R1.H2.R1.H2: hypothesis H2 of reduction mo-108404.R1.H2.R1
-- Credit: @granaria
-- Faithful simple module V over finite-dimensional k-algebra H embeds H into V^d,
-- and every H-submodule of V^n has k-dimension divisible by finrank k V.

private lemma finrank_dvd_submodule_pi
    {k H V : Type} [Field k] [Ring H] [Algebra k H]
    [AddCommGroup V] [Module H V] [Module k V] [IsScalarTower k H V]
    [Module.Finite k V] (hsimple : IsSimpleModule H V) :
    ∀ (n : ℕ) (N : Submodule H (Fin n → V)),
      Module.finrank k V ∣ Module.finrank k (N.restrictScalars k) := by
  intro n
  induction n with
  | zero =>
    intro N
    have : Subsingleton (N.restrictScalars k) := by
      refine ⟨fun a b => ?_⟩
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
    have hzero : Module.finrank k (N.restrictScalars k) = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [hzero]
    exact dvd_zero _
  | succ n ih =>
    intro N
    let πH : (Fin (n + 1) → V) →ₗ[H] (Fin n → V) :=
      { toFun := fun f i => f i.succ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let πk : (N.restrictScalars k) →ₗ[k] (Fin n → V) :=
      { toFun := fun x i => x.1 i.succ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrange_eq : LinearMap.range πk = (N.map πH).restrictScalars k := by
      ext y
      simp [πk, πH]
    have hrange_dvd : Module.finrank k V ∣ Module.finrank k (LinearMap.range πk) := by
      rw [hrange_eq]
      exact ih (N.map πH)
    let ιH : (Fin (n + 1) → V) →ₗ[H] V :=
      { toFun := fun f => f 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let K : Submodule H V := (N ⊓ LinearMap.ker πH).map ιH
    let f : LinearMap.ker πk →ₗ[k] K.restrictScalars k :=
      { toFun := fun x =>
          ⟨x.1.1 0, ⟨x.1.1, ⟨x.1.2, x.2⟩, rfl⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hf_bij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        have h0 : x.1.1 0 = y.1.1 0 := congrArg Subtype.val hxy
        have hx : ∀ i : Fin n, x.1.1 i.succ = 0 := fun i => congrFun x.2 i
        have hy : ∀ i : Fin n, y.1.1 i.succ = 0 := fun i => congrFun y.2 i
        apply Subtype.ext
        apply Subtype.ext
        funext j
        refine Fin.cases h0 (fun i => ?_) j
        rw [hx i, hy i]
      · rintro ⟨v, y, ⟨hyN, hyker⟩, rfl⟩
        exact ⟨⟨⟨y, hyN⟩, hyker⟩, rfl⟩
    let e : LinearMap.ker πk ≃ₗ[k] K.restrictScalars k :=
      LinearEquiv.ofBijective f hf_bij
    have hker_dvd : Module.finrank k V ∣ Module.finrank k (LinearMap.ker πk) := by
      rw [e.finrank_eq]
      rcases eq_bot_or_eq_top K with hbot | htop
      · have hbot' : K.restrictScalars k = ⊥ := by
          ext v
          simp [hbot]
        rw [hbot', finrank_bot]
        exact dvd_zero _
      · have htop' : K.restrictScalars k = ⊤ := by
          ext v
          simp [htop]
        rw [htop', finrank_top]
    have hrn := LinearMap.finrank_range_add_finrank_ker πk
    rw [← hrn]
    exact dvd_add hrange_dvd hker_dvd

theorem OMA.solution : OMA.R_mo_108404_R1_H2_R1.H2 := by
  intro k _ _ _ H _ _ _ _ V _ _ _ _ _ hsimple hfaith
  have hne : (⊥ : Submodule H V) ≠ ⊤ := bot_ne_top
  obtain ⟨v₀, hv₀⟩ : ∃ v : V, v ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext x
    simp [h x]
  have hspan : Submodule.span H ({v₀} : Set V) = ⊤ := by
    rcases eq_bot_or_eq_top (Submodule.span H ({v₀} : Set V)) with hbot | htop
    · exfalso
      have hvmem : v₀ ∈ (⊥ : Submodule H V) := by
        rw [← hbot]
        exact Submodule.subset_span (Set.mem_singleton v₀)
      exact hv₀ (by simpa using hvmem)
    · exact htop
  let ev : H →ₗ[k] V :=
    { toFun := fun h => h • v₀
      map_add' := fun a b => add_smul a b v₀
      map_smul' := fun c h => by
        simp only [RingHom.id_apply, smul_assoc] }
  have hev_surj : Function.Surjective ev := by
    intro v
    have hvmem : v ∈ Submodule.span H ({v₀} : Set V) := by
      rw [hspan]
      trivial
    obtain ⟨h, hh⟩ := Submodule.mem_span_singleton.mp hvmem
    exact ⟨h, hh⟩
  have : Module.Finite k V := Module.Finite.of_surjective ev hev_surj
  let b := Module.finBasis k V
  let ψH : H →ₗ[H] (Fin (Module.finrank k V) → V) :=
    { toFun := fun h i => h • b i
      map_add' := fun a c => by funext i; exact add_smul a c (b i)
      map_smul' := fun a h => by funext i; exact mul_smul a h (b i) }
  let ψk : H →ₗ[k] (Fin (Module.finrank k V) → V) :=
    { toFun := fun h i => h • b i
      map_add' := fun a c => by funext i; exact add_smul a c (b i)
      map_smul' := fun c h => by funext i; simp only [RingHom.id_apply, smul_assoc, Pi.smul_apply] }
  have hψ_inj : Function.Injective ψk := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    apply eq_of_smul_eq_smul (α := V)
    intro v
    rw [zero_smul]
    rw [← b.sum_repr v, Finset.smul_sum]
    apply Finset.sum_eq_zero
    intro i _
    have hi : h • b i = 0 := congrFun hh i
    have hcomm : h • (b.repr v i • b i) = b.repr v i • (h • b i) := by
      rw [← algebraMap_smul H (b.repr v i) (b i), ← mul_smul,
        ← Algebra.commutes (b.repr v i) h, mul_smul, algebraMap_smul]
    rw [hcomm, hi, smul_zero]
  have hrange_eq : LinearMap.range ψk = (LinearMap.range ψH).restrictScalars k := by
    ext y
    simp [ψk, ψH]
  have hfr : Module.finrank k H = Module.finrank k ((LinearMap.range ψH).restrictScalars k) := by
    rw [← hrange_eq]
    exact (LinearEquiv.ofInjective ψk hψ_inj).finrank_eq
  rw [hfr]
  exact finrank_dvd_submodule_pi hsimple (Module.finrank k V) (LinearMap.range ψH)
