import OMAStatements.S_mo_202834_c2

open OMA.S_mo_202834_c2

private theorem lap_add {K : Type} [Field K] (N : Kˣ → Finset Kˣ)
    (u v : Kˣ → ℂ) (z : Kˣ) :
    lap N (u + v) z = lap N u z + lap N v z := by
  simp only [lap, Pi.add_apply, add_sub_add_comm, Finset.sum_add_distrib, mul_add]

private theorem lap_smul {K : Type} [Field K] (N : Kˣ → Finset Kˣ)
    (c : ℂ) (u : Kˣ → ℂ) (z : Kˣ) :
    lap N (c • u) z = c * lap N u z := by
  simp only [lap, Pi.smul_apply, smul_eq_mul, ← mul_sub, ← Finset.mul_sum]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_202834_c2.main := by
  intro F K _ _ _ _ _ _ δ _ s _ r σ ω
  rintro ⟨N, U, T, _, _, _, h, he⟩
  have ha (f g : Fˣ → ℂ) : U (f + g) = U f + U g := by
    symm
    apply (h _).2
    constructor
    · intro t
      simp only [Pi.add_apply, (h f).1.1, (h g).1.1]
    · intro z
      rw [lap_add, (h f).1.2 z, (h g).1.2 z, add_zero]
  have hs (c : ℂ) (f : Fˣ → ℂ) : U (c • f) = c • U f := by
    symm
    apply (h _).2
    constructor
    · intro t
      simp only [Pi.smul_apply, (h f).1.1]
    · intro z
      rw [lap_smul, (h f).1.2 z, mul_zero]
  let L : (Fˣ → ℂ) →ₗ[ℂ] (Fˣ → ℂ) :=
    { toFun := fun f t => lap N (U f) (b F K t)
      map_add' := by
        intro f g
        funext t
        rw [ha, lap_add]
        rfl
      map_smul' := by
        intro c f
        funext t
        rw [hs, lap_smul]
        rfl }
  have sur : Function.Surjective L := by
    intro f
    refine ⟨T (σ 1 (fun z => U f z.val)), ?_⟩
    funext t
    have e := (he 1 f t).symm
    rw [map_one ω] at e
    exact e
  have hc : U 1 = 1 := by
    symm
    apply (h _).2
    constructor
    · intro t
      rfl
    · intro z
      simp [lap]
  have hz : L 1 = L 0 := by
    rw [map_zero]
    funext t
    change lap N (U 1) (b F K t) = 0
    simp [hc, lap]
  exact one_ne_zero ((LinearMap.injective_iff_surjective.mpr sur) hz)
