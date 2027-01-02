import OMAStatements.S_mo_417930_c2

open OMA.S_mo_417930_c2

theorem OMA.solution : type_of% @OMA.S_mo_417930_c2.main := by
  classical
  intro ι M N _ _ _ _ _ P _ _ _ b i x y h
  let r := P.rootSpanMem ℤ
  let c := b.toWeightBasisInt.coord i
  let good := fun a : ι => 0 ≤ c (r a) ∧ y (r a) = x (r a) + (c (r a) : ℝ)
  have simple (a : ι) (ha : a ∈ b.support) : good a := by
    let j : b.support := ⟨a, ha⟩
    have e : r a = b.toWeightBasisInt j := by
      apply Subtype.ext
      simp [r, j]
    have hc : c (r a) = if j = i then 1 else 0 := by
      rw [e]
      simp [c, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
    dsimp only [good]
    rw [hc]
    constructor
    · split <;> norm_num
    · simpa using h j
  unfold twoRho walls
  rw [map_sum, Finset.card_sigma, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hp : b.IsPos a := (Finset.mem_filter.mp ha).2
  have hg : good a := by
    refine hp.induction_on_add (p := good) simple ?_
    intro u v w hw hu hv
    have he : r w = r u + r v := by
      apply Subtype.ext
      exact hw
    obtain ⟨hu₁, hu₂⟩ := hu
    obtain ⟨hv₁, hv₂⟩ := simple v hv
    dsimp only [good]
    rw [he, map_add, map_add, map_add, Int.cast_add, hu₂, hv₂]
    exact ⟨add_nonneg hu₁ hv₁, by ring⟩
  change c (r a) = ((Finset.Ioc ⌊x (r a)⌋ ⌊y (r a)⌋).card : ℤ)
  rw [hg.2, Int.floor_add_intCast, Int.card_Ioc, add_sub_cancel_left,
    Int.toNat_of_nonneg hg.1]
