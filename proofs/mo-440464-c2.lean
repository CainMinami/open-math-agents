import OMAStatements.S_mo_440464_c2

section
open OMA.S_mo_440464_c2 Matrix

private lemma axis_unit (j : I3) : ‖axis j‖ = 1 := by
  simp [axis]

private lemma split_unit (x : V) :
    ∃ u : V, ‖u‖ = 1 ∧ x = ‖x‖ • u := by
  by_cases h : x = 0
  · exact ⟨axis 0, axis_unit _, by simp [h]⟩
  exact ⟨_, NormedSpace.norm_normalize h, (NormedSpace.norm_smul_normalize x).symm⟩

private lemma ray_iff (A : M) (x y : V) : ray (globe A) x y ↔ act A x = y := by
  constructor
  · rintro ⟨u,v,⟨_,hv⟩,r,_,rfl,rfl⟩
    rw [map_smul, ← hv]
  · rintro rfl
    obtain ⟨u,hu,e⟩ := split_unit x
    exact ⟨u,_,⟨hu,rfl⟩,‖x‖,norm_nonneg _,e, by rw [← map_smul (act A), ← e]⟩

private lemma pair_iff (A : M) (z w : C) :
    paired (globe A) z w ↔ complexify A *ᵥ z = w := by
  simp [paired, ray_iff, funext_iff, Complex.ext_iff, forall_and, act, toLpLin_apply, reV, imV, complexify, mulVec, dotProduct]

private lemma stretch (A : M) : gains A = lengths (globe A) := by
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,act A _,⟨NormedSpace.norm_normalize hx,rfl⟩,by simp [norm_smul, div_eq_inv_mul]⟩
  · rintro ⟨u,v,⟨hu : ‖u‖ = 1,hv : v = act A u⟩,rfl⟩
    exact ⟨u, ne_zero_of_norm_ne_zero (by simp [hu]), by simp [hu, hv]⟩

private lemma extremes (A : M) :
    ∃ lo hi : ℝ, IsLeast (lengths (globe A)) lo ∧
      IsGreatest (lengths (globe A)) hi ∧
      condition A = if lo = 0 then ⊤ else ENNReal.ofReal (hi / lo) := by
  have hc : IsCompact (lengths (globe A)) := by
    convert (isCompact_sphere (0 : V) 1).image (act A).continuous_of_finiteDimensional.norm
    ext
    simp [lengths, globe]
  have ne : (lengths (globe A)).Nonempty := ⟨_,axis 0,act A _,⟨axis_unit _,rfl⟩,rfl⟩
  obtain ⟨lo,hl⟩ := hc.exists_isLeast ne
  obtain ⟨hi,hg⟩ := hc.exists_isGreatest ne
  refine ⟨lo,hi,hl,hg,?_⟩
  have hz : 0 ∈ lengths (globe A) ↔ lo = 0 :=
    ⟨fun h => le_antisymm (hl.2 h) (by obtain ⟨_,_,_,rfl⟩ := hl.1; positivity), fun h => h ▸ hl.1⟩
  simp only [condition, stretch, hz, hl.csInf_eq, hg.csSup_eq]

private lemma jordan_read (A : M) (d : I3 → ℂ) (b c : Bool) :
    chains (globe A) d b c ↔
      ∃ P : CM, P.det ≠ 0 ∧ complexify A * P = P * jordan d b c := by
  simp only [chains, pair_iff]
  refine exists_congr fun P => and_congr_right fun _ => ?_
  have h : ∀ j, (P * jordan d b c).col j = ![d 0 • P.col 0, d 1 • P.col 1 + if b then P.col 0 else 0,
      d 2 • P.col 2 + if c then P.col 1 else 0] j := by
    intro j
    ext i
    fin_cases j <;> simp [jordan, mul_apply, Fin.sum_univ_three, mul_comm, add_comm, ite_apply]
  exact ⟨fun ⟨e,f,g⟩ => ext_col fun j => by rw [h]; fin_cases j <;> assumption,
    fun H => by rw [← H] at h; exact ⟨h 0, h 1, h 2⟩⟩

private lemma proj_read (A : M) (i j : I3) (t : ℝ) :
    projection (globe A) i j t ↔ A i j = t := by
  simp [projection, globe, act, axis, toLpLin_apply]

theorem OMA.solution : type_of% @OMA.S_mo_440464_c2.main := by
  intro A
  refine ⟨?_,fun t z _ => pair_iff A z _, fun d b c _ _ => jordan_read A d b c,
    extremes A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t hx
    constructor
    · rintro ⟨u,hu,e⟩
      rw [e, map_smul, ← hu.2, smul_comm]
    · intro h
      refine ⟨_, ⟨NormedSpace.norm_normalize hx, ?_⟩, (NormedSpace.norm_smul_normalize x).symm⟩
      simp [h, smul_comm t]
  · intro B Q
    constructor
    · intro h x
      obtain ⟨u,hu,e⟩ := split_unit (Q.symm x)
      have f : Q (act A u) = act B (Q u) := ((h u _).mp ⟨hu,rfl⟩).2
      rw [e, map_smul, map_smul, f, ← map_smul, ← map_smul, ← e, Q.apply_symm_apply]
    · intro h x y
      change (‖x‖ = 1 ∧ y = act A x) ↔ (‖Q x‖ = 1 ∧ Q y = act B (Q x))
      simp [h]
  · rw [Set.eq_singleton_iff_unique_mem]
    refine ⟨fun h => ⟨⟨axis 0,act A _,⟨axis_unit _,rfl⟩,(h _).trans (axis_unit _)⟩,?_⟩,fun h x => ?_⟩
    · rintro _ ⟨u,v,⟨hu,hv : v = act A u⟩,rfl⟩
      rw [hv, h]; exact hu
    · obtain ⟨u,hu,e⟩ := split_unit x
      simpa [norm_smul, h.2 _ ⟨u,act A _,⟨hu,rfl⟩,rfl⟩] using congr(‖act A $e‖)
  all_goals simp only [IsDiag, Pairwise, BlockTriangular, IsSymm.ext_iff, id_eq, proj_read, transpose_apply]
  · exact forall_comm
  · exact ⟨fun h i j t => by rw [h], fun h i j => (h i j _).mp rfl⟩
end
