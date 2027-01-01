import OMAStatements.S_mo_407696_c2

open OMA.S_mo_407696_c2 Set
open scoped Manifold ContDiff

private theorem pencil_connected (A : Set ℂ) : IsConnected (pencil A) := by
  have hs : StarConvex ℝ (0 : ℂ × ℂ) (pencil A) := by
    intro p hp a b _ _ _
    rw [smul_zero, zero_add]
    simp only [pencil, mem_union, mem_ofPred_eq, mem_iUnion] at hp ⊢
    rcases hp with hx | ⟨c, hc, he⟩
    · left
      change b • p.1 = 0
      rw [hx, smul_zero]
    · refine Or.inr ⟨c, hc, ?_⟩
      change b • p.2 = c * (b • p.1)
      rw [he, mul_smul_comm]
  exact (hs.isPathConnected (Or.inl rfl)).isConnected

private theorem fibers_separated (A : Set ℂ) (h : A.Finite) (ha : A.Nonempty)
    (hz : 0 ∉ A) : ¬ IsPreconnected (fibers A) := by
  intro hc
  obtain ⟨a, ha⟩ := ha
  have hm : (1 : ℂ) * a ∈ A := by simpa using ha
  obtain ⟨p, _, hx, hp⟩ := isPreconnected_closed_iff.mp hc
    {p : ℂ × ℂ | p.1 = 0} {p : ℂ × ℂ | p.1 * p.2 ∈ A}
    (isClosed_eq continuous_fst continuous_const)
    (h.isClosed.preimage (continuous_fst.mul continuous_snd))
    (Subset.refl _) ⟨(0, 0), Or.inl rfl, rfl⟩ ⟨(1, a), Or.inr hm, hm⟩
  change p.1 = 0 at hx
  change p.1 * p.2 ∈ A at hp
  rw [hx, zero_mul] at hp
  exact hz hp

theorem OMA.solution : type_of% @OMA.S_mo_407696_c2.main := by
  intro A h ha hz
  refine ⟨pencil_connected A, fibers_separated A h ha hz, ?_⟩
  have hx (p : linearComplement A h) : p.val.1 ≠ 0 :=
    fun e => p.property (Or.inl e)
  have hy (p : fiberComplement A h) : p.val.1 ≠ 0 :=
    fun e => p.property (Or.inl e)
  let f : linearComplement A h → fiberComplement A h := fun p =>
    ⟨(p.val.1, p.val.2 / p.val.1 / p.val.1), by
      rintro (e | e)
      · exact hx p e
      change p.val.1 * (p.val.2 / p.val.1 / p.val.1) ∈ A at e
      rw [mul_div_cancel₀ _ (hx p)] at e
      exact p.property (Or.inr (mem_iUnion.mpr ⟨_, mem_iUnion.mpr
        ⟨e, (div_mul_cancel₀ _ (hx p)).symm⟩⟩))⟩
  let g : fiberComplement A h → linearComplement A h := fun p =>
    ⟨(p.val.1, p.val.2 * p.val.1 * p.val.1), by
      rintro (e | e)
      · exact hy p e
      obtain ⟨a, he⟩ := mem_iUnion.mp e
      obtain ⟨ha, he⟩ := mem_iUnion.mp he
      change p.val.2 * p.val.1 * p.val.1 = a * p.val.1 at he
      apply p.property
      right
      change p.val.1 * p.val.2 ∈ A
      rwa [mul_comm, mul_right_cancel₀ (hy p) he]⟩
  refine ⟨{ toFun := f, invFun := g, left_inv := ?_, right_inv := ?_,
            contMDiff_toFun := ?_, contMDiff_invFun := ?_ }⟩
  · intro p
    apply Subtype.ext
    exact Prod.ext rfl (by simp [f, g, div_mul_cancel₀ _ (hx p)])
  · intro p
    apply Subtype.ext
    exact Prod.ext rfl (by simp [f, g, mul_div_cancel_right₀ _ (hy p)])
  · apply (ContMDiff.subtypeVal_comp_iff _ f).mp
    intro p
    apply (contMDiffAt_subtype_iff (f := fun z : ℂ × ℂ => (z.1, z.2 / z.1 / z.1))).mpr
    rw [contMDiffAt_iff_contDiffAt]
    have hn := hx p
    simp only [div_eq_mul_inv]
    exact contDiffAt_fst.prodMk ((contDiffAt_snd.mul (contDiffAt_fst.inv hn)).mul
      (contDiffAt_fst.inv hn))
  · apply (ContMDiff.subtypeVal_comp_iff _ g).mp
    intro p
    apply (contMDiffAt_subtype_iff (f := fun z : ℂ × ℂ => (z.1, z.2 * z.1 * z.1))).mpr
    rw [contMDiffAt_iff_contDiffAt]
    fun_prop
