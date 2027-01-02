import OMAStatements.S_mo_302412_c2

open Set MulAction

theorem OMA.solution : type_of% @OMA.S_mo_302412_c2.main := by
  classical
  intro G _ _ _ _ _ _ H K hH hfaith _ _
  let X := G ⧸ H
  let o : X := ((1 : G) : G ⧸ H)
  let S : Set X := {x | ∀ k ∈ K, k • x = x}
  let L := fun g : G => K.map (MulAut.conj g).toMonoidHom
  have base (a : G) : stabilizer G (a • o) = H.map (MulAut.conj a).toMonoidHom := by
    rw [stabilizer_smul_eq_stabilizer_map_conj, show stabilizer G o = H from stabilizer_quotient H]
  have trans (g : G) (x : X) : g⁻¹ • x ∈ S ↔ L g ≤ stabilizer G x := by
    change K ≤ stabilizer G (g⁻¹ • x) ↔ _
    conv => rhs; rhs; rw [← smul_inv_smul g x, stabilizer_smul_eq_stabilizer_map_conj]
    exact (Subgroup.map_le_map_iff_of_injective
      (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).injective).symm
  constructor
  · rintro ⟨y, hy⟩
    let U := fun g : G => (fun x : X => g⁻¹ • x) ⁻¹' interior S
    have ho (g : G) : IsOpen (U g) := isOpen_interior.preimage (continuous_const_smul _)
    have cover : (univ : Set X) ⊆ ⋃ g, U g := by
      intro x _
      obtain ⟨g, rfl⟩ := exists_smul_eq G y x
      exact mem_iUnion.mpr ⟨g, show g⁻¹ • g • y ∈ interior S by rwa [inv_smul_smul]⟩
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U ho cover
    have contains (x : X) : ∃ g ∈ F, L g ≤ stabilizer G x := by
      obtain ⟨g, hg⟩ := mem_iUnion.mp (hF (mem_univ x))
      obtain ⟨hgF, hx⟩ := mem_iUnion.mp hg
      exact ⟨g, hgF, (trans g x).mp (interior_subset hx)⟩
    refine ⟨F, fun a => base a ▸ contains (a • o), le_bot_iff.mp ?_⟩
    intro k hk
    rw [Subgroup.mem_bot]
    apply FaithfulSMul.eq_of_smul_eq_smul (α := X)
    intro x
    rw [one_smul]
    obtain ⟨g, hg, hle⟩ := contains x
    exact hle ((iInf₂_le g hg : (⨅ g ∈ F, L g) ≤ L g) hk)
  · rintro ⟨F, hF, -⟩
    have hc : IsClosed S := by
      unfold S
      simp only [ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun _ =>
        isClosed_eq (continuous_const_smul k) continuous_id
    let V := fun g : ↥F => (fun x : X => (g : G)⁻¹ • x) ⁻¹' S
    have hV (g : ↥F) : IsClosed (V g) := hc.preimage (continuous_const_smul _)
    have cover : (⋃ g, V g) = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨a, rfl⟩ := exists_smul_eq G o x
      obtain ⟨g, hg, hl⟩ := hF a
      rw [← base a] at hl
      exact mem_iUnion.mpr ⟨⟨g, hg⟩, (trans g _).mpr hl⟩
    obtain ⟨g, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hV cover
    refine ⟨(g : G)⁻¹ • x, interior_maximal ?_ (isOpen_interior.preimage
      (continuous_const_smul (g : G))) (show (g : G) • (g : G)⁻¹ • x ∈ interior (V g) by
        rwa [smul_inv_smul])⟩
    intro y hy
    have h : (g : G)⁻¹ • (g : G) • y ∈ S := by
      change (g : G) • y ∈ V g
      exact interior_subset hy
    rwa [inv_smul_smul] at h
