import OMAStatements.S_mo_510060_c2
open Set MulAction OMA.S_mo_510060_c2
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_510060_c2.main := by
  intro G X _ _ _ _ _ _ _ _ _ _ x K
  have compactSym (C : Set X) (hc : candidate G x C) :
      IsCompact (stabilizer G C : Set G) := by
    apply (ProperSMul.isCompact_setOfPred_inter_nonempty (G := G) hc.1 hc.1).of_isClosed_subset
    · let A : Set G := ⋂ y ∈ C, {g : G | g • y ∈ C}
      have ha : IsClosed A := isClosed_iInter fun y => isClosed_iInter fun _ =>
        hc.1.isClosed.preimage (continuous_id.smul continuous_const)
      have eq : (stabilizer G C : Set G) = A ∩ (fun g : G => g⁻¹) ⁻¹' A := by
        ext g
        change g ∈ stabilizer G C ↔ g ∈ A ∧ g⁻¹ ∈ A
        simp only [mem_stabilizer_set, A, mem_iInter, mem_ofPred_eq]
        constructor
        · intro h
          exact ⟨fun y hy => (h y).mpr hy, fun y hy => (h _).mp (by simpa using hy)⟩
        · rintro ⟨a,b⟩ y
          exact ⟨fun h => by simpa using b _ h, a y⟩
      rw [eq]
      exact ha.inter (ha.preimage continuous_inv)
    · intro g hg
      change (g • C ∩ C).Nonempty
      rw [show g • C = C from hg, inter_self]
      exact ⟨x, hc.2.1⟩
  let orbitSet (L : Subgroup G) := (fun g : G => g • x) '' (L : Set G)
  have preserves (L : Subgroup G) : L ≤ stabilizer G (orbitSet L) := by
    intro g hg
    apply mem_stabilizer_set.mpr
    intro y
    constructor
    · rintro ⟨h, hh, e⟩
      exact ⟨g⁻¹ * h, L.mul_mem (L.inv_mem hg) hh, by change h • x = g • y at e; change (g⁻¹ * h) • x = y; rw [mul_smul, e, inv_smul_smul]⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨g * h, L.mul_mem hg hh, mul_smul _ _ _⟩
  have cand (L : Subgroup G) (h : IsCompact (L : Set G)) : candidate G x (orbitSet L) := by
    refine ⟨h.image (continuous_id.smul continuous_const), ⟨1,L.one_mem,one_smul G x⟩, ?_⟩
    rintro y ⟨g,hg,rfl⟩
    exact ⟨g, mem_stabilizer_set.mp (preserves L hg), rfl⟩
  constructor
  · rintro ⟨hk, maxK⟩
    have he := maxK _ (preserves K) (compactSym _ (cand K hk))
    refine ⟨orbitSet K, ⟨cand K hk, ?_⟩, fun g => ?_⟩
    · intro D hd sub keep
      have le : K ≤ stabilizer G D := fun g hg =>
        mem_stabilizer_set.mpr (keep g (mem_stabilizer_set.mp (preserves K hg)))
      have ed := maxK _ le (compactSym D hd)
      refine Subset.antisymm ?_ sub
      intro y hy
      obtain ⟨g,hg,e⟩ := hd.2.2 y hy
      exact ⟨g, show g ∈ K by rw [← ed]; exact mem_stabilizer_set.mpr hg, e⟩
    · rw [← mem_stabilizer_set, he]
  · rintro ⟨C, ⟨hc, maximal⟩, h⟩
    have eq : K = stabilizer G C := Subgroup.ext fun g => (h g).trans mem_stabilizer_set.symm
    rw [eq]
    refine ⟨compactSym C hc, ?_⟩
    intro L le hl
    have sub : C ⊆ orbitSet L := by
      intro y hy
      obtain ⟨g,hg,e⟩ := hc.2.2 y hy
      exact ⟨g, le (mem_stabilizer_set.mpr hg), e⟩
    have e := maximal _ (cand L hl) sub fun g hg =>
      mem_stabilizer_set.mp (preserves L (le (mem_stabilizer_set.mpr hg)))
    exact le_antisymm (by simpa only [e] using preserves L) le
