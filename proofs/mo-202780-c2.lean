import OMAStatements.S_mo_202780_c2

open scoped Pointwise
open OMA.S_mo_202780_c2 Set

namespace ReturnCriterion

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

omit [ContinuousConstSMul G X] in
private lemma stabilized {P : Set (Set X)} (h : IsSystem G P) {U : Set X} (hu : U ∈ P) :
    returns G U ⊆ (MulAction.stabilizer G U : Set G) := by
  rintro g ⟨x, hx, hg⟩
  apply MulAction.mem_stabilizer_iff.mpr
  exact h.2.1.elim (h.2.2.1 g U hu) hu
    (fun d => disjoint_left.mp d (smul_mem_smul_set hx) hg)

omit [TopologicalSpace X] [ContinuousConstSMul G X] in
private lemma sat_eq (K : Subgroup G) (U : Set X) {g : G} (hg : g ∈ K) :
    g • ((K : Set G) • U) = (K : Set G) • U := by
  have step : ∀ a ∈ K, ∀ x ∈ (K : Set G) • U, a • x ∈ (K : Set G) • U := by
    intro a ha x hx
    obtain ⟨k, hk, y, hy, rfl⟩ := mem_smul.mp hx
    exact mem_smul.mpr ⟨a*k, K.mul_mem ha hk, y, hy, mul_smul _ _ _⟩
  exact Subset.antisymm (smul_set_subset_iff.mpr (fun _ => step g hg _))
    (fun x hx => mem_smul_set_iff_inv_smul_mem.mpr (step _ (K.inv_mem hg) x hx))

/- Complete the orbit of an open block by the exterior of its closure.
This also works when the orbit union is not dense. -/
private lemma invariant_dense (hp : TopPrimitive G X) {B : Set X}
    (ho : IsOpen B) (hn : B.Nontrivial)
    (block : ∀ g ∈ returns G B, g • B = B) :
    (∀ g : G, g • B = B) ∧ Dense B := by
  let S := (univ : Set G) • B
  let E := (closure S)ᶜ
  let P : Set (Set X) := {V | (∃ g : G, g • B = V) ∨ (V = E ∧ E.Nonempty)}
  have hB : B ∈ P := Or.inl ⟨1, one_smul G B⟩
  have hS (g : G) : g • S = S := sat_eq (⊤ : Subgroup G) B (Subgroup.mem_top g)
  have hE (g : G) : g • E = E := by
    unfold E
    rw [smul_set_compl, ← closure_smul, hS]
  have sub (g : G) : g • B ⊆ S := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_smul_set.mp hx
    exact mem_smul.mpr ⟨g, mem_univ _, y, hy, rfl⟩
  have cover : S ⊆ ⋃₀ P := by
    intro x hx
    obtain ⟨g, _, y, hy, rfl⟩ := mem_smul.mp hx
    exact mem_sUnion.mpr ⟨g • B, Or.inl ⟨g, rfl⟩, smul_mem_smul_set hy⟩
  have sys : IsSystem G P := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro V (⟨g, rfl⟩ | ⟨rfl, he⟩)
      · exact ⟨ho.smul g, hn.nonempty.smul_set⟩
      · exact ⟨isClosed_closure.isOpen_compl, he⟩
    · intro V hv W hw ne
      apply disjoint_left.mpr
      intro x hx hy
      change x ∈ V at hx
      change x ∈ W at hy
      rcases hv with ⟨g, rfl⟩ | ⟨rfl, _⟩ <;> rcases hw with ⟨k, rfl⟩ | ⟨rfl, _⟩
      · obtain ⟨y, h, rfl⟩ := mem_smul_set.mp hx
        have eq := block (k⁻¹ * g) ⟨y, h, by
          rw [mul_smul]
          exact mem_smul_set_iff_inv_smul_mem.mp hy⟩
        apply ne
        simpa only [← mul_smul, mul_inv_cancel_left] using
          congrArg (fun V : Set X => k • V) eq
      · exact hy (subset_closure (sub g hx))
      · exact hx (subset_closure (sub k hy))
      · exact ne rfl
    · rintro g V (⟨k, rfl⟩ | ⟨rfl, he⟩)
      · exact Or.inl ⟨g*k, mul_smul _ _ _⟩
      · exact Or.inr ⟨hE g, he⟩
    · intro x
      by_cases hx : x ∈ closure S
      · exact closure_mono cover hx
      · exact subset_closure (mem_sUnion.mpr ⟨E, Or.inr ⟨rfl, x, hx⟩, hx⟩)
  have uniq : ∀ V ∈ P, V = B := by
    intro V hv
    by_contra ne
    exact hp P sys ⟨⟨V, hv, B, hB, ne⟩, B, hB, hn⟩
  refine ⟨fun g => uniq _ (Or.inl ⟨g, rfl⟩), ?_⟩
  apply sys.2.2.2.mono
  intro x hx
  obtain ⟨V, hv, hx⟩ := mem_sUnion.mp hx
  rwa [← uniq V hv]

private theorem criterion (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] : TopPrimitive G X ↔
    ∀ U : Set X, IsOpen U → U.Nontrivial →
      Dense ((univ : Set G) • U) ∧ Subgroup.closure (returns G U) = ⊤ := by
  constructor
  · intro hp U ho hn
    let K := Subgroup.closure (returns G U)
    let B := (K : Set G) • U
    have sub : U ⊆ B := fun x hx => mem_smul.mpr ⟨1, K.one_mem, x, hx, one_smul G x⟩
    have ret : returns G B ⊆ (K : Set G) := by
      rintro g ⟨x, hx, hg⟩
      obtain ⟨k, hk, y, hy, rfl⟩ := mem_smul.mp hx
      obtain ⟨l, hl, z, hz, he⟩ := mem_smul.mp hg
      have h : l⁻¹ * (g * k) ∈ K := by
        apply Subgroup.subset_closure
        exact ⟨y, hy, by rwa [mul_smul, mul_smul, ← he, inv_smul_smul]⟩
      simpa using K.mul_mem (K.mul_mem hl h) (K.inv_mem hk)
    obtain ⟨hi, hd⟩ := invariant_dense hp ho.smul_left (hn.mono sub)
      (fun g hg => sat_eq K U (ret hg))
    refine ⟨hd.mono ?_, top_unique ?_⟩
    · intro x hx
      obtain ⟨k, _, y, hy, rfl⟩ := mem_smul.mp hx
      exact mem_smul.mpr ⟨k, mem_univ _, y, hy, rfl⟩
    · intro g _
      obtain ⟨x, hx⟩ := hn.nonempty
      exact ret ⟨x, sub hx, by unfold B; rw [← hi g]; exact smul_mem_smul_set (sub hx)⟩
  · rintro h P hs ⟨hm, U, hu, hn⟩
    obtain ⟨V, hv, ne⟩ := hm.exists_ne U
    obtain ⟨hd, he⟩ := h U (hs.1 U hu).1 hn
    have le := (Subgroup.closure_le _).mpr (stabilized hs hu)
    rw [he] at le
    obtain ⟨x, hx, hxU⟩ := hd.inter_open_nonempty V (hs.1 V hv).1 (hs.1 V hv).2
    obtain ⟨g, _, y, hy, rfl⟩ := mem_smul.mp hxU
    have eq := MulAction.mem_stabilizer_iff.mp (le (Subgroup.mem_top g))
    exact disjoint_left.mp (hs.2.1 hv hu ne) hx (show g • y ∈ U by
      rw [← eq]; exact smul_mem_smul_set hy)

private theorem homogeneous (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) : TopPrimitive G (G ⧸ H) ↔
      ¬ ∃ K : Subgroup G, H < K ∧ K < ⊤ ∧ IsOpen (K : Set G) := by
  let q : G → G ⧸ H := QuotientGroup.mk
  have base (g : G) : g • q 1 = q g := by
    change q (g * 1) = _
    rw [mul_one]
  have ker (g : G) : q 1 = q g ↔ g ∈ H := by
    change ((1 : G) : G ⧸ H) = (g : G ⧸ H) ↔ _
    rw [QuotientGroup.eq, inv_one, one_mul]
  constructor
  · rintro hp ⟨K, hhk, hkt, ho⟩
    let U := q '' (K : Set G)
    have hn : U.Nontrivial := by
      by_contra h
      apply hhk.not_ge
      intro g hg
      apply (ker g).mp
      by_contra ne
      exact h ⟨q 1, ⟨1, K.one_mem, rfl⟩, q g, ⟨g, hg, rfl⟩, ne⟩
    have he := ((criterion G (G ⧸ H)).mp hp U (QuotientGroup.isOpenMap_coe _ ho) hn).2
    apply hkt.not_ge
    rw [← he]
    apply (Subgroup.closure_le K).mpr
    rintro g ⟨x, ⟨a, ha, rfl⟩, b, hb, heq⟩
    change q b = q (g * a) at heq
    have hm : b⁻¹ * (g * a) ∈ K := hhk.le (QuotientGroup.eq.mp heq)
    simpa using K.mul_mem (K.mul_mem hb hm) (K.inv_mem ha)
  · rintro h P hs ⟨hm, V, hv, hn⟩
    obtain ⟨x, hx⟩ := hn.nonempty
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    let U := a⁻¹ • V
    have hu : U ∈ P := hs.2.2.1 _ _ hv
    have h1 : q 1 ∈ U := by
      apply mem_smul_set_iff_inv_smul_mem.mpr
      rw [inv_inv, base]
      exact hx
    have hnU : U.Nontrivial := hn.image (MulAction.injective a⁻¹)
    let K := MulAction.stabilizer G U
    have mem (g : G) : g ∈ K ↔ q g ∈ U := by
      constructor
      · intro hg
        rw [← base, ← MulAction.mem_stabilizer_iff.mp hg]
        exact smul_mem_smul_set h1
      · intro hg
        exact stabilized hs hu ⟨q 1, h1, by rwa [base]⟩
    apply h
    refine ⟨K, ⟨?_, ?_⟩, lt_top_iff_ne_top.mpr ?_, ?_⟩
    · intro g hg
      rw [mem, ← (ker g).mpr hg]
      exact h1
    · intro le
      obtain ⟨y, hy, ne⟩ := hnU.exists_ne (q 1)
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      exact ne ((ker g).mpr (le ((mem g).mpr hy))).symm
    · intro eq
      obtain ⟨W, hw, ne⟩ := hm.exists_ne U
      obtain ⟨y, hy⟩ := (hs.1 W hw).2
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      exact disjoint_left.mp (hs.2.1 hw hu ne) hy ((mem g).mp (by rw [eq]; trivial))
    · have eq : (K : Set G) = q ⁻¹' U := Set.ext mem
      rw [eq]
      exact (hs.1 U hu).1.preimage QuotientGroup.continuous_mk

end ReturnCriterion

theorem OMA.solution : type_of% @OMA.S_mo_202780_c2.main :=
  ⟨ReturnCriterion.criterion, ReturnCriterion.homogeneous⟩
