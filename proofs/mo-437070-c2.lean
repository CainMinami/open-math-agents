import OMAStatements.S_mo_437070_c2

open Set Topology

namespace ProcyclicDecomposition

variable {G : Type} [AddCommGroup G] {d : ℕ}

private def lin (x : Fin d → G) : (Fin d → ℤ) →ₗ[ℤ] G where
  toFun c := ∑ i, c i • x i
  map_add' c b := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' k c := by simp only [Pi.smul_apply, Finset.smul_sum, smul_assoc, RingHom.id_apply]

private def mult (G : Type) [AddCommGroup G] (n : ℕ+) : AddSubgroup G :=
  (n.val • AddMonoidHom.id G).range

private lemma mem_mult {n : ℕ+} {x : G} :
    x ∈ mult G n ↔ ∃ y : G, n.val • y = x := Iff.rfl

private def good (n : ℕ+) (x : Fin d → G) : Prop :=
  (∀ g : G, ∃ c, g - lin x c ∈ mult G n) ∧
  (∀ c, lin x c ∈ mult G n → ∀ i, c i • x i ∈ mult G n)

-- A diagonal presentation makes each individual term of a relation vanish.
private lemma diagonal (N : Submodule ℤ (Fin d → ℤ)) :
    ∃ b : Module.Basis (Fin d) ℤ (Fin d → ℤ),
    ∀ c : Fin d → ℤ, (∑ i, c i • b i) ∈ N → ∀ i, c i • b i ∈ N := by
  obtain ⟨k, s⟩ := N.smithNormalForm (Pi.basisFun ℤ (Fin d))
  refine ⟨s.bM, fun c hc i => ?_⟩
  let z : N := ⟨∑ i, c i • s.bM i, hc⟩
  have hz (j : Fin d) : s.bM.repr z j = c j :=
    congrFun (s.bM.repr_sum_self c) j
  rw [← hz i]
  by_cases hi : i ∈ range s.f
  · obtain ⟨j, rfl⟩ := hi
    rw [s.repr_apply_embedding_eq_repr_smul z, map_smul, Finsupp.smul_apply,
      smul_eq_mul, mul_comm, mul_smul, ← s.snf]
    exact N.smul_mem _ (s.bN j).property
  · rw [s.repr_eq_zero_of_notMem_range z hi, zero_smul]
    exact N.zero_mem

-- Independence descends along G/mG → G/nG whenever n divides m.
private lemma descend {x : Fin d → G} {n m : ℕ+} (h : n.val ∣ m.val)
    (hx : good m x) : good n x := by
  have le : mult G m ≤ mult G n := by
    intro z hz
    obtain ⟨y, rfl⟩ := mem_mult.mp hz
    obtain ⟨k, hk⟩ := h
    rw [hk, mul_smul]
    exact mem_mult.mpr ⟨_, rfl⟩
  constructor
  · intro g
    obtain ⟨c, hc⟩ := hx.1 g
    exact ⟨c, le hc⟩
  · intro c hc i
    obtain ⟨y, hy⟩ := mem_mult.mp hc
    obtain ⟨b, hb⟩ := hx.1 y
    have ht : lin x (c - n.val • b) ∈ mult G m := by
      rw [map_sub, map_nsmul, ← hy, ← smul_sub]
      exact (mult G m).nsmul_mem hb _
    have hi := le (hx.2 _ ht i)
    rw [Pi.sub_apply, Pi.smul_apply, sub_smul, smul_assoc] at hi
    have hu : n.val • (b i • x i) ∈ mult G n := mem_mult.mpr ⟨_, rfl⟩
    simpa only [sub_add_cancel] using (mult G n).add_mem hi hu

variable [TopologicalSpace G] [IsTopologicalAddGroup G]

private lemma good_closed (n : ℕ+) (ho : IsOpen (mult G n : Set G)) :
    IsClosed {x : Fin d → G | good n x} := by
  apply isClosed_of_closure_subset
  intro x hx
  let U := mult G n
  let V (i : Fin d) := {y : Fin d → G | x i - y i ∈ U}
  have hV (i) : IsOpen (V i) := ho.preimage (continuous_const.sub (continuous_apply i))
  obtain ⟨y, hy, hg⟩ := mem_closure_iff.mp hx _ (isOpen_iInter_of_finite hV)
    (mem_iInter.mpr fun i => by simp [V])
  change good n y at hg
  have ht (c : Fin d → ℤ) (i : Fin d) : c i • x i - c i • y i ∈ U := by
    rw [← smul_sub]
    exact U.zsmul_mem (mem_iInter.mp hy i) _
  have hs (c : Fin d → ℤ) : lin x c - lin y c ∈ U := by
    change (∑ i, c i • x i) - (∑ i, c i • y i) ∈ U
    rw [← Finset.sum_sub_distrib]
    exact U.sum_mem fun i _ => ht c i
  constructor
  · intro g
    obtain ⟨c, hc⟩ := hg.1 g
    exact ⟨c, by simpa only [sub_sub_sub_cancel_right] using U.sub_mem hc (hs c)⟩
  · intro c hc i
    have hcy : lin y c ∈ U := by simpa only [sub_sub_cancel] using U.sub_mem hc (hs c)
    simpa only [sub_add_cancel] using U.add_mem (ht c i) (hg.2 c hcy i)

variable [CompactSpace G] [T2Space G]

-- Modulo nG the original dense image has at most n^d values.
private lemma mult_open (a : Fin d → G) (ha : DenseRange (lin a)) (n : ℕ+) :
    IsOpen (mult G n : Set G) := by
  let U := mult G n
  have hc : IsClosed (U : Set G) := by
    change IsClosed (range fun y : G => n.val • y)
    exact (continuous_const_smul n.val).isClosedMap.isClosed_range
  let q := QuotientAddGroup.mk' U
  have hq : DenseRange (q ∘ lin a) := by
    have hs : Function.Surjective q := QuotientAddGroup.mk_surjective
    exact hs.denseRange.comp ha QuotientAddGroup.continuous_mk
  let r : (Fin d → ZMod n.val) → G ⧸ U :=
    fun v => q (lin a (fun i => (v i).val))
  have hr : range (q ∘ lin a) ⊆ range r := by
    rintro _ ⟨c, rfl⟩
    let v : Fin d → ZMod n.val := fun i => c i
    refine ⟨v, ?_⟩
    let b : Fin d → ℤ := fun i => (v i).val
    change q (lin a b) = q (lin a c)
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    have hd (i : Fin d) : (n.val : ℤ) ∣ (b - c) i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [b, v]
    choose w hw using hd
    have he : b - c = n.val • w := by
      funext i
      rw [hw, Pi.smul_apply, nsmul_eq_mul]
    rw [he, map_nsmul]
    exact mem_mult.mpr ⟨_, rfl⟩
  have hr' : Function.Surjective r := fun y =>
    closure_minimal hr (finite_range r).isClosed (hq y)
  have : Finite (G ⧸ U) := Finite.of_surjective r hr'
  have : U.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  exact U.isOpen_of_isClosed_of_finiteIndex hc

private lemma exists_good (a : Fin d → G) (ha : DenseRange (lin a)) (n : ℕ+) :
    ∃ x : Fin d → G, good n x := by
  let N := (mult G n).toIntSubmodule.comap (lin a)
  obtain ⟨b, hb⟩ := diagonal N
  let x := fun i => lin a (b i)
  have H (c : Fin d → ℤ) : lin a (∑ i, c i • b i) = lin x c := by
    rw [map_sum]
    simp only [map_smul]
    rfl
  refine ⟨x, ?_, ?_⟩
  · intro g
    obtain ⟨u, hu⟩ := ha.exists_mem_open
      ((mult_open a ha n).preimage (continuous_const.sub continuous_id' : Continuous (fun y => g - y)))
      ⟨g, by simp⟩
    refine ⟨fun i => b.repr u i, ?_⟩
    rw [← H, b.sum_repr]
    exact hu
  · intro c hc i
    rw [← H] at hc
    have hi : lin a (c i • b i) ∈ mult G n := hb c hc i
    rw [map_smul] at hi
    exact hi

private lemma simultaneous (a : Fin d → G) (ha : DenseRange (lin a)) :
    ∃ x : Fin d → G, ∀ n, good n x := by
  let S (n : ℕ+) := {x : Fin d → G | good n x}
  have hc (n) : IsClosed (S n) := good_closed n (mult_open a ha n)
  have hd : Directed (· ⊇ ·) S := by
    intro n m
    exact ⟨n * m, fun _ h => descend (dvd_mul_right _ _) h,
      fun _ h => descend (dvd_mul_left _ _) h⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hd
    (fun n => exists_good a ha n) (fun n => (hc n).isCompact) hc
  exact ⟨x, mem_iInter.mp hx⟩

variable [TotallyDisconnectedSpace G]
omit [T2Space G]

-- The multiples are cofinal among neighborhoods of zero: use the index
-- of an open subgroup inside the given neighborhood.
private lemma closed_test {S : Set G} (hs : IsClosed S) (x : G)
    (h : ∀ n : ℕ+, ∃ y ∈ S, x - y ∈ mult G n) : x ∈ S := by
  by_contra hx
  have ho : IsOpen {y : G | x - y ∉ S} :=
    hs.isOpen_compl.preimage (continuous_const.sub continuous_id')
  obtain ⟨W, hw⟩ := ProfiniteGrp.exist_openNormalAddSubgroup_sub_open_nhds_of_zero
    ho (by simpa using hx)
  let H := W.toOpenAddSubgroup.toAddSubgroup
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen W.toOpenAddSubgroup.isOpen
  have : H.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  let n : ℕ+ := ⟨H.index, Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero⟩
  obtain ⟨y, hy, hm⟩ := h n
  obtain ⟨z, hz⟩ := mem_mult.mp hm
  have hm' : x - y ∈ H := hz ▸ H.nsmul_index_mem z
  have : x - (x - y) ∉ S := hw hm'
  exact this (by rwa [sub_sub_cancel])

private abbrev factors (x : Fin d → G) :=
  (i : Fin d) → ↥(AddSubgroup.zmultiples (x i)).topologicalClosure

private def total (x : Fin d → G) : factors x →+ G where
  toFun y := ∑ i, (y i : G)
  map_zero' := by simp
  map_add' y z := by simp [Finset.sum_add_distrib]

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
private lemma total_continuous (x : Fin d → G) : Continuous (total x) :=
  continuous_finsetSum (f := fun (i : Fin d) (y : factors x) => (y i : G)) Finset.univ
    fun i _ => continuous_subtype_val.comp (continuous_apply i)

private lemma total_surjective (x : Fin d → G) (hx : ∀ n, good n x)
    (hc : IsClosed (range (total x))) : Function.Surjective (total x) := by
  intro g
  apply closed_test hc g
  intro n
  obtain ⟨c, h⟩ := (hx n).1 g
  refine ⟨lin x c, ⟨fun i => ⟨c i • x i, ?_⟩, rfl⟩, h⟩
  exact (AddSubgroup.zmultiples (x i)).le_topologicalClosure
    (AddSubgroup.mem_zmultiples_iff.mpr ⟨_, rfl⟩)

-- Each component can be approximated independently by an integer multiple.
-- Independence in every quotient G/nG then forces the kernel to vanish.
private lemma total_injective (x : Fin d → G) (hx : ∀ n, good n x)
    (ho : ∀ n, IsOpen (mult G n : Set G)) : Function.Injective (total x) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  change ∑ i, (y i : G) = 0 at hy
  funext i
  apply Subtype.ext
  change (y i : G) = 0
  apply (Set.mem_singleton_iff.mp : (y i : G) ∈ ({0} : Set G) → _)
  apply closed_test isClosed_singleton
  intro n
  let U := mult G n
  have approx (j : Fin d) : ∃ k : ℤ, (y j : G) - k • x j ∈ U := by
    have hj : (y j : G) ∈ closure (AddSubgroup.zmultiples (x j) : Set G) := (y j).property
    have hv : IsOpen {z : G | (y j : G) - z ∈ U} :=
      (ho n).preimage (continuous_const.sub continuous_id')
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.mp hj _ hv (by simp)
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz'
    exact ⟨k, hz⟩
  choose c h using approx
  have hc : lin x c ∈ U := by
    have hh := U.sum_mem (t := Finset.univ) (fun j _ => h j)
    rw [Finset.sum_sub_distrib, hy, zero_sub, U.neg_mem_iff] at hh
    exact hh
  refine ⟨0, rfl, ?_⟩
  simpa only [sub_zero, sub_add_cancel] using U.add_mem (h i) ((hx n).2 c hc i)

end ProcyclicDecomposition

open ProcyclicDecomposition

theorem OMA.solution : type_of% @OMA.S_mo_437070_c2.main := by
  intro G _ _ _ _ _ _ d a ha
  change DenseRange (lin a) at ha
  obtain ⟨x, hx⟩ := simultaneous a ha
  have (i : Fin d) : CompactSpace ↥(AddSubgroup.zmultiples (x i)).topologicalClosure :=
    isCompact_iff_compactSpace.mp (AddSubgroup.zmultiples (x i)).isClosed_topologicalClosure.isCompact
  have ht := total_continuous x
  have hb : Function.Bijective (total x) :=
    ⟨total_injective x hx (mult_open a ha), total_surjective x hx ht.isClosedMap.isClosed_range⟩
  let e := AddEquiv.ofBijective (total x) hb
  have he : Continuous e.toEquiv := ht
  exact ⟨x, ⟨e, ht, he.homeoOfEquivCompactToT2.continuous_invFun⟩, fun _ => rfl⟩
