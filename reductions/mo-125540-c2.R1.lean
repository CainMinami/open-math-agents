import OMAStatements.S_mo_125540_c2

-- Credit: @PythonProgrammer77
-- The consistent construction motivating H1 is a paper proof in desk note
-- 3432805. The cone method is based on Martínez and Soukup, arXiv:2411.17791.
-- H2 extracts a spread set using the cofinality of a well order.

namespace OMA.R_mo_125540_c2_R1

open Filter Set TopologicalSpace Cardinal OMA.S_mo_125540_c2

/-- A purely set-theoretic cone system, including its last point.
At x the exceptions to a single membership test are covered by
countably many strictly lower cones. -/
def H1 : Prop :=
  ∃ (X : Type) (p : X) (U : X → Set X),
    (∀ x, x ∈ U x) ∧ U p = Set.univ ∧ (∀ t, t ≠ p → p ∉ U t) ∧
    WellFounded (fun u v => u ∈ U v ∧ u ≠ v) ∧
    (∀ x t, ∃ D : Set X, D.Countable ∧ (∀ d ∈ D, d ∈ U x ∧ d ≠ x) ∧
      ∀ y ∈ U x, ¬ (x ∈ U t ↔ y ∈ U t) → ∃ d ∈ D, y ∈ U d) ∧
    (∀ T : Set X, T.Countable → p ∉ T → ∃ y, y ≠ p ∧ ∀ t ∈ T, y ∉ U t) ∧
    (∀ E : Set X, p ∉ E → ℵ₀ < #E → (#E).IsRegular →
      ∃ t, t ≠ p ∧ #(E ∩ U t : Set X) = #E)


/-- A net eventually outside each countable union produces an uncountable
regular-sized set meeting each member in a set of strictly smaller size. -/
def H2 : Prop :=
  ∀ (X : Type) (p : X) (U : X → Set X) (I : Type) [LinearOrder I]
    [WellFoundedLT I] [Nonempty I] (f : I → X),
    (∀ x, x ∈ U x) → (∀ i, f i ≠ p) →
    (∀ T : Set X, T.Countable → p ∉ T →
      ∃ i, ∀ j, i ≤ j → ∀ t ∈ T, f j ∉ U t) →
    ∃ E : Set X, p ∉ E ∧ ℵ₀ < #E ∧ (#E).IsRegular ∧
      ∀ t, t ≠ p → #(E ∩ U t : Set X) < #E

theorem main : H1 → H2 → type_of% @OMA.S_mo_125540_c2.main := by
  rintro ⟨X, p, U, self, topcone, miss, wf, exc, small, thick⟩ spreadNet
  let τ : TopologicalSpace X := {
    IsOpen := fun O => ∀ x ∈ O, ∃ S : Set X, S.Countable ∧
      ∀ y, (∀ t ∈ S, x ∈ U t ↔ y ∈ U t) → y ∈ O
    isOpen_univ := fun _ _ => ⟨∅, countable_empty, fun _ _ => trivial⟩
    isOpen_inter := by
      intro A B ha hb x hx
      obtain ⟨S, hs, u⟩ := ha x hx.1
      obtain ⟨T, ht, v⟩ := hb x hx.2
      exact ⟨S ∪ T, hs.union ht, fun y h =>
        ⟨u y (fun t k => h t (Or.inl k)), v y (fun t k => h t (Or.inr k))⟩⟩
    isOpen_sUnion := by
      intro K hk x hx
      obtain ⟨A, hA, h⟩ := mem_sUnion.mp hx
      obtain ⟨S, hs, u⟩ := hk A hA x h
      exact ⟨S, hs, fun y e => mem_sUnion.mpr ⟨A, hA, u y e⟩⟩ }
  let _ := τ
  have op (x : X) : IsOpen (U x) := by
    intro y hy
    exact ⟨{x}, countable_singleton _, fun z h => (h x (mem_singleton _)).mp hy⟩
  have cl (x : X) : IsClosed (U x) := by
    apply isOpen_compl_iff.mp
    intro y hy
    exact ⟨{x}, countable_singleton _, fun z h hz => hy ((h x (mem_singleton _)).mpr hz)⟩
  have sep : T2Space X := by
    constructor
    intro x y hxy
    by_cases h : y ∈ U x
    · exact ⟨(U y)ᶜ, U y, (cl _).isOpen_compl, op _,
        fun k => wf.asymmetric x y ⟨k, hxy⟩ ⟨h, hxy.symm⟩, self _,
        disjoint_left.mpr fun _ hn hm => hn hm⟩
    · exact ⟨U x, (U x)ᶜ, op _, (cl _).isOpen_compl, self _, h,
        disjoint_left.mpr fun _ hm hn => hn hm⟩
  have lind (x : X) : IsLindelof (U x) := by
    induction x using wf.induction with
    | h x ih =>
      apply isLindelof_of_countable_subcover
      intro ι O ho cov
      obtain ⟨i, hi⟩ := mem_iUnion.mp (cov (self x))
      obtain ⟨S, hs, u⟩ := ho i x hi
      choose D hd lo cover using exc x
      let R := ⋃ t ∈ S, D t
      have hr : R.Countable := hs.biUnion fun t _ => hd t
      have hl : IsLindelof (⋃ d ∈ R, U d) := by
        apply hr.isLindelof_biUnion
        intro d h
        obtain ⟨t, _, htd⟩ := mem_iUnion₂.mp h
        exact ih d (lo t d htd)
      have rem : IsLindelof (U x \ O i) := by
        apply hl.of_isClosed_subset ((cl x).inter (ho i).isClosed_compl)
        rintro y ⟨hy, hn⟩
        by_contra bad
        apply hn
        apply u y
        intro t ht
        by_contra fail
        obtain ⟨d, hD, hyd⟩ := cover t y hy fail
        exact bad (mem_iUnion₂.mpr ⟨d, mem_iUnion₂.mpr ⟨t, ht, hD⟩, hyd⟩)
      obtain ⟨J, hJ, hcov⟩ := rem.elim_countable_subcover O ho (sdiff_subset.trans cov)
      refine ⟨insert i J, hJ.insert i, ?_⟩
      intro y hy
      by_cases h : y ∈ O i
      · exact mem_iUnion₂.mpr ⟨i, mem_insert _ _, h⟩
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp (hcov ⟨hy, h⟩)
      exact mem_iUnion₂.mpr ⟨j, mem_insert_of_mem _ hj, hyj⟩
  have sc : Scattered X := by
    intro E hE
    obtain ⟨x, hx, low⟩ := wf.has_min E hE
    refine ⟨x, hx, U x, op _, ?_⟩
    ext y
    rw [mem_singleton_iff]
    exact ⟨fun h => Classical.byContradiction fun ne => low y h.2 ⟨h.1, ne⟩,
      fun h => h.symm ▸ (show x ∈ U x ∩ E from ⟨self x, hx⟩)⟩

  have ps : IsPSpace X := by
    intro A ha
    obtain ⟨F, hf, rfl⟩ := isGδ_iff_eq_iInter_nat.mp ha
    intro x hx
    choose S hs u using fun n => hf n x (mem_iInter.mp hx n)
    exact ⟨⋃ n, S n, countable_iUnion hs, fun y h =>
      mem_iInter.mpr fun n => u n y (fun t ht => h t (mem_iUnion.mpr ⟨n, ht⟩))⟩
  refine ⟨X, τ, sep, isLindelof_univ_iff.mp (topcone ▸ lind p), sc, ps, ?_⟩
  let A := {x : X | x ≠ p}
  have nc : ¬ IsClosed A := by
    intro closed
    obtain ⟨S, hs, u⟩ := closed.isOpen_compl p (show p ∈ Aᶜ from fun n => n rfl)
    obtain ⟨y, hy, out⟩ := small (S \ {p}) (hs.mono sdiff_subset)
      (fun h => h.2 (mem_singleton _))
    apply u y _ hy
    intro t ht
    by_cases h : t = p
    · rw [h, topcone]
      exact iff_of_true (mem_univ _) (mem_univ _)
    · exact iff_of_false (miss t h) (out t ⟨ht, h⟩)
  intro radial
  obtain ⟨z, hz, o, hne, f, hf⟩ := radial A nc
  have hzp : z = p := Classical.byContradiction hz
  subst z
  let _ : Nonempty o.ToType := hne
  have avoid (T : Set X) (hc : T.Countable) (hp : p ∉ T) :
      ∃ i, ∀ j, i ≤ j → ∀ t ∈ T, (f j : X) ∉ U t := by
    let V := {x : X | ∀ t ∈ T, x ∉ U t}
    have openV : IsOpen V := by
      intro x hx
      exact ⟨T, hc, fun y h t ht hy => hx t ht ((h t ht).mpr hy)⟩
    have hpV : p ∈ V := fun t ht => miss t (fun h => hp (h ▸ ht))
    exact eventually_atTop.mp (hf (openV.mem_nhds hpV))
  obtain ⟨E, out, big, reg, thin⟩ :=
    spreadNet X p U o.ToType (fun i => f i) self (fun i => (f i).property) avoid
  obtain ⟨t, ht, h⟩ := thick E out big reg
  exact (thin t ht).ne h

end OMA.R_mo_125540_c2_R1
