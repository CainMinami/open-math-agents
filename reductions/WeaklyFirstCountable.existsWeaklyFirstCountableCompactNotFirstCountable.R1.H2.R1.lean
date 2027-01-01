import OMAReductions.R_WeaklyFirstCountable_existsWeaklyFirstCountableCompactNotFirstCountable_R1
import Mathlib

/-!
# A countable dense set at rank zero

Reduce Arhangel'skii's Problem 3, in the branch where CH fails, to
a locally compact space with a countable dense subset of rank zero.
The countable set comes from a failure of one weak basic set to be a
neighbourhood. Its density obstructs first countability at infinity.
-/

-- Credit: @kumagi
-- Source: https://www.mathnet.ru/eng/basm344 (Problem 3)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424263
-- Reuse my one-point extension and restriction arguments from Problem 2.

namespace OMA.R_WeaklyFirstCountable_existsWeaklyFirstCountableCompactNotFirstCountable_R1_H2_R1
open Set Topology Filter WeaklyFirstCountable TopologicalSpace
open scoped Cardinal OnePoint
open WeaklyFirstCountableTopology

/-- If the compactification is Fréchet-Urysohn, relative compactness
can be tested on countable subsets closed in the ambient space. -/
def H1 : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [WeaklyLocallyCompactSpace X] [FrechetUrysohnSpace (OnePoint X)] (D : Set X),
    (∀ S : Set X, S ⊆ D → S.Countable → IsClosed S → IsCompact S) →
    IsCompact (closure D)

/-- A separable locally compact construction when CH fails. The rank
is unbounded but vanishes exactly on a countable dense set, is bounded along
converging sequences, and satisfies a closure test at each single level. -/
def H2 : Prop := Cardinal.aleph.{0} 1 ≠ Cardinal.continuum.{0} →
    ∃ (X : Type) (_ : TopologicalSpace X),
      T2Space X ∧ WeaklyLocallyCompactSpace X ∧ WeaklyFirstCountableTopology X ∧
      ∃ (r : X → ℕ) (D : Set X), D.Countable ∧ Dense D ∧ (∀ x, x ∈ D ↔ r x = 0) ∧
        (∀ n, ∃ x, n < r x) ∧
        (∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) → ∃ b, ∀ i, r (u i) ≤ b) ∧
        ∀ (n : ℕ) (S : Set X), (∀ x ∈ S, r x = n) →
          ¬ IsCompact (closure S) → ∃ y ∈ closure S, n < r y

/-- A sequence converging to infinity has closed range in X. -/
theorem compactTest : H1 := by
  intro X _ _ _ _ D test
  let j : X → OnePoint X := (↑)
  have out : ∞ ∉ closure (j '' D) := by
    intro h
    obtain ⟨u, hu, lim⟩ := mem_closure_iff_seq_limit.mp h
    choose f hf he using hu
    have eq : j ⁻¹' insert ∞ (range u) = range f := by
      ext x
      constructor
      · rintro (hx | ⟨i, hi⟩)
        · exact (OnePoint.coe_ne_infty x hx).elim
        exact ⟨i, OnePoint.coe_injective ((he i).trans hi)⟩
      · rintro ⟨i, rfl⟩
        exact mem_insert_of_mem _ ⟨i, (he i).symm⟩
    have hc : IsClosed (range f) := by
      rw [← eq]
      exact lim.isCompact_insert_range.isClosed.preimage OnePoint.continuous_coe
    have k := test _ (range_subset_iff.mpr hf) (countable_range _) hc
    have o : IsOpen (j '' range f)ᶜ := OnePoint.isOpen_compl_image_coe.mpr ⟨hc, k⟩
    obtain ⟨i, hi⟩ := (lim.eventually (o.mem_nhds OnePoint.infty_notMem_image_coe)).exists
    exact hi ⟨f i, mem_range_self i, he i⟩
  have kc := (OnePoint.isOpen_def.mp isClosed_closure.isOpen_compl).1 out
  rw [preimage_compl, compl_compl] at kc
  exact kc.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => subset_closure (mem_image_of_mem j hx))
      (isClosed_closure.preimage OnePoint.continuous_coe))

/-- A sequence escaping all ranks would have closed tails: a weak
basic set meets the sequence in only finitely many terms, which one
can discard by the T₁ property. This rules out a cluster point. -/
theorem compactBound :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [WeaklyFirstCountableTopology X] (r : X → ℕ),
    (∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) → ∃ b, ∀ i, r (u i) ≤ b) →
    ∀ K : Set X, IsCompact K → ∃ b, ∀ x ∈ K, r x ≤ b := by
  intro X _ _ _ r h K hK
  obtain ⟨V, v, op⟩ := nhds_countable_weak_basis (X := X)
  have localBound (x : X) : ∃ k b, ∀ y ∈ V x k, r y ≤ b := by
    by_contra! bad
    choose u hu gt using fun n => bad n n
    have lim : Tendsto u atTop (𝓝 x) := by
      apply tendsto_nhds.mpr
      intro U hU hx
      obtain ⟨k, hk⟩ := (op U).mp hU x hx
      exact mem_of_superset (Ici_mem_atTop k) fun n hn => hk ((v x).1 hn (hu n))
    obtain ⟨b, hb⟩ := h u x lim
    exact (gt b).not_ge (hb b)
  by_contra! bad
  choose u hu gt using bad
  obtain ⟨a, _, ha⟩ := hK (show map u atTop ≤ 𝓟 K from
    tendsto_principal.mpr (Eventually.of_forall hu))
  let U := (u '' Ici (r a))ᶜ
  have aU : a ∈ U := by
    rintro ⟨n, hn, e⟩
    exact (gt n).not_ge (by rw [e]; exact hn)
  have oU : IsOpen U := by
    apply (op U).mpr
    intro x hx
    obtain ⟨k, b, hb⟩ := localBound x
    let F := u '' (Ici (r a) ∩ Iic b)
    have fin : F.Finite := ((finite_Iic b).subset inter_subset_right).image u
    have xf : x ∈ Fᶜ := fun ⟨i, hi, e⟩ => hx ⟨i, hi.1, e⟩
    obtain ⟨m, hm⟩ := (op Fᶜ).mp fin.isClosed.isOpen_compl x xf
    refine ⟨max k m, ?_⟩
    intro y hy
    rintro ⟨i, hi, rfl⟩
    have le := hb _ ((v x).1 (le_max_left k m) hy)
    exact hm ((v x).1 (le_max_right k m) hy) ⟨i, ⟨hi, ((gt i).trans_le le).le⟩, rfl⟩
  have cp : MapClusterPt a atTop u := ha
  have often := cp.frequently (p := fun x => x ∈ U) (oU.mem_nhds aU)
  exact often (eventually_atTop.2 ⟨r a, fun i hi hmem => hmem ⟨i, hi, rfl⟩⟩)

/-- Add one point. Its nth weak basic set includes the points of
rank greater than n, even though this set need not be open. -/
theorem extend (X : Type) [TopologicalSpace X] [T2Space X]
    [WeaklyFirstCountableTopology X] (r : X → ℕ)
    (seq : ∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) → ∃ b, ∀ i, r (u i) ≤ b)
    (closed : ∀ F : Set X, IsClosed F → (∃ b, ∀ x ∈ F, r x ≤ b) → IsCompact F) :
    WeaklyFirstCountableTopology (OnePoint X) := by
  obtain ⟨V, v, op⟩ := nhds_countable_weak_basis (X := X)
  let j : X → OnePoint X := (↑)
  let W : OnePoint X → ℕ → Set (OnePoint X) := fun p =>
    p.elim (fun n => insert ∞ (j '' {x | n < r x})) (fun x n => j '' V x n)
  refine ⟨W, ?_, ?_⟩
  · rw [OnePoint.forall]
    constructor
    · refine ⟨fun m n h => insert_subset_insert ?_, fun _ => mem_insert _ _⟩
      exact image_mono fun x hx => lt_of_le_of_lt h hx
    · intro x
      exact ⟨fun _ _ h => image_mono ((v x).1 h),
        fun n => mem_image_of_mem j ((v x).2 n)⟩
  intro U
  rw [OnePoint.isOpen_def, OnePoint.forall]
  constructor
  · rintro ⟨hc, ho⟩
    constructor
    · intro h
      obtain ⟨b, hb⟩ := compactBound X r seq _ (hc h)
      refine ⟨b, insert_subset h ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      by_contra out
      exact (not_lt.mpr (hb x out)) hx
    · intro x hx
      obtain ⟨n, hn⟩ := (op _).mp ho x hx
      exact ⟨n, image_subset_iff.mpr hn⟩
  · rintro ⟨hi, h⟩
    have o : IsOpen (j ⁻¹' U) := by
      apply (op _).mpr
      intro x hx
      obtain ⟨n, hn⟩ := h x hx
      exact ⟨n, image_subset_iff.mp hn⟩
    refine ⟨?_, o⟩
    intro hiU
    obtain ⟨b, hb⟩ := hi hiU
    refine closed _ o.isClosed_compl ⟨b, ?_⟩
    intro x hx
    exact le_of_not_gt fun hgt => hx (hb (mem_insert_of_mem _ ⟨x, hgt, rfl⟩))

-- Related special case: D. Webster and D. R. MacIver,
-- https://github.com/DRMacIver/topology-by-example/blob/5380078afe051ba62315f5f731f5b65161a4b9e9/lean/TopologyByExample/OpenProblems/Resolved/Jakovlev/RankedCompact.lean
-- Their CH construction has finite top layers. Here the top layer may
-- be infinite, and a compact neighbourhood of its closure suffices.
/-- Promote the single-level test to compactness for all bounded closed sets. -/
theorem levelTest {X : Type} [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
    (r : X → ℕ)
    (rise : ∀ (n : ℕ) (S : Set X), (∀ x ∈ S, r x = n) →
      ¬ IsCompact (closure S) → ∃ y ∈ closure S, n < r y)
    (k : ℕ) : ∀ F : Set X, IsClosed F → (∀ x ∈ F, r x < k) → IsCompact F := by
  induction k with
  | zero =>
    intro F hF h
    exact isCompact_empty.of_isClosed_subset hF fun x hx => (Nat.not_lt_zero _ (h x hx)).elim
  | succ n ih =>
    intro F hF h
    let S := {x ∈ F | r x = n}
    have hc : IsCompact (closure S) := by
      by_contra bad
      obtain ⟨y, hy, gt⟩ := rise n S (fun _ hx => hx.2) bad
      have yf := closure_minimal (show S ⊆ F from fun _ hx => hx.1) hF hy
      exact gt.not_ge (Nat.le_of_lt_succ (h y yf))
    obtain ⟨K, hK, sub⟩ := exists_compact_superset hc
    have rest : IsCompact (F \ interior K) := by
      apply ih _ (hF.sdiff isOpen_interior)
      intro x hx
      apply lt_of_le_of_ne (Nat.le_of_lt_succ (h x hx.1))
      exact fun eq => hx.2 (sub (subset_closure (show x ∈ S from ⟨hx.1, eq⟩)))
    apply (hK.union rest).of_isClosed_subset hF
    intro x hx
    by_cases hi : x ∈ interior K
    · exact Or.inl (interior_subset hi)
    · exact Or.inr ⟨hx, hi⟩

/-- Countable tightness directly from a weak basis. Close under taking
closures of countable subsets, then diagonalize if the complement
fails the weak openness test. -/
theorem thin {X : Type} [TopologicalSpace X] [WeaklyFirstCountableTopology X]
    {x : X} {A : Set X} (h : x ∈ closure A) :
    ∃ S : Set X, S.Countable ∧ S ⊆ A ∧ x ∈ closure S := by
  classical
  obtain ⟨V, v, op⟩ := nhds_countable_weak_basis (X := X)
  let C := {y | ∃ S : Set X, S.Countable ∧ S ⊆ A ∧ y ∈ closure S}
  have cl : IsClosed C := by
    apply isOpen_compl_iff.mp
    apply (op _).mpr
    intro y hy
    by_contra! bad
    have pick (n : ℕ) :
        ∃ S : Set X, S.Countable ∧ S ⊆ A ∧ ∃ z ∈ V y n, z ∈ closure S := by
      obtain ⟨z, hz, out⟩ := not_subset.mp (bad n)
      obtain ⟨S, cs, sa, hs⟩ := (notMem_compl_iff.mp out : z ∈ C)
      exact ⟨S, cs, sa, z, hz, hs⟩
    choose S cs sa hit using pick
    apply hy
    refine ⟨⋃ n, S n, countable_iUnion cs, iUnion_subset sa, mem_closure_iff.mpr ?_⟩
    intro U o yu
    obtain ⟨n, hn⟩ := (op U).mp o y yu
    obtain ⟨z, hz, lim⟩ := hit n
    obtain ⟨w, hw, ws⟩ := mem_closure_iff.mp lim U o (hn hz)
    exact ⟨w, hw, mem_iUnion.mpr ⟨n, ws⟩⟩
  have sub : A ⊆ C := fun y hy =>
    ⟨{y}, countable_singleton _, singleton_subset_iff.mpr hy, subset_closure (mem_singleton _)⟩
  exact closure_minimal sub cl h

/-- Weak bases restrict to a closed set with an open part retained. -/
theorem restrictPiece {X : Type} [TopologicalSpace X] [WeaklyFirstCountableTopology X]
    {C U : Set X} (hc : IsClosed C) (ho : IsOpen U) :
    WeaklyFirstCountableTopology (C ∩ U : Set X) := by
  obtain ⟨V, v, op⟩ := nhds_countable_weak_basis (X := X)
  let j : (C ∩ U : Set X) → X := Subtype.val
  refine ⟨fun x n => j ⁻¹' V (j x) n, fun x =>
    ⟨fun _ _ h => preimage_mono ((v _).1 h), fun n => (v _).2 n⟩, ?_⟩
  intro B
  constructor
  · intro o x hx
    obtain ⟨W, ow, rfl⟩ := isOpen_induced_iff.mp o
    obtain ⟨n, hn⟩ := (op W).mp ow (j x) hx
    exact ⟨n, preimage_mono hn⟩
  intro h
  have o : IsOpen (j '' B ∪ Cᶜ) := by
    apply (op _).mpr
    rintro _ (⟨x, hx, rfl⟩ | out)
    · obtain ⟨n, hn⟩ := h x hx
      obtain ⟨m, hm⟩ := (op U).mp ho (j x) x.property.2
      refine ⟨max n m, ?_⟩
      intro y hy
      by_cases cy : y ∈ C
      · have yu := hm ((v _).1 (le_max_right n m) hy)
        exact Or.inl ⟨⟨y, cy, yu⟩, hn ((v _).1 (le_max_left n m) hy), rfl⟩
      exact Or.inr cy
    · obtain ⟨n, hn⟩ := (op _).mp hc.isOpen_compl _ out
      exact ⟨n, fun _ hy => Or.inr (hn hy)⟩
  refine isOpen_induced_iff.mpr ⟨_, o, ?_⟩
  change j ⁻¹' (j '' B ∪ Cᶜ) = B
  rw [preimage_union, preimage_image_eq _ (show Function.Injective j from Subtype.val_injective)]
  exact union_eq_self_of_subset_right fun x hx => (hx x.property.1).elim

/-- Failure of first countability supplies a countable set accumulating
at p but avoiding one whole weak basic set at p. -/
theorem witness {X : Type} [TopologicalSpace X] [WeaklyFirstCountableTopology X]
    (bad : ¬ FirstCountableTopology X) (V : X → ℕ → Set X)
    (op : ∀ O : Set X, IsOpen O ↔ ∀ x ∈ O, ∃ k, V x k ⊆ O) :
    ∃ (p : X) (k : ℕ) (S : Set X), S.Countable ∧ S ⊆ (V p k)ᶜ ∧ p ∈ closure S := by
  have fail : ∃ p k, V p k ∉ 𝓝 p := by
    by_contra! h
    apply bad
    constructor
    intro p
    suffices (𝓝 p).HasBasis (fun _ : ℕ => True) (V p) from this.isCountablyGenerated
    apply hasBasis_iff.mpr
    intro T
    constructor
    · intro ht
      obtain ⟨W, sub, ow, hw⟩ := mem_nhds_iff.mp ht
      obtain ⟨n, hn⟩ := (op W).mp ow p hw
      exact ⟨n, trivial, hn.trans sub⟩
    rintro ⟨n, _, hn⟩
    exact mem_of_superset (h p n) hn
  obtain ⟨p, k, hk⟩ := fail
  have cl : p ∈ closure (V p k)ᶜ := by
    rw [mem_closure_iff_frequently]
    intro h
    exact hk (mem_of_superset h fun _ hx => not_not.mp hx)
  exact ⟨p, k, thin cl⟩

/-- The converse construction. Close the countable witness, delete p,
then measure rank from the first weak basic set avoiding each point.
Shifting the index by k puts the entire dense set at rank zero. -/
theorem recover (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [WeaklyFirstCountableTopology X] (bad : ¬ FirstCountableTopology X) : H2 := by
  classical
  intro _
  obtain ⟨V, v, op⟩ := nhds_countable_weak_basis (X := X)
  obtain ⟨p, k, S, cs, avoid, acc⟩ := witness bad V op
  let A := closure S ∩ ({p} : Set X)ᶜ
  let j : A → X := Subtype.val
  let D := j ⁻¹' S
  have emb : IsEmbedding j := IsEmbedding.subtypeVal
  have sub : S ⊆ A := by
    intro x hx
    refine ⟨subset_closure hx, ?_⟩
    rintro rfl
    exact avoid hx ((v _).2 k)
  have dense : Dense D := by
    intro a
    rw [emb.closure_eq_preimage_closure_image]
    exact closure_mono (show S ⊆ j '' D from fun x hx => ⟨⟨x, sub hx⟩, hx, rfl⟩) a.property.1
  have ho : IsOpen ({p} : Set X)ᶜ := isOpen_compl_singleton
  have lc : LocallyCompactSpace A :=
    (isClosed_closure.isLocallyClosed.inter ho.isLocallyClosed).locallyCompactSpace
  have miss (x : A) : ∃ n, j x ∉ V p (n + k) := by
    have h : p ≠ j x := Ne.symm (show j x ≠ p from x.property.2)
    obtain ⟨n, hn⟩ := (op _).mp isOpen_compl_singleton p h
    exact ⟨n, fun hx => hn ((v p).1 (Nat.le_add_right n k) hx) rfl⟩
  let r := fun x => Nat.find (miss x)
  have test (x : A) (n : ℕ) : r x ≤ n ↔ j x ∉ V p (n + k) := by
    exact ⟨fun h hx => Nat.find_spec (miss x) ((v p).1 (Nat.add_le_add_right h k) hx),
      Nat.find_min' (miss x)⟩
  have det (F : Set A) (hF : IsClosed F) :
      IsCompact F ↔ ∃ b, ∀ x ∈ F, r x ≤ b := by
    rw [emb.isCompact_iff]
    constructor
    · intro hc
      have out : p ∈ (j '' F)ᶜ := by
        rintro ⟨x, _, e⟩
        exact x.property.2 e
      obtain ⟨n, hn⟩ := (op _).mp hc.isClosed.isOpen_compl p out
      refine ⟨n, fun x hx => (test x n).mpr fun h => ?_⟩
      exact hn ((v p).1 (Nat.le_add_right n k) h) ⟨x, hx, rfl⟩
    rintro ⟨b, hb⟩
    apply IsClosed.isCompact
    apply isOpen_compl_iff.mp
    apply (op _).mpr
    intro y hy
    by_cases yp : y = p
    · subst y
      refine ⟨b + k, fun z hz => ?_⟩
      rintro ⟨x, hx, rfl⟩
      exact (test x b).mp (hb x hx) hz
    by_cases yc : y ∈ closure S
    · let x : A := ⟨y, yc, yp⟩
      have hx : x ∈ Fᶜ := fun h => hy ⟨x, h, rfl⟩
      obtain ⟨W, ow, eq⟩ := isOpen_induced_iff.mp hF.isOpen_compl
      have yw : y ∈ W := show x ∈ j ⁻¹' W from eq.symm ▸ hx
      obtain ⟨n, hn⟩ := (op _).mp ow y yw
      refine ⟨n, fun z hz => ?_⟩
      rintro ⟨w, hw, rfl⟩
      have wn : w ∈ Fᶜ := eq ▸ (show w ∈ j ⁻¹' W from hn hz)
      exact wn hw
    obtain ⟨n, hn⟩ := (op _).mp isClosed_closure.isOpen_compl y yc
    refine ⟨n, fun z hz => ?_⟩
    rintro ⟨x, _, rfl⟩
    exact hn hz x.property.1
  -- Split off the countable set D itself as the entire bottom level.
  let q := fun x => if x ∈ D then 0 else r x + 1
  have zero (x : A) : x ∈ D ↔ q x = 0 := by simp [q]
  have le (x : A) : r x ≤ q x := by
    by_cases hx : x ∈ D
    · exact ((test x 0).mpr (by rw [zero_add]; exact avoid hx)).trans (Nat.zero_le _)
    · simp [q, hx]
  have upper (x : A) : q x ≤ r x + 1 := by unfold q; split <;> omega
  refine ⟨A, inferInstance, inferInstance, inferInstance, restrictPiece isClosed_closure ho,
    q, D, cs.preimage emb.injective, dense, zero, ?_, ?_, ?_⟩
  · intro n
    by_contra! h
    have hc := (det univ isClosed_univ).mpr ⟨n, fun x _ => (le x).trans (h x)⟩
    have hc' := (emb.isCompact_iff.mp hc).isClosed
    have s : S ⊆ j '' univ := fun x hx => ⟨⟨x, sub hx⟩, mem_univ _, rfl⟩
    obtain ⟨x, _, e⟩ := closure_minimal s hc' acc
    exact x.property.2 e
  · intro u x hx
    have c := hx.isCompact_insert_range
    obtain ⟨b, hb⟩ := (det _ c.isClosed).mp c
    refine ⟨b + 1, fun i => (upper _).trans (Nat.succ_le_succ ?_)⟩
    exact hb _ (mem_insert_of_mem _ (mem_range_self i))
  · intro n B _ noncompact
    by_contra! h
    exact noncompact ((det _ isClosed_closure).mpr ⟨n, fun x hx => (le x).trans (h x hx)⟩)

/-- Each finite rank cutoff admits an actual converging sequence crossing
it. In particular the first crossing can be witnessed inside the countable
bottom level. This is a constraint on any construction in H2. -/
theorem crossing {X : Type} [TopologicalSpace X] [WeaklyFirstCountableTopology X]
    (r : X → ℕ) (dense : Dense {x | r x = 0}) (unb : ∀ n, ∃ x, n < r x)
    (n : ℕ) : ∃ (x : X) (u : ℕ → X),
        n < r x ∧ (∀ i, r (u i) ≤ n) ∧ Tendsto u atTop (𝓝 x) := by
  classical
  obtain ⟨V, v, op⟩ := nhds_countable_weak_basis (X := X)
  let U := {x | n < r x}
  have no : ¬ IsOpen U := by
    intro o
    obtain ⟨x, hx, hu⟩ := dense.exists_mem_open o (unb n)
    exact (Nat.not_lt_zero n) ((show n < r x from hu).trans_eq hx)
  rw [op U] at no
  push Not at no
  obtain ⟨x, hx, bad⟩ := no
  have pick (i : ℕ) : ∃ y ∈ V x i, r y ≤ n := by
    obtain ⟨y, hy, out⟩ := not_subset.mp (bad i)
    exact ⟨y, hy, le_of_not_gt out⟩
  choose u hu low using pick
  refine ⟨x, u, hx, low, tendsto_nhds.mpr ?_⟩
  intro W ow xw
  obtain ⟨m, hm⟩ := (op W).mp ow x xw
  exact mem_of_superset (Ici_mem_atTop m) fun i hi => hm ((v x).1 hi (hu i))

theorem main : H1 → H2 → OMA.R_WeaklyFirstCountable_existsWeaklyFirstCountableCompactNotFirstCountable_R1.H2 := by
  intro test construction notCH
  obtain ⟨X, t, sep, lc, weak, r, D, _, dense, zero, unb, seq, rise⟩ := construction notCH
  have closed (F : Set X) (hf : IsClosed F) (h : ∃ b, ∀ x ∈ F, r x ≤ b) : IsCompact F := by
    obtain ⟨b, hb⟩ := h
    exact levelTest r rise (b + 1) F hf fun x hx => Nat.lt_succ_of_le (hb x hx)
  refine ⟨OnePoint X, inferInstance, extend X r seq closed, inferInstance, inferInstance, ?_⟩
  intro fc
  have k : IsCompact (closure D) :=
    test X D fun S sub _ hS => closed S hS ⟨0, fun x hx => ((zero x).mp (sub hx)).le⟩
  rw [dense.closure_eq] at k
  obtain ⟨b, hb⟩ := compactBound X r seq univ k
  obtain ⟨x, hx⟩ := unb b
  exact hx.not_ge (hb x (mem_univ _))

end OMA.R_WeaklyFirstCountable_existsWeaklyFirstCountableCompactNotFirstCountable_R1_H2_R1
