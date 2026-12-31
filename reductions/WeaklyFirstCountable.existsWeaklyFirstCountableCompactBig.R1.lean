import FormalConjectures.Paper.WeaklyFirstCountable
import Mathlib

/-!
# Weak first countability and the point at infinity

A rank need only be bounded on converging sequences. In a weakly first
countable Hausdorff space this already controls every compact subset.
The converse construction recovers the rank from the added point.
-/

-- Credit: @kumagi
-- Source: A. V. Arhangel'skii, Selected Old Open Problems in General
-- Topology (2013), Problem 2, https://www.mathnet.ru/eng/basm344

namespace OMA.R_WeaklyFirstCountable_existsWeaklyFirstCountableCompactBig_R1
open Set Topology Filter WeaklyFirstCountable
open scoped Cardinal OnePoint
open WeaklyFirstCountableTopology

/-- In a weakly first countable space, a rank bounded on converging
sequences is bounded on compact sets. -/
def H1 : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [WeaklyFirstCountableTopology X] (r : X → ℕ),
    (∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) → ∃ b, ∀ i, r (u i) ≤ b) →
    ∀ K : Set X, IsCompact K → ∃ b, ∀ x ∈ K, r x ≤ b

/-- Construct a large locally compact space with a rank. Each converging
sequence has bounded rank. At each individual rank, any subset without
compact closure must acquire a point of strictly higher rank in its closure. -/
def H2 : Prop := ∃ (X : Type) (_ : TopologicalSpace X),
    T2Space X ∧ WeaklyLocallyCompactSpace X ∧ WeaklyFirstCountableTopology X ∧
    𝔠 < #X ∧ ∃ r : X → ℕ, (∀ n, ∃ x, n < r x) ∧
      (∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) → ∃ b, ∀ i, r (u i) ≤ b) ∧
      ∀ (n : ℕ) (S : Set X), (∀ x ∈ S, r x = n) →
        ¬ IsCompact (closure S) → ∃ y ∈ closure S, n < r y

/-- A sequence escaping all ranks would have closed tails: a weak
basic set meets the sequence in only finitely many terms, which one
can discard by the T₁ property. This rules out a cluster point. -/
theorem compactBound : H1 := by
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
theorem extend (bound : H1) (X : Type) [TopologicalSpace X] [T2Space X]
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
      obtain ⟨b, hb⟩ := bound X r seq _ (hc h)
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

/-- Restrict the weak structure to an open subspace. -/
theorem restrictOpen {X : Type} [TopologicalSpace X] [WeaklyFirstCountableTopology X]
    {A : Set X} (ha : IsOpen A) : WeaklyFirstCountableTopology A := by
  obtain ⟨V, v, op⟩ := nhds_countable_weak_basis (X := X)
  let j : A → X := Subtype.val
  refine ⟨fun x n => j ⁻¹' V (j x) n, fun x =>
    ⟨fun _ _ h => preimage_mono ((v _).1 h), fun n => (v _).2 n⟩, ?_⟩
  intro U
  constructor
  · intro o x hx
    obtain ⟨n, hn⟩ := (op _).mp (ha.isOpenMap_subtype_val U o) (j x) ⟨x, hx, rfl⟩
    exact ⟨n, (preimage_mono hn).trans (preimage_image_eq U Subtype.val_injective).subset⟩
  intro h
  have o : IsOpen (j '' U) := by
    apply (op _).mpr
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := h x hx
    obtain ⟨m, hm⟩ := (op _).mp ha (j x) x.property
    refine ⟨max n m, ?_⟩
    intro y hy
    have ya := hm ((v _).1 (le_max_right n m) hy)
    exact ⟨⟨y, ya⟩, hn ((v _).1 (le_max_left n m) hy), rfl⟩
  exact isOpen_induced_iff.mpr ⟨_, o, preimage_image_eq U Subtype.val_injective⟩

/-- Delete a nonisolated point p. The first weak basic set at p
which misses x defines its rank. The rank detects compactness exactly
on closed subsets of the punctured space. -/
theorem puncture {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [WeaklyFirstCountableTopology X] (p : X) (hp : ¬ IsOpen ({p} : Set X)) :
    let A := ({p} : Set X)ᶜ
    ∃ r : A → ℕ, (∀ n, ∃ x, n < r x) ∧
      ∀ F : Set A, IsClosed F → (IsCompact F ↔ ∃ b, ∀ x ∈ F, r x ≤ b) := by
  classical
  intro A
  obtain ⟨V, v, op⟩ := nhds_countable_weak_basis (X := X)
  let j : A → X := Subtype.val
  have miss (x : A) : ∃ k, j x ∉ V p k := by
    have h : p ≠ j x := Ne.symm (show j x ≠ p from x.property)
    obtain ⟨n, hn⟩ := (op _).mp isOpen_compl_singleton p h
    exact ⟨n, fun hx => hn hx rfl⟩
  let r := fun x => Nat.find (miss x)
  have test (x : A) (n : ℕ) : r x ≤ n ↔ j x ∉ V p n := by
    exact ⟨fun h hx => Nat.find_spec (miss x) ((v p).1 h hx), Nat.find_min' (miss x)⟩
  refine ⟨r, ?_, ?_⟩
  · intro n
    by_contra! bad
    apply hp
    apply (op _).mpr
    rintro _ rfl
    refine ⟨n, fun y hy => ?_⟩
    by_contra yp
    exact (test ⟨y, yp⟩ n).mp (bad _) hy
  intro F hF
  have emb : IsEmbedding j := IsEmbedding.subtypeVal
  rw [emb.isCompact_iff]
  constructor
  · intro hc
    have out : p ∈ (j '' F)ᶜ := by
      rintro ⟨x, _, e⟩
      exact x.property e
    obtain ⟨n, hn⟩ := (op _).mp hc.isClosed.isOpen_compl p out
    exact ⟨n, fun x hx => (test x n).mpr fun h => hn h ⟨x, hx, rfl⟩⟩
  rintro ⟨b, hb⟩
  apply IsClosed.isCompact
  apply isOpen_compl_iff.mp
  apply (op _).mpr
  intro y hy
  by_cases yp : y = p
  · subst y
    refine ⟨b, fun z hz => ?_⟩
    rintro ⟨x, hx, rfl⟩
    exact (test x b).mp (hb x hx) hz
  let x : A := ⟨y, yp⟩
  have hx : x ∈ Fᶜ := fun h => hy ⟨x, h, rfl⟩
  have ha : IsOpen A := isOpen_compl_singleton
  have ho : IsOpen (j '' Fᶜ) := ha.isOpenMap_subtype_val _ hF.isOpen_compl
  obtain ⟨n, hn⟩ := (op _).mp ho y ⟨x, hx, rfl⟩
  refine ⟨n, fun z hz => ?_⟩
  rintro ⟨w, hw, rfl⟩
  obtain ⟨u, hu, e⟩ := hn hz
  exact hu (emb.injective e ▸ hw)

/-- The extra conditions on the construction in H2 cost no generality. -/
theorem recover (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [WeaklyFirstCountableTopology X] (big : 𝔠 < #X) : H2 := by
  have inf := Cardinal.aleph0_lt_continuum.trans big
  have : Infinite X := Cardinal.infinite_iff.mpr inf.le
  have nonisolated : ∃ p : X, ¬ IsOpen ({p} : Set X) := by
    by_contra! h
    have : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.mpr h
    have : Finite X := finite_of_compact_of_discrete
    exact (Set.infinite_univ (α := X)) (Set.finite_univ)
  obtain ⟨p, hp⟩ := nonisolated
  let A := ({p} : Set X)ᶜ
  have ha : IsOpen A := isOpen_compl_singleton
  have : LocallyCompactSpace A := ha.locallyCompactSpace
  have card : #A = #X := by
    apply Cardinal.mk_compl_of_infinite
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.trans inf
  obtain ⟨r, unb, det⟩ := puncture p hp
  refine ⟨A, inferInstance, inferInstance, inferInstance, restrictOpen ha,
    big.trans_eq card.symm, r, unb, ?_, ?_⟩
  · intro u x hx
    have k := hx.isCompact_insert_range
    obtain ⟨b, hb⟩ := (det _ k.isClosed).mp k
    exact ⟨b, fun i => hb (u i) (mem_insert_of_mem _ (mem_range_self i))⟩
  · intro n S _ bad
    by_contra! h
    exact bad ((det _ isClosed_closure).mpr ⟨n, h⟩)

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

theorem main : H1 → H2 → type_of% @WeaklyFirstCountable.existsWeaklyFirstCountableCompactBig := by
  rintro bound ⟨X, t, t2, lc, weak, big, r, _, seq, rise⟩
  have closed (F : Set X) (hf : IsClosed F) (h : ∃ b, ∀ x ∈ F, r x ≤ b) : IsCompact F := by
    obtain ⟨b, hb⟩ := h
    exact levelTest r rise (b + 1) F hf fun x hx => Nat.lt_succ_of_le (hb x hx)
  exact ⟨OnePoint X, inferInstance, extend bound X r seq closed, inferInstance,
    inferInstance, big.trans_le (Cardinal.mk_le_of_injective OnePoint.coe_injective)⟩

end OMA.R_WeaklyFirstCountable_existsWeaklyFirstCountableCompactBig_R1
