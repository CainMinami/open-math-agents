import OMAStatements.S_mo_140312_c2

-- Problem: Linearly Lindelöf spaces with Lindelöf degree of uncountable cofinality
-- Upstream: open-math-agents statements/mo-140312-c2.lean (declaration OMA.S_mo_140312_c2.main)
-- Credit: @Harry-Jing (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


open Set
open Cardinal hiding univ

namespace OMA.LL

def LinLin (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ (ι : Type) [LinearOrder ι], (∀ s : Set ι, s.Countable → BddAbove s) →
    ∀ V : ι → Set Y, Monotone V → (∀ i, IsOpen (V i)) → ⋃ i, V i = univ → ∃ i, V i = univ

abbrev X (T : Type) : Type := {x : T → Bool // #{t | x t = true} < #T}

lemma open_nbhd {T : Type} {V : Set (X T)} (hV : IsOpen V) {x : X T} (hx : x ∈ V) :
    ∃ F : Finset T, ∀ y : X T, (∀ t ∈ F, y.1 t = x.1 t) → y ∈ V := by
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
  obtain ⟨F, u, hu, hF⟩ := isOpen_pi_iff.1 hW x.1 hx
  refine ⟨F, fun y hy => hF ?_⟩
  intro t ht
  rw [hy t ht]
  exact (hu t ht).2

lemma weight {T : Type} [Infinite T] {J : Type} (V : J → Set (X T)) (hV : ∀ j, IsOpen (V j))
    (hc : ⋃ j, V j = univ) : ∃ J' : Set J, #J' ≤ #T ∧ ⋃ j ∈ J', V j = univ := by
  classical
  let N : Finset T × Finset T → Set (X T) := fun p => {y | ∀ t ∈ p.1, (y.1 t = true ↔ t ∈ p.2)}
  let P : Set (Finset T × Finset T) := {p | ∃ j, N p ⊆ V j}
  have hP : ∀ p : P, ∃ j, N p.1 ⊆ V j := fun p => p.2
  choose g hg using hP
  refine ⟨range g, ?_, ?_⟩
  · refine mk_range_le.trans ((mk_set_le P).trans ?_)
    rw [mk_prod]
    simp [mk_finset_of_infinite]
  · rw [eq_univ_iff_forall]
    intro x
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hc ▸ mem_univ x : x ∈ ⋃ j, V j)
    obtain ⟨F, hF⟩ := open_nbhd (hV j) hj
    have hp : (F, F.filter (fun t => x.1 t = true)) ∈ P := by
      refine ⟨j, fun y hy => hF y fun t ht => ?_⟩
      have := hy t ht
      simp only [Finset.mem_filter, ht, true_and] at this
      exact Bool.eq_iff_iff.2 this
    refine mem_iUnion₂.2 ⟨g ⟨_, hp⟩, mem_range_self _, hg ⟨_, hp⟩ ?_⟩
    intro t ht
    have ht' : t ∈ F := ht
    simp [ht']

lemma split {ι : Type} [LinearOrder ι] (hι : ∀ s : Set ι, s.Countable → BddAbove s)
    {J : Set ι} (hJ : ¬ BddAbove J) (A : ℕ → Set ι) (hA : J ⊆ ⋃ n, A n) :
    ∃ n, ¬ BddAbove (J ∩ A n) := by
  by_contra h
  push Not at h
  choose b hb using h
  obtain ⟨B, hB⟩ := hι (range b) (countable_range b)
  refine hJ ⟨B, fun j hj => ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hA hj)
  exact (hb n ⟨hj, hn⟩).trans (hB (mem_range_self n))

def CC (T : Type) : Prop := ∃ c : ℕ → Cardinal.{0}, (∀ n, c n < #T) ∧ ∀ μ < #T, ∃ n, μ < c n

lemma cc_sets {T : Type} (c : ℕ → Cardinal.{0}) (h2 : ∀ μ < #T, ∃ n, μ < c n) :
    ∃ A : ℕ → Set T, (∀ n, #(A n) ≤ c n) ∧ ⋃ n, A n = univ := by
  have h : #T ≤ #(Σ n, (c n).out) := by
    by_contra h
    push Not at h
    obtain ⟨n, hn⟩ := h2 _ h
    rw [mk_sigma] at hn
    simp only [mk_out] at hn
    exact absurd hn (not_lt.2 (le_sum c n))
  obtain ⟨e⟩ := h
  refine ⟨fun n => {t | (e t).1 = n}, fun n => ?_, ?_⟩
  · have : ∃ f : {t | (e t).1 = n} → (c n).out, Function.Injective f := by
      refine ⟨fun t => cast (congrArg (fun k => (c k).out) t.2) (e t.1).2, ?_⟩
      intro t s h
      apply Subtype.ext
      apply e.injective
      refine Sigma.ext (t.2.trans s.2.symm) ?_
      exact ((cast_heq _ _).symm.trans (heq_of_eq h)).trans (cast_heq _ _)
    obtain ⟨f, hf⟩ := this
    simpa using mk_le_of_injective hf
  · exact eq_univ_iff_forall.2 fun t => mem_iUnion.2 ⟨(e t).1, rfl⟩

lemma compactK {T : Type} (E : Set T) (hE : #E < #T) :
    IsCompact {x : X T | ∀ t, t ∉ E → x.1 t = false} := by
  have hind : Topology.IsInducing (Subtype.val : X T → (T → Bool)) := Topology.IsInducing.subtypeVal
  rw [hind.isCompact_iff]
  have : Subtype.val '' {x : X T | ∀ t, t ∉ E → x.1 t = false} =
      {x : T → Bool | ∀ t, t ∉ E → x t = false} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨⟨x, lt_of_le_of_lt (mk_le_mk_of_subset ?_) hE⟩, hx, rfl⟩
      intro t ht
      by_contra h
      have := hx t h
      simp_all
  rw [this]
  apply IsClosed.isCompact
  simp only [ofPred_forall]
  exact isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply t) continuous_const

lemma linlin_X {T : Type} [Infinite T] (hT : CC T) : LinLin (X T) := by
  intro ι _ hι V hmono hV hcov
  obtain ⟨c, h1, h2⟩ := hT
  obtain ⟨A, hA, hAu⟩ := cc_sets c h2
  obtain ⟨J, hJ, hJc⟩ := weight V hV hcov
  by_cases hb : BddAbove J
  · obtain ⟨i, hi⟩ := hb
    refine ⟨i, eq_univ_iff_forall.2 fun x => ?_⟩
    obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 (hJc ▸ mem_univ x : x ∈ ⋃ j ∈ J, V j)
    exact hmono (hi hj) hx
  by_contra hne
  push Not at hne
  have hne' : ∀ i, ∃ x, x ∉ V i := fun i => by
    by_contra h
    push Not at h
    exact hne i (eq_univ_iff_forall.2 h)
  choose x hx using hne'
  obtain ⟨e⟩ := hJ
  obtain ⟨n, hn⟩ := split hι hb (fun n => {i | ∃ h : i ∈ J, e ⟨i, h⟩ ∈ A n}) (by
    intro i hi
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hAu ▸ mem_univ (e ⟨i, hi⟩) : _ ∈ ⋃ n, A n)
    exact mem_iUnion.2 ⟨n, hi, hn⟩)
  obtain ⟨m, hm⟩ := split hι hn (fun m => {i | #{t | (x i).1 t = true} ≤ c m}) (by
    intro i _
    obtain ⟨m, hm⟩ := h2 _ (x i).2
    exact mem_iUnion.2 ⟨m, hm.le⟩)
  set J' := (J ∩ {i | ∃ h : i ∈ J, e ⟨i, h⟩ ∈ A n}) ∩ {i | #{t | (x i).1 t = true} ≤ c m} with hJ'
  have hJ'c : #J' ≤ c n := by
    refine le_trans ?_ (hA n)
    refine mk_le_of_injective (f := fun i : J' => (⟨e ⟨i.1, i.2.1.1⟩, i.2.1.2.2⟩ : A n)) ?_
    intro a b hab
    have := congrArg Subtype.val hab
    have := e.injective this
    exact Subtype.ext (by simpa using this)
  have hE : #(⋃ i ∈ J', {t | (x i).1 t = true} : Set T) < #T := by
    refine lt_of_le_of_lt (mk_biUnion_le _ _) ?_
    refine mul_lt_of_lt (infinite_iff.1 inferInstance) (hJ'c.trans_lt (h1 n)) ?_
    exact lt_of_le_of_lt (ciSup_le' fun i => i.2.2) (h1 m)
  obtain ⟨j0, hj0⟩ : J'.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    obtain ⟨b, _⟩ := hι ∅ countable_empty
    apply hm
    rw [h]
    exact ⟨b, by simp⟩
  have : Nonempty ι := ⟨j0⟩
  obtain ⟨i, hi⟩ := (compactK _ hE).elim_directed_cover V hV (by rw [hcov]; exact subset_univ _)
    (hmono.directed_le)
  have : ∃ j ∈ J', i < j := by
    by_contra h
    push Not at h
    exact hm ⟨i, h⟩
  obtain ⟨j, hj, hij⟩ := this
  refine hx j (hmono hij.le (hi ?_))
  intro t ht
  by_contra h
  exact ht (mem_iUnion₂.2 ⟨j, hj, by simpa using h⟩)

lemma cof_of_linlin {Y : Type} [TopologicalSpace Y] (hY : LinLin Y) (C : Set (Set Y))
    (hC : ∀ U ∈ C, IsOpen U) (hcov : ⋃₀ C = univ) :
    ∃ S ⊆ C, ⋃₀ S = univ ∧ (#S).ord.cof ≤ ℵ₀ := by
  let M : Set Cardinal := {m | ∃ S ⊆ C, ⋃₀ S = univ ∧ #S = m}
  have hM : M.Nonempty := ⟨_, C, Subset.rfl, hcov, rfl⟩
  obtain ⟨S, hSC, hS, hm⟩ := csInf_mem hM
  refine ⟨S, hSC, hS, ?_⟩
  by_contra hcof
  push Not at hcof
  have hcard : #(#S).ord.ToType = #S := by simp
  obtain ⟨e⟩ := Cardinal.eq.1 hcard
  have hcof' : ℵ₀ < Order.cof (#S).ord.ToType := by simpa using hcof
  obtain ⟨i, hi⟩ := hY (#S).ord.ToType (by
    intro s hs
    by_contra hb
    have hcf : IsCofinal s := by
      intro a
      by_contra h
      push Not at h
      exact hb ⟨a, fun b hbs => (h b hbs).le⟩
    have := (Order.cof_le hcf).trans hs.le_aleph0
    exact absurd hcof' (not_lt.2 this)) (fun i => ⋃ j ∈ Iic i, (e j).1)
    (fun a b hab => biUnion_subset_biUnion_left (Iic_subset_Iic.2 hab))
    (fun i => isOpen_biUnion fun j _ => hC _ (hSC (e j).2))
    (by
      rw [eq_univ_iff_forall]
      intro y
      obtain ⟨U, hU, hy⟩ := (hS ▸ mem_univ y : y ∈ ⋃₀ S)
      refine mem_iUnion.2 ⟨e.symm ⟨U, hU⟩, mem_iUnion₂.2 ⟨e.symm ⟨U, hU⟩, mem_Iic.2 le_rfl, ?_⟩⟩
      simpa using hy)
  have hmem : #((fun j => (e j).1) '' Iic i) ∈ M := by
    refine ⟨_, ?_, ?_, rfl⟩
    · rintro _ ⟨j, _, rfl⟩
      exact hSC (e j).2
    · rw [sUnion_image]; exact hi
  have h1 : #S ≤ #((fun j => (e j).1) '' Iic i) := hm.le.trans (csInf_le' hmem)
  have h2 : #((fun j => (e j).1) '' Iic i) < #S := by
    refine lt_of_le_of_lt mk_image_le ?_
    have hinf : ℵ₀ ≤ #S := by
      exact hcof.le.trans (Ordinal.cof_ord_le _)
    have h3 : #(Iio i) < #S := mk_Iio_toType_ord_lt i
    rw [← Iio_insert]
    refine lt_of_le_of_lt mk_insert_le ?_
    exact add_lt_of_lt hinf h3 (one_lt_aleph0.trans_le hinf)
  exact absurd h1 (not_le.2 h2)

/-- one-point Lindelofication of the disjoint sum -/
def Y {I : Type} (T : I → Type) : Type := Option (Σ i, X (T i))

def Y.inf {I : Type} (T : I → Type) : Y T := none
def Y.pt {I : Type} {T : I → Type} (i : I) (x : X (T i)) : Y T := some ⟨i, x⟩

lemma Y.cases {I : Type} {T : I → Type} (y : Y T) : y = Y.inf T ∨ ∃ i x, y = Y.pt i x := by
  rcases y with _ | ⟨i, x⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i, x, rfl⟩

lemma Y.pt_ne {I : Type} {T : I → Type} (i : I) (x : X (T i)) : Y.inf T ≠ Y.pt i x := by
  intro h
  cases h

lemma Y.pt_inj {I : Type} {T : I → Type} {i j : I} {x : X (T i)} {y : X (T j)}
    (h : (Y.pt i x : Y T) = Y.pt j y) : ∃ h : i = j, h ▸ x = y := by
  cases h
  exact ⟨rfl, rfl⟩

instance {I : Type} (T : I → Type) : TopologicalSpace (Y T) where
  IsOpen U := (∀ i, IsOpen {x : X (T i) | Y.pt i x ∈ U}) ∧
    (Y.inf T ∈ U → {i | ¬ ∀ x : X (T i), Y.pt i x ∈ U}.Countable)
  isOpen_univ := by simp
  isOpen_inter U V hU hV := by
    refine ⟨fun i => (hU.1 i).inter (hV.1 i), fun h => ?_⟩
    refine ((hU.2 h.1).union (hV.2 h.2)).mono ?_
    intro i hi
    by_contra h'
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h'
    exact hi fun x => ⟨h'.1 x, h'.2 x⟩
  isOpen_sUnion S hS := by
    refine ⟨fun i => ?_, fun h => ?_⟩
    · have : {x : X (T i) | Y.pt i x ∈ ⋃₀ S} = ⋃ U ∈ S, {x : X (T i) | Y.pt i x ∈ U} := by
        ext x
        simp
      rw [this]
      exact isOpen_biUnion fun U hU => (hS U hU).1 i
    · obtain ⟨U, hU, hi⟩ := h
      refine ((hS U hU).2 hi).mono ?_
      intro i hi h'
      exact hi fun x => ⟨U, hU, h' x⟩

lemma isOpen_Y {I : Type} {T : I → Type} {U : Set (Y T)} :
    IsOpen U ↔ (∀ i, IsOpen {x : X (T i) | Y.pt i x ∈ U}) ∧
    (Y.inf T ∈ U → {i | ¬ ∀ x : X (T i), Y.pt i x ∈ U}.Countable) := Iff.rfl

def sl {I : Type} {T : I → Type} (i : I) (U : Set (X (T i))) : Set (Y T) := Y.pt i '' U

lemma open_sl {I : Type} {T : I → Type} (i : I) {U : Set (X (T i))} (hU : IsOpen U) :
    IsOpen (sl i U : Set (Y T)) := by
  refine isOpen_Y.2 ⟨fun j => ?_, ?_⟩
  · by_cases h : i = j
    · subst h
      convert hU using 1
      ext x
      constructor
      · rintro ⟨y, hy, h⟩
        obtain ⟨_, h⟩ := Y.pt_inj h
        exact h ▸ hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    · convert isOpen_empty using 1
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨y, hy, h'⟩
      exact h (Y.pt_inj h').1
  · rintro ⟨y, hy, h⟩
    exact absurd h.symm (Y.pt_ne i y)

lemma open_co {I : Type} {T : I → Type} (i : I) :
    IsOpen ((sl i univ)ᶜ : Set (Y T)) := by
  refine isOpen_Y.2 ⟨fun j => ?_, fun _ => ?_⟩
  · by_cases h : i = j
    · subst h
      convert isOpen_empty using 1
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, mem_compl_iff, not_not]
      exact ⟨x, trivial, rfl⟩
    · convert isOpen_univ using 1
      ext x
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      rintro ⟨y, hy, h'⟩
      exact h (Y.pt_inj h').1
  · refine (countable_singleton i).mono ?_
    intro j hj
    by_contra h
    refine hj fun x => ?_
    rintro ⟨y, hy, h'⟩
    exact h (Y.pt_inj h').1.symm

instance {I : Type} (T : I → Type) : T2Space (Y T) := by
  refine ⟨fun a b hab => ?_⟩
  rcases Y.cases a with rfl | ⟨i, x, rfl⟩
  · rcases Y.cases b with rfl | ⟨j, y, rfl⟩
    · exact absurd rfl hab
    · refine ⟨_, _, open_co j, open_sl j isOpen_univ, ?_, ⟨y, trivial, rfl⟩,
        disjoint_compl_left⟩
      rintro ⟨z, _, h⟩
      exact Y.pt_ne _ _ h.symm
  · rcases Y.cases b with rfl | ⟨j, y, rfl⟩
    · refine ⟨_, _, open_sl i isOpen_univ, open_co i, ⟨x, trivial, rfl⟩, ?_,
        disjoint_compl_right⟩
      rintro ⟨z, _, h⟩
      exact Y.pt_ne _ _ h.symm
    · by_cases h : i = j
      · subst h
        have hxy : x ≠ y := fun h => hab (h ▸ rfl)
        obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := t2_separation hxy
        refine ⟨_, _, open_sl i hU, open_sl i hV, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, ?_⟩
        rw [Set.disjoint_left]
        rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
        obtain ⟨_, h⟩ := Y.pt_inj h
        exact Set.disjoint_left.1 hd hz (h ▸ hw)
      · refine ⟨_, _, open_sl i isOpen_univ, open_co i, ⟨x, trivial, rfl⟩, ?_,
          disjoint_compl_right⟩
        rintro ⟨z, _, h'⟩
        exact h (Y.pt_inj h').1

lemma linlin_Y {I : Type} {T : I → Type} (hT : ∀ i, LinLin (X (T i))) : LinLin (Y T) := by
  intro ι _ hι V hmono hV hcov
  have key : ∀ i, ∃ j, ∀ x : X (T i), Y.pt i x ∈ V j := by
    intro i
    obtain ⟨j, hj⟩ := hT i ι hι (fun j => {x | Y.pt i x ∈ V j}) (fun a b hab x hx => hmono hab hx)
      (fun j => (isOpen_Y.1 (hV j)).1 i) (by
        refine eq_univ_iff_forall.2 fun x => ?_
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov ▸ mem_univ (Y.pt i x) : _ ∈ ⋃ j, V j)
        exact mem_iUnion.2 ⟨j, hj⟩)
    exact ⟨j, fun x => eq_univ_iff_forall.1 hj x⟩
  choose g hg using key
  obtain ⟨j0, hj0⟩ := mem_iUnion.1 (hcov ▸ mem_univ (Y.inf T) : _ ∈ ⋃ j, V j)
  have hcount := (isOpen_Y.1 (hV j0)).2 hj0
  obtain ⟨B, hB⟩ := hι (insert j0 (g '' _)) ((hcount.image g).insert j0)
  refine ⟨B, eq_univ_iff_forall.2 fun y => ?_⟩
  rcases Y.cases y with rfl | ⟨i, x, rfl⟩
  · exact hmono (hB (mem_insert _ _)) hj0
  · by_cases h : ∀ x : X (T i), Y.pt i x ∈ V j0
    · exact hmono (hB (mem_insert _ _)) (h x)
    · exact hmono (hB (mem_insert_of_mem _ ⟨i, h, rfl⟩)) (hg i x)

lemma upper {I : Type} {T : I → Type} [∀ i, Infinite (T i)] {κ : Cardinal.{0}} (h0 : ℵ₀ ≤ κ)
    (hI : #I ≤ κ) (hTκ : ∀ i, #(T i) ≤ κ) (C : Set (Set (Y T)))
    (hC : ∀ U ∈ C, IsOpen U) (hcov : ⋃₀ C = univ) :
    ∃ S ⊆ C, ⋃₀ S = univ ∧ #S ≤ κ := by
  have key : ∀ i, ∃ J' : Set C, #J' ≤ #(T i) ∧ ⋃ j ∈ J', {x : X (T i) | Y.pt i x ∈ j.1} = univ := by
    intro i
    refine weight (fun j : C => {x : X (T i) | Y.pt i x ∈ j.1})
      (fun j => (isOpen_Y.1 (hC _ j.2)).1 i) ?_
    refine eq_univ_iff_forall.2 fun x => ?_
    obtain ⟨U, hU, hx⟩ := (hcov ▸ mem_univ (Y.pt i x) : _ ∈ ⋃₀ C)
    exact mem_iUnion.2 ⟨⟨U, hU⟩, hx⟩
  choose J hJ hJc using key
  obtain ⟨U0, hU0, hinf⟩ := (hcov ▸ mem_univ (Y.inf T) : _ ∈ ⋃₀ C)
  refine ⟨insert U0 (⋃ i, Subtype.val '' J i), ?_, ?_, ?_⟩
  · rintro U (rfl | hU)
    · exact hU0
    · obtain ⟨i, j, _, rfl⟩ := mem_iUnion.1 hU
      exact j.2
  · refine eq_univ_iff_forall.2 fun y => ?_
    rcases Y.cases y with rfl | ⟨i, x, rfl⟩
    · exact ⟨U0, mem_insert _ _, hinf⟩
    · obtain ⟨j, hj, hx⟩ := mem_iUnion₂.1 (hJc i ▸ mem_univ x :
        x ∈ ⋃ j ∈ J i, {x : X (T i) | Y.pt i x ∈ j.1})
      exact ⟨j.1, mem_insert_of_mem _ (mem_iUnion.2 ⟨i, j, hj, rfl⟩), hx⟩
  · refine mk_insert_le.trans (add_le_of_le h0 ?_ (one_le_aleph0.trans h0))
    refine (mk_iUnion_le _).trans (mul_le_of_le h0 hI ?_)
    exact ciSup_le' fun i => mk_image_le.trans ((hJ i).trans (hTκ i))

lemma lower {I : Type} {T : I → Type} [∀ i, Infinite (T i)] {μ : Cardinal.{0}}
    (h : ∀ C : Set (Set (Y T)), (∀ U ∈ C, IsOpen U) → ⋃₀ C = univ →
      ∃ S ⊆ C, ⋃₀ S = univ ∧ #S ≤ μ) (i : I) : #(T i) ≤ μ := by
  classical
  by_contra hlt
  push Not at hlt
  let U : T i → Set (Y T) := fun t => sl i {x | x.1 t = false}
  have hsing : ∀ B : Set (T i), #B < #(T i) → ∃ x : X (T i), ∀ t, x.1 t = true ↔ t ∈ B := by
    intro B hB
    refine ⟨⟨fun t => decide (t ∈ B), ?_⟩, fun t => by simp⟩
    simpa using hB
  have hmemU : ∀ (x : X (T i)) t, Y.pt i x ∈ U t ↔ x.1 t = false := by
    intro x t
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨_, h⟩ := Y.pt_inj h
      exact h ▸ hy
    · intro h
      exact ⟨x, h, rfl⟩
  have hinj : Function.Injective U := by
    intro s t hst
    obtain ⟨x, hx⟩ := hsing {s} (by
      rw [mk_singleton]; exact one_lt_aleph0.trans_le (aleph0_le_mk _))
    by_contra hne
    have h1 : Y.pt i x ∈ U t := (hmemU x t).2 (by
      have := (hx t).not.2 (fun h : t = s => hne h.symm)
      simpa using this)
    rw [← hst, hmemU] at h1
    have := (hx s).2 rfl
    simp [h1] at this
  obtain ⟨S, hS, hSc, hSμ⟩ := h (insert (sl i univ)ᶜ (range U)) (by
    rintro V (rfl | ⟨t, rfl⟩)
    · exact open_co i
    · refine open_sl i ?_
      have hct : Continuous fun x : X (T i) => x.1 t :=
        (continuous_apply t).comp continuous_subtype_val
      exact (isOpen_discrete ({false} : Set Bool)).preimage hct) (by
    refine eq_univ_iff_forall.2 fun y => ?_
    by_cases hy : y ∈ sl i univ
    · obtain ⟨x, _, rfl⟩ := hy
      obtain ⟨t, ht⟩ : ∃ t, x.1 t = false := by
        by_contra h
        push Not at h
        have h2 := x.2
        have : {t | x.1 t = true} = univ := eq_univ_iff_forall.2 fun t => by simpa using h t
        rw [this, mk_univ] at h2
        exact lt_irrefl _ h2
      exact ⟨U t, mem_insert_of_mem _ ⟨t, rfl⟩, (hmemU x t).2 ht⟩
    · exact ⟨_, mem_insert _ _, hy⟩)
  let B : Set (T i) := {t | U t ∈ S}
  have hB : #B ≤ μ := by
    refine le_trans ?_ hSμ
    refine mk_le_of_injective (f := fun t : B => (⟨U t.1, t.2⟩ : S)) ?_
    intro a b hab
    exact Subtype.ext (hinj (congrArg Subtype.val hab))
  obtain ⟨x, hx⟩ := hsing B (hB.trans_lt hlt)
  obtain ⟨V, hV, hxV⟩ := (hSc ▸ mem_univ (Y.pt i x) : _ ∈ ⋃₀ S)
  rcases hS hV with rfl | ⟨t, rfl⟩
  · exact hxV ⟨x, trivial, rfl⟩
  · have h1 := (hmemU x t).1 hxV
    have h2 := (hx t).2 hV
    simp [h1] at h2

lemma cc_aleph (o : Ordinal.{0}) {T : Type} (hT : #T = ℵ_ (o + Ordinal.omega0)) : CC T := by
  have hlim : Order.IsSuccLimit (o + Ordinal.omega0) := Ordinal.isSuccLimit_add o Ordinal.isSuccLimit_omega0
  refine ⟨fun n => ℵ_ (o + n), fun n => ?_, fun μ hμ => ?_⟩
  · rw [hT, aleph_lt_aleph]
    exact (add_lt_add_iff_left o).2 (Ordinal.natCast_lt_omega0 n)
  · rw [hT, aleph_limit hlim] at hμ
    obtain ⟨⟨a, ha⟩, hμa⟩ := exists_lt_of_lt_ciSup' hμ
    have ha' : a < o + Ordinal.omega0 := ha
    obtain ⟨b, hb, hab⟩ := (Ordinal.lt_add_iff Ordinal.omega0_ne_zero).1 ha'
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hb
    exact ⟨n, hμa.trans_le (aleph_le_aleph.2 hab)⟩

theorem final : ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧
    (∀ C : Set (Set X), (∀ U ∈ C, IsOpen U) → ⋃₀ C = Set.univ →
      ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ (Cardinal.mk S).ord.cof ≤ Cardinal.aleph0) ∧
    Cardinal.aleph0 < (sInf {κ : Cardinal | ∀ C : Set (Set X), (∀ U ∈ C, IsOpen U) →
      ⋃₀ C = Set.univ → ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ Cardinal.mk S ≤ κ}).ord.cof := by
  let w : Ordinal.{0} := Ordinal.omega 1
  have hwlim : Order.IsSuccLimit w := isSuccLimit_omega 1
  let T : w.ToType → Type := fun i => (ℵ_ ((i : Ordinal) + Ordinal.omega0)).out
  have hT : ∀ i, #(T i) = ℵ_ ((i : Ordinal) + Ordinal.omega0) := fun i => mk_out _
  have hinf : ∀ i, Infinite (T i) := fun i => infinite_iff.2 (by rw [hT]; exact aleph0_le_aleph _)
  have hww : Ordinal.omega0 < w := by simp [w]
  have hlt : ∀ i : w.ToType, (i : Ordinal) + Ordinal.omega0 < w := fun i =>
    Ordinal.isPrincipal_add_omega 1 (Ordinal.ToType.toOrd i).2 hww
  refine ⟨Y T, inferInstance, inferInstance, ?_, ?_⟩
  · exact cof_of_linlin (linlin_Y fun i => linlin_X (cc_aleph _ (hT i)))
  have hκ : sInf {κ : Cardinal | ∀ C : Set (Set (Y T)), (∀ U ∈ C, IsOpen U) →
      ⋃₀ C = Set.univ → ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ Cardinal.mk S ≤ κ} = ℵ_ w := by
    have hup : ℵ_ w ∈ {κ : Cardinal | ∀ C : Set (Set (Y T)), (∀ U ∈ C, IsOpen U) →
      ⋃₀ C = Set.univ → ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ Cardinal.mk S ≤ κ} := by
      refine upper (aleph0_le_aleph _) ?_ fun i => ?_
      · rw [mk_toType]
        have h1 : (1 : Ordinal.{0}) ≤ w := Ordinal.one_lt_omega0.le.trans hww.le
        have h2 : w.card = ℵ_ 1 := by simp [w]
        rw [h2]
        exact aleph_le_aleph.2 h1
      · rw [hT]
        exact aleph_le_aleph.2 (hlt i).le
    refine le_antisymm (csInf_le' hup) ?_
    have hmem := csInf_mem ⟨_, hup⟩
    have hlow := lower hmem
    rw [aleph_limit hwlim]
    refine ciSup_le' fun a => ?_
    refine le_trans ?_ (hlow (Ordinal.ToType.mk a))
    rw [hT]
    refine aleph_le_aleph.2 ?_
    simp [Ordinal.ToType.toOrd]
  rw [hκ, ord_aleph, Ordinal.cof_omega hwlim]
  rw [show w = Ordinal.omega 1 from rfl, cof_omega_one]
  exact aleph0_lt_aleph_one

end OMA.LL

theorem OMA.solution : type_of% @OMA.S_mo_140312_c2.main := by
  exact OMA.LL.final
