import OMAStatements.S_mo_173146_c2
import Mathlib

open Set Function

namespace P173146

open OMA.S_mo_173146_c2

/-- In a countable compact Hausdorff space every point has a base of clopen neighbourhoods. -/
theorem exists_clopen {X : Type} [TopologicalSpace X] [Countable X] [CompactSpace X] [T2Space X]
    {x : X} {W : Set X} (hW : IsOpen W) (hx : x ∈ W) :
    ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ U ⊆ W := by
  obtain ⟨f, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := x)) hW.isClosed_compl
    (by rw [Set.disjoint_singleton_left]; exact fun h => h hx)
  have hc : (range f).Countable := countable_range f
  obtain ⟨c, hc1, hc2⟩ := (hc.dense_compl ℝ).exists_between (zero_lt_one (α := ℝ))
  have hne : ∀ y, f y ≠ c := fun y hy => hc1 ⟨y, hy⟩
  have heq : {y | f y < c} = {y | f y ≤ c} := by
    ext y
    rw [mem_setOf_eq, mem_setOf_eq]
    exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h (hne y)⟩
  refine ⟨{y | f y < c}, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [heq]
    exact isClosed_le f.continuous continuous_const
  · exact isOpen_lt f.continuous continuous_const
  · have : f x = 0 := h0 (mem_singleton x)
    change f x < c
    rw [this]
    exact hc2.1
  · intro y hy
    by_contra hyW
    have : f y = 1 := h1 hyW
    have hy' : f y < c := hy
    rw [this] at hy'
    exact absurd hc2.2 (not_lt.2 hy'.le)

theorem rank_restrict {X : Type} [TopologicalSpace X] {r : X → Ordinal.{0}} (hr : IsCBRank r)
    {U : Set X} (hU : IsOpen U) : IsCBRank (fun x : U => r x) := by
  intro x β
  constructor
  · intro h W hW hxW
    obtain ⟨y, ⟨y', hy', rfl⟩, hne, hle⟩ := (hr x β).1 h (Subtype.val '' W)
      (hU.isOpenMap_subtype_val W hW) ⟨x, hxW, rfl⟩
    exact ⟨y', hy', fun h => hne (by rw [h]), hle⟩
  · intro h
    refine (hr x β).2 fun O hO hxO => ?_
    obtain ⟨y, hy, hne, hle⟩ := h (Subtype.val ⁻¹' O) (hO.preimage continuous_subtype_val) hxO
    exact ⟨y, hy, fun h => hne (Subtype.ext h), hle⟩

theorem local_peak {X : Type} [TopologicalSpace X] [Countable X] [CompactSpace X] [T2Space X]
    {r : X → Ordinal.{0}} (hr : IsCBRank r) {A : Set X} (hA : IsClopen A) {p x : X}
    (hxA : x ∉ A) (hxp : x ≠ p) :
    ∃ U : Set X, IsClopen U ∧ Disjoint U A ∧ p ∉ U ∧ Peak r U (r x) x := by
  have h1 : ¬ ∀ U : Set X, IsOpen U → x ∈ U → ∃ y ∈ U, y ≠ x ∧ r x ≤ r y :=
    fun h => lt_irrefl _ ((hr x (r x)).2 h)
  push Not at h1
  obtain ⟨O, hO, hxO, hlt⟩ := h1
  obtain ⟨U, hU, hxU, hsub⟩ := exists_clopen (x := x) (W := O ∩ (Aᶜ ∩ {p}ᶜ))
    (hO.inter (hA.1.isOpen_compl.inter isClosed_singleton.isOpen_compl)) ⟨hxO, hxA, hxp⟩
  refine ⟨U, hU, ?_, ?_, hxU, rfl, fun y hy hne => hlt y (hsub hy).1 hne⟩
  · exact Set.disjoint_left.2 fun y hy hyA => (hsub hy).2.1 hyA
  · exact fun h => (hsub h).2.2 rfl

theorem exact_rank {X : Type} [TopologicalSpace X] [T2Space X]
    {r : X → Ordinal.{0}} (hr : IsCBRank r) {q : X} {W : Set X} (hW : IsOpen W) (hq : q ∈ W)
    {β : Ordinal.{0}} (hβ : β < r q) : ∃ y ∈ W, y ≠ q ∧ r y = β := by
  let S : Set Ordinal.{0} := {γ | ∃ y ∈ W, y ≠ q ∧ β ≤ r y ∧ r y = γ}
  have hS : S.Nonempty := by
    obtain ⟨y, hy, hne, hle⟩ := (hr q β).1 hβ W hW hq
    exact ⟨r y, y, hy, hne, hle, rfl⟩
  obtain ⟨y, hy, hne, hle, hry⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{0})) S hS
  refine ⟨y, hy, hne, ?_⟩
  by_contra hcon
  have hlt : β < r y := lt_of_le_of_ne hle (Ne.symm hcon)
  have h1 : ¬ ∀ U : Set X, IsOpen U → y ∈ U → ∃ z ∈ U, z ≠ y ∧ r y ≤ r z :=
    fun h => lt_irrefl _ ((hr y (r y)).2 h)
  push Not at h1
  obtain ⟨O, hO, hyO, hO2⟩ := h1
  obtain ⟨z, ⟨hzO, hzW, hzq⟩, hzy, hzle⟩ := (hr y β).1 hlt (O ∩ (W ∩ {q}ᶜ))
    (hO.inter (hW.inter isClosed_singleton.isOpen_compl)) ⟨hyO, hy, hne⟩
  have h2 : r z < r y := hO2 z hzO hzy
  rw [hry] at h2
  exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{0})) S
    ⟨z, hzW, hzq, hzle, rfl⟩ h2

theorem match_peak {X : Type} [TopologicalSpace X] [Countable X] [CompactSpace X] [T2Space X]
    {r : X → Ordinal.{0}} (hr : IsCBRank r) {A : Set X} (hA : IsClopen A) {p : X}
    (hpA : p ∉ A) {β : Ordinal.{0}} (hβ : β < r p) :
    ∃ (U : Set X) (x : X), IsClopen U ∧ Disjoint U A ∧ p ∉ U ∧ Peak r U β x := by
  obtain ⟨y, hy, hne, hry⟩ := exact_rank hr hA.1.isOpen_compl hpA hβ
  obtain ⟨U, h1, h2, h3, h4⟩ := local_peak hr hA hy hne
  exact ⟨U, y, h1, h2, h3, hry ▸ h4⟩

theorem step {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Countable X] [Countable Y] [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    {r : X → Ordinal.{0}} {t : Y → Ordinal.{0}} {α : Ordinal.{0}} {p : X} {q : Y}
    (hr : IsCBRank r) (ht : IsCBRank t) (hp : Peak r univ α p) (hq : Peak t univ α q)
    (IH : ∀ β < α, ∀ (U : Set X) (V : Set Y) (x : X) (y : Y), IsClopen U → IsClopen V →
      Peak r U β x → Peak t V β y → ∃ f : U ≃ₜ V, ∀ x, t (f x) = r x)
    (A : Set X) (B : Set Y) (hA : IsClopen A) (hB : IsClopen B) (hpA : p ∉ A) (hqB : q ∉ B)
    (z : X ⊕ Y) :
    ∃ (U : Set X) (V : Set Y) (f : U ≃ₜ V), IsClopen U ∧ IsClopen V ∧ Disjoint U A ∧
      Disjoint V B ∧ p ∉ U ∧ q ∉ V ∧ (∀ x, t (f x) = r x) ∧
      Sum.elim (fun x => x = p ∨ x ∈ A ∨ x ∈ U) (fun y => y = q ∨ y ∈ B ∨ y ∈ V) z ∧
      (U = ∅ ∨ ∃ β < α, ∃ x y, Peak r U β x ∧ Peak t V β y ∧
        (z = Sum.inl x ∨ z = Sum.inr y)) := by
  have triv : Sum.elim (fun x => x = p ∨ x ∈ A) (fun y => y = q ∨ y ∈ B) z →
    ∃ (U : Set X) (V : Set Y) (f : U ≃ₜ V), IsClopen U ∧ IsClopen V ∧ Disjoint U A ∧
      Disjoint V B ∧ p ∉ U ∧ q ∉ V ∧ (∀ x, t (f x) = r x) ∧
      Sum.elim (fun x => x = p ∨ x ∈ A ∨ x ∈ U) (fun y => y = q ∨ y ∈ B ∨ y ∈ V) z ∧
      (U = ∅ ∨ ∃ β < α, ∃ x y, Peak r U β x ∧ Peak t V β y ∧
        (z = Sum.inl x ∨ z = Sum.inr y)) := by
    intro h
    refine ⟨∅, ∅, Homeomorph.empty, isClopen_empty, isClopen_empty, empty_disjoint _,
      empty_disjoint _, notMem_empty _, notMem_empty _, fun x => absurd x.2 (notMem_empty _),
      ?_, Or.inl rfl⟩
    rcases z with x | y
    · exact h.elim Or.inl fun h => Or.inr (Or.inl h)
    · exact h.elim Or.inl fun h => Or.inr (Or.inl h)
  rcases z with x | y
  · by_cases hxp : x = p
    · exact triv (Or.inl hxp)
    by_cases hxA : x ∈ A
    · exact triv (Or.inr hxA)
    have hlt : r x < α := hp.2.2 x (mem_univ _) hxp
    obtain ⟨U, hU, hUA, hpU, hPU⟩ := local_peak hr hA hxA hxp
    obtain ⟨V, y, hV, hVB, hqV, hPV⟩ := match_peak ht hB hqB (β := r x) (by rw [hq.2.1]; exact hlt)
    obtain ⟨f, hf⟩ := IH (r x) hlt U V x y hU hV hPU hPV
    exact ⟨U, V, f, hU, hV, hUA, hVB, hpU, hqV, hf, Or.inr (Or.inr hPU.1),
      Or.inr ⟨r x, hlt, x, y, hPU, hPV, Or.inl rfl⟩⟩
  · by_cases hyq : y = q
    · exact triv (Or.inl hyq)
    by_cases hyB : y ∈ B
    · exact triv (Or.inr hyB)
    have hlt : t y < α := hq.2.2 y (mem_univ _) hyq
    obtain ⟨V, hV, hVB, hqV, hPV⟩ := local_peak ht hB hyB hyq
    obtain ⟨U, x, hU, hUA, hpU, hPU⟩ := match_peak hr hA hpA (β := t y) (by rw [hp.2.1]; exact hlt)
    obtain ⟨f, hf⟩ := IH (t y) hlt U V x y hU hV hPU hPV
    exact ⟨U, V, f, hU, hV, hUA, hVB, hpU, hqV, hf, Or.inr (Or.inr hPV.1),
      Or.inr ⟨t y, hlt, x, y, hPU, hPV, Or.inr rfl⟩⟩

/-- Gluing homeomorphisms of clopen pieces which exhaust the complement of one point. -/
theorem glue {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] {p : X} {q : Y}
    (U : ℕ → Set X) (V : ℕ → Set Y) (f : ∀ n, U n ≃ₜ V n)
    (hU : ∀ n, IsClopen (U n)) (hV : ∀ n, IsClopen (V n))
    (dU : Pairwise (Disjoint on U)) (dV : Pairwise (Disjoint on V))
    (cU : (⋃ n, U n) = {p}ᶜ) (cV : (⋃ n, V n) = {q}ᶜ) :
    ∃ e : X ≃ₜ Y, e p = q ∧ ∀ n (x : U n), e x = f n x := by
  classical
  have uU : ∀ m n x, x ∈ U m → x ∈ U n → m = n := by
    intro m n x h1 h2
    by_contra hne
    exact Set.disjoint_left.1 (dU hne) h1 h2
  have uV : ∀ m n x, x ∈ V m → x ∈ V n → m = n := by
    intro m n x h1 h2
    by_contra hne
    exact Set.disjoint_left.1 (dV hne) h1 h2
  have hpU : ∀ n, p ∉ U n := fun n h => by
    have : p ∈ ⋃ n, U n := mem_iUnion.2 ⟨n, h⟩
    rw [cU] at this
    exact this rfl
  have hqV : ∀ n, q ∉ V n := fun n h => by
    have : q ∈ ⋃ n, V n := mem_iUnion.2 ⟨n, h⟩
    rw [cV] at this
    exact this rfl
  have eU : ∀ x, x = p ∨ ∃ n, x ∈ U n := fun x => by
    by_cases h : x = p
    · exact Or.inl h
    · have : x ∈ ⋃ n, U n := by rw [cU]; exact h
      exact Or.inr (mem_iUnion.1 this)
  have eV : ∀ x, x = q ∨ ∃ n, x ∈ V n := fun x => by
    by_cases h : x = q
    · exact Or.inl h
    · have : x ∈ ⋃ n, V n := by rw [cV]; exact h
      exact Or.inr (mem_iUnion.1 this)
  obtain ⟨g, gp, gU⟩ : ∃ g : X → Y, g p = q ∧ ∀ n (x : U n), g x = f n x := by
    refine ⟨fun x => if h : ∃ n, x ∈ U n then (f h.choose ⟨x, h.choose_spec⟩ : Y) else q, ?_, ?_⟩
    · exact dif_neg fun ⟨n, h⟩ => hpU n h
    · intro n x
      have h : ∃ n, (x : X) ∈ U n := ⟨n, x.2⟩
      have key : ∀ m (hm : (x : X) ∈ U m), (f m ⟨x, hm⟩ : Y) = f n x := by
        intro m hm
        obtain rfl := uU m n x hm x.2
        rfl
      exact (dif_pos h).trans (key _ _)
  have gV : ∀ n x, x ∈ U n → g x ∈ V n := fun n x hx => by
    rw [gU n ⟨x, hx⟩]; exact (f n ⟨x, hx⟩).2
  have hinj : Injective g := by
    intro x y hxy
    rcases eU x with rfl | ⟨m, hm⟩ <;> rcases eU y with rfl | ⟨n, hn⟩
    · rfl
    · exact absurd (gV n y hn) (by rw [← hxy, gp]; exact hqV n)
    · exact absurd (gV m x hm) (by rw [hxy, gp]; exact hqV m)
    · obtain rfl := uV m n (g x) (gV m x hm) (by rw [hxy]; exact gV n y hn)
      rw [gU m ⟨x, hm⟩, gU m ⟨y, hn⟩] at hxy
      exact congrArg Subtype.val ((f m).injective (Subtype.ext hxy))
  have hsurj : Surjective g := by
    intro y
    rcases eV y with rfl | ⟨n, hn⟩
    · exact ⟨p, gp⟩
    · refine ⟨((f n).symm ⟨y, hn⟩ : U n), ?_⟩
      rw [gU n, (f n).apply_symm_apply]
  have hcont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases eU x with rfl | ⟨n, hn⟩
    · rw [continuousAt_def, gp]
      intro O hO
      obtain ⟨O', hsub, hO', hqO⟩ := mem_nhds_iff.1 hO
      obtain ⟨F, hF⟩ := hO'.isClosed_compl.isCompact.elim_finite_subcover V
        (fun n => (hV n).2) (by
          intro y hy
          rcases eV y with rfl | h
          · exact absurd hqO hy
          · exact mem_iUnion.2 h)
      have hcl : IsClosed (⋃ i ∈ F, U i) := isClosed_biUnion_finset fun i _ => (hU i).1
      have hx : x ∈ (⋃ i ∈ F, U i)ᶜ := by
        intro h
        simp only [mem_iUnion] at h
        obtain ⟨i, _, hi⟩ := h
        exact hpU i hi
      refine Filter.mem_of_superset (hcl.isOpen_compl.mem_nhds hx) ?_
      intro z hz
      refine hsub ?_
      by_contra hzO
      have h1 := hF hzO
      simp only [mem_iUnion] at h1
      obtain ⟨i, hiF, hi⟩ := h1
      rcases eU z with rfl | ⟨m, hm⟩
      · rw [gp] at hi
        exact hqV i hi
      · obtain rfl := uV m i (g z) (gV m z hm) hi
        refine hz ?_
        simp only [mem_iUnion]
        exact ⟨m, hiF, hm⟩
    · have hon : ContinuousOn g (U n) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : (U n).domRestrict g = fun x => ((f n x : V n) : Y) := by
          funext x
          exact gU n x
        rw [this]
        exact continuous_subtype_val.comp (f n).continuous
      exact hon.continuousAt ((hU n).2.mem_nhds hn)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hsurj⟩) hcont,
    gp, gU⟩

end P173146

open OMA.S_mo_173146_c2 P173146 in
theorem OMA.solution : type_of% @OMA.S_mo_173146_c2.main := by
  intro X Y _ _ _ _ _ _ _ _ r t α
  induction α using WellFoundedLT.induction generalizing X Y with
  | ind α ih =>
  intro p q hr ht hp hq s hs
  have IH : ∀ β < α, ∀ (U : Set X) (V : Set Y) (x : X) (y : Y), IsClopen U → IsClopen V →
      Peak r U β x → Peak t V β y → ∃ f : U ≃ₜ V, ∀ x, t (f x) = r x := by
    intro β hβ U V x y hU hV hx hy
    have : CompactSpace U := isCompact_iff_compactSpace.1 hU.1.isCompact
    have : CompactSpace V := isCompact_iff_compactSpace.1 hV.1.isCompact
    have : Nonempty (U ⊕ V) := ⟨Sum.inl ⟨x, hx.1⟩⟩
    obtain ⟨s', hs'⟩ := exists_surjective_nat (U ⊕ V)
    obtain ⟨e, -, -, -, -, he, -⟩ := ih β hβ U V (fun x => r x) (fun y => t y)
      ⟨x, hx.1⟩ ⟨y, hy.1⟩ (rank_restrict hr hU.2) (rank_restrict ht hV.2)
      ⟨mem_univ _, hx.2.1, fun z _ hz => hx.2.2 z z.2 fun h => hz (Subtype.ext h)⟩
      ⟨mem_univ _, hy.2.1, fun z _ hz => hy.2.2 z z.2 fun h => hz (Subtype.ext h)⟩ s' hs'
    exact ⟨e, he⟩
  choose U V f h1 h2 h3 h4 h5 h6 h7 h8 h9 using
    fun (S : {S : Set X × Set Y // IsClopen S.1 ∧ IsClopen S.2 ∧ p ∉ S.1 ∧ q ∉ S.2})
      (z : X ⊕ Y) => step hr ht hp hq IH S.1.1 S.1.2 S.2.1 S.2.2.1 S.2.2.2.1 S.2.2.2.2 z
  obtain ⟨S, hS0, hS⟩ : ∃ S : ℕ → {S : Set X × Set Y //
      IsClopen S.1 ∧ IsClopen S.2 ∧ p ∉ S.1 ∧ q ∉ S.2},
      (S 0).1 = (∅, ∅) ∧ ∀ n, (S (n + 1)).1 =
        ((S n).1.1 ∪ U (S n) (s n), (S n).1.2 ∪ V (S n) (s n)) :=
    ⟨fun n => Nat.rec ⟨(∅, ∅), isClopen_empty, isClopen_empty, notMem_empty _, notMem_empty _⟩
      (fun n S => ⟨(S.1.1 ∪ U S (s n), S.1.2 ∪ V S (s n)), S.2.1.union (h1 _ _),
        S.2.2.1.union (h2 _ _), fun h => h.elim S.2.2.2.1 (h5 _ _),
        fun h => h.elim S.2.2.2.2 (h6 _ _)⟩) n, rfl, fun n => rfl⟩
  have mX : ∀ n x, x ∈ (S n).1.1 ↔ ∃ i < n, x ∈ U (S i) (s i) := by
    intro n x
    induction n with
    | zero => rw [hS0]; simp
    | succ n ihn =>
      rw [hS]
      change x ∈ (S n).1.1 ∨ x ∈ U (S n) (s n) ↔ _
      rw [ihn]
      constructor
      · rintro (⟨i, hi, hx⟩ | hx)
        · exact ⟨i, by omega, hx⟩
        · exact ⟨n, by omega, hx⟩
      · rintro ⟨i, hi, hx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact Or.inl ⟨i, h, hx⟩
        · exact Or.inr hx
  have mY : ∀ n x, x ∈ (S n).1.2 ↔ ∃ i < n, x ∈ V (S i) (s i) := by
    intro n x
    induction n with
    | zero => rw [hS0]; simp
    | succ n ihn =>
      rw [hS]
      change x ∈ (S n).1.2 ∨ x ∈ V (S n) (s n) ↔ _
      rw [ihn]
      constructor
      · rintro (⟨i, hi, hx⟩ | hx)
        · exact ⟨i, by omega, hx⟩
        · exact ⟨n, by omega, hx⟩
      · rintro ⟨i, hi, hx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact Or.inl ⟨i, h, hx⟩
        · exact Or.inr hx
  have cov : ∀ n, Sum.elim (fun x => x = p ∨ ∃ i ≤ n, x ∈ U (S i) (s i))
      (fun y => y = q ∨ ∃ i ≤ n, y ∈ V (S i) (s i)) (s n) := by
    intro n
    have h := h8 (S n) (s n)
    have hX : ∀ x, x ∈ (S n).1.1 ∨ x ∈ U (S n) (s n) → ∃ i ≤ n, x ∈ U (S i) (s i) := by
      rintro x (hx | hx)
      · obtain ⟨i, hi, hx⟩ := (mX n x).1 hx
        exact ⟨i, hi.le, hx⟩
      · exact ⟨n, le_rfl, hx⟩
    have hY : ∀ x, x ∈ (S n).1.2 ∨ x ∈ V (S n) (s n) → ∃ i ≤ n, x ∈ V (S i) (s i) := by
      rintro x (hx | hx)
      · obtain ⟨i, hi, hx⟩ := (mY n x).1 hx
        exact ⟨i, hi.le, hx⟩
      · exact ⟨n, le_rfl, hx⟩
    have gen : ∀ z : X ⊕ Y,
        Sum.elim (fun x => x = p ∨ x ∈ (S n).1.1 ∨ x ∈ U (S n) (s n))
          (fun y => y = q ∨ y ∈ (S n).1.2 ∨ y ∈ V (S n) (s n)) z →
        Sum.elim (fun x => x = p ∨ ∃ i ≤ n, x ∈ U (S i) (s i))
          (fun y => y = q ∨ ∃ i ≤ n, y ∈ V (S i) (s i)) z := by
      rintro (x | y) hz
      · exact hz.imp_right (hX x)
      · exact hz.imp_right (hY y)
    exact gen _ h
  have dU : Pairwise (Disjoint on fun n => U (S n) (s n)) := by
    rw [pairwise_disjoint_on]
    intro m n hmn
    exact Set.disjoint_left.2 fun x hx hx' =>
      Set.disjoint_left.1 (h3 (S n) (s n)) hx' ((mX n x).2 ⟨m, hmn, hx⟩)
  have dV : Pairwise (Disjoint on fun n => V (S n) (s n)) := by
    rw [pairwise_disjoint_on]
    intro m n hmn
    exact Set.disjoint_left.2 fun x hx hx' =>
      Set.disjoint_left.1 (h4 (S n) (s n)) hx' ((mY n x).2 ⟨m, hmn, hx⟩)
  have cU : (⋃ n, U (S n) (s n)) = {p}ᶜ := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩ rfl
      exact h5 _ _ hn
    · intro hx
      obtain ⟨n, hn⟩ := hs (Sum.inl x)
      have h := cov n
      rw [hn] at h
      rcases h with h | ⟨i, _, hi⟩
      · exact absurd h hx
      · exact ⟨i, hi⟩
  have cV : (⋃ n, V (S n) (s n)) = {q}ᶜ := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩ rfl
      exact h6 _ _ hn
    · intro hx
      obtain ⟨n, hn⟩ := hs (Sum.inr x)
      have h := cov n
      rw [hn] at h
      rcases h with h | ⟨i, _, hi⟩
      · exact absurd h hx
      · exact ⟨i, hi⟩
  obtain ⟨e, ep, eU⟩ := glue (fun n => U (S n) (s n)) (fun n => V (S n) (s n))
    (fun n => f (S n) (s n)) (fun n => h1 _ _) (fun n => h2 _ _) dU dV cU cV
  refine ⟨e, fun n => U (S n) (s n), fun n => V (S n) (s n), fun n => f (S n) (s n),
    ep, ?_, eU, dU, dV, cU, cV, fun n => ⟨h1 _ _, h2 _ _, ?_, cov n, h9 _ _⟩⟩
  · intro x
    by_cases hx : x = p
    · rw [hx, ep, hq.2.1, hp.2.1]
    · have : x ∈ ⋃ n, U (S n) (s n) := by rw [cU]; exact hx
      obtain ⟨n, hn⟩ := mem_iUnion.1 this
      have h := eU n ⟨x, hn⟩
      have h' := h7 (S n) (s n) ⟨x, hn⟩
      change e x = _ at h
      rw [h]
      exact h'
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h := eU n ⟨x, hx⟩
      change e x = _ at h
      rw [h]
      exact (f (S n) (s n) ⟨x, hx⟩).2
    · intro hy
      refine ⟨((f (S n) (s n)).symm ⟨y, hy⟩ : U (S n) (s n)), Subtype.coe_prop _, ?_⟩
      rw [eU n, Homeomorph.apply_symm_apply]
