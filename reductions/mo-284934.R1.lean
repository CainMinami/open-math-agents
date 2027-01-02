import OMAStatements.S_mo_284934

-- Reduction mo-284934.R1 of Does the pointclass of universally Baire sets always have the uniformization property?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_284934_R1

open OMA.S_mo_284934

open Set

universe u

-- The pointclass G is tested using small families O of open sets. For any
-- prescribed index type K these families allow K-indexed unions. They
-- include the largest open missing any specified member. A set passes
-- when every continuous pullback agrees with a member of O on a countable
-- intersection of dense members. Every failure must be detectable for
-- each K while all sets in G pass the same test.
--
-- The three questions share this description so that each stands alone.
-- Below, compressed_tests proves the required separation for universal
-- Baireness on spaces of any universe size.

-- Seek closed sections in countably many pieces. The pieces may overlap.
-- The continuous-list case is handled below.
def H1 : Prop :=
  let passes := fun (Y : Type) (O : Set (Set Y)) (S : Set (ℝ × ℝ)) =>
    ∀ g : Y → ℝ × ℝ, (∀ U, IsOpen U → g ⁻¹' U ∈ O) →
      ∃ V ∈ O, ∃ D : ℕ → Set Y,
        (∀ n, D n ∈ O ∧ ∀ W ∈ O, W.Nonempty → (W ∩ D n).Nonempty) ∧
        ∀ y, (∀ n, y ∈ D n) → (g y ∈ S ↔ y ∈ V)
  ∀ G : Set (ℝ × ℝ) → Prop, (∀ S, G S → UniversallyBaire.{0} S) →
  (∀ S, IsClosed S → G S) → (∀ S T, G S → G T → G (S \ T)) →
  (∀ A : ℕ → Set (ℝ × ℝ), (∀ i, G (A i)) → G (⋃ i, A i)) →
  (∀ f : ℝ × ℝ → ℝ × ℝ, Continuous f → ∀ S, G S → G (f ⁻¹' S)) →
  (∀ (K : Type) (R : Set (ℝ × ℝ)), ¬ G R →
    ∃ (Y : Type) (O : Set (Set Y)), ∅ ∈ O ∧ univ ∈ O ∧
      (∀ U ∈ O, ∀ V ∈ O, U ∩ V ∈ O) ∧
      (∀ w : K → Set Y, (∀ k, w k ∈ O) → (⋃ k, w k) ∈ O) ∧
      (∀ U ∈ O, ∃ V ∈ O, V ⊆ Uᶜ ∧ ∀ W ∈ O, W ⊆ Uᶜ → W ⊆ V) ∧
      (∀ S, G S → passes Y O S) ∧ ¬ passes Y O R) →
  ∀ R : Set (ℝ × ℝ), G R →
    (∀ (x : ℝ) (r : ℚ), (x, (r : ℝ)) ∉ R) →
    (∀ g : ℕ → ℝ → ℝ, (∀ i, Continuous (g i)) →
      ∃ x : ℝ, ¬ IsClosed {y | (x, y) ∈ R} ∧ ∀ i, (x, g i x) ∉ R) →
    ∃ A : ℕ → Set (ℝ × ℝ),
      (∀ i, G (A i)) ∧
      (∀ i x, IsClosed {y | (x, y) ∈ A i}) ∧
      (∀ i, A i ⊆ R) ∧
      ∀ x : ℝ, (∃ y, (x, y) ∈ R) → ∃ i y, (x, y) ∈ A i

-- Keep only finitely many indices at each input, preserving compactness.
-- Here at least one piece has a nonregular availability test on the union.
def H2 : Prop :=
  let passes := fun (Y : Type) (O : Set (Set Y)) (S : Set (ℝ × ℝ)) =>
    ∀ g : Y → ℝ × ℝ, (∀ U, IsOpen U → g ⁻¹' U ∈ O) →
      ∃ V ∈ O, ∃ D : ℕ → Set Y,
        (∀ n, D n ∈ O ∧ ∀ W ∈ O, W.Nonempty → (W ∩ D n).Nonempty) ∧
        ∀ y, (∀ n, y ∈ D n) → (g y ∈ S ↔ y ∈ V)
  ∀ G : Set (ℝ × ℝ) → Prop, (∀ S, G S → UniversallyBaire.{0} S) →
  (∀ S, IsClosed S → G S) → (∀ S T, G S → G T → G (S \ T)) →
  (∀ A : ℕ → Set (ℝ × ℝ), (∀ i, G (A i)) → G (⋃ i, A i)) →
  (∀ f : ℝ × ℝ → ℝ × ℝ, Continuous f → ∀ S, G S → G (f ⁻¹' S)) →
  (∀ (K : Type) (R : Set (ℝ × ℝ)), ¬ G R →
    ∃ (Y : Type) (O : Set (Set Y)), ∅ ∈ O ∧ univ ∈ O ∧
      (∀ U ∈ O, ∀ V ∈ O, U ∩ V ∈ O) ∧
      (∀ w : K → Set Y, (∀ k, w k ∈ O) → (⋃ k, w k) ∈ O) ∧
      (∀ U ∈ O, ∃ V ∈ O, V ⊆ Uᶜ ∧ ∀ W ∈ O, W ⊆ Uᶜ → W ⊆ V) ∧
      (∀ S, G S → passes Y O S) ∧ ¬ passes Y O R) →
  ∀ A : ℕ → Set (ℝ × ℝ), (∀ i, G (A i)) →
    (∀ i x, IsCompact {y | (x, y) ∈ A i}) →
    (∃ j : ℕ, ¬ G
      {p : ℝ × ℝ | (∃ i, p ∈ A i) ∧ ∃ y, (p.1, y) ∈ A j}) →
    ∃ B : ℕ → Set (ℝ × ℝ),
      (∀ i, G (B i)) ∧
      (∀ i x, IsCompact {y | (x, y) ∈ B i}) ∧
      (∀ i, B i ⊆ A i) ∧
      (∀ x : ℝ, (∃ i y, (x, y) ∈ A i) → ∃ i y, (x, y) ∈ B i) ∧
      ∀ x : ℝ, {i | ∃ y, (x, y) ∈ B i}.Finite

-- Resolve one rational cut when neither half has a universally Baire
-- availability test relative to the given relation.
def H3 : Prop :=
  let passes := fun (Y : Type) (O : Set (Set Y)) (S : Set (ℝ × ℝ)) =>
    ∀ g : Y → ℝ × ℝ, (∀ U, IsOpen U → g ⁻¹' U ∈ O) →
      ∃ V ∈ O, ∃ D : ℕ → Set Y,
        (∀ n, D n ∈ O ∧ ∀ W ∈ O, W.Nonempty → (W ∩ D n).Nonempty) ∧
        ∀ y, (∀ n, y ∈ D n) → (g y ∈ S ↔ y ∈ V)
  ∀ G : Set (ℝ × ℝ) → Prop, (∀ S, G S → UniversallyBaire.{0} S) →
  (∀ S, IsClosed S → G S) → (∀ S T, G S → G T → G (S \ T)) →
  (∀ A : ℕ → Set (ℝ × ℝ), (∀ i, G (A i)) → G (⋃ i, A i)) →
  (∀ f : ℝ × ℝ → ℝ × ℝ, Continuous f → ∀ S, G S → G (f ⁻¹' S)) →
  (∀ (K : Type) (R : Set (ℝ × ℝ)), ¬ G R →
    ∃ (Y : Type) (O : Set (Set Y)), ∅ ∈ O ∧ univ ∈ O ∧
      (∀ U ∈ O, ∀ V ∈ O, U ∩ V ∈ O) ∧
      (∀ w : K → Set Y, (∀ k, w k ∈ O) → (⋃ k, w k) ∈ O) ∧
      (∀ U ∈ O, ∃ V ∈ O, V ⊆ Uᶜ ∧ ∀ W ∈ O, W ⊆ Uᶜ → W ⊆ V) ∧
      (∀ S, G S → passes Y O S) ∧ ¬ passes Y O R) →
  ∀ A : Set (ℝ × ℝ), G A →
      (∀ x : ℝ, IsCompact {y | (x, y) ∈ A}) →
      ∀ q : ℚ,
      ¬ G {p : ℝ × ℝ | p ∈ A ∧ ∃ y, (p.1, y) ∈ A ∧ y ≤ (q : ℝ)} →
      ¬ G {p : ℝ × ℝ | p ∈ A ∧ ∃ y, (p.1, y) ∈ A ∧ (q : ℝ) ≤ y} →
      ∃ B : Set (ℝ × ℝ), G B ∧ B ⊆ A ∧
        (∀ x : ℝ, (∃ y, (x, y) ∈ A) → ∃ y, (x, y) ∈ B) ∧
        (∀ x : ℝ, IsCompact {y | (x, y) ∈ B}) ∧
        ∀ x : ℝ, (∀ y, (x, y) ∈ B → y ≤ (q : ℝ)) ∨ (∀ y, (x, y) ∈ B → (q : ℝ) ≤ y)

lemma baire_iff {X : Type u} [TopologicalSpace X] (s : Set X) :
    HasBaireProperty s ↔ BaireMeasurableSet s := by
  rw [BaireMeasurableSet.iff_residualEq_isOpen]
  have he (t : Set X) : ((s \ t) ∪ (t \ s))ᶜ = {x | x ∈ s ↔ x ∈ t} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
    tauto
  simp only [HasBaireProperty, IsMeagre, he, Filter.eventuallyEq_set, Filter.Eventually]

lemma ub_inter {A B : Set (ℝ × ℝ)}
    (hA : UniversallyBaire.{u} A) (hB : UniversallyBaire.{u} B) :
    UniversallyBaire.{u} (A ∩ B) := by
  intro X _ f hf
  rw [baire_iff, Set.preimage_inter]
  exact ((baire_iff _).mp (hA X f hf)).inter ((baire_iff _).mp (hB X f hf))

lemma ub_all {ι : Type} [Countable ι] (A : ι → Set (ℝ × ℝ))
    (hA : ∀ i, UniversallyBaire.{u} (A i)) : UniversallyBaire.{u} (⋂ i, A i) := by
  intro X _ f hf
  rw [baire_iff, Set.preimage_iInter]
  exact BaireMeasurableSet.iInter (fun i => (baire_iff _).mp (hA i X f hf))

lemma ub_some {ι : Type} [Countable ι] (A : ι → Set (ℝ × ℝ))
    (hA : ∀ i, UniversallyBaire.{u} (A i)) : UniversallyBaire.{u} (⋃ i, A i) := by
  intro X _ f hf
  rw [baire_iff, Set.preimage_iUnion]
  exact BaireMeasurableSet.iUnion (fun i => (baire_iff _).mp (hA i X f hf))

lemma ub_diff {A B : Set (ℝ × ℝ)}
    (hA : UniversallyBaire.{u} A) (hB : UniversallyBaire.{u} B) :
    UniversallyBaire.{u} (A \ B) := by
  intro X _ f hf
  rw [baire_iff, Set.preimage_sdiff]
  exact ((baire_iff _).mp (hA X f hf)).diff ((baire_iff _).mp (hB X f hf))

lemma ub_union {A B : Set (ℝ × ℝ)}
    (hA : UniversallyBaire.{u} A) (hB : UniversallyBaire.{u} B) :
    UniversallyBaire.{u} (A ∪ B) := by
  intro X _ f hf
  rw [baire_iff, Set.preimage_union]
  exact ((baire_iff _).mp (hA X f hf)).union ((baire_iff _).mp (hB X f hf))

lemma ub_closed (A : Set (ℝ × ℝ)) (h : IsClosed A) : UniversallyBaire.{u} A := by
  intro X _ f hf
  exact (baire_iff _).mpr (h.preimage hf).isOpen_compl.baireMeasurableSet.of_compl

-- Well-founded terms close a small family under operations of fixed small arity.
lemma small_family {Y : Type u} (I A L : Type) (start : L → Y)
    (F : A → (I → Y) → Y) :
    ∃ (B : Type) (b : B → Y), (∀ l, start l ∈ range b) ∧
      (∀ a (w : I → B), F a (b ∘ w) ∈ range b) := by
  let ar : L ⊕ A → Type := Sum.elim (fun _ => Empty) (fun _ => I)
  let ev : ∀ j : L ⊕ A, (ar j → Y) → Y :=
    fun j => match j with
    | .inl l => fun _ => start l
    | .inr a => fun xs => F a xs
  let b : WType ar → Y := WType.rec (fun j _ r => ev j r)
  refine ⟨WType ar, b, fun l => ⟨WType.mk (.inl l) Empty.rec, rfl⟩,
    fun a w => ⟨WType.mk (.inr a) w, rfl⟩⟩

lemma bp_residual {X : Type u} [TopologicalSpace X] (s : Set X) :
    HasBaireProperty s ↔ ∃ U : Set X, IsOpen U ∧ ∃ D : ℕ → Set X,
      (∀ n, IsOpen (D n) ∧ Dense (D n)) ∧
      ∀ x, (∀ n, x ∈ D n) → (x ∈ s ↔ x ∈ U) := by
  rw [baire_iff, BaireMeasurableSet.iff_residualEq_isOpen]
  simp only [Filter.eventuallyEq_set, Filter.Eventually, mem_residual_iff]
  constructor
  · rintro ⟨U, hu, C, hc, hd, hn, hm⟩
    obtain ⟨D, hD⟩ := (hn.insert univ).exists_eq_range (insert_nonempty _ _)
    refine ⟨U, hu, D, fun n => ?_, fun x hx => hm ?_⟩
    · have h : D n ∈ insert univ C := hD.symm ▸ mem_range_self n
      rcases mem_insert_iff.mp h with h|h
      · rw [h]
        exact ⟨isOpen_univ, dense_univ⟩
      · exact ⟨hc _ h, hd _ h⟩
    · intro V hV
      have : V ∈ range D := hD ▸ mem_insert_of_mem _ hV
      obtain ⟨i, rfl⟩ := this
      exact hx i
  · rintro ⟨U, hu, D, hd, hm⟩
    refine ⟨U, hu, range D, ?_, ?_, countable_range D, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact (hd i).1
    · rintro _ ⟨i, rfl⟩
      exact (hd i).2
    · intro x hx
      exact hm x (fun n => hx _ (mem_range_self n))

lemma unique_opens {X : Type u} {f g : X → ℝ × ℝ}
    (h : ∀ U : Set (ℝ × ℝ), IsOpen U → f ⁻¹' U = g ⁻¹' U) : f = g := by
  funext x
  by_contra hn
  have hx : x ∈ f ⁻¹' ({g x}ᶜ) := hn
  rw [h _ isClosed_singleton.isOpen_compl] at hx
  exact hx rfl

-- Include all open preimages of the original test. Close under intersections,
-- prescribed unions, interiors of complements, and the countably many witnesses
-- for each passing test whose open preimages are already represented.
lemma open_hull {X : Type u} [TopologicalSpace X] (K : Type) (f : X → ℝ × ℝ)
    (hf : Continuous f) :
    ∃ (B : Type) (b : B → Set X),
      (∀ i, IsOpen (b i)) ∧
      (∀ U, IsOpen U → f ⁻¹' U ∈ range b) ∧
      (∀ i j, b i ∩ b j ∈ range b) ∧
      (∀ w : K → B, (⋃ k, b (w k)) ∈ range b) ∧
      (∀ i, interior (b i)ᶜ ∈ range b) ∧
      ∀ g : X → ℝ × ℝ, (∀ U, IsOpen U → g ⁻¹' U ∈ range b) →
      ∀ S : Set (ℝ × ℝ), UniversallyBaire.{u} S →
        ∃ V ∈ range b, ∃ D : ℕ → Set X, (∀ n, D n ∈ range b ∧ Dense (D n)) ∧
          ∀ x, (∀ n, x ∈ D n) → (g x ∈ S ↔ x ∈ V) := by
  classical
  let W := TopologicalSpace.Opens (ℝ × ℝ)
  let O := TopologicalSpace.Opens X
  let I := (K ⊕ Bool) ⊕ W
  let A := Bool ⊕ (Unit ⊕ (Set (ℝ × ℝ) × Option ℕ))
  let pre (g : X → ℝ × ℝ) (w : I → O) : Prop :=
    ∀ U : W, g ⁻¹' (U : Set (ℝ × ℝ)) = (w (.inr U) : Set X)
  have aux (w : I → O) (S : Set (ℝ × ℝ)) :
      ∃ z : Option ℕ → O, ∀ (g : X → ℝ × ℝ), pre g w → UniversallyBaire.{u} S →
        (∀ n : ℕ, Dense (z (some n) : Set X)) ∧
        ∀ x, (∀ n : ℕ, x ∈ (z (some n) : Set X)) → (g x ∈ S ↔ x ∈ (z none : Set X)) := by
    by_cases e : ∃ g, pre g w ∧ UniversallyBaire.{u} S
    · obtain ⟨g, hg, hs⟩ := e
      have cg : Continuous g := continuous_def.mpr fun U hU => by
        rw [show g ⁻¹' U = _ from hg ⟨U, hU⟩]
        exact (w (.inr ⟨U, hU⟩)).isOpen
      obtain ⟨V, hV, D, hD, he⟩ := (bp_residual _).mp (hs X g cg)
      refine ⟨fun t => Option.elim t ⟨V, hV⟩ (fun n => ⟨D n, (hD n).1⟩), ?_⟩
      intro g' hg' _
      have heq : g' = g := unique_opens fun U hU => (hg' ⟨U, hU⟩).trans (hg ⟨U, hU⟩).symm
      subst g'
      exact ⟨fun n => (hD n).2, he⟩
    · exact ⟨fun _ => ⊥, fun g hg hs => (e ⟨g, hg, hs⟩).elim⟩
  choose z hz using aux
  let start : W → O := fun U => ⟨f ⁻¹' (U : Set (ℝ × ℝ)), U.isOpen.preimage hf⟩
  let F : A → (I → O) → O := fun a w => match a with
    | .inl false => ⟨(w (.inl (.inr false)) : Set X) ∩ (w (.inl (.inr true)) : Set X),
        (w (.inl (.inr false))).isOpen.inter (w (.inl (.inr true))).isOpen⟩
    | .inl true => ⟨interior (w (.inl (.inr false)) : Set X)ᶜ, isOpen_interior⟩
    | .inr (.inl _) => ⟨⋃ k : K, (w (.inl (.inl k)) : Set X), isOpen_iUnion (fun k => (w _).isOpen)⟩
    | .inr (.inr p) => z w p.1 p.2
  obtain ⟨B, b, hs, hc⟩ := small_family I A W start F
  let b' := fun i => (b i : Set X)
  have incl (a : A) (w : I → B) : (F a (b ∘ w) : Set X) ∈ range b' := by
    obtain ⟨i, hi⟩ := hc a w
    exact ⟨i, congrArg (fun V : O => (V : Set X)) hi⟩
  obtain ⟨d, hd⟩ := hs ⊥
  refine ⟨B, b', fun i => (b i).isOpen, ?_, ?_, ?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨i, hi⟩ := hs ⟨U, hU⟩
    exact ⟨i, congrArg (fun V : O => (V : Set X)) hi⟩
  · intro i j
    exact incl (.inl false) (fun t => match t with
      | .inl (.inr true) => j
      | _ => i)
  · intro w
    exact incl (.inr (.inl ())) (fun t => match t with
      | .inl (.inl k) => w k
      | _ => d)
  · exact fun i => incl (.inl true) (fun _ => i)
  · intro g hg S hS
    choose w hw using fun U : W => hg U U.isOpen
    let v : I → B := Sum.elim (fun _ => d) w
    have hp : pre g (b ∘ v) := fun U => (hw U).symm
    obtain ⟨hD, he⟩ := hz (b ∘ v) S g hp hS
    exact ⟨_, incl (.inr (.inr (S, none))) v, fun n => (z (b ∘ v) S (some n) : Set X),
      fun n => ⟨incl (.inr (.inr (S, some n))) v, hD n⟩, he⟩

-- Record points by their image and membership in the chosen opens.
-- Density lifts because the interior of a missing complement is represented.
lemma compressed_tests :
    let passes := fun (Y : Type) (O : Set (Set Y)) (S : Set (ℝ × ℝ)) =>
    ∀ g : Y → ℝ × ℝ, (∀ U, IsOpen U → g ⁻¹' U ∈ O) →
      ∃ V ∈ O, ∃ D : ℕ → Set Y,
        (∀ n, D n ∈ O ∧ ∀ W ∈ O, W.Nonempty → (W ∩ D n).Nonempty) ∧
        ∀ y, (∀ n, y ∈ D n) → (g y ∈ S ↔ y ∈ V)
  ∀ (K : Type) (R : Set (ℝ × ℝ)), ¬ UniversallyBaire.{u} R →
    ∃ (Y : Type) (O : Set (Set Y)), ∅ ∈ O ∧ univ ∈ O ∧
      (∀ U ∈ O, ∀ V ∈ O, U ∩ V ∈ O) ∧
      (∀ w : K → Set Y, (∀ k, w k ∈ O) → (⋃ k, w k) ∈ O) ∧
      (∀ U ∈ O, ∃ V ∈ O, V ⊆ Uᶜ ∧ ∀ W ∈ O, W ⊆ Uᶜ → W ⊆ V) ∧
      (∀ S, UniversallyBaire.{u} S → passes Y O S) ∧ ¬ passes Y O R := by
  classical
  intro passes K R hR
  unfold UniversallyBaire at hR
  push Not at hR
  obtain ⟨X, t, f, hf, hbad⟩ := hR
  obtain ⟨B, b, hop, hf', hi, hj, hc, hpass⟩ := open_hull K f hf
  let m : X → (ℝ × ℝ) × Set B := fun x => (f x, {i | x ∈ b i})
  let Y := range m
  let p : X → Y := rangeFactorization m
  have hp : Function.Surjective p := rangeFactorization_surjective
  let O : Set (Set Y) := {s | p ⁻¹' s ∈ range b}
  have lift (V : Set X) (hV : V ∈ range b) : ∃ W ∈ O, p ⁻¹' W = V := by
    obtain ⟨i, rfl⟩ := hV
    exact ⟨{y : Y | i ∈ y.val.2}, ⟨i, rfl⟩, rfl⟩
  have op (W : Set Y) (hw : W ∈ O) : IsOpen (p ⁻¹' W) := by
    obtain ⟨i, hi'⟩ := hw
    rw [← hi']
    exact hop i
  have ne (W : Set Y) : W.Nonempty ↔ (p ⁻¹' W).Nonempty := by
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hp y
      exact ⟨x, hy⟩
    · rintro ⟨x, hx⟩
      exact ⟨p x, hx⟩
  refine ⟨Y, O, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hf' ∅ isOpen_empty
  · exact hf' univ isOpen_univ
  · rintro U ⟨i, hU⟩ V ⟨j, hV⟩
    change p ⁻¹' (U ∩ V) ∈ range b
    rw [preimage_inter, ← hU, ← hV]
    exact hi i j
  · intro w hw
    choose v hv using fun k => show ∃ i, b i = p ⁻¹' w k from hw k
    change p ⁻¹' (⋃ k, w k) ∈ range b
    rw [preimage_iUnion]
    simpa only [hv] using hj v
  · rintro U ⟨i, he⟩
    obtain ⟨V, hv, hv'⟩ := lift _ (hc i)
    rw [he] at hv'
    refine ⟨V, hv, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, rfl⟩ := hp y
      have hm : x ∈ p ⁻¹' V := hy
      rw [hv'] at hm
      change x ∈ (p ⁻¹' U)ᶜ
      exact interior_subset hm
    · intro W hw hsub y hy
      obtain ⟨x, rfl⟩ := hp y
      change x ∈ p ⁻¹' V
      rw [hv']
      exact interior_maximal (preimage_mono hsub) (op W hw) hy
  · intro S hS g hg
    obtain ⟨V, hV, D, hD, he⟩ := hpass (g ∘ p) (fun U hU => hg U hU) S hS
    obtain ⟨W, hW, rfl⟩ := lift V hV
    choose E hE hEq using fun n => lift (D n) (hD n).1
    refine ⟨W, hW, E, ?_, ?_⟩
    · intro n
      refine ⟨hE n, fun U hU hu => (ne _).mpr ?_⟩
      rw [preimage_inter, hEq]
      exact dense_iff_inter_open.mp (hD n).2 _ (op U hU) ((ne _).mp hu)
    · intro y hy
      obtain ⟨x, rfl⟩ := hp y
      apply he x
      intro n
      rw [← hEq]
      exact hy n
  · intro h
    obtain ⟨V, hV, D, hD, he⟩ := h (fun y => y.val.1) (fun U hU => hf' U hU)
    apply hbad
    refine (bp_residual _).mpr ⟨p ⁻¹' V, op V hV, fun n => p ⁻¹' D n, fun n =>
      ⟨op _ (hD n).1, ?_⟩, fun x hx => he (p x) hx⟩
    obtain ⟨i, hi'⟩ := (hD n).1
    obtain ⟨W, hw, hw'⟩ := lift _ (hc i)
    rw [hi'] at hw'
    intro x
    by_contra hn
    have hne : W.Nonempty := (ne W).mpr ⟨x, by rw [hw', interior_compl]; exact hn⟩
    obtain ⟨z, hz, hz'⟩ := (ne _).mp ((hD n).2 W hw hne)
    have hzW : z ∈ p ⁻¹' W := hz
    rw [hw'] at hzW
    exact (interior_subset hzW) hz'

-- A homeomorphic lift suffices for the downward implication.
lemma small_ub (R : Set (ℝ × ℝ)) (hR : UniversallyBaire.{u} R) :
    UniversallyBaire.{0} R := by
  intro X _ f hf
  let e : X ≃ₜ ULift.{u} X := Homeomorph.ulift.symm
  obtain ⟨V, hV, hm⟩ := hR (ULift.{u} X) (f ∘ e.symm) (hf.comp e.symm.continuous)
  refine ⟨e ⁻¹' V, hV.preimage e.continuous, ?_⟩
  have ha : e ⁻¹' ((f ∘ e.symm) ⁻¹' R) = f ⁻¹' R := by
    ext x
    simp
  have hb := hm.preimage_of_isOpenMap e.continuous e.isOpenMap
  rw [preimage_union, preimage_sdiff, preimage_sdiff, ha] at hb
  exact hb

lemma ub_pull (f : ℝ × ℝ → ℝ × ℝ) (hf : Continuous f) (S : Set (ℝ × ℝ))
    (hs : UniversallyBaire.{u} S) : UniversallyBaire.{u} (f ⁻¹' S) :=
  fun X _ g hg => hs X (f ∘ g) (hf.comp hg)

lemma bounded_hit (R : Set (ℝ × ℝ)) (hR : UniversallyBaire.{u} R)
    (hc : ∀ x : ℝ, IsClosed {y | (x, y) ∈ R}) :
    ∃ A : ℕ → Set (ℝ × ℝ),
      (∀ i, UniversallyBaire.{u} (A i)) ∧
      (∀ i x, IsCompact {y | (x, y) ∈ A i}) ∧
      (∀ i, A i ⊆ R) ∧
      ∀ x : ℝ, (∃ y, (x, y) ∈ R) → ∃ i y, (x, y) ∈ A i := by
  let A := fun i : ℕ => R ∩ Prod.snd ⁻¹' Set.Icc (-(i : ℝ)) i
  refine ⟨A, fun i => ub_inter hR (ub_closed _ (isClosed_Icc.preimage continuous_snd)),
    fun i x => ?_, fun _ => Set.inter_subset_left, ?_⟩
  · exact (isCompact_Icc (a := -(i : ℝ)) (b := i)).inter_left (hc x)
  · rintro x ⟨y, hy⟩
    obtain ⟨n, hn⟩ := exists_nat_gt |y|
    exact ⟨n, y, hy, abs_le.mp hn.le⟩

lemma earliest (P : ℕ → Prop) (h : ∃ i, P i) : ∃! i, P i ∧ ∀ j < i, ¬ P j := by
  classical
  refine ⟨Nat.find h, ⟨Nat.find_spec h, fun j hj => Nat.find_min h hj⟩, ?_⟩
  intro i hi
  exact le_antisymm (le_of_not_gt (fun hh => hi.2 _ hh (Nat.find_spec h))) (Nat.find_min' h hi.1)

-- Compare the countable-cover construction of @detochenko (board note 3442261).
-- Here it suffices to hit each nonempty section, with unrestricted off-list values.
lemma select_list (R : Set (ℝ × ℝ)) (hR : UniversallyBaire.{u} R)
    (g : ℕ → ℝ → ℝ) (hc : ∀ i, Continuous (g i))
    (hit : ∀ x : ℝ, (∃ y, (x, y) ∈ R) → ∃ i, (x, g i x) ∈ R) :
    ∃ S : Set (ℝ × ℝ), UniversallyBaire.{u} S ∧ S ⊆ R ∧
      ∀ x : ℝ, (∃ y : ℝ, (x, y) ∈ R) → ∃! y : ℝ, (x, y) ∈ S := by
  let D := fun i : ℕ => {p : ℝ × ℝ | (p.1, g i p.1) ∈ R}
  let E := fun i : ℕ => {p : ℝ × ℝ | p.2 = g i p.1}
  have hd (i : ℕ) : UniversallyBaire.{u} (D i) := by
    intro X _ f hf
    exact hR X (fun a => ((f a).1, g i (f a).1)) (hf.fst.prodMk ((hc i).comp hf.fst))
  have he (i : ℕ) : UniversallyBaire.{u} (E i) := by
    intro X _ f hf
    exact (baire_iff _).mpr
      (isClosed_eq hf.snd ((hc i).comp hf.fst)).isOpen_compl.baireMeasurableSet.of_compl
  let S := ⋃ i, (E i ∩ D i) \ ⋃ j : Fin i, D j.val
  have spec (x y : ℝ) :
      (x, y) ∈ S ↔ ∃ i, y = g i x ∧ (x, g i x) ∈ R ∧ ∀ j < i, (x, g j x) ∉ R := by
    simp only [S, Set.mem_iUnion, Set.mem_sdiff, Set.mem_inter_iff, D, E, Set.mem_ofPred_eq,
      not_exists, and_assoc]
    simp [Fin.forall_iff]
  refine ⟨S, ub_some _ (fun i => ?_), ?_, ?_⟩
  · exact ub_diff (ub_inter (he i) (hd i)) (ub_some _ (fun j : Fin i => hd j.val))
  · rintro ⟨x, y⟩ h
    obtain ⟨i, rfl, hi, _⟩ := (spec x y).mp h
    exact hi
  · intro x hx
    obtain ⟨i, hi, uniq⟩ := earliest _ (hit x hx)
    refine ⟨g i x, (spec _ _).mpr ⟨i, rfl, hi⟩, ?_⟩
    intro y hy
    obtain ⟨j, rfl, hj⟩ := (spec x y).mp hy
    rw [uniq j hj]

-- A section missed by the whole list is already closed. Leave it intact.
lemma list_hits_nonclosed (R : Set (ℝ × ℝ)) (hR : UniversallyBaire.{u} R)
    (g : ℕ → ℝ → ℝ) (hc : ∀ i, Continuous (g i))
    (hit : ∀ x : ℝ, ¬ IsClosed {y | (x, y) ∈ R} → ∃ i, (x, g i x) ∈ R) :
    ∃ A : ℕ → Set (ℝ × ℝ),
      (∀ i, UniversallyBaire.{u} (A i)) ∧
      (∀ i x, IsClosed {y | (x, y) ∈ A i}) ∧
      (∀ i, A i ⊆ R) ∧
      ∀ x : ℝ, (∃ y, (x, y) ∈ R) → ∃ i y, (x, y) ∈ A i := by
  let D := {p : ℝ × ℝ | ∃ i, (p.1, g i p.1) ∈ R}
  have hd : UniversallyBaire.{u} D := by
    have e : D = ⋃ i, {p : ℝ × ℝ | (p.1, g i p.1) ∈ R} := by
      ext a
      simp [D]
    rw [e]
    intro X _ f hf
    rw [baire_iff, Set.preimage_iUnion]
    exact BaireMeasurableSet.iUnion (fun i => (baire_iff _).mp (hR X
      (fun a => ((f a).1, g i (f a).1)) (hf.fst.prodMk ((hc i).comp hf.fst))))
  have hq : ∀ x, (∃ y, (x, y) ∈ R ∩ D) → ∃ i, (x, g i x) ∈ R ∩ D := by
    rintro x ⟨y, _, i, hi⟩
    exact ⟨i, hi, i, hi⟩
  obtain ⟨S, hs, hi, hu⟩ := select_list _ (ub_inter hR hd) g hc hq
  let A := S ∪ (R \ D)
  refine ⟨fun _ => A, fun _ => ub_union hs (ub_diff hR hd), ?_,
    fun _ => Set.union_subset (hi.trans Set.inter_subset_left) Set.sdiff_subset, ?_⟩
  · intro i x
    by_cases h : ∃ j, (x, g j x) ∈ R
    · have sub : Set.Subsingleton {y | (x, y) ∈ A} := by
        intro y hy z hz
        have only (a : ℝ) (h' : (x, a) ∈ A) : (x, a) ∈ S :=
          h'.elim id (fun ha => (ha.2 h).elim)
        exact (hu x ⟨y, hi (only y hy)⟩).unique (only y hy) (only z hz)
      exact sub.isCompact.isClosed
    · have eq : {y | (x, y) ∈ A} = {y | (x, y) ∈ R} := by
        ext y
        exact ⟨fun h' => Or.elim h' (fun hs' => (hi hs').1) (fun he => he.1),
          fun h' => Or.inr ⟨h', h⟩⟩
      rw [eq]
      exact of_not_not (fun hn => h (hit x hn))
  · rintro x ⟨y, hy⟩
    by_cases h : ∃ j, (x, g j x) ∈ R
    · obtain ⟨z, hz, _⟩ := hu x ⟨y, hy, h⟩
      exact ⟨0, z, Or.inl hz⟩
    · exact ⟨0, y, Or.inr ⟨hy, h⟩⟩

lemma collect_closed (h : H1)
    (R : Set (ℝ × ℝ)) (hr : UniversallyBaire.{u} R)
    (hmiss : ∀ (x : ℝ) (r : ℚ), (x, (r : ℝ)) ∉ R) :
    ∃ A : ℕ → Set (ℝ × ℝ),
      (∀ i, UniversallyBaire.{u} (A i)) ∧
      (∀ i x, IsCompact {y | (x, y) ∈ A i}) ∧
      (∀ i, A i ⊆ R) ∧
      ∀ x : ℝ, (∃ y, (x, y) ∈ R) → ∃ i y, (x, y) ∈ A i := by
  classical
  have pieces : ∃ A : ℕ → Set (ℝ × ℝ),
        (∀ i, UniversallyBaire.{u} (A i)) ∧
        (∀ i x, IsClosed {y | (x, y) ∈ A i}) ∧
        (∀ i, A i ⊆ R) ∧
        ∀ x : ℝ, (∃ y, (x, y) ∈ R) → ∃ i y, (x, y) ∈ A i := by
    by_cases he : ∃ g : ℕ → ℝ → ℝ, (∀ i, Continuous (g i)) ∧
        ∀ x : ℝ, ¬ IsClosed {y | (x, y) ∈ R} → ∃ i, (x, g i x) ∈ R
    · obtain ⟨g, hg, hit⟩ := he
      exact list_hits_nonclosed R hr g hg hit
    · apply h UniversallyBaire.{u} small_ub ub_closed (fun _ _ => ub_diff) ub_some ub_pull
        compressed_tests R hr hmiss
      push Not at he
      exact he
  obtain ⟨A, ha, ha', hi, ho⟩ := pieces
  choose B hb hk hs hw using fun i => bounded_hit (A i) (ha i) (ha' i)
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × ℕ)
  refine ⟨fun m => B (e m).1 (e m).2, fun m => hb _ _, fun m => hk _ _,
    fun m => (hs _ _).trans (hi _), ?_⟩
  intro x hx
  obtain ⟨i, y, hy⟩ := ho x hx
  obtain ⟨j, z, hz⟩ := hw i x ⟨y, hy⟩
  obtain ⟨m, hm⟩ := he (i, j)
  exact ⟨m, z, by simpa only [hm] using hz⟩

-- A test for availability need only be regular on the union of the pieces.
lemma prune_pieces (h : H2) :
    ∀ A : ℕ → Set (ℝ × ℝ), (∀ i, UniversallyBaire.{u} (A i)) →
    (∀ i x, IsCompact {y | (x, y) ∈ A i}) →
    ∃ B : ℕ → Set (ℝ × ℝ),
      (∀ i, UniversallyBaire.{u} (B i)) ∧
      (∀ i x, IsCompact {y | (x, y) ∈ B i}) ∧
      (∀ i, B i ⊆ A i) ∧
      (∀ x : ℝ, (∃ i y, (x, y) ∈ A i) → ∃ i y, (x, y) ∈ B i) ∧
      ∀ x : ℝ, {i | ∃ y, (x, y) ∈ B i}.Finite := by
  intro A ha hk
  let D := fun j : ℕ => {p : ℝ × ℝ | (∃ i, p ∈ A i) ∧ ∃ y, (p.1, y) ∈ A j}
  by_cases hd : ∀ j, UniversallyBaire.{u} (D j)
  · let B := fun i : ℕ => A i \ ⋃ j : Fin i, D j.val
    have spec (i : ℕ) (x y : ℝ) :
        (x, y) ∈ B i ↔ (x, y) ∈ A i ∧ ∀ j < i, ¬ ∃ z, (x, z) ∈ A j := by
      constructor
      · rintro ⟨hi, hn⟩
        exact ⟨hi, fun j hj hz => hn (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, ⟨i, hi⟩, hz⟩)⟩
      · rintro ⟨hi, hn⟩
        refine ⟨hi, fun hz => ?_⟩
        obtain ⟨j, _, hj⟩ := Set.mem_iUnion.mp hz
        exact hn j.val j.isLt hj
    refine ⟨B, fun i => ub_diff (ha i) (ub_some _ (fun j : Fin i => hd j.val)),
      ?_, fun i => Set.sdiff_subset, ?_, ?_⟩
    · intro i x
      by_cases ht : ∀ j < i, ¬ ∃ z, (x, z) ∈ A j
      · have heq : {y | (x, y) ∈ B i} = {y | (x, y) ∈ A i} := by
          ext y
          exact (spec i x y).trans (and_iff_left ht)
        rw [heq]
        exact hk i x
      · have hem : {y | (x, y) ∈ B i} = ∅ := by
          ext y
          exact iff_of_false (fun hy => ht ((spec i x y).mp hy).2) (Set.notMem_empty y)
        rw [hem]
        exact isCompact_empty
    · intro x hx
      obtain ⟨i, ⟨⟨y, hy⟩, hi⟩, _⟩ := earliest _ hx
      exact ⟨i, y, (spec i x y).mpr ⟨hy, hi⟩⟩
    · intro x
      apply Set.Subsingleton.finite
      rintro i ⟨y, hy⟩ j ⟨z, hz⟩
      obtain ⟨hi, hni⟩ := (spec i x y).mp hy
      obtain ⟨hj, hnj⟩ := (spec j x z).mp hz
      exact le_antisymm (le_of_not_gt (fun hji => hni _ hji ⟨z, hj⟩))
        (le_of_not_gt (fun hij => hnj _ hij ⟨y, hi⟩))
  · exact h UniversallyBaire.{u} small_ub ub_closed (fun _ _ => ub_diff) ub_some ub_pull
      compressed_tests A ha hk (not_forall.mp hd)

-- At a fixed input only finitely many terms contribute to the union.
lemma compact_support (B : ℕ → Set (ℝ × ℝ)) (hk : ∀ i x, IsCompact {y | (x, y) ∈ B i})
    (hs : ∀ x : ℝ, {i | ∃ y, (x, y) ∈ B i}.Finite) (x : ℝ) :
    IsCompact {y | (x, y) ∈ ⋃ i, B i} := by
  let D := {i | ∃ y, (x, y) ∈ B i}
  have eq : {y | (x, y) ∈ ⋃ i, B i} = ⋃ i ∈ D, {y | (x, y) ∈ B i} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, D]
    exact ⟨fun ⟨i, h⟩ => ⟨i, ⟨y, h⟩, h⟩, fun ⟨i, _, h⟩ => ⟨i, h⟩⟩
  rw [eq]
  exact (hs x).isCompact_biUnion (fun i _ => hk i x)

-- Prefer C whenever possible and keep the whole section if it misses C.
lemma preferred_side (A : Set (ℝ × ℝ)) (ha : UniversallyBaire.{u} A)
    (hk : ∀ x, IsCompact {y | (x, y) ∈ A}) (C : Set ℝ) (hc : IsClosed C)
    (hd : UniversallyBaire.{u} {p : ℝ × ℝ | p ∈ A ∧ ∃ y, (p.1, y) ∈ A ∧ y ∈ C}) :
    ∃ B : Set (ℝ × ℝ), UniversallyBaire.{u} B ∧ B ⊆ A ∧
      (∀ x : ℝ, (∃ y, (x, y) ∈ A) → ∃ y, (x, y) ∈ B) ∧
      (∀ x : ℝ, IsCompact {y | (x, y) ∈ B}) ∧
      ∀ x : ℝ, (∀ y, (x, y) ∈ B → y ∈ C) ∨ (∀ y, (x, y) ∈ B → y ∉ C) := by
  let D := {p : ℝ × ℝ | p ∈ A ∧ ∃ y, (p.1, y) ∈ A ∧ y ∈ C}
  let B := (A ∩ Prod.snd ⁻¹' C) ∪ (A \ D)
  have spec (x y : ℝ) : (x, y) ∈ B ↔ (x, y) ∈ A ∧ ((∃ z, (x, z) ∈ A ∧ z ∈ C) → y ∈ C) := by
    simp only [B, D, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hy, hc'⟩ | ⟨hy, hn⟩)
      · exact ⟨hy, fun _ => hc'⟩
      · exact ⟨hy, fun hz => (hn ⟨hy, hz⟩).elim⟩
    · rintro ⟨hy, ht⟩
      by_cases hz : ∃ z, (x, z) ∈ A ∧ z ∈ C
      · exact Or.inl ⟨hy, ht hz⟩
      · exact Or.inr ⟨hy, fun h => hz h.2⟩
  refine ⟨B, ub_union (ub_inter ha (ub_closed _ (hc.preimage continuous_snd))) (ub_diff ha hd),
    Set.union_subset Set.inter_subset_left Set.sdiff_subset, ?_, ?_, ?_⟩
  · rintro x ⟨y, hy⟩
    by_cases h : ∃ z, (x, z) ∈ A ∧ z ∈ C
    · obtain ⟨z, hz, hc'⟩ := h
      exact ⟨z, (spec x z).mpr ⟨hz, fun _ => hc'⟩⟩
    · exact ⟨y, (spec x y).mpr ⟨hy, fun e => (h e).elim⟩⟩
  · intro x
    by_cases h : ∃ z, (x, z) ∈ A ∧ z ∈ C
    · have e : {y | (x, y) ∈ B} = {y | (x, y) ∈ A} ∩ C := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, spec, h, true_implies]
      rw [e]
      exact (hk x).inter_right hc
    · have e : {y | (x, y) ∈ B} = {y | (x, y) ∈ A} := by
        ext y
        simp only [Set.mem_ofPred_eq, spec, h, false_implies, and_true]
      rw [e]
      exact hk x
  · intro x
    by_cases h : ∃ z, (x, z) ∈ A ∧ z ∈ C
    · exact Or.inl (fun y hy => ((spec x y).mp hy).2 h)
    · exact Or.inr (fun y hy hcy => h ⟨y, ((spec x y).mp hy).1, hcy⟩)

lemma make_cut (h : H3) :
    ∀ A : Set (ℝ × ℝ), UniversallyBaire.{u} A →
      (∀ x : ℝ, IsCompact {y | (x, y) ∈ A}) →
      ∀ q : ℚ, ∃ B : Set (ℝ × ℝ), UniversallyBaire.{u} B ∧ B ⊆ A ∧
        (∀ x : ℝ, (∃ y, (x, y) ∈ A) → ∃ y, (x, y) ∈ B) ∧
        (∀ x : ℝ, IsCompact {y | (x, y) ∈ B}) ∧
        ∀ x : ℝ, (∀ y, (x, y) ∈ B → y ≤ (q : ℝ)) ∨ (∀ y, (x, y) ∈ B → (q : ℝ) ≤ y) := by
  intro A ha hk q
  by_cases hlo : UniversallyBaire.{u} {p : ℝ × ℝ | p ∈ A ∧ ∃ y, (p.1, y) ∈ A ∧ y ≤ (q : ℝ)}
  · obtain ⟨B, hb, hi, ho, hc, hs⟩ := preferred_side A ha hk (Set.Iic (q : ℝ)) isClosed_Iic hlo
    refine ⟨B, hb, hi, ho, hc, fun x => ?_⟩
    rcases hs x with hl | hr
    · exact Or.inl hl
    · exact Or.inr (fun y hy => le_of_not_ge (hr y hy))
  by_cases hhi : UniversallyBaire.{u} {p : ℝ × ℝ | p ∈ A ∧ ∃ y, (p.1, y) ∈ A ∧ (q : ℝ) ≤ y}
  · obtain ⟨B, hb, hi, ho, hc, hs⟩ := preferred_side A ha hk (Set.Ici (q : ℝ)) isClosed_Ici hhi
    refine ⟨B, hb, hi, ho, hc, fun x => ?_⟩
    rcases hs x with hr | hl
    · exact Or.inr hr
    · exact Or.inl (fun y hy => le_of_not_ge (hl y hy))
  exact h UniversallyBaire.{u} small_ub ub_closed (fun _ _ => ub_diff) ub_some ub_pull
    compressed_tests A ha hk q hlo hhi

-- Nested compactness gives existence. A rational strictly between any two
-- distinct survivors would contradict the cut made at that rational.
lemma cut_fusion (R : Set (ℝ × ℝ)) (A : ℕ → Set (ℝ × ℝ)) (q : ℕ → ℚ)
    (hq : Function.Surjective q)
    (hu : ∀ n, UniversallyBaire.{u} (A n))
    (hin : A 0 ⊆ R)
    (hd : ∀ n, A (n+1) ⊆ A n)
    (hocc : ∀ n x, (∃ y, (x, y) ∈ R) → ∃ y, (x, y) ∈ A n)
    (hk : ∀ n x, IsCompact {y | (x, y) ∈ A n})
    (hs : ∀ n x, (∀ y, (x, y) ∈ A (n+1) → y ≤ (q n : ℝ)) ∨
                  (∀ y, (x, y) ∈ A (n+1) → (q n : ℝ) ≤ y)) :
    ∃ S : Set (ℝ × ℝ), UniversallyBaire.{u} S ∧ S ⊆ R ∧
      ∀ x : ℝ, (∃ y : ℝ, (x, y) ∈ R) → ∃! y : ℝ, (x, y) ∈ S := by
  refine ⟨⋂ n, A n, ub_all A hu, (Set.iInter_subset A 0).trans hin, ?_⟩
  intro x hx
  let K := fun n => {y | (x, y) ∈ A n}
  have non : (⋂ n, K n).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
      (fun n _ h => hd n h) (fun n => hocc n x hx) (hk 0 x) (fun n => (hk n x).isClosed)
  have cmp {a b : ℝ} (ha : ∀ n, (x, a) ∈ A n) (hb : ∀ n, (x, b) ∈ A n) : b ≤ a := by
    by_contra! hlt
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn hlt
    obtain ⟨n, rfl⟩ := hq r
    rcases hs n x with h | h
    · exact (not_lt_of_ge (h b (hb _))) h2
    · exact (not_lt_of_ge (h a (ha _))) h1
  obtain ⟨a, ha⟩ := non
  have has : ∀ n, a ∈ K n := Set.mem_iInter.mp ha
  refine ⟨a, Set.mem_iInter.mpr has, fun b hb => ?_⟩
  exact le_antisymm (cmp has (Set.mem_iInter.mp hb)) (cmp (Set.mem_iInter.mp hb) has)

lemma from_compact (cut : ∀ A : Set (ℝ × ℝ), UniversallyBaire.{u} A →
      (∀ x : ℝ, IsCompact {y | (x, y) ∈ A}) →
      ∀ q : ℚ, ∃ B : Set (ℝ × ℝ), UniversallyBaire.{u} B ∧ B ⊆ A ∧
        (∀ x : ℝ, (∃ y, (x, y) ∈ A) → ∃ y, (x, y) ∈ B) ∧
        (∀ x : ℝ, IsCompact {y | (x, y) ∈ B}) ∧
        ∀ x : ℝ, (∀ y, (x, y) ∈ B → y ≤ (q : ℝ)) ∨ (∀ y, (x, y) ∈ B → (q : ℝ) ≤ y))
    (R : Set (ℝ × ℝ)) (hr : UniversallyBaire.{u} R)
    (hk : ∀ x, IsCompact {y | (x, y) ∈ R}) :
    ∃ S : Set (ℝ × ℝ), UniversallyBaire.{u} S ∧ S ⊆ R ∧
      ∀ x : ℝ, (∃ y : ℝ, (x, y) ∈ R) → ∃! y : ℝ, (x, y) ∈ S := by
  classical
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  let C := {A : Set (ℝ × ℝ) // UniversallyBaire.{u} A ∧ ∀ x, IsCompact {y | (x, y) ∈ A}}
  have step (n : ℕ) (A : C) :
      ∃ B : C, B.val ⊆ A.val ∧
        (∀ x : ℝ, (∃ y, (x, y) ∈ A.val) → ∃ y, (x, y) ∈ B.val) ∧
        ∀ x : ℝ, (∀ y, (x, y) ∈ B.val → y ≤ (q n : ℝ)) ∨
          (∀ y, (x, y) ∈ B.val → (q n : ℝ) ≤ y) := by
    obtain ⟨B, hb, hs, ho, hc, ht⟩ := cut _ A.property.1 A.property.2 (q n)
    exact ⟨⟨B, hb, hc⟩, hs, ho, ht⟩
  let T : ℕ → C := Nat.rec ⟨R, hr, hk⟩ (fun n A => (step n A).choose)
  refine cut_fusion R (fun n => (T n).val) q hq (fun n => (T n).property.1)
    (Set.Subset.rfl) (fun n => (step n (T n)).choose_spec.1) ?_
    (fun n => (T n).property.2) (fun n => (step n (T n)).choose_spec.2.2)
  intro n x hx
  induction n with
  | zero => exact hx
  | succ n ih => exact (step n (T n)).choose_spec.2.1 x ih

-- Assemble the construction on inputs with no rational output.
lemma residual_selection (collect : H1)
    (prune : H2)
    (cut : H3)
    (R : Set (ℝ × ℝ)) (hr : UniversallyBaire.{u} R)
    (hmiss : ∀ (x : ℝ) (r : ℚ), (x, (r : ℝ)) ∉ R) :
    ∃ S : Set (ℝ × ℝ), UniversallyBaire.{u} S ∧ S ⊆ R ∧
      ∀ x : ℝ, (∃ y : ℝ, (x, y) ∈ R) → ∃! y : ℝ, (x, y) ∈ S := by
  obtain ⟨A, ha, hk, hin, hw⟩ := collect_closed collect R hr hmiss
  obtain ⟨B, hb, hc, hle, ho, hfin⟩ := prune_pieces prune A ha hk
  obtain ⟨S, hu, hs, huni⟩ :=
    from_compact (make_cut cut) (⋃ i, B i) (ub_some B hb) (compact_support B hc hfin)
  refine ⟨S, hu, hs.trans (Set.iUnion_subset (fun i => (hle i).trans (hin i))), ?_⟩
  intro x hx
  obtain ⟨i, y, hy⟩ := ho x (hw x hx)
  exact huni x ⟨y, Set.mem_iUnion.mpr ⟨i, hy⟩⟩

-- Choose rational values where available and combine the two disjoint domains.
lemma combine (h1 : H1) (h2 : H2) (h3 : H3) (R : Set (ℝ × ℝ)) (hr : UniversallyBaire.{u} R) :
    ∃ S : Set (ℝ × ℝ), UniversallyBaire.{u} S ∧ S ⊆ R ∧
      ∀ x : ℝ, (∃ y : ℝ, (x, y) ∈ R) → ∃! y : ℝ, (x, y) ∈ S := by
  let D := {p : ℝ × ℝ | ∃ r : ℚ, (p.1, (r : ℝ)) ∈ R}
  have hd : UniversallyBaire.{u} D := by
    have eq : D = ⋃ r : ℚ, {p : ℝ × ℝ | (p.1, (r : ℝ)) ∈ R} := by
      ext p
      simp [D]
    rw [eq]
    refine ub_some _ ?_
    intro r X _ f hf
    exact hr X (fun a => ((f a).1, (r : ℝ))) (hf.fst.prodMk continuous_const)
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  have hit (x : ℝ) (hx : ∃ y, (x, y) ∈ R ∩ D) : ∃ i, (x, (q i : ℝ)) ∈ R ∩ D := by
    obtain ⟨y, _, r, hy⟩ := hx
    obtain ⟨i, rfl⟩ := hq r
    exact ⟨i, hy, q i, hy⟩
  obtain ⟨P, hp, hpi, hpu⟩ := select_list _ (ub_inter hr hd)
    (fun i _ => (q i : ℝ)) (fun _ => continuous_const) hit
  have miss (x : ℝ) (r : ℚ) : (x, (r : ℝ)) ∉ R \ D :=
    fun h => h.2 ⟨r, h.1⟩
  obtain ⟨S, hs, hsi, hsu⟩ := residual_selection h1 h2 h3 _ (ub_diff hr hd) miss
  refine ⟨P ∪ S, ub_union hp hs, Set.union_subset (hpi.trans Set.inter_subset_left)
    (hsi.trans Set.sdiff_subset), ?_⟩
  rintro x ⟨y, hy⟩
  by_cases h : ∃ r : ℚ, (x, (r : ℝ)) ∈ R
  · obtain ⟨z, hz, hu⟩ := hpu x ⟨y, hy, h⟩
    refine ⟨z, Or.inl hz, ?_⟩
    rintro w (hw|hw)
    · exact hu w hw
    · exact ((hsi hw).2 h).elim
  · obtain ⟨z, hz, hu⟩ := hsu x ⟨y, hy, h⟩
    refine ⟨z, Or.inr hz, ?_⟩
    rintro w (hw|hw)
    · exact (h (hpi hw).2).elim
    · exact hu w hw

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_284934.main := by
  exact combine

end OMA.R_mo_284934_R1
