import OMAReductions.R_mo_333509_R1
import Mathlib

-- Reduction mo-333509.R1.H1.R1 of step mo-333509.R1.H1
-- Credit: @kumagi

/-!
# Disjoint refinement of a null-preserving relation

Instead of constructing disjoint null fibers, one can seek a relation
of bounded multiplicity from points to labels. Its recurrent labels
must form a nonnull set. The disjoint refinement is purely combinatorial.
-/

namespace OMA.R_mo_333509_R1_H1_R1
open Set MeasureTheory
open Cardinal hiding univ
open scoped Cardinal Pointwise

/-- Use a well ordering with all proper initial segments smaller than κ.
Singular cardinals are allowed. -/
lemma distinct_choices {I : Type} {κ : Cardinal.{0}} (bound : #I ≤ κ)
    (S : I → Set ℝ) (big : ∀ i, κ ≤ #(S i)) :
    ∃ f : I → ℝ, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  classical
  let O := κ.ord.ToType
  obtain ⟨e : I ↪ O⟩ := (Cardinal.le_def _ _).mp
    (bound.trans (Cardinal.mk_ord_toType κ).ge)
  let R := fun i j : I => e i < e j
  have wf : WellFounded R := InvImage.wf e wellFounded_lt
  have few (i : I) : #({j | R j i} : Set I) < κ := by
    have lt : #(Iio (e i)) < κ := by
      simpa [O] using Cardinal.mk_Iio_lt (e i) (by simp [O])
    exact lt_of_le_of_lt (Cardinal.mk_preimage_of_injective e _ e.injective) lt
  have fresh (i : I) (g : ∀ j : I, R j i → ℝ) :
      ∃ x ∈ S i, ∀ j (h : R j i), x ≠ g j h := by
    let q := fun j : {j | R j i} => g j j.property
    by_contra! bad
    have sub : S i ⊆ range q := by
      intro x hx
      obtain ⟨j,h,hj⟩ := bad x hx
      exact ⟨⟨j,h⟩,hj.symm⟩
    exact (few i).not_ge ((big i).trans
      ((Cardinal.mk_le_mk_of_subset sub).trans Cardinal.mk_range_le))
  let F (i : I) (g : ∀ j : I, R j i → ℝ) := (fresh i g).choose
  let f := wf.fix (C := fun _ => ℝ) F
  have spec (i : I) : f i ∈ S i ∧ ∀ j, R j i → f i ≠ f j := by
    have eq : f i = F i (fun j _ => f j) := wf.fix_eq F i
    have t := (fresh i (fun j _ => f j)).choose_spec
    exact ⟨eq.symm ▸ t.1,fun j h => ne_of_eq_of_ne eq (t.2 j h)⟩
  refine ⟨f,?_,fun i => (spec i).1⟩
  intro i j h
  rcases lt_trichotomy (e i) (e j) with l|eq|l
  · exact ((spec j).2 i l h.symm).elim
  · exact e.injective eq
  exact ((spec i).2 j l h).elim

lemma local_refinement {I : Type} {κ : Cardinal.{0}} (hk : ℵ₀ ≤ κ)
    (S : I → Set ℝ) (big : ∀ i, κ ≤ #(S i)) (D : Set I) (bd : #D ≤ κ) :
    ∃ G : I → Set ℝ, (∀ i ∈ D, G i ⊆ S i ∧ #(G i) = κ) ∧
      D.PairwiseDisjoint G := by
  classical
  let O := κ.ord.ToType
  have sz : #(D × O) ≤ κ := by
    rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_ord_toType]
    exact (mul_le_mul_left bd _).trans_eq (Cardinal.mul_eq_self hk)
  obtain ⟨f,inj,mem⟩ := distinct_choices sz (fun j => S j.1.val) (fun _ => big _)
  let G (i : I) := if h : i ∈ D then range (fun o : O => f (⟨i,h⟩,o)) else ∅
  refine ⟨G,?_,?_⟩
  · intro i hi
    simp only [G,dif_pos hi]
    constructor
    · rintro _ ⟨o,rfl⟩
      exact mem (⟨i,hi⟩,o)
    have hinj : Function.Injective (fun o : O => f (⟨i,hi⟩,o)) :=
      fun _ _ h => congrArg Prod.snd (inj h)
    simpa [O] using Cardinal.mk_range_eq_of_injective hinj
  intro i hi j hj ne
  change Disjoint (G i) (G j)
  simp only [G,dif_pos hi,dif_pos hj]
  apply Set.disjoint_left.mpr
  rintro x ⟨u,rfl⟩ ⟨v,h⟩
  exact ne (congrArg (fun t : D × O => t.1.val) (inj h.symm))

lemma union_bound {I J : Type} {κ : Cardinal.{0}} (hk : ℵ₀ ≤ κ)
    (hi : #I ≤ κ) (f : I → Set J) (hf : ∀ i, #(f i) ≤ κ) :
    #(⋃ i, f i) ≤ κ := by
  refine (Cardinal.mk_iUnion_le f).trans ?_
  exact (mul_le_mul' hi (ciSup_le' hf)).trans_eq (Cardinal.mul_eq_self hk)

/-- A component of a graph with all degrees at most κ has size at most κ. -/
lemma accessible_bound {I : Type} {κ : Cardinal.{0}} (hk : ℵ₀ ≤ κ)
    (R : I → I → Prop) (deg : ∀ i, #({j | R i j} : Set I) ≤ κ) (i : I) :
    #({j | Relation.ReflTransGen R i j} : Set I) ≤ κ := by
  let next (A : Set I) := ⋃ a : A, {j | R a j}
  let B : ℕ → Set I := Nat.rec {i} (fun _ A => next A)
  have le (n : ℕ) : #↥(B n) ≤ κ := by
    induction n with
    | zero =>
      change #({i} : Set I) ≤ κ
      rw [Cardinal.mk_singleton]
      exact one_le_aleph0.trans hk
    | succ n ih =>
      exact union_bound hk ih (fun a : ↥(B n) => {j | R a.val j})
        (fun a => deg a.val)
  refine le_trans (Cardinal.mk_le_mk_of_subset ?_)
    (union_bound hk (Cardinal.mk_nat.trans_le hk) B le)
  intro j hj
  change Relation.ReflTransGen R i j at hj
  induction hj with
  | refl => exact mem_iUnion.mpr ⟨0,rfl⟩
  | @tail j k _ edge ih =>
    obtain ⟨n,hn⟩ := mem_iUnion.mp ih
    refine mem_iUnion.mpr ⟨n+1,?_⟩
    change k ∈ next (B n)
    exact mem_iUnion.mpr ⟨⟨j,hn⟩,edge⟩

/-- No bound on the number of labels is needed. -/
lemma refine_bounded {I : Type} {κ : Cardinal.{0}} (hk : ℵ₀ ≤ κ)
    (S : I → Set ℝ) (big : ∀ i, κ ≤ #(S i))
    (mult : ∀ x, #({i | x ∈ S i} : Set I) ≤ κ) :
    ∃ G : I → Set ℝ, (∀ i, G i ⊆ S i ∧ #(G i) = κ) ∧
      Pairwise fun i j => Disjoint (G i) (G j) := by
  classical
  choose T sub card using fun i => Cardinal.le_mk_iff_exists_subset.mp (big i)
  let R (i j : I) := ∃ x ∈ T i, x ∈ T j
  have deg (i : I) : #({j | R i j} : Set I) ≤ κ := by
    refine le_trans (Cardinal.mk_le_mk_of_subset ?_)
      (union_bound hk (card i).le (fun x : T i => {j | x.val ∈ S j}) (fun _ => mult _))
    rintro j ⟨x,hx,hj⟩
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,sub j hj⟩
  let component (i : I) := {j | Relation.ReflTransGen R i j}
  have mem (i : I) : i ∈ component i := Relation.ReflTransGen.refl
  have agree (i j : I) (h : R i j) : component i = component j := by
    obtain ⟨x,hx,hy⟩ := h
    ext k
    constructor
    · exact fun p => Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single (show R j i from ⟨x,hy,hx⟩)) p
    exact fun p => Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (show R i j from ⟨x,hx,hy⟩)) p
  choose G spec disj using fun D hD => local_refinement hk T (fun i => (card i).ge) D hD
  have bd (i : I) : #(component i) ≤ κ := accessible_bound hk R deg i
  let F := fun i => G (component i) (bd i) i
  have hs (i : I) : F i ⊆ T i ∧ #(F i) = κ := spec _ (bd i) i (mem i)
  refine ⟨F,fun i => ⟨(hs i).1.trans (sub i),(hs i).2⟩,?_⟩
  intro i j ne
  apply Set.disjoint_left.mpr
  intro x hx hy
  have eq := agree i j ⟨x,(hs i).1 hx,(hs j).1 hy⟩
  have jmem : j ∈ component i := eq.symm ▸ mem j
  have same : F j = G (component i) (bd i) j := by
    have compat (U V : Set I) (hu : #U ≤ κ) (hv : #V ≤ κ) (e : U = V) :
        G U hu j = G V hv j := by subst V; rfl
    exact compat _ _ _ _ eq.symm
  rw [same] at hy
  exact Set.disjoint_left.mp (disj _ (bd i) (mem i) jmem ne) hx hy

def H1 : Prop := ∀ (I : Type) (κ : Cardinal.{0}), ℵ₀ ≤ κ →
    ∀ S : I → Set ℝ, (∀ i, κ ≤ #(S i)) →
    (∀ x, #({i | x ∈ S i} : Set I) ≤ κ) →
    ∃ G : I → Set ℝ, (∀ i, G i ⊆ S i ∧ #(G i) = κ) ∧
      Pairwise fun i j => Disjoint (G i) (G j)

theorem H1_holds : H1 := fun _ _ => refine_bounded

/-- A null-preserving relation with at most κ outputs per input and
at least κ inputs per frequent output can be made single-valued.
No measurability or regularity of κ is needed. -/
lemma realize (refineRows : H1) {C : Set (Set ℝ)}
    (basis : ∀ N : Set ℝ, volume N = 0 → ∃ B ∈ C, N ⊆ B)
    {κ : Cardinal.{0}} (large : ℵ₁ ≤ κ) (T : ℝ → Set ℝ)
    (limit : ∀ x, #(T x) ≤ κ)
    (safe : ∀ B ∈ C, volume (⋃ x ∈ B, T x) = 0)
    (positive : volume {y | κ ≤ #({x | y ∈ T x} : Set ℝ)} ≠ 0) :
    ∃ f : ℝ → ℝ, OMA.S_mo_333509.LuzinN f ∧
      ∃ A : Set ℝ, volume A ≠ 0 ∧ ∀ y ∈ A, ¬ (f ⁻¹' {y}).Countable := by
  classical
  let A := {y | κ ≤ #({x | y ∈ T x} : Set ℝ)}
  let S := fun i : A => {x | i.val ∈ T x}
  have many (i : A) : κ ≤ #(S i) := i.property
  have few (x : ℝ) : #({i : A | x ∈ S i} : Set A) ≤ κ := by
    exact (Cardinal.mk_preimage_of_injective (fun i : A => i.val) (T x)
      Subtype.val_injective).trans (limit x)
  obtain ⟨G,hG,dj⟩ := refineRows A κ (aleph0_lt_aleph_one.le.trans large) S many few
  choose F inside size using fun i =>
    Cardinal.le_mk_iff_exists_subset.mp (large.trans (hG i).2.ge)
  refine OMA.R_mo_333509_R1.witness_of_thin_fibers F positive size ?_ ?_
  · intro i j ne
    exact (dj ne).mono (inside i) (inside j)
  intro N hN
  obtain ⟨B,b,sub⟩ := basis N hN
  apply measure_mono_null _ (safe B b)
  rintro _ ⟨i, ⟨x,hx,nx⟩,rfl⟩
  exact mem_iUnion₂.mpr ⟨x,sub nx,(hG i).1 (inside i hx)⟩

/-- A localized translation criterion. The shifts need not form a
subgroup. Their saturations only have to be null on one nonnull set A.
All sets and all images are interpreted using outer measure. -/
lemma localized {A S : Set ℝ} (pos : volume A ≠ 0) (unc : ¬S.Countable)
    {C : Set (Set ℝ)} (basis : ∀ N : Set ℝ, volume N = 0 → ∃ B ∈ C, N ⊆ B)
    (localNull : ∀ B ∈ C, volume (A ∩ (B + S)) = 0) :
    ∃ f : ℝ → ℝ, OMA.S_mo_333509.LuzinN f ∧
      ∃ U : Set ℝ, volume U ≠ 0 ∧ ∀ y ∈ U, ¬ (f ⁻¹' {y}).Countable := by
  let T := fun x : ℝ => A ∩ ((fun s : ℝ => x + s) '' S)
  have size : ℵ₁ ≤ #S :=
    aleph_one_le_iff.mpr (lt_of_not_ge fun h => unc (le_aleph0_iff_set_countable.mp h))
  refine realize H1_holds basis size T ?_ ?_ ?_
  · intro x
    exact (Cardinal.mk_le_mk_of_subset inter_subset_right).trans Cardinal.mk_image_le
  · intro B hB
    apply measure_mono_null _ (localNull B hB)
    intro y hy
    obtain ⟨x,hx,ya,s,hs,rfl⟩ := mem_iUnion₂.mp hy
    exact ⟨ya,x,hx,s,hs,rfl⟩
  intro hz
  apply pos
  apply measure_mono_null _ hz
  intro y hy
  let g : S → {x | y ∈ T x} :=
    fun t => ⟨y-t.val,hy,t.val,t.property,sub_add_cancel _ _⟩
  exact (Cardinal.le_def _ _).mpr ⟨⟨g,fun i j e => Subtype.ext
    (sub_right_injective (congrArg Subtype.val e))⟩⟩

/-- After ruling out localized translations, the remaining step asks for
an incidence relation on the null basis, with overlaps allowed. -/
def H2 : Prop :=
  ¬ (∃ S : Set ℝ, ¬ S.Countable ∧ ∀ N : Set ℝ, volume N = 0 → (S ∩ N).Countable) →
  ∀ C : Set (Set ℝ), ℵ₁ < #C → (∀ N ∈ C, volume N = 0) →
    (∀ N : Set ℝ, volume N = 0 → ∃ B ∈ C, N ⊆ B) →
    (∀ D : Set (Set ℝ), (∀ N ∈ D, volume N = 0) →
      (∀ N : Set ℝ, volume N = 0 → ∃ B ∈ D, N ⊆ B) → #C ≤ #D) →
    (∃ D : Set (Set ℝ), #D < #C ∧ (∀ N ∈ D, volume N = 0) ∧ ⋃₀ D = Set.univ) →
    (∀ A S : Set ℝ, volume A ≠ 0 → ¬ S.Countable →
      ∃ B ∈ C, volume (A ∩ (B + S)) ≠ 0) →
    ∃ (κ : Cardinal.{0}) (T : ℝ → Set ℝ), ℵ₁ ≤ κ ∧ (∀ x, #(T x) ≤ κ) ∧
      (∀ B ∈ C, volume (⋃ x ∈ B, T x) = 0) ∧
      volume {y | κ ≤ #({x | y ∈ T x} : Set ℝ)} ≠ 0

theorem main : H1 → H2 → OMA.R_mo_333509_R1.H1 := by
  intro comb relation ns ng C hi nul basis minimal cover
  refine OMA.R_mo_333509_R1.null_thin_fibers_forward ?_
    (OMA.R_mo_333509_R1.uncountable_null_subsets_of_no_sierpinski ns)
  by_cases hit : ∀ A S : Set ℝ, volume A ≠ 0 → ¬ S.Countable →
      ∃ B ∈ C, volume (A ∩ (B + S)) ≠ 0
  · obtain ⟨κ,T,large,limit,safe,pos⟩ := relation ns C hi nul basis minimal cover hit
    exact realize comb basis large T limit safe pos
  push Not at hit
  obtain ⟨A,S,pos,unc,test⟩ := hit
  exact localized pos unc basis test

lemma converse (h : OMA.R_mo_333509_R1.H1) : H2 := by
  intro ns C hi nul basis minimal cover hitAll
  have ng : ¬ (∃ G : AddSubgroup ℝ, ¬ (G : Set ℝ).Countable ∧
      ∀ N : Set ℝ, volume N = 0 → volume (N + (G : Set ℝ)) = 0) := by
    rintro ⟨G,unc,tr⟩
    obtain ⟨B,hB,bad⟩ := hitAll Set.univ G (by simp) unc
    exact bad (measure_mono_null inter_subset_right (tr B (nul B hB)))
  obtain ⟨A,F,pos,size,dj,hit,_⟩ := h ns ng C hi nul basis minimal cover
  obtain ⟨f,hf,B,hB,fib⟩ :=
    OMA.R_mo_333509_R1.witness_of_thin_fibers F pos size dj hit
  refine ⟨ℵ₁,fun x => {f x},le_rfl,?_,?_,?_⟩
  · intro x
    rw [Cardinal.mk_singleton]
    exact one_le_aleph0.trans aleph0_lt_aleph_one.le
  · intro D hd
    apply measure_mono_null _ (hf D (nul D hd))
    intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp hy
    exact ⟨x,hx,(show y = f x from hxy).symm⟩
  intro hzero
  apply hB
  apply measure_mono_null _ hzero
  intro y hy
  apply aleph_one_le_iff.mpr
  apply lt_of_not_ge
  intro small
  apply fib y hy
  exact (Cardinal.le_aleph0_iff_set_countable.mp small).mono
    (fun x hx => (show f x = y from hx).symm)

end OMA.R_mo_333509_R1_H1_R1
