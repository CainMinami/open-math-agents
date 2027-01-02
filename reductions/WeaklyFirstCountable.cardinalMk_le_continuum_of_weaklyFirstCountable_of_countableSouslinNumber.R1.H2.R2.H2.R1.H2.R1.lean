import OMAReductions.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1_H2_R2_H2_R1
import Mathlib

/-!
# A local criterion for small density

In a ccc space it suffices to find in each open region a small set D
and a small family of open sets such that each open set missing D
also misses some family member. The local family need not be a basis.
We use this to localize the remaining case of Arhangel'skii's Problem 4.
-/

-- Credit: @kumagi
-- Source: https://www.mathnet.ru/eng/basm344 (Problem 4)
namespace OMA.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1_H2_R2_H2_R1_H2_R1
open Cardinal Set TopologicalSpace Topology WeaklyFirstCountable
open WeaklyFirstCountableTopology

/-- A local test for density using two families of size at most continuum. -/
def H1 : Prop := ∀ (X : Type) [TopologicalSpace X] [RegularSpace X]
    [HasCountableSouslinNumber X],
    (∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ (D : Set X) (G : Set (Set X)), #D ≤ 𝔠 ∧ #G ≤ 𝔠 ∧ D ⊆ U ∧
        ∀ W : Set X, IsOpen W → Disjoint D (closure W) →
          ∃ O ∈ G, IsOpen O ∧ O.Nonempty ∧ O ⊆ U ∧ Disjoint O W) →
    ∃ D : Set X, #D ≤ 𝔠 ∧ Dense D

/-- Remaining obstruction: can the basic sets be thinned simultaneously
on every small set of centres, so that even countable unions stay nowhere
dense, in a region where points with only large basic sets are dense? -/
def H2 : Prop := ∀ (X : Type) [TopologicalSpace X] [T35Space X]
    [HasCountableSouslinNumber X] (V : X → ℕ → Set X),
    (∀ x, Antitone (V x) ∧ ∀ n, x ∈ V x n) →
    (∀ O : Set X, IsOpen O ↔ ∀ x ∈ O, ∃ k, V x k ⊆ O) →
    ¬ FirstCountableTopology X → ¬ SeparableSpace X →
    ∀ U : Set X, IsOpen U → U.Nonempty →
      (∀ S : Set X, S ⊆ U → #S ≤ 𝔠 → IsNowhereDense S) →
      (∀ W : Set X, IsOpen W → W.Nonempty → W ⊆ U →
        ∃ x ∈ W, ∀ n, 𝔠 < #(V x n)) →
      (∀ D : Set X, D ⊆ U → #D ≤ 𝔠 → ∃ f : D → ℕ,
        (∀ x : D, V x (f x) ⊆ U) ∧
        ∀ a : ℕ → D, IsNowhereDense (⋃ i, V (a i) (f (a i)))) → False

-- Credit: @ordinarybob
-- Credit: @longvvy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WeaklyFirstCountable.cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber.R1.H2.R2.H2.R1.H1.lean
-- Adapt their closing argument to a single row with set-valued outputs.
lemma sequence_bound {Y : Type} (h : #Y ≤ 𝔠) : #(ℕ → Y) ≤ 𝔠 := by
  rw [← power_def, mk_nat]
  exact (power_le_power_right h).trans_eq continuum_power_aleph0

private lemma union_bound {I Y : Type} {s : I → Set Y} (hI : #I ≤ 𝔠)
    (hs : ∀ i, #(s i) ≤ 𝔠) : #(⋃ i, s i) ≤ 𝔠 :=
  (mk_iUnion_le s).trans (mul_le_of_le aleph0_le_continuum hI (ciSup_le' hs))

/-- Close under an operation with countably many inputs and up to continuum many outputs. -/
private lemma small_family {Y : Type} (e : Y) (F : (ℕ → Y) → Set Y)
    (size : ∀ f, #(F f) ≤ 𝔠) :
    ∃ B : Set Y, #B ≤ 𝔠 ∧ e ∈ B ∧ ∀ f : ℕ → B, F (fun i => f i) ⊆ B := by
  let I := (ℵ₁ : Cardinal.{0}).ord.ToType
  have hI : #I = ℵ₁ := mk_ord_toType ℵ₁
  have hle := hI.le.trans aleph_one_le_continuum
  let step (S : Set Y) := insert e (⋃ f : ℕ → S, F fun i => f i)
  let B : I → Set Y := WellFoundedLT.fix fun i rec => step (⋃ j : Iio i, rec j.1 j.2)
  have eqn (i : I) : B i = step (⋃ j : Iio i, B j.1) := WellFoundedLT.fix_eq _ i
  have bound (i : I) : #(B i) ≤ 𝔠 := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [eqn]
      have hu : #(⋃ j : Iio i, B j.1) ≤ 𝔠 :=
        union_bound ((mk_set_le _).trans hle) fun j => ih j.1 j.2
      refine mk_insert_le.trans (add_le_of_le aleph0_le_continuum ?_
        (one_le_aleph0.trans aleph0_le_continuum))
      exact union_bound (sequence_bound hu) fun _ => size _
  refine ⟨⋃ i, B i, union_bound hle bound, ?_, ?_⟩
  · have hne : Nonempty I := mk_ne_zero_iff.mp (by
      rw [hI]
      exact (aleph0_pos.trans aleph0_lt_aleph_one).ne')
    obtain ⟨i⟩ := hne
    exact mem_iUnion.mpr ⟨i, by rw [eqn]; exact mem_insert _ _⟩
  intro f y hy
  choose g hg using fun k => mem_iUnion.mp (f k).property
  have hcof : Order.cof I = ℵ₁ := (Ordinal.cof_toType _).trans isRegular_aleph_one.cof_ord
  have hsmall : #(range g) < Order.cof I :=
    (countable_range g).le_aleph0.trans_lt (aleph0_lt_aleph_one.trans_eq hcof.symm)
  obtain ⟨i, hi⟩ := not_isCofinal_iff.mp (fun h => hsmall.not_ge (Order.cof_le h))
  let u : ℕ → (⋃ j : Iio i, B j.1) := fun k =>
    ⟨f k, mem_iUnion.mpr ⟨⟨g k, hi _ (mem_range_self k)⟩, hg k⟩⟩
  refine mem_iUnion.mpr ⟨i, ?_⟩
  rw [eqn]
  exact Or.inr (mem_iUnion.mpr ⟨u, hy⟩)

private lemma cellular_countable {X : Type} [TopologicalSpace X] [HasCountableSouslinNumber X]
    {D : Set (Set X)} (hD : IsCellularFamily X D) : D.Countable := by
  apply le_aleph0_iff_set_countable.mp
  refine le_trans ?_ (HasCountableSouslinNumber.souslinNumber_le (X := X))
  unfold souslinNumber
  refine le_ciSup (f := fun A : {A : Set (Set X) // IsCellularFamily X A} => #(A : Set (Set X)))
    ?_ ⟨D, hD⟩
  refine ⟨#(Set X), ?_⟩
  rintro _ ⟨A, rfl⟩
  exact mk_set_le A.val

/-- Enumerate a maximal cellular family avoiding W, padding the empty family with ∅. -/
private lemma maximal_row {X : Type} [TopologicalSpace X] [HasCountableSouslinNumber X]
    {B : Set (Set X)} (he : ∅ ∈ B) (W : Set X) :
    ∃ f : ℕ → B, Disjoint (⋃ m, (f m : Set X)) W ∧
      ∀ V ∈ B, IsOpen V → V.Nonempty → Disjoint V W → ¬ Disjoint V (⋃ m, (f m : Set X)) := by
  let P (V : Set X) := V ∈ B ∧ IsOpen V ∧ V.Nonempty ∧ Disjoint V W
  let S := {D : Set (Set X) | D.PairwiseDisjoint id ∧ ∀ V ∈ D, P V}
  obtain ⟨D, hD⟩ := zorn_subset S fun c hc hchain => by
    refine ⟨⋃₀ c, ⟨hchain.pairwise_sUnion.mpr fun d hd => (hc hd).1, ?_⟩,
      fun _ hd => subset_sUnion_of_mem hd⟩
    rintro V ⟨d, hd, hv⟩
    exact (hc hd).2 V hv
  have hd : D.PairwiseDisjoint id := hD.prop.1
  have hp : ∀ V ∈ D, P V := hD.prop.2
  have hcnt : D.Countable :=
    cellular_countable ⟨hd, fun V hv => ⟨(hp V hv).2.1, (hp V hv).2.2.1⟩⟩
  obtain ⟨g, hg⟩ := (hcnt.insert ∅).exists_eq_range (insert_nonempty _ _)
  have hgB : range g ⊆ B := hg ▸ insert_subset he (fun V hv => (hp V hv).1)
  refine ⟨fun m => ⟨g m, hgB (mem_range_self m)⟩, ?_⟩
  change Disjoint (⋃ m, g m) W ∧ ∀ V ∈ B, IsOpen V → V.Nonempty →
    Disjoint V W → ¬ Disjoint V (⋃ m, g m)
  rw [← sUnion_range, ← hg, sUnion_insert, empty_union]
  refine ⟨disjoint_sUnion_left.mpr fun V hv => (hp V hv).2.2.2, ?_⟩
  intro V hv ho hn hw hdis
  have hins : insert V D ∈ S :=
    ⟨hd.insert fun _ ha _ => disjoint_sUnion_right.mp hdis _ ha,
      forall_mem_insert.mpr ⟨⟨hv, ho, hn, hw⟩, hp⟩⟩
  have hvD : V ∈ D := hD.eq_of_subset hins (subset_insert V D) ▸ mem_insert V D
  obtain ⟨x, hx⟩ := hn
  exact disjoint_left.mp hdis hx (subset_sUnion_of_mem hvD hx)

/-- The maximal row avoiding W leaves an open region containing W.
The family chosen there has already been included. Thus if all its
sample points miss W, the row cannot have been maximal. -/
theorem localToGlobal : H1 := by
  classical
  intro X _ _ _ test
  let R (f : ℕ → Set X) := (closure (⋃ i, f i))ᶜ
  have packet (f : ℕ → Set X) :
      ∃ (D : Set X) (G : Set (Set X)), #D ≤ 𝔠 ∧ #G ≤ 𝔠 ∧
        ((R f).Nonempty → ∀ W : Set X, IsOpen W → Disjoint D (closure W) →
          ∃ O ∈ G, IsOpen O ∧ O.Nonempty ∧ O ⊆ R f ∧ Disjoint O W) := by
    by_cases h : (R f).Nonempty
    · obtain ⟨D, G, d, g, _, t⟩ := test _ isClosed_closure.isOpen_compl h
      exact ⟨D, G, d, g, fun _ => t⟩
    exact ⟨∅, ∅, by simp, by simp, fun he => (h he).elim⟩
  choose D G d g t using packet
  obtain ⟨B, hB, he, close⟩ := small_family ∅ G g
  let val (f : ℕ → B) : ℕ → Set X := fun i => f i
  refine ⟨⋃ f : ℕ → B, D (val f), union_bound (sequence_bound hB) (fun _ => d _),
    dense_iff_inter_open.mpr ?_⟩
  intro T ot nt
  by_contra none
  obtain ⟨z, hz⟩ := nt
  obtain ⟨K, kn, kc, kt⟩ := exists_mem_nhds_isClosed_subset (ot.mem_nhds hz)
  let W := interior K
  have ow : IsOpen W := isOpen_interior
  have nw : W.Nonempty := ⟨z, mem_interior_iff_mem_nhds.mpr kn⟩
  have subT : closure W ⊆ T := (closure_minimal interior_subset kc).trans kt
  obtain ⟨f, dis, mx⟩ := maximal_row he W
  have non : (R (val f)).Nonempty :=
    nw.mono fun _ hw => disjoint_right.mp (dis.closure_left ow) hw
  have miss : Disjoint (D (val f)) (closure W) :=
    disjoint_left.mpr fun x hx hw => none ⟨x, subT hw, mem_iUnion.mpr ⟨f, hx⟩⟩
  obtain ⟨O, hO, oo, no, sub, away⟩ := t (val f) non W ow miss
  exact mx O (close f hO) oo no away (disjoint_left.mpr fun _ hx hy => sub hx (subset_closure hy))

/-- A small subset whose closure has interior in U suffices on its own. -/
theorem somewhere {X : Type} [TopologicalSpace X] {U S : Set X} (o : IsOpen U)
    (sub : S ⊆ U) (small : #S ≤ 𝔠) (h : ¬ IsNowhereDense S) :
    ∃ (D : Set X) (G : Set (Set X)), #D ≤ 𝔠 ∧ #G ≤ 𝔠 ∧ D ⊆ U ∧
        ∀ W : Set X, IsOpen W → Disjoint D (closure W) →
          ∃ O ∈ G, IsOpen O ∧ O.Nonempty ∧ O ⊆ U ∧ Disjoint O W := by
  have ne : (interior (closure S)).Nonempty := nonempty_iff_ne_empty.mpr h
  obtain ⟨x, hx⟩ := ne
  obtain ⟨y, hy, ys⟩ := mem_closure_iff.mp (interior_subset hx)
    _ isOpen_interior hx
  let O := interior (closure S) ∩ U
  refine ⟨S, {O}, small, by rw [mk_singleton]; exact one_le_aleph0.trans aleph0_le_continuum,
    sub, ?_⟩
  intro W ow dis
  exact ⟨O, mem_singleton _, isOpen_interior.inter o, ⟨y, hy, sub ys⟩,
    inter_subset_right, ((dis.mono_right subset_closure).closure_left ow).mono_left (inter_subset_left.trans interior_subset)⟩

/-- An unsuccessful local test gives *one* choice of indices for D
which works for all sequences of centres in D at once. -/
theorem simultaneous {X : Type} [TopologicalSpace X] {U : Set X} (o : IsOpen U)
    (V : X → ℕ → Set X) (op : ∀ O : Set X, IsOpen O ↔ ∀ x ∈ O, ∃ k, V x k ⊆ O)
    (fail : ¬ (∃ (D : Set X) (G : Set (Set X)), #D ≤ 𝔠 ∧ #G ≤ 𝔠 ∧ D ⊆ U ∧
        ∀ W : Set X, IsOpen W → Disjoint D (closure W) →
          ∃ O ∈ G, IsOpen O ∧ O.Nonempty ∧ O ⊆ U ∧ Disjoint O W)) :
    ∀ D : Set X, D ⊆ U → #D ≤ 𝔠 → ∃ f : D → ℕ,
        (∀ x : D, V x (f x) ⊆ U) ∧
        ∀ a : ℕ → D, IsNowhereDense (⋃ i, V (a i) (f (a i))) := by
  classical
  intro D sub small
  let piece (a : ℕ → D × ℕ) := ⋃ i, V (a i).1 (a i).2
  let G := range fun a => interior (closure (piece a)) ∩ U
  have prod : #(D × ℕ) ≤ 𝔠 := by
    rw [mk_prod, lift_id, lift_id, mk_nat]
    exact mul_le_of_le aleph0_le_continuum small aleph0_le_continuum
  have g : #G ≤ 𝔠 := mk_range_le.trans (sequence_bound prod)
  have miss : ¬ (∀ W : Set X, IsOpen W → Disjoint D (closure W) →
      ∃ O ∈ G, IsOpen O ∧ O.Nonempty ∧ O ⊆ U ∧ Disjoint O W) :=
    fun h => fail ⟨D, G, small, g, sub, h⟩
  push Not at miss
  obtain ⟨W, ow, away, block⟩ := miss
  have pick (x : D) : ∃ k, V x k ⊆ U ∩ (closure W)ᶜ :=
    (op _).mp (o.inter isClosed_closure.isOpen_compl) x
      ⟨sub x.property, disjoint_left.mp away x.property⟩
  choose f hf using pick
  refine ⟨f, fun x => (hf x).trans inter_subset_left, ?_⟩
  intro a
  let b := fun i => (a i, f (a i))
  have inc : piece b ⊆ U ∩ (closure W)ᶜ := iUnion_subset fun i => hf (a i)
  have dis : Disjoint (piece b) W :=
    disjoint_left.mpr fun _ hx hw => (inc hx).2 (subset_closure hw)
  change interior (closure (piece b)) = ∅
  by_contra hn
  have ne := nonempty_iff_ne_empty.mpr hn
  obtain ⟨x, hx⟩ := ne
  obtain ⟨y, hy, ys⟩ := mem_closure_iff.mp (interior_subset hx) _ isOpen_interior hx
  exact block _ (mem_range_self b) (isOpen_interior.inter o) ⟨y, hy, (inc ys).1⟩
    inter_subset_right ((dis.closure_left ow).mono_left (inter_subset_left.trans interior_subset))

/-- If each point of W has even one small weak basic set, saturating
one point in countably many rounds produces a small nonempty open
subset of W. No openness of the individual basic sets is assumed. -/
theorem saturate {X : Type} [TopologicalSpace X] (V : X → ℕ → Set X)
    (v : ∀ x, Antitone (V x) ∧ ∀ n, x ∈ V x n)
    (op : ∀ O : Set X, IsOpen O ↔ ∀ x ∈ O, ∃ k, V x k ⊆ O)
    {W : Set X} (o : IsOpen W) (ne : W.Nonempty)
    (small : ∀ x ∈ W, ∃ n, #(V x n) ≤ 𝔠) :
    ∃ S : Set X, S ⊆ W ∧ #S ≤ 𝔠 ∧ IsOpen S ∧ S.Nonempty := by
  classical
  have pick (x : X) (hx : x ∈ W) : ∃ m : ℕ, V x m ⊆ W ∧ #(V x m) ≤ 𝔠 := by
    obtain ⟨n, hn⟩ := small x hx
    obtain ⟨k, hk⟩ := (op W).mp o x hx
    exact ⟨max k n, ((v x).1 (le_max_left k n)).trans hk,
      (mk_le_mk_of_subset ((v x).1 (le_max_right k n))).trans hn⟩
  choose! f hf using pick
  obtain ⟨a, ha⟩ := ne
  let step (S : Set X) := ⋃ x : S, V x (f x)
  let T := fun n : ℕ => Nat.rec (motive := fun _ => Set X) {a} (fun _ s => step s) n
  have bounds (n : ℕ) : T n ⊆ W ∧ #(T n) ≤ 𝔠 := by
    induction n with
    | zero =>
      exact ⟨singleton_subset_iff.mpr ha,
        (mk_singleton a).le.trans (one_le_aleph0.trans aleph0_le_continuum)⟩
    | succ n ih =>
      change step (T n) ⊆ W ∧ #(step (T n)) ≤ 𝔠
      exact ⟨iUnion_subset fun x => (hf x (ih.1 x.property)).1,
        union_bound ih.2 fun x => (hf x (ih.1 x.property)).2⟩
  refine ⟨⋃ n, T n, iUnion_subset fun n => (bounds n).1,
    union_bound (mk_nat.le.trans aleph0_le_continuum) (fun n => (bounds n).2),
    (op _).mpr ?_, ⟨a, mem_iUnion.mpr ⟨0, mem_singleton a⟩⟩⟩
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  refine ⟨f x, fun y hy => mem_iUnion.mpr ⟨n + 1, ?_⟩⟩
  change y ∈ step (T n)
  exact mem_iUnion.mpr ⟨⟨x, hn⟩, hy⟩

/-- Conversely the original density assertion already excludes the
first condition on the open region. Thus the remaining obstruction
is exact even with all the simultaneous thinning requirements. -/
theorem recover (sol : OMA.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1_H2_R2_H2_R1.H2) : H2 := by
  intro X t ht ccc V v op nf ns U o ne barren _ _
  obtain ⟨D, small, dense⟩ := sol X t ht ⟨V, v, op⟩ ccc nf ns
  have h := barren (U ∩ D) inter_subset_left ((mk_le_mk_of_subset inter_subset_right).trans small)
  have sub : U ⊆ closure (U ∩ D) := by
    intro x hx
    apply mem_closure_iff.mpr
    intro W ow hw
    obtain ⟨y, ⟨yw, yu⟩, yd⟩ :=
      dense_iff_inter_open.mp dense _ (ow.inter o) ⟨x, hw, hx⟩
    exact ⟨y, yw, yu, yd⟩
  exact (ne.mono (interior_maximal sub o)).ne_empty h

theorem main : H1 → H2 → OMA.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1_H2_R2_H2_R1.H2 := by
  intro global residual X t ht weak ccc nf ns
  obtain ⟨V, v, op⟩ := nhds_countable_weak_basis (X := X)
  apply global X
  intro U o ne
  by_contra fail
  have barren (S : Set X) (sub : S ⊆ U) (small : #S ≤ 𝔠) : IsNowhereDense S := by
    by_contra h
    exact fail (somewhere o sub small h)
  apply residual X V v op nf ns U o ne barren _ (simultaneous o V op fail)
  intro W ow nw wu
  by_contra! bad
  obtain ⟨S, sw, size, os, sn⟩ := saturate V v op ow nw bad
  have no := barren S (sw.trans wu) size
  obtain ⟨x, hx⟩ := sn
  have h : x ∈ interior (closure S) := interior_maximal subset_closure os hx
  exact (nonempty_iff_ne_empty.mp ⟨x, h⟩) no

end OMA.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1_H2_R2_H2_R1_H2_R1
