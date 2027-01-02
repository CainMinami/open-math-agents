import FormalConjectures.ErdosProblems.«1169»

-- Reduction Erdos1169.erdos_1169.R1 of Erdős Problem 1169
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Two sufficient combinatorial statements for the ordinal square

Call a set full if uncountably many rows have uncountably many points in the set.
A supported edge has uncountably many common neighbours in at least one row.

Suppose the positive partition relation holds. An edge relation meeting every
full set keeps that property when only supported edges are retained. Indeed, in
a full set avoiding those edges, schedule each uncountable row uncountably often. Each new
point can avoid completing triangles with earlier points by skipping countably
many offsets. The positive relation then gives a full independent set.

Use H1 to iterate this argument down to a family of almost disjoint predecessor
lists. For each uncountable set of rows, greedy colouring produces a member
whose list meets the set infinitely often. H2 gives two alternatives.
For the first, use the first differing bit of two row codes to ask the endpoints
to select one another. For the second, choose earlier rows directly and use
increasing offsets. Both constructions contradict the positive relation.

The first alternative is motivated by the onto colouring in the note by
PythonProgrammer77 on problem 1169 and Inamdar and Rinot, Was Ulam right? I, Fact 8.1.
Only the combinatorial implications are proved here.
-/

namespace OMA.R_Erdos1169_erdos_1169_R1

open Ordinal Cardinal Set
open scoped Cardinal
universe u

/-- Find a graph meeting every full set. After finitely many rounds keeping at
least the supported edges, each surviving edge must run from a row to one of
its listed predecessors. Different lists may intersect in finitely many rows. -/
def H1 : Prop :=
  let A := (ω_ (1 : Ordinal.{0})).ToType
  ∃ (n : ℕ) (D : ℕ → A × A → A × A → Prop) (L : A → Set A),
    (∀ m x y, D m x y → D m y x) ∧
    (∀ m x, ¬ D m x x) ∧
    (∀ S : Set (A × A), (¬ {i : A | ¬ {a : A | (i,a) ∈ S}.Countable}.Countable) →
      ∃ x ∈ S, ∃ y ∈ S, D 0 x y) ∧
    (∀ m < n, ∀ x y, D m x y →
      (∃ i : A, ¬ {b : A | D m x (i,b) ∧ D m y (i,b)}.Countable) → D (m+1) x y) ∧
    (∀ j, L j ⊆ Iio j) ∧
    (∀ i j, i ≠ j → (L i ∩ L j).Finite) ∧
    ∀ x y, D n x y → x.1 ∈ L y.1 ∨ y.1 ∈ L x.1

/-- Given almost disjoint predecessor lists with infinite traces on uncountable
sets, obtain either eventual surjectivity on every uncountable subfamily,
or choices of earlier rows. In the latter case two rows chosen together may
never choose each other, and every uncountable set has a member whose choices
meet the set at all but countably many stages. -/
def H2 : Prop :=
  let A := (ω_ (1 : Ordinal.{0})).ToType
  ∀ L : A → Set A, (∀ j, L j ⊆ Iio j) →
    (∀ i j, i ≠ j → (L i ∩ L j).Finite) →
    (∀ I : Set A, ¬ I.Countable → ∃ j ∈ I, (L j ∩ I).Infinite) →
    (∃ p : A → ℕ → A, ∀ U : Set A, ¬ U.Countable →
      ∃ n : ℕ, ∀ m ≥ n, ∀ j, ∃ b ∈ U, p b m = j) ∨
    (∃ P : A → A → Set A, (∀ i b, P i b ⊆ Iio i) ∧
      (∀ i b, ∀ j ∈ P i b, ∀ k ∈ P i b, ∀ d, j ∉ P k d) ∧
      ∀ I : Set A, ¬ I.Countable → ∃ j ∈ I, {d | Disjoint (P j d) I}.Countable)

lemma initial_segment {A : Type u} [LinearOrder A] [WellFoundedLT A]
    (hA : typeLT A = ω_ 1) (a : A) : (Iic a).Countable := by
  have h : typein (· < · : A → A → Prop) a < (ℵ_ 1).ord := by
    rw [ord_aleph, ← hA]
    exact typein_lt_type _ a
  rw [lt_ord, card_typein, ← not_le, aleph_one_le_iff, not_lt] at h
  have ht : (Iio a).Countable := le_aleph0_iff_set_countable.mp h
  exact (ht.insert a).mono fun b hb => (lt_or_eq_of_le hb).elim Or.inr Or.inl

lemma uncountable_base {A : Type u} [LinearOrder A] [WellFoundedLT A]
    (hA : typeLT A = ω_ 1) : Uncountable A := by
  rw [← aleph0_lt_mk_iff, ← card_type (· < · : A → A → Prop), hA, card_omega]
  exact aleph0_lt_aleph_one

-- Each source row has bounded image in the first coordinate. Two rows cannot
-- both send uncountably many points to the same target row.
lemma big_fibers {A : Type u} [LinearOrder A] [Uncountable A]
    (hc : ∀ a : A, (Iic a).Countable)
    (f : A × A → A × A) (hf : Function.Injective f)
    (hord : ∀ i j : A, i < j → ∀ x y : A,
      Prod.Lex (· < ·) (· < ·) (f (i,x)) (f (j,y))) :
    ¬ {a : A | ¬ {b : A | (a,b) ∈ Set.range f}.Countable}.Countable := by
  let B (i a : A) := {b : A | ∃ x : A, f (i,x) = (a,b)}
  have ex (i : A) : ∃ a, ¬ (B i a).Countable := by
    obtain ⟨j,hj⟩ : ∃ j, i < j := by
      by_contra! h
      exact Set.not_countable_univ ((hc i).mono fun a _ => h a)
    by_contra! h
    let c := (f (j,i)).1
    have ht : (⋃ a ∈ Iic c, (fun b => (a,b)) '' B i a).Countable :=
      (hc c).biUnion fun a _ => (h a).image _
    have hi : Function.Injective (fun x => f (i,x)) :=
      fun _ _ he => congrArg Prod.snd (hf he)
    apply Set.not_countable_univ ((ht.preimage hi).mono ?_)
    intro x _
    have hl : (f (i,x)).1 ≤ c := (Prod.lex_def.mp (hord i j hj x i)).elim
      le_of_lt (fun he => le_of_eq he.1)
    exact mem_iUnion₂.mpr ⟨_, hl, (f (i,x)).2, ⟨x, rfl⟩, rfl⟩
  choose r hr using ex
  have hd {i j : A} (hij : i < j) : r i ≠ r j := by
    intro eq
    obtain ⟨b, y, hy⟩ := Set.nonempty_iff_ne_empty.mpr
      (show B j (r j) ≠ ∅ from fun e => hr j (e ▸ Set.countable_empty))
    apply hr i
    apply (hc b).mono
    rintro a ⟨x,hx⟩
    have lt := Prod.lex_def.mp (hord i j hij x y)
    rw [hx, hy, eq] at lt
    exact lt.elim (fun h => (lt_irrefl _ h).elim) (fun h => h.2.le)
  have inj : Function.Injective r := by
    intro i j h
    exact le_antisymm (le_of_not_gt fun e => hd e h.symm) (le_of_not_gt fun e => hd e h)
  intro hs
  apply Set.not_countable_univ ((hs.preimage inj).mono ?_)
  intro i _ h
  apply hr i
  apply h.mono
  rintro b ⟨x,hx⟩
  exact Set.mem_range.mpr ⟨(i,x),hx⟩

-- Transport a graph on the product to the ordinal in the given statement.
lemma full_copy {A : Type u} [LinearOrder A] [WellFoundedLT A]
    (hA : typeLT A = ω_ 1)
    (E : A × A → A × A → Prop)
    (sym : ∀ x y, E x y → E y x)
    (tri : ∀ x y z, E x y → E y z → E z x → False)
    (hit : ∀ S : Set (A × A), (¬ {a : A | ¬ {b : A | (a,b) ∈ S}.Countable}.Countable) →
      ∃ x ∈ S, ∃ y ∈ S, E x y) :
    ¬ OrdinalRamsey ((ω_ (1 : Ordinal.{u})) ^ (2 : ℕ)) ((ω_ 1) ^ (2 : ℕ)) 3 := by
  let : Uncountable A := uncountable_base hA
  let D := (ω_ (1 : Ordinal.{u})) ^ (2 : ℕ)
  let L := Prod.Lex (· < · : A → A → Prop) (· < · : A → A → Prop)
  have he : type L = D := by
    dsimp [L, D]
    rw [hA, pow_two]
  obtain ⟨e⟩ : Nonempty ((· < · : D.ToType → D.ToType → Prop) ≃r L) :=
    type_eq.mp ((type_toType D).trans he.symm)
  let G : SimpleGraph D.ToType :=
    { Adj := fun x y => E (e x) (e y)
      symm := ⟨fun _ _ h => sym _ _ h⟩
      loopless := ⟨fun _ h => tri _ _ _ h h h⟩ }
  intro ram
  rcases ram Gᶜ G isCompl_compl.symm with ⟨S, hS, hs⟩ | ⟨S, hS, hs⟩
  · obtain ⟨g⟩ : Nonempty (L ≃r (· < · : S → S → Prop)) := type_eq.mp (he.trans hs.symm)
    let f (p : A × A) := e (g p).val
    have hi : Function.Injective f :=
      fun _ _ eq => g.injective (Subtype.ext (e.injective eq))
    have hf := big_fibers (initial_segment hA) f hi (fun i j h x y =>
      e.map_rel_iff.mpr (g.map_rel_iff.mpr (Prod.Lex.left x y h)))
    obtain ⟨_,⟨p,rfl⟩,_,⟨q,rfl⟩,hpq⟩ := hit _ hf
    have hadj : G.Adj (g p).val (g q).val := hpq
    exact ((G.compl_adj _ _).mp (hS (g p).property (g q).property hadj.ne)).2 hadj
  · have hcard : #S = ((3 : ℕ) : Cardinal) := by
      rw [← card_type (· < · : S → S → Prop), hs, ← card_nat]
      norm_num
    obtain ⟨p⟩ := mk_eq_nat_iff.mp hcard
    have b {i j : Fin 3} (hne : i ≠ j) :
        E (e (p.symm i).val) (e (p.symm j).val) :=
      hS (p.symm i).property (p.symm j).property
        (fun heq => hne (p.symm.injective (Subtype.ext heq)))
    exact tri _ _ _ (b (i := 0) (j := 1) (by decide)) (b (j := 2) (by decide)) (b (by decide))

-- Schedule every pair once. At stage k, even the union of the exclusions
-- imposed by all pairs of earlier vertices is countable.
lemma spread {A : Type u} [LinearOrder A] [WellFoundedLT A]
    (hA : typeLT A = ω_ 1)
    (ban : A × A → A × A → A → Set A)
    (hban : ∀ x y a, (ban x y a).Countable) :
    ∃ (e : A ≃ A × A) (g : A → A), Function.Injective g ∧
      ∀ i j k : A, i < k → j < k →
        g k ∉ ban ((e i).1, g i) ((e j).1, g j) (e k).1 := by
  classical
  have hU : Uncountable A := uncountable_base hA
  have hm : #A = #(A × A) := by
    rw [mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self (aleph0_lt_mk_iff.mpr hU).le]
  obtain ⟨e⟩ := Cardinal.eq.mp hm
  let P (k : A) (f : ∀ i : A, i < k → A) (t : A) : Prop :=
    (∀ (i : A) (hi : i < k), f i hi ≠ t) ∧
    ∀ (i j : A) (hi : i < k) (hj : j < k),
      t ∉ ban ((e i).1, f i hi) ((e j).1, f j hj) (e k).1
  have pick (k : A) (f : ∀ i : A, i < k → A) : ∃ t, P k f t := by
    have : Countable (Iio k) :=
      Set.countable_coe_iff.mpr ((initial_segment hA k).mono Iio_subset_Iic_self)
    let v (i : Iio k) := ((e i).1, f i i.property)
    have hbad : (Set.range (fun i : Iio k => f i i.property) ∪
        ⋃ i : Iio k, ⋃ j : Iio k, ban (v i) (v j) (e k).1).Countable :=
      (Set.countable_range _).union (Set.countable_iUnion fun i =>
        Set.countable_iUnion fun j => hban _ _ _)
    by_contra h
    apply Set.not_countable_univ (hbad.mono ?_)
    intro t _
    by_contra ht
    exact h ⟨t, (fun i hi heq => ht (Or.inl ⟨⟨i,hi⟩, heq⟩)),
      fun i j hi hj hb => ht (Or.inr (mem_iUnion.mpr ⟨⟨i,hi⟩,
        mem_iUnion.mpr ⟨⟨j,hj⟩, hb⟩⟩))⟩
  let F (k : A) (f : ∀ i : A, i < k → A) := (pick k f).choose
  let wf : WellFounded (· < · : A → A → Prop) := wellFounded_lt
  let g : A → A := wf.fix F
  have hg (k : A) : P k (fun i _ => g i) (g k) := by
    have he : g k = F k (fun i _ => g i) := WellFounded.fix_eq wf F k
    rw [he]
    exact (pick _ _).choose_spec
  refine ⟨e, g, ?_, fun i j k hi hj => (hg k).2 i j hi hj⟩
  intro i j he
  exact le_antisymm (le_of_not_gt fun h => (hg i).1 j h he.symm)
    (le_of_not_gt fun h => (hg j).1 i h he)

lemma big_image {A : Type u} (f : A × A → A × A)
    (fst : ∀ p, (f p).1 = p.1) (inj : Function.Injective f)
    {S : Set (A × A)} (hS : ¬ {a : A | ¬ {b : A | (a,b) ∈ S}.Countable}.Countable) :
    ¬ {a : A | ¬ {b : A | (a,b) ∈ f '' S}.Countable}.Countable := by
  intro h
  apply hS
  apply h.mono
  intro i hi hsmall
  have hh : Function.Injective (fun b => (f (i,b)).2) := by
    intro a b eq
    exact congrArg Prod.snd (inj (Prod.ext ((fst (i,a)).trans (fst (i,b)).symm) eq))
  apply hi
  apply (hsmall.preimage hh).mono
  intro b hb
  exact ⟨(i,b), hb, Prod.ext (fst (i,b)) rfl⟩

-- Ban offsets forming a triangle with two earlier points. The largest
-- of the three stages witnesses that the resulting graph has no triangle.
lemma sparse {A : Type u} [LinearOrder A] [WellFoundedLT A]
    (hA : typeLT A = ω_ 1)
    (E : A × A → A × A → Prop)
    (sym : ∀ x y, E x y → E y x)
    (irr : ∀ x, ¬ E x x)
    (small : ∀ x y, E x y → ∀ a : A, {b : A | E x (a,b) ∧ E y (a,b)}.Countable)
    (hit : ∀ S : Set (A × A), (¬ {a : A | ¬ {b : A | (a,b) ∈ S}.Countable}.Countable) →
      ∃ x ∈ S, ∃ y ∈ S, E x y) :
    ¬ OrdinalRamsey ((ω_ (1 : Ordinal.{u})) ^ (2 : ℕ)) ((ω_ 1) ^ (2 : ℕ)) 3 := by
  let ban (x y : A × A) (a : A) := {b : A | E x y ∧ E x (a,b) ∧ E y (a,b)}
  have hc (x y : A × A) (a : A) : (ban x y a).Countable := by
    by_cases h : E x y
    · exact (small x y h a).mono fun _ hb => hb.2
    · exact Set.countable_empty.mono fun _ hb => (h hb.1).elim
  obtain ⟨e,g,ginj,free⟩ := spread hA ban hc
  let v (i : A) := ((e i).1,g i)
  have last (i j k : A) (hi : i ≤ k) (hj : j ≤ k)
      (a : E (v i) (v j)) (b : E (v j) (v k)) (c : E (v k) (v i)) : False := by
    rcases hi.eq_or_lt with rfl | hi
    · exact irr _ c
    rcases hj.eq_or_lt with rfl | hj
    · exact irr _ b
    exact free i j k hi hj ⟨a, sym _ _ c, b⟩
  have tri (i j k : A) (a : E (v i) (v j)) (b : E (v j) (v k)) (c : E (v k) (v i)) : False := by
    rcases le_total i j with hij | hji
    · rcases le_total j k with hjk | hkj
      · exact last i j k (hij.trans hjk) hjk a b c
      · exact last k i j hkj hij c a b
    · rcases le_total i k with hik | hki
      · exact last i j k hik (hji.trans hik) a b c
      · exact last j k i hji hki b c a
  let f (p : A × A) := v (e.symm p)
  have fst (p) : (f p).1 = p.1 := by
    change (e (e.symm p)).1 = _
    rw [e.apply_symm_apply]
  have hi : Function.Injective f :=
    fun _ _ eq => e.symm.injective (ginj (congrArg Prod.snd eq))
  apply full_copy hA (fun x y => E (f x) (f y)) (fun _ _ => sym _ _)
    (fun x y z => tri (e.symm x) (e.symm y) (e.symm z))
  intro S hS
  obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,hxy⟩ := hit _ (big_image f fst hi hS)
  exact ⟨x,hx,y,hy,hxy⟩

lemma inject_large {A : Type u} [LinearOrder A] [WellFoundedLT A]
    (hA : typeLT A = ω_ 1) (U : Set A) (hU : ¬ U.Countable) :
    ∃ f : A → A, Function.Injective f ∧ ∀ i, f i ∈ U := by
  have h : #A ≤ #U := by
    have ha : #A = ℵ_ 1 := by
      rw [← card_type (· < · : A → A → Prop), hA, card_omega]
    rw [ha, aleph_one_le_iff, ← not_le, le_aleph0_iff_set_countable]
    exact hU
  obtain ⟨g⟩ : Nonempty (A ↪ U) := h
  exact ⟨fun i => (g i).val, fun _ _ he => g.injective (Subtype.ext he), fun i => (g i).property⟩

-- Reindex any full set by an injection on rows and an injection within each row.
lemma in_large {A : Type u} [LinearOrder A] [WellFoundedLT A]
    (hA : typeLT A = ω_ 1)
    {S : Set (A × A)} (hS : ¬ {a : A | ¬ {b : A | (a,b) ∈ S}.Countable}.Countable) :
    ∃ (r : A → A) (t : A → A → A), Function.Injective r ∧
      (∀ i, Function.Injective (t i)) ∧ ∀ i j, (r i, t i j) ∈ S := by
  obtain ⟨r,hr,h⟩ := inject_large hA _ hS
  choose t ht hall using (fun i => inject_large hA {b | (r i, b) ∈ S} (h i))
  exact ⟨r,t,hr,ht,hall⟩

lemma sub_big_image {A : Type u} (r : A → A) (t : A → A → A)
    (hr : Function.Injective r) (ht : ∀ i, Function.Injective (t i))
    {S : Set (A × A)} (hS : ¬ {a : A | ¬ {b : A | (a,b) ∈ S}.Countable}.Countable) :
    ¬ {a : A | ¬ {b : A | (a,b) ∈ (fun p => (r p.1, t p.1 p.2)) '' S}.Countable}.Countable := by
  intro h
  apply hS
  apply (h.preimage hr).mono
  intro i hi hsmall
  apply hi
  apply (hsmall.preimage (ht i)).mono
  intro b hb
  exact ⟨(i,b), hb, rfl⟩

lemma restrict_sparse {A : Type u} [LinearOrder A] [WellFoundedLT A]
    (hA : typeLT A = ω_ 1)
    (ram : OrdinalRamsey ((ω_ (1 : Ordinal.{u})) ^ (2 : ℕ)) ((ω_ 1) ^ (2 : ℕ)) 3)
    (E : A × A → A × A → Prop)
    (sym : ∀ x y, E x y → E y x)
    (irr : ∀ x, ¬ E x x)
    (S : Set (A × A)) (hS : ¬ {a : A | ¬ {b : A | (a,b) ∈ S}.Countable}.Countable)
    (small : ∀ x ∈ S, ∀ y ∈ S, E x y → ∀ a : A,
      {b : A | (a,b) ∈ S ∧ E x (a,b) ∧ E y (a,b)}.Countable) :
    ∃ T ⊆ S, (¬ {a : A | ¬ {b : A | (a,b) ∈ T}.Countable}.Countable) ∧
      ∀ x ∈ T, ∀ y ∈ T, ¬ E x y := by
  obtain ⟨r,t,hr,ht,allS⟩ := in_large hA hS
  let f (p : A × A) := (r p.1, t p.1 p.2)
  have mem (p : A × A) : f p ∈ S := allS _ _
  by_contra h
  refine sparse hA (fun x y => E (f x) (f y)) (fun _ _ => sym _ _)
    (fun _ => irr _) ?_ ?_ ram
  · intro x y hxy a
    apply ((small _ (mem x) _ (mem y) hxy (r a)).preimage (ht a)).mono
    intro b hb
    exact ⟨allS _ _,hb⟩
  intro U hU
  by_contra! hno
  apply h
  refine ⟨f '' U, fun _ ⟨p,_,hp⟩ => hp ▸ mem p, sub_big_image r t hr ht hU, ?_⟩
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  exact hno i hi j hj

-- Under the positive relation, support can even be witnessed inside S.
lemma peel {A : Type u} [LinearOrder A] [WellFoundedLT A] (hA : typeLT A = ω_ 1)
    (ram : OrdinalRamsey ((ω_ (1 : Ordinal.{u})) ^ (2 : ℕ)) ((ω_ 1) ^ (2 : ℕ)) 3)
    (E : A × A → A × A → Prop)
    (sym : ∀ x y, E x y → E y x) (irr : ∀ x, ¬ E x x)
    (hit : ∀ S : Set (A × A), (¬ {a : A | ¬ {b : A | (a,b) ∈ S}.Countable}.Countable) →
      ∃ x ∈ S, ∃ y ∈ S, E x y)
    (S : Set (A × A)) (hS : ¬ {a : A | ¬ {b : A | (a,b) ∈ S}.Countable}.Countable) :
    ∃ x ∈ S, ∃ y ∈ S, E x y ∧ ∃ a : A,
      ¬ {b : A | (a,b) ∈ S ∧ E x (a,b) ∧ E y (a,b)}.Countable := by
  by_contra! h
  obtain ⟨T,_,hT,hfree⟩ := restrict_sparse hA ram E sym irr S hS h
  obtain ⟨x,hx,y,hy,e⟩ := hit T hT
  exact hfree x hx y hy e

-- In particular the global support operation preserves the hitting property.
lemma after_rounds {A : Type u} [LinearOrder A] [WellFoundedLT A] (hA : typeLT A = ω_ 1)
    (D : ℕ → A × A → A × A → Prop) (n : ℕ)
    (sym : ∀ i, ∀ x y, D i x y → D i y x)
    (irr : ∀ i, ∀ x, ¬ D i x x)
    (step : ∀ i < n, ∀ x y, D i x y → (∃ a : A,
      ¬ {b : A | D i x (a,b) ∧ D i y (a,b)}.Countable) → D (i+1) x y)
    (hit : ∀ S : Set (A × A), (¬ {a : A | ¬ {b : A | (a,b) ∈ S}.Countable}.Countable) →
      ∃ x ∈ S, ∃ y ∈ S, D 0 x y)
    (ram : OrdinalRamsey ((ω_ (1 : Ordinal.{u})) ^ (2 : ℕ)) ((ω_ 1) ^ (2 : ℕ)) 3) :
    ∀ S : Set (A × A), (¬ {a : A | ¬ {b : A | (a,b) ∈ S}.Countable}.Countable) →
      ∃ x ∈ S, ∃ y ∈ S, D n x y := by
  have aux (i : ℕ) (hi : i ≤ n) :
      ∀ S : Set (A × A), (¬ {a : A | ¬ {b : A | (a,b) ∈ S}.Countable}.Countable) →
        ∃ x ∈ S, ∃ y ∈ S, D i x y := by
    induction i with
    | zero => exact hit
    | succ i ih =>
      intro S hS
      obtain ⟨x,hx,y,hy,e,a,ha⟩ := peel hA ram _ (sym i) (irr i)
        (ih (Nat.le_of_succ_le hi)) S hS
      exact ⟨x,hx,y,hy,step i hi x y e ⟨a,fun h => ha (h.mono fun _ hb => hb.2)⟩⟩
  exact aux n le_rfl

lemma distinct_codes {A : Type u} [LinearOrder A] [WellFoundedLT A]
    (hA : typeLT A = ω_ 1) : ∃ r : A → ℕ → Bool, Function.Injective r := by
  classical
  have hU : Uncountable (ℕ → Bool) := by
    rw [← not_countable_iff]
    intro h
    obtain ⟨g,hg⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨m, hm⟩ := hg (fun n => !(g n n))
    have he : g m m = !(g m m) := congrFun hm m
    cases hgm : g m m <;> simp [hgm] at he
  have pick (a : A) (f : ∀ i : A, i < a → ℕ → Bool) :
      ∃ b : ℕ → Bool, ∀ i (h : i < a), f i h ≠ b := by
    have : Countable (Iio a) :=
      Set.countable_coe_iff.mpr ((initial_segment hA a).mono Iio_subset_Iic_self)
    by_contra! hh
    apply Set.not_countable_univ ((Set.countable_range (fun i : Iio a => f i i.property)).mono ?_)
    intro b _
    obtain ⟨i,hi,he⟩ := hh b
    exact ⟨⟨i,hi⟩,he⟩
  let F (a : A) (f : ∀ i : A, i < a → ℕ → Bool) := (pick a f).choose
  let wf : WellFounded (· < · : A → A → Prop) := wellFounded_lt
  let r : A → ℕ → Bool := wf.fix F
  have hne (i j : A) (h : i < j) : r i ≠ r j := by
    have he : r j = F j (fun i _ => r i) := WellFounded.fix_eq wf F j
    rw [he]
    exact (pick j (fun i _ => r i)).choose_spec i h
  exact ⟨r, fun i j he => le_antisymm (le_of_not_gt fun h => hne j i h he.symm)
    (le_of_not_gt fun h => hne i j h he)⟩

-- Among three binary strings two of the first differences agree.
-- Every uncountable family contains pairs with arbitrarily long common prefixes.
lemma distance {A : Type u} (r : A → ℕ → Bool) (hr : Function.Injective r) :
    ∃ d : A → A → ℕ, (∀ x y, d x y = d y x) ∧
      (∀ i j k, d i j = d i k ∨ d j k = d j i ∨ d k i = d k j) ∧
      (∀ S : Set A, ¬ S.Countable → ∀ n, ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ n ≤ d i j) := by
  classical
  have ex (i j : A) (h : i ≠ j) : ∃ k, r i k ≠ r j k := by
    by_contra! he
    exact h (hr (funext he))
  let d (i j : A) := if h : i ≠ j then Nat.find (ex i j h) else 0
  have hd {i j : A} (h : i ≠ j) : r i (d i j) ≠ r j (d i j) := by
    simp only [d, dif_pos h]
    exact Nat.find_spec (ex i j h)
  have hs {i j : A} {k : ℕ} (h : k < d i j) : r i k = r j k := by
    by_cases ne : i ≠ j
    · simp only [d, dif_pos ne] at h
      exact not_not.mp (Nat.find_min (ex i j ne) h)
    · rw [not_ne_iff.mp ne]
  have hl (i j : A) : d i j ≤ d j i := by
    by_contra! h
    have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ h
    exact hd ne.symm (hs h).symm
  have ds (i j : A) := le_antisymm (hl i j) (hl j i)
  have ht (i j k : A) (ne : i ≠ j) : d i j < d i k → d i j < d j k → False :=
    fun h h' => hd ne ((hs h).trans (hs h').symm)
  refine ⟨d, ds, ?_, ?_⟩
  · intro i j k
    by_cases h : i = j
    · subst j; exact Or.inr (Or.inr rfl)
    by_cases h' : i = k
    · subst k; exact Or.inr (Or.inl rfl)
    by_cases h'' : j = k
    · subst k; exact Or.inl rfl
    have t1 := ht i j k h
    have t2 := ht i k j h'
    have t3 := ht j k i h''
    rw [ds k j] at t2
    rw [ds j i, ds k i] at t3
    rw [ds j i, ds k i, ds k j]
    by_contra! hn
    rcases lt_or_gt_of_ne hn.1 with h1 | h1
    · rcases lt_or_gt_of_ne hn.2.1 with h2 | h2
      · exact t3 h2 (h2.trans h1)
      · exact t1 h1 h2
    · rcases lt_or_gt_of_ne hn.2.2 with h2 | h2
      · exact t2 h1 h2
      · exact t3 (h2.trans h1) h2
  intro S hS n
  by_contra! h
  let f (i : S) (m : Fin n) := r i m
  have hf : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    by_contra hij
    have hh := h i i.property j j.property hij
    exact hd hij (congrFun he ⟨_,hh⟩)
  exact hS (Set.countable_coe_iff.mp (hf.countable))

-- The shared vertex would have to select two distinct rows at one coordinate.
lemma selectors {A : Type u} [LinearOrder A] [WellFoundedLT A] (hA : typeLT A = ω_ 1)
    (d : A → A → ℕ) (ds : ∀ x y, d x y = d y x)
    (dt : ∀ i j k, d i j = d i k ∨ d j k = d j i ∨ d k i = d k j)
    (dl : ∀ S : Set A, ¬ S.Countable → ∀ n, ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ n ≤ d i j)
    (p : A → ℕ → A)
    (guess : ∀ U : Set A, ¬ U.Countable → ∃ n : ℕ, ∀ m ≥ n, ∀ j, ∃ b ∈ U, p b m = j) :
    ¬ OrdinalRamsey ((ω_ (1 : Ordinal.{u})) ^ (2 : ℕ)) ((ω_ 1) ^ (2 : ℕ)) 3 := by
  let E (x y : A × A) := x.1 ≠ y.1 ∧ p x.2 (d x.1 y.1) = y.1 ∧ p y.2 (d y.1 x.1) = x.1
  apply full_copy hA E
  · exact fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩
  · intro x y z a b c
    rcases dt x.1 y.1 z.1 with he | he | he
    · exact b.1 (a.2.1.symm.trans ((congrArg (p x.2) he).trans c.2.2))
    · exact c.1 (b.2.1.symm.trans ((congrArg (p y.2) he).trans a.2.2))
    · exact a.1 (c.2.1.symm.trans ((congrArg (p z.2) he).trans b.2.2))
  intro S hS
  let C (n : ℕ) := {i : A | ∀ m ≥ n, ∀ j, ∃ b : A, (i,b) ∈ S ∧ p b m = j}
  obtain ⟨n, hn⟩ : ∃ n, ¬ (C n).Countable := by
    by_contra! h
    apply hS
    apply (Set.countable_iUnion h).mono
    intro i hi
    exact mem_iUnion.mpr (guess {b | (i,b) ∈ S} hi)
  obtain ⟨i,hi,j,hj,hij,hd⟩ := dl _ hn n
  obtain ⟨a,ha,ea⟩ := hi _ hd j
  obtain ⟨b,hb,eb⟩ := hj _ (hd.trans_eq (ds i j)) i
  exact ⟨(i,a),ha,(j,b),hb,hij,ea,eb⟩

-- A point chooses every smaller offset in every row on its list. To find
-- an edge it suffices to beat one fixed offset in each of countably many rows.
lemma previous_rows {A : Type u} [LinearOrder A] [WellFoundedLT A] (hA : typeLT A = ω_ 1)
    (P : A → A → Set A) (prev : ∀ i b, ∀ j ∈ P i b, j < i)
    (split : ∀ i b, ∀ j ∈ P i b, ∀ k ∈ P i b, ∀ d, j ∉ P k d)
    (meet : ∀ I : Set A, ¬ I.Countable → ∃ j ∈ I, {d | Disjoint (P j d) I}.Countable) :
    ¬ OrdinalRamsey ((ω_ (1 : Ordinal.{u})) ^ (2 : ℕ)) ((ω_ 1) ^ (2 : ℕ)) 3 := by
  let F (x y : A × A) := x.1 ∈ P y.1 y.2 ∧ x.2 < y.2
  have lt {x y} (h : F x y) : x.1 < y.1 := prev _ _ _ h.1
  have none {x y z} (a : F x y) (b : F x z) (c : F y z) : False :=
    split _ _ _ b.1 _ c.1 _ a.1
  have cycle {x y z} (a : F x y) (b : F y z) (c : F z x) : False :=
    (lt_trans (lt a) (lt b)).not_ge (lt c).le
  apply full_copy hA (fun x y => F x y ∨ F y x) (fun _ _ h => h.symm)
  · rintro x y z (a | a) (b | b) (c | c)
    · exact cycle a b c
    · exact none a c b
    · exact none c b a
    · exact none c a b
    · exact none b a c
    · exact none a b c
    · exact none b c a
    · exact cycle c b a
  intro S hS
  let I := {i : A | ¬ {b : A | (i,b) ∈ S}.Countable}
  obtain ⟨j,hj,hmiss⟩ := meet I hS
  have ex (i : I) : ∃ a, ((i : A),a) ∈ S := by
    by_contra! h
    exact i.property (Set.countable_empty.mono fun b hb => (h b hb).elim)
  choose f hf using ex
  have hc : Countable (Iio j) :=
    Set.countable_coe_iff.mpr ((initial_segment hA j).mono Iio_subset_Iic_self)
  let small (i : Iio j) := {b : A | ∃ hi : (i : A) ∈ I, b ≤ f ⟨i,hi⟩}
  have hs (i : Iio j) : (small i).Countable := by
    by_cases h : (i : A) ∈ I
    · exact (initial_segment hA (f ⟨i,h⟩)).mono fun _ ⟨_,hb⟩ => hb
    · exact Set.countable_empty.mono fun _ ⟨hi,_⟩ => (h hi).elim
  by_contra h
  apply hj
  apply (hmiss.union (Set.countable_iUnion hs)).mono
  intro d hd
  refine or_iff_not_imp_left.mpr fun hnd => ?_
  obtain ⟨i,hi,hi'⟩ := Set.not_disjoint_iff.mp hnd
  refine Set.mem_iUnion.mpr ⟨⟨i,prev _ _ _ hi⟩, hi', le_of_not_gt ?_⟩
  intro hlt
  exact h ⟨(i,f ⟨i,hi'⟩),hf ⟨i,hi'⟩,(j,d),hd,Or.inl ⟨hi,hlt⟩⟩

-- Keep the two combinatorial statements in Type 0, and transport both clique
-- types across the order isomorphism for an arbitrary target universe.
lemma across_universes
    (h : ¬ OrdinalRamsey ((ω_ (1 : Ordinal.{0})) ^ (2 : ℕ)) ((ω_ 1) ^ (2 : ℕ)) 3) :
    ¬ OrdinalRamsey ((ω_ (1 : Ordinal.{u})) ^ (2 : ℕ)) ((ω_ 1) ^ (2 : ℕ)) 3 := by
  let a : Ordinal.{0} := (ω_ 1) ^ (2 : ℕ)
  let b : Ordinal.{u} := (ω_ 1) ^ (2 : ℕ)
  have he : Ordinal.lift.{u} a = Ordinal.lift.{0} b := by simp [a,b,pow_two]
  obtain ⟨e⟩ : Nonempty ((· < · : a.ToType → a.ToType → Prop) ≃r
      (· < · : b.ToType → b.ToType → Prop)) := by
    apply Ordinal.lift_type_eq.{0,u,0}.mp
    rw [type_toType, type_toType]
    exact he
  intro hr
  apply h
  intro R B hc
  have liftClique (G : SimpleGraph a.ToType) (S : Set b.ToType)
      (hS : (G.comap e.symm).IsClique S) (t : Ordinal.{0}) (t' : Ordinal.{u})
      (eq : Ordinal.lift.{u} t = Ordinal.lift.{0} t') (hs : typeLT S = t') :
      ∃ T, G.IsClique T ∧ typeLT T = t := by
    let T := e.symm '' S
    refine ⟨T,?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
      exact hS hx hy (fun xy => ne (congrArg e.symm xy))
    let emb : (· < · : S → S → Prop) ↪r (· < · : T → T → Prop) :=
      { toFun := fun x => ⟨e.symm x, x, x.property, rfl⟩
        inj' := fun _ _ hxy => Subtype.ext (e.symm.injective (congrArg Subtype.val hxy))
        map_rel_iff' := e.symm.map_rel_iff }
    have sur : Function.Surjective emb := by
      rintro ⟨_,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
    apply Ordinal.lift_inj.{u,0}.mp
    rw [eq, ← hs]
    exact Ordinal.lift_type_eq.{0,u,0}.mpr ⟨(RelIso.ofSurjective emb sur).symm⟩
  have hcomp : IsCompl (R.comap e.symm) (B.comap e.symm) := by
    rw [← hc.compl_eq]
    have eq : Rᶜ.comap e.symm = (R.comap e.symm)ᶜ := by
      ext x y
      change (e.symm x ≠ e.symm y ∧ ¬ R.Adj (e.symm x) (e.symm y)) ↔
        x ≠ y ∧ ¬ R.Adj (e.symm x) (e.symm y)
      rw [Ne, e.symm.injective.eq_iff]
    rw [eq]
    exact isCompl_compl
  rcases hr _ _ hcomp with ⟨S,hS,hs⟩ | ⟨S,hS,hs⟩
  · exact Or.inl (liftClique R S hS _ _ he hs)
  · exact Or.inr (liftClique B S hS 3 3 (by simp) hs)

-- If all traces were finite, a countable greedy colouring would yield an
-- uncountable colour class containing no such pair.
lemma many_predecessors {A : Type u} [LinearOrder A] [WellFoundedLT A]
    (L : A → Set A) (prev : ∀ j, L j ⊆ Iio j)
    (large : ∀ U : Set A, ¬ U.Countable → ∃ j ∈ U, ∃ i ∈ U, i ∈ L j)
    (I : Set A) (hI : ¬ I.Countable) :
    ∃ j ∈ I, (L j ∩ I).Infinite := by
  classical
  by_contra! h
  let fresh (j : A) (f : ∀ i : A, i < j → ℕ) (m : ℕ) :=
    j ∈ I → ∀ i (hi : i ∈ L j), i ∈ I → f i (prev j hi) ≠ m
  have pick (j : A) (f : ∀ i : A, i < j → ℕ) : ∃ m : ℕ, fresh j f m := by
    by_cases hj : j ∈ I
    · have hf : Finite (L j ∩ I : Set A) := (h j hj).to_subtype
      let g (i : (L j ∩ I : Set A)) := f i (prev j i.property.1)
      obtain ⟨m,hm⟩ := (Set.finite_range g).exists_notMem
      exact ⟨m, fun _ i hi h' he => hm ⟨⟨i,hi,h'⟩,he⟩⟩
    · exact ⟨0, fun a => (hj a).elim⟩
  let F (j : A) (f : ∀ i : A, i < j → ℕ) := (pick j f).choose
  let wf : WellFounded (· < · : A → A → Prop) := wellFounded_lt
  let c : A → ℕ := wf.fix F
  have all (n : ℕ) : {j ∈ I | c j = n}.Countable := by
    by_contra hn
    obtain ⟨j,⟨hj,hj'⟩,i,⟨hi,hi'⟩,hij⟩ := large _ hn
    have he : c j = F j (fun i _ => c i) := WellFounded.fix_eq wf F j
    exact (pick j (fun i _ => c i)).choose_spec hj i hij hi
      (hi'.trans (hj'.symm.trans he))
  apply hI
  apply (Set.countable_iUnion all).mono
  intro j hj
  exact mem_iUnion.mpr ⟨c j,hj,rfl⟩

theorem main : H1 → H2 → type_of% @Erdos1169.erdos_1169 := by
  rintro ⟨n,D,L,sym,irr,hit,step,prev,ad,bound⟩ h2
  apply across_universes
  intro ram
  let A := (ω_ (1 : Ordinal.{0})).ToType
  have hA : typeLT A = ω_ 1 := type_toType _
  have hu : Uncountable A := uncountable_base hA
  have large (U : Set A) (hU : ¬ U.Countable) : ∃ j ∈ U, ∃ i ∈ U, i ∈ L j := by
    let S : Set (A × A) := {p | p.1 ∈ U}
    have hs : ¬ {a : A | ¬ {b : A | (a,b) ∈ S}.Countable}.Countable := by
      intro h
      apply hU
      apply h.mono
      intro i hi hc
      exact Set.not_countable_univ (hc.mono fun _ _ => hi)
    obtain ⟨x,hx,y,hy,e⟩ := after_rounds hA D n sym irr step hit ram S hs
    exact (bound x y e).elim (fun h => ⟨y.1,hy,x.1,hx,h⟩) (fun h => ⟨x.1,hx,y.1,hy,h⟩)
  rcases h2 L prev ad (many_predecessors L prev large) with ⟨p,hp⟩ | ⟨P,hP,hc,hm⟩
  · obtain ⟨r,hr⟩ := distinct_codes hA
    obtain ⟨d,hs,ht,hl⟩ := distance r hr
    exact selectors hA d hs ht hl p hp ram
  · exact previous_rows hA P (fun i b _ hj => hP i b hj) hc hm ram

end OMA.R_Erdos1169_erdos_1169_R1
