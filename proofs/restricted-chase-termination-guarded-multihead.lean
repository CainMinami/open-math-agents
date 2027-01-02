import OMAStatements.S_restricted_chase_termination_guarded_multihead
import Mathlib

section -- restricted-chase-termination-guarded-multihead.R1.lean (verbatim; 0 declarations already emitted)
-- Reduction restricted-chase-termination-guarded-multihead.R1 of Is all-instances restricted chase termination decidable for guarded (multi-head) existential rules?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_restricted_chase_termination_guarded_multihead_R1

open OMA.S_restricted_chase_termination_guarded_multihead

-- A bounded treewidth seed suffices. Its size need not be bounded.
-- The parent condition says that a bag meets the union of all earlier
-- bags only in elements of its parent. The bound counts rule syntax.
def H1 : Prop :=
  ∀ rs : RuleSet, IsGuarded rs →
    (∃ D, HasInfiniteFairDerivation rs D) →
    ∃ D, HasInfiniteFairDerivation rs D ∧
    ∃ (N : ℕ) (B : ℕ → Finset ℕ) (p : ℕ → ℕ),
      (∀ i < N, (B i).card ≤ (rs.rules.map fun r => 1 +
        (r.body.map fun a => 1 + rs.arity a.rel).sum +
        (r.head.map fun a => 1 + rs.arity a.rel).sum).sum) ∧
      (∀ i j, i < j → j < N → p j < j ∧ B i ∩ B j ⊆ B (p j)) ∧
      ∀ a ∈ D, ∃ t < N, ∀ x ∈ atomVars a, x ∈ B t

-- Sparsify chronology on a given decomposition. Even numbers denote values,
-- odd numbers events. The lower instance L supplies the body. The upper
-- instance U must still lack a head witness and all newly introduced values.
-- A candidate bound counts pinned subqueries of rule bodies and heads and
-- single-atom occurrence tests on both sides of each cut. At degree three
-- there are at most six oriented cuts incident to a bag.
def H2 : Prop :=
  ∀ rs : RuleSet, IsGuarded rs →
    ∀ n : ℕ, (rs.rules.map fun r => 1 +
      (r.body.map fun a => 1 + rs.arity a.rel).sum +
      (r.head.map fun a => 1 + rs.arity a.rel).sum).sum ≤ n →
    ∀ (D : Finset (Atom rs.numRels rs.arity)) (F : ℕ → Set (Atom rs.numRels rs.arity)),
    let bags := fun (E : ℕ → ℕ → Prop) (k : ℕ) =>
      ∃ (B : ℕ → Finset ℕ) (p : ℕ → ℕ),
        (∀ i, (B i).card ≤ k) ∧
        (∀ i j, i < j → p j < j ∧ B i ∩ B j ⊆ B (p j)) ∧
        (∀ a ∈ D, ∃ t, ∀ x ∈ atomVars a, 2*x ∈ B t) ∧
        (∀ i, ∃ t, 2*i+1 ∈ B t ∧ ∀ a ∈ F i, ∀ x ∈ atomVars a, 2*x ∈ B t) ∧
        ∀ i j, E i j → ∃ t, 2*i+1 ∈ B t ∧ 2*j+1 ∈ B t
    let fires := fun (i : ℕ) (L U : Set (Atom rs.numRels rs.arity)) =>
      ∃ r ∈ rs.rules, ∃ h,
        (∀ a ∈ r.body, applyAtom h a ∈ L) ∧ ¬ TriggerSatisfied U r h ∧
        F i = applyAtom h '' {b | b ∈ r.head} ∧
        Set.InjOn h {x | x ∉ bodyVars r} ∧
        ∀ b ∈ r.head, ∀ x ∈ atomVars b, x ∉ bodyVars r → ∀ a ∈ U, h x ∉ atomVars a
    let A := fun (P : ℕ → Prop) => (D : Set _) ∪ {a | ∃ j, P j ∧ a ∈ F j}
    bags (fun _ _ => False) (2*n+1) →
    (∀ i, fires i (A (· < i)) (A (· < i))) →
    ∃ E, (∀ i j, E i j → i < j) ∧ bags E (2*n + 1 + 18*(n+1)*(4*(n+1))^n) ∧
      ∀ i, fires i (A (fun j => Relation.TransGen E j i))
        (A (fun j => ¬ Relation.ReflTransGen E i j))

-- Static bounded treewidth satisfiability. The only order data are edges E.
-- Reachability specifies the two instances at each event. There is no
-- distinguished enumeration of the events or numerical fresh supply.
-- A possible route is monadic second-order interpretation in labelled trees.
def H3 : Prop :=
  ∀ W : List Bool → ℕ, Computable W →
  ∃ f : List Bool → Bool, Computable f ∧ ∀ rs : RuleSet, IsGuarded rs →
    (f (encRuleSet rs) = true ↔
    ∃ (D : Finset (Atom rs.numRels rs.arity)) (F : ℕ → Set (Atom rs.numRels rs.arity))
      (E : ℕ → ℕ → Prop),
    let bags := fun (E : ℕ → ℕ → Prop) (k : ℕ) =>
      ∃ (B : ℕ → Finset ℕ) (p : ℕ → ℕ),
        (∀ i, (B i).card ≤ k) ∧
        (∀ i j, i < j → p j < j ∧ B i ∩ B j ⊆ B (p j)) ∧
        (∀ a ∈ D, ∃ t, ∀ x ∈ atomVars a, 2*x ∈ B t) ∧
        (∀ i, ∃ t, 2*i+1 ∈ B t ∧ ∀ a ∈ F i, ∀ x ∈ atomVars a, 2*x ∈ B t) ∧
        ∀ i j, E i j → ∃ t, 2*i+1 ∈ B t ∧ 2*j+1 ∈ B t
    let fires := fun (i : ℕ) (L U : Set (Atom rs.numRels rs.arity)) =>
      ∃ r ∈ rs.rules, ∃ h,
        (∀ a ∈ r.body, applyAtom h a ∈ L) ∧ ¬ TriggerSatisfied U r h ∧
        F i = applyAtom h '' {b | b ∈ r.head} ∧
        Set.InjOn h {x | x ∉ bodyVars r} ∧
        ∀ b ∈ r.head, ∀ x ∈ atomVars b, x ∉ bodyVars r → ∀ a ∈ U, h x ∉ atomVars a
    let A := fun (P : ℕ → Prop) => (D : Set _) ∪ {a | ∃ j, P j ∧ a ∈ F j}
    bags E (W (encRuleSet rs)) ∧
    (∀ i, ¬ Relation.TransGen E i i) ∧
    (∀ i, Set.Finite {j | Relation.TransGen E j i}) ∧
    (∀ i, fires i (A (fun j => Relation.TransGen E j i))
        (A (fun j => ¬ Relation.ReflTransGen E i j))) ∧
    ∀ r ∈ rs.rules, ∀ h, (∀ a ∈ r.body, applyAtom h a ∈ A (fun _ => True)) →
      TriggerSatisfied (A (fun _ => True)) r h)

variable {rs : RuleSet}
  {I : ℕ → Set (Atom rs.numRels rs.arity)} {c : ℕ → ℕ}

lemma step_increases {A B : Set (Atom rs.numRels rs.arity)} {u v : ℕ}
    (s : ChaseStep rs A u B v) : A ⊂ B := by
  obtain ⟨r, _, h, act, rfl, _⟩ := s
  refine ⟨Set.subset_union_left, fun back => act.2 ?_⟩
  refine ⟨freshExt r h u, fun x hx => ?_, fun b hb => ?_⟩
  · simp [freshExt, hx]
  · exact back (Or.inr ⟨b, hb, rfl⟩)

lemma increasing (s : ∀ k, ChaseStep rs (I k) (c k) (I (k+1)) (c (k+1))) :
    Monotone I := by
  exact monotone_nat_of_le_succ fun k => (step_increases (s k)).1

lemma stage_of_list {α : Type} {J : ℕ → Set α} (mono : Monotone J)
    (l : List α) (h : ∀ a ∈ l, a ∈ ⋃ i, J i) :
    ∃ n, ∀ a ∈ l, a ∈ J n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (h a (by simp))
    obtain ⟨m, hm⟩ := ih fun b hb => h b (by simp [hb])
    refine ⟨max n m, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hl
    · exact mono (le_max_left _ _) hn
    · exact mono (le_max_right _ _) (hm b hl)

-- A finite body or head in the union already occurs at some finite stage.
lemma fair_iff_model (mono : Monotone I) :
    (∀ k, ∀ r ∈ rs.rules, ∀ h, TriggerActive (I k) r h →
      ∃ m, k ≤ m ∧ ¬ TriggerActive (I m) r h) ↔
    ∀ r ∈ rs.rules, ∀ h, (∀ a ∈ r.body, applyAtom h a ∈ ⋃ k, I k) →
      TriggerSatisfied (⋃ k, I k) r h := by
  constructor
  · intro fair r hr h body
    obtain ⟨k,hk⟩ := stage_of_list mono (r.body.map (applyAtom h))
      (by simpa using body)
    have bk : ∀ a ∈ r.body, applyAtom h a ∈ I k := by simpa using hk
    by_contra bad
    have none : ∀ m, ¬ TriggerSatisfied (I m) r h := by
      rintro m ⟨g,e,w⟩
      exact bad ⟨g,e,fun b hb => Set.mem_iUnion.mpr ⟨m,w b hb⟩⟩
    obtain ⟨m, le, off⟩ := fair k r hr h ⟨bk, none k⟩
    exact off ⟨fun a ha => mono le (bk a ha), none m⟩
  · intro model k r hr h active
    obtain ⟨g,e,w⟩ := model r hr h fun a ha => Set.mem_iUnion.mpr ⟨k,active.1 a ha⟩
    obtain ⟨n,hn⟩ := stage_of_list mono (r.head.map (applyAtom g)) (by simpa using w)
    have bn : ∀ b ∈ r.head, applyAtom g b ∈ I n := by simpa using hn
    exact ⟨max k n,le_max_left _ _,fun act => act.2
      ⟨g,e,fun b hb => mono (le_max_right _ _) (bn b hb)⟩⟩

lemma sat_mono {A B : Set (Atom rs.numRels rs.arity)}
    {r : TGD rs.numRels rs.arity} {h : ℕ → ℕ} (sub : A ⊆ B)
    (s : TriggerSatisfied A r h) : TriggerSatisfied B r h := by
  obtain ⟨g,e,w⟩ := s
  exact ⟨g,e,fun b hb => sub (w b hb)⟩

-- Sort by a key that grows strictly along edges, with the event index as
-- a tie breaker. Enumerating the range skips gaps without starving any event.
lemma event_order {E : ℕ → ℕ → Prop}
    (dag : ∀ i, ¬ Relation.TransGen E i i)
    (fin : ∀ i, Set.Finite {j | Relation.TransGen E j i}) :
    ∃ t : ℕ → ℕ, Function.Bijective t ∧
      ∀ i j, Relation.TransGen E i j → t i < t j := by
  classical
  let B := fun i => insert i (fin i).toFinset
  have mem : ∀ i j, j ∈ B i ↔ j = i ∨ Relation.TransGen E j i := by
    intro i j
    simp [B]
  have ss : ∀ i j, Relation.TransGen E i j → B i ⊂ B j := by
    intro i j h
    refine ⟨fun k hk => (mem j k).mpr (Or.inr ?_), fun back => ?_⟩
    · rcases (mem i k).mp hk with rfl|g
      · exact h
      · exact g.trans h
    · rcases (mem i j).mp (back ((mem j j).mpr (Or.inl rfl))) with rfl|g
      · exact dag _ h
      · exact dag _ (g.trans h)
  let b := fun i => (B i).sup id + (B i).card
  have lo : ∀ i, i ≤ b i := by
    intro i
    exact le_trans (Finset.le_sup (f := id) ((mem i i).mpr (Or.inl rfl)))
      (Nat.le_add_right _ _)
  have lt : ∀ i j, Relation.TransGen E i j → b i < b j := by
    intro i j h
    exact Nat.add_lt_add_of_le_of_lt (Finset.sup_mono (ss i j h).1)
      (Finset.card_lt_card (ss i j h))
  let key := fun i => b i * b i + i
  have kl : ∀ i j, b i < b j → key i < key j := by
    intro i j h
    dsimp [key]
    nlinarith [lo i, Nat.mul_self_le_mul_self (show b i + 1 ≤ b j from h)]
  have inj : Function.Injective key := by
    intro i j e
    rcases lt_trichotomy (b i) (b j) with l|m|g
    · exact (ne_of_lt (kl i j l) e).elim
    · dsimp [key] at e
      rw [m] at e
      exact Nat.add_left_cancel e
    · exact (ne_of_lt (kl j i g) e.symm).elim
  let P := fun n => n ∈ Set.range key
  have inf : (Set.ofPred P).Infinite := Set.infinite_range_of_injective inj
  have eq := Nat.range_nth_of_infinite inf
  have st := Nat.nth_strictMono inf
  have ex : ∀ i, ∃ n, Nat.nth P n = key i := by
    intro i
    change key i ∈ Set.range (Nat.nth P)
    rw [eq]
    exact ⟨i,rfl⟩
  choose t ht using ex
  refine ⟨t,⟨fun i j e => inj ?_,fun n => ?_⟩,fun i j h => st.lt_iff_lt.mp ?_⟩
  · rw [← ht, ← ht, e]
  · have m : Nat.nth P n ∈ Set.ofPred P := eq ▸ Set.mem_range_self n
    obtain ⟨i,hi⟩ := m
    exact ⟨i,st.injective ((ht i).trans hi)⟩
  · rw [ht,ht]
    exact kl i j (lt i j h)

-- Relabel a disjoint family of fresh values, keeping seed values fixed.
lemma map_names (S : Set ℕ) (X : ℕ → Set ℕ) (g f : ℕ → ℕ → ℕ)
    (out : ∀ k, ∀ x ∈ X k, g k x ∉ S)
    (one : ∀ k, Set.InjOn (g k) (X k))
    (two : ∀ k l, k < l → ∀ x ∈ X k, ∀ y ∈ X l, g k x ≠ g l y) :
    ∃ u : ℕ → ℕ, (∀ x ∈ S, u x = x) ∧ ∀ k, ∀ x ∈ X k, u (g k x) = f k x := by
  classical
  let T : Set (ℕ × ℕ) := {a | a.2 ∈ X a.1}
  let G := fun a : ℕ × ℕ => g a.1 a.2
  have inj : Set.InjOn G T := by
    rintro ⟨i,x⟩ (hx : x ∈ X i) ⟨j,y⟩ (hy : y ∈ X j) (eq : g i x = g j y)
    rcases lt_trichotomy i j with h | rfl | h
    · exact (two i j h x hx y hy eq).elim
    · exact congrArg (fun z => (i,z)) (one i hx hy eq)
    · exact (two j i h y hy x hx eq.symm).elim
  let v := Function.invFunOn G T
  refine ⟨fun x => if x ∈ S then x else f (v x).1 (v x).2,
    fun x hx => if_pos hx, ?_⟩
  intro k x hx
  have eq : v (g k x) = (k,x) := inj.leftInvOn_invFunOn (x := (k,x)) hx
  simp only [if_neg (out k x hx),eq]

lemma atom_agree {a : Atom rs.numRels rs.arity} {h f : ℕ → ℕ}
    (eq : ∀ x ∈ atomVars a, h x = f x) :
    applyAtom h a = applyAtom f a := by
  unfold applyAtom
  congr 1
  exact funext fun i => eq _ ⟨i,rfl⟩

lemma atom_fix {a : Atom rs.numRels rs.arity} {f : ℕ → ℕ}
    (e : ∀ x ∈ atomVars a, f x = x) : applyAtom f a = a := by
  exact atom_agree (rs := rs) (f := id) e

lemma atom_preimage {a : Atom rs.numRels rs.arity} {h : ℕ → ℕ}
    {y : ℕ} (mem : y ∈ atomVars (applyAtom h a)) :
    ∃ x ∈ atomVars a, h x = y := by
  obtain ⟨i,rfl⟩ := mem
  exact ⟨a.args i,⟨i,rfl⟩,rfl⟩

lemma initial_bound {D : Finset (Atom rs.numRels rs.arity)}
    {a : Atom rs.numRels rs.arity} (ha : a ∈ D) {x : ℕ} (hx : x ∈ atomVars a) :
    x < freshBound D := by
  obtain ⟨i,rfl⟩ := hx
  exact lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := a.args)
    (Finset.mem_univ i))) (Finset.le_sup (s := D)
      (f := fun b => Finset.univ.sup b.args + 1) ha)

lemma head_bound {r : TGD rs.numRels rs.arity} {a : Atom rs.numRels rs.arity}
    (ha : a ∈ r.head) {x : ℕ} (hx : x ∈ atomVars a) :
    x ≤ headMaxVar r := by
  have aux : ∀ l : List ℕ, ∀ n ∈ l, n ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      intro n hn
      rcases List.mem_cons.mp hn with rfl|h
      · exact le_max_left _ _
      · exact le_trans (ih n h) (le_max_right _ _)
  obtain ⟨i,rfl⟩ := hx
  exact le_trans (Finset.le_sup (f := a.args) (Finset.mem_univ i))
    (aux _ _ (List.mem_map.mpr ⟨a,ha,rfl⟩))

lemma old_arg {A : Set (Atom rs.numRels rs.arity)}
    {r : TGD rs.numRels rs.arity} {h : ℕ → ℕ}
    (b : ∀ a ∈ r.body, applyAtom h a ∈ A) {x : ℕ} (hx : x ∈ bodyVars r) :
    ∃ a ∈ A, h x ∈ atomVars a := by
  obtain ⟨a,ha,i,rfl⟩ := hx
  exact ⟨_,b a ha,i,rfl⟩

lemma transport {A B : Set (Atom rs.numRels rs.arity)} {r : TGD rs.numRels rs.arity}
    {h f : ℕ → ℕ} (g : ℕ → ℕ) (map : ∀ a ∈ A, applyAtom g a ∈ B)
    (agree : ∀ x ∈ bodyVars r, g (h x) = f x)
    (sat : TriggerSatisfied A r h) : TriggerSatisfied B r f := by
  obtain ⟨u,e,w⟩ := sat
  refine ⟨g ∘ u, fun x hx => ?_,fun a ha => map _ (w a ha)⟩
  exact (congrArg g (e x hx)).trans (agree x hx)

lemma pull {A : Set (Atom rs.numRels rs.arity)} {u v : ℕ → ℕ}
    (undo : ∀ a ∈ A, ∀ x ∈ atomVars a, v (u x) = x) :
    ∀ a ∈ applyAtom u '' A, applyAtom v a ∈ A := by
  rintro _ ⟨a,ha,rfl⟩
  have e : applyAtom (v ∘ u) a = a := atom_fix (rs := rs) (undo a ha)
  exact e.symm ▸ ha

lemma push_model {A : Set (Atom rs.numRels rs.arity)} {u v : ℕ → ℕ}
    (undo : ∀ a ∈ A, ∀ x ∈ atomVars a, v (u x) = x)
    (model : ∀ r ∈ rs.rules, ∀ h, (∀ b ∈ r.body, applyAtom h b ∈ A) →
      TriggerSatisfied A r h) :
    ∀ r ∈ rs.rules, ∀ h, (∀ b ∈ r.body, applyAtom h b ∈ applyAtom u '' A) →
      TriggerSatisfied (applyAtom u '' A) r h := by
  intro r hr h b
  have sat := model r hr (v ∘ h) fun a ha => pull (rs := rs) undo _ (b a ha)
  refine transport (rs := rs) u (fun a ha => ⟨a,ha,rfl⟩) ?_ sat
  intro x hx
  obtain ⟨_,⟨a,ha,rfl⟩,mem⟩ := old_arg (rs := rs) b hx
  obtain ⟨y,hy,e⟩ := atom_preimage (rs := rs) mem
  change u (v (h x)) = h x
  rw [← e,undo a ha y hy]

lemma push_active {A : Set (Atom rs.numRels rs.arity)} {u v : ℕ → ℕ}
    (undo : ∀ a ∈ A, ∀ x ∈ atomVars a, v (u x) = x)
    {r : TGD rs.numRels rs.arity} {h : ℕ → ℕ}
    (act : TriggerActive A r h) : TriggerActive (applyAtom u '' A) r (u ∘ h) := by
  refine ⟨fun a ha => ⟨_,act.1 a ha,rfl⟩, fun sat => act.2 ?_⟩
  refine transport (rs := rs) v (pull (rs := rs) undo) ?_ sat
  intro x hx
  obtain ⟨a,ha,hy⟩ := old_arg (rs := rs) act.1 hx
  exact undo a ha _ hy

-- Align the names chosen in the event description with the prescribed
-- counters. The reverse map rules out spurious witnesses after renaming.
lemma canonical_run {D : Finset (Atom rs.numRels rs.arity)}
    (init : I 0 = (D : Set _))
    (steps : ∀ k, ∃ r ∈ rs.rules, ∃ h, TriggerActive (I k) r h ∧
      I (k+1) = I k ∪ applyAtom h '' {b | b ∈ r.head} ∧
      Set.InjOn h {x | x ∉ bodyVars r} ∧
      ∀ b ∈ r.head, ∀ x ∈ atomVars b, x ∉ bodyVars r → ∀ a ∈ I k, h x ∉ atomVars a)
    (model : ∀ r ∈ rs.rules, ∀ h, (∀ a ∈ r.body, applyAtom h a ∈ ⋃ k, I k) →
      TriggerSatisfied (⋃ k, I k) r h) :
    HasInfiniteFairDerivation rs D := by
  classical
  choose R hr h act add inj new using steps
  have mono : Monotone I := monotone_nat_of_le_succ fun k => by
    rw [add k]
    exact Set.subset_union_left
  let c : ℕ → ℕ := Nat.rec (freshBound D) (fun k n => n + headMaxVar (R k) + 1)
  have cm : Monotone c := monotone_nat_of_le_succ fun k => by
    change c k ≤ c k + headMaxVar (R k) + 1
    omega
  let S := {x | ∃ a ∈ D, x ∈ atomVars a}
  let X := fun k => {x | (∃ b ∈ (R k).head, x ∈ atomVars b) ∧ x ∉ bodyVars (R k)}
  let g := fun k x => c k + x
  have old : ∀ k, ∀ x ∈ X k, ∃ a ∈ I (k+1), h k x ∈ atomVars a := by
    rintro k x ⟨⟨b,hb,i,rfl⟩,_⟩
    rw [add k]
    exact ⟨_,Or.inr ⟨b,hb,rfl⟩,i,rfl⟩
  have apart : ∀ k, ∀ x ∈ X k, ∀ a ∈ I k, h k x ∉ atomVars a := by
    rintro k x ⟨⟨b,hb,hx⟩,out⟩
    exact new k b hb x hx out
  have ren : ∃ u : ℕ → ℕ, (∀ x ∈ S, u x = x) ∧
      ∀ k, ∀ x ∈ X k, u (h k x) = g k x := by
    refine map_names S X h g ?_ (fun k x hx y hy => inj k hx.2 hy.2) ?_
    · rintro k x hx ⟨a,ha,mem⟩
      exact apart k x hx a (mono (Nat.zero_le k) (by rw [init]; exact ha)) mem
    · intro k l lt x hx y hy eq
      obtain ⟨a,ha,mem⟩ := old k x hx
      exact apart l y hy a (mono lt ha) (eq ▸ mem)
  have rev : ∃ v : ℕ → ℕ, (∀ x ∈ S, v x = x) ∧
      ∀ k, ∀ x ∈ X k, v (g k x) = h k x := by
    refine map_names S X g h ?_ (fun _ _ _ _ _ e => Nat.add_left_cancel e) ?_
    · rintro k x _ ⟨a,ha,mem⟩
      have lt : g k x < c 0 := initial_bound (rs := rs) ha mem
      exact (not_lt_of_ge (le_trans (cm (Nat.zero_le k)) (Nat.le_add_right _ _))) lt
    · rintro k l lt x ⟨⟨a,ha,hx⟩,_⟩ y _ eq
      have bx := head_bound (rs := rs) ha hx
      have cl : c k + headMaxVar (R k) + 1 ≤ c l := cm lt
      dsimp [g] at eq
      omega
  obtain ⟨u,u0,hu⟩ := ren
  obtain ⟨v,v0,hv⟩ := rev
  have undo : ∀ k, ∀ a ∈ I k, ∀ x ∈ atomVars a, v (u x) = x := by
    intro k
    induction k with
    | zero =>
      rw [init]
      intro a ha x hx
      have xs : x ∈ S := ⟨a,ha,hx⟩
      rw [u0 x xs,v0 x xs]
    | succ k ih =>
      rw [add k]
      rintro a (ha | ⟨b,hb,rfl⟩) x hx
      · exact ih a ha x hx
      obtain ⟨y,hy,rfl⟩ := atom_preimage (rs := rs) hx
      by_cases byv : y ∈ bodyVars (R k)
      · obtain ⟨d,hd,mem⟩ := old_arg (rs := rs) (act k).1 byv
        exact ih d hd _ mem
      · have xy : y ∈ X k := ⟨⟨b,hb,hy⟩,byv⟩
        rw [hu k y xy,hv k y xy]
  let J := fun k => applyAtom u '' I k
  have ji : J 0 = (D : Set _) := by
    dsimp [J]
    rw [init]
    have fix : ∀ a ∈ D, applyAtom u a = a :=
      fun a ha => atom_fix (rs := rs) fun x hx => u0 _ ⟨a,ha,hx⟩
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      rw [fix b hb]
      exact hb
    · exact fun ha => ⟨a,ha,fix a ha⟩
  have js : ∀ k, ChaseStep rs (J k) (c k) (J (k+1)) (c (k+1)) := by
    intro k
    refine ⟨R k,hr k,u ∘ h k,push_active (rs := rs) (undo k) (act k),?_,rfl⟩
    dsimp [J]
    rw [add k,Set.image_union,Set.image_image]
    congr 1
    change _ = applyAtom (freshExt (R k) (u ∘ h k) (c k)) '' {b | b ∈ (R k).head}
    apply Set.image_congr
    intro b hb
    change applyAtom (u ∘ h k) b = _
    apply atom_agree (rs := rs)
    intro x hx
    by_cases mem : x ∈ bodyVars (R k)
    · simp [freshExt,mem]
    · simpa [freshExt,mem,g] using hu k x ⟨⟨b,hb,hx⟩,mem⟩
  refine ⟨J,c,ji,rfl,js,(fair_iff_model (rs := rs) (increasing js)).mpr ?_⟩
  have all : (⋃ k, J k) = applyAtom u '' (⋃ k, I k) := by
    simp only [J,Set.image_iUnion]
  rw [all]
  apply push_model (rs := rs) (v := v) _ model
  intro a ha
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp ha
  exact undo k a hk

-- In a topological enumeration each actual prefix lies between L and U.
lemma replay (D : Finset (Atom rs.numRels rs.arity))
    (F : ℕ → Set (Atom rs.numRels rs.arity)) (E : ℕ → ℕ → Prop)
    (dag : ∀ i, ¬ Relation.TransGen E i i)
    (fin : ∀ i, Set.Finite {j | Relation.TransGen E j i}) :
    let fires := fun (i : ℕ) (L U : Set (Atom rs.numRels rs.arity)) =>
      ∃ r ∈ rs.rules, ∃ h,
        (∀ a ∈ r.body, applyAtom h a ∈ L) ∧ ¬ TriggerSatisfied U r h ∧
        F i = applyAtom h '' {b | b ∈ r.head} ∧
        Set.InjOn h {x | x ∉ bodyVars r} ∧
        ∀ b ∈ r.head, ∀ x ∈ atomVars b, x ∉ bodyVars r → ∀ a ∈ U, h x ∉ atomVars a
    let A := fun (P : ℕ → Prop) => (D : Set _) ∪ {a | ∃ j, P j ∧ a ∈ F j}
    (∀ i, fires i (A (fun j => Relation.TransGen E j i))
        (A (fun j => ¬ Relation.ReflTransGen E i j))) →
    (∀ r ∈ rs.rules, ∀ h, (∀ a ∈ r.body, applyAtom h a ∈ A (fun _ => True)) →
      TriggerSatisfied (A (fun _ => True)) r h) →
    HasInfiniteFairDerivation rs D := by
  intro fires A events model
  obtain ⟨t,bt,ord⟩ := event_order dag fin
  let J := fun k => A (fun i => t i < k)
  have le : ∀ i j, Relation.ReflTransGen E i j → t i ≤ t j := by
    intro i j h
    induction h with
    | refl => exact le_rfl
    | tail _ e ih => exact le_trans ih (ord _ _ (.single e)).le
  have total : (⋃ k, J k) = A (fun _ => True) := by
    ext a
    constructor
    · intro h
      obtain ⟨k,ha⟩ := Set.mem_iUnion.mp h
      rcases ha with ha|⟨i,_,hi⟩
      · exact Or.inl ha
      · exact Or.inr ⟨i,trivial,hi⟩
    · rintro (ha|⟨i,_,hi⟩)
      · exact Set.mem_iUnion.mpr ⟨0,Or.inl ha⟩
      · exact Set.mem_iUnion.mpr ⟨t i+1,Or.inr ⟨i,Nat.lt_succ_self _,hi⟩⟩
  refine canonical_run (rs := rs) (I := J) (by simp [J,A]) ?_ (by rw [total]; exact model)
  intro k
  obtain ⟨i,rfl⟩ := bt.2 k
  have low : A (fun j => Relation.TransGen E j i) ⊆ J (t i) := by
    rintro a (ha|⟨j,hj,h⟩)
    · exact Or.inl ha
    · exact Or.inr ⟨j,ord _ _ hj,h⟩
  have up : J (t i) ⊆ A (fun j => ¬ Relation.ReflTransGen E i j) := by
    rintro a (ha|⟨j,hj,h⟩)
    · exact Or.inl ha
    · exact Or.inr ⟨j,fun e => (not_lt_of_ge (le _ _ e)) hj,h⟩
  obtain ⟨r,hr,h,b,ns,eq,inj,fresh⟩ := events i
  refine ⟨r,hr,h,⟨fun a ha => low (b a ha), fun s => ns (sat_mono (rs := rs) up s)⟩,
    ?_,inj,fun a ha x hx out d hd => fresh a ha x hx out d (up hd)⟩
  rw [← eq]
  ext a
  constructor
  · rintro (ha|⟨j,hj,hf⟩)
    · exact Or.inl (Or.inl ha)
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with lt|same
      · exact Or.inl (Or.inr ⟨j,lt,hf⟩)
      · exact Or.inr (bt.1 same ▸ hf)
  · rintro ((ha|⟨j,hj,hf⟩)|hf)
    · exact Or.inl ha
    · exact Or.inr ⟨j,Nat.lt_succ_of_lt hj,hf⟩
    · exact Or.inr ⟨i,Nat.lt_succ_self _,hf⟩

lemma run_bound {D : Finset (Atom rs.numRels rs.arity)}
    (init : I 0 = (D : Set _)) (first : c 0 = freshBound D)
    (s : ∀ k, ChaseStep rs (I k) (c k) (I (k+1)) (c (k+1))) :
    ∀ k, ∀ a ∈ I k, ∀ x ∈ atomVars a, x < c k := by
  intro k
  induction k with
  | zero =>
    rw [init,first]
    exact fun _ ha _ hx => initial_bound (rs := rs) ha hx
  | succ k ih =>
    obtain ⟨r,hr,h,act,e,l⟩ := s k
    rw [e,l]
    rintro a (ha|⟨b,hb,rfl⟩) x hx
    · have := ih a ha x hx
      omega
    obtain ⟨y,hy,rfl⟩ := atom_preimage (rs := rs) hx
    by_cases mem : y ∈ bodyVars r
    · obtain ⟨d,hd,hx⟩ := old_arg (rs := rs) act.1 mem
      have := ih d hd _ hx
      simp only [freshExt,if_pos mem]
      omega
    · have := head_bound (rs := rs) hb hy
      simp only [freshExt,if_neg mem]
      omega

lemma support_list (r : TGD rs.numRels rs.arity) (h : ℕ → ℕ) :
    ∃ S : Finset ℕ, S.card ≤ (r.head.map fun a => rs.arity a.rel).sum ∧
      ∀ x, x ∈ S ↔ ∃ a ∈ applyAtom h '' {b | b ∈ r.head}, x ∈ atomVars a := by
  let vals := fun a : Atom rs.numRels rs.arity => List.ofFn (fun i => h (a.args i))
  refine ⟨(r.head.flatMap vals).toFinset,?_,?_⟩
  · refine le_trans (List.toFinset_card_le _) ?_
    simp [vals,List.length_flatMap]
  · intro x
    rw [List.mem_toFinset,List.mem_flatMap]
    constructor
    · rintro ⟨b,hb,mem⟩
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp mem
      exact ⟨_,⟨b,hb,rfl⟩,i,hi⟩
    · rintro ⟨_,⟨b,hb,rfl⟩,i,hi⟩
      exact ⟨b,hb,List.mem_ofFn.mpr ⟨i,hi⟩⟩

-- Every old value used by one firing belongs to the same earlier atom.
lemma guard_parent (guard : IsGuarded rs) {A : Set (Atom rs.numRels rs.arity)}
    {r : TGD rs.numRels rs.arity} (hr : r ∈ rs.rules) {h : ℕ → ℕ}
    (body : ∀ a ∈ r.body, applyAtom h a ∈ A)
    (fresh : ∀ b ∈ r.head, ∀ x ∈ atomVars b, x ∉ bodyVars r →
      ∀ a ∈ A, h x ∉ atomVars a) :
    ∃ d ∈ A, ∀ a ∈ applyAtom h '' {b | b ∈ r.head}, ∀ x ∈ atomVars a,
      (∃ b ∈ A, x ∈ atomVars b) → x ∈ atomVars d := by
  obtain ⟨g,hg,cov⟩ := guard r hr
  refine ⟨_,body g hg,?_⟩
  rintro _ ⟨b,hb,rfl⟩ x hx ⟨a,ha,old⟩
  obtain ⟨y,hy,rfl⟩ := atom_preimage (rs := rs) hx
  have byv : y ∈ bodyVars r := by
    by_contra out
    exact fresh b hb y hy out a ha old
  obtain ⟨i,rfl⟩ := cov y byv
  exact ⟨i,rfl⟩

-- Keep only used values in seed bags. Attach each head and its event to
-- an earlier bag containing the instantiated guard. No time edges yet.
lemma extend_bags {D : Finset (Atom rs.numRels rs.arity)}
    {F : ℕ → Set (Atom rs.numRels rs.arity)}
    (guard : IsGuarded rs) (init : I 0 = (D : Set _))
    (add : ∀ i, I (i+1) = I i ∪ F i)
    (events : ∀ i, ∃ r ∈ rs.rules, ∃ h,
        (∀ a ∈ r.body, applyAtom h a ∈ I i) ∧ ¬ TriggerSatisfied (I i) r h ∧
        F i = applyAtom h '' {b | b ∈ r.head} ∧
        Set.InjOn h {x | x ∉ bodyVars r} ∧
        ∀ b ∈ r.head, ∀ x ∈ atomVars b, x ∉ bodyVars r → ∀ a ∈ I i, h x ∉ atomVars a)
    {K N : ℕ} {C : ℕ → Finset ℕ} {q : ℕ → ℕ}
    (size : ∀ i < N, (C i).card ≤ K)
    (par : ∀ i j, i < j → j < N → q j < j ∧ C i ∩ C j ⊆ C (q j))
    (covers : ∀ a ∈ D, ∃ t < N, ∀ x ∈ atomVars a, x ∈ C t) :
    let bags := fun (E : ℕ → ℕ → Prop) (k : ℕ) =>
      ∃ (B : ℕ → Finset ℕ) (p : ℕ → ℕ),
        (∀ i, (B i).card ≤ k) ∧
        (∀ i j, i < j → p j < j ∧ B i ∩ B j ⊆ B (p j)) ∧
        (∀ a ∈ D, ∃ t, ∀ x ∈ atomVars a, 2*x ∈ B t) ∧
        (∀ i, ∃ t, 2*i+1 ∈ B t ∧ ∀ a ∈ F i, ∀ x ∈ atomVars a, 2*x ∈ B t) ∧
        ∀ i j, E i j → ∃ t, 2*i+1 ∈ B t ∧ 2*j+1 ∈ B t
    bags (fun _ _ => False) (K + 1 + (rs.rules.map fun r => (r.head.map fun a => rs.arity a.rel).sum).sum) := by
  classical
  intro bags
  let M := (rs.rules.map fun r => (r.head.map fun a => rs.arity a.rel).sum).sum
  have fin : ∀ i, ∃ S : Finset ℕ, S.card ≤ M ∧
      ∀ x, x ∈ S ↔ ∃ a ∈ F i, x ∈ atomVars a := by
    intro i
    obtain ⟨r,hr,h,_,_,eq,_⟩ := events i
    obtain ⟨S,b,s⟩ := support_list (rs := rs) r h
    rw [eq]
    exact ⟨S,le_trans b (List.single_le_sum (fun x _ => Nat.zero_le x)
      _ (List.mem_map.mpr ⟨r,hr,rfl⟩)),s⟩
  choose S sc sm using fin
  let Dval := fun x => ∃ a ∈ D, x ∈ atomVars a
  let B := fun j => if j < N then
      ((C j).filter Dval).image (fun x => 2*x)
    else insert (2*(j-N)+1) ((S (j-N)).image (fun x => 2*x))
  have seed : ∀ i < N, ∀ z, z ∈ B i ↔ ∃ x, (x ∈ C i ∧ Dval x) ∧ 2*x = z := by
    intro i hi z
    simp only [B,if_pos hi,Finset.mem_image,Finset.mem_filter]
  have later : ∀ k z, z ∈ B (N+k) ↔ z = 2*k+1 ∨ ∃ x ∈ S k, 2*x = z := by
    intro k z
    simp [B,Finset.mem_image]
  have initial : ∀ a ∈ D, ∃ t < N, ∀ x ∈ atomVars a, 2*x ∈ B t := by
    intro a ha
    obtain ⟨t,ht,w⟩ := covers a ha
    exact ⟨t,ht,fun x hx => (seed t ht _).mpr ⟨x,⟨w x hx,a,ha,hx⟩,rfl⟩⟩
  have support : ∀ i, ∀ a ∈ F i, ∀ x ∈ atomVars a, 2*x ∈ B (N+i) :=
    fun i a ha x hx => (later i _).mpr (Or.inr ⟨x,(sm i x).mpr ⟨a,ha,hx⟩,rfl⟩)
  have prior : ∀ i, ∀ a ∈ I i, ∃ t < N+i, ∀ x ∈ atomVars a, 2*x ∈ B t := by
    intro i
    induction i with
    | zero => rw [init,Nat.add_zero]; exact initial
    | succ i ih =>
      rw [add i]
      rintro a (ha|ha)
      · obtain ⟨t,ht,w⟩ := ih a ha
        exact ⟨t,by omega,w⟩
      · exact ⟨N+i,by omega,support i a ha⟩
  have mono : Monotone I := monotone_nat_of_le_succ fun k => by
    rw [add k]
    exact Set.subset_union_left
  have prev : ∀ k i, i < N+k → ∀ z ∈ B i,
      (∃ j < k, z = 2*j+1) ∨ (∃ x, 2*x = z ∧ ∃ a ∈ I k, x ∈ atomVars a) := by
    intro k i hi z hz
    by_cases s : i < N
    · obtain ⟨x,⟨_,a,ha,hx⟩,e⟩ := (seed i s z).mp hz
      exact Or.inr ⟨x,e,a,mono (Nat.zero_le k) (by rw [init]; exact ha),hx⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt s)
      rcases (later j z).mp hz with e|⟨x,hx,e⟩
      · exact Or.inl ⟨j,by omega,e⟩
      obtain ⟨a,ha,xa⟩ := (sm j x).mp hx
      exact Or.inr ⟨x,e,a,mono (show j+1 ≤ k by omega) (by rw [add]; exact Or.inr ha),xa⟩
  have parent : ∀ j, ∃ t, ∀ i, i < j → t < j ∧ B i ∩ B j ⊆ B t := by
    intro j
    by_cases sj : j < N
    · refine ⟨q j,fun i hij => ?_⟩
      obtain ⟨lt,sub⟩ := par i j hij sj
      refine ⟨lt,fun z hz => ?_⟩
      obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hz
      obtain ⟨x,⟨hx,hv⟩,ex⟩ := (seed i (by omega) z).mp hi
      obtain ⟨y,⟨hy,_⟩,ey⟩ := (seed j sj z).mp hj
      have : y = x := by omega
      subst y
      exact (seed (q j) (by omega) z).mpr
        ⟨x,⟨sub (Finset.mem_inter.mpr ⟨hx,hy⟩),hv⟩,ex⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt sj)
    obtain ⟨r,hr,h,body,_,eq,_,fresh⟩ := events k
    obtain ⟨d,hd,cover⟩ := guard_parent guard hr body fresh
    obtain ⟨t,ht,w⟩ := prior k d hd
    refine ⟨t,fun i hi => ⟨ht,fun z hz => ?_⟩⟩
    obtain ⟨u,v⟩ := Finset.mem_inter.mp hz
    rcases prev k i hi z u with ⟨l,hl,el⟩|⟨x,ex,old⟩
    · rcases (later k z).mp v with e|⟨y,_,e⟩ <;> omega
    rcases (later k z).mp v with e|⟨y,hy,ey⟩
    · omega
    have : y = x := by omega
    subst y
    obtain ⟨a,ha,hx⟩ := (sm k x).mp hy
    rw [eq] at ha
    rw [← ex]
    exact w x (cover a ha x hx old)
  choose p hp using parent
  refine ⟨B,p,?_,fun i j h => hp j i h,?_,?_,fun _ _ h => h.elim⟩
  · intro j
    change (B j).card ≤ K + 1 + M
    dsimp [B]
    split
    next h =>
      have := le_trans (Finset.card_image_le (f := fun x : ℕ => 2*x))
        (le_trans (Finset.card_filter_le (C j) Dval) (size j h))
      omega
    next h =>
      refine le_trans (Finset.card_insert_le _ _) ?_
      have := le_trans (Finset.card_image_le (f := fun x : ℕ => 2*x)) (sc (j-N))
      omega
  · intro a ha
    obtain ⟨t,_,w⟩ := initial a ha
    exact ⟨t,w⟩
  · exact fun k => ⟨N+k,(later k _).mpr (Or.inl rfl),support k⟩

lemma record_run {D : Finset (Atom rs.numRels rs.arity)}
    (init : I 0 = (D : Set _)) (first : c 0 = freshBound D)
    (s : ∀ k, ChaseStep rs (I k) (c k) (I (k+1)) (c (k+1))) :
    ∃ F : ℕ → Set (Atom rs.numRels rs.arity),
    (∀ i, I (i+1) = I i ∪ F i) ∧
    ∀ i, ∃ r ∈ rs.rules, ∃ h,
      (∀ a ∈ r.body, applyAtom h a ∈ I i) ∧ ¬ TriggerSatisfied (I i) r h ∧
      F i = applyAtom h '' {b | b ∈ r.head} ∧
      Set.InjOn h {x | x ∉ bodyVars r} ∧
      ∀ b ∈ r.head, ∀ x ∈ atomVars b, x ∉ bodyVars r → ∀ a ∈ I i, h x ∉ atomVars a := by
  have bound := run_bound init first s
  choose R hr h act add _ using s
  let u := fun i => freshExt (R i) (h i) (c i)
  refine ⟨fun i => applyAtom (u i) '' {b | b ∈ (R i).head},add,?_⟩
  intro i
  have agree : ∀ x ∈ bodyVars (R i), u i x = h i x :=
    fun x hx => by simp [u,freshExt,hx]
  refine ⟨R i,hr i,u i,?_,?_,rfl,?_,?_⟩
  · intro a ha
    rw [atom_agree (rs := rs) (a := a) (h := u i) (f := h i)
      (fun x hx => agree x ⟨a,ha,hx⟩)]
    exact (act i).1 a ha
  · rintro ⟨g,hg,w⟩
    exact (act i).2 ⟨g,fun x hx => (hg x hx).trans (agree x hx),w⟩
  · intro x hx y hy e
    change x ∉ bodyVars (R i) at hx
    change y ∉ bodyVars (R i) at hy
    simpa [u,freshExt,hx,hy] using e
  · intro b hb x hx out a ha mem
    have t := bound i a ha _ mem
    simp only [u,freshExt,if_neg out] at t
    omega

lemma prefix_union {D : Finset (Atom rs.numRels rs.arity)}
    {F : ℕ → Set (Atom rs.numRels rs.arity)}
    (init : I 0 = (D : Set _)) (add : ∀ i, I (i+1) = I i ∪ F i) :
    let A := fun (P : ℕ → Prop) => (D : Set _) ∪ {a | ∃ j, P j ∧ a ∈ F j}
    (∀ i, A (· < i) = I i) ∧ A (fun _ => True) = ⋃ k, I k := by
  intro A
  have pre : ∀ i, A (· < i) = I i := by
    intro i
    induction i with
    | zero => simp [A,init]
    | succ k ih =>
      rw [add k,← ih]
      ext a
      constructor
      · rintro (h|⟨j,hj,h⟩)
        · exact Or.inl (Or.inl h)
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with lt|rfl
        · exact Or.inl (Or.inr ⟨j,lt,h⟩)
        · exact Or.inr h
      · rintro ((h|⟨j,hj,h⟩)|h)
        · exact Or.inl h
        · exact Or.inr ⟨j,Nat.lt_succ_of_lt hj,h⟩
        · exact Or.inr ⟨k,Nat.lt_succ_self _,h⟩
  refine ⟨pre,?_⟩
  ext a
  constructor
  · rintro (h|⟨j,_,h⟩)
    · exact Set.mem_iUnion.mpr ⟨0,by rw [init]; exact h⟩
    · exact Set.mem_iUnion.mpr ⟨j+1,by rw [add]; exact Or.inr h⟩
  · intro h
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp h
    rw [← pre k] at hk
    rcases hk with h|⟨j,_,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨j,trivial,h⟩

lemma finite_past {E : ℕ → ℕ → Prop} (ord : ∀ i j, E i j → i < j) :
    (∀ i, ¬ Relation.TransGen E i i) ∧ ∀ i, Set.Finite {j | Relation.TransGen E j i} := by
  have lt : ∀ i j, Relation.TransGen E i j → i < j := by
    intro i j e
    induction e with
    | single h => exact ord _ _ h
    | tail _ h ih => exact lt_trans ih (ord _ _ h)
  exact ⟨fun i h => (lt_irrefl i) (lt _ _ h),fun i =>
    (Set.finite_Iio i).subset fun _ h => lt _ _ h⟩

-- Compute the enlarged bag bound directly from the code length.
lemma width_computable : Computable (fun l : List Bool =>
    let n := l.length
    2*n + 1 + 18*(n+1)*(4*(n+1))^n) := by
  have power : Primrec₂ (fun a n : ℕ => a ^ n) := by
    have iter : Primrec₂ (fun a : ℕ => fun p : ℕ × ℕ => p.2 * a) :=
      Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
    have recu := Primrec.nat_rec (Primrec.const 1) iter
    have eq : (fun a n : ℕ => a ^ n) =
        fun a n : ℕ => Nat.rec 1 (fun _ v => v * a) n := by
      funext a n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,ih]
    rw [eq]
    exact recu
  have len : Primrec (fun l : List Bool => l.length) := Primrec.list_length
  have plus := Primrec.nat_add.comp len (Primrec.const 1)
  apply Primrec.to_comp
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) len) (Primrec.const 1))
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 18) plus)
      (power.comp (Primrec.nat_mul.comp (Primrec.const 4) plus) len))

lemma cost_flat {α β : Type} (l : List α) (f : α → List β) (c : α → ℕ)
    (h : ∀ x, c x ≤ (f x).length) :
    (l.map c).sum ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (h a) ih

lemma cost_atoms (l : List (Atom rs.numRels rs.arity)) :
    (l.map fun a => 1 + rs.arity a.rel).sum ≤ (encAtomList l).length := by
  unfold encAtomList
  rw [List.length_append]
  refine le_trans (cost_flat l _ _ ?_) (Nat.le_add_right _ _)
  intro a
  simp only [List.length_cons,encAtom,List.length_append]
  have lb : ∀ z : List (List Bool), (∀ u ∈ z, 1 ≤ u.length) →
      z.length ≤ z.flatten.length := by
    intro z
    induction z with
    | nil => simp
    | cons b bs ih =>
      intro h
      have one := h b (by simp)
      have more := ih fun u hu => h u (by simp [hu])
      simp only [List.length_cons,List.flatten_cons,List.length_append]
      omega
  have w := lb (List.ofFn fun i => encNat (a.args i)) (by
    intro u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    simp [encNat])
  rw [List.length_ofFn] at w
  omega

-- Each argument contributes at least one bit, as do atom and rule tags.
lemma encoded_cost (rs : RuleSet) :
    (rs.rules.map fun r => 1 +
      (r.body.map fun a => 1 + rs.arity a.rel).sum +
      (r.head.map fun a => 1 + rs.arity a.rel).sum).sum ≤ (encRuleSet rs).length := by
  let c := fun r : TGD rs.numRels rs.arity => 1 +
      (r.body.map fun a => 1 + rs.arity a.rel).sum +
      (r.head.map fun a => 1 + rs.arity a.rel).sum
  have h := cost_flat rs.rules
    (fun r => true :: encAtomList r.body ++ encAtomList r.head) c (by
      intro r
      have b := cost_atoms (rs := rs) r.body
      have t := cost_atoms (rs := rs) r.head
      simp only [c,List.length_cons,List.length_append]
      omega)
  change (rs.rules.map c).sum ≤ _
  unfold encRuleSet
  simp only [List.length_append]
  omega

lemma sum_map_le {α : Type} (l : List α) (f g : α → ℕ) (sub : ∀ a, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (sub a) ih

lemma bag_cost (rs : RuleSet) :
    (rs.rules.map fun r => 1 +
      (r.body.map fun a => 1 + rs.arity a.rel).sum +
      (r.head.map fun a => 1 + rs.arity a.rel).sum).sum + 1 +
    (rs.rules.map fun r => (r.head.map fun a => rs.arity a.rel).sum).sum ≤
      2*(encRuleSet rs).length+1 := by
  have bound : (rs.rules.map fun r => (r.head.map fun a => rs.arity a.rel).sum).sum ≤ (encRuleSet rs).length := by
    refine le_trans (sum_map_le rs.rules _ _ ?_) (encoded_cost rs)
    intro r
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact sum_map_le r.head _ _ fun a => Nat.le_add_left _ _
  have s := encoded_cost rs
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_restricted_chase_termination_guarded_multihead.main := by
  intro seed order h3
  obtain ⟨f,cf,test⟩ := h3 _ width_computable
  refine ⟨fun x => bif f x then false else true,
    cf.cond (Computable.const false) (Computable.const true),?_⟩
  intro rs guard
  have flip : ((bif f (encRuleSet rs) then false else true) = true) ↔
      ¬ f (encRuleSet rs) = true := by
    cases f (encRuleSet rs) <;> simp
  rw [flip,test rs guard]
  constructor
  · intro none D bad
    obtain ⟨D',⟨I,c,init,first,s,fair⟩,N,C,q,sz,par,cov⟩ := seed rs guard ⟨D,bad⟩
    obtain ⟨F,add,events⟩ := record_run init first s
    have bags := extend_bags guard init add events sz par cov
    obtain ⟨pref,tot⟩ := prefix_union (rs := rs) init add
    obtain ⟨B,p,bsize,rest⟩ := bags
    have sched := order rs guard _ (encoded_cost rs) D' F
      ⟨B,p,fun i => le_trans (bsize i) (bag_cost rs),rest⟩
    obtain ⟨E,lt,bags',ev⟩ := sched (fun i => by rw [pref i]; exact events i)
    obtain ⟨dag,fin⟩ := finite_past lt
    apply none
    refine ⟨D',F,E,bags',dag,fin,ev,?_⟩
    rw [tot]
    exact (fair_iff_model (rs := rs) (increasing s)).mp fair
  · rintro term ⟨D,F,E,_,dag,fin,ev,model⟩
    exact term D (replay (rs := rs) D F E dag fin ev model)

end OMA.R_restricted_chase_termination_guarded_multihead_R1

end

section -- restricted-chase-termination-guarded-multihead.R1.H1.lean (verbatim; 0 declarations already emitted)
-- Credit: @bigdegenenergy
-- Idea. Colour every chase event by the guard image of its root event. Some colour S occurs
-- infinitely often. Take a time T after which no new atom over S appears. The seed is the part
-- of the instance at time T that is over S or was made by events of colour S. The later events
-- of colour S can be replayed. Fairness is restored by firing any other trigger only when its
-- projection to the original chase is already satisfied there.

namespace OMA.P_restricted_chase_termination_guarded_multihead_R1_H1

open OMA.S_restricted_chase_termination_guarded_multihead

section basics
variable {nR : ℕ} {ar : Fin nR → ℕ}

theorem applyAtom_comp (f g : ℕ → ℕ) (a : Atom nR ar) :
    applyAtom f (applyAtom g a) = applyAtom (fun x => f (g x)) a := rfl

theorem applyAtom_congr {f g : ℕ → ℕ} {a : Atom nR ar}
    (h : ∀ x ∈ atomVars a, f x = g x) : applyAtom f a = applyAtom g a := by
  unfold applyAtom
  congr 1
  funext i
  exact h _ ⟨i, rfl⟩

theorem mem_vars_apply {f : ℕ → ℕ} {a : Atom nR ar} {x : ℕ} :
    x ∈ atomVars (applyAtom f a) ↔ ∃ y ∈ atomVars a, f y = x := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨a.args i, ⟨i, rfl⟩, hi⟩
  · rintro ⟨y, ⟨i, hi⟩, hy⟩
    refine ⟨i, ?_⟩
    show f (a.args i) = x
    rw [hi, hy]

theorem foldr_max_le (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.1 hx with h | h
    · subst h; exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem le_headMax {r : TGD nR ar} {b : Atom nR ar} (hb : b ∈ r.head) {y : ℕ}
    (hy : y ∈ atomVars b) : y ≤ headMaxVar r := by
  obtain ⟨i, rfl⟩ := hy
  refine le_trans (Finset.le_sup (f := b.args) (Finset.mem_univ i)) ?_
  exact foldr_max_le _ _ (List.mem_map.2 ⟨b, hb, rfl⟩)

theorem lt_freshBound {D : Finset (Atom nR ar)} {a : Atom nR ar} (ha : a ∈ D) {x : ℕ}
    (hx : x ∈ atomVars a) : x < freshBound D := by
  obtain ⟨i, rfl⟩ := hx
  have h1 : a.args i ≤ Finset.univ.sup a.args := Finset.le_sup (f := a.args) (Finset.mem_univ i)
  have h2 : (Finset.univ.sup a.args) + 1 ≤ freshBound D :=
    Finset.le_sup (f := fun a : Atom nR ar => (Finset.univ.sup a.args) + 1) ha
  omega

theorem fe_body {r : TGD nR ar} {h : ℕ → ℕ} {n x : ℕ} (hx : x ∈ bodyVars r) :
    freshExt r h n x = h x := by
  unfold freshExt
  exact if_pos hx

theorem fe_not {r : TGD nR ar} {h : ℕ → ℕ} {n x : ℕ} (hx : x ∉ bodyVars r) :
    freshExt r h n x = n + x := by
  unfold freshExt
  exact if_neg hx

theorem sat_mono {I J : Set (Atom nR ar)} (hIJ : I ⊆ J) {r : TGD nR ar} {h : ℕ → ℕ}
    (hs : TriggerSatisfied I r h) : TriggerSatisfied J r h := by
  obtain ⟨g, h1, h2⟩ := hs
  exact ⟨g, h1, fun b hb => hIJ (h2 b hb)⟩

theorem sat_congr {I : Set (Atom nR ar)} {r : TGD nR ar} {h g : ℕ → ℕ}
    (hg : ∀ x ∈ bodyVars r, h x = g x)
    (hs : TriggerSatisfied I r h) : TriggerSatisfied I r g := by
  obtain ⟨f, h1, h2⟩ := hs
  exact ⟨f, fun x hx => (h1 x hx).trans (hg x hx), h2⟩

theorem body_congr {I : Set (Atom nR ar)} {r : TGD nR ar} {h g : ℕ → ℕ}
    (hg : ∀ x ∈ bodyVars r, h x = g x)
    (hs : ∀ a ∈ r.body, applyAtom h a ∈ I) : ∀ a ∈ r.body, applyAtom g a ∈ I := by
  intro a ha
  rw [← applyAtom_congr (f := h) (g := g) (fun x hx => hg x ⟨a, ha, hx⟩)]
  exact hs a ha

/-- Atoms made by firing. -/
def newAt (r : TGD nR ar) (h : ℕ → ℕ) (n : ℕ) : Set (Atom nR ar) :=
  {a | ∃ b ∈ r.head, applyAtom (freshExt r h n) b = a}

theorem new_lt {r : TGD nR ar} {h : ℕ → ℕ} {n : ℕ} {I : Set (Atom nR ar)}
    (hI : ∀ a ∈ I, ∀ x ∈ atomVars a, x < n)
    (hb : ∀ a ∈ r.body, applyAtom h a ∈ I) :
    ∀ a ∈ I ∪ newAt r h n, ∀ x ∈ atomVars a, x < n + headMaxVar r + 1 := by
  rintro a (ha | ⟨b, hbh, rfl⟩) x hx
  · have := hI a ha x hx; omega
  · obtain ⟨y, hy, rfl⟩ := mem_vars_apply.1 hx
    by_cases hyb : y ∈ bodyVars r
    · rw [fe_body hyb]
      obtain ⟨c, hc, hyc⟩ := hyb
      have := hI _ (hb c hc) (h y) (mem_vars_apply.2 ⟨y, hyc, rfl⟩)
      omega
    · rw [fe_not hyb]
      have := le_headMax hbh hy
      omega

theorem new_sat {r : TGD nR ar} {h : ℕ → ℕ} {n : ℕ} {I : Set (Atom nR ar)} :
    TriggerSatisfied (I ∪ newAt r h n) r h :=
  ⟨freshExt r h n, fun _ hx => fe_body hx, fun b hb => Or.inr ⟨b, hb, rfl⟩⟩

end basics

section general

theorem dep_seq {α : Type*} (P : ℕ → α → Prop) (Q : ℕ → α → α → Prop) (a0 : α) (h0 : P 0 a0)
    (h : ∀ i a, P i a → ∃ b, P (i + 1) b ∧ Q i a b) :
    ∃ s : ℕ → α, s 0 = a0 ∧ (∀ i, P i (s i)) ∧ ∀ i, Q i (s i) (s (i + 1)) := by
  choose f hf1 hf2 using h
  let t : (i : ℕ) → {a // P i a} := fun i =>
    Nat.rec (motive := fun i => {a // P i a}) ⟨a0, h0⟩
      (fun i a => ⟨f i a.1 a.2, hf1 i a.1 a.2⟩) i
  exact ⟨fun i => (t i).1, rfl, fun i => (t i).2, fun i => hf2 i (t i).1 (t i).2⟩

theorem compress {α : Type*} (u : ℕ → α) (R : α → α → Prop)
    (h : ∀ i, u (i + 1) = u i ∨ R (u i) (u (i + 1)))
    (hinf : ∀ N, ∃ i, N ≤ i ∧ u (i + 1) ≠ u i) :
    ∃ v : ℕ → α, v 0 = u 0 ∧ (∀ k, R (v k) (v (k + 1))) ∧
      ∀ k, ∃ i, v k = u i ∧ ∀ m, i ≤ m → ∃ k', k ≤ k' ∧ v k' = u m := by
  classical
  let P : ℕ → Prop := fun i => u (i + 1) ≠ u i
  have hP : (setOf P).Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro N
    obtain ⟨i, hi, hu⟩ := hinf (N + 1)
    exact ⟨i, hu, by omega⟩
  have const : ∀ a b, a ≤ b → (∀ i, a ≤ i → i < b → ¬ P i) → u b = u a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _; rfl
    | succ b hb ih =>
      intro hn
      have h1 := hn b hb (Nat.lt_succ_self b)
      have h2 : u (b + 1) = u b := not_not.1 h1
      rw [h2]
      exact ih (fun i h3 h4 => hn i h3 (by omega))
  have cl : ∀ m, u (Nat.nth P (Nat.count P m)) = u m := by
    intro m
    refine const _ _ (Nat.le_nth_count hP m) ?_
    intro i h1 h2 hPi
    have h3 : Nat.nth P (Nat.count P i) = i := Nat.nth_count hPi
    rw [← h3, Nat.nth_lt_nth hP] at h2
    have := Nat.count_monotone P h1
    omega
  refine ⟨fun k => u (Nat.nth P k), ?_, ?_, ?_⟩
  · have := cl 0
    simpa using this
  · intro k
    have h1 := cl (Nat.nth P k + 1)
    rw [Nat.count_nth_succ_of_infinite hP] at h1
    show R (u (Nat.nth P k)) (u (Nat.nth P (k + 1)))
    rw [h1]
    rcases h (Nat.nth P k) with h2 | h2
    · exact absurd h2 (Nat.nth_mem_of_infinite hP k)
    · exact h2
  · intro k
    refine ⟨Nat.nth P k, rfl, fun m hm => ⟨Nat.count P m, ?_, cl m⟩⟩
    have := Nat.count_monotone P hm
    rwa [Nat.count_nth_of_infinite hP] at this

end general

section sim

/-- Simulation state: instance, counter, projection, lift. -/
structure St (nR : ℕ) (ar : Fin nR → ℕ) where
  I : Set (Atom nR ar)
  n : ℕ
  p : ℕ → ℕ
  l : ℕ → ℕ

structure Inv {nR : ℕ} {ar : Fin nR → ℕ} (J Mn : Set (Atom nR ar)) (s : St nR ar) : Prop where
  bd : ∀ a ∈ s.I, ∀ x ∈ atomVars a, x < s.n
  pj : ∀ a ∈ s.I, applyAtom s.p a ∈ J
  lf : ∀ a ∈ Mn, applyAtom s.l a ∈ s.I
  sec : ∀ a ∈ Mn, ∀ x ∈ atomVars a, s.p (s.l x) = x

theorem stepA (rs : RuleSet) {J Mn : Set (Atom rs.numRels rs.arity)} {s : St rs.numRels rs.arity}
    (hs : Inv J Mn s) {nx : ℕ} (hJ : ∀ a ∈ J, ∀ x ∈ atomVars a, x < nx) (hMn : Mn ⊆ J)
    {r : TGD rs.numRels rs.arity} (hr : r ∈ rs.rules) {h : ℕ → ℕ} (hact : TriggerActive J r h)
    (hbody : ∀ b ∈ r.body, applyAtom h b ∈ Mn) :
    ∃ s', Inv (J ∪ newAt r h nx) (Mn ∪ newAt r h nx) s' ∧
      ChaseStep rs s.I s.n s'.I s'.n ∧ ∀ y < s.n, s'.p y = s.p y := by
  classical
  have hv : ∀ x ∈ bodyVars r, h x < nx ∧ s.p (s.l (h x)) = h x ∧ s.l (h x) < s.n := by
    rintro x ⟨c, hc, hxc⟩
    have hm : h x ∈ atomVars (applyAtom h c) := mem_vars_apply.2 ⟨x, hxc, rfl⟩
    exact ⟨hJ _ (hMn (hbody c hc)) _ hm, hs.sec _ (hbody c hc) _ hm,
      hs.bd _ (hs.lf _ (hbody c hc)) _ (mem_vars_apply.2 ⟨_, hm, rfl⟩)⟩
  have hb' : ∀ a ∈ r.body, applyAtom (fun x => s.l (h x)) a ∈ s.I :=
    fun a ha => hs.lf _ (hbody a ha)
  let p' : ℕ → ℕ := fun y => if s.n ≤ y then nx + (y - s.n) else s.p y
  let l' : ℕ → ℕ := fun x => if nx ≤ x then s.n + (x - nx) else s.l x
  have hp1 : ∀ y < s.n, p' y = s.p y := fun y hy => if_neg (by omega)
  have hl1 : ∀ y < nx, l' y = s.l y := fun y hy => if_neg (by omega)
  have hp2 : ∀ y, p' (s.n + y) = nx + y := fun y => by
    show (if _ then _ else _) = _
    rw [if_pos (by omega)]; omega
  have hl2 : ∀ y, l' (nx + y) = s.n + y := fun y => by
    show (if _ then _ else _) = _
    rw [if_pos (by omega)]; omega
  have hLF : ∀ b : Atom rs.numRels rs.arity,
      applyAtom l' (applyAtom (freshExt r h nx) b)
        = applyAtom (freshExt r (fun x => s.l (h x)) s.n) b := by
    intro b
    rw [applyAtom_comp]
    refine applyAtom_congr fun x _ => ?_
    by_cases hx : x ∈ bodyVars r
    · rw [fe_body hx, fe_body hx, hl1 _ (hv x hx).1]
    · rw [fe_not hx, fe_not hx, hl2]
  have hPF : ∀ b : Atom rs.numRels rs.arity,
      applyAtom p' (applyAtom (freshExt r (fun x => s.l (h x)) s.n) b)
        = applyAtom (freshExt r h nx) b := by
    intro b
    rw [applyAtom_comp]
    refine applyAtom_congr fun x _ => ?_
    by_cases hx : x ∈ bodyVars r
    · rw [fe_body hx, fe_body hx, hp1 _ (hv x hx).2.2, (hv x hx).2.1]
    · rw [fe_not hx, fe_not hx, hp2]
  refine ⟨⟨s.I ∪ newAt r (fun x => s.l (h x)) s.n, s.n + headMaxVar r + 1, p', l'⟩,
    ⟨new_lt hs.bd hb', ?_, ?_, ?_⟩, ⟨r, hr, fun x => s.l (h x), ⟨hb', ?_⟩, rfl, rfl⟩, hp1⟩
  · rintro a (ha | ⟨b, hb, rfl⟩)
    · left
      show applyAtom p' a ∈ J
      rw [applyAtom_congr (fun x hx => hp1 x (hs.bd a ha x hx))]
      exact hs.pj a ha
    · right
      exact ⟨b, hb, (hPF b).symm⟩
  · rintro a (ha | ⟨b, hb, rfl⟩)
    · left
      show applyAtom l' a ∈ s.I
      rw [applyAtom_congr (fun x hx => hl1 x (hJ a (hMn ha) x hx))]
      exact hs.lf a ha
    · right
      exact ⟨b, hb, (hLF b).symm⟩
  · rintro a (ha | ⟨b, hb, rfl⟩) x hx
    · show p' (l' x) = x
      rw [hl1 x (hJ a (hMn ha) x hx),
        hp1 _ (hs.bd _ (hs.lf a ha) _ (mem_vars_apply.2 ⟨x, hx, rfl⟩))]
      exact hs.sec a ha x hx
    · show p' (l' x) = x
      obtain ⟨y, hy, rfl⟩ := mem_vars_apply.1 hx
      by_cases hyb : y ∈ bodyVars r
      · rw [fe_body hyb, hl1 _ (hv y hyb).1, hp1 _ (hv y hyb).2.2, (hv y hyb).2.1]
      · rw [fe_not hyb, hl2, hp2]
  · rintro ⟨f, hf1, hf2⟩
    refine hact.2 ⟨fun x => s.p (f x), fun x hx => ?_, fun b hb => hs.pj _ (hf2 b hb)⟩
    show s.p (f x) = h x
    rw [hf1 x hx]
    exact (hv x hx).2.1

theorem stepB (rs : RuleSet) {J Mn : Set (Atom rs.numRels rs.arity)} {s : St rs.numRels rs.arity}
    (hs : Inv J Mn s) {r : TGD rs.numRels rs.arity} (hr : r ∈ rs.rules) (g : ℕ → ℕ)
    (hact : TriggerActive s.I r g) (hsat : TriggerSatisfied J r (fun x => s.p (g x))) :
    ∃ s', Inv J Mn s' ∧ ChaseStep rs s.I s.n s'.I s'.n ∧ (∀ y < s.n, s'.p y = s.p y) ∧
      TriggerSatisfied s'.I r g := by
  classical
  obtain ⟨f, hf1, hf2⟩ := hsat
  have hv : ∀ x ∈ bodyVars r, g x < s.n := by
    rintro x ⟨c, hc, hxc⟩
    exact hs.bd _ (hact.1 c hc) _ (mem_vars_apply.2 ⟨x, hxc, rfl⟩)
  let p' : ℕ → ℕ := fun y => if s.n ≤ y then f (y - s.n) else s.p y
  have hp1 : ∀ y < s.n, p' y = s.p y := fun y hy => if_neg (by omega)
  have hp2 : ∀ y, p' (s.n + y) = f y := fun y => by
    show (if _ then _ else _) = _
    rw [if_pos (by omega)]; congr 1; omega
  refine ⟨⟨s.I ∪ newAt r g s.n, s.n + headMaxVar r + 1, p', s.l⟩,
    ⟨new_lt hs.bd hact.1, ?_, fun a ha => Or.inl (hs.lf a ha), ?_⟩,
    ⟨r, hr, g, hact, rfl, rfl⟩, hp1, new_sat⟩
  · rintro a (ha | ⟨b, hb, rfl⟩)
    · show applyAtom p' a ∈ J
      rw [applyAtom_congr (fun x hx => hp1 x (hs.bd a ha x hx))]
      exact hs.pj a ha
    · show applyAtom p' (applyAtom (freshExt r g s.n) b) ∈ J
      have : applyAtom p' (applyAtom (freshExt r g s.n) b) = applyAtom f b := by
        rw [applyAtom_comp]
        refine applyAtom_congr fun x _ => ?_
        by_cases hx : x ∈ bodyVars r
        · rw [fe_body hx, hp1 _ (hv x hx), hf1 x hx]
        · rw [fe_not hx, hp2]
      rw [this]
      exact hf2 b hb
  · intro a ha x hx
    show p' (s.l x) = x
    rw [hp1 _ (hs.bd _ (hs.lf a ha) _ (mem_vars_apply.2 ⟨x, hx, rfl⟩))]
    exact hs.sec a ha x hx

theorem bodyVars_bdd {nR : ℕ} {ar : Fin nR → ℕ} (r : TGD nR ar) :
    ∃ N, ∀ x ∈ bodyVars r, x < N := by
  refine ⟨(r.body.map (fun b => Finset.univ.sup b.args)).foldr max 0 + 1, ?_⟩
  rintro x ⟨a, ha, i, rfl⟩
  have h1 : a.args i ≤ Finset.univ.sup a.args := Finset.le_sup (f := a.args) (Finset.mem_univ i)
  have h2 := foldr_max_le _ _ (List.mem_map.2 ⟨a, ha, rfl⟩ :
    Finset.univ.sup a.args ∈ r.body.map (fun b => Finset.univ.sup b.args))
  omega

theorem sim (rs : RuleSet) (inst : ℕ → Set (Atom rs.numRels rs.arity)) (nxt : ℕ → ℕ)
    (r : ℕ → TGD rs.numRels rs.arity) (h : ℕ → ℕ → ℕ)
    (hr : ∀ k, r k ∈ rs.rules) (hact : ∀ k, TriggerActive (inst k) (r k) (h k))
    (hinst : ∀ k, inst (k + 1) = inst k ∪ newAt (r k) (h k) (nxt k))
    (hbd : ∀ k, ∀ a ∈ inst k, ∀ x ∈ atomVars a, x < nxt k)
    (fair : ∀ (k : ℕ), ∀ r ∈ rs.rules, ∀ h : ℕ → ℕ,
      TriggerActive (inst k) r h → ∃ m : ℕ, k ≤ m ∧ ¬ TriggerActive (inst m) r h)
    (D' : Finset (Atom rs.numRels rs.arity)) (hD' : ∀ a ∈ D', a ∈ inst 0)
    (M : Set ℕ) (hM : ∀ N, ∃ k, N ≤ k ∧ k ∈ M)
    (hbody : ∀ k ∈ M, ∀ b ∈ (r k).body, applyAtom (h k) b ∈ D' ∨
      ∃ j ∈ M, j < k ∧ applyAtom (h k) b ∈ newAt (r j) (h j) (nxt j)) :
    HasInfiniteFairDerivation rs D' := by
  classical
  have imono : Monotone inst := monotone_nat_of_le_succ fun k => by
    rw [hinst k]; exact Set.subset_union_left
  let Mn : ℕ → Set (Atom rs.numRels rs.arity) := fun k =>
    {a | a ∈ D' ∨ ∃ j ∈ M, j < k ∧ a ∈ newAt (r j) (h j) (nxt j)}
  have hMnJ : ∀ k, Mn k ⊆ inst k := by
    rintro k a (ha | ⟨j, _, hjk, ha⟩)
    · exact imono (Nat.zero_le k) (hD' a ha)
    · refine imono (Nat.succ_le_of_lt hjk) ?_
      show a ∈ inst (j + 1)
      rw [hinst j]; exact Or.inr ha
  have hMn1 : ∀ k ∈ M, Mn (k + 1) = Mn k ∪ newAt (r k) (h k) (nxt k) := by
    intro k hk
    ext a
    constructor
    · rintro (ha | ⟨j, hj, hjk, ha⟩)
      · exact Or.inl (Or.inl ha)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with h1 | h1
        · exact Or.inl (Or.inr ⟨j, hj, h1, ha⟩)
        · subst h1; exact Or.inr ha
    · rintro ((ha | ⟨j, hj, hjk, ha⟩) | ha)
      · exact Or.inl ha
      · exact Or.inr ⟨j, hj, by omega, ha⟩
      · exact Or.inr ⟨k, hk, by omega, ha⟩
  have hMn2 : ∀ k, k ∉ M → Mn (k + 1) = Mn k := by
    intro k hk
    ext a
    constructor
    · rintro (ha | ⟨j, hj, hjk, ha⟩)
      · exact Or.inl ha
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with h1 | h1
        · exact Or.inr ⟨j, hj, h1, ha⟩
        · subst h1; exact absurd hj hk
    · rintro (ha | ⟨j, hj, hjk, ha⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨j, hj, by omega, ha⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × List ℕ)
  let gg : ℕ → ℕ → ℕ := fun k x => (e (Nat.unpair k).1).2.getD x 0
  let Q : ℕ → St rs.numRels rs.arity → St rs.numRels rs.arity → Prop := fun i s s' =>
    ((s'.I = s.I ∧ s'.n = s.n) ∨ ChaseStep rs s.I s.n s'.I s'.n) ∧
    (∀ y < s.n, s'.p y = s.p y) ∧
    (∀ k, i = 2 * k → k ∈ M → ChaseStep rs s.I s.n s'.I s'.n) ∧
    (∀ k, i = 2 * k + 1 → ∀ r', rs.rules[(e (Nat.unpair k).1).1]? = some r' →
      TriggerActive s.I r' (gg k) → TriggerSatisfied (inst (k + 1)) r' (fun x => s.p (gg k x)) →
      TriggerSatisfied s'.I r' (gg k))
  let P : ℕ → St rs.numRels rs.arity → Prop := fun i s =>
    Inv (inst ((i + 1) / 2)) (Mn ((i + 1) / 2)) s
  obtain ⟨s, hs0, hsP, hsQ⟩ := dep_seq P Q ⟨(D' : Set _), freshBound D', id, id⟩
    (by
      refine ⟨fun a ha x hx => lt_freshBound ha hx, fun a ha => hD' a ha, ?_, fun _ _ _ _ => rfl⟩
      rintro a (ha | ⟨j, _, hj, _⟩)
      · exact ha
      · simp at hj)
    (by
      intro i s hs
      rcases Nat.even_or_odd' i with ⟨k, hk | hk⟩
      · have e1 : (i + 1) / 2 = k := by omega
        have e2 : (i + 1 + 1) / 2 = k + 1 := by omega
        have hs' : Inv (inst k) (Mn k) s := by simpa only [P, e1] using hs
        by_cases hkM : k ∈ M
        · obtain ⟨s', h1, h2, h3⟩ := stepA rs hs' (hbd k) (hMnJ k) (hr k) (hact k)
            (fun b hb => hbody k hkM b hb)
          refine ⟨s', ?_, Or.inr h2, h3, fun _ _ _ => h2, fun k' hk' => by omega⟩
          show Inv (inst ((i + 1 + 1) / 2)) (Mn ((i + 1 + 1) / 2)) s'
          rw [e2, hinst k, hMn1 k hkM]
          exact h1
        · refine ⟨s, ?_, Or.inl ⟨rfl, rfl⟩, fun _ _ => rfl, fun k' hk' hm => ?_,
            fun k' hk' => by omega⟩
          · show Inv (inst ((i + 1 + 1) / 2)) (Mn ((i + 1 + 1) / 2)) s
            rw [e2, hMn2 k hkM]
            exact ⟨hs'.bd, fun a ha => imono (Nat.le_succ k) (hs'.pj a ha), hs'.lf, hs'.sec⟩
          · have : k' = k := by omega
            subst this; exact absurd hm hkM
      · have e1 : (i + 1) / 2 = k + 1 := by omega
        have e2 : (i + 1 + 1) / 2 = k + 1 := by omega
        have hs' : Inv (inst (k + 1)) (Mn (k + 1)) s := by simpa only [P, e1] using hs
        by_cases hc : ∃ r', rs.rules[(e (Nat.unpair k).1).1]? = some r' ∧
            TriggerActive s.I r' (gg k) ∧
            TriggerSatisfied (inst (k + 1)) r' (fun x => s.p (gg k x))
        · obtain ⟨r', hr1, hr2, hr3⟩ := hc
          obtain ⟨s', h1, h2, h3, h4⟩ := stepB rs hs' (List.mem_of_getElem? hr1) (gg k) hr2 hr3
          refine ⟨s', ?_, Or.inr h2, h3, fun k' hk' => by omega, fun k' hk' r'' hr'' _ _ => ?_⟩
          · show Inv (inst ((i + 1 + 1) / 2)) (Mn ((i + 1 + 1) / 2)) s'
            rw [e2]; exact h1
          · have : k' = k := by omega
            subst this
            rw [hr1] at hr''
            cases hr''
            exact h4
        · refine ⟨s, ?_, Or.inl ⟨rfl, rfl⟩, fun _ _ => rfl, fun k' hk' => by omega,
            fun k' hk' r'' hr'' h5 h6 => ?_⟩
          · show Inv (inst ((i + 1 + 1) / 2)) (Mn ((i + 1 + 1) / 2)) s
            rw [e2]; exact hs'
          · have : k' = k := by omega
            subst this
            exact absurd ⟨r'', hr'', h5, h6⟩ hc)
  have cs_mono : ∀ {I I' : Set (Atom rs.numRels rs.arity)} {n n' : ℕ},
      ChaseStep rs I n I' n' → I ⊆ I' ∧ n < n' := by
    rintro I I' n n' ⟨r, _, h, _, rfl, rfl⟩
    exact ⟨Set.subset_union_left, by omega⟩
  have smono : Monotone (fun i => (s i).I) := monotone_nat_of_le_succ fun i => by
    rcases (hsQ i).1 with h1 | h1
    · exact h1.1.ge
    · exact (cs_mono h1).1
  have nmono : Monotone (fun i => (s i).n) := monotone_nat_of_le_succ fun i => by
    rcases (hsQ i).1 with h1 | h1
    · exact h1.2.ge
    · exact (cs_mono h1).2.le
  have pstab : ∀ i j, i ≤ j → ∀ y < (s i).n, (s j).p y = (s i).p y := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _ _; rfl
    | succ j hj ih =>
      intro y hy
      rw [(hsQ j).2.1 y (lt_of_lt_of_le hy (nmono hj)), ih y hy]
  obtain ⟨v, hv0, hv1, hv2⟩ := compress (fun i => ((s i).I, (s i).n))
    (fun a b => ChaseStep rs a.1 a.2 b.1 b.2)
    (fun i => by
      rcases (hsQ i).1 with h1 | h1
      · left; exact Prod.ext h1.1 h1.2
      · right; exact h1)
    (fun N => by
      obtain ⟨k, hk, hkM⟩ := hM N
      refine ⟨2 * k, by omega, fun hh => ?_⟩
      have h1 := (cs_mono ((hsQ (2 * k)).2.2.1 k rfl hkM)).2
      have h2 : (s (2 * k + 1)).n = (s (2 * k)).n := congrArg Prod.snd hh
      omega)
  refine ⟨fun k => (v k).1, fun k => (v k).2, ?_, ?_, hv1, ?_⟩
  · show (v 0).1 = _
    rw [hv0]; show (s 0).I = _; rw [hs0]
  · show (v 0).2 = _
    rw [hv0]; show (s 0).n = _; rw [hs0]
  · intro k r' hr' g hg
    obtain ⟨i, hi, hi2⟩ := hv2 k
    have hg' : TriggerActive (s i).I r' g := by
      have : (v k).1 = (s i).I := by rw [hi]
      rw [← this]; exact hg
    suffices hS : ∃ m, i ≤ m ∧ TriggerSatisfied (s m).I r' g by
      obtain ⟨m, hm, hsat⟩ := hS
      obtain ⟨k', hk', hvk⟩ := hi2 m hm
      refine ⟨k', hk', fun hh => hh.2 ?_⟩
      show TriggerSatisfied (v k').1 r' g
      rw [hvk]; exact hsat
    -- projected trigger
    have hpb : ∀ a ∈ r'.body, applyAtom (fun x => (s i).p (g x)) a ∈ inst ((i + 1) / 2) :=
      fun a ha => (hsP i).pj _ (hg'.1 a ha)
    have hex : ∃ m, TriggerSatisfied (inst m) r' (fun x => (s i).p (g x)) := by
      by_cases hA : TriggerSatisfied (inst ((i + 1) / 2)) r' (fun x => (s i).p (g x))
      · exact ⟨_, hA⟩
      · obtain ⟨m, hm, hna⟩ := fair _ r' hr' _ ⟨hpb, hA⟩
        refine ⟨m, ?_⟩
        by_contra hB
        exact hna ⟨fun a ha => imono hm (hpb a ha), hB⟩
    obtain ⟨m, hm⟩ := hex
    obtain ⟨Nb, hNb⟩ := bodyVars_bdd r'
    obtain ⟨idx, hidx⟩ := List.getElem?_of_mem hr'
    obtain ⟨c, hc⟩ := he (idx, (List.range Nb).map g)
    let K := Nat.pair c (m + i)
    have hK : m + i ≤ K := Nat.right_le_pair _ _
    have hKu : (Nat.unpair K).1 = c := by simp [K]
    have hgg : ∀ x ∈ bodyVars r', g x = gg K x := by
      intro x hx
      have hxN := hNb x hx
      show g x = (e (Nat.unpair K).1).2.getD x 0
      rw [hKu, hc]
      simp [List.getD, hxN]
    have hgn : ∀ x ∈ bodyVars r', g x < (s i).n := by
      rintro x ⟨a, ha, hxa⟩
      exact (hsP i).bd _ (hg'.1 a ha) _ (mem_vars_apply.2 ⟨x, hxa, rfl⟩)
    have hiK : i ≤ 2 * K + 1 := by omega
    by_cases hA : TriggerSatisfied (s (2 * K + 1)).I r' g
    · exact ⟨_, hiK, hA⟩
    · refine ⟨2 * K + 1 + 1, by omega, ?_⟩
      refine sat_congr (h := gg K) (fun x hx => (hgg x hx).symm) ?_
      refine (hsQ (2 * K + 1)).2.2.2 K rfl r' (by rw [hKu, hc]; exact hidx) ⟨?_, ?_⟩ ?_
      · exact body_congr hgg (fun a ha => smono hiK (hg'.1 a ha))
      · exact fun hh => hA (sat_congr (fun x hx => (hgg x hx).symm) hh)
      · refine sat_congr (h := fun x => (s i).p (g x)) (fun x hx => ?_)
          (sat_mono (imono (by omega : m ≤ K + 1)) hm)
        show (s i).p (g x) = (s (2 * K + 1)).p (gg K x)
        rw [← hgg x hx, pstab i _ hiK _ (hgn x hx)]

end sim

section colour

noncomputable def col (G : ℕ → Finset ℕ) (rt : ℕ → Prop) (par : ℕ → ℕ) (e : ℕ) : Finset ℕ :=
  letI := Classical.dec (rt e)
  if rt e then G e else if _h : par e < e then col G rt par (par e) else ∅
termination_by e

theorem col_rt {G : ℕ → Finset ℕ} {rt : ℕ → Prop} {par : ℕ → ℕ} {e : ℕ} (h : rt e) :
    col G rt par e = G e := by
  rw [col]; simp [h]

theorem col_par {G : ℕ → Finset ℕ} {rt : ℕ → Prop} {par : ℕ → ℕ} {e : ℕ} (h : ¬ rt e)
    (hp : par e < e) : col G rt par e = col G rt par (par e) := by
  rw [col]; simp [h, hp]

theorem finite_over {nR : ℕ} {ar : Fin nR → ℕ} (S : Finset ℕ) :
    {a : Atom nR ar | ∀ x ∈ atomVars a, x ∈ S}.Finite := by
  refine (Set.finite_range (fun q : (Σ rl : Fin nR, (Fin (ar rl) → S)) =>
    (⟨q.1, fun i => (q.2 i : ℕ)⟩ : Atom nR ar))).subset ?_
  intro a ha
  exact ⟨⟨a.rel, fun i => ⟨a.args i, ha _ ⟨i, rfl⟩⟩⟩, rfl⟩

def wt {nR : ℕ} {ar : Fin nR → ℕ} (r : TGD nR ar) : ℕ :=
  1 + (r.body.map fun a => 1 + ar a.rel).sum + (r.head.map fun a => 1 + ar a.rel).sum

theorem headCard {nR : ℕ} {ar : Fin nR → ℕ} (l : List (Atom nR ar)) (f : ℕ → ℕ) :
    (l.flatMap fun b => List.ofFn (applyAtom f b).args).length ≤
      (l.map fun a => 1 + ar a.rel).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      List.length_ofFn]
    have : ar (applyAtom f a).rel = ar a.rel := rfl
    omega

end colour

theorem core (rs : RuleSet) (hG : IsGuarded rs) (D : Finset (Atom rs.numRels rs.arity))
    (hD : HasInfiniteFairDerivation rs D) :
    ∃ D, HasInfiniteFairDerivation rs D ∧
    ∃ (N : ℕ) (B : ℕ → Finset ℕ) (p : ℕ → ℕ),
      (∀ i < N, (B i).card ≤ (rs.rules.map fun r => wt r).sum) ∧
      (∀ i j, i < j → j < N → p j < j ∧ B i ∩ B j ⊆ B (p j)) ∧
      ∀ a ∈ D, ∃ t < N, ∀ x ∈ atomVars a, x ∈ B t := by
  classical
  obtain ⟨inst, nxt, h0, hn0, hstep, fair⟩ := hD
  choose r hr h hact hinst' hnxt using hstep
  have hinst : ∀ k, inst (k + 1) = inst k ∪ newAt (r k) (h k) (nxt k) := hinst'
  have hbd : ∀ k, ∀ a ∈ inst k, ∀ x ∈ atomVars a, x < nxt k := by
    intro k
    induction k with
    | zero =>
      intro a ha x hx
      rw [h0] at ha
      rw [hn0]; exact lt_freshBound ha hx
    | succ k ih =>
      rw [hinst k, hnxt k]
      exact new_lt ih (hact k).1
  have imono : Monotone inst := monotone_nat_of_le_succ fun k => by
    rw [hinst k]; exact Set.subset_union_left
  have nmono : Monotone nxt := monotone_nat_of_le_succ fun k => by rw [hnxt k]; omega
  have origin : ∀ k, ∀ a ∈ inst k, a ∈ D ∨ ∃ j < k, a ∈ newAt (r j) (h j) (nxt j) := by
    intro k
    induction k with
    | zero => intro a ha; rw [h0] at ha; exact Or.inl ha
    | succ k ih =>
      intro a ha
      rw [hinst k] at ha
      rcases ha with ha | ha
      · rcases ih a ha with h1 | ⟨j, hj, h1⟩
        · exact Or.inl h1
        · exact Or.inr ⟨j, by omega, h1⟩
      · exact Or.inr ⟨k, by omega, ha⟩
  have hfin : ∀ k, (inst k).Finite := by
    intro k
    induction k with
    | zero => rw [h0]; exact D.finite_toSet
    | succ k ih =>
      rw [hinst k]
      refine ih.union (((r k).head.toFinset.finite_toSet.image
        (applyAtom (freshExt (r k) (h k) (nxt k)))).subset ?_)
      rintro a ⟨b, hb, rfl⟩
      exact ⟨b, by simpa using hb, rfl⟩
  choose gd hgd1 hgd2 using fun k => hG (r k) (hr k)
  let G : ℕ → Finset ℕ := fun k => Finset.univ.image (applyAtom (h k) (gd k)).args
  have hGmem : ∀ k x, x ∈ G k ↔ x ∈ atomVars (applyAtom (h k) (gd k)) := by
    intro k x
    simp only [G, Finset.mem_image, Finset.mem_univ, true_and]
    rfl
  have hGbody : ∀ k, ∀ x ∈ bodyVars (r k), h k x ∈ G k := by
    intro k x hx
    exact (hGmem k _).2 (mem_vars_apply.2 ⟨x, hgd2 k x hx, rfl⟩)
  have hGlt : ∀ k, ∀ x ∈ G k, x < nxt k := fun k x hx =>
    hbd k _ ((hact k).1 _ (hgd1 k)) x ((hGmem k x).1 hx)
  let V : ℕ → Finset ℕ := fun k => G k ∪
    ((r k).head.flatMap fun b => List.ofFn (applyAtom (freshExt (r k) (h k) (nxt k)) b).args).toFinset
  have hVnew : ∀ k, ∀ a ∈ newAt (r k) (h k) (nxt k), ∀ x ∈ atomVars a, x ∈ V k := by
    rintro k a ⟨b, hb, rfl⟩ x ⟨i, hi⟩
    refine Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨b, hb, ?_⟩))
    exact List.mem_ofFn.2 ⟨i, hi⟩
  have hVcase : ∀ k, ∀ x ∈ V k, x ∈ G k ∨ (nxt k ≤ x ∧ x < nxt (k + 1)) := by
    intro k x hx
    rcases Finset.mem_union.1 hx with h1 | h1
    · exact Or.inl h1
    · obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 h1)
      obtain ⟨i, hi⟩ := List.mem_ofFn.1 hxb
      obtain ⟨y, hy, hyx⟩ := mem_vars_apply.1
        (⟨i, hi⟩ : x ∈ atomVars (applyAtom (freshExt (r k) (h k) (nxt k)) b))
      by_cases hyb : y ∈ bodyVars (r k)
      · left; rw [← hyx, fe_body hyb]; exact hGbody k y hyb
      · right
        rw [fe_not hyb] at hyx
        have := le_headMax hb hy
        rw [hnxt k]; omega
  have hVlt : ∀ k, ∀ x ∈ V k, x < nxt (k + 1) := by
    intro k x hx
    rcases hVcase k x hx with h1 | h1
    · exact lt_of_lt_of_le (hGlt k x h1) (nmono (Nat.le_succ k))
    · exact h1.2
  let rt : ℕ → Prop := fun k => ∀ x ∈ G k, x < nxt 0
  have hpar : ∀ k, ∃ q, ¬ rt k → q < k ∧ G k ⊆ V q := by
    intro k
    by_cases hk : rt k
    · exact ⟨0, fun hh => absurd hk hh⟩
    · rcases origin k _ ((hact k).1 _ (hgd1 k)) with h1 | ⟨j, hj, h1⟩
      · refine absurd (fun x hx => ?_) hk
        rw [hn0]; exact lt_freshBound h1 ((hGmem k x).1 hx)
      · exact ⟨j, fun _ => ⟨hj, fun x hx => hVnew j _ h1 x ((hGmem k x).1 hx)⟩⟩
  choose par hpar using hpar
  let c : ℕ → Finset ℕ := col G rt par
  have c1 : ∀ k, rt k → c k = G k := fun k hk => col_rt hk
  have c2 : ∀ k, ¬ rt k → c k = c (par k) := fun k hk => col_par hk (hpar k hk).1
  -- the colour is a small set of old elements
  have cprop : ∀ k, (∀ x ∈ c k, x < nxt 0) ∧ ∃ k', c k = G k' := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : rt k
      · rw [c1 k hk]; exact ⟨hk, k, rfl⟩
      · rw [c2 k hk]; exact ih _ (hpar k hk).1
  -- old elements of a bag are in the colour
  have cold : ∀ k, ∀ x ∈ V k, x < nxt 0 → x ∈ c k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx hx0
      rcases hVcase k x hx with h1 | h1
      · by_cases hk : rt k
        · rw [c1 k hk]; exact h1
        · rw [c2 k hk]; exact ih _ (hpar k hk).1 x ((hpar k hk).2 h1) hx0
      · have := nmono (Nat.zero_le k); omega
  -- a null fixes the colour
  have cnull : ∀ k, ∀ x ∈ V k, ∀ q, nxt q ≤ x → x < nxt (q + 1) → c k = c q := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx q hq1 hq2
      rcases hVcase k x hx with h1 | h1
      · by_cases hk : rt k
        · have := hk x h1
          have := nmono (Nat.zero_le q); omega
        · rw [c2 k hk]; exact ih _ (hpar k hk).1 x ((hpar k hk).2 h1) q hq1 hq2
      · have : k = q := by
          rcases lt_trichotomy k q with h2 | h2 | h2
          · have := nmono (Nat.succ_le_of_lt h2)
            simp only [Nat.succ_eq_add_one] at this; omega
          · exact h2
          · have := nmono (Nat.succ_le_of_lt h2)
            simp only [Nat.succ_eq_add_one] at this; omega
        rw [this]
  have birth : ∀ k x, nxt 0 ≤ x → x < nxt k → ∃ q, nxt q ≤ x ∧ x < nxt (q + 1) := by
    intro k
    induction k with
    | zero => intro x h1 h2; omega
    | succ k ih =>
      intro x h1 h2
      by_cases h3 : x < nxt k
      · exact ih x h1 h3
      · exact ⟨k, by omega, h2⟩
  -- pigeonhole
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, ∀ N, ∃ k, N ≤ k ∧ c k = S := by
    let f : ℕ → {A // A ∈ (Finset.range (nxt 0)).powerset} := fun k =>
      ⟨c k, Finset.mem_powerset.2 fun x hx => Finset.mem_range.2 ((cprop k).1 x hx)⟩
    obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
    refine ⟨y.1, fun N => ?_⟩
    obtain ⟨k, hk, hk2⟩ := (Set.infinite_coe_iff.1 hy).exists_gt N
    exact ⟨k, hk2.le, congrArg Subtype.val hk⟩
  have hSlt : ∀ x ∈ S, x < nxt 0 := by
    obtain ⟨k, _, hk⟩ := hS 0
    rw [← hk]; exact (cprop k).1
  -- saturation time
  obtain ⟨T, hT⟩ : ∃ T, ∀ k, ∀ a ∈ inst k, (∀ x ∈ atomVars a, x ∈ S) → a ∈ inst T := by
    have hex : ∀ a : Atom rs.numRels rs.arity, ∃ t, (∃ k, a ∈ inst k) → a ∈ inst t := by
      intro a
      by_cases ha : ∃ k, a ∈ inst k
      · obtain ⟨k, hk⟩ := ha; exact ⟨k, fun _ => hk⟩
      · exact ⟨0, fun hh => absurd hh ha⟩
    choose t ht using hex
    refine ⟨(finite_over S).toFinset.sup t, fun k a ha hx => ?_⟩
    exact imono (Finset.le_sup (f := t) ((finite_over S).mem_toFinset.2 hx)) (ht a ⟨k, ha⟩)
  let D0 : Set (Atom rs.numRels rs.arity) :=
    {a | a ∈ inst T ∧ ((∀ x ∈ atomVars a, x ∈ S) ∨
      ∃ e < T, c e = S ∧ a ∈ newAt (r e) (h e) (nxt e))}
  have hD0 : D0.Finite := (hfin T).subset fun a ha => ha.1
  refine ⟨hD0.toFinset, ?_, T + 1,
    fun i => Nat.casesOn i S (fun e => if c e = S then V e else ∅),
    fun i => Nat.casesOn i 0 (fun e => if rt e then 0 else par e + 1), ?_, ?_, ?_⟩
  · refine sim rs (fun k => inst (T + k)) (fun k => nxt (T + k)) (fun k => r (T + k))
      (fun k => h (T + k)) (fun k => hr _) (fun k => hact _) (fun k => hinst (T + k))
      (fun k => hbd _) ?_ hD0.toFinset (fun a ha => (hD0.mem_toFinset.1 ha).1)
      {k | c (T + k) = S} ?_ ?_
    · intro k r' hr' g hg
      obtain ⟨m, hm, hna⟩ := fair (T + k) r' hr' g hg
      refine ⟨m - T, by omega, ?_⟩
      show ¬ TriggerActive (inst (T + (m - T))) r' g
      rwa [show T + (m - T) = m by omega]
    · intro N
      obtain ⟨k, hk, hkS⟩ := hS (T + N)
      refine ⟨k - T, by omega, ?_⟩
      show c (T + (k - T)) = S
      rwa [show T + (k - T) = k by omega]
    · intro k hk b hb
      have hkS : c (T + k) = S := hk
      have hbI := (hact (T + k)).1 b hb
      have hbG : ∀ x ∈ atomVars (applyAtom (h (T + k)) b), x ∈ V (T + k) := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_vars_apply.1 hx
        exact Finset.mem_union_left _ (hGbody _ y ⟨b, hb, hy⟩)
      by_cases hold : ∀ x ∈ atomVars (applyAtom (h (T + k)) b), x < nxt 0
      · left
        have hxS : ∀ x ∈ atomVars (applyAtom (h (T + k)) b), x ∈ S := by
          intro x hx
          rw [← hkS]; exact cold _ x (hbG x hx) (hold x hx)
        exact hD0.mem_toFinset.2 ⟨hT _ _ hbI hxS, Or.inl hxS⟩
      · push_neg at hold
        obtain ⟨x, hx, hx0⟩ := hold
        rcases origin _ _ hbI with h1 | ⟨j, hj, h1⟩
        · have := lt_freshBound h1 hx
          omega
        · obtain ⟨q, hq1, hq2⟩ := birth _ x hx0 (hbd _ _ hbI x hx)
          have hjS : c j = S := by
            rw [cnull j x (hVnew j _ h1 x hx) q hq1 hq2, ← cnull _ x (hbG x hx) q hq1 hq2, hkS]
          by_cases hjT : j < T
          · left
            refine hD0.mem_toFinset.2 ⟨?_, Or.inr ⟨j, hjT, hjS, h1⟩⟩
            refine imono (Nat.succ_le_of_lt hjT) ?_
            show _ ∈ inst (j + 1)
            rw [hinst j]; exact Or.inr h1
          · right
            have hjj : T + (j - T) = j := by omega
            refine ⟨j - T, ?_, by omega, ?_⟩
            · show c (T + (j - T)) = S
              rw [hjj]; exact hjS
            · show _ ∈ newAt (r (T + (j - T))) (h (T + (j - T))) (nxt (T + (j - T)))
              rw [hjj]; exact h1
  · have hw : ∀ k, wt (r k) ≤ (rs.rules.map fun r => wt r).sum := fun k =>
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨r k, hr k, rfl⟩)
    have hGc : ∀ k, (G k).card ≤ ((r k).body.map fun a => 1 + rs.arity a.rel).sum := by
      intro k
      have h1 : (G k).card ≤ rs.arity (gd k).rel := by
        refine Finset.card_image_le.trans ?_
        simp only [Finset.card_univ, Fintype.card_fin]
        exact le_refl _
      have h2 : 1 + rs.arity (gd k).rel ≤ ((r k).body.map fun a => 1 + rs.arity a.rel).sum :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨gd k, hgd1 k, rfl⟩)
      omega
    intro i _
    cases i with
    | zero =>
      show S.card ≤ _
      obtain ⟨k, _, hk⟩ := hS 0
      obtain ⟨k', hk'⟩ := (cprop k).2
      rw [← hk, hk']
      refine le_trans ?_ (hw k')
      have := hGc k'
      unfold wt; omega
    | succ e =>
      show (if c e = S then V e else ∅).card ≤ _
      split_ifs
      · refine le_trans ?_ (hw e)
        have h1 := hGc e
        have h2 := (List.toFinset_card_le ((r e).head.flatMap fun b =>
          List.ofFn (applyAtom (freshExt (r e) (h e) (nxt e)) b).args)).trans (headCard _ _)
        have h3 := (Finset.card_union_le (G e) ((r e).head.flatMap fun b =>
          List.ofFn (applyAtom (freshExt (r e) (h e) (nxt e)) b).args).toFinset)
        show (G e ∪ _).card ≤ _
        unfold wt; omega
      · simp
  · intro i j hij _
    cases j with
    | zero => omega
    | succ e =>
      constructor
      · show (if rt e then 0 else par e + 1) < e + 1
        split_ifs with hk
        · omega
        · have := (hpar e hk).1; omega
      · intro x hx
        obtain ⟨hxi, hxe⟩ := Finset.mem_inter.1 hx
        replace hxe : x ∈ (if c e = S then V e else ∅) := hxe
        by_cases hce : c e = S
        swap
        · rw [if_neg hce] at hxe; simp at hxe
        rw [if_pos hce] at hxe
        have hxlt : x < nxt e := by
          cases i with
          | zero => exact lt_of_lt_of_le (hSlt x hxi) (nmono (Nat.zero_le e))
          | succ e' =>
            replace hxi : x ∈ (if c e' = S then V e' else ∅) := hxi
            split_ifs at hxi
            · exact lt_of_lt_of_le (hVlt e' x hxi) (nmono (by omega))
            · simp at hxi
        have hxG : x ∈ G e := by
          rcases hVcase e x hxe with h1 | h1
          · exact h1
          · omega
        by_cases hk : rt e
        · simp only [if_pos hk]
          show x ∈ S
          rw [← hce, c1 e hk]; exact hxG
        · simp only [if_neg hk]
          show x ∈ (if c (par e) = S then V (par e) else ∅)
          rw [if_pos (by rw [← c2 e hk]; exact hce)]
          exact (hpar e hk).2 hxG
  · intro a ha
    rcases (hD0.mem_toFinset.1 ha).2 with h1 | ⟨e, he, hce, h1⟩
    · exact ⟨0, by omega, h1⟩
    · refine ⟨e + 1, by omega, fun x hx => ?_⟩
      show x ∈ (if c e = S then V e else ∅)
      rw [if_pos hce]
      exact hVnew e a h1 x hx

end OMA.P_restricted_chase_termination_guarded_multihead_R1_H1

theorem chase_r1_h1 : OMA.R_restricted_chase_termination_guarded_multihead_R1.H1 := by
  intro rs hG hD
  obtain ⟨D, hD⟩ := hD
  exact OMA.P_restricted_chase_termination_guarded_multihead_R1_H1.core rs hG D hD

end

section -- restricted-chase-termination-guarded-multihead.R1.H2.lean (verbatim; 0 declarations already emitted)
-- Credit: @bigdegenenergy
-- Idea: add to every bag the first completion events of all pinned subqueries of rule
-- bodies and heads (pins in the bag), and the first occurrences of its values. Let E be
-- chronology restricted to pairs of events that share an enlarged bag.

namespace OMA.P_restricted_chase_termination_guarded_multihead_R1_H2

open OMA.S_restricted_chase_termination_guarded_multihead

/-! ### Trees coded by a parent function -/

inductive T (p : ℕ → ℕ) (c : ℕ) : ℕ → Prop
  | refl : T p c c
  | step {u : ℕ} : 1 ≤ u → T p c (p u) → T p c u

def Tree (p : ℕ → ℕ) (B : ℕ → Finset ℕ) : Prop :=
  ∀ i j, i < j → p j < j ∧ B i ∩ B j ⊆ B (p j)

def Sd (p : ℕ → ℕ) (t c : ℕ) (W : Set ℕ) : Prop :=
  (1 ≤ t ∧ c = p t ∧ W = {v | ¬ T p t v}) ∨ (1 ≤ c ∧ t = p c ∧ W = {v | T p c v})

section tree
variable {p : ℕ → ℕ} {B : ℕ → Finset ℕ}

lemma Tree.lt (hT : Tree p B) {j : ℕ} (h : 1 ≤ j) : p j < j := (hT 0 j h).1

lemma T_ge (hT : Tree p B) {c u : ℕ} (h : T p c u) : c ≤ u := by
  induction h with
  | refl => exact le_rfl
  | step hu _ ih => exact ih.trans (hT.lt hu).le

lemma T_root (hT : Tree p B) (u : ℕ) : T p 0 u := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    rcases Nat.eq_zero_or_pos u with rfl | h
    · exact T.refl
    · exact T.step h (ih _ (hT.lt h))

lemma T_child {t u : ℕ} (h : T p t u) : t = u ∨ ∃ c, 1 ≤ c ∧ p c = t ∧ T p c u := by
  induction h with
  | refl => exact Or.inl rfl
  | @step u hu _ ih =>
    right
    rcases ih with e | ⟨c, hc, e, h⟩
    · exact ⟨u, hu, e.symm, T.refl⟩
    · exact ⟨c, hc, e, T.step hu h⟩

lemma ri_aux (hT : Tree p B) {c : ℕ} (hc : 1 ≤ c) {x : ℕ} :
    ∀ k u v, u + v ≤ k → T p c u → ¬ T p c v → x ∈ B u → x ∈ B v →
      x ∈ B c ∧ x ∈ B (p c) := by
  intro k
  induction k with
  | zero =>
    intro u v h tu
    have := T_ge hT tu
    omega
  | succ k ih =>
    intro u v h tu tv xu xv
    rcases lt_trichotomy u v with l | e | l
    · have q := hT u v l
      refine ih u (p v) (by omega) tu (fun z => tv (T.step (by omega) z)) xu
        (q.2 (Finset.mem_inter.2 ⟨xu, xv⟩))
    · exact absurd (e ▸ tu) tv
    · have q := hT v u l
      have xp := q.2 (Finset.mem_inter.2 ⟨xv, xu⟩)
      cases tu with
      | refl => exact ⟨xu, xp⟩
      | step _ tu' => exact ih (p u) v (by omega) tu' tv xp xv

lemma Sd.ri (hT : Tree p B) {t c : ℕ} {W : Set ℕ} (h : Sd p t c W) {u v x : ℕ}
    (hu : u ∈ W) (hv : v ∉ W) (xu : x ∈ B u) (xv : x ∈ B v) : x ∈ B t ∧ x ∈ B c := by
  rcases h with ⟨ht, rfl, rfl⟩ | ⟨hc, rfl, rfl⟩
  · exact ri_aux hT ht _ v u le_rfl (not_not.1 hv) hu xv xu
  · exact (ri_aux hT hc _ u v le_rfl hu hv xu xv).symm

lemma Sd.notMem (hT : Tree p B) {t c : ℕ} {W : Set ℕ} (h : Sd p t c W) : t ∉ W := by
  rcases h with ⟨ht, rfl, rfl⟩ | ⟨hc, rfl, rfl⟩
  · exact fun h => h T.refl
  · intro h
    have := T_ge hT h
    have := hT.lt hc
    omega

lemma toward (hT : Tree p B) (u : ℕ) (R : ℕ → Prop) (hu : R u)
    (step : ∀ t c W, Sd p t c W → u ∈ W → R c → R t) : ∀ t, R t := by
  have down : ∀ k t, u - t ≤ k → T p t u → R t := by
    intro k
    induction k with
    | zero =>
      intro t h tu
      have := T_ge hT tu
      have e : t = u := by omega
      exact e ▸ hu
    | succ k ih =>
      intro t h tu
      rcases T_child tu with e | ⟨c, hc, e, tc⟩
      · exact e ▸ hu
      · have a := T_ge hT tc
        have b := hT.lt hc
        exact step t c _ (Or.inr ⟨hc, e.symm, rfl⟩) tc (ih c (by omega) tc)
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases tu : T p t u
    · exact down _ t le_rfl tu
    · have ht : 1 ≤ t := by
        rcases Nat.eq_zero_or_pos t with rfl | h
        · exact absurd (T_root hT u) tu
        · exact h
      exact step t (p t) _ (Or.inl ⟨ht, rfl, rfl⟩) tu (ih _ (hT.lt ht))

end tree

/-! ### Pinned queries -/

section query
variable {R : ℕ} {ar : Fin R → ℕ}

abbrev Z (D : Finset (Atom R ar)) (F : ℕ → Set (Atom R ar)) (P : ℕ → Prop) :
    Set (Atom R ar) := (D : Set _) ∪ {a | ∃ j, P j ∧ a ∈ F j}

lemma ap_congr {h g : ℕ → ℕ} {b : Atom R ar} (e : ∀ x ∈ atomVars b, h x = g x) :
    applyAtom h b = applyAtom g b := by
  unfold applyAtom
  congr 1
  funext i
  exact e _ ⟨i, rfl⟩

lemma ap_vars {h : ℕ → ℕ} {b : Atom R ar} {x : ℕ} (hx : x ∈ atomVars b) :
    h x ∈ atomVars (applyAtom h b) := by
  obtain ⟨i, rfl⟩ := hx
  exact ⟨i, rfl⟩

def V (S : Finset (Atom R ar)) (x : ℕ) : Prop := ∃ b ∈ S, x ∈ atomVars b

def Real (B : ℕ → Finset ℕ) (I : Set (Atom R ar)) (S : Finset (Atom R ar)) (t : ℕ)
    (g : ℕ → ℕ) : Prop :=
  ∃ h : ℕ → ℕ, (∀ b ∈ S, applyAtom h b ∈ I) ∧ ∀ x, V S x → 2 * g x ∈ B t → h x = g x

variable {B : ℕ → Finset ℕ}

lemma Real.mono {I J : Set (Atom R ar)} {S t g} (hs : I ⊆ J) (h : Real B I S t g) :
    Real B J S t g := by
  obtain ⟨h, a, b⟩ := h
  exact ⟨h, fun x hx => hs (a x hx), b⟩

lemma Real.conv {I : Set (Atom R ar)} {S t g h} (r : Real B I S t h)
    (e : ∀ x, V S x → 2 * g x ∈ B t → h x = g x) : Real B I S t g := by
  obtain ⟨k, a, b⟩ := r
  refine ⟨k, a, fun x hx m => ?_⟩
  have q := e x hx m
  rw [b x hx (by rw [q]; exact m), q]

lemma glue {I : Set (Atom R ar)} {S S1 S2 : Finset (Atom R ar)} {s : ℕ} {g h1 h2 : ℕ → ℕ}
    (cov : ∀ b ∈ S, b ∈ S1 ∨ b ∈ S2)
    (r1 : ∀ b ∈ S1, applyAtom h1 b ∈ I) (r2 : ∀ b ∈ S2, applyAtom h2 b ∈ I)
    (a1 : ∀ x, V S1 x → (V S2 x ∨ 2 * g x ∈ B s) → h1 x = g x)
    (a2 : ∀ x, V S2 x → (V S1 x ∨ 2 * g x ∈ B s) → h2 x = g x) : Real B I S s g := by
  classical
  refine ⟨fun x => if V S1 x then h1 x else h2 x, ?_, ?_⟩
  · intro b hb
    rcases cov b hb with m | m
    · rw [ap_congr (g := h1)]
      · exact r1 b m
      · intro x hx
        exact if_pos ⟨b, m, hx⟩
    · rw [ap_congr (g := h2)]
      · exact r2 b m
      · intro x hx
        have v2 : V S2 x := ⟨b, m, hx⟩
        by_cases v1 : V S1 x
        · rw [if_pos v1, a1 x v1 (Or.inl v2), a2 x v2 (Or.inl v1)]
        · exact if_neg v1
  · intro x hx m
    dsimp only
    by_cases v1 : V S1 x
    · rw [if_pos v1, a1 x v1 (Or.inr m)]
    · rw [if_neg v1]
      obtain ⟨b, hb, hx⟩ := hx
      rcases cov b hb with q | q
      · exact absurd ⟨b, q, hx⟩ v1
      · exact a2 x ⟨b, q, hx⟩ (Or.inr m)

def Cov (B : ℕ → Finset ℕ) (t : ℕ) (a : Atom R ar) : Prop := ∀ x ∈ atomVars a, 2 * x ∈ B t

lemma split {p : ℕ → ℕ} (hT : Tree p B) {t c : ℕ} {W : Set ℕ} (sd : Sd p t c W)
    (I : Set (Atom R ar)) (g : ℕ → ℕ) (S : Finset (Atom R ar)) {u : ℕ} (hu : u ∈ W)
    (cv : ∀ b ∈ S, ∃ v, Cov B v (applyAtom g b))
    (new : ∀ b ∈ S, applyAtom g b ∉ I → Cov B u (applyAtom g b)) :
    ∃ S1 S2 : Finset (Atom R ar), S1 ⊆ S ∧ S2 ⊆ S ∧ (∀ b ∈ S, b ∈ S1 ∨ b ∈ S2) ∧
      (∀ b ∈ S2, applyAtom g b ∈ I) ∧
      (∀ x, V S1 x → V S2 x → 2 * g x ∈ B t ∧ 2 * g x ∈ B c) ∧
      (∀ s, s ∉ W → ∀ x, V S1 x → 2 * g x ∈ B s → 2 * g x ∈ B t ∧ 2 * g x ∈ B c) := by
  classical
  let Q : Atom R ar → Prop := fun b => ∃ v ∈ W, Cov B v (applyAtom g b)
  refine ⟨S.filter Q, S.filter (fun b => ¬ Q b), Finset.filter_subset _ _,
    Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · intro b hb
    by_cases q : Q b
    · exact Or.inl (Finset.mem_filter.2 ⟨hb, q⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨hb, q⟩)
  · intro b hb
    obtain ⟨hb, q⟩ := Finset.mem_filter.1 hb
    by_contra n
    exact q ⟨u, hu, new b hb n⟩
  · rintro x ⟨b, hb, xb⟩ ⟨d, hd, xd⟩
    obtain ⟨hb, v, hv, cb⟩ := Finset.mem_filter.1 hb
    obtain ⟨hd, q⟩ := Finset.mem_filter.1 hd
    obtain ⟨w, cw⟩ := cv d hd
    have hw : w ∉ W := fun h => q ⟨w, h, cw⟩
    exact sd.ri hT hv hw (cb _ (ap_vars xb)) (cw _ (ap_vars xd))
  · rintro s hs x ⟨b, hb, xb⟩ m
    obtain ⟨hb, v, hv, cb⟩ := Finset.mem_filter.1 hb
    exact sd.ri hT hv hs (cb _ (ap_vars xb)) m

variable {D : Finset (Atom R ar)} {F : ℕ → Set (Atom R ar)}

lemma Z_mono {P Q : ℕ → Prop} (h : ∀ j, P j → Q j) : Z D F P ⊆ Z D F Q := by
  rintro a (m | ⟨j, hj, m⟩)
  · exact Or.inl m
  · exact Or.inr ⟨j, h j hj, m⟩

lemma Z_succ {N : ℕ → Prop} {M : ℕ} {a : Atom R ar} (h : a ∈ Z D F (fun j => N j ∧ j < M + 1))
    (n : a ∉ Z D F (fun j => N j ∧ j < M)) : N M ∧ a ∈ F M := by
  rcases h with m | ⟨j, ⟨hj, l⟩, m⟩
  · exact absurd (Or.inl m) n
  · rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
    · exact absurd (Or.inr ⟨j, ⟨hj, l⟩, m⟩) n
    · exact ⟨hj, m⟩

lemma Z_succ' {M : ℕ} {a : Atom R ar} (h : a ∈ Z D F (· < M + 1))
    (n : a ∉ Z D F (· < M)) : a ∈ F M := by
  rcases h with m | ⟨j, l, m⟩
  · exact absurd (Or.inl m) n
  · rcases Nat.lt_succ_iff_lt_or_eq.1 l with l | rfl
    · exact absurd (Or.inr ⟨j, l, m⟩) n
    · exact m

/-- `m` completes a pinned query at bag `t`. -/
def ev (B : ℕ → Finset ℕ) (D : Finset (Atom R ar)) (F : ℕ → Set (Atom R ar))
    (Q : Set (Finset (Atom R ar))) (t m : ℕ) : Prop :=
  ∃ S ∈ Q, ∃ g, Real B (Z D F (· < m + 1)) S t g ∧ ¬ Real B (Z D F (· < m)) S t g

variable {Q : Set (Finset (Atom R ar))}

lemma first {S : Finset (Atom R ar)} (hS : S ∈ Q) {t : ℕ} {g : ℕ → ℕ} {k : ℕ}
    (r : Real B (Z D F (· < k)) S t g) :
    Real B (Z D F (· < 0)) S t g ∨
      ∃ m < k, ev B D F Q t m ∧ Real B (Z D F (· < m + 1)) S t g := by
  induction k with
  | zero => exact Or.inl r
  | succ k ih =>
    by_cases q : Real B (Z D F (· < k)) S t g
    · rcases ih q with z | ⟨m, l, e⟩
      · exact Or.inl z
      · exact Or.inr ⟨m, by omega, e⟩
    · exact Or.inr ⟨k, by omega, ⟨S, hS, g, r, q⟩, r⟩

section main
variable {p : ℕ → ℕ} {H : ℕ → ℕ} (hT : Tree p B)
  (hD : ∀ a ∈ D, ∃ t, Cov B t a) (hH : ∀ i, ∀ a ∈ F i, Cov B (H i) a)
  (hQ : ∀ S ∈ Q, ∀ S' ⊆ S, S' ∈ Q)

include hD hH in
lemma covered {P : ℕ → Prop} {a : Atom R ar} (h : a ∈ Z D F P) : ∃ t, Cov B t a := by
  rcases h with m | ⟨j, _, m⟩
  · exact hD a m
  · exact ⟨_, hH j a m⟩

include hT hD hH hQ in
lemma path {a b s m : ℕ} {W : Set ℕ} (sd : Sd p a b W) (hm : H m ∈ W) (hs : s ∉ W)
    (e : ev B D F Q s m) : ev B D F Q a m ∧ ev B D F Q b m := by
  obtain ⟨S, hS, g, ⟨h, rh, ah⟩, n⟩ := e
  obtain ⟨S1, S2, s1, s2, cv, old, sh, tr⟩ := split hT sd (Z D F (· < m)) h S hm
    (fun b hb => covered hD hH (rh b hb))
    (fun b hb z => hH m _ (Z_succ' (rh b hb) z))
  have key : ∀ q, (∀ x, 2 * h x ∈ B a ∧ 2 * h x ∈ B b → 2 * h x ∈ B q) →
      ev B D F Q q m := by
    intro q hq
    refine ⟨S1, hQ S hS S1 s1, h, ⟨h, fun b hb => rh b (s1 hb), fun _ _ _ => rfl⟩, ?_⟩
    rintro ⟨h1, r1, a1⟩
    apply n
    refine Real.conv (h := h) (glue cv r1 old ?_ (fun _ _ _ => rfl)) ah
    rintro x v1 (v2 | w)
    · exact a1 x v1 (hq x (sh x v1 v2))
    · exact a1 x v1 (hq x (tr s hs x v1 w))
  exact ⟨key a fun _ h => h.1, key b fun _ h => h.2⟩

variable {In : ℕ → ℕ → Prop} (inH : ∀ m, In (H m) m) (inE : ∀ t m, ev B D F Q t m → In t m)
  (inS : ∀ t c W, Sd p t c W → ∃ s, (∀ m, ev B D F Q t m → In s m) ∧
    ∀ m, ev B D F Q c m → In s m)
  {N : ℕ → Prop} (dN : ∀ s i j, i ≤ j → In s i → In s j → N j → N i)

def Ok (J N : ℕ → Prop) (k : ℕ) : Prop := k = 0 ∨ ∃ m, k = m + 1 ∧ N m ∧ J m

include dN in
lemma fin {s t : ℕ} (hs : ∀ m, ev B D F Q t m → In s m) {S : Finset (Atom R ar)} (hS : S ∈ Q)
    {g : ℕ → ℕ} {k1 k2 : ℕ} (o1 : Ok (In s) N k1) (o2 : Ok (In s) N k2)
    (r : Real B (Z D F (· < max k1 k2)) S t g) :
    ∃ k, Ok (ev B D F Q t) N k ∧ Real B (Z D F (· < k)) S t g := by
  have o : Ok (In s) N (max k1 k2) := by
    rcases max_choice k1 k2 with h | h <;> rw [h] <;> assumption
  rcases first hS r with z | ⟨m, l, e, r'⟩
  · exact ⟨0, Or.inl rfl, z⟩
  · refine ⟨m + 1, Or.inr ⟨m, rfl, ?_, e⟩, r'⟩
    rcases o with o | ⟨j, o, nj, ij⟩
    · omega
    · exact dN s m j (by omega) (hs m e) ij nj

include hT hD hH hQ inH inE inS dN in
lemma upper : ∀ M, ∀ S ∈ Q, ∀ g t, (∀ b ∈ S, applyAtom g b ∈ Z D F (fun j => N j ∧ j < M)) →
    ∃ k, Ok (ev B D F Q t) N k ∧ Real B (Z D F (· < k)) S t g := by
  intro M
  induction M with
  | zero =>
    intro S _ g t h
    refine ⟨0, Or.inl rfl, g, fun b hb => ?_, fun _ _ _ => rfl⟩
    exact Z_mono (fun j hj => hj.2) (h b hb)
  | succ M ih =>
    intro S hS g t h
    by_cases nM : N M
    swap
    · apply ih S hS g t
      intro b hb
      by_contra z
      exact nM (Z_succ (h b hb) z).1
    revert S
    refine toward hT (H M) (fun t => ∀ S ∈ Q,
      (∀ b ∈ S, applyAtom g b ∈ Z D F (fun j => N j ∧ j < M + 1)) →
      ∃ k, Ok (ev B D F Q t) N k ∧ Real B (Z D F (· < k)) S t g) ?_ ?_ t
    · intro S hS h
      classical
      let S1 := S.filter (fun b => applyAtom g b ∉ Z D F (fun j => N j ∧ j < M))
      let S2 := S.filter (fun b => applyAtom g b ∈ Z D F (fun j => N j ∧ j < M))
      have c1 : ∀ x, V S1 x → 2 * g x ∈ B (H M) := by
        rintro x ⟨b, hb, hx⟩
        obtain ⟨hb, z⟩ := Finset.mem_filter.1 hb
        exact hH M _ (Z_succ (h b hb) z).2 _ (ap_vars hx)
      obtain ⟨k, ok, h2, r2, a2⟩ := ih S2 (hQ S hS S2 (Finset.filter_subset _ _)) g (H M)
        (fun b hb => (Finset.mem_filter.1 hb).2)
      refine fin dN (s := H M) (inE _) hS (k1 := M + 1) (k2 := k)
        (Or.inr ⟨M, rfl, nM, inH M⟩) (ok.imp id fun ⟨m, a, b, c⟩ => ⟨m, a, b, inE _ _ c⟩) ?_
      refine glue (S1 := S1) (S2 := S2) (h1 := g) (h2 := h2) ?_ ?_ ?_ (fun _ _ _ => rfl) ?_
      · intro b hb
        by_cases z : applyAtom g b ∈ Z D F (fun j => N j ∧ j < M)
        · exact Or.inr (Finset.mem_filter.2 ⟨hb, z⟩)
        · exact Or.inl (Finset.mem_filter.2 ⟨hb, z⟩)
      · intro b hb
        exact Z_mono (fun j hj => lt_of_lt_of_le hj.2 (le_max_left _ _))
          (h b (Finset.mem_filter.1 hb).1)
      · intro b hb
        exact Z_mono (fun j hj => lt_of_lt_of_le hj (le_max_right _ _)) (r2 b hb)
      · rintro x v2 (v1 | w)
        · exact a2 x v2 (c1 x v1)
        · exact a2 x v2 w
    · intro t c W sd hu Rc S hS h
      obtain ⟨S1, S2, s1, s2, cv, old, sh, tr⟩ := split hT sd
        (Z D F (fun j => N j ∧ j < M)) g S hu
        (fun b hb => covered hD hH (h b hb))
        (fun b hb z => hH M _ (Z_succ (h b hb) z).2)
      obtain ⟨s, st, sc⟩ := inS t c W sd
      obtain ⟨k1, o1, h1, r1, a1⟩ := Rc S1 (hQ S hS S1 s1) (fun b hb => h b (s1 hb))
      obtain ⟨k2, o2, h2, r2, a2⟩ := ih S2 (hQ S hS S2 s2) g t old
      refine fin dN (s := s) st hS (k1 := k1) (k2 := k2)
        (o1.imp id fun ⟨m, a, b, c⟩ => ⟨m, a, b, sc _ c⟩)
        (o2.imp id fun ⟨m, a, b, c⟩ => ⟨m, a, b, st _ c⟩) ?_
      refine glue (S1 := S1) (S2 := S2) (h1 := h1) (h2 := h2) cv ?_ ?_ ?_ ?_
      · intro b hb
        exact Z_mono (fun j hj => lt_of_lt_of_le hj (le_max_left _ _)) (r1 b hb)
      · intro b hb
        exact Z_mono (fun j hj => lt_of_lt_of_le hj (le_max_right _ _)) (r2 b hb)
      · rintro x v1 (v2 | w)
        · exact a1 x v1 (sh x v1 v2).2
        · exact a1 x v1 (tr t (sd.notMem hT) x v1 w).2
      · rintro x v2 (v1 | w)
        · exact a2 x v2 (sh x v1 v2).1
        · exact a2 x v2 w

include hT hD hH hQ inH inE dN in
lemma lower : ∀ m, N m → ∀ t, ∀ S ∈ Q, ∀ g, ev B D F Q t m →
    Real B (Z D F (· < m + 1)) S t g → Real B (Z D F N) S t g := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro nm
  have old : ∀ t, In t m → ∀ S ∈ Q, ∀ g, Real B (Z D F (· < m)) S t g →
      Real B (Z D F N) S t g := by
    intro t it S hS g r
    rcases first hS r with z | ⟨k, l, e, r'⟩
    · exact z.mono (Z_mono fun j hj => absurd hj (Nat.not_lt_zero j))
    · exact ih k l (dN t k m l.le (inE _ _ e) it nm) t S hS g e r'
  refine toward hT (H m) _ ?_ ?_
  · rintro S hS g - ⟨h, rh, ah⟩
    classical
    let S1 := S.filter (fun b => applyAtom h b ∉ Z D F (· < m))
    let S2 := S.filter (fun b => applyAtom h b ∈ Z D F (· < m))
    have c1 : ∀ x, V S1 x → 2 * h x ∈ B (H m) := by
      rintro x ⟨b, hb, hx⟩
      obtain ⟨hb, z⟩ := Finset.mem_filter.1 hb
      exact hH m _ (Z_succ' (rh b hb) z) _ (ap_vars hx)
    obtain ⟨h2, r2, a2⟩ := old (H m) (inH m) S2 (hQ S hS S2 (Finset.filter_subset _ _)) h
      ⟨h, fun b hb => (Finset.mem_filter.1 hb).2, fun _ _ _ => rfl⟩
    refine Real.conv (h := h) ?_ ah
    refine glue (S1 := S1) (S2 := S2) (h1 := h) (h2 := h2) ?_ ?_ r2 (fun _ _ _ => rfl) ?_
    · intro b hb
      by_cases z : applyAtom h b ∈ Z D F (· < m)
      · exact Or.inr (Finset.mem_filter.2 ⟨hb, z⟩)
      · exact Or.inl (Finset.mem_filter.2 ⟨hb, z⟩)
    · intro b hb
      obtain ⟨hb, z⟩ := Finset.mem_filter.1 hb
      exact Or.inr ⟨m, nm, Z_succ' (rh b hb) z⟩
    · rintro x v2 (v1 | w)
      · exact a2 x v2 (c1 x v1)
      · exact a2 x v2 w
  · rintro t c W sd hu Rc S hS g e ⟨h, rh, ah⟩
    obtain ⟨S1, S2, s1, s2, cv, ol, sh, tr⟩ := split hT sd (Z D F (· < m)) h S hu
      (fun b hb => covered hD hH (rh b hb))
      (fun b hb z => hH m _ (Z_succ' (rh b hb) z))
    have ec := (path hT hD hH hQ sd hu (sd.notMem hT) e).2
    obtain ⟨h1, r1, a1⟩ := Rc S1 (hQ S hS S1 s1) h ec
      ⟨h, fun b hb => rh b (s1 hb), fun _ _ _ => rfl⟩
    obtain ⟨h2, r2, a2⟩ := old t (inE _ _ e) S2 (hQ S hS S2 s2) h ⟨h, ol, fun _ _ _ => rfl⟩
    refine Real.conv (h := h) ?_ ah
    refine glue (S1 := S1) (S2 := S2) (h1 := h1) (h2 := h2) cv r1 r2 ?_ ?_
    · rintro x v1 (v2 | w)
      · exact a1 x v1 (sh x v1 v2).2
      · exact a1 x v1 (tr t (sd.notMem hT) x v1 w).2
    · rintro x v2 (v1 | w)
      · exact a2 x v2 (sh x v1 v2).1
      · exact a2 x v2 w

end main

/-! ### Counting -/

lemma pick {α : Type*} (X : Finset α) (W : α → ℕ → Prop)
    (uq : ∀ a m m', W a m → W a m' → m = m') :
    ∃ Y : Finset ℕ, Y.card ≤ X.card ∧ ∀ a ∈ X, ∀ m, W a m → m ∈ Y := by
  classical
  refine ⟨X.image fun a => if h : ∃ m, W a m then h.choose else 0, Finset.card_image_le, ?_⟩
  intro a ha m hm
  refine Finset.mem_image.2 ⟨a, ha, ?_⟩
  have h : ∃ m, W a m := ⟨m, hm⟩
  rw [dif_pos h]
  exact uq a _ _ h.choose_spec hm

lemma vars_card (L : List (Atom R ar)) : ∃ X : Finset ℕ, (∀ b ∈ L, ∀ x ∈ atomVars b, x ∈ X) ∧
    L.length + X.card ≤ (L.map fun a => 1 + ar a.rel).sum := by
  classical
  induction L with
  | nil => exact ⟨∅, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨X, hX, c⟩ := ih
    refine ⟨Finset.univ.image a.args ∪ X, ?_, ?_⟩
    · intro b hb x hx
      rcases List.mem_cons.1 hb with rfl | hb
      · obtain ⟨i, rfl⟩ := hx
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · exact Finset.mem_union_right _ (hX b hb x hx)
    · have h1 := Finset.card_union_le (Finset.univ.image a.args) X
      have h2 : (Finset.univ.image a.args).card ≤ ar a.rel := by
        simpa using (Finset.card_image_le (s := Finset.univ) (f := a.args))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

lemma count_one [DecidableEq (Atom R ar)] (L : List (Atom R ar)) (t n : ℕ)
    (hB : (B t).card ≤ 2 * n + 1) (hL : (L.map fun a => 1 + ar a.rel).sum ≤ n) :
    ∃ Y : Finset ℕ, Y.card ≤ (4 * (n + 1)) ^ n ∧
      ∀ m, ev B D F {S | S ⊆ L.toFinset} t m → m ∈ Y := by
  classical
  obtain ⟨X, hX, cX⟩ := vars_card L
  let pin : (ℕ → ℕ) → X → Option (B t) := fun g x =>
    if h : 2 * g x ∈ B t then some ⟨_, h⟩ else none
  have pin_eq : ∀ g g', pin g = pin g' → ∀ x ∈ X, 2 * g' x ∈ B t → g x = g' x := by
    intro g g' e x hx m
    have q := congrFun e ⟨x, hx⟩
    simp only [pin, dif_pos m] at q
    split_ifs at q with h
    have := congrArg Subtype.val (Option.some.inj q)
    simp only at this
    omega
  let W : Finset (Atom R ar) × (X → Option (B t)) → ℕ → Prop := fun a m =>
    a.1 ⊆ L.toFinset ∧ ∃ g, pin g = a.2 ∧
      Real B (Z D F (· < m + 1)) a.1 t g ∧ ¬ Real B (Z D F (· < m)) a.1 t g
  have le : ∀ a m m', W a m → W a m' → m' ≤ m := by
    rintro ⟨S, σ⟩ m m' ⟨hS, g, e, r, _⟩ ⟨_, g', e', _, n'⟩
    by_contra l
    apply n'
    refine Real.conv (h := g) (r.mono (Z_mono fun j hj => by omega)) ?_
    rintro x ⟨b, hb, hx⟩ q
    exact pin_eq g g' (e.trans e'.symm) x (hX b (List.mem_toFinset.1 (hS hb)) x hx) q
  obtain ⟨Y, cY, hY⟩ := pick (L.toFinset.powerset ×ˢ (Finset.univ : Finset (X → Option (B t)))) W
    (fun a m m' h h' => le_antisymm (le a m' m h' h) (le a m m' h h'))
  refine ⟨Y, cY.trans ?_, ?_⟩
  · rw [Finset.card_product, Finset.card_powerset, Finset.card_univ, Fintype.card_fun,
      Fintype.card_option, Fintype.card_coe, Fintype.card_coe]
    have a1 : L.toFinset.card ≤ L.length := List.toFinset_card_le L
    calc 2 ^ L.toFinset.card * ((B t).card + 1) ^ X.card
        ≤ (4 * (n + 1)) ^ L.toFinset.card * (4 * (n + 1)) ^ X.card :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
      _ = (4 * (n + 1)) ^ (L.toFinset.card + X.card) := (pow_add _ _ _).symm
      _ ≤ (4 * (n + 1)) ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  · rintro m ⟨S, hS, g, r, nr⟩
    exact hY (S, pin g) (Finset.mem_product.2 ⟨Finset.mem_powerset.2 hS, Finset.mem_univ _⟩) m
      ⟨hS, g, rfl, r, nr⟩

/-- `m` introduces a value of bag `t`. -/
def oc (B : ℕ → Finset ℕ) (D : Finset (Atom R ar)) (F : ℕ → Set (Atom R ar))
    (t m : ℕ) : Prop :=
  ∃ v, 2 * v ∈ B t ∧ (∃ a ∈ F m, v ∈ atomVars a) ∧ ∀ a ∈ Z D F (· < m), v ∉ atomVars a

lemma count_oc (t : ℕ) : ∃ Y : Finset ℕ, Y.card ≤ (B t).card ∧ ∀ m, oc B D F t m → m ∈ Y := by
  have le : ∀ v m m', ((∃ a ∈ F m, v ∈ atomVars a) ∧ ∀ a ∈ Z D F (· < m), v ∉ atomVars a) →
      ((∃ a ∈ F m', v ∈ atomVars a) ∧ ∀ a ∈ Z D F (· < m'), v ∉ atomVars a) → m' ≤ m := by
    rintro v m m' ⟨⟨a, ha, va⟩, _⟩ ⟨_, n⟩
    by_contra l
    exact n a (Or.inr ⟨m, by omega, ha⟩) va
  obtain ⟨Y, c, h⟩ := pick (B t) (fun y m => (∃ a ∈ F m, y / 2 ∈ atomVars a) ∧
    ∀ a ∈ Z D F (· < m), y / 2 ∉ atomVars a)
    (fun a m m' h h' => le_antisymm (le _ m' m h' h) (le _ m m' h h'))
  refine ⟨Y, c, ?_⟩
  rintro m ⟨v, hv, q⟩
  refine h (2 * v) hv m ?_
  have : 2 * v / 2 = v := by omega
  rw [this]
  exact q

end query

lemma len_le {α : Type*} (l : List α) (c : α → ℕ) (h : ∀ a, 1 ≤ c a) :
    l.length ≤ (l.map c).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

open scoped Classical in
def Qs (rs : RuleSet) : Set (Finset (Atom rs.numRels rs.arity)) :=
  {S | ∃ r ∈ rs.rules, S ⊆ r.body.toFinset ∨ S ⊆ r.head.toFinset}

lemma count_all (rs : RuleSet) (n : ℕ) (hn : (rs.rules.map fun r => 1 +
      (r.body.map fun a => 1 + rs.arity a.rel).sum +
      (r.head.map fun a => 1 + rs.arity a.rel).sum).sum ≤ n)
    (B : ℕ → Finset ℕ) (hB : ∀ t, (B t).card ≤ 2 * n + 1)
    (D : Finset (Atom rs.numRels rs.arity)) (F : ℕ → Set (Atom rs.numRels rs.arity)) (t : ℕ) :
    ∃ Y : Finset ℕ, Y.card ≤ 9 * (n + 1) * (4 * (n + 1)) ^ n ∧
      ∀ m, m ∈ Y ↔ (ev B D F (Qs rs) t m ∨ oc B D F t m) := by
  classical
  have each : ∀ r ∈ rs.rules, ∃ Y : Finset ℕ, Y.card ≤ 2 * (4 * (n + 1)) ^ n ∧
      ∀ m, (ev B D F {S | S ⊆ r.body.toFinset} t m ∨ ev B D F {S | S ⊆ r.head.toFinset} t m) →
        m ∈ Y := by
    intro r hr
    have c := (List.single_le_sum (l := rs.rules.map fun r => 1 +
      (r.body.map fun a => 1 + rs.arity a.rel).sum +
      (r.head.map fun a => 1 + rs.arity a.rel).sum) (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem hr)).trans hn
    obtain ⟨Y1, c1, h1⟩ := count_one (B := B) (D := D) (F := F) r.body t n (hB t) (by omega)
    obtain ⟨Y2, c2, h2⟩ := count_one (B := B) (D := D) (F := F) r.head t n (hB t) (by omega)
    refine ⟨Y1 ∪ Y2, (Finset.card_union_le _ _).trans (by omega), ?_⟩
    rintro m (h | h)
    · exact Finset.mem_union_left _ (h1 m h)
    · exact Finset.mem_union_right _ (h2 m h)
  choose! Y cY hY using each
  obtain ⟨O, cO, hO⟩ := count_oc (B := B) (D := D) (F := F) t
  refine ⟨((rs.rules.toFinset.biUnion Y) ∪ O).filter
    (fun m => ev B D F (Qs rs) t m ∨ oc B D F t m), ?_, ?_⟩
  · refine (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans ?_)
    have a := Finset.card_biUnion_le_card_mul rs.rules.toFinset Y (2 * (4 * (n + 1)) ^ n)
      (fun r hr => cY r (List.mem_toFinset.1 hr))
    have b : rs.rules.toFinset.card ≤ n :=
      (List.toFinset_card_le _).trans ((len_le _ _ (fun r => by omega)).trans hn)
    have d := Nat.mul_le_mul_right (2 * (4 * (n + 1)) ^ n) b
    have e := hB t
    have f : 1 ≤ (4 * (n + 1)) ^ n := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.zero_le n, Nat.mul_le_mul_left (2 * n + 1) f]
  · intro m
    rw [Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with ⟨S, ⟨r, hr, hS⟩, h⟩ | h
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨r, List.mem_toFinset.2 hr, ?_⟩)
      exact hY r hr m (hS.imp (fun q => ⟨S, q, h⟩) (fun q => ⟨S, q, h⟩))
    · exact Finset.mem_union_right _ (hO m h)

end OMA.P_restricted_chase_termination_guarded_multihead_R1_H2

open OMA.S_restricted_chase_termination_guarded_multihead
open OMA.P_restricted_chase_termination_guarded_multihead_R1_H2 in
theorem chase_r1_h2 : OMA.R_restricted_chase_termination_guarded_multihead_R1.H2 := by
  classical
  intro rs _ n hn D F bags fires A hb hf
  obtain ⟨B, p, hB, hT, hD, hF, _⟩ := hb
  replace hT : Tree p B := hT
  choose H hH1 hH2 using hF
  choose X cX hX using count_all rs n hn B hB D F
  have hQ : ∀ S ∈ Qs rs, ∀ S' ⊆ S, S' ∈ Qs rs := by
    rintro S ⟨r, hr, h⟩ S' hs
    exact ⟨r, hr, h.imp hs.trans hs.trans⟩
  let od : ℕ → ℕ := fun m => 2 * m + 1
  let C : ℕ → Finset ℕ := fun t =>
    B t ∪ ((X t).image od ∪ if t = 0 then ∅ else (X (p t)).image od)
  have mod : ∀ (Y : Finset ℕ) m, 2 * m + 1 ∈ Y.image od ↔ m ∈ Y := by
    intro Y m
    simp only [Finset.mem_image, od]
    constructor
    · rintro ⟨k, hk, e⟩
      have : k = m := by omega
      exact this ▸ hk
    · exact fun h => ⟨m, h, rfl⟩
  have mev : ∀ (Y : Finset ℕ) m, 2 * m ∉ Y.image od := by
    intro Y m h
    obtain ⟨k, _, e⟩ := Finset.mem_image.1 h
    simp only [od] at e
    omega
  have Co : ∀ t m, 2 * m + 1 ∈ C t ↔ (2 * m + 1 ∈ B t ∨ m ∈ X t ∨ (1 ≤ t ∧ m ∈ X (p t))) := by
    intro t m
    simp only [C, Finset.mem_union, mod]
    by_cases h : t = 0
    · simp [h]
    · rw [if_neg h, mod]
      have : 1 ≤ t := by omega
      simp [this]
  have Ce : ∀ t m, 2 * m ∈ C t ↔ 2 * m ∈ B t := by
    intro t m
    simp only [C, Finset.mem_union]
    constructor
    · rintro (h | h | h)
      · exact h
      · exact absurd h (mev _ _)
      · split_ifs at h
        · simp at h
        · exact absurd h (mev _ _)
    · exact Or.inl
  have BC : ∀ t x, x ∈ B t → x ∈ C t := fun t x h => Finset.mem_union_left _ h
  -- connectedness of the enlarged bags
  have pathX : ∀ a b s m W, Sd p a b W → H m ∈ W → s ∉ W →
      (2 * m + 1 ∈ B s ∨ m ∈ X s) → (2 * m + 1 ∈ B a ∨ m ∈ X a) ∧ (2 * m + 1 ∈ B b ∨ m ∈ X b) := by
    intro a b s m W sd hm hs h
    rcases h with h | h
    · exact (sd.ri hT hm hs (hH1 m) h).imp Or.inl Or.inl
    · rcases (hX s m).1 h with h | ⟨v, hv, ⟨q, qF, vq⟩, nw⟩
      · exact (path hT hD hH2 hQ sd hm hs h).imp
          (fun h => Or.inr ((hX _ _).2 (Or.inl h))) (fun h => Or.inr ((hX _ _).2 (Or.inl h)))
      · exact (sd.ri hT hm hs (hH2 m q qF v vq) hv).imp
          (fun h => Or.inr ((hX _ _).2 (Or.inr ⟨v, h, ⟨q, qF, vq⟩, nw⟩)))
          (fun h => Or.inr ((hX _ _).2 (Or.inr ⟨v, h, ⟨q, qF, vq⟩, nw⟩)))
  have conn0 : ∀ i j m, i < j → (2 * m + 1 ∈ B i ∨ m ∈ X i) → (2 * m + 1 ∈ B j ∨ m ∈ X j) →
      (2 * m + 1 ∈ B (p j) ∨ m ∈ X (p j)) := by
    intro i j m l hi hj
    by_cases t : T p j (H m)
    · refine (pathX (p j) j i m {v | T p j v} (Or.inr ⟨by omega, rfl, rfl⟩) t ?_ hi).1
      intro z
      have := T_ge hT z
      omega
    · exact (pathX j (p j) j m {v | ¬ T p j v} (Or.inl ⟨by omega, rfl, rfl⟩) t
        (fun z => z T.refl) hj).2
  have hC : ∀ i j, i < j → p j < j ∧ C i ∩ C j ⊆ C (p j) := by
    intro i j l
    refine ⟨(hT i j l).1, fun x hx => ?_⟩
    obtain ⟨xi, xj⟩ := Finset.mem_inter.1 hx
    rcases Nat.even_or_odd' x with ⟨m, rfl | rfl⟩
    · rw [Ce] at *
      exact (hT i j l).2 (Finset.mem_inter.2 ⟨xi, xj⟩)
    · rw [Co] at xi xj ⊢
      have fin' : (2 * m + 1 ∈ B (p j) ∨ m ∈ X (p j)) →
          (2 * m + 1 ∈ B (p j) ∨ m ∈ X (p j) ∨ (1 ≤ p j ∧ m ∈ X (p (p j)))) :=
        fun h => h.imp id Or.inl
      apply fin'
      rcases xj with h | h | h
      rotate_left 2
      · exact Or.inr h.2
      all_goals
        rcases xi with h' | h' | ⟨h1, h'⟩
        · exact conn0 i j m l (by tauto) (by tauto)
        · exact conn0 i j m l (by tauto) (by tauto)
        · exact conn0 (p i) j m ((hT.lt h1).trans l) (by tauto) (by tauto)
  let E : ℕ → ℕ → Prop := fun i j => i < j ∧ ∃ t, 2 * i + 1 ∈ C t ∧ 2 * j + 1 ∈ C t
  let In : ℕ → ℕ → Prop := fun t m => 2 * m + 1 ∈ C t
  have inH : ∀ m, In (H m) m := fun m => BC _ _ (hH1 m)
  have inE : ∀ t m, ev B D F (Qs rs) t m → In t m := fun t m h =>
    (Co t m).2 (Or.inr (Or.inl ((hX t m).2 (Or.inl h))))
  have inS : ∀ t c W, Sd p t c W → ∃ s, (∀ m, ev B D F (Qs rs) t m → In s m) ∧
      ∀ m, ev B D F (Qs rs) c m → In s m := by
    rintro t c W (⟨h, rfl, -⟩ | ⟨h, rfl, -⟩)
    · exact ⟨t, inE t, fun m q => (Co t m).2 (Or.inr (Or.inr ⟨h, (hX _ m).2 (Or.inl q)⟩))⟩
    · exact ⟨c, fun m q => (Co c m).2 (Or.inr (Or.inr ⟨h, (hX _ m).2 (Or.inl q)⟩)), inE c⟩
  refine ⟨E, fun i j h => h.1, ⟨C, p, ?_, hC, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    have c1 := hB t
    have c2 : ((X t).image od).card ≤ _ := Finset.card_image_le.trans (cX t)
    have c3 : (if t = 0 then ∅ else (X (p t)).image od).card ≤
        9 * (n + 1) * (4 * (n + 1)) ^ n := by
      split_ifs
      · simp
      · exact Finset.card_image_le.trans (cX (p t))
    have c4 := Finset.card_union_le (B t)
      ((X t).image od ∪ if t = 0 then ∅ else (X (p t)).image od)
    have c5 := Finset.card_union_le ((X t).image od) (if t = 0 then ∅ else (X (p t)).image od)
    have c6 : 18 * (n + 1) * (4 * (n + 1)) ^ n = 9 * (n + 1) * (4 * (n + 1)) ^ n +
        9 * (n + 1) * (4 * (n + 1)) ^ n := by ring
    change (B t ∪ ((X t).image od ∪ if t = 0 then ∅ else (X (p t)).image od)).card ≤ _
    omega
  · intro a ha
    obtain ⟨t, h⟩ := hD a ha
    exact ⟨t, fun x hx => BC _ _ (h x hx)⟩
  · intro i
    exact ⟨H i, inH i, fun a ha x hx => BC _ _ (hH2 i a ha x hx)⟩
  · exact fun i j h => h.2
  intro i
  obtain ⟨r, hr, h, body, act, Fi, inj, fresh⟩ := hf i
  have hbQ : r.body.toFinset ∈ Qs rs := ⟨r, hr, Or.inl (Finset.Subset.refl _)⟩
  have hhQ : r.head.toFinset ∈ Qs rs := ⟨r, hr, Or.inr (Finset.Subset.refl _)⟩
  have hv : ∀ b ∈ r.head, ∀ x ∈ atomVars b, 2 * h x ∈ B (H i) := by
    intro b hb x hx
    exact hH2 i (applyAtom h b) (by rw [Fi]; exact ⟨b, hb, rfl⟩) _ (ap_vars hx)
  -- the body, rebuilt from predecessors
  have low : Real B (Z D F (fun j => Relation.TransGen E j i)) r.body.toFinset (H i) h := by
    have r0 : Real B (Z D F (· < i)) r.body.toFinset (H i) h :=
      ⟨h, fun b hb => body b (List.mem_toFinset.1 hb), fun _ _ _ => rfl⟩
    rcases first hbQ r0 with z | ⟨m, l, e, r'⟩
    · exact z.mono (Z_mono fun j hj => absurd hj (Nat.not_lt_zero j))
    · refine lower (N := fun j => Relation.TransGen E j i) hT hD hH2 hQ inH inE ?_ m
        (Relation.TransGen.single (show E m i from ⟨l, H i, inE _ _ e, inH i⟩)) (H i) _ hbQ h e r'
      intro s a b l ia ib tb
      rcases Nat.lt_or_eq_of_le l with l | rfl
      · exact Relation.TransGen.head ⟨l, s, ia, ib⟩ tb
      · exact tb
  obtain ⟨h1, r1, a1⟩ := low
  let k : ℕ → ℕ := fun x => if x ∈ bodyVars r then h1 x else h x
  have kb : ∀ x ∈ bodyVars r, k x = h1 x := fun x hx => if_pos hx
  have kn : ∀ x, x ∉ bodyVars r → k x = h x := fun x hx => if_neg hx
  have kh : ∀ b ∈ r.head, ∀ x ∈ atomVars b, k x = h x := by
    intro b hb x hx
    by_cases q : x ∈ bodyVars r
    · rw [kb x q]
      obtain ⟨a, ha, xa⟩ := q
      exact a1 x ⟨a, List.mem_toFinset.2 ha, xa⟩ (hv b hb x hx)
    · exact kn x q
  refine ⟨r, hr, k, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [ap_congr (g := h1) (fun x hx => kb x ⟨a, ha, hx⟩)]
    exact r1 a (List.mem_toFinset.2 ha)
  · rintro ⟨g, gb, gh⟩
    have dN : ∀ s a b, a ≤ b → In s a → In s b → ¬ Relation.ReflTransGen E i b →
        ¬ Relation.ReflTransGen E i a := by
      intro s a b l ia ib nb na
      rcases Nat.lt_or_eq_of_le l with l | rfl
      · exact nb (na.tail ⟨l, s, ia, ib⟩)
      · exact nb na
    -- a finite head uses finitely many producers
    have bd : ∃ M, ∀ b ∈ r.head.toFinset, applyAtom g b ∈
        Z D F (fun j => ¬ Relation.ReflTransGen E i j ∧ j < M) := by
      have one : ∀ b ∈ r.head.toFinset, ∃ M, applyAtom g b ∈
          Z D F (fun j => ¬ Relation.ReflTransGen E i j ∧ j < M) := by
        intro b hb
        rcases gh b (List.mem_toFinset.1 hb) with m | ⟨j, hj, m⟩
        · exact ⟨0, Or.inl m⟩
        · exact ⟨j + 1, Or.inr ⟨j, ⟨hj, Nat.lt_succ_self j⟩, m⟩⟩
      choose! M hM using one
      exact ⟨r.head.toFinset.sup M, fun b hb => Z_mono
        (fun j hj => ⟨hj.1, lt_of_lt_of_le hj.2 (Finset.le_sup (f := M) hb)⟩) (hM b hb)⟩
    obtain ⟨M, hM⟩ := bd
    obtain ⟨q, ok, rq⟩ := upper hT hD hH2 hQ inH inE inS dN M _ hhQ g (H i) hM
    have qi : q ≤ i := by
      rcases ok with ok | ⟨m, rfl, nm, em⟩
      · omega
      · by_contra l
        apply nm
        rcases Nat.lt_or_eq_of_le (show i ≤ m by omega) with l' | rfl
        · exact Relation.ReflTransGen.single (show E i m from ⟨l', H i, inH i, inE _ _ em⟩)
        · exact Relation.ReflTransGen.refl
    obtain ⟨h2, r2, a2⟩ := rq
    apply act
    refine ⟨fun x => if V r.head.toFinset x then h2 x else h x, ?_, ?_⟩
    · intro x hx
      dsimp only
      split_ifs with vx
      · obtain ⟨b, hb, xb⟩ := id vx
        have hb' := List.mem_toFinset.1 hb
        have e : g x = h x := (gb x hx).trans (kh b hb' x xb)
        rw [a2 x vx (by rw [e]; exact hv b hb' x xb), e]
      · rfl
    · intro b hb
      have hb' := List.mem_toFinset.2 hb
      rw [ap_congr (g := h2) (fun x hx => if_pos ⟨b, hb', hx⟩)]
      exact Z_mono (fun j hj => lt_of_lt_of_le hj qi) (r2 b hb')
  · rw [Fi]
    ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, ap_congr (kh b hb)⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, (ap_congr (kh b hb)).symm⟩
  · intro x hx y hy e
    rw [kn x hx, kn y hy] at e
    exact inj hx hy e
  · intro b hb x hx nx a ha va
    rw [kn x nx] at va
    rcases ha with ha | ⟨j, nj, ha⟩
    · exact fresh b hb x hx nx a (Or.inl ha) va
    · rcases Nat.lt_or_ge j i with l | l
      · exact fresh b hb x hx nx a (Or.inr ⟨j, l, ha⟩) va
      · apply nj
        rcases Nat.lt_or_eq_of_le l with l | rfl
        · refine Relation.ReflTransGen.single (show E i j from ⟨l, H j, ?_, inH j⟩)
          refine (Co _ _).2 (Or.inr (Or.inl ((hX _ _).2 (Or.inr ⟨h x, hH2 j a ha _ va, ?_, ?_⟩))))
          · exact ⟨applyAtom h b, by rw [Fi]; exact ⟨b, hb, rfl⟩, ap_vars hx⟩
          · exact fun a ha => fresh b hb x hx nx a ha
        · exact Relation.ReflTransGen.refl

end

section -- restricted-chase-termination-guarded-multihead.R1.H3.R2.lean (verbatim; 0 declarations already emitted)
-- Reduction restricted-chase-termination-guarded-multihead.R1.H3.R2
-- Credit: @bigdegenenergy
-- Splits static bounded-treewidth chase satisfiability (H3) into:
--   H1: Computable MSO (S2S) encoding of bounded-treewidth guarded chase runs.
--   H2: Computable emptiness decision procedure for parity tree automata.
--   H3: Computable complementation for nondeterministic parity tree automata.
-- The single open step H3 is standard parity tree automaton complementation,
-- decoupled from chase theory, TGDs, tree decompositions, and MSO structure.

namespace OMA.R_restricted_chase_termination_guarded_multihead_R1_H3_R2

open OMA.S_restricted_chase_termination_guarded_multihead Relation

def H1 : Prop :=
  ∀ W : List Bool → ℕ, Computable W →
  ∃ c : List Bool → List (ℕ × ℕ × ℕ × ℕ), Computable c ∧ ∀ rs, IsGuarded rs →
  let z : ℕ × ((List Bool → ℕ) → Prop) := (0, fun _ => False)
  let step := fun (s : List (ℕ × ((List Bool → ℕ) → Prop))) (o : ℕ × ℕ × ℕ × ℕ) => match o with
    | (0,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t w).testBit j = true) :: s
    | (1,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t (w++[false])).testBit j = true) :: s
    | (2,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t (w++[true])).testBit j = true) :: s
    | (3,_,_,_) => match s with | (m,Q)::(k,P)::r => if k=m then (k, fun t => P t ∨ Q t)::r else z::r | _ => z::s
    | (4,_,_,_) => match s with | (k,P)::r => (k, fun t => ¬ P t)::r | [] => [z]
    | (5,_,_,_) => match s with | (k+1,P)::r => (k, fun t => ∃ X : List Bool → Bool, P (fun w => 2*t w + (X w).toNat))::r | _ => z::s
    | _ => z::s
  (match (c (encRuleSet rs)).foldl step [] with | (0,P)::_ => P (fun _ => 0) | _ => False) ↔
  ∃ (D : Finset (Atom rs.numRels rs.arity)) (F : ℕ → Set (Atom rs.numRels rs.arity)) (E : ℕ → ℕ → Prop),
  let A := fun P => (D : Set _) ∪ {a | ∃ j, P j ∧ a ∈ F j}
  let T := A (fun _ => True)
  (∃ (B : ℕ → Finset ℕ) (p : ℕ → ℕ), (∀ i, (B i).card ≤ W (encRuleSet rs)) ∧
    (∀ i j, i < j → p j < j ∧ B i ∩ B j ⊆ B (p j)) ∧ (∀ a ∈ D, ∃ t, ∀ x ∈ atomVars a, 2*x ∈ B t) ∧
    (∀ i, ∃ t, 2*i+1 ∈ B t ∧ ∀ a ∈ F i, ∀ x ∈ atomVars a, 2*x ∈ B t) ∧
    ∀ i j, E i j → ∃ t, 2*i+1 ∈ B t ∧ 2*j+1 ∈ B t) ∧
  (∀ i, ¬ TransGen E i i) ∧ (∀ i, Set.Finite {j | TransGen E j i}) ∧
  (∀ i, let U := A (fun j => ¬ ReflTransGen E i j); ∃ r ∈ rs.rules, ∃ h,
    (∀ a ∈ r.body, applyAtom h a ∈ A (fun j => TransGen E j i)) ∧ ¬ TriggerSatisfied U r h ∧
    F i = applyAtom h '' {b | b ∈ r.head} ∧ Set.InjOn h {x | x ∉ bodyVars r} ∧
    ∀ b ∈ r.head, ∀ x ∈ atomVars b, x ∉ bodyVars r → ∀ a ∈ U, h x ∉ atomVars a) ∧
  ∀ r ∈ rs.rules, ∀ h, (∀ a ∈ r.body, applyAtom h a ∈ T) → TriggerSatisfied T r h

-- Step H2: Computable emptiness decision for nondeterministic parity tree automata.
def H2 : Prop :=
  ∃ emp : (ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ)) → Bool, Computable emp ∧
    ∀ A : ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ),
      let path := fun (dir : ℕ → Bool) (n : ℕ) => List.ofFn (fun i : Fin n => dir i.val)
      let good := fun p : ℕ → ℕ =>
        ∃ c, Even c ∧ (∀ N, ∃ n ≥ N, p n = c) ∧ (∃ N, ∀ n ≥ N, c ≤ p n)
      emp A = true ↔
      ∃ (τ : List Bool → ℕ) (ρ : List Bool → ℕ),
        (∀ w, τ w < 2 ^ A.1) ∧
        ρ [] ∈ A.2.2.1 ∧ (∀ w, ρ w < A.2.1) ∧
        (∀ w, (ρ w, τ w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ A.2.2.2.2) ∧
        ∀ dir : ℕ → Bool, good (fun n => A.2.2.2.1.getD (ρ (path dir n)) 0)

-- Step H3: Computable complementation for nondeterministic parity tree automata.
def H3 : Prop :=
  ∃ comp : (ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ)) →
      (ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ)),
    Computable comp ∧
    ∀ A : ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ),
      let path := fun (dir : ℕ → Bool) (n : ℕ) => List.ofFn (fun i : Fin n => dir i.val)
      let good := fun p : ℕ → ℕ =>
        ∃ c, Even c ∧ (∀ N, ∃ n ≥ N, p n = c) ∧ (∃ N, ∀ n ≥ N, c ≤ p n)
      let acc := fun (M : ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ)) (τ : List Bool → ℕ) =>
        ∃ ρ : List Bool → ℕ,
          ρ [] ∈ M.2.2.1 ∧ (∀ w, ρ w < M.2.1) ∧
          (∀ w, (ρ w, τ w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ M.2.2.2.2) ∧
          ∀ dir : ℕ → Bool, good (fun n => M.2.2.2.1.getD (ρ (path dir n)) 0)
      (comp A).1 = A.1 ∧
      ∀ τ : List Bool → ℕ, (∀ w, τ w < 2 ^ A.1) →
        (acc (comp A) τ ↔ ¬ acc A τ)

lemma primrec_pow2 : Primrec (fun n : ℕ => 2 ^ n) := by
  have h : (fun n : ℕ => 2 ^ n) = fun n => Nat.rec (motive := fun _ => ℕ) 1 (fun _ v => 2 * v) n := by
    funext n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ih]
  rw [h]
  exact Primrec.nat_rec' Primrec.id (Primrec.const 1)
    (Primrec.to₂ (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)))

lemma primrec_testBit : Primrec₂ (fun a i : ℕ => a.testBit i) := by
  have hbodd : ∀ n : ℕ, (n % 2 != 0) = n.bodd := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [Nat.bodd_succ]
      cases hm : m.bodd <;> simp [hm] at ih ⊢ <;> omega
  have h : (fun p : ℕ × ℕ => p.1.testBit p.2) = fun p => Nat.bodd (p.1 / 2 ^ p.2) := by
    funext ⟨a, i⟩
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, hbodd]
  exact Primrec.to₂ (Primrec.of_eq
    (Primrec.nat_bodd.comp (Primrec.nat_div.comp Primrec.fst (primrec_pow2.comp Primrec.snd)))
    (fun p => (congrFun h p).symm))

lemma primrec_list_range : Primrec List.range := by
  have h : List.range = fun n => (Nat.rec (motive := fun _ => List ℕ) [] (fun m acc => m :: acc) n).reverse := by
    funext n
    induction n with
    | zero => simp
    | succ n ih => simp only [List.range_succ, ih, List.reverse_cons]
  rw [h]
  exact Primrec.list_reverse.comp
    (Primrec.nat_rec' Primrec.id (Primrec.const ([] : List ℕ))
      (Primrec.to₂ (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))

lemma primrec_list_filter {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).filter (p a)) := by
  have h : (fun a => (f a).filter (p a)) =
      fun a => List.rec (motive := fun _ => List β) [] (fun x _ acc => bif p a x then x :: acc else acc) (f a) := by
    funext a
    induction f a with
    | nil => rfl
    | cons x xs ih => simp [List.filter_cons, ih]
  rw [h]
  exact Primrec.list_rec hf (Primrec.const [])
    (Primrec.to₂ (Primrec.cond
      (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

lemma primrec_list_map {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → β → γ} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (f a).map (g a)) := by
  have h : (fun a => (f a).map (g a)) =
      fun a => List.rec (motive := fun _ => List γ) [] (fun x _ acc => g a x :: acc) (f a) := by
    funext a
    induction f a with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [h]
  exact Primrec.list_rec hf (Primrec.const [])
    (Primrec.to₂ (Primrec.list_cons.comp
      (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

lemma primrec_getD0 : Primrec₂ (fun l : List ℕ => fun q : ℕ => l.getD q 0) := by
  change Primrec (fun p : List ℕ × ℕ => p.1.getD p.2 0)
  refine Primrec.of_eq
    (Primrec.option_casesOn Primrec.list_getElem? (Primrec.const 0) (Primrec.to₂ Primrec.snd)) ?_
  rintro ⟨l, q⟩
  dsimp only
  rw [List.getD_eq_getElem?_getD]
  cases l[q]? <;> rfl

lemma computable_list_casesOn {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {h : α → β × List β → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable (fun a => match f a with | [] => g a | x :: xs => h a (x, xs)) := by
  let split : List β → Option (β × List β) := fun l => match l with | [] => none | x :: xs => some (x, xs)
  have hsplit : Primrec split :=
    Primrec.of_eq
      (Primrec.list_rec Primrec.id (Primrec.const none)
        (Primrec.to₂ (Primrec.option_some.comp ((Primrec.fst.comp Primrec.snd).pair
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))))
      (fun l => by cases l <;> rfl)
  have heq : (fun a => match f a with | [] => g a | x :: xs => h a (x, xs)) =
      fun a => Option.casesOn (split (f a)) (g a) (fun p => h a p) := by
    funext a; cases f a <;> rfl
  rw [heq]
  exact Computable.option_casesOn (hsplit.to_comp.comp hf) hg hh

lemma computable_list_casesOn_id {β σ : Type} [Primcodable β] [Primcodable σ]
    {g : List β → σ} {h : List β → β × List β → σ}
    (hg : Computable g) (hh : Computable₂ h) :
    Computable (fun l : List β => match l with | [] => g l | x :: xs => h l (x, xs)) :=
  Computable.of_eq (computable_list_casesOn Computable.id hg hh) (fun l => by cases l <;> rfl)

lemma list_foldl_eq_nat_rec {α β : Type} (f : β → α → β) (init : β) (l : List α) :
    l.foldl f init =
      Nat.rec (motive := fun _ => β) init
        (fun idx acc => match l[idx]? with | none => acc | some x => f acc x) l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    have hpref : ∀ n ≤ xs.length,
        Nat.rec (motive := fun _ => β) init
          (fun idx acc => match (xs ++ [x])[idx]? with | none => acc | some y => f acc y) n =
        Nat.rec (motive := fun _ => β) init
          (fun idx acc => match xs[idx]? with | none => acc | some y => f acc y) n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ m ihm =>
        have hm : m < xs.length := Nat.lt_of_succ_le hn
        simp only [ihm (Nat.le_of_lt hm), List.getElem?_append_left hm]
    simp only [hpref xs.length le_rfl, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_cons_zero, ← ih]

lemma computable_foldl {α β : Type} [Primcodable α] [Primcodable β]
    {f : β → α → β} (hf : Computable₂ f) (init : β) :
    Computable (fun l : List α => l.foldl f init) := by
  have heq : (fun l : List α => l.foldl f init) =
      fun l => Nat.rec (motive := fun _ => β) init
        (fun idx acc => match l[idx]? with | none => acc | some x => f acc x) l.length :=
    funext fun l => list_foldl_eq_nat_rec f init l
  rw [heq]
  have hstep : Computable₂ (fun (l : List α) (p : ℕ × β) =>
      match l[p.1]? with | none => p.2 | some x => f p.2 x) := by
    change Computable (fun q : List α × ℕ × β =>
      match q.1[q.2.1]? with | none => q.2.2 | some x => f q.2.2 x)
    refine Computable.of_eq
      (Computable.option_casesOn
        (Primrec.list_getElem?.to_comp.comp Computable.fst (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd)
        (Computable.to₂ (hf.comp ((Computable.snd.comp Computable.snd).comp Computable.fst) Computable.snd))) ?_
    rintro ⟨l, idx, acc⟩; dsimp only; cases l[idx]? <;> rfl
  refine Computable.of_eq (Computable.nat_rec (Primrec.list_length.to_comp) (Computable.const init) hstep) ?_
  intro l
  rfl

set_option maxHeartbeats 800000 in
lemma exists_s2s_decider : H2 → H3 →
    ∃ dec : List (ℕ × ℕ × ℕ × ℕ) → Bool, Computable dec ∧
      ∀ prog : List (ℕ × ℕ × ℕ × ℕ),
        let z : ℕ × ((List Bool → ℕ) → Prop) := (0, fun _ => False)
        let step := fun (s : List (ℕ × ((List Bool → ℕ) → Prop))) (o : ℕ × ℕ × ℕ × ℕ) => match o with
          | (0,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t w).testBit j = true) :: s
          | (1,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t (w++[false])).testBit j = true) :: s
          | (2,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t (w++[true])).testBit j = true) :: s
          | (3,_,_,_) => match s with | (m,Q)::(k,P)::r => if k=m then (k, fun t => P t ∨ Q t)::r else z::r | _ => z::s
          | (4,_,_,_) => match s with | (k,P)::r => (k, fun t => ¬ P t)::r | [] => [z]
          | (5,_,_,_) => match s with | (k+1,P)::r => (k, fun t => ∃ X : List Bool → Bool, P (fun w => 2*t w + (X w).toNat))::r | _ => z::s
          | _ => z::s
        dec prog = true ↔
          match prog.foldl step [] with | (0,P)::_ => P (fun _ => 0) | _ => False := by
  intro h2 h3
  obtain ⟨emp, cemp, hemp⟩ := h2
  obtain ⟨comp, ccomp, hcomp⟩ := h3
  let PTAT := ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ)
  let path : (ℕ → Bool) → ℕ → List Bool := fun dir n => List.ofFn (fun i : Fin n => dir i.val)
  let good : (ℕ → ℕ) → Prop := fun p =>
    ∃ c, Even c ∧ (∀ N, ∃ n ≥ N, p n = c) ∧ (∃ N, ∀ n ≥ N, c ≤ p n)
  let acc : PTAT → (List Bool → ℕ) → Prop := fun M τ =>
    ∃ ρ : List Bool → ℕ,
      ρ [] ∈ M.2.2.1 ∧ (∀ w, ρ w < M.2.1) ∧
      (∀ w, (ρ w, τ w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ M.2.2.2.2) ∧
      ∀ dir : ℕ → Bool, good (fun n => M.2.2.2.1.getD (ρ (path dir n)) 0)
  let emptyA : ℕ → PTAT := fun k => (k, 0, [], [], [])
  let subA : ℕ → ℕ → ℕ → PTAT := fun k i j =>
    (k, 1, [0], [0],
      ((List.range (2 ^ k)).filter (fun a => !a.testBit i || a.testBit j)).map (fun a => (0, a, 0, 0)))
  let succ0A : ℕ → ℕ → ℕ → PTAT := fun k i j =>
    (k, 2, [0], [0, 0],
      (List.range (2 ^ k)).map (fun a => (0, a, if a.testBit i then 1 else 0, 0)) ++
      ((List.range (2 ^ k)).filter (fun a => a.testBit j)).map
        (fun a => (1, a, if a.testBit i then 1 else 0, 0)))
  let succ1A : ℕ → ℕ → ℕ → PTAT := fun k i j =>
    (k, 2, [0], [0, 0],
      (List.range (2 ^ k)).map (fun a => (0, a, 0, if a.testBit i then 1 else 0)) ++
      ((List.range (2 ^ k)).filter (fun a => a.testBit j)).map
        (fun a => (1, a, 0, if a.testBit i then 1 else 0)))
  let unionA : PTAT → PTAT → PTAT := fun A₁ A₂ =>
    (A₁.1, A₁.2.1 + A₂.2.1,
      A₁.2.2.1.filter (fun q => decide (q < A₁.2.1)) ++
        (A₂.2.2.1.filter (fun q => decide (q < A₂.2.1))).map (· + A₁.2.1),
      (List.range A₁.2.1).map (fun q => A₁.2.2.2.1.getD q 0) ++
        (List.range A₂.2.1).map (fun q => A₂.2.2.2.1.getD q 0),
      A₁.2.2.2.2.filter (fun t => decide (t.1 < A₁.2.1 ∧ t.2.2.1 < A₁.2.1 ∧ t.2.2.2 < A₁.2.1)) ++
        (A₂.2.2.2.2.filter (fun t => decide (t.1 < A₂.2.1 ∧ t.2.2.1 < A₂.2.1 ∧ t.2.2.2 < A₂.2.1))).map
          (fun t => (t.1 + A₁.2.1, t.2.1, t.2.2.1 + A₁.2.1, t.2.2.2 + A₁.2.1)))
  let projA : PTAT → PTAT := fun A =>
    (A.1 - 1, A.2.1, A.2.2.1, A.2.2.2.1,
      (A.2.2.2.2.filter (fun t => decide (t.2.1 < 2 ^ A.1))).map
        (fun t => (t.1, t.2.1 / 2, t.2.2.1, t.2.2.2)))
  let ptaStep : List PTAT → ℕ × ℕ × ℕ × ℕ → List PTAT := fun st op =>
    match op with
    | (0, k, i, j) => subA k i j :: st
    | (1, k, i, j) => succ0A k i j :: st
    | (2, k, i, j) => succ1A k i j :: st
    | (3, _, _, _) =>
      match st with
      | A₂ :: A₁ :: r => if A₁.1 = A₂.1 then unionA A₁ A₂ :: r else emptyA 0 :: r
      | _ => emptyA 0 :: st
    | (4, _, _, _) =>
      match st with
      | A :: r => comp A :: r
      | [] => [emptyA 0]
    | (5, _, _, _) =>
      match st with
      | A :: r => match A.1 with | _ + 1 => projA A :: r | 0 => emptyA 0 :: st
      | [] => [emptyA 0]
    | _ => emptyA 0 :: st
  let evalProg : List (ℕ × ℕ × ℕ × ℕ) → Bool := fun prog =>
    match prog.foldl ptaStep [] with
    | A :: _ => if A.1 = 0 then emp A else false
    | [] => false
  have hgood0 : good (fun _ => 0) :=
    ⟨0, ⟨0, rfl⟩, fun N => ⟨N, le_rfl, rfl⟩, ⟨0, fun _ _ => le_rfl⟩⟩
  have hempty : ∀ k τ, ¬ acc (emptyA k) τ := by
    rintro k τ ⟨ρ, _, hlt, _, _⟩; exact Nat.not_lt_zero _ (hlt [])
  have hsub : ∀ k i j τ, (∀ w, τ w < 2 ^ k) →
      (acc (subA k i j) τ ↔ ∀ w, (τ w).testBit i = true → (τ w).testBit j = true) := by
    intro k i j τ hb
    constructor
    · rintro ⟨ρ, _, hlt, htr, _⟩ w hi
      have h0 : ∀ u, ρ u = 0 := fun u => Nat.lt_one_iff.mp (hlt u)
      have hm := htr w
      simp only [subA, h0, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq,
        true_and, and_true] at hm
      obtain ⟨a, ⟨_, hcond⟩, rfl⟩ := hm
      simp [hi] at hcond; exact hcond
    · intro h
      refine ⟨fun _ => 0, by simp [subA], fun _ => Nat.zero_lt_one, fun w => ?_, fun _ => ?_⟩
      · simp only [subA, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq,
          true_and, and_true]
        refine ⟨τ w, ⟨hb w, ?_⟩, rfl⟩
        cases hi : (τ w).testBit i
        · simp
        · simp [h w hi]
      · simpa [subA] using hgood0
  have hsucc0 : ∀ k i j τ, (∀ w, τ w < 2 ^ k) →
      (acc (succ0A k i j) τ ↔ ∀ w, (τ w).testBit i = true → (τ (w ++ [false])).testBit j = true) := by
    intro k i j τ hb
    constructor
    · rintro ⟨ρ, _, _, htr, _⟩ w hi
      have hm1 := htr w
      simp only [succ0A, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
        Prod.mk.injEq] at hm1
      have hleft : ρ (w ++ [false]) = 1 := by
        rcases hm1 with ⟨a, _, _, rfl, hL, _⟩ | ⟨a, _, _, rfl, hL, _⟩ <;> simpa [hi] using hL.symm
      have hm2 := htr (w ++ [false])
      rw [hleft] at hm2
      simp only [succ0A, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
        Prod.mk.injEq] at hm2
      rcases hm2 with ⟨_, _, h01, _, _, _⟩ | ⟨a, ⟨_, hj⟩, _, rfl, _, _⟩
      · exact absurd h01 (by decide)
      · exact hj
    · intro h
      let ρ : List Bool → ℕ := fun w =>
        match w.reverse with | false :: u => if (τ u.reverse).testBit i then 1 else 0 | _ => 0
      refine ⟨ρ, by simp [succ0A, ρ], fun w => ?_, fun w => ?_, fun dir => ?_⟩
      · dsimp [ρ]; cases w.reverse with | nil => simp [succ0A] | cons b u =>
        cases b with | true => simp [succ0A] | false => dsimp only; split_ifs <;> simp [succ0A]
      · have hL : ρ (w ++ [false]) = if (τ w).testBit i = true then 1 else 0 := by simp [ρ]
        have hR : ρ (w ++ [true]) = 0 := by simp [ρ]
        rw [hL, hR]
        simp only [succ0A, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
          Prod.mk.injEq]
        cases hrev : w.reverse with
        | nil => left; exact ⟨τ w, hb w, by simp [ρ, hrev]⟩
        | cons b u =>
          cases b with
          | true => left; exact ⟨τ w, hb w, by simp [ρ, hrev]⟩
          | false =>
            have hw : w = u.reverse ++ [false] := by have := congrArg List.reverse hrev; simpa using this
            cases hti : (τ u.reverse).testBit i with
            | false => left; exact ⟨τ w, hb w, by simp [ρ, hrev, hti]⟩
            | true =>
              right; refine ⟨τ w, ⟨hb w, ?_⟩, by simp [ρ, hrev, hti]⟩
              rw [hw]; exact h u.reverse hti
      · have hp : (fun n => (succ0A k i j).2.2.2.1.getD (ρ (path dir n)) 0) = fun _ => 0 := by
          funext n; dsimp [succ0A]; cases ρ (path dir n) with | zero => rfl | succ m =>
          cases m with | zero => rfl | succ _ => rfl
        rw [hp]; exact hgood0
  have hsucc1 : ∀ k i j τ, (∀ w, τ w < 2 ^ k) →
      (acc (succ1A k i j) τ ↔ ∀ w, (τ w).testBit i = true → (τ (w ++ [true])).testBit j = true) := by
    intro k i j τ hb
    constructor
    · rintro ⟨ρ, _, _, htr, _⟩ w hi
      have hm1 := htr w
      simp only [succ1A, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
        Prod.mk.injEq] at hm1
      have hright : ρ (w ++ [true]) = 1 := by
        rcases hm1 with ⟨a, _, _, rfl, _, hR⟩ | ⟨a, _, _, rfl, _, hR⟩ <;> simpa [hi] using hR.symm
      have hm2 := htr (w ++ [true])
      rw [hright] at hm2
      simp only [succ1A, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
        Prod.mk.injEq] at hm2
      rcases hm2 with ⟨_, _, h01, _, _, _⟩ | ⟨a, ⟨_, hj⟩, _, rfl, _, _⟩
      · exact absurd h01 (by decide)
      · exact hj
    · intro h
      let ρ : List Bool → ℕ := fun w =>
        match w.reverse with | true :: u => if (τ u.reverse).testBit i then 1 else 0 | _ => 0
      refine ⟨ρ, by simp [succ1A, ρ], fun w => ?_, fun w => ?_, fun dir => ?_⟩
      · dsimp [ρ]; cases w.reverse with | nil => simp [succ1A] | cons b u =>
        cases b with | false => simp [succ1A] | true => dsimp only; split_ifs <;> simp [succ1A]
      · have hL : ρ (w ++ [false]) = 0 := by simp [ρ]
        have hR : ρ (w ++ [true]) = if (τ w).testBit i = true then 1 else 0 := by simp [ρ]
        rw [hL, hR]
        simp only [succ1A, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
          Prod.mk.injEq]
        cases hrev : w.reverse with
        | nil => left; exact ⟨τ w, hb w, by simp [ρ, hrev]⟩
        | cons b u =>
          cases b with
          | false => left; exact ⟨τ w, hb w, by simp [ρ, hrev]⟩
          | true =>
            have hw : w = u.reverse ++ [true] := by have := congrArg List.reverse hrev; simpa using this
            cases hti : (τ u.reverse).testBit i with
            | false => left; exact ⟨τ w, hb w, by simp [ρ, hrev, hti]⟩
            | true =>
              right; refine ⟨τ w, ⟨hb w, ?_⟩, by simp [ρ, hrev, hti]⟩
              rw [hw]; exact h u.reverse hti
      · have hp : (fun n => (succ1A k i j).2.2.2.1.getD (ρ (path dir n)) 0) = fun _ => 0 := by
          funext n; dsimp [succ1A]; cases ρ (path dir n) with | zero => rfl | succ m =>
          cases m with | zero => rfl | succ _ => rfl
        rw [hp]; exact hgood0
  have hunion_pL : ∀ (A₁ A₂ : PTAT) {q}, q < A₁.2.1 →
      (unionA A₁ A₂).2.2.2.1.getD q 0 = A₁.2.2.2.1.getD q 0 := by
    intro A₁ A₂ q hq
    simp only [unionA, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp [hq])]; simp [hq]
  have hunion_pR : ∀ (A₁ A₂ : PTAT) {q}, q < A₂.2.1 →
      (unionA A₁ A₂).2.2.2.1.getD (q + A₁.2.1) 0 = A₂.2.2.2.1.getD q 0 := by
    intro A₁ A₂ q hq
    simp only [unionA, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp)]; simp [hq]
  have hunion : ∀ (A₁ A₂ : PTAT) τ, acc (unionA A₁ A₂) τ ↔ acc A₁ τ ∨ acc A₂ τ := by
    intro A₁ A₂ τ
    constructor
    · rintro ⟨ρ, hinit, hlt, htr, hpar⟩
      simp only [unionA, List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq] at hinit
      rcases hinit with ⟨hi1, hlt0⟩ | ⟨q₀, ⟨hi2, _⟩, hq0⟩
      · have hltw : ∀ w, ρ w < A₁.2.1 := by
          intro w; induction w using List.reverseRecOn with
          | nil => exact hlt0
          | append_singleton u b ih =>
            have hm := htr u
            simp only [unionA, List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq] at hm
            rcases hm with ⟨_, _, hL, hR⟩ | ⟨t, _, heq⟩
            · cases b <;> assumption
            · have : t.1 + A₁.2.1 = ρ u := congrArg Prod.fst heq; omega
        left; refine ⟨ρ, hi1, hltw, fun w => ?_, fun dir => ?_⟩
        · have hm := htr w
          simp only [unionA, List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq] at hm
          rcases hm with ⟨hm1, _⟩ | ⟨t, _, heq⟩
          · exact hm1
          · have h1 := hltw w; have : t.1 + A₁.2.1 = ρ w := congrArg Prod.fst heq; omega
        · have hpeq : (fun n => A₁.2.2.2.1.getD (ρ (path dir n)) 0) =
              (fun n => (unionA A₁ A₂).2.2.2.1.getD (ρ (path dir n)) 0) :=
            funext fun n => (hunion_pL A₁ A₂ (hltw _)).symm
          rw [hpeq]; exact hpar dir
      · have hgew : ∀ w, A₁.2.1 ≤ ρ w := by
          intro w; induction w using List.reverseRecOn with
          | nil => omega
          | append_singleton u b ih =>
            have hm := htr u
            simp only [unionA, List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq] at hm
            rcases hm with ⟨_, h1, _, _⟩ | ⟨t, _, heq⟩
            · omega
            · cases b
              · have : t.2.2.1 + A₁.2.1 = ρ (u ++ [false]) := congrArg (fun x => x.2.2.1) heq; omega
              · have : t.2.2.2 + A₁.2.1 = ρ (u ++ [true]) := congrArg (fun x => x.2.2.2) heq; omega
        have hstep : ∀ w, ρ w - A₁.2.1 < A₂.2.1 ∧
            (ρ w - A₁.2.1, τ w, ρ (w ++ [false]) - A₁.2.1, ρ (w ++ [true]) - A₁.2.1) ∈ A₂.2.2.2.2 := by
          intro w
          have hm := htr w
          simp only [unionA, List.mem_append, List.mem_filter, List.mem_map, decide_eq_true_eq] at hm
          rcases hm with ⟨_, h1, _, _⟩ | ⟨t, ⟨ht, ht1, htL, htR⟩, heq⟩
          · have := hgew w; omega
          · have h1 : t.1 + A₁.2.1 = ρ w := congrArg Prod.fst heq
            have h2 : t.2.1 = τ w := congrArg (fun x => x.2.1) heq
            have hL : t.2.2.1 + A₁.2.1 = ρ (w ++ [false]) := congrArg (fun x => x.2.2.1) heq
            have hR : t.2.2.2 + A₁.2.1 = ρ (w ++ [true]) := congrArg (fun x => x.2.2.2) heq
            refine ⟨by omega, ?_⟩
            have : (ρ w - A₁.2.1, τ w, ρ (w ++ [false]) - A₁.2.1, ρ (w ++ [true]) - A₁.2.1) = t := by
              rcases t with ⟨a, b, c, d⟩; dsimp at h1 h2 hL hR
              simp only [Prod.mk.injEq]
              exact ⟨by omega, by omega, by omega, by omega⟩
            rw [this]; exact ht
        right; refine ⟨fun w => ρ w - A₁.2.1, ?_, fun w => (hstep w).1, fun w => (hstep w).2, fun dir => ?_⟩
        · dsimp only
          have : ρ [] - A₁.2.1 = q₀ := by omega
          rw [this]; exact hi2
        · have hpeq : (fun n => A₂.2.2.2.1.getD (ρ (path dir n) - A₁.2.1) 0) =
              (fun n => (unionA A₁ A₂).2.2.2.1.getD (ρ (path dir n)) 0) := by
            funext n
            have := hunion_pR A₁ A₂ (hstep (path dir n)).1
            rw [Nat.sub_add_cancel (hgew (path dir n))] at this
            exact this.symm
          rw [hpeq]; exact hpar dir
    · rintro (⟨ρ, hinit, hlt, htr, hpar⟩ | ⟨ρ, hinit, hlt, htr, hpar⟩)
      · refine ⟨ρ, ?_, fun w => Nat.lt_add_right _ (hlt w), fun w => ?_, fun dir => ?_⟩
        · simp only [unionA, List.mem_append, List.mem_filter, decide_eq_true_eq]
          left; exact ⟨hinit, hlt []⟩
        · simp only [unionA, List.mem_append, List.mem_filter, decide_eq_true_eq]
          left; exact ⟨htr w, hlt w, hlt _, hlt _⟩
        · have hpeq : (fun n => (unionA A₁ A₂).2.2.2.1.getD (ρ (path dir n)) 0) =
              (fun n => A₁.2.2.2.1.getD (ρ (path dir n)) 0) :=
            funext fun n => hunion_pL A₁ A₂ (hlt _)
          rw [hpeq]; exact hpar dir
      · refine ⟨fun w => ρ w + A₁.2.1, ?_, fun w => by dsimp only [unionA]; have := hlt w; omega, fun w => ?_, fun dir => ?_⟩
        · simp only [unionA, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
          right; exact ⟨ρ [], ⟨hinit, hlt []⟩, rfl⟩
        · simp only [unionA, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
          right; exact ⟨(ρ w, τ w, ρ (w ++ [false]), ρ (w ++ [true])), ⟨htr w, hlt w, hlt _, hlt _⟩, rfl⟩
        · have hpeq : (fun n => (unionA A₁ A₂).2.2.2.1.getD (ρ (path dir n) + A₁.2.1) 0) =
              (fun n => A₂.2.2.2.1.getD (ρ (path dir n)) 0) :=
            funext fun n => hunion_pR A₁ A₂ (hlt _)
          rw [hpeq]; exact hpar dir
  have hproj : ∀ (A : PTAT) k, A.1 = k + 1 → ∀ τ, (∀ w, τ w < 2 ^ k) →
      (acc (projA A) τ ↔ ∃ X : List Bool → Bool, acc A (fun w => 2 * τ w + (X w).toNat)) := by
    intro A k ha τ hb
    constructor
    · rintro ⟨ρ, hinit, hlt, htr, hpar⟩
      have hex : ∀ w, ∃ b : Bool,
          (ρ w, 2 * τ w + b.toNat, ρ (w ++ [false]), ρ (w ++ [true])) ∈ A.2.2.2.2 := by
        intro w
        have hm := htr w
        simp only [projA, List.mem_map, List.mem_filter, decide_eq_true_eq] at hm
        obtain ⟨⟨q, a, qL, qR⟩, ⟨ht, _⟩, heq⟩ := hm
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, hdiv, rfl, rfl⟩ := heq
        refine ⟨decide (a % 2 = 1), ?_⟩
        have haeq : 2 * (a / 2) + (decide (a % 2 = 1)).toNat = a := by
          by_cases hmod : a % 2 = 1 <;> simp [hmod] <;> omega
        rw [← hdiv, haeq]; exact ht
      choose X hX using hex
      exact ⟨X, ρ, hinit, hlt, hX, hpar⟩
    · rintro ⟨X, ρ, hinit, hlt, htr, hpar⟩
      refine ⟨ρ, hinit, hlt, fun w => ?_, hpar⟩
      simp only [projA, List.mem_map, List.mem_filter, decide_eq_true_eq]
      refine ⟨(ρ w, 2 * τ w + (X w).toNat, ρ (w ++ [false]), ρ (w ++ [true])), ⟨htr w, ?_⟩, ?_⟩
      · rw [ha, pow_succ]; have := hb w; cases X w <;> simp <;> omega
      · simp only [Prod.mk.injEq, true_and, and_true]; cases X w <;> simp <;> omega
  let z : ℕ × ((List Bool → ℕ) → Prop) := (0, fun _ => False)
  let semStep : List (ℕ × ((List Bool → ℕ) → Prop)) → ℕ × ℕ × ℕ × ℕ →
      List (ℕ × ((List Bool → ℕ) → Prop)) := fun s o => match o with
    | (0,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t w).testBit j = true) :: s
    | (1,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t (w++[false])).testBit j = true) :: s
    | (2,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t (w++[true])).testBit j = true) :: s
    | (3,_,_,_) => match s with | (m,Q)::(k,P)::r => if k=m then (k, fun t => P t ∨ Q t)::r else z::r | _ => z::s
    | (4,_,_,_) => match s with | (k,P)::r => (k, fun t => ¬ P t)::r | [] => [z]
    | (5,_,_,_) => match s with | (k+1,P)::r => (k, fun t => ∃ X : List Bool → Bool, P (fun w => 2*t w + (X w).toNat))::r | _ => z::s
    | _ => z::s
  let StackRel : List PTAT → List (ℕ × ((List Bool → ℕ) → Prop)) → Prop := fun stA stP =>
    stA.length = stP.length ∧
    ∀ i (hA : i < stA.length) (hP : i < stP.length),
      (stA[i]'hA).1 = (stP[i]'hP).1 ∧
      ∀ τ, (∀ w, τ w < 2 ^ (stA[i]'hA).1) → (acc (stA[i]'hA) τ ↔ (stP[i]'hP).2 τ)
  have hcons : ∀ {A : PTAT} {k P stA stP}, A.1 = k →
      (∀ τ, (∀ w, τ w < 2 ^ k) → (acc A τ ↔ P τ)) → StackRel stA stP →
      StackRel (A :: stA) ((k, P) :: stP) := by
    intro A k P stA stP h1 h2 hr
    refine ⟨by simp [hr.1], fun i hA hP => ?_⟩
    cases i with
    | zero => exact ⟨h1, fun τ hb => h2 τ (h1 ▸ hb)⟩
    | succ m => exact hr.2 m (Nat.lt_of_succ_lt_succ hA) (Nat.lt_of_succ_lt_succ hP)
  have hstep_rel : ∀ {stA stP}, StackRel stA stP → ∀ op, StackRel (ptaStep stA op) (semStep stP op) := by
    intro stA stP hr ⟨tag, k, i, j⟩
    match tag with
    | 0 => exact hcons rfl (hsub k i j) hr
    | 1 => exact hcons rfl (hsucc0 k i j) hr
    | 2 => exact hcons rfl (hsucc1 k i j) hr
    | 3 =>
      cases stA with
      | nil => cases stP with
        | nil => exact hcons rfl (fun τ _ => by simp [hempty]) hr
        | cons _ _ => exact absurd hr.1 (by simp)
      | cons A₂ rA => cases stP with
        | nil => exact absurd hr.1 (by simp)
        | cons p₂ rP => cases rA with
          | nil => cases rP with
            | nil => exact hcons rfl (fun τ _ => by simp [hempty]) hr
            | cons _ _ => exact absurd hr.1 (by simp)
          | cons A₁ rA' => cases rP with
            | nil => exact absurd hr.1 (by simp)
            | cons p₁ rP' =>
              have hrel2 := hr.2 0 (by simp) (by simp)
              have hrel1 := hr.2 1 (by simp) (by simp)
              have hrest : StackRel rA' rP' :=
                ⟨by have := hr.1; simp at this; omega,
                 fun m h1 h2 => hr.2 (m + 2) (by simp; omega) (by simp; omega)⟩
              dsimp [ptaStep, semStep, z]
              dsimp at hrel1 hrel2
              rw [hrel1.1, hrel2.1]
              split_ifs with heq
              · refine hcons (by simp [unionA, hrel1.1]) (fun τ hb => ?_) hrest
                rw [hunion, hrel1.2 τ (by rw [hrel1.1]; exact hb),
                  hrel2.2 τ (by rw [hrel2.1, ← heq]; exact hb)]
              · exact hcons rfl (fun τ _ => by simp [hempty]) hrest
    | 4 =>
      cases stA with
      | nil => cases stP with
        | nil => exact hcons rfl (fun τ _ => by simp [hempty]) hr
        | cons _ _ => exact absurd hr.1 (by simp)
      | cons A rA => cases stP with
        | nil => exact absurd hr.1 (by simp)
        | cons p rP =>
          have hrel0 := hr.2 0 (by simp) (by simp)
          have hrest : StackRel rA rP :=
            ⟨by have := hr.1; simp at this; omega,
             fun m h1 h2 => hr.2 (m + 1) (by simp; omega) (by simp; omega)⟩
          dsimp [ptaStep, semStep]; dsimp at hrel0
          have hcompA := hcomp A
          dsimp only at hcompA
          refine hcons (hcompA.1.trans hrel0.1) (fun τ hb => ?_) hrest
          exact (hcompA.2 τ (by rw [hrel0.1]; exact hb)).trans
            (not_congr (hrel0.2 τ (by rw [hrel0.1]; exact hb)))
    | 5 =>
      cases stA with
      | nil => cases stP with
        | nil => exact hcons rfl (fun τ _ => by simp [hempty]) hr
        | cons _ _ => exact absurd hr.1 (by simp)
      | cons A rA => cases stP with
        | nil => exact absurd hr.1 (by simp)
        | cons p rP =>
          have hrel0 := hr.2 0 (by simp) (by simp)
          have hrest : StackRel rA rP :=
            ⟨by have := hr.1; simp at this; omega,
             fun m h1 h2 => hr.2 (m + 1) (by simp; omega) (by simp; omega)⟩
          dsimp [ptaStep, semStep, z]; dsimp at hrel0
          rcases p with ⟨kp, P⟩; dsimp at hrel0
          cases kp with
          | zero => rw [hrel0.1]; exact hcons rfl (fun τ _ => by simp [hempty]) hr
          | succ k' =>
            have hAk : A.1 = k' + 1 := hrel0.1
            rw [hAk]
            refine hcons (by simp [projA, hAk]) (fun τ hb => ?_) hrest
            rw [hproj A k' hAk τ hb]
            constructor
            · rintro ⟨X, hacc⟩
              refine ⟨X, (hrel0.2 _ ?_).mp hacc⟩
              intro w; rw [hAk, pow_succ]; have := hb w; cases X w <;> simp <;> omega
            · rintro ⟨X, hP⟩
              refine ⟨X, (hrel0.2 _ ?_).mpr hP⟩
              intro w; rw [hAk, pow_succ]; have := hb w; cases X w <;> simp <;> omega
    | _ + 6 => exact hcons rfl (fun τ _ => by simp [hempty]) hr
  clear hgood0 hempty hsub hsucc0 hsucc1 hunion_pL hunion_pR hunion hproj hcons
  have hfold_rel : ∀ prog : List (ℕ × ℕ × ℕ × ℕ),
      StackRel (prog.foldl ptaStep []) (prog.foldl semStep []) := by
    intro prog
    suffices ∀ stA stP, StackRel stA stP → StackRel (prog.foldl ptaStep stA) (prog.foldl semStep stP) by
      exact this [] [] ⟨rfl, fun _ h _ => (Nat.not_lt_zero _ h).elim⟩
    induction prog with
    | nil => intro _ _ hr; exact hr
    | cons op rest ih => intro stA stP hr; exact ih _ _ (hstep_rel hr op)
  clear hstep_rel
  have hpr_sub : Primrec (fun x : ℕ × ℕ × ℕ => subA x.1 x.2.1 x.2.2) := by
    refine Primrec.fst.pair ((Primrec.const 1).pair ((Primrec.const [0]).pair ((Primrec.const [0]).pair ?_)))
    refine primrec_list_map ?_
      (Primrec.to₂ ((Primrec.const 0).pair (Primrec.snd.pair ((Primrec.const 0).pair (Primrec.const 0)))))
    refine primrec_list_filter (primrec_list_range.comp (primrec_pow2.comp Primrec.fst)) ?_
    change Primrec (fun p : (ℕ × ℕ × ℕ) × ℕ => !p.2.testBit p.1.2.1 || p.2.testBit p.1.2.2)
    refine Primrec.of_eq
      (Primrec.cond
        (primrec_testBit.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (primrec_testBit.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.const true)) ?_
    rintro ⟨⟨_, i, j⟩, a⟩; cases a.testBit i <;> cases a.testBit j <;> rfl
  have hpr_succ0 : Primrec (fun x : ℕ × ℕ × ℕ => succ0A x.1 x.2.1 x.2.2) := by
    refine Primrec.fst.pair ((Primrec.const 2).pair ((Primrec.const [0]).pair ((Primrec.const [0, 0]).pair ?_)))
    refine Primrec.list_append.comp ?_ ?_
    · refine primrec_list_map (primrec_list_range.comp (primrec_pow2.comp Primrec.fst)) ?_
      change Primrec (fun p : (ℕ × ℕ × ℕ) × ℕ => (0, p.2, if p.2.testBit p.1.2.1 = true then 1 else 0, 0))
      refine Primrec.of_eq
        ((Primrec.const 0).pair (Primrec.snd.pair
          ((Primrec.cond
            (primrec_testBit.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.const 1) (Primrec.const 0)).pair (Primrec.const 0)))) ?_
      rintro ⟨⟨_, i, _⟩, a⟩; cases a.testBit i <;> rfl
    · refine primrec_list_map
        (primrec_list_filter (primrec_list_range.comp (primrec_pow2.comp Primrec.fst))
          (Primrec.to₂ (primrec_testBit.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))) ?_
      change Primrec (fun p : (ℕ × ℕ × ℕ) × ℕ => (1, p.2, if p.2.testBit p.1.2.1 = true then 1 else 0, 0))
      refine Primrec.of_eq
        ((Primrec.const 1).pair (Primrec.snd.pair
          ((Primrec.cond
            (primrec_testBit.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.const 1) (Primrec.const 0)).pair (Primrec.const 0)))) ?_
      rintro ⟨⟨_, i, _⟩, a⟩; cases a.testBit i <;> rfl
  have hpr_succ1 : Primrec (fun x : ℕ × ℕ × ℕ => succ1A x.1 x.2.1 x.2.2) := by
    refine Primrec.fst.pair ((Primrec.const 2).pair ((Primrec.const [0]).pair ((Primrec.const [0, 0]).pair ?_)))
    refine Primrec.list_append.comp ?_ ?_
    · refine primrec_list_map (primrec_list_range.comp (primrec_pow2.comp Primrec.fst)) ?_
      change Primrec (fun p : (ℕ × ℕ × ℕ) × ℕ => (0, p.2, 0, if p.2.testBit p.1.2.1 = true then 1 else 0))
      refine Primrec.of_eq
        ((Primrec.const 0).pair (Primrec.snd.pair
          ((Primrec.const 0).pair (Primrec.cond
            (primrec_testBit.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.const 1) (Primrec.const 0))))) ?_
      rintro ⟨⟨_, i, _⟩, a⟩; cases a.testBit i <;> rfl
    · refine primrec_list_map
        (primrec_list_filter (primrec_list_range.comp (primrec_pow2.comp Primrec.fst))
          (Primrec.to₂ (primrec_testBit.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))) ?_
      change Primrec (fun p : (ℕ × ℕ × ℕ) × ℕ => (1, p.2, 0, if p.2.testBit p.1.2.1 = true then 1 else 0))
      refine Primrec.of_eq
        ((Primrec.const 1).pair (Primrec.snd.pair
          ((Primrec.const 0).pair (Primrec.cond
            (primrec_testBit.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.const 1) (Primrec.const 0))))) ?_
      rintro ⟨⟨_, i, _⟩, a⟩; cases a.testBit i <;> rfl
  have hltb : Primrec₂ (fun a b : ℕ => decide (a < b)) := Primrec.to₂ (PrimrecPred.decide Primrec.nat_lt)
  have hfilterLt : Primrec₂ (fun (l : List ℕ) (n : ℕ) => l.filter (fun q => decide (q < n))) :=
    Primrec.to₂ (primrec_list_filter Primrec.fst (Primrec.to₂ (hltb.comp Primrec.snd (Primrec.snd.comp Primrec.fst))))
  have hmapAdd : Primrec₂ (fun (l : List ℕ) (n : ℕ) => l.map (· + n)) :=
    Primrec.to₂ (primrec_list_map Primrec.fst (Primrec.to₂ (Primrec.nat_add.comp Primrec.snd (Primrec.snd.comp Primrec.fst))))
  have hprioPad : Primrec₂ (fun (p : List ℕ) (n : ℕ) => (List.range n).map (fun q => p.getD q 0)) :=
    Primrec.to₂ (primrec_list_map (primrec_list_range.comp Primrec.snd)
      (Primrec.to₂ (primrec_getD0.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)))
  have htransFilter : Primrec₂ (fun (ts : List (ℕ × ℕ × ℕ × ℕ)) (n : ℕ) =>
      ts.filter (fun t => decide (t.1 < n ∧ t.2.2.1 < n ∧ t.2.2.2 < n))) := by
    change Primrec (fun p : List (ℕ × ℕ × ℕ × ℕ) × ℕ =>
      p.1.filter (fun t => decide (t.1 < p.2 ∧ t.2.2.1 < p.2 ∧ t.2.2.2 < p.2)))
    refine primrec_list_filter Primrec.fst ?_
    change Primrec (fun x : (List (ℕ × ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
      decide (x.2.1 < x.1.2 ∧ x.2.2.2.1 < x.1.2 ∧ x.2.2.2.2 < x.1.2))
    have hn : Primrec (fun x : (List (ℕ × ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ × ℕ) => x.1.2) :=
      Primrec.snd.comp Primrec.fst
    have c1 := hltb.comp (Primrec.fst.comp Primrec.snd) hn
    have c2 := hltb.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) hn
    have c3 := hltb.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) hn
    refine Primrec.of_eq (Primrec.cond c1 (Primrec.cond c2 c3 (Primrec.const false)) (Primrec.const false)) ?_
    rintro ⟨⟨_, n⟩, t⟩
    by_cases h1 : t.1 < n <;> by_cases h2 : t.2.2.1 < n <;> by_cases h3 : t.2.2.2 < n <;> simp [h1, h2, h3]
  have htransShift : Primrec₂ (fun (ts : List (ℕ × ℕ × ℕ × ℕ)) (n : ℕ) =>
      ts.map (fun t => (t.1 + n, t.2.1, t.2.2.1 + n, t.2.2.2 + n))) := by
    change Primrec (fun p : List (ℕ × ℕ × ℕ × ℕ) × ℕ =>
      p.1.map (fun t => (t.1 + p.2, t.2.1, t.2.2.1 + p.2, t.2.2.2 + p.2)))
    refine primrec_list_map Primrec.fst ?_
    change Primrec (fun x : (List (ℕ × ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
      (x.2.1 + x.1.2, x.2.2.1, x.2.2.2.1 + x.1.2, x.2.2.2.2 + x.1.2))
    have hn : Primrec (fun x : (List (ℕ × ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ × ℕ) => x.1.2) :=
      Primrec.snd.comp Primrec.fst
    exact (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) hn).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
        ((Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) hn).pair
         (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) hn)))
  have htransProj : Primrec₂ (fun (ts : List (ℕ × ℕ × ℕ × ℕ)) (k : ℕ) =>
      (ts.filter (fun t => decide (t.2.1 < 2 ^ k))).map (fun t => (t.1, t.2.1 / 2, t.2.2.1, t.2.2.2))) := by
    change Primrec (fun p : List (ℕ × ℕ × ℕ × ℕ) × ℕ =>
      (p.1.filter (fun t => decide (t.2.1 < 2 ^ p.2))).map (fun t => (t.1, t.2.1 / 2, t.2.2.1, t.2.2.2)))
    refine primrec_list_map ?_ ?_
    · refine primrec_list_filter Primrec.fst ?_
      change Primrec (fun x : (List (ℕ × ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
        decide (x.2.2.1 < 2 ^ x.1.2))
      exact hltb.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (primrec_pow2.comp (Primrec.snd.comp Primrec.fst))
    · change Primrec (fun x : (List (ℕ × ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
        (x.2.1, x.2.2.1 / 2, x.2.2.2.1, x.2.2.2.2))
      exact (Primrec.fst.comp Primrec.snd).pair
        ((Primrec.nat_div.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 2)).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hpr_union : Primrec (fun p : PTAT × PTAT => unionA p.1 p.2) := by
    have hA1s : Primrec (fun p : PTAT × PTAT => p.1.2.1) := (Primrec.fst.comp Primrec.snd).comp Primrec.fst
    have hA2s : Primrec (fun p : PTAT × PTAT => p.2.2.1) := (Primrec.fst.comp Primrec.snd).comp Primrec.snd
    have hA1i : Primrec (fun p : PTAT × PTAT => p.1.2.2.1) := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp Primrec.fst
    have hA2i : Primrec (fun p : PTAT × PTAT => p.2.2.2.1) := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp Primrec.snd
    have hA1p : Primrec (fun p : PTAT × PTAT => p.1.2.2.2.1) := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp Primrec.fst
    have hA2p : Primrec (fun p : PTAT × PTAT => p.2.2.2.2.1) := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp Primrec.snd
    have hA1t : Primrec (fun p : PTAT × PTAT => p.1.2.2.2.2) := (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp Primrec.fst
    have hA2t : Primrec (fun p : PTAT × PTAT => p.2.2.2.2.2) := (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp Primrec.snd
    have u1 : Primrec (fun p : PTAT × PTAT => p.1.1) := Primrec.fst.comp Primrec.fst
    have u2 : Primrec (fun p : PTAT × PTAT => p.1.2.1 + p.2.2.1) := Primrec.nat_add.comp hA1s hA2s
    have u3 : Primrec (fun p : PTAT × PTAT =>
        p.1.2.2.1.filter (fun q => decide (q < p.1.2.1)) ++
        (p.2.2.2.1.filter (fun q => decide (q < p.2.2.1))).map (· + p.1.2.1)) :=
      Primrec.list_append.comp (hfilterLt.comp hA1i hA1s) (hmapAdd.comp (hfilterLt.comp hA2i hA2s) hA1s)
    have u4 : Primrec (fun p : PTAT × PTAT =>
        (List.range p.1.2.1).map (fun q => p.1.2.2.2.1.getD q 0) ++
        (List.range p.2.2.1).map (fun q => p.2.2.2.2.1.getD q 0)) :=
      Primrec.list_append.comp (hprioPad.comp hA1p hA1s) (hprioPad.comp hA2p hA2s)
    have u5 : Primrec (fun p : PTAT × PTAT =>
        p.1.2.2.2.2.filter (fun t => decide (t.1 < p.1.2.1 ∧ t.2.2.1 < p.1.2.1 ∧ t.2.2.2 < p.1.2.1)) ++
        (p.2.2.2.2.2.filter (fun t => decide (t.1 < p.2.2.1 ∧ t.2.2.1 < p.2.2.1 ∧ t.2.2.2 < p.2.2.1))).map
          (fun t => (t.1 + p.1.2.1, t.2.1, t.2.2.1 + p.1.2.1, t.2.2.2 + p.1.2.1))) :=
      Primrec.list_append.comp (htransFilter.comp hA1t hA1s)
        (htransShift.comp (htransFilter.comp hA2t hA2s) hA1s)
    exact u1.pair (u2.pair (u3.pair (u4.pair u5)))
  have hpr_proj : Primrec projA :=
    (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)).pair
      ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
          ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair
            (htransProj.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) Primrec.fst))))
  have hc_step3 : Computable (fun st : List PTAT =>
      match st with
      | A₂ :: A₁ :: r => if A₁.1 = A₂.1 then unionA A₁ A₂ :: r else emptyA 0 :: r
      | _ => emptyA 0 :: st) := by
    have h3c : Computable₂ (fun (q : List PTAT × PTAT × List PTAT) (p : PTAT × List PTAT) =>
        if p.1.1 = q.2.1.1 then unionA p.1 q.2.1 :: p.2 else emptyA 0 :: p.2) := by
      change Computable (fun r : (List PTAT × PTAT × List PTAT) × PTAT × List PTAT =>
        if r.2.1.1 = r.1.2.1.1 then unionA r.2.1 r.1.2.1 :: r.2.2 else emptyA 0 :: r.2.2)
      have hA1 : Computable (fun r : (List PTAT × PTAT × List PTAT) × PTAT × List PTAT => r.2.1) :=
        Computable.fst.comp Computable.snd
      have hA2 : Computable (fun r : (List PTAT × PTAT × List PTAT) × PTAT × List PTAT => r.1.2.1) :=
        (Computable.fst.comp Computable.snd).comp Computable.fst
      have hrest : Computable (fun r : (List PTAT × PTAT × List PTAT) × PTAT × List PTAT => r.2.2) :=
        Computable.snd.comp Computable.snd
      have heqb : Computable (fun r : (List PTAT × PTAT × List PTAT) × PTAT × List PTAT =>
          decide (r.2.1.1 = r.1.2.1.1)) :=
        (PrimrecPred.decide (Primrec.eq (α := ℕ))).to_comp.comp ((Computable.fst.comp hA1).pair (Computable.fst.comp hA2))
      exact Computable.of_eq
        (Computable.cond heqb
          (Computable.list_cons.comp (hpr_union.to_comp.comp (hA1.pair hA2)) hrest)
          (Computable.list_cons.comp (Computable.const (emptyA 0)) hrest))
        (fun r => by by_cases h : r.2.1.1 = r.1.2.1.1 <;> simp [h])
    have h3b : Computable₂ (fun (st : List PTAT) (p : PTAT × List PTAT) =>
        match p.2 with
        | [] => emptyA 0 :: st
        | A₁ :: r => if A₁.1 = p.1.1 then unionA A₁ p.1 :: r else emptyA 0 :: r) :=
      Computable.to₂ (computable_list_casesOn (Computable.snd.comp Computable.snd)
        (Computable.list_cons.comp (Computable.const (emptyA 0)) Computable.fst) h3c)
    exact Computable.of_eq
      (computable_list_casesOn_id (Computable.list_cons.comp (Computable.const (emptyA 0)) Computable.id) h3b)
      (fun st => by cases st with | nil => rfl | cons A₂ rest => cases rest <;> rfl)
  have hc_step4 : Computable (fun st : List PTAT =>
      match st with | A :: r => comp A :: r | [] => [emptyA 0]) :=
    Computable.of_eq
      (computable_list_casesOn_id (Computable.const [emptyA 0])
        (Computable.to₂ (Computable.list_cons.comp (ccomp.comp (Computable.fst.comp Computable.snd))
          (Computable.snd.comp Computable.snd))))
      (fun st => by cases st <;> rfl)
  have hc_step5 : Computable (fun st : List PTAT =>
      match st with
      | A :: r => match A.1 with | _ + 1 => projA A :: r | 0 => emptyA 0 :: st
      | [] => [emptyA 0]) := by
    have h5b : Computable₂ (fun (st : List PTAT) (p : PTAT × List PTAT) =>
        match p.1.1 with | _ + 1 => projA p.1 :: p.2 | 0 => emptyA 0 :: st) := by
      change Computable (fun q : List PTAT × PTAT × List PTAT =>
        match q.2.1.1 with | _ + 1 => projA q.2.1 :: q.2.2 | 0 => emptyA 0 :: q.1)
      refine Computable.of_eq
        (Computable.nat_casesOn
          (Computable.fst.comp (Computable.fst.comp Computable.snd))
          (Computable.list_cons.comp (Computable.const (emptyA 0)) Computable.fst)
          (Computable.to₂ (Computable.list_cons.comp
            (hpr_proj.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)))
            (Computable.snd.comp (Computable.snd.comp Computable.fst))))) ?_
      rintro ⟨st, A, r⟩; cases A.1 <;> rfl
    exact Computable.of_eq (computable_list_casesOn_id (Computable.const [emptyA 0]) h5b)
      (fun st => by cases st <;> rfl)
  have hc_step : Computable₂ ptaStep := by
    change Computable (fun p : List PTAT × (ℕ × ℕ × ℕ × ℕ) => ptaStep p.1 p.2)
    have htag : Computable (fun p : List PTAT × (ℕ × ℕ × ℕ × ℕ) => p.2.1) := Computable.fst.comp Computable.snd
    have hargs : Computable (fun p : List PTAT × (ℕ × ℕ × ℕ × ℕ) => p.2.2) := Computable.snd.comp Computable.snd
    have hst : Computable (fun p : List PTAT × (ℕ × ℕ × ℕ × ℕ) => p.1) := Computable.fst
    have hc0 := Computable.list_cons.comp (hpr_sub.to_comp.comp hargs) hst
    have hc1 := Computable.list_cons.comp (hpr_succ0.to_comp.comp hargs) hst
    have hc2 := Computable.list_cons.comp (hpr_succ1.to_comp.comp hargs) hst
    have hdef := Computable.list_cons.comp (Computable.const (emptyA 0)) hst
    have hc3 := hc_step3.comp hst
    have hc4 := hc_step4.comp hst
    have hc5 := hc_step5.comp hst
    refine Computable.of_eq
      (Computable.nat_casesOn htag hc0
        (Computable.to₂ (Computable.nat_casesOn Computable.snd (hc1.comp Computable.fst)
          (Computable.to₂ (Computable.nat_casesOn Computable.snd (hc2.comp (Computable.fst.comp Computable.fst))
            (Computable.to₂ (Computable.nat_casesOn Computable.snd
              (hc3.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
              (Computable.to₂ (Computable.nat_casesOn Computable.snd
                (hc4.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))))
                (Computable.to₂ (Computable.nat_casesOn Computable.snd
                  (hc5.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp
                    (Computable.fst.comp Computable.fst)))))
                  (Computable.to₂ (hdef.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp
                    (Computable.fst.comp (Computable.fst.comp Computable.fst))))))))))))))))))
      fun ⟨st, tag, k, i, j⟩ => by match tag with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
  have hc_fold : Computable (fun prog : List (ℕ × ℕ × ℕ × ℕ) => prog.foldl ptaStep []) :=
    computable_foldl hc_step []
  have hc_eval : Computable evalProg := by
    have hbody : Computable₂ (fun (_ : List PTAT) (p : PTAT × List PTAT) =>
        if p.1.1 = 0 then emp p.1 else false) := by
      change Computable (fun p : List PTAT × PTAT × List PTAT => if p.2.1.1 = 0 then emp p.2.1 else false)
      have hA : Computable (fun p : List PTAT × PTAT × List PTAT => p.2.1) := Computable.fst.comp Computable.snd
      have h0 : Computable (fun p : List PTAT × PTAT × List PTAT => decide (p.2.1.1 = 0)) :=
        (PrimrecPred.decide (Primrec.eq (α := ℕ))).to_comp.comp ((Computable.fst.comp hA).pair (Computable.const 0))
      exact Computable.of_eq (Computable.cond h0 (cemp.comp hA) (Computable.const false))
        (fun p => by by_cases h : p.2.1.1 = 0 <;> simp [h])
    have hhead : Computable (fun st : List PTAT => match st with | [] => false | A :: _ => if A.1 = 0 then emp A else false) :=
      Computable.of_eq (computable_list_casesOn_id (Computable.const false) hbody)
        (fun st => by cases st <;> rfl)
    exact Computable.of_eq (hhead.comp hc_fold) (fun prog => by
      dsimp only [evalProg, Function.comp]
      generalize prog.foldl ptaStep [] = st
      cases st <;> rfl)
  refine ⟨evalProg, hc_eval, fun prog => ?_⟩
  have hr := hfold_rel prog
  dsimp only [evalProg]
  cases hA : prog.foldl ptaStep [] with
  | nil =>
    cases hP : prog.foldl semStep [] with
    | nil => simp
    | cons _ _ => rw [hA, hP] at hr; exact absurd hr.1 (by simp)
  | cons A rA =>
    cases hP : prog.foldl semStep [] with
    | nil => rw [hA, hP] at hr; exact absurd hr.1 (by simp)
    | cons p rP =>
      rw [hA, hP] at hr
      have h0 := hr.2 0 (by simp) (by simp)
      rcases p with ⟨k, P⟩; dsimp at h0
      dsimp only
      rw [h0.1]
      cases k with
      | zero =>
        simp only [ite_true]
        have hempA := hemp A
        dsimp only at hempA
        rw [hempA]
        constructor
        · rintro ⟨τ, ρ, hlt, hrest⟩
          have hτ : τ = fun _ => 0 := funext fun w => Nat.lt_one_iff.mp (by simpa [h0.1] using hlt w)
          rw [hτ] at hrest
          exact (h0.2 (fun _ => 0) (fun _ => by simp [h0.1])).mp ⟨ρ, hrest⟩
        · intro hP0
          obtain ⟨ρ, hrest⟩ := (h0.2 (fun _ => 0) (fun _ => by simp [h0.1])).mpr hP0
          exact ⟨fun _ => 0, ρ, fun _ => by simp [h0.1], hrest⟩
      | succ k' => simp

theorem main : H1 → H2 → H3 → OMA.R_restricted_chase_termination_guarded_multihead_R1.H3 := by
  intro h1 h2 h3 W cW
  obtain ⟨c, cc, hc⟩ := h1 W cW
  obtain ⟨dec, cdec, hdec⟩ := exists_s2s_decider h2 h3
  exact ⟨fun l => dec (c l), cdec.comp cc, fun rs guard => (hdec (c (encRuleSet rs))).trans (hc rs guard)⟩

end OMA.R_restricted_chase_termination_guarded_multihead_R1_H3_R2

end

section -- restricted-chase-termination-guarded-multihead.R1.H3.R2.H1.lean (verbatim; 0 declarations already emitted)
-- Credit: @bigdegenenergy

namespace OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H1

open OMA.S_restricted_chase_termination_guarded_multihead
open OMA.R_restricted_chase_termination_guarded_multihead_R1_H3_R2

/-! Part 1: Concrete RawRuleSet and Primrec decoder for encRuleSet -/

abbrev RawAtom := ℕ × List ℕ
abbrev RawRule := List RawAtom × List RawAtom
abbrev RawRuleSet := List ℕ × List RawRule

def toRaw (rs : RuleSet) : RawRuleSet :=
  (List.ofFn rs.arity,
   rs.rules.map fun r =>
     (r.body.map fun a => (a.rel.val, List.ofFn a.args),
      r.head.map fun a => (a.rel.val, List.ofFn a.args)))

def decNatStep (st : ℕ × List Bool × List Bool) : ℕ × List Bool × List Bool :=
  match st with
  | (0, acc, true :: b :: rest) => (0, b :: acc, rest)
  | (0, acc, false :: false :: rest) => (1, acc, rest)
  | (0, acc, _) => (2, acc, [])
  | s => s

def bitsToNat (bs : List Bool) : ℕ :=
  bs.foldr (fun b n => Nat.bit b n) 0

def decNat (l : List Bool) : Option (ℕ × List Bool) :=
  match Nat.rec (motive := fun _ => ℕ × List Bool × List Bool) (0, [], l) (fun _ st => decNatStep st) l.length with
  | (1, acc, rest) => some (bitsToNat acc.reverse, rest)
  | _ => none

def decNatsStep (st : ℕ × List ℕ × List Bool) : ℕ × List ℕ × List Bool :=
  match st with
  | (0, acc, cur) =>
    match decNat cur with
    | some (n, rem) => (0, n :: acc, rem)
    | none => (1, [], [])
  | s => s

def decNats (cnt : ℕ) (l : List Bool) : Option (List ℕ × List Bool) :=
  match Nat.rec (motive := fun _ => ℕ × List ℕ × List Bool) (0, [], l) (fun _ st => decNatsStep st) cnt with
  | (0, acc, rest) => some (acc.reverse, rest)
  | _ => none

def decAtom (arities : List ℕ) (l : List Bool) : Option (RawAtom × List Bool) :=
  match decNat l with
  | none => none
  | some (rel, r1) =>
    match arities[rel]? with
    | none => none
    | some ar =>
      match decNats ar r1 with
      | none => none
      | some (args, r2) => some ((rel, args), r2)

def decAtomListStep (arities : List ℕ) (st : ℕ × List RawAtom × List Bool) :
    ℕ × List RawAtom × List Bool :=
  match st with
  | (0, acc, false :: rest) => (1, acc, rest)
  | (0, acc, true :: rest) =>
    match decAtom arities rest with
    | some (a, rem) => (0, a :: acc, rem)
    | none => (2, [], [])
  | (0, _, []) => (2, [], [])
  | s => s

def decAtomList (arities : List ℕ) (l : List Bool) : Option (List RawAtom × List Bool) :=
  match Nat.rec (motive := fun _ => ℕ × List RawAtom × List Bool) (0, [], l) (fun _ st => decAtomListStep arities st) l.length with
  | (1, acc, rest) => some (acc.reverse, rest)
  | _ => none

def decRuleListStep (arities : List ℕ) (st : ℕ × List RawRule × List Bool) :
    ℕ × List RawRule × List Bool :=
  match st with
  | (0, acc, false :: rest) => (1, acc, rest)
  | (0, acc, true :: rest) =>
    match decAtomList arities rest with
    | some (b, r1) =>
      match decAtomList arities r1 with
      | some (h, r2) => (0, (b, h) :: acc, r2)
      | none => (2, [], [])
    | none => (2, [], [])
  | (0, _, []) => (2, [], [])
  | s => s

def decRuleList (arities : List ℕ) (l : List Bool) : Option (List RawRule × List Bool) :=
  match Nat.rec (motive := fun _ => ℕ × List RawRule × List Bool) (0, [], l) (fun _ st => decRuleListStep arities st) l.length with
  | (1, acc, rest) => some (acc.reverse, rest)
  | _ => none

def decRuleSet (l : List Bool) : Option RawRuleSet :=
  match decNat l with
  | none => none
  | some (numRels, r1) =>
    match decNats numRels r1 with
    | none => none
    | some (arities, r2) =>
      match decRuleList arities r2 with
      | none => none
      | some (rules, _) => some (arities, rules)

lemma bitsToNat_bits (n : ℕ) : bitsToNat (Nat.bits n) = n := by
  induction n using Nat.binaryRec with
  | zero => simp [bitsToNat]
  | bit b m ih =>
    by_cases h : b = false ∧ m = 0
    · rcases h with ⟨rfl, rfl⟩; simp [bitsToNat]
    · have hne : Nat.bit b m ≠ 0 := by
        intro hz
        rcases Nat.bit_eq_zero_iff.mp hz with ⟨rfl, rfl⟩
        exact h ⟨rfl, rfl⟩
      rw [Nat.bits_append_bit m b (fun hm => by subst hm; cases b; exact (h ⟨rfl, rfl⟩).elim; rfl)]
      simp only [bitsToNat, List.foldr_cons]
      rw [show List.foldr (fun b n => Nat.bit b n) 0 (Nat.bits m) = bitsToNat (Nat.bits m) from rfl, ih]

lemma decNatStep_iter_done (m : ℕ) (acc rest : List Bool) :
    Nat.rec (motive := fun _ => ℕ × List Bool × List Bool) (1, acc, rest) (fun _ st => decNatStep st) m = (1, acc, rest) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    show decNatStep (Nat.rec (motive := fun _ => ℕ × List Bool × List Bool) (1, acc, rest) (fun _ st => decNatStep st) k) = (1, acc, rest)
    rw [ih]; rfl

lemma natRec_shift {α : Type} (f : α → α) (init : α) (k : ℕ) :
    Nat.rec (motive := fun _ => α) init (fun _ st => f st) (k + 1) =
    Nat.rec (motive := fun _ => α) (f init) (fun _ st => f st) k := by
  induction k with
  | zero => rfl
  | succ r ih =>
    show f (Nat.rec (motive := fun _ => α) init (fun _ st => f st) (r + 1)) =
      f (Nat.rec (motive := fun _ => α) (f init) (fun _ st => f st) r)
    rw [ih]

lemma decNatStep_iter_bits (bs acc rest : List Bool) (fuel : ℕ) (hf : bs.length + 1 ≤ fuel) :
    Nat.rec (motive := fun _ => ℕ × List Bool × List Bool)
      (0, acc, bs.flatMap (fun b => [true, b]) ++ [false, false] ++ rest)
      (fun _ st => decNatStep st) fuel = (1, bs.reverse ++ acc, rest) := by
  induction bs generalizing acc fuel with
  | nil =>
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    rw [natRec_shift]
    simp only [List.flatMap_nil, List.nil_append, List.reverse_nil]
    simpa [decNatStep] using decNatStep_iter_done f acc rest
  | cons b bs ih =>
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    have hstep : decNatStep (0, acc, (b :: bs).flatMap (fun b => [true, b]) ++ [false, false] ++ rest) =
        (0, b :: acc, bs.flatMap (fun b => [true, b]) ++ [false, false] ++ rest) := rfl
    rw [natRec_shift, hstep, ih (b :: acc) f (by simp at hf; omega)]
    simp [List.reverse_cons]

lemma decNat_encNat (n : ℕ) (rest : List Bool) :
    decNat (encNat n ++ rest) = some (n, rest) := by
  unfold decNat encNat
  have hlen : (Nat.bits n).length + 1 ≤
      ((Nat.bits n).flatMap (fun b => [true, b]) ++ [false, false] ++ rest).length := by
    have h1 : ((Nat.bits n).flatMap (fun b => [true, b])).length = 2 * (Nat.bits n).length := by
      induction Nat.bits n with
      | nil => simp
      | cons b bs ih => simp [ih]; omega
    simp only [List.length_append, h1, List.length_cons, List.length_nil]
    omega
  rw [decNatStep_iter_bits (Nat.bits n) [] rest _ hlen]
  simp [bitsToNat_bits]

lemma decNats_encNats (ns : List ℕ) (rest : List Bool) :
    decNats ns.length ((ns.map encNat).flatten ++ rest) = some (ns, rest) := by
  unfold decNats
  suffices ∀ acc, Nat.rec (motive := fun _ => ℕ × List ℕ × List Bool) (0, acc, (ns.map encNat).flatten ++ rest)
      (fun _ st => decNatsStep st) ns.length = (0, ns.reverse ++ acc, rest) by
    rw [this []]; simp
  induction ns with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    have hlen : (x :: xs).length = xs.length + 1 := rfl
    rw [hlen, natRec_shift]
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, decNatsStep, decNat_encNat,
      List.reverse_cons, List.singleton_append]
    exact ih (x :: acc)

lemma decAtom_encAtom (rs : RuleSet) (a : Atom rs.numRels rs.arity) (rest : List Bool) :
    decAtom (List.ofFn rs.arity) (encAtom a ++ rest) =
      some ((a.rel.val, List.ofFn a.args), rest) := by
  unfold decAtom encAtom
  rw [List.append_assoc, decNat_encNat]
  simp only [List.getElem?_ofFn, a.rel.isLt, dite_true]
  have hmap : (List.ofFn fun i => encNat (a.args i)) = (List.ofFn a.args).map encNat := by
    rw [List.map_ofFn]; rfl
  have hlen : (List.ofFn a.args).length = rs.arity a.rel := List.length_ofFn
  have hdn := decNats_encNats (List.ofFn a.args) rest
  rw [hlen] at hdn
  rw [hmap, hdn]

lemma decAtomList_encAtomList (rs : RuleSet) (xs : List (Atom rs.numRels rs.arity))
    (rest : List Bool) :
    decAtomList (List.ofFn rs.arity) (encAtomList xs ++ rest) =
      some (xs.map (fun a => (a.rel.val, List.ofFn a.args)), rest) := by
  unfold decAtomList encAtomList
  have hdone : ∀ m acc r,
      Nat.rec (motive := fun _ => ℕ × List RawAtom × List Bool) (1, acc, r) (fun _ st => decAtomListStep (List.ofFn rs.arity) st) m = (1, acc, r) := by
    intro m acc r
    induction m with
    | zero => rfl
    | succ k ih =>
      show decAtomListStep (List.ofFn rs.arity)
        (Nat.rec (motive := fun _ => ℕ × List RawAtom × List Bool) (1, acc, r) (fun _ st => decAtomListStep (List.ofFn rs.arity) st) k) = (1, acc, r)
      rw [ih]; rfl
  have hiter : ∀ (ys : List (Atom rs.numRels rs.arity)) acc fuel,
      ys.length + 1 ≤ fuel →
      Nat.rec (motive := fun _ => ℕ × List RawAtom × List Bool) (0, acc, ys.flatMap (fun a => true :: encAtom a) ++ [false] ++ rest)
        (fun _ st => decAtomListStep (List.ofFn rs.arity) st) fuel =
      (1, (ys.map (fun a => (a.rel.val, List.ofFn a.args))).reverse ++ acc, rest) := by
    intro ys
    induction ys with
    | nil =>
      intro acc fuel hf
      obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      rw [natRec_shift]
      simpa [decAtomListStep] using hdone f acc rest
    | cons a ys ih =>
      intro acc fuel hf
      obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      have hstep : decAtomListStep (List.ofFn rs.arity)
          (0, acc, (a :: ys).flatMap (fun a => true :: encAtom a) ++ [false] ++ rest) =
          (0, (a.rel.val, List.ofFn a.args) :: acc, ys.flatMap (fun a => true :: encAtom a) ++ [false] ++ rest) := by
        simp only [List.flatMap_cons, List.cons_append, decAtomListStep]
        rw [List.append_assoc, List.append_assoc, decAtom_encAtom]
        simp only [List.append_assoc]
      rw [natRec_shift, hstep, ih ((a.rel.val, List.ofFn a.args) :: acc) f (by simp at hf; omega)]
      simp [List.map_cons, List.reverse_cons]
  have hlen : xs.length + 1 ≤ (xs.flatMap (fun a => true :: encAtom a) ++ [false] ++ rest).length := by
    have h1 : xs.length ≤ (xs.flatMap (fun a => true :: encAtom a)).length := by
      induction xs with
      | nil => simp
      | cons a as ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
    simp only [List.length_append, List.length_singleton]
    omega
  rw [hiter xs [] _ hlen]
  simp

lemma decRuleList_encRuleList (rs : RuleSet) (rules : List (TGD rs.numRels rs.arity))
    (rest : List Bool) :
    decRuleList (List.ofFn rs.arity)
      (rules.flatMap (fun rule => true :: encAtomList rule.body ++ encAtomList rule.head) ++ [false] ++ rest) =
      some (rules.map (fun r =>
        (r.body.map (fun a => (a.rel.val, List.ofFn a.args)),
         r.head.map (fun a => (a.rel.val, List.ofFn a.args)))), rest) := by
  unfold decRuleList
  have hdone : ∀ m acc r,
      Nat.rec (motive := fun _ => ℕ × List RawRule × List Bool) (1, acc, r) (fun _ st => decRuleListStep (List.ofFn rs.arity) st) m = (1, acc, r) := by
    intro m acc r
    induction m with
    | zero => rfl
    | succ k ih =>
      show decRuleListStep (List.ofFn rs.arity)
        (Nat.rec (motive := fun _ => ℕ × List RawRule × List Bool) (1, acc, r) (fun _ st => decRuleListStep (List.ofFn rs.arity) st) k) = (1, acc, r)
      rw [ih]; rfl
  have hiter : ∀ (ys : List (TGD rs.numRels rs.arity)) acc fuel,
      ys.length + 1 ≤ fuel →
      Nat.rec (motive := fun _ => ℕ × List RawRule × List Bool) (0, acc, ys.flatMap (fun rule => true :: encAtomList rule.body ++ encAtomList rule.head) ++ [false] ++ rest)
        (fun _ st => decRuleListStep (List.ofFn rs.arity) st) fuel =
      (1, (ys.map (fun r =>
        (r.body.map (fun a => (a.rel.val, List.ofFn a.args)),
         r.head.map (fun a => (a.rel.val, List.ofFn a.args))))).reverse ++ acc, rest) := by
    intro ys
    induction ys with
    | nil =>
      intro acc fuel hf
      obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      rw [natRec_shift]
      simpa [decRuleListStep] using hdone f acc rest
    | cons r ys ih =>
      intro acc fuel hf
      obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      have hstep : decRuleListStep (List.ofFn rs.arity)
          (0, acc, (r :: ys).flatMap (fun rule => true :: encAtomList rule.body ++ encAtomList rule.head) ++ [false] ++ rest) =
          (0, (r.body.map (fun a => (a.rel.val, List.ofFn a.args)),
               r.head.map (fun a => (a.rel.val, List.ofFn a.args))) :: acc,
           ys.flatMap (fun rule => true :: encAtomList rule.body ++ encAtomList rule.head) ++ [false] ++ rest) := by
        simp only [List.flatMap_cons, List.cons_append, decRuleListStep]
        rw [List.append_assoc, List.append_assoc, List.append_assoc, decAtomList_encAtomList]
        dsimp only
        rw [decAtomList_encAtomList]
        simp only [List.append_assoc]
      rw [natRec_shift, hstep, ih ((r.body.map (fun a => (a.rel.val, List.ofFn a.args)),
        r.head.map (fun a => (a.rel.val, List.ofFn a.args))) :: acc) f (by simp at hf; omega)]
      simp [List.map_cons, List.reverse_cons]
  have hlen : rules.length + 1 ≤
      (rules.flatMap (fun rule => true :: encAtomList rule.body ++ encAtomList rule.head) ++ [false] ++ rest).length := by
    have h1 : rules.length ≤
        (rules.flatMap (fun rule => true :: encAtomList rule.body ++ encAtomList rule.head)).length := by
      induction rules with
      | nil => simp
      | cons r rs' ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
    simp only [List.length_append, List.length_singleton]
    omega
  rw [hiter rules [] _ hlen]
  simp

lemma decRuleSet_encRuleSet (rs : RuleSet) : decRuleSet (encRuleSet rs) = some (toRaw rs) := by
  unfold decRuleSet encRuleSet toRaw
  simp only [List.append_assoc]
  rw [decNat_encNat]
  dsimp only
  have hmap : (List.ofFn fun r => encNat (rs.arity r)) = (List.ofFn rs.arity).map encNat := by
    rw [List.map_ofFn]; rfl
  have hlen : (List.ofFn rs.arity).length = rs.numRels := List.length_ofFn
  have hdn := decNats_encNats (List.ofFn rs.arity)
    ((rs.rules.flatMap fun rule => true :: encAtomList rule.body ++ encAtomList rule.head) ++ [false])
  rw [hlen] at hdn
  rw [hmap, hdn]
  dsimp only
  have htail := decRuleList_encRuleList rs rs.rules []
  simp only [List.append_nil] at htail
  rw [htail]

/-! Part 2: S2S postfix combinators and MSO macros -/

abbrev S2SProg := List (ℕ × ℕ × ℕ × ℕ)

def evalStep (s : List (ℕ × ((List Bool → ℕ) → Prop))) (o : ℕ × ℕ × ℕ × ℕ) :
    List (ℕ × ((List Bool → ℕ) → Prop)) :=
  let z : ℕ × ((List Bool → ℕ) → Prop) := (0, fun _ => False)
  match o with
  | (0,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t w).testBit j = true) :: s
  | (1,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t (w++[false])).testBit j = true) :: s
  | (2,k,i,j) => (k, fun t => ∀ w, (t w).testBit i = true → (t (w++[true])).testBit j = true) :: s
  | (3,_,_,_) => match s with | (m,Q)::(k,P)::r => if k=m then (k, fun t => P t ∨ Q t)::r else z::r | _ => z::s
  | (4,_,_,_) => match s with | (k,P)::r => (k, fun t => ¬ P t)::r | [] => [z]
  | (5,_,_,_) => match s with | (k+1,P)::r => (k, fun t => ∃ X : List Bool → Bool, P (fun w => 2*t w + (X w).toNat))::r | _ => z::s
  | _ => z::s

def Represents (p : S2SProg) (k : ℕ) (P : (List Bool → ℕ) → Prop) : Prop :=
  ∀ st, p.foldl evalStep st = (k, P) :: st

def pushSet (X : List Bool → Bool) (τ : List Bool → ℕ) : List Bool → ℕ :=
  fun w => 2 * τ w + (X w).toNat

def singSet (u : List Bool) : List Bool → Bool :=
  fun w => decide (w = u)

lemma testBit_pushSet_zero (X : List Bool → Bool) (τ : List Bool → ℕ) (w : List Bool) :
    (pushSet X τ w).testBit 0 = X w := by
  unfold pushSet
  cases X w <;> simp

lemma testBit_pushSet_succ (X : List Bool → Bool) (τ : List Bool → ℕ) (i : ℕ) (w : List Bool) :
    (pushSet X τ w).testBit (i + 1) = (τ w).testBit i := by
  unfold pushSet
  cases X w
  · simp only [Bool.toNat_false, Nat.add_zero]
    rw [Nat.testBit_succ, Nat.mul_div_right _ (by decide)]
  · simp only [Bool.toNat_true]
    rw [Nat.testBit_succ, show (2 * τ w + 1) / 2 = τ w from by omega]

def fSub (k i j : ℕ) : S2SProg := [(0, k, i, j)]
def fSucc0 (k i j : ℕ) : S2SProg := [(1, k, i, j)]
def fSucc1 (k i j : ℕ) : S2SProg := [(2, k, i, j)]
def fOr (p₁ p₂ : S2SProg) : S2SProg := p₁ ++ p₂ ++ [(3, 0, 0, 0)]
def fNeg (p : S2SProg) : S2SProg := p ++ [(4, 0, 0, 0)]
def fEx (p : S2SProg) : S2SProg := p ++ [(5, 0, 0, 0)]

def fAnd (p₁ p₂ : S2SProg) : S2SProg := fNeg (fOr (fNeg p₁) (fNeg p₂))
def fImp (p₁ p₂ : S2SProg) : S2SProg := fOr (fNeg p₁) p₂
def fIff (p₁ p₂ : S2SProg) : S2SProg := fAnd (fImp p₁ p₂) (fImp p₂ p₁)
def fAll (p : S2SProg) : S2SProg := fNeg (fEx (fNeg p))
def fTrue (k : ℕ) : S2SProg := fSub k 0 0
def fFalse (k : ℕ) : S2SProg := fNeg (fTrue k)
def fAndList (k : ℕ) (ps : List S2SProg) : S2SProg := ps.foldr fAnd (fTrue k)
def fOrList (k : ℕ) (ps : List S2SProg) : S2SProg := ps.foldr fOr (fFalse k)
def fExN (n : ℕ) (p : S2SProg) : S2SProg := p ++ List.replicate n (5, 0, 0, 0)

def fEmpty (k i : ℕ) : S2SProg := fAll (fSub (k + 1) (i + 1) 0)
def fNonempty (k i : ℕ) : S2SProg := fNeg (fEmpty k i)
def fDisjoint (k i j : ℕ) : S2SProg :=
  fNeg (fEx (fAnd (fNonempty (k + 1) 0) (fAnd (fSub (k + 1) 0 (i + 1)) (fSub (k + 1) 0 (j + 1)))))
def fSing (k i : ℕ) : S2SProg :=
  fAnd (fNonempty k i)
    (fAll (fImp (fSub (k + 1) 0 (i + 1)) (fOr (fEmpty (k + 1) 0) (fSub (k + 1) (i + 1) 0))))
def fExSing (k : ℕ) (p : S2SProg) : S2SProg := fEx (fAnd (fSing (k + 1) 0) p)
def fAllSing (k : ℕ) (p : S2SProg) : S2SProg := fAll (fImp (fSing (k + 1) 0) p)
def fIsRoot (k u : ℕ) : S2SProg :=
  fNeg (fExSing k (fOr (fSucc0 (k + 1) 0 (u + 1)) (fSucc1 (k + 1) 0 (u + 1))))
def fPrefix (k u v : ℕ) : S2SProg :=
  fAll (fImp (fAnd (fSub (k + 1) (u + 1) 0) (fAnd (fSucc0 (k + 1) 0 0) (fSucc1 (k + 1) 0 0)))
    (fSub (k + 1) (v + 1) 0))
def fStrictPrefix (k u v : ℕ) : S2SProg :=
  fAnd (fPrefix k u v) (fNeg (fSub k u v))
def fInfinite (k x : ℕ) : S2SProg :=
  fEx (fAnd (fExSing (k + 1) (fAnd (fIsRoot (k + 2) 0) (fSub (k + 2) 0 1)))
    (fAllSing (k + 1) (fImp (fSub (k + 2) 0 1)
      (fAnd
        (fAllSing (k + 2) (fImp (fSub (k + 3) 0 2)
          (fOr (fPrefix (k + 3) 1 0) (fPrefix (k + 3) 0 1))))
        (fAnd
          (fOr (fSucc0 (k + 2) 0 1) (fSucc1 (k + 2) 0 1))
          (fExSing (k + 2) (fAnd (fSub (k + 3) 0 (x + 3)) (fPrefix (k + 3) 1 0))))))))
def fFinite (k x : ℕ) : S2SProg := fNeg (fInfinite k x)

lemma represents_congr {p : S2SProg} {k : ℕ} {P Q : (List Bool → ℕ) → Prop}
    (hp : Represents p k P) (h : ∀ τ, P τ ↔ Q τ) : Represents p k Q := by
  have heq : P = Q := funext fun τ => propext (h τ)
  rwa [← heq]

lemma rep_fSub (k i j : ℕ) :
    Represents (fSub k i j) k (fun τ => ∀ w, (τ w).testBit i = true → (τ w).testBit j = true) :=
  fun _ => rfl

lemma rep_fSucc0 (k i j : ℕ) :
    Represents (fSucc0 k i j) k
      (fun τ => ∀ w, (τ w).testBit i = true → (τ (w ++ [false])).testBit j = true) :=
  fun _ => rfl

lemma rep_fSucc1 (k i j : ℕ) :
    Represents (fSucc1 k i j) k
      (fun τ => ∀ w, (τ w).testBit i = true → (τ (w ++ [true])).testBit j = true) :=
  fun _ => rfl

lemma rep_fOr {p₁ p₂ k P₁ P₂} (h₁ : Represents p₁ k P₁) (h₂ : Represents p₂ k P₂) :
    Represents (fOr p₁ p₂) k (fun τ => P₁ τ ∨ P₂ τ) := by
  intro st; rw [fOr, List.foldl_append, List.foldl_append, h₁, h₂]; simp [evalStep]

lemma rep_fNeg {p k P} (h : Represents p k P) :
    Represents (fNeg p) k (fun τ => ¬ P τ) := by
  intro st; rw [fNeg, List.foldl_append, h]; rfl

lemma rep_fEx {p k P} (h : Represents p (k + 1) P) :
    Represents (fEx p) k (fun τ => ∃ X : List Bool → Bool, P (pushSet X τ)) := by
  intro st; rw [fEx, List.foldl_append, h]; rfl

lemma rep_fAnd {p₁ p₂ k P₁ P₂} (h₁ : Represents p₁ k P₁) (h₂ : Represents p₂ k P₂) :
    Represents (fAnd p₁ p₂) k (fun τ => P₁ τ ∧ P₂ τ) :=
  represents_congr (rep_fNeg (rep_fOr (rep_fNeg h₁) (rep_fNeg h₂))) (fun _ => by tauto)

lemma rep_fImp {p₁ p₂ k P₁ P₂} (h₁ : Represents p₁ k P₁) (h₂ : Represents p₂ k P₂) :
    Represents (fImp p₁ p₂) k (fun τ => P₁ τ → P₂ τ) :=
  represents_congr (rep_fOr (rep_fNeg h₁) h₂) (fun _ => by tauto)

lemma rep_fIff {p₁ p₂ k P₁ P₂} (h₁ : Represents p₁ k P₁) (h₂ : Represents p₂ k P₂) :
    Represents (fIff p₁ p₂) k (fun τ => P₁ τ ↔ P₂ τ) :=
  represents_congr (rep_fAnd (rep_fImp h₁ h₂) (rep_fImp h₂ h₁)) (fun _ => by tauto)

lemma rep_fAll {p k P} (h : Represents p (k + 1) P) :
    Represents (fAll p) k (fun τ => ∀ X : List Bool → Bool, P (pushSet X τ)) :=
  represents_congr (rep_fNeg (rep_fEx (rep_fNeg h))) (fun _ => by push_neg; rfl)

lemma rep_fTrue (k : ℕ) : Represents (fTrue k) k (fun _ => True) :=
  represents_congr (rep_fSub k 0 0) (fun _ => by simp)

lemma rep_fFalse (k : ℕ) : Represents (fFalse k) k (fun _ => False) :=
  represents_congr (rep_fNeg (rep_fTrue k)) (fun _ => by simp)

lemma rep_fAndList {α : Type} (k : ℕ) (xs : List α) (f : α → S2SProg)
    (P : α → (List Bool → ℕ) → Prop) (h : ∀ a ∈ xs, Represents (f a) k (P a)) :
    Represents (fAndList k (xs.map f)) k (fun τ => ∀ a ∈ xs, P a τ) := by
  induction xs with
  | nil => exact represents_congr (rep_fTrue k) (fun _ => by simp)
  | cons a xs ih =>
    simp only [List.map_cons, fAndList, List.foldr_cons]
    refine represents_congr
      (rep_fAnd (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))) (fun _ => by simp)

lemma rep_fOrList {α : Type} (k : ℕ) (xs : List α) (f : α → S2SProg)
    (P : α → (List Bool → ℕ) → Prop) (h : ∀ a ∈ xs, Represents (f a) k (P a)) :
    Represents (fOrList k (xs.map f)) k (fun τ => ∃ a ∈ xs, P a τ) := by
  induction xs with
  | nil => exact represents_congr (rep_fFalse k) (fun _ => by simp)
  | cons a xs ih =>
    simp only [List.map_cons, fOrList, List.foldr_cons]
    refine represents_congr
      (rep_fOr (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))) (fun _ => by simp)

lemma rep_fEmpty (k i : ℕ) :
    Represents (fEmpty k i) k (fun τ => ∀ w, (τ w).testBit i = false) := by
  refine represents_congr (rep_fAll (rep_fSub (k + 1) (i + 1) 0)) (fun τ => ?_)
  constructor
  · intro h w
    have h0 := h (fun _ => false) w
    rw [testBit_pushSet_succ, testBit_pushSet_zero] at h0
    cases htb : (τ w).testBit i
    · rfl
    · exact absurd (h0 htb) (by decide)
  · intro h X w ht
    rw [testBit_pushSet_succ, h w] at ht
    exact absurd ht (by decide)

lemma rep_fNonempty (k i : ℕ) :
    Represents (fNonempty k i) k (fun τ => ∃ w, (τ w).testBit i = true) := by
  refine represents_congr (rep_fNeg (rep_fEmpty k i)) (fun τ => ?_)
  simp only [not_forall, Bool.not_eq_false]

lemma rep_fDisjoint (k i j : ℕ) :
    Represents (fDisjoint k i j) k
      (fun τ => ∀ w, ¬ ((τ w).testBit i = true ∧ (τ w).testBit j = true)) := by
  refine represents_congr
    (rep_fNeg (rep_fEx (rep_fAnd (rep_fNonempty (k + 1) 0)
      (rep_fAnd (rep_fSub (k + 1) 0 (i + 1)) (rep_fSub (k + 1) 0 (j + 1)))))) (fun τ => ?_)
  constructor
  · intro h w ⟨hi, hj⟩
    apply h
    refine ⟨singSet w, ⟨w, by rw [testBit_pushSet_zero]; simp [singSet]⟩, ?_, ?_⟩
    · intro u hu; rw [testBit_pushSet_zero] at hu; simp [singSet] at hu; subst hu
      rw [testBit_pushSet_succ]; exact hi
    · intro u hu; rw [testBit_pushSet_zero] at hu; simp [singSet] at hu; subst hu
      rw [testBit_pushSet_succ]; exact hj
  · rintro h ⟨X, ⟨w, hw⟩, h1, h2⟩
    rw [testBit_pushSet_zero] at hw
    have hi := h1 w (by rw [testBit_pushSet_zero]; exact hw)
    have hj := h2 w (by rw [testBit_pushSet_zero]; exact hw)
    rw [testBit_pushSet_succ] at hi hj
    exact h w ⟨hi, hj⟩

lemma rep_fSing (k i : ℕ) :
    Represents (fSing k i) k (fun τ => ∃ u, ∀ w, (τ w).testBit i = true ↔ w = u) := by
  refine represents_congr
    (rep_fAnd (rep_fNonempty k i)
      (rep_fAll (rep_fImp (rep_fSub (k + 1) 0 (i + 1))
        (rep_fOr (rep_fEmpty (k + 1) 0) (rep_fSub (k + 1) (i + 1) 0))))) (fun τ => ?_)
  constructor
  · rintro ⟨⟨u, hu⟩, hall⟩
    refine ⟨u, fun w => ⟨fun hw => ?_, fun hwu => hwu ▸ hu⟩⟩
    have hZ := hall (singSet u) (fun z hz => by
      rw [testBit_pushSet_zero] at hz; simp [singSet] at hz; subst hz
      rw [testBit_pushSet_succ]; exact hu)
    rcases hZ with hemp | hsup
    · have := hemp u; rw [testBit_pushSet_zero] at this; simp [singSet] at this
    · have := hsup w (by rw [testBit_pushSet_succ]; exact hw)
      rw [testBit_pushSet_zero] at this; simpa [singSet] using this
  · rintro ⟨u, hu⟩
    refine ⟨⟨u, (hu u).mpr rfl⟩, fun X hsub => ?_⟩
    by_cases hXu : X u = true
    · right; intro w hw
      rw [testBit_pushSet_succ] at hw
      have := (hu w).mp hw; subst this
      rw [testBit_pushSet_zero]; exact hXu
    · left; intro w
      cases hXw : X w
      · rw [testBit_pushSet_zero]; exact hXw
      · have := hsub w (by rw [testBit_pushSet_zero]; exact hXw)
        rw [testBit_pushSet_succ] at this
        have := (hu w).mp this; subst this
        exact absurd hXw hXu

lemma rep_fExSing {p k P} (h : Represents p (k + 1) P) :
    Represents (fExSing k p) k (fun τ => ∃ u : List Bool, P (pushSet (singSet u) τ)) := by
  refine represents_congr (rep_fEx (rep_fAnd (rep_fSing (k + 1) 0) h)) (fun τ => ?_)
  constructor
  · rintro ⟨X, ⟨u, hu⟩, hP⟩
    have hX : X = singSet u := by
      funext w
      have hwu := hu w
      rw [testBit_pushSet_zero] at hwu
      cases hxw : X w <;> simp [singSet]
      · intro hwe; exact absurd (hwu.mpr hwe) (by simp [hxw])
      · exact hwu.mp hxw
    exact ⟨u, hX ▸ hP⟩
  · rintro ⟨u, hP⟩
    exact ⟨singSet u, ⟨u, fun w => by rw [testBit_pushSet_zero]; simp [singSet]⟩, hP⟩

lemma rep_fAllSing {p k P} (h : Represents p (k + 1) P) :
    Represents (fAllSing k p) k (fun τ => ∀ u : List Bool, P (pushSet (singSet u) τ)) := by
  refine represents_congr (rep_fAll (rep_fImp (rep_fSing (k + 1) 0) h)) (fun τ => ?_)
  constructor
  · intro hall u
    exact hall (singSet u) ⟨u, fun w => by rw [testBit_pushSet_zero]; simp [singSet]⟩
  · intro hall X ⟨u, hu⟩
    have hX : X = singSet u := by
      funext w
      have hwu := hu w
      rw [testBit_pushSet_zero] at hwu
      cases hxw : X w <;> simp [singSet]
      · intro hwe; exact absurd (hwu.mpr hwe) (by simp [hxw])
      · exact hwu.mp hxw
    rw [hX]; exact hall u

lemma rep_fIsRoot (k u : ℕ) :
    Represents (fIsRoot k u) k
      (fun τ => ∀ w, (τ w).testBit u = true → w = []) := by
  refine represents_congr
    (rep_fNeg (rep_fExSing (rep_fOr (rep_fSucc0 (k + 1) 0 (u + 1))
      (rep_fSucc1 (k + 1) 0 (u + 1))))) (fun τ => ?_)
  constructor
  · intro h w hw
    cases w using List.reverseRecOn with
    | nil => rfl
    | append_singleton v b =>
      exfalso; apply h; refine ⟨v, ?_⟩
      cases b
      · left; intro z hz
        rw [testBit_pushSet_zero] at hz; simp [singSet] at hz; subst hz
        rw [testBit_pushSet_succ]; exact hw
      · right; intro z hz
        rw [testBit_pushSet_zero] at hz; simp [singSet] at hz; subst hz
        rw [testBit_pushSet_succ]; exact hw
  · rintro h ⟨v, h0 | h1⟩
    · have hv := h0 v (by rw [testBit_pushSet_zero]; simp [singSet])
      rw [testBit_pushSet_succ] at hv
      have := h _ hv; simp at this
    · have hv := h1 v (by rw [testBit_pushSet_zero]; simp [singSet])
      rw [testBit_pushSet_succ] at hv
      have := h _ hv; simp at this

lemma rep_fPrefix (k u v : ℕ) :
    Represents (fPrefix k u v) k
      (fun τ => ∀ w₂, (τ w₂).testBit v = true → ∃ w₁, (τ w₁).testBit u = true ∧ w₁ <+: w₂) := by
  refine represents_congr
    (rep_fAll (rep_fImp
      (rep_fAnd (rep_fSub (k + 1) (u + 1) 0)
        (rep_fAnd (rep_fSucc0 (k + 1) 0 0) (rep_fSucc1 (k + 1) 0 0)))
      (rep_fSub (k + 1) (v + 1) 0))) (fun τ => ?_)
  constructor
  · intro hall w₂ hw₂
    classical
    let Z : List Bool → Bool := fun w => decide (∃ w₁, (τ w₁).testBit u = true ∧ w₁ <+: w)
    have hZ := hall Z ⟨fun w hw => by
        rw [testBit_pushSet_succ] at hw; rw [testBit_pushSet_zero]
        exact decide_eq_true ⟨w, hw, List.prefix_refl w⟩,
      fun w hw => by
        rw [testBit_pushSet_zero] at hw ⊢
        obtain ⟨w₁, hw₁, hp⟩ := of_decide_eq_true hw
        exact decide_eq_true ⟨w₁, hw₁, hp.trans (List.prefix_append w [false])⟩,
      fun w hw => by
        rw [testBit_pushSet_zero] at hw ⊢
        obtain ⟨w₁, hw₁, hp⟩ := of_decide_eq_true hw
        exact decide_eq_true ⟨w₁, hw₁, hp.trans (List.prefix_append w [true])⟩⟩
    have hz₂ := hZ w₂ (by rw [testBit_pushSet_succ]; exact hw₂)
    rw [testBit_pushSet_zero] at hz₂
    exact of_decide_eq_true hz₂
  · rintro hex X ⟨hsub, hc0, hc1⟩ w₂ hw₂
    rw [testBit_pushSet_succ] at hw₂
    obtain ⟨w₁, hw₁, ⟨suf, rfl⟩⟩ := hex w₂ hw₂
    have hbase : X w₁ = true := by
      have := hsub w₁ (by rw [testBit_pushSet_succ]; exact hw₁)
      rwa [testBit_pushSet_zero] at this
    rw [testBit_pushSet_zero]
    clear hw₂
    induction suf using List.reverseRecOn with
    | nil => simpa using hbase
    | append_singleton s b ih =>
      rw [← List.append_assoc]
      cases b
      · have := hc0 (w₁ ++ s) (by rw [testBit_pushSet_zero]; exact ih)
        rwa [testBit_pushSet_zero] at this
      · have := hc1 (w₁ ++ s) (by rw [testBit_pushSet_zero]; exact ih)
        rwa [testBit_pushSet_zero] at this

lemma rep_fInfinite (k x : ℕ) :
    Represents (fInfinite k x) k
      (fun τ => Set.Infinite {w : List Bool | (τ w).testBit x = true}) := by
  refine represents_congr
    (rep_fEx (rep_fAnd
      (rep_fExSing (rep_fAnd (rep_fIsRoot (k + 2) 0) (rep_fSub (k + 2) 0 1)))
      (rep_fAllSing (rep_fImp (rep_fSub (k + 2) 0 1)
        (rep_fAnd
          (rep_fAllSing (rep_fImp (rep_fSub (k + 3) 0 2)
            (rep_fOr (rep_fPrefix (k + 3) 1 0) (rep_fPrefix (k + 3) 0 1))))
          (rep_fAnd
            (rep_fOr (rep_fSucc0 (k + 2) 0 1) (rep_fSucc1 (k + 2) 0 1))
            (rep_fExSing (rep_fAnd (rep_fSub (k + 3) 0 (x + 3))
              (rep_fPrefix (k + 3) 1 0))))))))) (fun τ => ?_)
  constructor
  · rintro ⟨P, ⟨r, hr0, hrP⟩, hall⟩
    have hnilP : P [] = true := by
      have hr_nil : r = [] := hr0 r (by rw [testBit_pushSet_zero]; simp [singSet])
      subst hr_nil
      have := hrP [] (by rw [testBit_pushSet_zero]; simp [singSet])
      rw [testBit_pushSet_succ, testBit_pushSet_zero] at this; exact this
    have hstep : ∀ u, P u = true → (P (u ++ [false]) = true ∨ P (u ++ [true]) = true) ∧
        ∃ v, (τ v).testBit x = true ∧ u <+: v := by
      intro u hu
      have h := hall u (fun z hz => by
        rw [testBit_pushSet_zero] at hz; simp [singSet] at hz; subst hz
        rw [testBit_pushSet_succ, testBit_pushSet_zero]; exact hu)
      refine ⟨?_, ?_⟩
      · rcases h.2.1 with h0 | h1
        · left
          have := h0 u (by rw [testBit_pushSet_zero]; simp [singSet])
          rw [testBit_pushSet_succ, testBit_pushSet_zero] at this; exact this
        · right
          have := h1 u (by rw [testBit_pushSet_zero]; simp [singSet])
          rw [testBit_pushSet_succ, testBit_pushSet_zero] at this; exact this
      · obtain ⟨v, hvx, hpref⟩ := h.2.2
        have hv1 : (τ v).testBit x = true := by
          have := hvx v (by rw [testBit_pushSet_zero]; simp [singSet])
          rw [testBit_pushSet_succ, testBit_pushSet_succ, testBit_pushSet_succ] at this; exact this
        obtain ⟨u', hu', hup⟩ := hpref v (by rw [testBit_pushSet_zero]; simp [singSet])
        rw [testBit_pushSet_succ, testBit_pushSet_zero] at hu'
        simp [singSet] at hu'; subst hu'
        exact ⟨v, hv1, hup⟩
    -- Build sequence u_n in P of length n
    have hex_len : ∀ n, ∃ u, P u = true ∧ u.length = n := by
      intro n
      induction n with
      | zero => exact ⟨[], hnilP, rfl⟩
      | succ m ih =>
        obtain ⟨u, hu, hlen⟩ := ih
        rcases (hstep u hu).1 with h0 | h1
        · exact ⟨u ++ [false], h0, by simp [hlen]⟩
        · exact ⟨u ++ [true], h1, by simp [hlen]⟩
    -- Unbounded length in {w | (τ w).testBit x = true} implies infinite
    intro hfin
    let M := hfin.toFinset.sup List.length
    obtain ⟨u, hu, hlen⟩ := hex_len (M + 1)
    obtain ⟨v, hvx, hpref⟩ := (hstep u hu).2
    have hvmem : v ∈ hfin.toFinset := hfin.mem_toFinset.mpr hvx
    have hle : v.length ≤ M := Finset.le_sup (f := List.length) hvmem
    have hge : M + 1 ≤ v.length := hlen ▸ hpref.length_le
    omega
  · intro hinf
    classical
    -- Build an infinite branch keeping infinitely many elements of X below every prefix
    let S : List Bool → Set (List Bool) := fun u => {w | (τ w).testBit x = true ∧ u <+: w}
    have hS_split : ∀ u, S u ⊆ {u} ∪ S (u ++ [false]) ∪ S (u ++ [true]) := by
      rintro u w ⟨hwx, suf, rfl⟩
      cases suf with
      | nil => left; left; simp
      | cons b bs =>
        cases b
        · left; right; exact ⟨hwx, bs, by simp⟩
        · right; exact ⟨hwx, bs, by simp⟩
    have hnext : ∀ u, (S u).Infinite → (S (u ++ [false])).Infinite ∨ (S (u ++ [true])).Infinite := by
      intro u hu
      by_contra hboth
      push_neg at hboth
      have hfin : ({u} ∪ S (u ++ [false]) ∪ S (u ++ [true])).Finite :=
        ((Set.finite_singleton u).union hboth.1).union hboth.2
      exact hu (hfin.subset (hS_split u))
    let branch : ℕ → List Bool :=
      Nat.rec (motive := fun _ => List Bool) [] (fun _ u => if (S (u ++ [false])).Infinite then u ++ [false] else u ++ [true])
    have hbr_inf : ∀ n, (S (branch n)).Infinite := by
      intro n
      induction n with
      | zero =>
        have : S [] = {w | (τ w).testBit x = true} := by ext w; simp [S]
        simpa [branch, this] using hinf
      | succ m ih =>
        dsimp [branch]
        split_ifs with h0
        · exact h0
        · exact (hnext (branch m) ih).resolve_left h0
    have hbr_pref : ∀ a b, a ≤ b → branch a <+: branch b := by
      intro a b hab
      induction hab with
      | refl => exact List.prefix_refl _
      | @step m _ ih =>
        refine ih.trans ?_
        dsimp [branch]
        split_ifs <;> exact List.prefix_append _ _
    let P : List Bool → Bool := fun w => @decide (∃ n : ℕ, branch n = w) (Classical.propDecidable _)
    refine ⟨P, ⟨[], fun w hw => by
        rw [testBit_pushSet_zero] at hw; simpa [singSet] using hw,
      fun w hw => by
        rw [testBit_pushSet_zero] at hw; simp [singSet] at hw; subst hw
        rw [testBit_pushSet_succ, testBit_pushSet_zero]
        exact @decide_eq_true _ (Classical.propDecidable _) ⟨0, rfl⟩⟩, ?_⟩
    intro u hu
    have huP : P u = true := by
      have := hu u (by rw [testBit_pushSet_zero]; simp [singSet])
      rw [testBit_pushSet_succ, testBit_pushSet_zero] at this; exact this
    obtain ⟨n, rfl⟩ := @of_decide_eq_true _ (Classical.propDecidable _) huP
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      have hvP : P v = true := by
        have := hv v (by rw [testBit_pushSet_zero]; simp [singSet])
        rw [testBit_pushSet_succ, testBit_pushSet_succ, testBit_pushSet_zero] at this; exact this
      obtain ⟨m, rfl⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hvP
      rcases le_total n m with hle | hle
      · left; intro w hw
        rw [testBit_pushSet_zero] at hw; simp [singSet] at hw; subst hw
        exact ⟨branch n, by rw [testBit_pushSet_succ, testBit_pushSet_zero]; simp [singSet],
          hbr_pref n m hle⟩
      · right; intro w hw
        rw [testBit_pushSet_succ, testBit_pushSet_zero] at hw; simp [singSet] at hw; subst hw
        exact ⟨branch m, by rw [testBit_pushSet_zero]; simp [singSet], hbr_pref m n hle⟩
    · by_cases h0 : (S (branch n ++ [false])).Infinite
      · left; intro w hw
        rw [testBit_pushSet_zero] at hw; simp [singSet] at hw; subst hw
        rw [testBit_pushSet_succ, testBit_pushSet_zero]
        exact @decide_eq_true _ (Classical.propDecidable _) ⟨n + 1, by simp [branch, h0]⟩
      · right; intro w hw
        rw [testBit_pushSet_zero] at hw; simp [singSet] at hw; subst hw
        rw [testBit_pushSet_succ, testBit_pushSet_zero]
        exact @decide_eq_true _ (Classical.propDecidable _) ⟨n + 1, by simp [branch, h0]⟩
    · obtain ⟨v, hvx, hvp⟩ := (hbr_inf n).nonempty
      refine ⟨v, fun w hw => by
        rw [testBit_pushSet_zero] at hw; simp [singSet] at hw; subst hw
        rw [testBit_pushSet_succ, testBit_pushSet_succ, testBit_pushSet_succ]; exact hvx,
      fun w hw => by
        rw [testBit_pushSet_zero] at hw; simp [singSet] at hw; subst hw
        exact ⟨branch n, by rw [testBit_pushSet_succ, testBit_pushSet_zero]; simp [singSet], hvp⟩⟩

lemma rep_fFinite (k x : ℕ) :
    Represents (fFinite k x) k
      (fun τ => Set.Finite {w : List Bool | (τ w).testBit x = true}) :=
  represents_congr (rep_fNeg (rep_fInfinite k x)) (fun _ => not_not)

/-! Part 3: Binary tree encoding of bounded-treewidth chase runs -/

def allTuples (k : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | m + 1 => (List.range k).flatMap (fun x => (allTuples k m).map (fun xs => x :: xs))

lemma mem_allTuples (k m : ℕ) (xs : List ℕ) :
    xs ∈ allTuples k m ↔ xs.length = m ∧ ∀ x ∈ xs, x < k := by
  induction m generalizing xs with
  | zero =>
    simp only [allTuples, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hl, _⟩; exact List.eq_nil_of_length_eq_zero hl
  | succ m ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨x, hx, ys, hys, rfl⟩
      obtain ⟨hl, hall⟩ := (ih ys).mp hys
      refine ⟨by simp [hl], fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzm
      · exact hx
      · exact hall z hzm
    · rintro ⟨hl, hall⟩
      cases xs with
      | nil => simp at hl
      | cons x ys =>
        refine ⟨x, hall x (by simp), ys, (ih ys).mpr ⟨by simp at hl; omega,
          fun z hz => hall z (by simp [hz])⟩, rfl⟩

def memNat (xs : List ℕ) (x : ℕ) : Bool :=
  xs.any (fun y => decide (y = x))

def idxOfNat (xs : List ℕ) (x : ℕ) : ℕ :=
  xs.foldr (fun y acc => if y = x then 0 else acc + 1) 0

lemma memNat_eq_true (xs : List ℕ) (x : ℕ) : memNat xs x = true ↔ x ∈ xs := by
  simp only [memNat, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨y, hy, he⟩ => he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

lemma memNat_eq_false (xs : List ℕ) (x : ℕ) : memNat xs x = false ↔ x ∉ xs := by
  rw [← Bool.not_eq_true, memNat_eq_true]

lemma idxOfNat_lt {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) : idxOfNat xs x < xs.length := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    unfold idxOfNat
    simp only [List.foldr_cons, List.length_cons]
    by_cases hy : y = x
    · simp [hy]
    · simp only [hy, ite_false]
      have hmem : x ∈ ys := by rcases List.mem_cons.mp hx with rfl | h; exact (hy rfl).elim; exact h
      have := ih hmem
      unfold idxOfNat at this
      omega

lemma getD_idxOfNat {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) : xs.getD (idxOfNat xs x) 0 = x := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    unfold idxOfNat
    simp only [List.foldr_cons]
    by_cases hy : y = x
    · subst hy; simp
    · simp only [hy, ite_false]
      have hmem : x ∈ ys := by rcases List.mem_cons.mp hx with rfl | h; exact (hy rfl).elim; exact h
      simpa [idxOfNat] using ih hmem

lemma idxOfNat_getD {xs : List ℕ} (hnd : xs.Nodup) {j : ℕ} (hj : j < xs.length) :
    idxOfNat xs (xs.getD j 0) = j := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons y ys ih =>
    obtain ⟨hy, hnd'⟩ := List.nodup_cons.mp hnd
    cases j with
    | zero => simp [idxOfNat]
    | succ m =>
      simp only [List.length_cons] at hj
      have hm : m < ys.length := by omega
      have hmem : ys.getD m 0 ∈ ys := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
      have hne : y ≠ ys.getD m 0 := fun h => hy (h ▸ hmem)
      unfold idxOfNat
      simp only [List.foldr_cons, List.getD_cons_succ, hne, ite_false]
      have := ih hnd' hm
      unfold idxOfNat at this
      omega

def dedup (xs : List ℕ) : List ℕ :=
  xs.foldl (fun acc x => if memNat acc x then acc else acc ++ [x]) []

def listNodupB (xs : List ℕ) : Bool :=
  (xs.foldr (fun x p => (!memNat p.2 x && p.1, x :: p.2)) (true, [])).1

lemma mem_dedup_aux (acc xs : List ℕ) (y : ℕ) :
    y ∈ xs.foldl (fun a x => if memNat a x then a else a ++ [x]) acc ↔ y ∈ acc ∨ y ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hc : memNat acc x = true
    · have hx : x ∈ acc := (memNat_eq_true acc x).mp hc
      simp only [hc, ite_true]
      constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
      · rintro (h | rfl | h); exact Or.inl h; exact Or.inl hx; exact Or.inr h
    · simp only [hc, Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton]
      tauto

lemma mem_dedup (xs : List ℕ) (y : ℕ) : y ∈ dedup xs ↔ y ∈ xs := by
  simpa [dedup] using mem_dedup_aux [] xs y

lemma nodup_dedup_aux (acc xs : List ℕ) (hacc : acc.Nodup) :
    (xs.foldl (fun a x => if memNat a x then a else a ++ [x]) acc).Nodup := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases hc : memNat acc x = true
    · simp only [hc, ite_true]; exact ih acc hacc
    · simp only [hc, Bool.false_eq_true, ite_false]
      apply ih
      rw [List.nodup_append]
      refine ⟨hacc, List.nodup_singleton x, fun a ha b hb => ?_⟩
      simp at hb; subst hb
      intro heq; subst heq
      exact hc ((memNat_eq_true acc a).mpr ha)

lemma nodup_dedup (xs : List ℕ) : (dedup xs).Nodup :=
  nodup_dedup_aux [] xs List.nodup_nil

lemma listNodupB_snd (xs : List ℕ) :
    (xs.foldr (fun x p => (!memNat p.2 x && p.1, x :: p.2)) (true, [])).2 = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.foldr_cons, ih]

lemma listNodupB_eq_true (xs : List ℕ) : listNodupB xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [listNodupB]
  | cons x xs ih =>
    unfold listNodupB at ih ⊢
    simp only [List.foldr_cons, listNodupB_snd, Bool.and_eq_true, Bool.not_eq_true',
      List.nodup_cons, memNat_eq_false]
    rw [ih]

def atomListVars (as : List RawAtom) : List ℕ :=
  dedup (as.flatMap Prod.snd)

def rBodyVars (r : RawRule) : List ℕ := atomListVars r.1
def rHeadVars (r : RawRule) : List ℕ := atomListVars r.2
def rExistVars (r : RawRule) : List ℕ := (rHeadVars r).filter (fun x => !memNat (rBodyVars r) x)
def rBodyOnlyVars (r : RawRule) : List ℕ := (rBodyVars r).filter (fun x => !memNat (rHeadVars r) x)

def allRawAtoms (k : ℕ) (arities : List ℕ) : List RawAtom :=
  (List.range arities.length).flatMap (fun rel =>
    (allTuples k (arities.getD rel 0)).map (fun args => (rel, args)))

def firingExistNodup (r : RawRule) (hSlots : List ℕ) : Bool :=
  let hv := rHeadVars r
  listNodupB ((rExistVars r).map (fun x => hSlots.getD (idxOfNat hv x) 0))

def allRawFirings (k : ℕ) (rules : List RawRule) : List (ℕ × ℕ × List ℕ) :=
  (List.range k).flatMap (fun evS =>
    (List.range rules.length).flatMap (fun rIdx =>
      let r := rules.getD rIdx ([], [])
      ((allTuples k (rHeadVars r).length).filter (firingExistNodup r)).map
        (fun hSlots => (evS, rIdx, hSlots))))

-- Tree code bijection ℕ ≃ List Bool with parent (j - 1) / 2 < j.
def treeCode : List Bool → ℕ
  | [] => 0
  | w =>
    match hrev : w.reverse with
    | [] => 0
    | b :: rev => 2 * treeCode rev.reverse + if b = false then 1 else 2
termination_by w => w.length
decreasing_by
  have : rev.reverse.length = rev.length := List.length_reverse
  have hlen : w.length = (b :: rev).length := by
    rw [← List.length_reverse (as := w), hrev]
  simp at hlen; omega

lemma treeCode_nil : treeCode [] = 0 := by simp [treeCode]

lemma treeCode_append_false (w : List Bool) :
    treeCode (w ++ [false]) = 2 * treeCode w + 1 := by
  have hne : w ++ [false] ≠ [] := by simp
  conv_lhs => unfold treeCode
  cases h : w ++ [false] with
  | nil => exact absurd h hne
  | cons a l =>
    have hrev : (a :: l).reverse = false :: w.reverse := by rw [← h]; simp
    dsimp only
    split
    · next h0 => rw [hrev] at h0; cases h0
    · next b rev h0 => rw [hrev] at h0; injection h0 with hb hr; subst hb; subst hr; simp

lemma treeCode_append_true (w : List Bool) :
    treeCode (w ++ [true]) = 2 * treeCode w + 2 := by
  have hne : w ++ [true] ≠ [] := by simp
  conv_lhs => unfold treeCode
  cases h : w ++ [true] with
  | nil => exact absurd h hne
  | cons a l =>
    have hrev : (a :: l).reverse = true :: w.reverse := by rw [← h]; simp
    dsimp only
    split
    · next h0 => rw [hrev] at h0; cases h0
    · next b rev h0 => rw [hrev] at h0; injection h0 with hb hr; subst hb; subst hr; simp

def treeUncode : ℕ → List Bool
  | 0 => []
  | n + 1 => treeUncode (n / 2) ++ [decide (n % 2 = 1)]
termination_by n => n
decreasing_by omega

lemma treeUncode_treeCode (w : List Bool) : treeUncode (treeCode w) = w := by
  induction w using List.reverseRecOn with
  | nil => simp [treeCode_nil, treeUncode]
  | append_singleton u b ih =>
    cases b
    · rw [treeCode_append_false]
      unfold treeUncode
      have hdiv : (2 * treeCode u) / 2 = treeCode u := by omega
      simp [hdiv, ih]
    · rw [treeCode_append_true]
      have heq : 2 * treeCode u + 2 = (2 * treeCode u + 1) + 1 := by omega
      rw [heq]
      unfold treeUncode
      have hdiv : (2 * treeCode u + 1) / 2 = treeCode u := by omega
      have hmod : (2 * treeCode u + 1) % 2 = 1 := by omega
      simp [hdiv, hmod, ih]

lemma treeCode_treeUncode (n : ℕ) : treeCode (treeUncode n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [treeUncode, treeCode_nil]
    | succ m =>
      unfold treeUncode
      by_cases hmod : m % 2 = 1
      · simp only [hmod, decide_true]
        rw [treeCode_append_true, ih (m / 2) (by omega)]
        omega
      · simp only [hmod, decide_false]
        rw [treeCode_append_false, ih (m / 2) (by omega)]
        omega

lemma treeCode_prefix_le {u v : List Bool} (h : u <+: v) : treeCode u ≤ treeCode v := by
  obtain ⟨suf, rfl⟩ := h
  induction suf using List.reverseRecOn with
  | nil => simp
  | append_singleton s b ih =>
    rw [← List.append_assoc]
    cases b
    · rw [treeCode_append_false]; omega
    · rw [treeCode_append_true]; omega

-- Slot-tree model abstraction directly corresponding to our MSO predicates!
structure SlotModel (k : ℕ) (raw : RawRuleSet) where
  pres : ℕ → List Bool → Bool
  keep : ℕ → List Bool → Bool
  kind : ℕ → List Bool → Bool
  edge : ℕ → ℕ → List Bool → Bool
  dAtom : ℕ → List Bool → Bool
  fire : ℕ → List Bool → Bool

def SlotModel.born {k raw} (M : SlotModel k raw) (s : ℕ) (u : List Bool) : Prop :=
  M.pres s u = true ∧ M.keep s u = false

def SlotModel.birthOf {k raw} (M : SlotModel k raw) (s : ℕ) (u w : List Bool) : Prop :=
  M.born s u ∧ u <+: w ∧ ∀ z, u <+: z → u ≠ z → z <+: w → M.keep s z = true

def SlotModel.directE {k raw} (M : SlotModel k raw) (s₁ : ℕ) (u₁ : List Bool)
    (s₂ : ℕ) (u₂ : List Bool) : Prop :=
  s₁ < k ∧ s₂ < k ∧ ∃ w, M.birthOf s₁ u₁ w ∧ M.birthOf s₂ u₂ w ∧ M.edge s₁ s₂ w = true

def SlotModel.Valid {k raw} (M : SlotModel k raw) : Prop :=
  let atoms := allRawAtoms k raw.1
  let firings := allRawFirings k raw.2
  -- Structural
  (∀ s < k, M.keep s [] = false) ∧
  (∀ s < k, ∀ w, M.keep s w = true → M.pres s w = true) ∧
  (∀ s < k, ∀ w (b : Bool), M.keep s (w ++ [b]) = true →
    M.pres s w = true ∧ M.kind s w = M.kind s (w ++ [b])) ∧
  (∀ aIdx < atoms.length, ∀ w, M.dAtom aIdx w = true →
    ∀ s ∈ (atoms.getD aIdx (0, [])).2, M.pres s w = true ∧ M.kind s w = false) ∧
  (∀ s₁ < k, ∀ s₂ < k, ∀ w, M.edge s₁ s₂ w = true →
    M.pres s₁ w = true ∧ M.kind s₁ w = true ∧ M.pres s₂ w = true ∧ M.kind s₂ w = true) ∧
  (∀ fIdx < firings.length, ∀ w, M.fire fIdx w = true →
    let f := firings.getD fIdx (0, 0, [])
    M.pres f.1 w = true ∧ M.kind f.1 w = true ∧
    ∀ s ∈ f.2.2, M.pres s w = true ∧ M.kind s w = false) ∧
  -- D finite
  (∀ aIdx < atoms.length, Set.Finite {w | M.dAtom aIdx w = true}) ∧
  -- Infinitely many events
  (∃ s < k, Set.Infinite {u | M.born s u ∧ M.kind s u = true}) ∧
  -- Every event fires at a unique (w, fIdx)
  (∀ s < k, ∀ u, M.born s u → M.kind s u = true →
    (∃ w, ∃ fIdx < firings.length, (firings.getD fIdx (0, 0, [])).1 = s ∧
      M.birthOf s u w ∧ M.fire fIdx w = true) ∧
    (∀ w₁ w₂, ∀ f₁ < firings.length, ∀ f₂ < firings.length,
      (firings.getD f₁ (0, 0, [])).1 = s → (firings.getD f₂ (0, 0, [])).1 = s →
      M.birthOf s u w₁ → M.birthOf s u w₂ →
      M.fire f₁ w₁ = true → M.fire f₂ w₂ = true → w₁ = w₂ ∧ f₁ = f₂)) ∧
  -- Reachability on (s, u) pairs
  let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop :=
    fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
  (∀ s < k, ∀ u, M.born s u → M.kind s u = true → ¬ Relation.TransGen Erel (s, u) (s, u)) ∧
  (∀ s < k, ∀ u, M.born s u → M.kind s u = true →
    ∀ s' < k, Set.Finite {v | M.born s' v ∧ M.kind s' v = true ∧
      Relation.TransGen Erel (s', v) (s, u)}) ∧
  -- Atom membership helpers in terms of value-birth pairs (s, u)
  let inD := fun (rel : ℕ) (vals : List (ℕ × List Bool)) =>
    ∃ w, ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧
      (atoms.getD aIdx (0, [])).1 = rel ∧
      (atoms.getD aIdx (0, [])).2.length = vals.length ∧
      ∀ j < vals.length,
        (atoms.getD aIdx (0, [])).2.getD j 0 = (vals.getD j (0, [])).1 ∧
        M.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w
  let inF := fun (ev : ℕ × List Bool) (rel : ℕ) (vals : List (ℕ × List Bool)) =>
    ∃ w, M.birthOf ev.1 ev.2 w ∧ ∃ fIdx < firings.length,
      M.fire fIdx w = true ∧ (firings.getD fIdx (0, 0, [])).1 = ev.1 ∧
      let f := firings.getD fIdx (0, 0, [])
      let r := raw.2.getD f.2.1 ([], [])
      let hv := rHeadVars r
      ∃ b ∈ r.2, b.1 = rel ∧ b.2.length = vals.length ∧
        ∀ j < vals.length,
          let x := b.2.getD j 0
          let pos := idxOfNat hv x
          f.2.2.getD pos 0 = (vals.getD j (0, [])).1 ∧
          M.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w
  let inInst := fun (P : (ℕ × List Bool) → Prop) (rel : ℕ) (vals : List (ℕ × List Bool)) =>
    inD rel vals ∨ ∃ evS < k, ∃ evU, M.born evS evU ∧ M.kind evS evU = true ∧
      P (evS, evU) ∧ inF (evS, evU) rel vals
  let occInInst := fun (P : (ℕ × List Bool) → Prop) (val : ℕ × List Bool) =>
    (∃ w, M.birthOf val.1 val.2 w ∧ ∃ aIdx < atoms.length,
      M.dAtom aIdx w = true ∧ val.1 ∈ (atoms.getD aIdx (0, [])).2) ∨
    (∃ evS < k, ∃ evU, M.born evS evU ∧ M.kind evS evU = true ∧ P (evS, evU) ∧
      ∃ w, M.birthOf evS evU w ∧ M.birthOf val.1 val.2 w ∧
      ∃ fIdx < firings.length, M.fire fIdx w = true ∧
        (firings.getD fIdx (0, 0, [])).1 = evS ∧ val.1 ∈ (firings.getD fIdx (0, 0, [])).2.2)
  -- Firing condition
  (∀ fIdx < firings.length, ∀ w, M.fire fIdx w = true →
    let f := firings.getD fIdx (0, 0, [])
    let r := raw.2.getD f.2.1 ([], [])
    let hv := rHeadVars r
    ∃ evU, M.birthOf f.1 evU w ∧
    ∃ hBirths : List (ℕ × List Bool), hBirths.length = hv.length ∧
      (∀ j < hv.length, (hBirths.getD j (0, [])).1 = f.2.2.getD j 0 ∧
        M.birthOf (f.2.2.getD j 0) (hBirths.getD j (0, [])).2 w) ∧
      let evalHead := fun x => hBirths.getD (idxOfNat hv x) (0, [])
      -- Body matched in L = TransGen Erel · (f.1, evU)
      (∃ bOnly : List (ℕ × List Bool), bOnly.length = (rBodyOnlyVars r).length ∧
        (∀ j < bOnly.length, (bOnly.getD j (0, [])).1 < k ∧
          M.born (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 ∧
          M.kind (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 = false) ∧
        let evalB := fun x =>
          if memNat (rBodyOnlyVars r) x then bOnly.getD (idxOfNat (rBodyOnlyVars r) x) (0, [])
          else evalHead x
        ∀ a ∈ r.1, inInst (fun ev => Relation.TransGen Erel ev (f.1, evU)) a.1 (a.2.map evalB)) ∧
      -- Head NOT satisfied in U = ¬ ReflTransGen Erel (f.1, evU) ·
      (¬ ∃ exVals : List (ℕ × List Bool), exVals.length = (rExistVars r).length ∧
        (∀ j < exVals.length, (exVals.getD j (0, [])).1 < k ∧
          M.born (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 ∧
          M.kind (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 = false) ∧
        let evalU := fun x =>
          if memNat (rExistVars r) x then exVals.getD (idxOfNat (rExistVars r) x) (0, [])
          else evalHead x
        ∀ b ∈ r.2, inInst (fun ev => ¬ Relation.ReflTransGen Erel (f.1, evU) ev) b.1 (b.2.map evalU)) ∧
      -- Fresh existential head variables do not occur in U
      (∀ x ∈ rExistVars r, ¬ occInInst (fun ev => ¬ Relation.ReflTransGen Erel (f.1, evU) ev) (evalHead x))) ∧
  -- Model condition
  (∀ rIdx < raw.2.length,
    let r := raw.2.getD rIdx ([], [])
    ∀ bVals : List (ℕ × List Bool), bVals.length = (rBodyVars r).length →
      (∀ j < bVals.length, (bVals.getD j (0, [])).1 < k ∧
        M.born (bVals.getD j (0, [])).1 (bVals.getD j (0, [])).2 ∧
        M.kind (bVals.getD j (0, [])).1 (bVals.getD j (0, [])).2 = false) →
      let evalB := fun x => bVals.getD (idxOfNat (rBodyVars r) x) (0, [])
      (∀ a ∈ r.1, inInst (fun _ => True) a.1 (a.2.map evalB)) →
      ∃ exVals : List (ℕ × List Bool), exVals.length = (rExistVars r).length ∧
        (∀ j < exVals.length, (exVals.getD j (0, [])).1 < k ∧
          M.born (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 ∧
          M.kind (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 = false) ∧
        let evalH := fun x =>
          if memNat (rExistVars r) x then exVals.getD (idxOfNat (rExistVars r) x) (0, [])
          else evalB x
        ∀ b ∈ r.2, inInst (fun _ => True) b.1 (b.2.map evalH))

/-! Part 4: Equivalence between H3Target and SlotModel.Valid -/

def H3Target (rs : RuleSet) (k : ℕ) : Prop :=
  ∃ (D : Finset (Atom rs.numRels rs.arity)) (F : ℕ → Set (Atom rs.numRels rs.arity)) (E : ℕ → ℕ → Prop),
  let A := fun P => (D : Set _) ∪ {a | ∃ j, P j ∧ a ∈ F j}
  let T := A (fun _ => True)
  (∃ (B : ℕ → Finset ℕ) (p : ℕ → ℕ), (∀ i, (B i).card ≤ k) ∧
    (∀ i j, i < j → p j < j ∧ B i ∩ B j ⊆ B (p j)) ∧ (∀ a ∈ D, ∃ t, ∀ x ∈ atomVars a, 2*x ∈ B t) ∧
    (∀ i, ∃ t, 2*i+1 ∈ B t ∧ ∀ a ∈ F i, ∀ x ∈ atomVars a, 2*x ∈ B t) ∧
    ∀ i j, E i j → ∃ t, 2*i+1 ∈ B t ∧ 2*j+1 ∈ B t) ∧
  (∀ i, ¬ Relation.TransGen E i i) ∧ (∀ i, Set.Finite {j | Relation.TransGen E j i}) ∧
  (∀ i, let U := A (fun j => ¬ Relation.ReflTransGen E i j); ∃ r ∈ rs.rules, ∃ h,
    (∀ a ∈ r.body, applyAtom h a ∈ A (fun j => Relation.TransGen E j i)) ∧ ¬ TriggerSatisfied U r h ∧
    F i = applyAtom h '' {b | b ∈ r.head} ∧ Set.InjOn h {x | x ∉ bodyVars r} ∧
    ∀ b ∈ r.head, ∀ x ∈ atomVars b, x ∉ bodyVars r → ∀ a ∈ U, h x ∉ atomVars a) ∧
  ∀ r ∈ rs.rules, ∀ h, (∀ a ∈ r.body, applyAtom h a ∈ T) → TriggerSatisfied T r h

def toRawAtom {rs : RuleSet} (a : Atom rs.numRels rs.arity) : RawAtom :=
  (a.rel.val, List.ofFn a.args)

def toRawRule {rs : RuleSet} (r : TGD rs.numRels rs.arity) : RawRule :=
  (r.body.map toRawAtom, r.head.map toRawAtom)

lemma toRaw_eq (rs : RuleSet) :
    toRaw rs = (List.ofFn rs.arity, rs.rules.map toRawRule) := rfl

lemma toRaw_rules_getD (rs : RuleSet) {rIdx : ℕ} (h : rIdx < rs.rules.length) :
    (toRaw rs).2.getD rIdx ([], []) = toRawRule (rs.rules[rIdx]'h) := by
  simp [toRaw_eq, List.getD_eq_getElem?_getD, h]

lemma prefix_or_prefix_of_prefix {α : Type} {u v w : List α} (hu : u <+: w) (hv : v <+: w) :
    u <+: v ∨ v <+: u := by
  induction u generalizing v w with
  | nil => left; exact List.nil_prefix
  | cons a us ih =>
    cases v with
    | nil => right; exact List.nil_prefix
    | cons b vs =>
      cases w with
      | nil => obtain ⟨t, ht⟩ := hu; simp at ht
      | cons c ws =>
        obtain ⟨t1, ht1⟩ := hu; obtain ⟨t2, ht2⟩ := hv
        simp only [List.cons_append, List.cons.injEq] at ht1 ht2
        obtain ⟨rfl, ht1'⟩ := ht1; obtain ⟨rfl, ht2'⟩ := ht2
        rcases ih ⟨t1, ht1'⟩ ⟨t2, ht2'⟩ with h1 | h2
        · left; exact List.cons_prefix_cons.mpr ⟨rfl, h1⟩
        · right; exact List.cons_prefix_cons.mpr ⟨rfl, h2⟩

lemma prefix_antisymm {α : Type} {u v : List α} (h1 : u <+: v) (h2 : v <+: u) : u = v := by
  obtain ⟨s, rfl⟩ := h1
  have hle := h2.length_le
  simp only [List.length_append] at hle
  have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp [hs]

lemma nat_find_congr {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    (hp : ∃ n, p n) (hq : ∃ n, q n) (h : ∀ n, p n ↔ q n) :
    Nat.find hp = Nat.find hq :=
  le_antisymm (Nat.find_min' hp ((h _).mpr (Nat.find_spec hq)))
    (Nat.find_min' hq ((h _).mp (Nat.find_spec hp)))

lemma mem_atomListVars (as : List RawAtom) (x : ℕ) :
    x ∈ atomListVars as ↔ ∃ a ∈ as, x ∈ a.2 := by
  simp [atomListVars, mem_dedup, List.mem_flatMap]

lemma nodup_rBodyVars (r : RawRule) : (rBodyVars r).Nodup := nodup_dedup _
lemma nodup_rHeadVars (r : RawRule) : (rHeadVars r).Nodup := nodup_dedup _
lemma nodup_rExistVars (r : RawRule) : (rExistVars r).Nodup :=
  (nodup_rHeadVars r).filter _
lemma nodup_rBodyOnlyVars (r : RawRule) : (rBodyOnlyVars r).Nodup :=
  (nodup_rBodyVars r).filter _

lemma mem_toRawAtom_args {rs : RuleSet} (a : Atom rs.numRels rs.arity) (x : ℕ) :
    x ∈ (toRawAtom a).2 ↔ x ∈ atomVars a := by
  simp [toRawAtom, atomVars, List.mem_ofFn]

lemma mem_rBodyVars_toRaw {rs : RuleSet} (r : TGD rs.numRels rs.arity) (x : ℕ) :
    x ∈ rBodyVars (toRawRule r) ↔ x ∈ bodyVars r := by
  simp only [rBodyVars, toRawRule, mem_atomListVars, List.mem_map, bodyVars]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
    exact ⟨a, ha, (mem_toRawAtom_args a x).mp hx⟩
  · rintro ⟨a, ha, hx⟩
    exact ⟨toRawAtom a, ⟨a, ha, rfl⟩, (mem_toRawAtom_args a x).mpr hx⟩

lemma mem_rHeadVars_toRaw {rs : RuleSet} (r : TGD rs.numRels rs.arity) (x : ℕ) :
    x ∈ rHeadVars (toRawRule r) ↔ ∃ b ∈ r.head, x ∈ atomVars b := by
  simp only [rHeadVars, toRawRule, mem_atomListVars, List.mem_map]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, hx⟩
    exact ⟨b, hb, (mem_toRawAtom_args b x).mp hx⟩
  · rintro ⟨b, hb, hx⟩
    exact ⟨toRawAtom b, ⟨b, hb, rfl⟩, (mem_toRawAtom_args b x).mpr hx⟩

lemma mem_rExistVars_toRaw {rs : RuleSet} (r : TGD rs.numRels rs.arity) (x : ℕ) :
    x ∈ rExistVars (toRawRule r) ↔ (∃ b ∈ r.head, x ∈ atomVars b) ∧ x ∉ bodyVars r := by
  simp only [rExistVars, List.mem_filter, Bool.not_eq_true', memNat_eq_false,
    mem_rHeadVars_toRaw, mem_rBodyVars_toRaw]

lemma mem_rBodyOnlyVars_toRaw {rs : RuleSet} (r : TGD rs.numRels rs.arity) (x : ℕ) :
    x ∈ rBodyOnlyVars (toRawRule r) ↔ x ∈ bodyVars r ∧ ¬ ∃ b ∈ r.head, x ∈ atomVars b := by
  simp only [rBodyOnlyVars, List.mem_filter, Bool.not_eq_true', memNat_eq_false,
    mem_rBodyVars_toRaw, mem_rHeadVars_toRaw]

lemma mem_allRawAtoms (k : ℕ) (arities : List ℕ) (a : RawAtom) :
    a ∈ allRawAtoms k arities ↔
      a.1 < arities.length ∧ a.2.length = arities.getD a.1 0 ∧ ∀ s ∈ a.2, s < k := by
  simp only [allRawAtoms, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨rel, hrel, args, hargs, rfl⟩
    obtain ⟨hl, hall⟩ := (mem_allTuples k _ args).mp hargs
    exact ⟨hrel, hl, hall⟩
  · rintro ⟨hrel, hl, hall⟩
    exact ⟨a.1, hrel, a.2, (mem_allTuples k _ a.2).mpr ⟨hl, hall⟩, rfl⟩

lemma firingExistNodup_iff (r : RawRule) (hSlots : List ℕ) :
    firingExistNodup r hSlots = true ↔
      ∀ x ∈ rExistVars r, ∀ y ∈ rExistVars r,
        hSlots.getD (idxOfNat (rHeadVars r) x) 0 = hSlots.getD (idxOfNat (rHeadVars r) y) 0 → x = y := by
  unfold firingExistNodup
  rw [listNodupB_eq_true, List.nodup_map_iff_inj_on (nodup_rExistVars r)]

lemma mem_allRawFirings (k : ℕ) (rules : List RawRule) (f : ℕ × ℕ × List ℕ) :
    f ∈ allRawFirings k rules ↔
      f.1 < k ∧ f.2.1 < rules.length ∧
      f.2.2.length = (rHeadVars (rules.getD f.2.1 ([], []))).length ∧
      (∀ s ∈ f.2.2, s < k) ∧
      firingExistNodup (rules.getD f.2.1 ([], [])) f.2.2 = true := by
  simp only [allRawFirings, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨evS, hev, rIdx, hr, hSlots, ⟨htup, hnd⟩, rfl⟩
    obtain ⟨hl, hall⟩ := (mem_allTuples k _ hSlots).mp htup
    exact ⟨hev, hr, hl, hall, hnd⟩
  · rintro ⟨hev, hr, hl, hall, hnd⟩
    exact ⟨f.1, hev, f.2.1, hr, f.2.2, ⟨(mem_allTuples k _ f.2.2).mpr ⟨hl, hall⟩, hnd⟩, rfl⟩

lemma getD_mem_of_lt {α : Type} (xs : List α) {i : ℕ} (hi : i < xs.length) (d : α) :
    xs.getD i d ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

lemma getD_of_lt {α : Type} (xs : List α) {i : ℕ} (hi : i < xs.length) (d : α) :
    xs.getD i d = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

lemma exists_idx_of_mem {α : Type} (xs : List α) {x : α} (hx : x ∈ xs) (d : α) :
    ∃ i < xs.length, xs.getD i d = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨i, hi, getD_of_lt xs hi d⟩

lemma getD_map {α β : Type} (f : α → β) (xs : List α) (i : ℕ) (d₁ : α) (d₂ : β)
    (hi : i < xs.length) :
    (xs.map f).getD i d₂ = f (xs.getD i d₁) := by
  rw [getD_of_lt (xs.map f) (by simpa using hi), getD_of_lt xs hi]
  simp

-- Binary tree embedding helpers for Part 4A
def stripTrueRev : List Bool → List Bool × ℕ
  | true :: r => let p := stripTrueRev r; (p.1, p.2 + 1)
  | r => (r.reverse, 0)

def stripTrue (w : List Bool) : List Bool × ℕ := stripTrueRev w.reverse

lemma stripTrueRev_spec (r : List Bool) :
    r.reverse = (stripTrueRev r).1 ++ List.replicate (stripTrueRev r).2 true := by
  induction r with
  | nil => simp [stripTrueRev]
  | cons b r ih =>
    cases b with
    | false => simp [stripTrueRev]
    | true =>
      simp only [stripTrueRev, List.reverse_cons, List.replicate_succ', ← List.append_assoc]
      rw [← ih]

lemma stripTrue_replicate (base : List Bool) (m : ℕ)
    (hb : base = [] ∨ ∃ u, base = u ++ [false]) :
    stripTrue (base ++ List.replicate m true) = (base, m) := by
  unfold stripTrue
  rw [List.reverse_append, List.reverse_replicate]
  induction m with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    rcases hb with rfl | ⟨u, rfl⟩
    · rfl
    · simp [stripTrueRev]
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, stripTrueRev, ih]

def childRank (p : ℕ → ℕ) (j : ℕ) : ℕ :=
  ((Finset.range j).filter (fun j' => j' > 0 ∧ p j' = p j)).card

def embedTree (p : ℕ → ℕ) (hp : ∀ j > 0, p j < j) : ℕ → List Bool
  | 0 => []
  | j + 1 => embedTree p hp (p (j + 1)) ++ List.replicate (childRank p (j + 1)) true ++ [false]
termination_by j => j
decreasing_by exact hp (j + 1) (Nat.succ_pos j)

lemma embedTree_zero (p : ℕ → ℕ) (hp : ∀ j > 0, p j < j) : embedTree p hp 0 = [] := by
  unfold embedTree; rfl

lemma embedTree_succ (p : ℕ → ℕ) (hp : ∀ j > 0, p j < j) (j : ℕ) :
    embedTree p hp (j + 1) =
      embedTree p hp (p (j + 1)) ++ List.replicate (childRank p (j + 1)) true ++ [false] := by
  conv_lhs => unfold embedTree

lemma embedTree_base (p : ℕ → ℕ) (hp : ∀ j > 0, p j < j) (t : ℕ) :
    embedTree p hp t = [] ∨ ∃ u, embedTree p hp t = u ++ [false] := by
  cases t with
  | zero => left; exact embedTree_zero p hp
  | succ j => right; exact ⟨_, embedTree_succ p hp j⟩

lemma embedTree_inj (p : ℕ → ℕ) (hp : ∀ j > 0, p j < j) :
    Function.Injective (embedTree p hp) := by
  intro a b
  induction hsum : a + b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    intro hab
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b' =>
        rw [embedTree_zero, embedTree_succ] at hab
        exact absurd (congrArg List.length hab) (by simp)
    | succ a' =>
      cases b with
      | zero =>
        rw [embedTree_zero, embedTree_succ] at hab
        exact absurd (congrArg List.length hab) (by simp)
      | succ b' =>
        rw [embedTree_succ, embedTree_succ] at hab
        have h1 : embedTree p hp (p (a' + 1)) ++ List.replicate (childRank p (a' + 1)) true =
            embedTree p hp (p (b' + 1)) ++ List.replicate (childRank p (b' + 1)) true :=
          List.append_inj_left' hab rfl
        have hst := congrArg stripTrue h1
        rw [stripTrue_replicate _ _ (embedTree_base p hp _),
          stripTrue_replicate _ _ (embedTree_base p hp _)] at hst
        have hp_eq : p (a' + 1) = p (b' + 1) := by
          have ha_lt := hp (a' + 1) (Nat.succ_pos a')
          have hb_lt := hp (b' + 1) (Nat.succ_pos b')
          exact ih (p (a' + 1) + p (b' + 1)) (by omega) rfl (Prod.mk.inj hst).1
        have hr_eq : childRank p (a' + 1) = childRank p (b' + 1) := (Prod.mk.inj hst).2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsub : (Finset.range (a' + 1)).filter (fun j' => j' > 0 ∧ p j' = p (a' + 1)) ⊂
              (Finset.range (b' + 1)).filter (fun j' => j' > 0 ∧ p j' = p (b' + 1)) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx => ?_, fun heq => ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
              exact ⟨by omega, hx.2.1, hx.2.2.trans hp_eq⟩
            · have hm : a' + 1 ∈ (Finset.range (b' + 1)).filter (fun j' => j' > 0 ∧ p j' = p (b' + 1)) := by
                simp [hlt, hp_eq]
              rw [← heq] at hm
              simp at hm
          exact absurd hr_eq (ne_of_lt (Finset.card_lt_card hsub))
        · have hsub : (Finset.range (b' + 1)).filter (fun j' => j' > 0 ∧ p j' = p (b' + 1)) ⊂
              (Finset.range (a' + 1)).filter (fun j' => j' > 0 ∧ p j' = p (a' + 1)) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx => ?_, fun heq => ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
              exact ⟨by omega, hx.2.1, hx.2.2.trans hp_eq.symm⟩
            · have hm : b' + 1 ∈ (Finset.range (a' + 1)).filter (fun j' => j' > 0 ∧ p j' = p (a' + 1)) := by
                simp [hgt, hp_eq]
              rw [← heq] at hm
              simp at hm
          exact absurd hr_eq.symm (ne_of_lt (Finset.card_lt_card hsub))

lemma embedTree_spine_inj (p : ℕ → ℕ) (hp : ∀ j > 0, p j < j)
    {t₁ t₂ m₁ m₂ : ℕ}
    (h : embedTree p hp t₁ ++ List.replicate m₁ true =
         embedTree p hp t₂ ++ List.replicate m₂ true) :
    t₁ = t₂ ∧ m₁ = m₂ := by
  have hst := congrArg stripTrue h
  rw [stripTrue_replicate _ _ (embedTree_base p hp _),
    stripTrue_replicate _ _ (embedTree_base p hp _)] at hst
  exact ⟨embedTree_inj p hp (Prod.mk.inj hst).1, (Prod.mk.inj hst).2⟩

-- Slot assignment step preserving kept elements in the same slot
noncomputable def slotStep (k : ℕ) (S : Finset ℕ) (hS : S.card ≤ k)
    (prev : Fin k → Option ℕ)
    (hprev : ∀ s₁ s₂ x, prev s₁ = some x → prev s₂ = some x → s₁ = s₂) :
    { f : Fin k → Option ℕ //
      (∀ s₁ s₂ x, f s₁ = some x → f s₂ = some x → s₁ = s₂) ∧
      (∀ x, (∃ s, f s = some x) ↔ x ∈ S) ∧
      (∀ s x, prev s = some x → x ∈ S → f s = some x) } := by
  classical
  let kept : Finset (Fin k) := Finset.univ.filter (fun s => ∃ x ∈ S, prev s = some x)
  let free : Finset (Fin k) := Finset.univ \ kept
  let oldE : Finset ℕ := S.filter (fun x => ∃ s : Fin k, prev s = some x)
  let newE : Finset ℕ := S.filter (fun x => ¬ ∃ s : Fin k, prev s = some x)
  have hcard_old : kept.card = oldE.card := by
    refine Finset.card_bij (fun s hs => (Finset.mem_filter.mp hs).2.choose) ?_ ?_ ?_
    · intro s hs
      have hspec := (Finset.mem_filter.mp hs).2.choose_spec
      exact Finset.mem_filter.mpr ⟨hspec.1, s, hspec.2⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 := (Finset.mem_filter.mp hs₁).2.choose_spec.2
      have h2 := (Finset.mem_filter.mp hs₂).2.choose_spec.2
      rw [heq] at h1
      exact hprev s₁ s₂ _ h1 h2
    · intro x hx
      obtain ⟨hxS, s, hs⟩ := Finset.mem_filter.mp hx
      have hsk : s ∈ kept := Finset.mem_filter.mpr ⟨Finset.mem_univ s, x, hxS, hs⟩
      refine ⟨s, hsk, ?_⟩
      have hsp := (Finset.mem_filter.mp hsk).2.choose_spec.2
      exact Option.some.inj (hsp.symm.trans hs)
  have hsum_S : oldE.card + newE.card = S.card := by
    have hdisj : Disjoint oldE newE := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : oldE ∪ newE = S := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, oldE, newE]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum_k : kept.card + free.card = k := by
    have hsub : kept ⊆ Finset.univ := Finset.subset_univ kept
    have := Finset.card_sdiff_of_subset hsub
    simp only [Finset.card_univ, Fintype.card_fin] at this
    have hle : kept.card ≤ k := by simpa [Fintype.card_fin] using Finset.card_le_univ kept
    dsimp only [free]
    omega
  have hnew_le : newE.card ≤ free.card := by omega
  let eFree : free ≃ Fin free.card := Finset.equivFin free
  let eNew : newE ≃ Fin newE.card := Finset.equivFin newE
  let f : Fin k → Option ℕ := fun s =>
    if hs : s ∈ kept then prev s
    else
      let idx := (eFree ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩⟩).val
      if hidx : idx < newE.card then some (eNew.symm ⟨idx, hidx⟩).val else none
  have hkept_val : ∀ s (hs : s ∈ kept), ∃ x ∈ S, f s = some x := by
    intro s hs
    obtain ⟨x, hxS, hpx⟩ := (Finset.mem_filter.mp hs).2
    exact ⟨x, hxS, by simp [f, hs, hpx]⟩
  have hfree_val : ∀ s (hs : s ∉ kept) x, f s = some x → x ∈ newE := by
    intro s hs x hx
    simp only [f, hs, dite_false] at hx
    split_ifs at hx with hidx
    · cases hx; exact (eNew.symm ⟨_, hidx⟩).2
  refine ⟨f, ?_, ?_, ?_⟩
  · intro s₁ s₂ x h1 h2
    by_cases hs1 : s₁ ∈ kept <;> by_cases hs2 : s₂ ∈ kept
    · simp only [f, hs1, hs2, dite_true] at h1 h2
      exact hprev s₁ s₂ x h1 h2
    · exfalso
      simp only [f, hs1, dite_true] at h1
      have hnew := hfree_val s₂ hs2 x h2
      exact (Finset.mem_filter.mp hnew).2 ⟨s₁, h1⟩
    · exfalso
      simp only [f, hs2, dite_true] at h2
      have hnew := hfree_val s₁ hs1 x h1
      exact (Finset.mem_filter.mp hnew).2 ⟨s₂, h2⟩
    · simp only [f, hs1, hs2, dite_false] at h1 h2
      split_ifs at h1 with hi1
      · split_ifs at h2 with hi2
        · have heq : (eNew.symm ⟨_, hi1⟩).val = (eNew.symm ⟨_, hi2⟩).val := Option.some.inj (h1.trans h2.symm)
          have hsub : eNew.symm ⟨_, hi1⟩ = eNew.symm ⟨_, hi2⟩ := Subtype.ext heq
          have hfin : (⟨(eFree ⟨s₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs1⟩⟩).val, hi1⟩ : Fin newE.card) =
              ⟨(eFree ⟨s₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs2⟩⟩).val, hi2⟩ := eNew.symm.injective hsub
          have hval : (eFree ⟨s₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs1⟩⟩).val =
              (eFree ⟨s₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs2⟩⟩).val :=
            congrArg (Fin.val : Fin newE.card → ℕ) hfin
          have hfr := eFree.injective (Fin.ext hval)
          exact congrArg Subtype.val hfr
  · intro x
    constructor
    · rintro ⟨s, hs⟩
      by_cases hsk : s ∈ kept
      · obtain ⟨y, hyS, hfy⟩ := hkept_val s hsk
        have : x = y := Option.some.inj (hs.symm.trans hfy)
        exact this ▸ hyS
      · exact (Finset.mem_filter.mp (hfree_val s hsk x hs)).1
    · intro hxS
      by_cases hold : ∃ s : Fin k, prev s = some x
      · obtain ⟨s, hs⟩ := hold
        have hsk : s ∈ kept := Finset.mem_filter.mpr ⟨Finset.mem_univ s, x, hxS, hs⟩
        exact ⟨s, by simp [f, hsk, hs]⟩
      · have hxnew : x ∈ newE := Finset.mem_filter.mpr ⟨hxS, hold⟩
        let idx := (eNew ⟨x, hxnew⟩).val
        have hidx_new : idx < newE.card := (eNew ⟨x, hxnew⟩).isLt
        have hidx_free : idx < free.card := lt_of_lt_of_le hidx_new hnew_le
        let sf := eFree.symm ⟨idx, hidx_free⟩
        have hsnk : sf.val ∉ kept := (Finset.mem_sdiff.mp sf.2).2
        refine ⟨sf.val, ?_⟩
        simp only [f, hsnk, dite_false]
        have heq_f : eFree ⟨sf.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsnk⟩⟩ = ⟨idx, hidx_free⟩ := by
          have : (⟨sf.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsnk⟩⟩ : free) = sf := Subtype.ext rfl
          rw [this]; exact eFree.apply_symm_apply _
        simp only [heq_f, hidx_new, dite_true]
        have : (⟨idx, hidx_new⟩ : Fin newE.card) = eNew ⟨x, hxnew⟩ := Fin.ext rfl
        rw [this, eNew.symm_apply_apply]
  · intro s x hps hxS
    have hsk : s ∈ kept := Finset.mem_filter.mpr ⟨Finset.mem_univ s, x, hxS, hps⟩
    simp [f, hsk, hps]

noncomputable def buildSlotMapRev (k : ℕ) (bag : List Bool → Finset ℕ) (hcard : ∀ w, (bag w).card ≤ k) :
    (r : List Bool) →
    { f : Fin k → Option ℕ //
      (∀ s₁ s₂ x, f s₁ = some x → f s₂ = some x → s₁ = s₂) ∧
      (∀ x, (∃ s, f s = some x) ↔ x ∈ bag r.reverse) }
  | [] =>
    let res := slotStep k (bag []) (hcard []) (fun _ => none) (fun _ _ _ h => by cases h)
    ⟨res.1, res.2.1, res.2.2.1⟩
  | b :: r =>
    let prev := buildSlotMapRev k bag hcard r
    let res := slotStep k (bag (r.reverse ++ [b])) (hcard _) prev.1 prev.2.1
    ⟨res.1, res.2.1, by simpa [List.reverse_cons] using res.2.2.1⟩

lemma buildSlotMapRev_keep (k : ℕ) (bag : List Bool → Finset ℕ) (hcard : ∀ w, (bag w).card ≤ k)
    (w : List Bool) (b : Bool) (s : Fin k) (x : ℕ)
    (hprev : (buildSlotMapRev k bag hcard w.reverse).1 s = some x)
    (hmem : x ∈ bag (w ++ [b])) :
    (buildSlotMapRev k bag hcard (w ++ [b]).reverse).1 s = some x := by
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  dsimp only [buildSlotMapRev]
  let res := slotStep k (bag (w.reverse.reverse ++ [b])) (hcard _)
    (buildSlotMapRev k bag hcard w.reverse).1 (buildSlotMapRev k bag hcard w.reverse).2.1
  have := res.2.2.2 s x hprev (by simpa using hmem)
  exact this

-- Helper: prefix induction step for reverse-growing words
lemma prefix_append_cases {u v : List Bool} {b : Bool} (h : u <+: v ++ [b]) :
    u <+: v ∨ u = v ++ [b] := by
  obtain ⟨s, hs⟩ := h
  cases s using List.reverseRecOn with
  | nil => right; simpa using hs
  | append_singleton s' c =>
    left
    rw [← List.append_assoc] at hs
    have h1 := List.append_inj_left' hs rfl
    exact ⟨s', h1⟩

lemma prefix_replicate_cases {u v : List Bool} {m : ℕ} (h : u <+: v ++ List.replicate m true) :
    u <+: v ∨ ∃ r ≤ m, u = v ++ List.replicate r true := by
  induction m generalizing u with
  | zero => left; simpa using h
  | succ m ih =>
    rw [List.replicate_succ', ← List.append_assoc] at h
    rcases prefix_append_cases h with h1 | rfl
    · rcases ih h1 with h2 | ⟨r, hr, rfl⟩
      · exact Or.inl h2
      · exact Or.inr ⟨r, Nat.le_succ_of_le hr, rfl⟩
    · exact Or.inr ⟨m + 1, le_refl _, by rw [List.replicate_succ', ← List.append_assoc]⟩

set_option maxHeartbeats 800000 in
lemma h3Target_to_slotModel {rs : RuleSet} {k : ℕ} (ht : H3Target rs k) :
    ∃ M : SlotModel k (toRaw rs), M.Valid := by
  classical
  obtain ⟨D, F, E, ⟨B, p, hcard, hpar, hD_cov, hF_cov, hE_cov⟩, hdag, hfin, hfire, hmodel⟩ := ht
  have hp : ∀ j > 0, p j < j := fun j hj => (hpar 0 j hj).1
  let emb : ℕ → List Bool := embedTree p hp
  let bag : List Bool → Finset ℕ := fun w =>
    if h : ∃ t m, w = emb t ++ List.replicate m true then B h.choose else ∅
  have hbag_emb : ∀ t m, bag (emb t ++ List.replicate m true) = B t := by
    intro t m
    have hex : ∃ t' m', emb t ++ List.replicate m true = emb t' ++ List.replicate m' true := ⟨t, m, rfl⟩
    simp only [bag, hex, dite_true]
    obtain ⟨m', hm'⟩ := hex.choose_spec
    have hteq := (embedTree_spine_inj p hp hm').1
    exact congrArg B hteq.symm
  have hbag0 : ∀ t, bag (emb t) = B t := fun t => by simpa using hbag_emb t 0
  have hbag_card : ∀ w, (bag w).card ≤ k := by
    intro w
    simp only [bag]
    split_ifs with h
    · exact hcard _
    · simp
  have hbag_in_B : ∀ w x, x ∈ bag w → ∃ t, x ∈ B t := by
    intro w x hx
    simp only [bag] at hx
    split_ifs at hx with h
    · exact ⟨h.choose, hx⟩
    · simp at hx
  -- Connectedness of {w | x ∈ bag w} rooted at emb (Nat.find ⟨t, hx⟩)
  have hconn_emb : ∀ x (hex : ∃ t, x ∈ B t),
      let t₀ := Nat.find hex
      ∀ t, x ∈ B t → emb t₀ <+: emb t ∧
        ∀ z, emb t₀ <+: z → z <+: emb t → x ∈ bag z := by
    intro x hex t₀ t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro hxt
      by_cases heq : t = t₀
      · subst heq
        refine ⟨List.prefix_refl _, fun z h1 h2 => ?_⟩
        have hz : z = emb t₀ := prefix_antisymm h2 h1
        rw [hz, hbag0]
        exact hxt
      · have hle : t₀ ≤ t := Nat.find_min' hex hxt
        have hlt : t₀ < t := lt_of_le_of_ne hle (Ne.symm heq)
        have ht0 : x ∈ B t₀ := Nat.find_spec hex
        have hpt_lt : p t < t := (hpar t₀ t hlt).1
        have hxpt : x ∈ B (p t) := (hpar t₀ t hlt).2 (Finset.mem_inter.mpr ⟨ht0, hxt⟩)
        obtain ⟨hpref, hmid⟩ := ih (p t) hpt_lt hxpt
        obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        have hemb_eq : emb (t' + 1) =
            emb (p (t' + 1)) ++ List.replicate (childRank p (t' + 1)) true ++ [false] :=
          embedTree_succ p hp t'
        refine ⟨?_, fun z hz1 hz2 => ?_⟩
        · rw [hemb_eq]
          exact hpref.trans ((List.prefix_append _ _).trans (List.prefix_append _ _))
        · rw [hemb_eq] at hz2
          rcases prefix_append_cases hz2 with h1 | rfl
          · rcases prefix_replicate_cases h1 with h2 | ⟨r, _, rfl⟩
            · exact hmid z hz1 h2
            · rw [hbag_emb]; exact hxpt
          · rw [← hemb_eq, hbag0]; exact hxt
  have hconn : ∀ x (hex : ∃ t, x ∈ B t),
      let t₀ := Nat.find hex
      ∀ w, x ∈ bag w → emb t₀ <+: w ∧
        ∀ z, emb t₀ <+: z → z <+: w → x ∈ bag z := by
    intro x hex t₀ w hxw
    have hw : ∃ t m, w = emb t ++ List.replicate m true := by
      by_contra hn; simp [bag, hn] at hxw
    obtain ⟨t, m, rfl⟩ := hw
    rw [hbag_emb] at hxw
    obtain ⟨hp1, hm1⟩ := hconn_emb x hex t hxw
    refine ⟨hp1.trans (List.prefix_append _ _), fun z hz1 hz2 => ?_⟩
    rcases prefix_replicate_cases hz2 with h2 | ⟨r, _, rfl⟩
    · exact hm1 z hz1 h2
    · rw [hbag_emb]; exact hxw
  let sm : List Bool → Fin k → Option ℕ := fun w => (buildSlotMapRev k bag hbag_card w.reverse).1
  have hsm_inj : ∀ w (s₁ s₂ : Fin k) x, sm w s₁ = some x → sm w s₂ = some x → s₁ = s₂ :=
    fun w => (buildSlotMapRev k bag hbag_card w.reverse).2.1
  have hsm_mem : ∀ w x, (∃ s : Fin k, sm w s = some x) ↔ x ∈ bag w := by
    intro w x
    simpa [sm] using (buildSlotMapRev k bag hbag_card w.reverse).2.2 x
  have hsm_keep : ∀ w b (s : Fin k) x, sm w s = some x → x ∈ bag (w ++ [b]) → sm (w ++ [b]) s = some x :=
    buildSlotMapRev_keep k bag hbag_card
  -- Witness choices for D atoms and firing events
  let raw := toRaw rs
  let atoms := allRawAtoms k raw.1
  let firings := allRawFirings k raw.2
  have hd_w : ∀ a : Atom rs.numRels rs.arity, a ∈ D →
      ∃ t, ∀ x ∈ atomVars a, 2 * x ∈ B t := hD_cov
  -- For each a ∈ D, choose witness node wD a and atom index aIdxD a
  have hD_ex : ∀ a : Atom rs.numRels rs.arity, a ∈ D →
      ∃ (w : List Bool) (aIdx : ℕ), aIdx < atoms.length ∧
        (atoms.getD aIdx (0, [])).1 = a.rel.val ∧
        (atoms.getD aIdx (0, [])).2.length = rs.arity a.rel ∧
        ∀ j (hj : j < rs.arity a.rel),
          ∃ hs : (atoms.getD aIdx (0, [])).2.getD j 0 < k,
            sm w ⟨_, hs⟩ = some (2 * a.args ⟨j, hj⟩) := by
    intro a ha
    obtain ⟨t, ht⟩ := hD_cov a ha
    let w := emb t
    have hbw : bag w = B t := by simpa [w] using hbag_emb t 0
    have hslot_arg : ∀ j : Fin (rs.arity a.rel), ∃ s : Fin k, sm w s = some (2 * a.args j) := by
      intro j
      exact (hsm_mem w _).mpr (hbw ▸ ht (a.args j) ⟨j, rfl⟩)
    let slots : List ℕ := List.ofFn (fun j : Fin (rs.arity a.rel) => (hslot_arg j).choose.val)
    have hmem_at : (a.rel.val, slots) ∈ atoms := by
      rw [mem_allRawAtoms]
      refine ⟨by simp [raw, toRaw, a.rel.isLt], ?_, ?_⟩
      · simp [raw, toRaw, slots, List.getD_eq_getElem?_getD, a.rel.isLt]
      · intro s hs
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
        exact (hslot_arg j).choose.isLt
    obtain ⟨aIdx, haIdx, hget⟩ := exists_idx_of_mem atoms hmem_at (0, [])
    refine ⟨w, aIdx, haIdx, by rw [hget], by rw [hget]; simp [slots], fun j hj => ?_⟩
    rw [hget]
    have hgj : slots.getD j 0 = (hslot_arg ⟨j, hj⟩).choose.val := by
      simp [slots, List.getD_eq_getElem?_getD, hj]
    refine ⟨by rw [hgj]; exact (hslot_arg ⟨j, hj⟩).choose.isLt, ?_⟩
    have hfe : (⟨slots.getD j 0, by rw [hgj]; exact (hslot_arg ⟨j, hj⟩).choose.isLt⟩ : Fin k) =
        (hslot_arg ⟨j, hj⟩).choose := Fin.ext hgj
    rw [hfe]
    exact (hslot_arg ⟨j, hj⟩).choose_spec
  -- For each event i : ℕ, choose witness rule rIdx, homomorphism h, node wF i, and firing index fIdxF i
  have hF_ex : ∀ i : ℕ,
      ∃ (rIdx : ℕ) (h : ℕ → ℕ) (w : List Bool) (fIdx : ℕ),
        rIdx < rs.rules.length ∧
        let r := rs.rules.getD rIdx ⟨[], []⟩
        let U := (D : Set _) ∪ {a | ∃ j, ¬ Relation.ReflTransGen E i j ∧ a ∈ F j}
        (∀ a ∈ r.body, applyAtom h a ∈ (D : Set _) ∪ {a | ∃ j, Relation.TransGen E j i ∧ a ∈ F j}) ∧
        ¬ TriggerSatisfied U r h ∧
        F i = applyAtom h '' {b | b ∈ r.head} ∧
        Set.InjOn h {x | x ∉ bodyVars r} ∧
        (∀ b ∈ r.head, ∀ x ∈ atomVars b, x ∉ bodyVars r → ∀ a ∈ U, h x ∉ atomVars a) ∧
        fIdx < firings.length ∧
        (firings.getD fIdx (0, 0, [])).2.1 = rIdx ∧
        (∃ hs : (firings.getD fIdx (0, 0, [])).1 < k, sm w ⟨_, hs⟩ = some (2 * i + 1)) ∧
        (firings.getD fIdx (0, 0, [])).2.2.length = (rHeadVars (toRawRule r)).length ∧
        ∀ j (hj : j < (rHeadVars (toRawRule r)).length),
          ∃ hs : (firings.getD fIdx (0, 0, [])).2.2.getD j 0 < k,
            sm w ⟨_, hs⟩ = some (2 * h ((rHeadVars (toRawRule r)).getD j 0)) := by
    intro i
    obtain ⟨r, hr_mem, h, hL, hU_nsat, hFi, hinj, hfresh⟩ := hfire i
    obtain ⟨rIdx, hrIdx, hr_eq⟩ := List.mem_iff_getElem.mp hr_mem
    subst hr_eq
    have hr_getD : rs.rules.getD rIdx ⟨[], []⟩ = rs.rules[rIdx]'hrIdx := getD_of_lt rs.rules hrIdx ⟨[], []⟩
    obtain ⟨t, ht_ev, ht_F⟩ := hF_cov i
    let w := emb t
    have hbw : bag w = B t := hbag0 t
    have hev_slot : ∃ s : Fin k, sm w s = some (2 * i + 1) := (hsm_mem w _).mpr (hbw ▸ ht_ev)
    let rr := toRawRule (rs.rules[rIdx]'hrIdx)
    have hvar_slot : ∀ j : Fin (rHeadVars rr).length,
        ∃ s : Fin k, sm w s = some (2 * h ((rHeadVars rr).getD j.val 0)) := by
      intro j
      have hmem_hv : (rHeadVars rr).getD j.val 0 ∈ rHeadVars rr := getD_mem_of_lt _ j.isLt 0
      obtain ⟨b, hb, hxb⟩ := (mem_rHeadVars_toRaw _ _).mp hmem_hv
      have hab : applyAtom h b ∈ F i := by rw [hFi]; exact ⟨b, hb, rfl⟩
      have hxab : h ((rHeadVars rr).getD j.val 0) ∈ atomVars (applyAtom h b) := by
        obtain ⟨idx, hidx⟩ := hxb
        exact ⟨idx, by simp [applyAtom, hidx]⟩
      exact (hsm_mem w _).mpr (hbw ▸ ht_F _ hab _ hxab)
    let hSlots : List ℕ := List.ofFn (fun j : Fin (rHeadVars rr).length => (hvar_slot j).choose.val)
    have hraw_get : raw.2.getD rIdx ([], []) = rr := toRaw_rules_getD rs hrIdx
    have hnodup : firingExistNodup rr hSlots = true := by
      rw [firingExistNodup_iff]
      intro x hx y hy heq
      have hxh : x ∈ rHeadVars rr := (List.mem_filter.mp hx).1
      have hyh : y ∈ rHeadVars rr := (List.mem_filter.mp hy).1
      have hix := idxOfNat_lt hxh
      have hiy := idxOfNat_lt hyh
      have hsx : hSlots.getD (idxOfNat (rHeadVars rr) x) 0 = (hvar_slot ⟨_, hix⟩).choose.val := by
        simp [hSlots, List.getD_eq_getElem?_getD, hix]
      have hsy : hSlots.getD (idxOfNat (rHeadVars rr) y) 0 = (hvar_slot ⟨_, hiy⟩).choose.val := by
        simp [hSlots, List.getD_eq_getElem?_getD, hiy]
      rw [hsx, hsy] at heq
      have hfin : (hvar_slot ⟨_, hix⟩).choose = (hvar_slot ⟨_, hiy⟩).choose := Fin.ext heq
      have h1 := (hvar_slot ⟨_, hix⟩).choose_spec
      have h2 := (hvar_slot ⟨_, hiy⟩).choose_spec
      rw [hfin] at h1
      have hval := Option.some.inj (h1.symm.trans h2)
      rw [getD_idxOfNat hxh, getD_idxOfNat hyh] at hval
      have hhxy : h x = h y := by omega
      exact hinj ((mem_rExistVars_toRaw _ x).mp hx).2 ((mem_rExistVars_toRaw _ y).mp hy).2 hhxy
    have hmem_f : (hev_slot.choose.val, rIdx, hSlots) ∈ firings := by
      rw [mem_allRawFirings]
      refine ⟨hev_slot.choose.isLt, by simp [raw, toRaw, hrIdx], ?_, ?_, ?_⟩
      · rw [hraw_get]; simp [hSlots]
      · intro s hs; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs; exact (hvar_slot j).choose.isLt
      · rw [hraw_get]; exact hnodup
    obtain ⟨fIdx, hfIdx, hget⟩ := exists_idx_of_mem firings hmem_f (0, 0, [])
    refine ⟨rIdx, h, w, fIdx, hrIdx, ?_⟩
    dsimp only
    rw [hr_getD]
    refine ⟨hL, hU_nsat, hFi, hinj, hfresh, hfIdx, by rw [hget], ?_, ?_, ?_⟩
    · rw [hget]; exact ⟨hev_slot.choose.isLt, hev_slot.choose_spec⟩
    · rw [hget]; simp [hSlots, rr]
    · intro j hj
      rw [hget]
      have hgj : hSlots.getD j 0 = (hvar_slot ⟨j, hj⟩).choose.val := by
        simp [hSlots, rr, List.getD_eq_getElem?_getD, hj]
      refine ⟨by rw [hgj]; exact (hvar_slot ⟨j, hj⟩).choose.isLt, ?_⟩
      have hfe : (⟨hSlots.getD j 0, by rw [hgj]; exact (hvar_slot ⟨j, hj⟩).choose.isLt⟩ : Fin k) =
          (hvar_slot ⟨j, hj⟩).choose := Fin.ext hgj
      rw [hfe]
      exact (hvar_slot ⟨j, hj⟩).choose_spec
  let wD : ∀ a ∈ D, List Bool := fun a ha => (hD_ex a ha).choose
  let aIdxD : ∀ a ∈ D, ℕ := fun a ha => (hD_ex a ha).choose_spec.choose
  let rIdxF : ℕ → ℕ := fun i => (hF_ex i).choose
  let hFunF : ℕ → (ℕ → ℕ) := fun i => (hF_ex i).choose_spec.choose
  let wF : ℕ → List Bool := fun i => (hF_ex i).choose_spec.choose_spec.choose
  let fIdxF : ℕ → ℕ := fun i => (hF_ex i).choose_spec.choose_spec.choose_spec.choose
  let M : SlotModel k raw := {
    pres := fun s w => if hs : s < k then (sm w ⟨s, hs⟩).isSome else false
    keep := fun s w =>
      if hs : s < k then
        match w.reverse with
        | [] => false
        | _ :: r => decide (sm r.reverse ⟨s, hs⟩ = sm w ⟨s, hs⟩ ∧ (sm w ⟨s, hs⟩).isSome)
      else false
    kind := fun s w =>
      if hs : s < k then
        match sm w ⟨s, hs⟩ with
        | some v => decide (v % 2 = 1)
        | none => false
      else false
    edge := fun s₁ s₂ w =>
      if h1 : s₁ < k then if h2 : s₂ < k then
        decide (∃ i j, sm w ⟨s₁, h1⟩ = some (2 * i + 1) ∧ sm w ⟨s₂, h2⟩ = some (2 * j + 1) ∧ E i j)
      else false else false
    dAtom := fun aIdx w => decide (∃ (a : Atom rs.numRels rs.arity) (ha : a ∈ D), w = wD a ha ∧ aIdx = aIdxD a ha)
    fire := fun fIdx w => decide (∃ i : ℕ, w = wF i ∧ fIdx = fIdxF i)
  }
  have hkeep_append : ∀ s (hs : s < k) (w : List Bool) (b : Bool),
      M.keep s (w ++ [b]) = decide (sm w ⟨s, hs⟩ = sm (w ++ [b]) ⟨s, hs⟩ ∧ (sm (w ++ [b]) ⟨s, hs⟩).isSome) := by
    intro s hs w b
    simp [M, hs, List.reverse_append]
  -- Fundamental birth characterization: M.birthOf s u w ↔ ∃ x, sm w s = some x ∧ u = emb (first bag of x)
  have hbirth_iff : ∀ s (hs : s < k) (u w : List Bool),
      M.birthOf s u w ↔ ∃ x, sm w ⟨s, hs⟩ = some x ∧
        ∃ (hex : ∃ t, x ∈ B t), u = emb (Nat.find hex) := by
    intro s hs u w
    constructor
    · rintro ⟨⟨hpres, hkeep_u⟩, hpref, hmid⟩
      simp only [M, hs, dite_true, Option.isSome_iff_exists] at hpres
      obtain ⟨x, hx_u⟩ := hpres
      have hsm_all : ∀ z, u <+: z → z <+: w → sm z ⟨s, hs⟩ = some x := by
        intro z h1 h2
        obtain ⟨suf, rfl⟩ := h1
        induction suf using List.reverseRecOn with
        | nil => simpa using hx_u
        | append_singleton suf' b ih =>
          rw [← List.append_assoc] at h2 ⊢
          have hprev := ih (List.prefix_append _ _ |>.trans h2)
          have hne : u ≠ u ++ suf' ++ [b] := by
            intro heq; have := congrArg List.length heq; simp at this
          have hkz := hmid (u ++ suf' ++ [b]) ((List.prefix_append u suf').trans (List.prefix_append _ _)) hne h2
          rw [hkeep_append s hs] at hkz
          have heq := (of_decide_eq_true hkz).1
          rw [← heq, hprev]
      have hx_w : sm w ⟨s, hs⟩ = some x := hsm_all w hpref (List.prefix_refl w)
      have hxb_u : x ∈ bag u := (hsm_mem u x).mp ⟨⟨s, hs⟩, hx_u⟩
      have hex : ∃ t, x ∈ B t := hbag_in_B u x hxb_u
      refine ⟨x, hx_w, hex, ?_⟩
      obtain ⟨hpref0, hmid0⟩ := hconn x hex u hxb_u
      by_contra hne
      cases u using List.reverseRecOn with
      | nil =>
        have hlen := hpref0.length_le
        have hnil : emb (Nat.find hex) = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        exact hne hnil.symm
      | append_singleton v b =>
        rcases prefix_append_cases hpref0 with hv | heq
        · have hxv : x ∈ bag v := hmid0 v hv (List.prefix_append v [b])
          obtain ⟨s', hs'⟩ := (hsm_mem v x).mpr hxv
          have hs'_u : sm (v ++ [b]) s' = some x := hsm_keep v b s' x hs' hxb_u
          have hseq : s' = ⟨s, hs⟩ := hsm_inj (v ++ [b]) s' ⟨s, hs⟩ x hs'_u hx_u
          rw [hseq] at hs'
          have hkt : M.keep s (v ++ [b]) = true := by
            rw [hkeep_append s hs]
            exact decide_eq_true ⟨hs'.trans hx_u.symm, by simp [hx_u]⟩
          rw [hkt] at hkeep_u
          exact absurd hkeep_u (by decide)
        · exact hne heq.symm
    · rintro ⟨x, hxw, hex, rfl⟩
      have hxb_w : x ∈ bag w := (hsm_mem w x).mp ⟨⟨s, hs⟩, hxw⟩
      obtain ⟨hpref, hmid⟩ := hconn x hex w hxb_w
      have hxb_u : x ∈ bag (emb (Nat.find hex)) := hmid _ (List.prefix_refl _) hpref
      obtain ⟨s', hs'_u⟩ := (hsm_mem _ x).mpr hxb_u
      have hsm_all : ∀ z, emb (Nat.find hex) <+: z → z <+: w → sm z s' = some x := by
        intro z h1 h2
        obtain ⟨suf, rfl⟩ := h1
        induction suf using List.reverseRecOn with
        | nil => simpa using hs'_u
        | append_singleton suf' b ih =>
          rw [← List.append_assoc] at h2 ⊢
          have hprev := ih ((List.prefix_append _ _).trans h2)
          have hxz : x ∈ bag (emb (Nat.find hex) ++ suf' ++ [b]) :=
            hmid _ ((List.prefix_append _ _).trans (List.prefix_append _ _)) h2
          exact hsm_keep _ b s' x hprev hxz
      have hsw' : sm w s' = some x := hsm_all w hpref (List.prefix_refl w)
      have hseq : s' = ⟨s, hs⟩ := hsm_inj w s' ⟨s, hs⟩ x hsw' hxw
      subst hseq
      refine ⟨⟨by simp [M, hs, hs'_u], ?_⟩, hpref, fun z hz1 hne hz2 => ?_⟩
      · cases ht0 : Nat.find hex with
        | zero =>
          have : emb 0 = [] := embedTree_zero p hp
          simp [M, hs, this]
        | succ t' =>
          have hemb_eq : emb (t' + 1) =
              emb (p (t' + 1)) ++ List.replicate (childRank p (t' + 1)) true ++ [false] :=
            embedTree_succ p hp t'
          rw [hemb_eq, hkeep_append s hs]
          apply decide_eq_false
          rintro ⟨heq, _⟩
          have hxp : x ∈ bag (emb (p (t' + 1)) ++ List.replicate (childRank p (t' + 1)) true) := by
            apply (hsm_mem _ x).mp
            refine ⟨⟨s, hs⟩, heq.trans ?_⟩
            rw [← hemb_eq, ← ht0]; exact hs'_u
          rw [hbag_emb] at hxp
          have hlt : p (t' + 1) < Nat.find hex := by rw [ht0]; exact hp (t' + 1) (Nat.succ_pos t')
          exact Nat.find_min hex hlt hxp
      · cases z using List.reverseRecOn with
        | nil =>
          have := List.eq_nil_of_length_eq_zero (by simpa using hz1.length_le)
          exact absurd this hne
        | append_singleton v b =>
          rcases prefix_append_cases hz1 with hv | heq
          · rw [hkeep_append s hs]
            have h1 := hsm_all v hv ((List.prefix_append v [b]).trans hz2)
            have h2 := hsm_all (v ++ [b]) hz1 hz2
            exact decide_eq_true ⟨h1.trans h2.symm, by simp [h2]⟩
          · exact absurd heq hne
  -- Cleaner: birthOf implies sm w s = sm u s
  have hbirth_sm_eq : ∀ s (hs : s < k) u w, M.birthOf s u w → sm w ⟨s, hs⟩ = sm u ⟨s, hs⟩ := by
    intro s hs u w ⟨_, hpref, hmid⟩
    obtain ⟨suf, rfl⟩ := hpref
    induction suf using List.reverseRecOn with
    | nil => simp
    | append_singleton suf' b ih =>
      rw [← List.append_assoc]
      have hprev := ih (fun z h1 h2 h3 => hmid z h1 h2 (h3.trans (by rw [← List.append_assoc]; exact List.prefix_append _ _)))
      have hne : u ≠ u ++ suf' ++ [b] := by intro h; have := congrArg List.length h; simp at this
      have hkz := hmid (u ++ suf' ++ [b]) ((List.prefix_append u suf').trans (List.prefix_append _ _)) hne (by rw [List.append_assoc])
      rw [hkeep_append s hs] at hkz
      exact (of_decide_eq_true hkz).1.symm.trans hprev
  -- Value birth helper: map any x ∈ ⋃_t B t to its unique birth pair (s, u)
  have hval_birth : ∀ x (hex : ∃ t, x ∈ B t),
      ∃ s < k, let u := emb (Nat.find hex);
        M.born s u ∧ M.kind s u = decide (x % 2 = 1) ∧
        ∀ w, M.birthOf s u w ↔ ∃ hs : s < k, sm w ⟨s, hs⟩ = some x := by
    intro x hex
    let t₀ := Nat.find hex
    let u := emb t₀
    have hxu : x ∈ bag u := (hbag0 t₀).symm ▸ Nat.find_spec hex
    obtain ⟨s, hs⟩ := (hsm_mem u x).mpr hxu
    refine ⟨s.val, s.isLt, ?_, ?_, ?_⟩
    · exact ((hbirth_iff s.val s.isLt u u).mpr ⟨x, hs, hex, rfl⟩).1
    · simp only [M, s.isLt, dite_true, u, t₀] at hs ⊢; simp [hs]
    · intro w
      rw [hbirth_iff s.val s.isLt u w]
      constructor
      · rintro ⟨y, hyw, hey, hueq⟩
        have hyu : M.birthOf s.val u w := (hbirth_iff s.val s.isLt u w).mpr ⟨y, hyw, hey, hueq⟩
        exact ⟨s.isLt, (hbirth_sm_eq s.val s.isLt u w hyu).trans hs⟩
      · rintro ⟨_, hxw⟩
        exact ⟨x, hxw, hex, rfl⟩
  -- Every birth (s, u) with s < k corresponds to a unique x : ℕ
  let valOf : (ℕ × List Bool) → Option ℕ := fun p =>
    if hs : p.1 < k then sm p.2 ⟨p.1, hs⟩ else none
  have hbirth_valOf : ∀ s (hs : s < k) u w x, M.birthOf s u w → sm w ⟨s, hs⟩ = some x → valOf (s, u) = some x := by
    intro s hs u w x hb hxw
    simp only [valOf, hs, dite_true]
    rw [← hbirth_sm_eq s hs u w hb, hxw]
  have hvalOf_inj : ∀ p₁ p₂ x, p₁.1 < k → p₂.1 < k → M.born p₁.1 p₁.2 → M.born p₂.1 p₂.2 →
      valOf p₁ = some x → valOf p₂ = some x → p₁ = p₂ := by
    rintro ⟨s₁, u₁⟩ ⟨s₂, u₂⟩ x hs1 hs2 hb1 hb2 h1 h2
    simp only [valOf, hs1, hs2, dite_true] at h1 h2
    have hbo1 : M.birthOf s₁ u₁ u₁ := ⟨hb1, List.prefix_refl _, fun z hz1 hne hz2 => (hne (prefix_antisymm hz1 hz2)).elim⟩
    have hbo2 : M.birthOf s₂ u₂ u₂ := ⟨hb2, List.prefix_refl _, fun z hz1 hne hz2 => (hne (prefix_antisymm hz1 hz2)).elim⟩
    obtain ⟨x₁, hx1, hex1, hu1⟩ := (hbirth_iff s₁ hs1 u₁ u₁).mp hbo1
    obtain ⟨x₂, hx2, hex2, hu2⟩ := (hbirth_iff s₂ hs2 u₂ u₂).mp hbo2
    have hx1' : x₁ = x := Option.some.inj (hx1.symm.trans h1)
    have hx2' : x₂ = x := Option.some.inj (hx2.symm.trans h2)
    subst hx1'; subst hx2'
    have hu_eq : u₁ = u₂ := hu1.trans hu2.symm
    subst hu_eq
    have hs_eq : (⟨s₁, hs1⟩ : Fin k) = ⟨s₂, hs2⟩ := hsm_inj u₁ _ _ _ h1 h2
    exact Prod.ext (congrArg Fin.val hs_eq) rfl
  -- Direct edge correspondence
  have hdirectE_iff : ∀ p₁ p₂, M.directE p₁.1 p₁.2 p₂.1 p₂.2 ↔
      ∃ i j, p₁.1 < k ∧ p₂.1 < k ∧ M.born p₁.1 p₁.2 ∧ M.born p₂.1 p₂.2 ∧
        valOf p₁ = some (2 * i + 1) ∧ valOf p₂ = some (2 * j + 1) ∧ E i j := by
    rintro ⟨s₁, u₁⟩ ⟨s₂, u₂⟩
    constructor
    · rintro ⟨hs1, hs2, w, hb1, hb2, hedge⟩
      simp only [M, hs1, hs2, dite_true, decide_eq_true_eq] at hedge
      obtain ⟨i, j, hi, hj, hij⟩ := hedge
      exact ⟨i, j, hs1, hs2, hb1.1, hb2.1, hbirth_valOf s₁ hs1 u₁ w _ hb1 hi,
        hbirth_valOf s₂ hs2 u₂ w _ hb2 hj, hij⟩
    · rintro ⟨i, j, hs1, hs2, hb1, hb2, hv1, hv2, hij⟩
      obtain ⟨t, hti, htj⟩ := hE_cov i j hij
      let w := emb t
      have hbw : bag w = B t := by simpa [w] using hbag_emb t 0
      obtain ⟨si, hsi⟩ := (hsm_mem w _).mpr (hbw ▸ hti)
      obtain ⟨sj, hsj⟩ := (hsm_mem w _).mpr (hbw ▸ htj)
      have hbo1 : M.birthOf s₁ u₁ u₁ := ⟨hb1, List.prefix_refl _, fun z h1 hne h2 => (hne (prefix_antisymm h1 h2)).elim⟩
      have hbo2 : M.birthOf s₂ u₂ u₂ := ⟨hb2, List.prefix_refl _, fun z h1 hne h2 => (hne (prefix_antisymm h1 h2)).elim⟩
      obtain ⟨_, h1u, hex1, hu1⟩ := (hbirth_iff s₁ hs1 u₁ u₁).mp hbo1
      obtain ⟨_, h2u, hex2, hu2⟩ := (hbirth_iff s₂ hs2 u₂ u₂).mp hbo2
      simp only [valOf, hs1, hs2, dite_true] at hv1 hv2
      have hx1 : _ = 2 * i + 1 := Option.some.inj (h1u.symm.trans hv1)
      have hx2 : _ = 2 * j + 1 := Option.some.inj (h2u.symm.trans hv2)
      have hbi_w : M.birthOf si.val u₁ w := (hbirth_iff si.val si.isLt u₁ w).mpr ⟨2 * i + 1, hsi, ⟨t, hti⟩, by rw [hu1]; congr 1; apply nat_find_congr; simp [hx1]⟩
      have hbj_w : M.birthOf sj.val u₂ w := (hbirth_iff sj.val sj.isLt u₂ w).mpr ⟨2 * j + 1, hsj, ⟨t, htj⟩, by rw [hu2]; congr 1; apply nat_find_congr; simp [hx2]⟩
      have hsi_eq : (si.val, u₁) = (s₁, u₁) := hvalOf_inj (si.val, u₁) (s₁, u₁) (2 * i + 1) si.isLt hs1 hbi_w.1 hb1
        (hbirth_valOf si.val si.isLt u₁ w _ hbi_w hsi) (by simp [valOf, hs1, hv1])
      have hsj_eq : (sj.val, u₂) = (s₂, u₂) := hvalOf_inj (sj.val, u₂) (s₂, u₂) (2 * j + 1) sj.isLt hs2 hbj_w.1 hb2
        (hbirth_valOf sj.val sj.isLt u₂ w _ hbj_w hsj) (by simp [valOf, hs2, hv2])
      have hsi_v : si.val = s₁ := congrArg Prod.fst hsi_eq
      have hsj_v : sj.val = s₂ := congrArg Prod.fst hsj_eq
      refine ⟨hs1, hs2, w, hsi_v ▸ hbi_w, hsj_v ▸ hbj_w, ?_⟩
      simp only [M, hs1, hs2, dite_true, decide_eq_true_eq]
      refine ⟨i, j, ?_, ?_, hij⟩
      · have : (⟨s₁, hs1⟩ : Fin k) = si := Fin.ext hsi_v.symm
        rw [this]; exact hsi
      · have : (⟨s₂, hs2⟩ : Fin k) = sj := Fin.ext hsj_v.symm
        rw [this]; exact hsj
  -- Event birth map evBirth : ℕ → ℕ × List Bool
  have hev_ex : ∀ i : ℕ, ∃ t, 2 * i + 1 ∈ B t := fun i => ⟨(hF_cov i).choose, (hF_cov i).choose_spec.1⟩
  let evBirth : ℕ → ℕ × List Bool := fun i =>
    ((hval_birth (2 * i + 1) (hev_ex i)).choose, emb (Nat.find (hev_ex i)))
  have hevBirth_spec : ∀ i, (evBirth i).1 < k ∧ M.born (evBirth i).1 (evBirth i).2 ∧
      M.kind (evBirth i).1 (evBirth i).2 = true ∧ valOf (evBirth i) = some (2 * i + 1) := by
    intro i
    have hs := (hval_birth (2 * i + 1) (hev_ex i)).choose_spec
    refine ⟨hs.1, hs.2.1, by dsimp only [evBirth]; rw [hs.2.2.1]; simp, ?_⟩
    have hbo := (hs.2.2.2 (evBirth i).2).mp ⟨hs.2.1, List.prefix_refl _, fun z h1 hne h2 => (hne (prefix_antisymm h1 h2)).elim⟩
    obtain ⟨hlt, hsm⟩ := hbo
    simp only [valOf, evBirth, hlt, dite_true]
    exact hsm
  have hevBirth_inj : Function.Injective evBirth := by
    intro i j hij
    have h1 := (hevBirth_spec i).2.2.2
    have h2 := (hevBirth_spec j).2.2.2
    rw [hij] at h1
    have := Option.some.inj (h1.symm.trans h2)
    omega
  -- TransGen / ReflTransGen correspondence
  let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
  have htrans_iff : ∀ i j, Relation.TransGen Erel (evBirth i) (evBirth j) ↔ Relation.TransGen E i j := by
    intro i j
    constructor
    · intro ht
      have hgen : ∀ p₁ p₂, Relation.TransGen Erel p₁ p₂ →
          ∀ i₁ i₂, p₁ = evBirth i₁ → p₂ = evBirth i₂ → Relation.TransGen E i₁ i₂ := by
        intro p₁ p₂ htr
        induction htr with
        | single hstep =>
          intro i₁ i₂ rfl rfl
          obtain ⟨a, b, _, _, _, _, ha, hb, hab⟩ := (hdirectE_iff _ _).mp hstep
          have h1 := Option.some.inj (ha.symm.trans (hevBirth_spec i₁).2.2.2)
          have h2 := Option.some.inj (hb.symm.trans (hevBirth_spec i₂).2.2.2)
          have hae : a = i₁ := by omega
          have hbe : b = i₂ := by omega
          subst hae; subst hbe
          exact Relation.TransGen.single hab
        | @tail b c h1 h2 ih =>
          intro i₁ i₂ hp1 hc
          obtain ⟨a, d, hs_b, hs_c, hb_b, hb_c, hv_b, hv_c, had⟩ := (hdirectE_iff b c).mp h2
          have hb_eq : b = evBirth a := hvalOf_inj b (evBirth a) (2 * a + 1) hs_b (hevBirth_spec a).1
            hb_b (hevBirth_spec a).2.1 hv_b (hevBirth_spec a).2.2.2
          have hc_eq : d = i₂ := by
            rw [hc] at hv_c
            have := Option.some.inj (hv_c.symm.trans (hevBirth_spec i₂).2.2.2)
            omega
          subst hc_eq
          exact (ih i₁ a hp1 hb_eq).tail had
      exact hgen _ _ ht i j rfl rfl
    · intro ht
      induction ht with
      | single h =>
        exact Relation.TransGen.single ((hdirectE_iff _ _).mpr
          ⟨_, _, (hevBirth_spec _).1, (hevBirth_spec _).1, (hevBirth_spec _).2.1, (hevBirth_spec _).2.1,
            (hevBirth_spec _).2.2.2, (hevBirth_spec _).2.2.2, h⟩)
      | tail _ h ih =>
        exact ih.tail ((hdirectE_iff _ _).mpr
          ⟨_, _, (hevBirth_spec _).1, (hevBirth_spec _).1, (hevBirth_spec _).2.1, (hevBirth_spec _).2.1,
            (hevBirth_spec _).2.2.2, (hevBirth_spec _).2.2.2, h⟩)
  have hreflTrans_iff : ∀ i j, Relation.ReflTransGen Erel (evBirth i) (evBirth j) ↔ Relation.ReflTransGen E i j := by
    intro i j
    rw [Relation.reflTransGen_iff_eq_or_transGen, Relation.reflTransGen_iff_eq_or_transGen,
      htrans_iff, hevBirth_inj.eq_iff]
  -- Helper: any event birth (s, u) equals evBirth i for a unique i
  have hev_surj : ∀ s < k, ∀ u, M.born s u → M.kind s u = true → ∃ i, (s, u) = evBirth i := by
    intro s hs u hb hk
    have hpr := hb.1
    simp only [M, hs, dite_true, Option.isSome_iff_exists] at hpr
    obtain ⟨x, hx⟩ := hpr
    simp only [M, hs, dite_true, hx, decide_eq_true_eq] at hk
    refine ⟨x / 2, ?_⟩
    have hxodd : x = 2 * (x / 2) + 1 := by omega
    rw [hxodd] at hx
    exact hvalOf_inj (s, u) (evBirth (x / 2)) (2 * (x / 2) + 1) hs (hevBirth_spec _).1
      hb (hevBirth_spec _).2.1 (by simp [valOf, hs, hx]) (hevBirth_spec _).2.2.2
  -- Helper: value birth correspondence
  have hval_surj : ∀ s < k, ∀ u, M.born s u → M.kind s u = false → ∃ v, valOf (s, u) = some (2 * v) := by
    intro s hs u hb hk
    have hpr := hb.1
    simp only [M, hs, dite_true, Option.isSome_iff_exists] at hpr
    obtain ⟨x, hx⟩ := hpr
    simp only [M, hs, dite_true, hx, decide_eq_false_iff_not] at hk
    exact ⟨x / 2, by simp [valOf, hs, hx]; omega⟩
  -- Helper: inD rel vals ↔ ∃ a ∈ D, a.rel.val = rel ∧ args match valOf
  have hinD_iff : ∀ (rel : ℕ) (vals : List (ℕ × List Bool)),
      (∀ p ∈ vals, p.1 < k ∧ M.born p.1 p.2 ∧ M.kind p.1 p.2 = false) →
      ((∃ w, ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧
        (atoms.getD aIdx (0, [])).1 = rel ∧ (atoms.getD aIdx (0, [])).2.length = vals.length ∧
        ∀ j < vals.length, (atoms.getD aIdx (0, [])).2.getD j 0 = (vals.getD j (0, [])).1 ∧
          M.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) ↔
       ∃ a ∈ D, a.rel.val = rel ∧ ∃ har : rs.arity a.rel = vals.length,
        ∀ j (hj : j < vals.length), valOf (vals.getD j (0, [])) = some (2 * a.args ⟨j, har.symm ▸ hj⟩)) := by
    intro rel vals hvals
    constructor
    · rintro ⟨w, aIdx, haIdx, hda, hrel, hlen, hargs⟩
      simp only [M, decide_eq_true_eq] at hda
      obtain ⟨a, ha, rfl, rfl⟩ := hda
      have hsp := (hD_ex a ha).choose_spec.choose_spec
      dsimp only [aIdxD, wD] at hrel hlen hargs
      refine ⟨a, ha, hsp.2.1.symm.trans hrel, hsp.2.2.1.symm.trans hlen, fun j hj => ?_⟩
      have hj' : j < rs.arity a.rel := (hsp.2.2.1.symm.trans hlen).symm ▸ hj
      obtain ⟨hsj, hsmj⟩ := hsp.2.2.2 j hj'
      obtain ⟨hslot_eq, hbo⟩ := hargs j hj
      have hlt_v : (vals.getD j (0, [])).1 < k := (hvals _ (getD_mem_of_lt vals hj (0, []))).1
      exact hbirth_valOf _ hlt_v _ _ _ hbo (by convert hsmj using 2; exact Fin.ext hslot_eq.symm)
    · rintro ⟨a, ha, hrel, har, hargs⟩
      have hsp := (hD_ex a ha).choose_spec.choose_spec
      refine ⟨wD a ha, aIdxD a ha, hsp.1, by simp only [M, decide_eq_true_eq]; exact ⟨a, ha, rfl, rfl⟩, hsp.2.1.trans hrel, hsp.2.2.1.trans har, fun j hj => ?_⟩
      have hj' : j < rs.arity a.rel := har.symm ▸ hj
      obtain ⟨hsj, hsmj⟩ := hsp.2.2.2 j hj'
      have hvj := hargs j hj
      have hvm := hvals _ (getD_mem_of_lt vals hj (0, []))
      have hbo_a : M.birthOf ((atoms.getD (aIdxD a ha) (0, [])).2.getD j 0)
          (emb (Nat.find (hbag_in_B (wD a ha) (2 * a.args ⟨j, hj'⟩) ((hsm_mem _ _).mp ⟨⟨_, hsj⟩, hsmj⟩))))
          (wD a ha) :=
        (hbirth_iff _ hsj _ _).mpr ⟨_, hsmj, _, rfl⟩
      have hp_eq := hvalOf_inj (_, _) (vals.getD j (0, [])) (2 * a.args ⟨j, hj'⟩) hsj hvm.1
        hbo_a.1 hvm.2.1 (hbirth_valOf _ hsj _ _ _ hbo_a hsmj) hvj
      have hs_eq : (atoms.getD (aIdxD a ha) (0, [])).2.getD j 0 = (vals.getD j (0, [])).1 := congrArg Prod.fst hp_eq
      have hu_eq : emb (Nat.find _) = (vals.getD j (0, [])).2 := congrArg Prod.snd hp_eq
      exact ⟨hs_eq, by rw [← hs_eq, ← hu_eq]; exact hbo_a⟩
  -- Helper: inF (evBirth i) rel vals ↔ ∃ a ∈ F i, a.rel.val = rel ∧ args match valOf
  have hinF_iff : ∀ (i : ℕ) (rel : ℕ) (vals : List (ℕ × List Bool)),
      (∀ p ∈ vals, p.1 < k ∧ M.born p.1 p.2 ∧ M.kind p.1 p.2 = false) →
      ((∃ w, M.birthOf (evBirth i).1 (evBirth i).2 w ∧ ∃ fIdx < firings.length,
        M.fire fIdx w = true ∧ (firings.getD fIdx (0, 0, [])).1 = (evBirth i).1 ∧
        let f := firings.getD fIdx (0, 0, [])
        let r := raw.2.getD f.2.1 ([], [])
        let hv := rHeadVars r
        ∃ b ∈ r.2, b.1 = rel ∧ b.2.length = vals.length ∧
          ∀ j < vals.length,
            let x := b.2.getD j 0
            let pos := idxOfNat hv x
            f.2.2.getD pos 0 = (vals.getD j (0, [])).1 ∧
            M.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) ↔
       ∃ a ∈ F i, a.rel.val = rel ∧ ∃ har : rs.arity a.rel = vals.length,
        ∀ j (hj : j < vals.length), valOf (vals.getD j (0, [])) = some (2 * a.args ⟨j, har.symm ▸ hj⟩)) := by
    intro i rel vals hvals
    have hsp := (hF_ex i).choose_spec.choose_spec.choose_spec.choose_spec
    let r0 := rs.rules.getD (rIdxF i) ⟨[], []⟩
    have hr0_eq : r0 = rs.rules[rIdxF i]'hsp.1 := getD_of_lt rs.rules hsp.1 ⟨[], []⟩
    let h0 := hFunF i
    have hraw_r : raw.2.getD (rIdxF i) ([], []) = toRawRule r0 := hr0_eq ▸ toRaw_rules_getD rs hsp.1
    constructor
    · rintro ⟨w, hbo_ev, fIdx, hfIdx, hmf, hf1, b, hb_mem, hbrel, hblen, hbargs⟩
      simp only [M, decide_eq_true_eq] at hmf
      obtain ⟨i', rfl, rfl⟩ := hmf
      have hsp' := (hF_ex i').choose_spec.choose_spec.choose_spec.choose_spec
      obtain ⟨hs1', hsm1'⟩ := hsp'.2.2.2.2.2.2.2.2.1
      have hvi' := hbirth_valOf (evBirth i).1 (hevBirth_spec i).1 (evBirth i).2 (wF i') (2 * i' + 1) hbo_ev
        (by convert hsm1' using 2; exact Fin.ext hf1.symm)
      have hii' : i = i' := by
        have := Option.some.inj ((hevBirth_spec i).2.2.2.symm.trans hvi')
        omega
      subst hii'
      rw [hsp.2.2.2.2.2.2.2.1, hraw_r] at hb_mem
      simp only [toRawRule, List.mem_map] at hb_mem
      obtain ⟨b0, hb0_mem, rfl⟩ := hb_mem
      refine ⟨applyAtom h0 b0, by rw [hsp.2.2.2.1]; exact ⟨b0, hb0_mem, rfl⟩, hbrel, by simpa [toRawAtom, applyAtom] using hblen, fun j hj => ?_⟩
      have hj' : j < rs.arity b0.rel := by simp only [toRawAtom, List.length_ofFn] at hblen; omega
      have harg_eq : (toRawAtom b0).2.getD j 0 = b0.args ⟨j, hj'⟩ := by
        simp [toRawAtom, List.getD_eq_getElem?_getD, hj']
      have hxm : b0.args ⟨j, hj'⟩ ∈ rHeadVars (toRawRule r0) :=
        (mem_rHeadVars_toRaw r0 _).mpr ⟨b0, hb0_mem, ⟨⟨j, hj'⟩, rfl⟩⟩
      have hpos_lt : idxOfNat (rHeadVars (toRawRule r0)) (b0.args ⟨j, hj'⟩) < (rHeadVars (toRawRule r0)).length :=
        idxOfNat_lt hxm
      obtain ⟨hs_pos, hsm_pos⟩ := hsp.2.2.2.2.2.2.2.2.2.2 _ hpos_lt
      rw [getD_idxOfNat hxm] at hsm_pos
      obtain ⟨hslot_eq, hbo_j⟩ := hbargs j hj
      rw [hsp.2.2.2.2.2.2.2.1, hraw_r, harg_eq] at hslot_eq
      have hlt_v : (vals.getD j (0, [])).1 < k := (hvals _ (getD_mem_of_lt vals hj (0, []))).1
      have hval := hbirth_valOf _ hlt_v _ _ _ hbo_j (by convert hsm_pos using 2; exact Fin.ext hslot_eq.symm)
      exact hval
    · rintro ⟨a, ha_F, harel, har, hargs⟩
      rw [hsp.2.2.2.1] at ha_F
      obtain ⟨b0, hb0_mem, rfl⟩ := ha_F
      obtain ⟨hs1, hsm1⟩ := hsp.2.2.2.2.2.2.2.2.1
      have hbo_ev : M.birthOf (firings.getD (fIdxF i) (0, 0, [])).1 (evBirth i).2 (wF i) :=
        (hbirth_iff _ hs1 _ _).mpr ⟨2 * i + 1, hsm1, hev_ex i, rfl⟩
      have hs1_eq : (firings.getD (fIdxF i) (0, 0, [])).1 = (evBirth i).1 := by
        have := hvalOf_inj (_, (evBirth i).2) (evBirth i) (2 * i + 1) hs1 (hevBirth_spec i).1
          hbo_ev.1 (hevBirth_spec i).2.1 (hbirth_valOf _ hs1 _ _ _ hbo_ev hsm1) (hevBirth_spec i).2.2.2
        exact congrArg Prod.fst this
      refine ⟨wF i, hs1_eq ▸ hbo_ev, fIdxF i, hsp.2.2.2.2.2.2.1, by simp only [M, decide_eq_true_eq]; exact ⟨i, rfl, rfl⟩, hs1_eq, ?_⟩
      dsimp only
      rw [hsp.2.2.2.2.2.2.2.1, hraw_r]
      refine ⟨toRawAtom b0, List.mem_map.mpr ⟨b0, hb0_mem, rfl⟩, harel, by simpa [toRawAtom, applyAtom] using har, fun j hj => ?_⟩
      have hj' : j < rs.arity b0.rel := by simp only [applyAtom] at har; omega
      have harg_eq : (toRawAtom b0).2.getD j 0 = b0.args ⟨j, hj'⟩ := by
        simp [toRawAtom, List.getD_eq_getElem?_getD, hj']
      rw [harg_eq]
      have hxm : b0.args ⟨j, hj'⟩ ∈ rHeadVars (toRawRule r0) :=
        (mem_rHeadVars_toRaw r0 _).mpr ⟨b0, hb0_mem, ⟨⟨j, hj'⟩, rfl⟩⟩
      have hpos_lt := idxOfNat_lt hxm
      obtain ⟨hs_pos, hsm_pos⟩ := hsp.2.2.2.2.2.2.2.2.2.2 _ hpos_lt
      rw [getD_idxOfNat hxm] at hsm_pos
      have hvj := hargs j hj
      have hvm := hvals _ (getD_mem_of_lt vals hj (0, []))
      have hbo_a : M.birthOf ((firings.getD (fIdxF i) (0, 0, [])).2.2.getD (idxOfNat (rHeadVars (toRawRule r0)) (b0.args ⟨j, hj'⟩)) 0)
          (emb (Nat.find (hbag_in_B (wF i) _ ((hsm_mem _ _).mp ⟨⟨_, hs_pos⟩, hsm_pos⟩)))) (wF i) :=
        (hbirth_iff _ hs_pos _ _).mpr ⟨_, hsm_pos, _, rfl⟩
      have hp_eq := hvalOf_inj (_, _) (vals.getD j (0, [])) (2 * h0 (b0.args ⟨j, hj'⟩)) hs_pos hvm.1
        hbo_a.1 hvm.2.1 (hbirth_valOf _ hs_pos _ _ _ hbo_a hsm_pos) hvj
      have hs_eq : (firings.getD (fIdxF i) (0, 0, [])).2.2.getD (idxOfNat (rHeadVars (toRawRule r0)) (b0.args ⟨j, hj'⟩)) 0 =
          (vals.getD j (0, [])).1 := congrArg Prod.fst hp_eq
      have hu_eq : emb (Nat.find _) = (vals.getD j (0, [])).2 := congrArg Prod.snd hp_eq
      exact ⟨hs_eq, by rw [← hs_eq, ← hu_eq]; exact hbo_a⟩
  -- Now verify M.Valid!
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- keep s [] = false
    intro s hs; simp [M, hs]
  · -- keep s w = true → pres s w = true
    intro s hs w hk
    cases w using List.reverseRecOn with
    | nil => simp [M, hs] at hk
    | append_singleton v b =>
      rw [hkeep_append s hs] at hk
      simp [M, hs, (of_decide_eq_true hk).2]
  · -- keep s (w ++ [b]) = true → pres s w = true ∧ kind s w = kind s (w ++ [b])
    intro s hs w b hk
    rw [hkeep_append s hs] at hk
    obtain ⟨heq, hsome⟩ := of_decide_eq_true hk
    refine ⟨by simp [M, hs, heq, hsome], by simp [M, hs, heq]⟩
  · -- dAtom well-typed
    intro aIdx haIdx w hd s hs_mem
    simp only [M, decide_eq_true_eq] at hd
    obtain ⟨a, ha, rfl, rfl⟩ := hd
    have hsp := (hD_ex a ha).choose_spec.choose_spec
    dsimp only [aIdxD, wD] at hs_mem ⊢
    obtain ⟨j, hj, hgj⟩ := exists_idx_of_mem _ hs_mem 0
    have hj' : j < rs.arity a.rel := by rw [← hsp.2.2.1]; exact hj
    obtain ⟨hslt, hsmj⟩ := hsp.2.2.2 j hj'
    have hfe : (⟨s, hgj ▸ hslt⟩ : Fin k) = ⟨_, hslt⟩ := Fin.ext hgj.symm
    have hsm_s : sm (hD_ex a ha).choose ⟨s, hgj ▸ hslt⟩ = some (2 * a.args ⟨j, hj'⟩) := by rw [hfe]; exact hsmj
    refine ⟨by simp only [M, hgj ▸ hslt, dite_true, hsm_s, Option.isSome_some],
      by simp only [M, hgj ▸ hslt, dite_true, hsm_s, decide_eq_false_iff_not]; omega⟩
  · -- edge well-typed
    intro s₁ hs1 s₂ hs2 w he
    simp only [M, hs1, hs2, dite_true, decide_eq_true_eq] at he
    obtain ⟨i, j, hi, hj, _⟩ := he
    refine ⟨by simp [M, hs1, hi], by simp [M, hs1, hi], by simp [M, hs2, hj], by simp [M, hs2, hj]⟩
  · -- fire well-typed
    intro fIdx hfIdx w hf
    simp only [M, decide_eq_true_eq] at hf
    obtain ⟨i, rfl, rfl⟩ := hf
    have hsp := (hF_ex i).choose_spec.choose_spec.choose_spec.choose_spec
    dsimp only [rIdxF, hFunF, wF, fIdxF] at ⊢
    obtain ⟨hs1, hsm1⟩ := hsp.2.2.2.2.2.2.2.2.1
    dsimp only [firings, raw] at hs1 hsm1
    refine ⟨by simp only [M, hs1, dite_true, hsm1, Option.isSome_some],
      by simp only [M, hs1, dite_true, hsm1, decide_eq_true_eq]; omega, fun s hs_mem => ?_⟩
    obtain ⟨j, hj, hgj⟩ := exists_idx_of_mem _ hs_mem 0
    have hj' : j < (rHeadVars (toRawRule (rs.rules.getD (hF_ex i).choose ⟨[], []⟩))).length := by
      rw [← hsp.2.2.2.2.2.2.2.2.2.1]; exact hj
    obtain ⟨hslt, hsmj⟩ := hsp.2.2.2.2.2.2.2.2.2.2 j hj'
    have hfe : (⟨s, hgj ▸ hslt⟩ : Fin k) = ⟨_, hslt⟩ := Fin.ext hgj.symm
    have hsm_s : sm (hF_ex i).choose_spec.choose_spec.choose ⟨s, hgj ▸ hslt⟩ =
        some (2 * (hF_ex i).choose_spec.choose ((rHeadVars (toRawRule (rs.rules.getD (hF_ex i).choose ⟨[], []⟩))).getD j 0)) := by
      rw [hfe]; exact hsmj
    exact ⟨by simp only [M, hgj ▸ hslt, dite_true, hsm_s, Option.isSome_some],
      by simp only [M, hgj ▸ hslt, dite_true, hsm_s, decide_eq_false_iff_not]; omega⟩
  · -- D finite
    intro aIdx _
    refine (D.finite_toSet.image (fun a => if ha : a ∈ D then wD a ha else [])).subset ?_
    intro w hw
    simp only [Set.mem_setOf_eq, M, decide_eq_true_eq] at hw
    obtain ⟨a, ha, rfl, _⟩ := hw
    exact ⟨a, ha, by simp [ha]⟩
  · -- Infinitely many events (pigeonhole over Fin k)
    by_contra hno
    push_neg at hno
    have hfin_all : (⋃ s : Fin k, {u | M.born s.val u ∧ M.kind s.val u = true}).Finite :=
      Set.finite_iUnion fun s => hno s.val s.isLt
    have hfin_ev : (Set.range evBirth).Finite := by
      refine ((Set.finite_Iio k).prod hfin_all).subset ?_
      rintro _ ⟨i, rfl⟩
      refine ⟨(hevBirth_spec i).1, Set.mem_iUnion.mpr ⟨⟨(evBirth i).1, (hevBirth_spec i).1⟩,
        (hevBirth_spec i).2.1, (hevBirth_spec i).2.2.1⟩⟩
    exact Set.infinite_range_of_injective hevBirth_inj hfin_ev
  · -- Unique firing per event
    intro s hs u hb hk
    obtain ⟨i, hi_eq⟩ := hev_surj s hs u hb hk
    have hsp := (hF_ex i).choose_spec.choose_spec.choose_spec.choose_spec
    obtain ⟨hs1, hsm1⟩ := hsp.2.2.2.2.2.2.2.2.1
    have hbo_i : M.birthOf (firings.getD (fIdxF i) (0, 0, [])).1 (evBirth i).2 (wF i) :=
      (hbirth_iff _ hs1 _ _).mpr ⟨2 * i + 1, hsm1, hev_ex i, rfl⟩
    have hs_eq : (firings.getD (fIdxF i) (0, 0, [])).1 = s := by
      have hp_eq := hvalOf_inj (_, (evBirth i).2) (s, u) (2 * i + 1) hs1 hs hbo_i.1 hb
        (hbirth_valOf _ hs1 _ _ _ hbo_i hsm1) (by rw [hi_eq]; exact (hevBirth_spec i).2.2.2)
      exact congrArg Prod.fst hp_eq
    have hu_eq : (evBirth i).2 = u := congrArg Prod.snd hi_eq.symm
    refine ⟨⟨wF i, fIdxF i, hsp.2.2.2.2.2.2.1, hs_eq, by rw [← hs_eq, ← hu_eq]; exact hbo_i,
      by simp only [M, decide_eq_true_eq]; exact ⟨i, rfl, rfl⟩⟩, ?_⟩
    intro w₁ w₂ f₁ hf1 f₂ hf2 hfe1 hfe2 hbo1 hbo2 hmf1 hmf2
    simp only [M, decide_eq_true_eq] at hmf1 hmf2
    obtain ⟨i₁, rfl, rfl⟩ := hmf1
    obtain ⟨i₂, rfl, rfl⟩ := hmf2
    have hsp1 := (hF_ex i₁).choose_spec.choose_spec.choose_spec.choose_spec
    have hsp2 := (hF_ex i₂).choose_spec.choose_spec.choose_spec.choose_spec
    obtain ⟨hs1', hsm1'⟩ := hsp1.2.2.2.2.2.2.2.2.1
    obtain ⟨hs2', hsm2'⟩ := hsp2.2.2.2.2.2.2.2.2.1
    have hv1 := hbirth_valOf s hs u (wF i₁) (2 * i₁ + 1) hbo1 (by convert hsm1' using 2; exact Fin.ext hfe1.symm)
    have hv2 := hbirth_valOf s hs u (wF i₂) (2 * i₂ + 1) hbo2 (by convert hsm2' using 2; exact Fin.ext hfe2.symm)
    have hi12 : i₁ = i₂ := by
      have := Option.some.inj (hv1.symm.trans hv2)
      omega
    subst hi12
    exact ⟨rfl, rfl⟩
  · -- Acyclicity of Erel
    intro s hs u hb hk hcyc
    obtain ⟨i, hi_eq⟩ := hev_surj s hs u hb hk
    rw [hi_eq, htrans_iff] at hcyc
    exact hdag i hcyc
  · -- Finite past of Erel
    intro s hs u hb hk s' hs'
    obtain ⟨i, hi_eq⟩ := hev_surj s hs u hb hk
    refine ((hfin i).image (fun j => (evBirth j).2)).subset ?_
    intro v ⟨hbv, hkv, htr⟩
    obtain ⟨j, hj_eq⟩ := hev_surj s' hs' v hbv hkv
    rw [hi_eq, hj_eq, htrans_iff] at htr
    exact ⟨j, htr, congrArg Prod.snd hj_eq.symm⟩
  · -- Firing condition
    intro fIdx hfIdx w hmf
    simp only [M, decide_eq_true_eq] at hmf
    obtain ⟨i, rfl, rfl⟩ := hmf
    have hsp := (hF_ex i).choose_spec.choose_spec.choose_spec.choose_spec
    let r0 := rs.rules.getD (rIdxF i) ⟨[], []⟩
    have hr0_eq : r0 = rs.rules[rIdxF i]'hsp.1 := getD_of_lt rs.rules hsp.1 ⟨[], []⟩
    let h0 := hFunF i
    have hraw_r : raw.2.getD (rIdxF i) ([], []) = toRawRule r0 := hr0_eq ▸ toRaw_rules_getD rs hsp.1
    obtain ⟨hs1, hsm1⟩ := hsp.2.2.2.2.2.2.2.2.1
    have hbo_ev : M.birthOf (firings.getD (fIdxF i) (0, 0, [])).1 (evBirth i).2 (wF i) :=
      (hbirth_iff _ hs1 _ _).mpr ⟨2 * i + 1, hsm1, hev_ex i, rfl⟩
    have hs1_eq : (firings.getD (fIdxF i) (0, 0, [])).1 = (evBirth i).1 := by
      have := hvalOf_inj (_, (evBirth i).2) (evBirth i) (2 * i + 1) hs1 (hevBirth_spec i).1
        hbo_ev.1 (hevBirth_spec i).2.1 (hbirth_valOf _ hs1 _ _ _ hbo_ev hsm1) (hevBirth_spec i).2.2.2
      exact congrArg Prod.fst this
    have hev_pair : ((firings.getD (fIdxF i) (0, 0, [])).1, (evBirth i).2) = evBirth i :=
      Prod.ext hs1_eq rfl
    -- Construct hBirths for head vars
    let hv := rHeadVars (toRawRule r0)
    have hval_in_B : ∀ v, (∃ a ∈ (D : Set _) ∪ {a | ∃ j, a ∈ F j}, v ∈ atomVars a) → ∃ t, 2 * v ∈ B t := by
      rintro v ⟨a, ha | ⟨j, hj⟩, hva⟩
      · obtain ⟨t, ht⟩ := hD_cov a ha; exact ⟨t, ht v hva⟩
      · obtain ⟨t, _, ht⟩ := hF_cov j; exact ⟨t, ht a hj v hva⟩
    let hBirths : List (ℕ × List Bool) :=
      List.ofFn (fun j : Fin hv.length =>
        let hsj := (hsp.2.2.2.2.2.2.2.2.2.2 j.val j.isLt).choose
        let hsmj := (hsp.2.2.2.2.2.2.2.2.2.2 j.val j.isLt).choose_spec
        ((firings.getD (fIdxF i) (0, 0, [])).2.2.getD j.val 0,
          emb (Nat.find (hbag_in_B (wF i) _ ((hsm_mem _ _).mp ⟨⟨_, hsj⟩, hsmj⟩)))))
    have hhBirths_spec : ∀ j (hj : j < hv.length),
        (hBirths.getD j (0, [])).1 = (firings.getD (fIdxF i) (0, 0, [])).2.2.getD j 0 ∧
        M.birthOf ((firings.getD (fIdxF i) (0, 0, [])).2.2.getD j 0) (hBirths.getD j (0, [])).2 (wF i) ∧
        (hBirths.getD j (0, [])).1 < k ∧
        M.born (hBirths.getD j (0, [])).1 (hBirths.getD j (0, [])).2 ∧
        M.kind (hBirths.getD j (0, [])).1 (hBirths.getD j (0, [])).2 = false ∧
        valOf (hBirths.getD j (0, [])) = some (2 * h0 (hv.getD j 0)) := by
      intro j hj
      have hgj : hBirths.getD j (0, []) =
          ((firings.getD (fIdxF i) (0, 0, [])).2.2.getD j 0,
            emb (Nat.find (hbag_in_B (wF i) _ ((hsm_mem _ _).mp ⟨⟨_, (hsp.2.2.2.2.2.2.2.2.2.2 j hj).choose⟩,
              (hsp.2.2.2.2.2.2.2.2.2.2 j hj).choose_spec⟩)))) := by
        simp [hBirths, List.getD_eq_getElem?_getD, hj]
      rw [hgj]
      have hsj := (hsp.2.2.2.2.2.2.2.2.2.2 j hj).choose
      have hsmj := (hsp.2.2.2.2.2.2.2.2.2.2 j hj).choose_spec
      have hbo : M.birthOf ((firings.getD (fIdxF i) (0, 0, [])).2.2.getD j 0)
          (emb (Nat.find (hbag_in_B (wF i) _ ((hsm_mem _ _).mp ⟨⟨_, hsj⟩, hsmj⟩)))) (wF i) :=
        (hbirth_iff _ hsj _ _).mpr ⟨_, hsmj, _, rfl⟩
      have hvo := hbirth_valOf _ hsj _ _ _ hbo hsmj
      refine ⟨rfl, hbo, hsj, hbo.1, ?_, hvo⟩
      have hsj' : (firings.getD (fIdxF i) (0, 0, [])).2.2.getD j 0 < k := hsj
      have hvo' : sm (emb (Nat.find (hbag_in_B (wF i) _ ((hsm_mem _ _).mp ⟨⟨_, hsj⟩, hsmj⟩))))
          ⟨(firings.getD (fIdxF i) (0, 0, [])).2.2.getD j 0, hsj'⟩ = some (2 * h0 (hv.getD j 0)) := by
        dsimp only [valOf] at hvo
        rw [dif_pos hsj] at hvo
        exact hvo
      dsimp only [M]
      rw [dif_pos hsj', hvo']
      simp
    dsimp only
    rw [hsp.2.2.2.2.2.2.2.1, hraw_r]
    refine ⟨(evBirth i).2, hbo_ev, hBirths, by simp [hBirths, hv],
      fun j hj => ⟨(hhBirths_spec j hj).1, (hhBirths_spec j hj).2.1⟩, ?_, ?_, ?_⟩
    · -- Body matched in L
      let bov := rBodyOnlyVars (toRawRule r0)
      have hbov_ex : ∀ j : Fin bov.length, ∃ t, 2 * h0 (bov.getD j.val 0) ∈ B t := by
        intro j
        have hxm : bov.getD j.val 0 ∈ bodyVars r0 := ((mem_rBodyOnlyVars_toRaw r0 _).mp (getD_mem_of_lt bov j.isLt 0)).1
        obtain ⟨a, ha, hxa⟩ := hxm
        have haL := hsp.2.1 a ha
        apply hval_in_B
        refine ⟨applyAtom h0 a, ?_, ?_⟩
        · rcases haL with h1 | ⟨j', _, h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨j', h2⟩
        · obtain ⟨idx, hidx⟩ := hxa; exact ⟨idx, by simp [applyAtom, hidx]⟩
      let bOnly : List (ℕ × List Bool) :=
        List.ofFn (fun j : Fin bov.length =>
          ((hval_birth (2 * h0 (bov.getD j.val 0)) (hbov_ex j)).choose, emb (Nat.find (hbov_ex j))))
      have hbOnly_spec : ∀ j (hj : j < bov.length),
          (bOnly.getD j (0, [])).1 < k ∧
          M.born (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 ∧
          M.kind (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 = false ∧
          valOf (bOnly.getD j (0, [])) = some (2 * h0 (bov.getD j 0)) := by
        intro j hj
        have hgj : bOnly.getD j (0, []) =
            ((hval_birth (2 * h0 (bov.getD j 0)) (hbov_ex ⟨j, hj⟩)).choose, emb (Nat.find (hbov_ex ⟨j, hj⟩))) := by
          simp [bOnly, List.getD_eq_getElem?_getD, hj]
        rw [hgj]
        have hvb := (hval_birth (2 * h0 (bov.getD j 0)) (hbov_ex ⟨j, hj⟩)).choose_spec
        have hbo := (hvb.2.2.2 _).mp ⟨hvb.2.1, List.prefix_refl _, fun z h1 hne h2 => (hne (prefix_antisymm h1 h2)).elim⟩
        obtain ⟨hlt, hsm⟩ := hbo
        refine ⟨hvb.1, hvb.2.1, by simpa using hvb.2.2.1, by simp only [valOf, hlt, dite_true]; exact hsm⟩
      refine ⟨bOnly, by simp [bOnly, bov], fun j hj => by
        have h := hbOnly_spec j (by simpa [bOnly] using hj)
        exact ⟨h.1, h.2.1, h.2.2.1⟩, ?_⟩
      intro a ha_raw
      simp only [toRawRule, List.mem_map] at ha_raw
      obtain ⟨a0, ha0_mem, rfl⟩ := ha_raw
      have hvals_ok : ∀ p ∈ (toRawAtom a0).2.map (fun x =>
          if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])),
          p.1 < k ∧ M.born p.1 p.2 ∧ M.kind p.1 p.2 = false := by
        intro p hp_m
        obtain ⟨x, hx_m, rfl⟩ := List.mem_map.mp hp_m
        have hxb : x ∈ bodyVars r0 := ⟨a0, ha0_mem, (mem_toRawAtom_args a0 x).mp hx_m⟩
        by_cases hbo : memNat bov x = true
        · simp only [hbo, ite_true]
          have hxm := (memNat_eq_true bov x).mp hbo
          have h := hbOnly_spec _ (idxOfNat_lt hxm)
          exact ⟨h.1, h.2.1, h.2.2.1⟩
        · simp only [hbo, Bool.false_eq_true, ite_false]
          have hxh : x ∈ hv := by
            by_contra hn
            exact hbo ((memNat_eq_true bov x).mpr ((mem_rBodyOnlyVars_toRaw r0 x).mpr ⟨hxb, fun hh => hn ((mem_rHeadVars_toRaw r0 x).mpr hh)⟩))
          have h := hhBirths_spec _ (idxOfNat_lt hxh)
          exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
      have heval_val : ∀ j (hj : j < ((toRawAtom a0).2.map (fun x =>
          if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, []))).length),
          valOf (((toRawAtom a0).2.map (fun x =>
            if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, []))).getD j (0, [])) =
          some (2 * (applyAtom h0 a0).args ⟨j, by simpa [toRawAtom, applyAtom] using hj⟩) := by
        intro j hj
        have hj' : j < (toRawAtom a0).2.length := by simpa using hj
        rw [getD_map _ _ j 0 (0, []) hj']
        have hj_ar : j < rs.arity a0.rel := by simpa [toRawAtom] using hj'
        have harg : (toRawAtom a0).2.getD j 0 = a0.args ⟨j, hj_ar⟩ := by
          simp [toRawAtom, List.getD_eq_getElem?_getD, hj_ar]
        rw [harg]
        set x := a0.args ⟨j, hj_ar⟩
        dsimp only [applyAtom]
        change valOf (if memNat bov x = true then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])) = some (2 * h0 x)
        have hxb : x ∈ bodyVars r0 := ⟨a0, ha0_mem, ⟨j, hj_ar⟩, rfl⟩
        by_cases hbo : memNat bov x = true
        · simp only [hbo, ite_true]
          have hxm := (memNat_eq_true bov x).mp hbo
          have h := (hbOnly_spec _ (idxOfNat_lt hxm)).2.2.2
          rwa [getD_idxOfNat hxm] at h
        · simp only [hbo, Bool.false_eq_true, ite_false]
          have hxh : x ∈ hv := by
            by_contra hn
            exact hbo ((memNat_eq_true bov x).mpr ((mem_rBodyOnlyVars_toRaw r0 x).mpr ⟨hxb, fun hh => hn ((mem_rHeadVars_toRaw r0 x).mpr hh)⟩))
          have h := (hhBirths_spec _ (idxOfNat_lt hxh)).2.2.2.2.2
          rwa [getD_idxOfNat hxh] at h
      rcases hsp.2.1 a0 ha0_mem with hD_m | ⟨j, htr_j, hFj_m⟩
      · left
        exact (hinD_iff _ _ hvals_ok).mpr ⟨applyAtom h0 a0, hD_m, rfl, by simp [toRawAtom, applyAtom], heval_val⟩
      · right
        refine ⟨(evBirth j).1, (hevBirth_spec j).1, (evBirth j).2, (hevBirth_spec j).2.1, (hevBirth_spec j).2.2.1, ?_, ?_⟩
        · rw [Prod.eta, hev_pair, htrans_iff]; exact htr_j
        · exact (hinF_iff j _ _ hvals_ok).mpr ⟨applyAtom h0 a0, hFj_m, rfl, by simp [toRawAtom, applyAtom], heval_val⟩
    · -- Head NOT satisfied in U
      rintro ⟨exVals, hex_len, hex_ok, hhead_sat⟩
      let evars := rExistVars (toRawRule r0)
      -- Construct h' : ℕ → ℕ agreeing with h0 on bodyVars r0 and mapping exist vars to exVals
      let h' : ℕ → ℕ := fun x =>
        if memNat evars x then
          match valOf (exVals.getD (idxOfNat evars x) (0, [])) with
          | some n => n / 2
          | none => 0
        else h0 x
      apply hsp.2.2.1
      refine ⟨h', fun x hx => ?_, fun b0 hb0_mem => ?_⟩
      · have hne : memNat evars x = false := (memNat_eq_false evars x).mpr (fun hm => ((mem_rExistVars_toRaw r0 x).mp hm).2 hx)
        simp only [h', hne, Bool.false_eq_true, ite_false]; rfl
      · have hb_raw := hhead_sat (toRawAtom b0) (List.mem_map.mpr ⟨b0, hb0_mem, rfl⟩)
        have hvals_ok : ∀ p ∈ (toRawAtom b0).2.map (fun x =>
            if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])),
            p.1 < k ∧ M.born p.1 p.2 ∧ M.kind p.1 p.2 = false := by
          intro p hp_m
          obtain ⟨x, hx_m, rfl⟩ := List.mem_map.mp hp_m
          by_cases he : memNat evars x = true
          · simp only [he, ite_true]
            exact hex_ok _ (by rw [hex_len]; exact idxOfNat_lt ((memNat_eq_true evars x).mp he))
          · simp only [he, Bool.false_eq_true, ite_false]
            have hxh : x ∈ hv := (mem_rHeadVars_toRaw r0 x).mpr ⟨b0, hb0_mem, (mem_toRawAtom_args b0 x).mp hx_m⟩
            have h := hhBirths_spec _ (idxOfNat_lt hxh)
            exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
        have heval_h' : ∀ j (hj : j < ((toRawAtom b0).2.map (fun x =>
            if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, []))).length),
            valOf (((toRawAtom b0).2.map (fun x =>
              if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, []))).getD j (0, [])) =
            some (2 * h' (b0.args ⟨j, by simpa [toRawAtom] using hj⟩)) := by
          intro j hj
          have hj' : j < (toRawAtom b0).2.length := by simpa using hj
          rw [getD_map _ _ j 0 (0, []) hj']
          have hj_ar : j < rs.arity b0.rel := by simpa [toRawAtom] using hj'
          have harg : (toRawAtom b0).2.getD j 0 = b0.args ⟨j, hj_ar⟩ := by
            simp [toRawAtom, List.getD_eq_getElem?_getD, hj_ar]
          rw [harg]
          set x := b0.args ⟨j, hj_ar⟩
          change valOf (if memNat evars x = true then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])) = some (2 * h' x)
          by_cases he : memNat evars x = true
          · simp only [he, ite_true, h']
            have hok := hex_ok _ (by rw [hex_len]; exact idxOfNat_lt ((memNat_eq_true evars x).mp he))
            obtain ⟨v, hv⟩ := hval_surj _ hok.1 _ hok.2.1 hok.2.2
            have hv' : valOf (exVals.getD (idxOfNat evars x) (0, [])) = some (2 * v) := hv
            rw [hv']; simp
          · simp only [he, Bool.false_eq_true, ite_false, h']
            have hxh : x ∈ hv := (mem_rHeadVars_toRaw r0 x).mpr ⟨b0, hb0_mem, ⟨j, hj_ar⟩, rfl⟩
            have h := (hhBirths_spec _ (idxOfNat_lt hxh)).2.2.2.2.2
            rwa [getD_idxOfNat hxh] at h
        let evalU : ℕ → ℕ × List Bool := fun x =>
          if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])
        have hat_eq : ∀ a : Atom rs.numRels rs.arity,
            a.rel.val = (toRawAtom b0).1 →
            (har_a : rs.arity a.rel = ((toRawAtom b0).2.map evalU).length) →
            (∀ j (hj : j < ((toRawAtom b0).2.map evalU).length),
              valOf (((toRawAtom b0).2.map evalU).getD j (0, [])) = some (2 * a.args ⟨j, har_a.symm ▸ hj⟩)) →
            a = applyAtom h' b0 := by
          intro a hrel_a har_a hargs_a
          cases a with | mk rel_a args_a =>
          have hreq : rel_a = b0.rel := Fin.ext hrel_a
          subst hreq
          unfold applyAtom
          congr 1
          funext idx
          have hj : idx.val < ((toRawAtom b0).2.map evalU).length := by simpa [toRawAtom] using idx.isLt
          have h1 := hargs_a idx.val hj
          have h2 := heval_h' idx.val hj
          simp only [Fin.eta] at h1 h2
          have := Option.some.inj (h1.symm.trans h2)
          omega
        rcases hb_raw with hD_sat | ⟨evS, hevS, evU, hbe, hke, hne_rt, hF_sat⟩
        · obtain ⟨a, haD, h1, h2, h3⟩ := (hinD_iff _ _ hvals_ok).mp hD_sat
          exact Or.inl (hat_eq a h1 h2 h3 ▸ haD)
        · obtain ⟨j, hj_eq⟩ := hev_surj evS hevS evU hbe hke
          rw [hev_pair, hj_eq, hreflTrans_iff] at hne_rt
          have hj1 : evS = (evBirth j).1 := congrArg Prod.fst hj_eq
          have hj2 : evU = (evBirth j).2 := congrArg Prod.snd hj_eq
          rw [hj1, hj2] at hF_sat
          obtain ⟨a, haF, h1, h2, h3⟩ := (hinF_iff j _ _ hvals_ok).mp hF_sat
          exact Or.inr ⟨j, hne_rt, hat_eq a h1 h2 h3 ▸ haF⟩
    · -- Fresh existential head variables do not occur in U
      intro x hx hocc
      have hxh : x ∈ hv := (List.mem_filter.mp hx).1
      have hxspec := hhBirths_spec _ (idxOfNat_lt hxh)
      have hval_x : valOf (hBirths.getD (idxOfNat hv x) (0, [])) = some (2 * h0 x) := by
        have h := hxspec.2.2.2.2.2
        rwa [getD_idxOfNat hxh] at h
      obtain ⟨⟨b0, hb0, hxb0⟩, hxnB⟩ := (mem_rExistVars_toRaw r0 x).mp hx
      rcases hocc with ⟨wd, hbo_d, aIdx, haIdx, hda, hs_in⟩ | ⟨evS, hevS, evU, hbe, hke, hne_rt, wf, hbo_ev, hbo_v, fIdx', hfIdx', hmf', hf1', hs_in⟩
      · simp only [M, decide_eq_true_eq] at hda
        obtain ⟨a, ha, rfl, rfl⟩ := hda
        have hsp_d := (hD_ex a ha).choose_spec.choose_spec
        obtain ⟨j, hj, hgj⟩ := exists_idx_of_mem _ hs_in 0
        have hj' : j < rs.arity a.rel := by rw [← hsp_d.2.2.1]; exact hj
        obtain ⟨hsj, hsmj⟩ := hsp_d.2.2.2 j hj'
        have hv2 := hbirth_valOf _ hxspec.2.2.1 _ _ (2 * a.args ⟨j, hj'⟩) hbo_d
          (by rwa [show (⟨_, hxspec.2.2.1⟩ : Fin k) = ⟨_, hsj⟩ from Fin.ext hgj.symm])
        have hxeq : h0 x = a.args ⟨j, hj'⟩ := by
          have := Option.some.inj (hval_x.symm.trans hv2)
          omega
        exact hsp.2.2.2.2.2.1 b0 hb0 x hxb0 hxnB a (Or.inl ha) ⟨⟨j, hj'⟩, hxeq.symm⟩
      · obtain ⟨j, hj_eq⟩ := hev_surj evS hevS evU hbe hke
        rw [hev_pair, hj_eq, hreflTrans_iff] at hne_rt
        simp only [M, decide_eq_true_eq] at hmf'
        obtain ⟨j', rfl, rfl⟩ := hmf'
        have hsp' := (hF_ex j').choose_spec.choose_spec.choose_spec.choose_spec
        obtain ⟨hs1', hsm1'⟩ := hsp'.2.2.2.2.2.2.2.2.1
        have hv_ev := hbirth_valOf evS hevS evU (wF j') (2 * j' + 1) hbo_ev
          (by rwa [show (⟨evS, hevS⟩ : Fin k) = ⟨_, hs1'⟩ from Fin.ext hf1'.symm])
        have hjj' : j = j' := by
          have hv_j : valOf (evS, evU) = some (2 * j + 1) := by rw [hj_eq]; exact (hevBirth_spec j).2.2.2
          have := Option.some.inj (hv_j.symm.trans hv_ev)
          omega
        subst hjj'
        obtain ⟨idx, hidx, hgidx⟩ := exists_idx_of_mem _ hs_in 0
        have hidx' : idx < (rHeadVars (toRawRule (rs.rules.getD (rIdxF j) ⟨[], []⟩))).length := by
          rw [← hsp'.2.2.2.2.2.2.2.2.2.1]; exact hidx
        obtain ⟨hsj, hsmj⟩ := hsp'.2.2.2.2.2.2.2.2.2.2 idx hidx'
        have hv2 := hbirth_valOf _ hxspec.2.2.1 _ _
          (2 * hFunF j ((rHeadVars (toRawRule (rs.rules.getD (rIdxF j) ⟨[], []⟩))).getD idx 0)) hbo_v
          (by rwa [show (⟨_, hxspec.2.2.1⟩ : Fin k) = ⟨_, hsj⟩ from Fin.ext hgidx.symm])
        have hxeq : h0 x = hFunF j ((rHeadVars (toRawRule (rs.rules.getD (rIdxF j) ⟨[], []⟩))).getD idx 0) := by
          have := Option.some.inj (hval_x.symm.trans hv2)
          omega
        obtain ⟨b', hb', hxb'⟩ := (mem_rHeadVars_toRaw _ _).mp (getD_mem_of_lt _ hidx' 0)
        have hab' : applyAtom (hFunF j) b' ∈ F j := by rw [hsp'.2.2.2.1]; exact ⟨b', hb', rfl⟩
        obtain ⟨argIdx, hargIdx⟩ := hxb'
        exact hsp.2.2.2.2.2.1 b0 hb0 x hxb0 hxnB (applyAtom (hFunF j) b') (Or.inr ⟨j, hne_rt, hab'⟩)
          ⟨argIdx, by dsimp only [applyAtom]; rw [hargIdx]; exact hxeq.symm⟩
  · -- Model condition (reuses hinD_iff and hinF_iff cleanly!)
    dsimp only
    intro rIdx hrIdx bVals hb_len hb_ok hbody_sat
    have hrIdx' : rIdx < rs.rules.length := by simpa [raw, toRaw] using hrIdx
    let r0 := rs.rules[rIdx]'hrIdx'
    have hraw_r : raw.2.getD rIdx ([], []) = toRawRule r0 := toRaw_rules_getD rs hrIdx'
    rw [hraw_r] at hb_len hbody_sat ⊢
    let bv := rBodyVars (toRawRule r0)
    let evars := rExistVars (toRawRule r0)
    let hB : ℕ → ℕ := fun x =>
      match valOf (bVals.getD (idxOfNat bv x) (0, [])) with
      | some n => n / 2
      | none => 0
    have hB_val : ∀ x ∈ bv, valOf (bVals.getD (idxOfNat bv x) (0, [])) = some (2 * hB x) := by
      intro x hx
      have hok := hb_ok _ (by rw [hb_len]; exact idxOfNat_lt hx)
      obtain ⟨v, hv⟩ := hval_surj _ hok.1 _ hok.2.1 hok.2.2
      have hv' : valOf (bVals.getD (idxOfNat bv x) (0, [])) = some (2 * v) := hv
      simp only [hB, hv']; exact congrArg some (by omega)
    have hbody_T : ∀ a ∈ r0.body, applyAtom hB a ∈ (D : Set _) ∪ {a | ∃ j, True ∧ a ∈ F j} := by
      intro a0 ha0_mem
      have ha_sat := hbody_sat (toRawAtom a0) (List.mem_map.mpr ⟨a0, ha0_mem, rfl⟩)
      have hvals_ok : ∀ p ∈ (toRawAtom a0).2.map (fun x => bVals.getD (idxOfNat bv x) (0, [])),
          p.1 < k ∧ M.born p.1 p.2 ∧ M.kind p.1 p.2 = false := by
        intro p hp_m
        obtain ⟨x, hx_m, rfl⟩ := List.mem_map.mp hp_m
        have hxb : x ∈ bv := (mem_rBodyVars_toRaw r0 x).mpr ⟨a0, ha0_mem, (mem_toRawAtom_args a0 x).mp hx_m⟩
        exact hb_ok _ (by rw [hb_len]; exact idxOfNat_lt hxb)
      have heval_B : ∀ j (hj : j < ((toRawAtom a0).2.map (fun x => bVals.getD (idxOfNat bv x) (0, []))).length),
          valOf (((toRawAtom a0).2.map (fun x => bVals.getD (idxOfNat bv x) (0, []))).getD j (0, [])) =
          some (2 * hB (a0.args ⟨j, by simpa [toRawAtom] using hj⟩)) := by
        intro j hj
        have hj' : j < (toRawAtom a0).2.length := by simpa using hj
        rw [getD_map _ _ j 0 (0, []) hj']
        have hj_ar : j < rs.arity a0.rel := by simpa [toRawAtom] using hj'
        have harg : (toRawAtom a0).2.getD j 0 = a0.args ⟨j, hj_ar⟩ := by
          simp [toRawAtom, List.getD_eq_getElem?_getD, hj_ar]
        rw [harg]
        exact hB_val _ ((mem_rBodyVars_toRaw r0 _).mpr ⟨a0, ha0_mem, ⟨j, hj_ar⟩, rfl⟩)
      let evalB : ℕ → ℕ × List Bool := fun x => bVals.getD (idxOfNat bv x) (0, [])
      have hat_eq : ∀ a : Atom rs.numRels rs.arity,
          a.rel.val = (toRawAtom a0).1 →
          (har_a : rs.arity a.rel = ((toRawAtom a0).2.map evalB).length) →
          (∀ j (hj : j < ((toRawAtom a0).2.map evalB).length),
            valOf (((toRawAtom a0).2.map evalB).getD j (0, [])) = some (2 * a.args ⟨j, har_a.symm ▸ hj⟩)) →
          a = applyAtom hB a0 := by
        intro a hrel_a har_a hargs_a
        cases a with | mk rel_a args_a =>
        have hreq : rel_a = a0.rel := Fin.ext hrel_a
        subst hreq
        unfold applyAtom; congr 1; funext idx
        have hj : idx.val < ((toRawAtom a0).2.map evalB).length := by simp [toRawAtom]
        have h1 := hargs_a idx.val hj
        have h2 := heval_B idx.val hj
        simp only [Fin.eta] at h1 h2
        have := Option.some.inj (h1.symm.trans h2)
        omega
      rcases ha_sat with hD_sat | ⟨evS, hevS, evU, hbe, hke, _, hF_sat⟩
      · obtain ⟨a, haD, h1, h2, h3⟩ := (hinD_iff _ _ hvals_ok).mp hD_sat
        exact Or.inl (hat_eq a h1 h2 h3 ▸ haD)
      · obtain ⟨j, hj_eq⟩ := hev_surj evS hevS evU hbe hke
        have hj1 : evS = (evBirth j).1 := congrArg Prod.fst hj_eq
        have hj2 : evU = (evBirth j).2 := congrArg Prod.snd hj_eq
        rw [hj1, hj2] at hF_sat
        obtain ⟨a, haF, h1, h2, h3⟩ := (hinF_iff j _ _ hvals_ok).mp hF_sat
        exact Or.inr ⟨j, trivial, hat_eq a h1 h2 h3 ▸ haF⟩
    obtain ⟨h', h'ag, h'head⟩ := hmodel r0 (List.getElem_mem hrIdx') hB hbody_T
    have hex_B : ∀ j : Fin evars.length, ∃ t, 2 * h' (evars.getD j.val 0) ∈ B t := by
      intro j
      obtain ⟨⟨b0, hb0, hxb0⟩, _⟩ := (mem_rExistVars_toRaw r0 _).mp (getD_mem_of_lt evars j.isLt 0)
      have hbT := h'head b0 hb0
      obtain ⟨idx, hidx⟩ := hxb0
      have hv : h' (evars.getD j.val 0) ∈ atomVars (applyAtom h' b0) := ⟨idx, by simp [applyAtom, hidx]⟩
      rcases hbT with h1 | ⟨i', _, h2⟩
      · obtain ⟨t, ht⟩ := hD_cov _ h1; exact ⟨t, ht _ hv⟩
      · obtain ⟨t, _, ht⟩ := hF_cov i'; exact ⟨t, ht _ h2 _ hv⟩
    let exVals : List (ℕ × List Bool) :=
      List.ofFn (fun j : Fin evars.length =>
        ((hval_birth (2 * h' (evars.getD j.val 0)) (hex_B j)).choose, emb (Nat.find (hex_B j))))
    have hexVals_spec : ∀ j (hj : j < evars.length),
        (exVals.getD j (0, [])).1 < k ∧
        M.born (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 ∧
        M.kind (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 = false ∧
        valOf (exVals.getD j (0, [])) = some (2 * h' (evars.getD j 0)) := by
      intro j hj
      have hgj : exVals.getD j (0, []) =
          ((hval_birth (2 * h' (evars.getD j 0)) (hex_B ⟨j, hj⟩)).choose, emb (Nat.find (hex_B ⟨j, hj⟩))) := by
        simp [exVals, List.getD_eq_getElem?_getD, hj]
      rw [hgj]
      have hvb := (hval_birth (2 * h' (evars.getD j 0)) (hex_B ⟨j, hj⟩)).choose_spec
      have hbo := (hvb.2.2.2 _).mp ⟨hvb.2.1, List.prefix_refl _, fun z h1 hne h2 => (hne (prefix_antisymm h1 h2)).elim⟩
      obtain ⟨hlt, hsm⟩ := hbo
      exact ⟨hvb.1, hvb.2.1, by simpa using hvb.2.2.1, by simp only [valOf, hlt, dite_true]; exact hsm⟩
    refine ⟨exVals, by simp [exVals, evars], fun j hj => by
      have h := hexVals_spec j (by simpa [exVals] using hj)
      exact ⟨h.1, h.2.1, h.2.2.1⟩, ?_⟩
    intro b hb_raw
    simp only [toRawRule, List.mem_map] at hb_raw
    obtain ⟨b0, hb0_mem, rfl⟩ := hb_raw
    have hvals_ok : ∀ p ∈ (toRawAtom b0).2.map (fun x =>
        if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else bVals.getD (idxOfNat bv x) (0, [])),
        p.1 < k ∧ M.born p.1 p.2 ∧ M.kind p.1 p.2 = false := by
      intro p hp_m
      obtain ⟨x, hx_m, rfl⟩ := List.mem_map.mp hp_m
      by_cases he : memNat evars x = true
      · simp only [he, ite_true]
        have h := hexVals_spec _ (idxOfNat_lt ((memNat_eq_true evars x).mp he))
        exact ⟨h.1, h.2.1, h.2.2.1⟩
      · simp only [he, Bool.false_eq_true, ite_false]
        have hxb : x ∈ bv := by
          by_contra hn
          exact he ((memNat_eq_true evars x).mpr ((mem_rExistVars_toRaw r0 x).mpr
            ⟨⟨b0, hb0_mem, (mem_toRawAtom_args b0 x).mp hx_m⟩, fun h => hn ((mem_rBodyVars_toRaw r0 x).mpr h)⟩))
        exact hb_ok _ (by rw [hb_len]; exact idxOfNat_lt hxb)
    have heval_H : ∀ j (hj : j < ((toRawAtom b0).2.map (fun x =>
        if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else bVals.getD (idxOfNat bv x) (0, []))).length),
        valOf (((toRawAtom b0).2.map (fun x =>
          if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else bVals.getD (idxOfNat bv x) (0, []))).getD j (0, [])) =
        some (2 * (applyAtom h' b0).args ⟨j, by simpa [toRawAtom, applyAtom] using hj⟩) := by
      intro j hj
      have hj' : j < (toRawAtom b0).2.length := by simpa using hj
      rw [getD_map _ _ j 0 (0, []) hj']
      have hj_ar : j < rs.arity b0.rel := by simpa [toRawAtom] using hj'
      have harg : (toRawAtom b0).2.getD j 0 = b0.args ⟨j, hj_ar⟩ := by
        simp [toRawAtom, List.getD_eq_getElem?_getD, hj_ar]
      rw [harg]
      set x := b0.args ⟨j, hj_ar⟩
      by_cases he : memNat evars x = true
      · simp only [he, ite_true]
        have hxm := (memNat_eq_true evars x).mp he
        have h := (hexVals_spec _ (idxOfNat_lt hxm)).2.2.2
        rw [getD_idxOfNat hxm] at h
        simpa [applyAtom] using h
      · simp only [he, Bool.false_eq_true, ite_false]
        have hxb : x ∈ bv := by
          by_contra hn
          exact he ((memNat_eq_true evars x).mpr ((mem_rExistVars_toRaw r0 x).mpr
            ⟨⟨b0, hb0_mem, ⟨j, hj_ar⟩, rfl⟩, fun h => hn ((mem_rBodyVars_toRaw r0 x).mpr h)⟩))
        have h := hB_val x hxb
        have hag := h'ag x ((mem_rBodyVars_toRaw r0 x).mp hxb)
        dsimp only [applyAtom]
        change valOf (bVals.getD (idxOfNat bv x) (0, [])) = some (2 * h' x)
        rw [hag]; exact h
    rcases h'head b0 hb0_mem with hD_m | ⟨j, _, hFj_m⟩
    · left
      exact (hinD_iff _ _ hvals_ok).mpr ⟨applyAtom h' b0, hD_m, rfl, by simp [toRawAtom, applyAtom], heval_H⟩
    · right
      refine ⟨(evBirth j).1, (hevBirth_spec j).1, (evBirth j).2, (hevBirth_spec j).2.1, (hevBirth_spec j).2.2.1, trivial, ?_⟩
      exact (hinF_iff j _ _ hvals_ok).mpr ⟨applyAtom h' b0, hFj_m, rfl, by simp [toRawAtom, applyAtom], heval_H⟩

lemma slotModel_to_h3Target {rs : RuleSet} {k : ℕ}
    (hM : ∃ M : SlotModel k (toRaw rs), M.Valid) : H3Target rs k := by
  classical
  obtain ⟨M, hkeep0, hkeep_pres, hkeep_step, hdAtom_ty, hedge_ty, hfire_ty,
    hD_fin, hev_inf, hev_uniq, hdag, hfin_past, hfire_cond, hmodel_cond⟩ := hM
  let raw := toRaw rs
  let atoms := allRawAtoms k raw.1
  let firings := allRawFirings k raw.2
  let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
  -- Basic birthOf properties
  have hbirth_ex : ∀ s < k, ∀ w, M.pres s w = true → ∃ u, M.birthOf s u w := by
    intro s hs w
    induction w using List.reverseRecOn with
    | nil =>
      intro hpr
      exact ⟨[], ⟨hpr, hkeep0 s hs⟩, List.prefix_refl _, fun z h1 hne h2 => (hne (prefix_antisymm h1 h2)).elim⟩
    | append_singleton v b ih =>
      intro hpr
      cases hk : M.keep s (v ++ [b]) with
      | false =>
        exact ⟨v ++ [b], ⟨hpr, hk⟩, List.prefix_refl _, fun z h1 hne h2 => (hne (prefix_antisymm h1 h2)).elim⟩
      | true =>
        have hv_pr := (hkeep_step s hs v b hk).1
        obtain ⟨u, hbu, hpref, hmid⟩ := ih hv_pr
        refine ⟨u, hbu, hpref.trans (List.prefix_append v [b]), fun z hz1 hne hz2 => ?_⟩
        rcases prefix_append_cases hz2 with hv | rfl
        · exact hmid z hz1 hne hv
        · exact hk
  have hbirth_uniq : ∀ s u₁ u₂ w, M.birthOf s u₁ w → M.birthOf s u₂ w → u₁ = u₂ := by
    intro s u₁ u₂ w ⟨hb1, hp1, hm1⟩ ⟨hb2, hp2, hm2⟩
    by_contra hne
    rcases prefix_or_prefix_of_prefix hp1 hp2 with h12 | h21
    · have hk := hm1 u₂ h12 hne hp2
      rw [hb2.2] at hk; exact absurd hk (by decide)
    · have hk := hm2 u₁ h21 (Ne.symm hne) hp1
      rw [hb1.2] at hk; exact absurd hk (by decide)
  have hbirth_kind : ∀ s < k, ∀ u w, M.birthOf s u w → M.kind s w = M.kind s u := by
    intro s hs u w ⟨_, hpref, hmid⟩
    obtain ⟨suf, rfl⟩ := hpref
    induction suf using List.reverseRecOn with
    | nil => simp
    | append_singleton suf' b ih =>
      rw [← List.append_assoc]
      have hne : u ≠ u ++ suf' ++ [b] := by intro h; have := congrArg List.length h; simp at this
      have hk := hmid (u ++ suf' ++ [b]) ((List.prefix_append u suf').trans (List.prefix_append _ _)) hne (by rw [List.append_assoc])
      rw [← (hkeep_step s hs (u ++ suf') b hk).2]
      exact ih (fun z h1 h2 h3 => hmid z h1 h2 (h3.trans (by rw [← List.append_assoc]; exact List.prefix_append _ _)))
  have hbirth_pres : ∀ s < k, ∀ u w, M.birthOf s u w → M.pres s w = true := by
    intro s hs u w ⟨hb, hpref, hmid⟩
    by_cases heq : u = w
    · exact heq ▸ hb.1
    · exact hkeep_pres s hs w (hmid w hpref heq (List.prefix_refl w))
  have hbirth_pref : ∀ s u w v, M.birthOf s u w → u <+: v → v <+: w → M.birthOf s u v := by
    intro s u w v ⟨hb, _, hmid⟩ huv hvw
    exact ⟨hb, huv, fun z h1 hne h2 => hmid z h1 hne (h2.trans hvw)⟩
  -- Enumerate Ev = {(s, u) | s < k ∧ born s u ∧ kind s u = true} bijectively with ℕ
  let Ev : Set (ℕ × List Bool) := {p | p.1 < k ∧ M.born p.1 p.2 ∧ M.kind p.1 p.2 = true}
  let encP : (ℕ × List Bool) → ℕ := Encodable.encode
  have henc_inj : Function.Injective encP := Encodable.encode_injective
  let EvCodes : Set ℕ := encP '' Ev
  have hEv_inf : Ev.Infinite := by
    obtain ⟨s0, hs0, hinf0⟩ := hev_inf
    exact (hinf0.image (f := fun u => (s0, u)) (fun u₁ _ u₂ _ h => congrArg Prod.snd h)).mono (by
      rintro _ ⟨u, ⟨hbu, hku⟩, rfl⟩; exact ⟨hs0, hbu, hku⟩)
  have hCodes_inf : EvCodes.Infinite := hEv_inf.image (henc_inj.injOn)
  let evCodeOfNat : ℕ → ℕ := Nat.nth (fun n => n ∈ EvCodes)
  have hevCode_mem : ∀ i, evCodeOfNat i ∈ EvCodes := fun i => Nat.nth_mem_of_infinite hCodes_inf i
  have hevCode_range : Set.range evCodeOfNat = EvCodes := Nat.range_nth_of_infinite hCodes_inf
  have hevCode_strict : StrictMono evCodeOfNat := Nat.nth_strictMono hCodes_inf
  let evOfNat : ℕ → ℕ × List Bool := fun i => (hevCode_mem i).choose
  have hevOfNat_mem : ∀ i, evOfNat i ∈ Ev := fun i => (hevCode_mem i).choose_spec.1
  have hevOfNat_enc : ∀ i, encP (evOfNat i) = evCodeOfNat i := fun i => (hevCode_mem i).choose_spec.2
  have hevOfNat_inj : Function.Injective evOfNat := by
    intro i j hij
    exact hevCode_strict.injective ((hevOfNat_enc i).symm.trans ((congrArg encP hij).trans (hevOfNat_enc j)))
  have hevOfNat_surj : ∀ p ∈ Ev, ∃ i, evOfNat i = p := by
    intro p hp
    have hmc : encP p ∈ Set.range evCodeOfNat := by rw [hevCode_range]; exact ⟨p, hp, rfl⟩
    obtain ⟨i, hi⟩ := hmc
    exact ⟨i, henc_inj ((hevOfNat_enc i).trans hi)⟩
  let natOfEv : (ℕ × List Bool) → ℕ := fun p =>
    if hp : p ∈ Ev then (hevOfNat_surj p hp).choose else 0
  have hnatOfEv_right : ∀ p ∈ Ev, evOfNat (natOfEv p) = p := by
    intro p hp; simp only [natOfEv, hp, dite_true]; exact (hevOfNat_surj p hp).choose_spec
  have hnatOfEv_left : ∀ i, natOfEv (evOfNat i) = i := by
    intro i; exact hevOfNat_inj (hnatOfEv_right (evOfNat i) (hevOfNat_mem i))
  -- Value IDs: just Encodable.encode on ℕ × List Bool!
  let valId : (ℕ × List Bool) → ℕ := encP
  -- Construct tree decomposition (B, p)
  let slotVal : List Bool → ℕ → Option ℕ := fun w s =>
    if hs : s < k ∧ M.pres s w = true then
      let u := (hbirth_ex s hs.1 w hs.2).choose
      if M.kind s u = false then some (2 * valId (s, u))
      else some (2 * natOfEv (s, u) + 1)
    else none
  let B : ℕ → Finset ℕ := fun n => ((List.range k).filterMap (slotVal (treeUncode n))).toFinset
  let p : ℕ → ℕ := fun n => (n - 1) / 2
  have hB_card : ∀ n, (B n).card ≤ k := by
    intro n
    calc (B n).card ≤ ((List.range k).filterMap (slotVal (treeUncode n))).length := List.toFinset_card_le _
      _ ≤ (List.range k).length := List.length_filterMap_le _ _
      _ = k := List.length_range
  have hB_mem_val : ∀ n s u, s < k → M.birthOf s u (treeUncode n) → M.kind s u = false →
      2 * valId (s, u) ∈ B n := by
    intro n s u hs hbo hku
    have hpr := hbirth_pres s hs u _ hbo
    have hmem : 2 * valId (s, u) ∈ (List.range k).filterMap (slotVal (treeUncode n)) := by
      rw [List.mem_filterMap]
      refine ⟨s, List.mem_range.mpr hs, ?_⟩
      have hu_eq : (hbirth_ex s hs (treeUncode n) hpr).choose = u :=
        hbirth_uniq s _ u _ (hbirth_ex s hs (treeUncode n) hpr).choose_spec hbo
      simp [slotVal, hs, hpr, hu_eq, hku]
    exact List.mem_toFinset.mpr hmem
  have hB_mem_ev : ∀ n i, M.birthOf (evOfNat i).1 (evOfNat i).2 (treeUncode n) →
      2 * i + 1 ∈ B n := by
    intro n i hbo
    have hev := hevOfNat_mem i
    have hpr := hbirth_pres _ hev.1 _ _ hbo
    have hmem : 2 * i + 1 ∈ (List.range k).filterMap (slotVal (treeUncode n)) := by
      rw [List.mem_filterMap]
      refine ⟨(evOfNat i).1, List.mem_range.mpr hev.1, ?_⟩
      have hu_eq : (hbirth_ex _ hev.1 (treeUncode n) hpr).choose = (evOfNat i).2 :=
        hbirth_uniq _ _ _ _ (hbirth_ex _ hev.1 (treeUncode n) hpr).choose_spec hbo
      simp [slotVal, hev.1, hpr, hu_eq, hev.2.2, hnatOfEv_left i]
    exact List.mem_toFinset.mpr hmem
  have hB_par : ∀ i j, i < j → p j < j ∧ B i ∩ B j ⊆ B (p j) := by
    intro i j hij
    refine ⟨by simp [p]; omega, fun v hv => ?_⟩
    obtain ⟨hvi, hvj⟩ := Finset.mem_inter.mp hv
    rw [List.mem_toFinset, List.mem_filterMap] at hvi hvj
    obtain ⟨s₁, hs1_r, hsv1⟩ := hvi
    obtain ⟨s₂, hs2_r, hsv2⟩ := hvj
    simp only [slotVal] at hsv1 hsv2
    split_ifs at hsv1 with h1 h1k
    · split_ifs at hsv2 with h2 h2k
      · have hv_eq : 2 * valId (s₁, (hbirth_ex s₁ h1.1 _ h1.2).choose) =
            2 * valId (s₂, (hbirth_ex s₂ h2.1 _ h2.2).choose) := Option.some.inj (hsv1.trans hsv2.symm)
        dsimp only [valId] at hv_eq
        have hp_eq : (s₁, (hbirth_ex s₁ h1.1 _ h1.2).choose) = (s₂, (hbirth_ex s₂ h2.1 _ h2.2).choose) :=
          henc_inj (by omega)
        have hs_eq : s₁ = s₂ := congrArg Prod.fst hp_eq
        have hu_eq : (hbirth_ex s₁ h1.1 _ h1.2).choose = (hbirth_ex s₂ h2.1 _ h2.2).choose := congrArg Prod.snd hp_eq
        let u := (hbirth_ex s₁ h1.1 _ h1.2).choose
        have hbo1 : M.birthOf s₁ u (treeUncode i) := (hbirth_ex s₁ h1.1 _ h1.2).choose_spec
        have hbo2 : M.birthOf s₁ u (treeUncode j) := by
          have hb2 : M.birthOf s₂ (hbirth_ex s₂ h2.1 _ h2.2).choose (treeUncode j) := (hbirth_ex s₂ h2.1 _ h2.2).choose_spec
          rw [← hu_eq] at hb2
          exact hs_eq.symm ▸ hb2
        have hcode_le : treeCode u ≤ i := by
          have := treeCode_prefix_le hbo1.2.1; rwa [treeCode_treeUncode] at this
        have hne_uj : u ≠ treeUncode j := by
          intro heq; have := congrArg treeCode heq; rw [treeCode_treeUncode] at this; omega
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have hunc : treeUncode (m + 1) = treeUncode (m / 2) ++ [decide (m % 2 = 1)] := by
          conv_lhs => unfold treeUncode
        have hup : u <+: treeUncode (p (m + 1)) := by
          rw [hunc] at hbo2 hne_uj
          exact (prefix_append_cases hbo2.2.1).resolve_right hne_uj
        have hbo_p : M.birthOf s₁ u (treeUncode (p (m + 1))) :=
          hbirth_pref s₁ u (treeUncode (m + 1)) (treeUncode (p (m + 1))) hbo2 hup
            (by rw [hunc]; exact List.prefix_append _ _)
        have hv_is : v = 2 * valId (s₁, u) := (Option.some.inj hsv1).symm
        exact hv_is ▸ hB_mem_val (p (m + 1)) s₁ u h1.1 hbo_p h1k
      · exfalso; have := Option.some.inj (hsv1.trans hsv2.symm); omega
    · split_ifs at hsv2 with h2 h2k
      · exfalso; have := Option.some.inj (hsv1.trans hsv2.symm); omega
      · have hv_eq : 2 * natOfEv (s₁, (hbirth_ex s₁ h1.1 _ h1.2).choose) + 1 =
            2 * natOfEv (s₂, (hbirth_ex s₂ h2.1 _ h2.2).choose) + 1 := Option.some.inj (hsv1.trans hsv2.symm)
        have hn_eq : natOfEv (s₁, (hbirth_ex s₁ h1.1 _ h1.2).choose) =
            natOfEv (s₂, (hbirth_ex s₂ h2.1 _ h2.2).choose) := by omega
        have hbo1 := (hbirth_ex s₁ h1.1 _ h1.2).choose_spec
        have hbo2 := (hbirth_ex s₂ h2.1 _ h2.2).choose_spec
        have hm1 : (s₁, (hbirth_ex s₁ h1.1 _ h1.2).choose) ∈ Ev :=
          ⟨h1.1, hbo1.1, Bool.eq_true_of_not_eq_false h1k⟩
        have hm2 : (s₂, (hbirth_ex s₂ h2.1 _ h2.2).choose) ∈ Ev :=
          ⟨h2.1, hbo2.1, Bool.eq_true_of_not_eq_false h2k⟩
        have hp_eq : (s₁, (hbirth_ex s₁ h1.1 _ h1.2).choose) = (s₂, (hbirth_ex s₂ h2.1 _ h2.2).choose) := by
          rw [← hnatOfEv_right _ hm1, ← hnatOfEv_right _ hm2, hn_eq]
        let idx := natOfEv (s₁, (hbirth_ex s₁ h1.1 _ h1.2).choose)
        have hev_eq1 : evOfNat idx = (s₁, (hbirth_ex s₁ h1.1 _ h1.2).choose) := hnatOfEv_right _ hm1
        have hev_eq2 : evOfNat idx = (s₂, (hbirth_ex s₂ h2.1 _ h2.2).choose) := hev_eq1.trans hp_eq
        have hbo1' : M.birthOf (evOfNat idx).1 (evOfNat idx).2 (treeUncode i) := by rw [hev_eq1]; exact hbo1
        have hbo2' : M.birthOf (evOfNat idx).1 (evOfNat idx).2 (treeUncode j) := by rw [hev_eq2]; exact hbo2
        have hcode_le : treeCode (evOfNat idx).2 ≤ i := by
          have := treeCode_prefix_le hbo1'.2.1; rwa [treeCode_treeUncode] at this
        have hne_uj : (evOfNat idx).2 ≠ treeUncode j := by
          intro heq; have := congrArg treeCode heq; rw [treeCode_treeUncode] at this; omega
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have hunc : treeUncode (m + 1) = treeUncode (m / 2) ++ [decide (m % 2 = 1)] := by
          conv_lhs => unfold treeUncode
        have hup : (evOfNat idx).2 <+: treeUncode (p (m + 1)) := by
          rw [hunc] at hbo2' hne_uj
          exact (prefix_append_cases hbo2'.2.1).resolve_right hne_uj
        have hbo_p : M.birthOf (evOfNat idx).1 (evOfNat idx).2 (treeUncode (p (m + 1))) :=
          hbirth_pref _ _ (treeUncode (m + 1)) (treeUncode (p (m + 1))) hbo2' hup
            (by rw [hunc]; exact List.prefix_append _ _)
        have hv_is : v = 2 * idx + 1 := (Option.some.inj hsv1).symm
        exact hv_is ▸ hB_mem_ev (p (m + 1)) idx hbo_p
  -- Construct E on ℕ
  let E : ℕ → ℕ → Prop := fun i j => M.directE (evOfNat i).1 (evOfNat i).2 (evOfNat j).1 (evOfNat j).2
  have hdirectE_in_Ev : ∀ p₁ p₂, Erel p₁ p₂ → p₁ ∈ Ev ∧ p₂ ∈ Ev := by
    rintro ⟨s₁, u₁⟩ ⟨s₂, u₂⟩ ⟨hs1, hs2, w, hb1, hb2, hedge⟩
    have hty := hedge_ty s₁ hs1 s₂ hs2 w hedge
    exact ⟨⟨hs1, hb1.1, (hbirth_kind s₁ hs1 u₁ w hb1).symm.trans hty.2.1⟩,
      ⟨hs2, hb2.1, (hbirth_kind s₂ hs2 u₂ w hb2).symm.trans hty.2.2.2⟩⟩
  have htrans_iff : ∀ i j, Relation.TransGen E i j ↔ Relation.TransGen Erel (evOfNat i) (evOfNat j) := by
    intro i j
    constructor
    · intro ht
      induction ht with
      | single h => exact Relation.TransGen.single h
      | tail _ h ih => exact ih.tail h
    · intro ht
      have hgen : ∀ p₁ p₂, Relation.TransGen Erel p₁ p₂ →
          ∀ i₁ i₂, p₁ = evOfNat i₁ → p₂ = evOfNat i₂ → Relation.TransGen E i₁ i₂ := by
        intro p₁ p₂ htr
        induction htr with
        | single h => intro i₁ i₂ rfl rfl; exact Relation.TransGen.single h
        | @tail b c _ hbc ih =>
          intro i₁ i₂ hp1 rfl
          have hb_ev := (hdirectE_in_Ev b _ hbc).1
          obtain ⟨j', hj'⟩ := hevOfNat_surj b hb_ev
          exact (ih i₁ j' hp1 hj'.symm).tail (by dsimp only [E]; rw [hj']; exact hbc)
      exact hgen _ _ ht i j rfl rfl
  have hreflTrans_iff : ∀ i j, Relation.ReflTransGen E i j ↔ Relation.ReflTransGen Erel (evOfNat i) (evOfNat j) := by
    intro i j
    rw [Relation.reflTransGen_iff_eq_or_transGen, Relation.reflTransGen_iff_eq_or_transGen,
      htrans_iff, hevOfNat_inj.eq_iff]
  -- Construct D : Finset (Atom rs.numRels rs.arity)
  let DSet : Set (Atom rs.numRels rs.arity) :=
    {a | ∃ w, ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧
      (atoms.getD aIdx (0, [])).1 = a.rel.val ∧
      (atoms.getD aIdx (0, [])).2.length = rs.arity a.rel ∧
      ∀ j : Fin (rs.arity a.rel),
        ∃ u, M.birthOf ((atoms.getD aIdx (0, [])).2.getD j.val 0) u w ∧
          a.args j = valId ((atoms.getD aIdx (0, [])).2.getD j.val 0, u)}
  have hDSet_fin : DSet.Finite := by
    -- Each (aIdx, w) with aIdx < atoms.length and M.dAtom aIdx w = true determines at most one atom
    let pairSet : Set (ℕ × List Bool) :=
      ⋃ aIdx : Fin atoms.length, (fun w => (aIdx.val, w)) '' {w | M.dAtom aIdx.val w = true}
    have hpair_fin : pairSet.Finite :=
      Set.finite_iUnion fun aIdx => (hD_fin aIdx.val aIdx.isLt).image _
    -- Map each pair (aIdx, w) to the atom if it exists
    let mkAt : (ℕ × List Bool) → Option (Atom rs.numRels rs.arity) := fun pw =>
      if h : ∃ a : Atom rs.numRels rs.arity,
          pw.1 < atoms.length ∧ M.dAtom pw.1 pw.2 = true ∧
          (atoms.getD pw.1 (0, [])).1 = a.rel.val ∧
          (atoms.getD pw.1 (0, [])).2.length = rs.arity a.rel ∧
          ∀ j : Fin (rs.arity a.rel),
            ∃ u, M.birthOf ((atoms.getD pw.1 (0, [])).2.getD j.val 0) u pw.2 ∧
              a.args j = valId ((atoms.getD pw.1 (0, [])).2.getD j.val 0, u)
      then some h.choose else none
    have hsub : DSet ⊆ {a | some a ∈ mkAt '' pairSet} := by
      rintro a ⟨w, aIdx, haIdx, hda, hrel, hlen, hargs⟩
      refine ⟨(aIdx, w), Set.mem_iUnion.mpr ⟨⟨aIdx, haIdx⟩, w, hda, rfl⟩, ?_⟩
      have hex : ∃ a' : Atom rs.numRels rs.arity,
          aIdx < atoms.length ∧ M.dAtom aIdx w = true ∧
          (atoms.getD aIdx (0, [])).1 = a'.rel.val ∧
          (atoms.getD aIdx (0, [])).2.length = rs.arity a'.rel ∧
          ∀ j : Fin (rs.arity a'.rel),
            ∃ u, M.birthOf ((atoms.getD aIdx (0, [])).2.getD j.val 0) u w ∧
              a'.args j = valId ((atoms.getD aIdx (0, [])).2.getD j.val 0, u) :=
        ⟨a, haIdx, hda, hrel, hlen, hargs⟩
      simp only [mkAt, hex, dite_true]
      congr 1
      obtain ⟨_, _, hrel', hlen', hargs'⟩ := hex.choose_spec
      rcases hch : hex.choose with ⟨rel', args'⟩
      rw [hch] at hrel' hlen' hargs'
      rcases a with ⟨rel, args⟩
      dsimp at hrel hrel' hargs hargs'
      have hr : rel' = rel := Fin.ext (hrel'.symm.trans hrel)
      subst hr
      congr 1; funext j
      obtain ⟨u1, hb1, ha1⟩ := hargs' j
      obtain ⟨u2, hb2, ha2⟩ := hargs j
      have hu := hbirth_uniq _ u1 u2 w hb1 hb2
      rw [ha1, ha2, hu]
    exact (hpair_fin.image mkAt).preimage (fun _ _ _ _ h => Option.some.inj h) |>.subset hsub
  let D : Finset (Atom rs.numRels rs.arity) := hDSet_fin.toFinset
  have hmem_D : ∀ a, a ∈ D ↔ a ∈ DSet := fun a => hDSet_fin.mem_toFinset
  -- Helper: unique firing witness for each event i : ℕ
  have hF_wit : ∀ i : ℕ,
      ∃ (w : List Bool) (fIdx : ℕ), fIdx < firings.length ∧
        (firings.getD fIdx (0, 0, [])).1 = (evOfNat i).1 ∧
        M.birthOf (evOfNat i).1 (evOfNat i).2 w ∧
        M.fire fIdx w = true := by
    intro i
    have hev := hevOfNat_mem i
    exact (hev_uniq (evOfNat i).1 hev.1 (evOfNat i).2 hev.2.1 hev.2.2).1
  let wEv : ℕ → List Bool := fun i => (hF_wit i).choose
  let fIdxEv : ℕ → ℕ := fun i => (hF_wit i).choose_spec.choose
  have hfIdxEv_spec : ∀ i, fIdxEv i < firings.length ∧
      (firings.getD (fIdxEv i) (0, 0, [])).1 = (evOfNat i).1 ∧
      M.birthOf (evOfNat i).1 (evOfNat i).2 (wEv i) ∧
      M.fire (fIdxEv i) (wEv i) = true := fun i => (hF_wit i).choose_spec.choose_spec
  have hfire_info : ∀ i,
      let f := firings.getD (fIdxEv i) (0, 0, [])
      let r := raw.2.getD f.2.1 ([], [])
      let hv := rHeadVars r
      ∃ hBirths : List (ℕ × List Bool), hBirths.length = hv.length ∧
        (∀ j < hv.length, (hBirths.getD j (0, [])).1 = f.2.2.getD j 0 ∧
          M.birthOf (f.2.2.getD j 0) (hBirths.getD j (0, [])).2 (wEv i)) ∧
        let evalHead := fun x => hBirths.getD (idxOfNat hv x) (0, [])
        (∃ bOnly : List (ℕ × List Bool), bOnly.length = (rBodyOnlyVars r).length ∧
          (∀ j < bOnly.length, (bOnly.getD j (0, [])).1 < k ∧
            M.born (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 ∧
            M.kind (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 = false) ∧
          let evalB := fun x =>
            if memNat (rBodyOnlyVars r) x then bOnly.getD (idxOfNat (rBodyOnlyVars r) x) (0, [])
            else evalHead x
          ∀ a ∈ r.1,
            (∃ w, ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧
              (atoms.getD aIdx (0, [])).1 = a.1 ∧ (atoms.getD aIdx (0, [])).2.length = (a.2.map evalB).length ∧
              ∀ j < (a.2.map evalB).length, (atoms.getD aIdx (0, [])).2.getD j 0 = ((a.2.map evalB).getD j (0, [])).1 ∧
                M.birthOf ((a.2.map evalB).getD j (0, [])).1 ((a.2.map evalB).getD j (0, [])).2 w) ∨
            (∃ evS < k, ∃ evU, M.born evS evU ∧ M.kind evS evU = true ∧
              Relation.TransGen Erel (evS, evU) (evOfNat i) ∧
              ∃ w, M.birthOf evS evU w ∧ ∃ fIdx' < firings.length, M.fire fIdx' w = true ∧
                (firings.getD fIdx' (0, 0, [])).1 = evS ∧
                let f' := firings.getD fIdx' (0, 0, [])
                let r' := raw.2.getD f'.2.1 ([], [])
                let hv' := rHeadVars r'
                ∃ b ∈ r'.2, b.1 = a.1 ∧ b.2.length = (a.2.map evalB).length ∧
                  ∀ j < (a.2.map evalB).length,
                    f'.2.2.getD (idxOfNat hv' (b.2.getD j 0)) 0 = ((a.2.map evalB).getD j (0, [])).1 ∧
                    M.birthOf ((a.2.map evalB).getD j (0, [])).1 ((a.2.map evalB).getD j (0, [])).2 w)) ∧
        (¬ ∃ exVals : List (ℕ × List Bool), exVals.length = (rExistVars r).length ∧
          (∀ j < exVals.length, (exVals.getD j (0, [])).1 < k ∧
            M.born (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 ∧
            M.kind (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 = false) ∧
          let evalU := fun x =>
            if memNat (rExistVars r) x then exVals.getD (idxOfNat (rExistVars r) x) (0, [])
            else evalHead x
          ∀ b ∈ r.2,
            (∃ w, ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧
              (atoms.getD aIdx (0, [])).1 = b.1 ∧ (atoms.getD aIdx (0, [])).2.length = (b.2.map evalU).length ∧
              ∀ j < (b.2.map evalU).length, (atoms.getD aIdx (0, [])).2.getD j 0 = ((b.2.map evalU).getD j (0, [])).1 ∧
                M.birthOf ((b.2.map evalU).getD j (0, [])).1 ((b.2.map evalU).getD j (0, [])).2 w) ∨
            (∃ evS < k, ∃ evU, M.born evS evU ∧ M.kind evS evU = true ∧
              ¬ Relation.ReflTransGen Erel (evOfNat i) (evS, evU) ∧
              ∃ w, M.birthOf evS evU w ∧ ∃ fIdx' < firings.length, M.fire fIdx' w = true ∧
                (firings.getD fIdx' (0, 0, [])).1 = evS ∧
                let f' := firings.getD fIdx' (0, 0, [])
                let r' := raw.2.getD f'.2.1 ([], [])
                let hv' := rHeadVars r'
                ∃ b' ∈ r'.2, b'.1 = b.1 ∧ b'.2.length = (b.2.map evalU).length ∧
                  ∀ j < (b.2.map evalU).length,
                    f'.2.2.getD (idxOfNat hv' (b'.2.getD j 0)) 0 = ((b.2.map evalU).getD j (0, [])).1 ∧
                    M.birthOf ((b.2.map evalU).getD j (0, [])).1 ((b.2.map evalU).getD j (0, [])).2 w)) ∧
        (∀ x ∈ rExistVars r,
          ¬ ((∃ w, M.birthOf (evalHead x).1 (evalHead x).2 w ∧ ∃ aIdx < atoms.length,
              M.dAtom aIdx w = true ∧ (evalHead x).1 ∈ (atoms.getD aIdx (0, [])).2) ∨
            (∃ evS < k, ∃ evU, M.born evS evU ∧ M.kind evS evU = true ∧
              ¬ Relation.ReflTransGen Erel (evOfNat i) (evS, evU) ∧
              ∃ w, M.birthOf evS evU w ∧ M.birthOf (evalHead x).1 (evalHead x).2 w ∧
              ∃ fIdx' < firings.length, M.fire fIdx' w = true ∧
                (firings.getD fIdx' (0, 0, [])).1 = evS ∧
                (evalHead x).1 ∈ (firings.getD fIdx' (0, 0, [])).2.2))) := by
    intro i
    have hsp := hfIdxEv_spec i
    obtain ⟨evU, hbo_ev, hBirths, hblen, hbok, hBcond, hUcond, hFcond⟩ := hfire_cond (fIdxEv i) hsp.1 (wEv i) hsp.2.2.2
    have hevU_eq : evU = (evOfNat i).2 := hbirth_uniq _ evU (evOfNat i).2 (wEv i) hbo_ev (by rw [hsp.2.1]; exact hsp.2.2.1)
    have hpair_eq : ((firings.getD (fIdxEv i) (0, 0, [])).1, evU) = evOfNat i := Prod.ext hsp.2.1 hevU_eq
    rw [hpair_eq] at hBcond hUcond hFcond
    exact ⟨hBirths, hblen, hbok, hBcond, hUcond, hFcond⟩
  -- For each event i, extract rIdx < rs.rules.length, hBirths, bOnly, and define hEv i and F i
  have hf_mem : ∀ i, firings.getD (fIdxEv i) (0, 0, []) ∈ firings := fun i => getD_mem_of_lt firings (hfIdxEv_spec i).1 (0, 0, [])
  have hrIdx_lt : ∀ i, (firings.getD (fIdxEv i) (0, 0, [])).2.1 < rs.rules.length := by
    intro i
    have h := (mem_allRawFirings k raw.2 _).mp (hf_mem i)
    simpa [raw, toRaw] using h.2.1
  let rEv : ℕ → TGD rs.numRels rs.arity := fun i => rs.rules[(firings.getD (fIdxEv i) (0, 0, [])).2.1]'(hrIdx_lt i)
  have hraw_rEv : ∀ i, raw.2.getD (firings.getD (fIdxEv i) (0, 0, [])).2.1 ([], []) = toRawRule (rEv i) :=
    fun i => toRaw_rules_getD rs (hrIdx_lt i)
  let hBirthsEv : ℕ → List (ℕ × List Bool) := fun i => (hfire_info i).choose
  let bOnlyEv : ℕ → List (ℕ × List Bool) := fun i => (hfire_info i).choose_spec.2.2.1.choose
  let hEv : ℕ → (ℕ → ℕ) := fun i x =>
    let rr := toRawRule (rEv i)
    let hv := rHeadVars rr
    let bov := rBodyOnlyVars rr
    if memNat hv x then valId ((hBirthsEv i).getD (idxOfNat hv x) (0, []))
    else if memNat bov x then valId ((bOnlyEv i).getD (idxOfNat bov x) (0, []))
    else (1 + ((hBirthsEv i).map valId).foldr max 0) + x
  let F : ℕ → Set (Atom rs.numRels rs.arity) := fun i => applyAtom (hEv i) '' {b | b ∈ (rEv i).head}
  -- Helper: foldr max upper bound
  have hle_foldr_max : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0 := by
    intro l x hx
    induction l with
    | nil => simp at hx
    | cons a as ih =>
      rcases List.mem_cons.mp hx with rfl | h
      · exact le_max_left _ _
      · exact le_trans (ih h) (le_max_right _ _)
  -- Helper: inD rel (vals) ↔ atom (rel, vals.map valId) ∈ D
  have hD_from_inD : ∀ (rel : ℕ) (hrel : rel < rs.numRels) (vals : List (ℕ × List Bool))
      (hlen : vals.length = rs.arity ⟨rel, hrel⟩),
      (∃ w, ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧
        (atoms.getD aIdx (0, [])).1 = rel ∧ (atoms.getD aIdx (0, [])).2.length = vals.length ∧
        ∀ j < vals.length, (atoms.getD aIdx (0, [])).2.getD j 0 = (vals.getD j (0, [])).1 ∧
          M.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) →
      (⟨⟨rel, hrel⟩, fun j : Fin (rs.arity ⟨rel, hrel⟩) => valId (vals.getD j.val (0, []))⟩ : Atom rs.numRels rs.arity) ∈ D := by
    intro rel hrel vals hlen ⟨w, aIdx, haIdx, hda, hare, hal, hargs⟩
    rw [hmem_D]
    refine ⟨w, aIdx, haIdx, hda, hare, hal.trans hlen, fun j => ?_⟩
    have hj : j.val < vals.length := by rw [hlen]; exact j.isLt
    obtain ⟨hs, hbo⟩ := hargs j.val hj
    exact ⟨(vals.getD j.val (0, [])).2, hs.symm ▸ hbo, by rw [hs]⟩
  -- Helper: inF (evOfNat i) rel vals → atom (rel, vals.map valId) ∈ F i
  have hF_from_inF : ∀ (i : ℕ) (rel : ℕ) (hrel : rel < rs.numRels) (vals : List (ℕ × List Bool))
      (hlen : vals.length = rs.arity ⟨rel, hrel⟩),
      (∃ w, M.birthOf (evOfNat i).1 (evOfNat i).2 w ∧ ∃ fIdx' < firings.length,
        M.fire fIdx' w = true ∧ (firings.getD fIdx' (0, 0, [])).1 = (evOfNat i).1 ∧
        let f' := firings.getD fIdx' (0, 0, [])
        let r' := raw.2.getD f'.2.1 ([], [])
        let hv' := rHeadVars r'
        ∃ b ∈ r'.2, b.1 = rel ∧ b.2.length = vals.length ∧
          ∀ j < vals.length,
            f'.2.2.getD (idxOfNat hv' (b.2.getD j 0)) 0 = (vals.getD j (0, [])).1 ∧
            M.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) →
      (⟨⟨rel, hrel⟩, fun j : Fin (rs.arity ⟨rel, hrel⟩) => valId (vals.getD j.val (0, []))⟩ : Atom rs.numRels rs.arity) ∈ F i := by
    intro i rel hrel vals hlen ⟨w, hbo_ev, fIdx', hfIdx', hmf', hf1', b, hb_mem, hbrel, hblen, hbargs⟩
    have hev := hevOfNat_mem i
    have hsp := hfIdxEv_spec i
    have huniq := (hev_uniq (evOfNat i).1 hev.1 (evOfNat i).2 hev.2.1 hev.2.2).2
      w (wEv i) fIdx' hfIdx' (fIdxEv i) hsp.1 hf1' hsp.2.1 hbo_ev hsp.2.2.1 hmf' hsp.2.2.2
    obtain ⟨rfl, rfl⟩ := huniq
    rw [hraw_rEv i] at hb_mem
    simp only [toRawRule, List.mem_map] at hb_mem
    obtain ⟨b0, hb0_mem, rfl⟩ := hb_mem
    refine ⟨b0, hb0_mem, ?_⟩
    have hreq : b0.rel = ⟨rel, hrel⟩ := Fin.ext hbrel
    cases b0 with | mk brel bargs =>
    dsimp at hreq hb0_mem hblen hbargs
    subst hreq
    unfold applyAtom; congr 1; funext j
    have hj : j.val < vals.length := by rw [hlen]; exact j.isLt
    have hxm : bargs j ∈ rHeadVars (toRawRule (rEv i)) :=
      (mem_rHeadVars_toRaw (rEv i) _).mpr ⟨⟨⟨rel, hrel⟩, bargs⟩, hb0_mem, ⟨j, rfl⟩⟩
    have harg_eq : (toRawAtom ⟨⟨rel, hrel⟩, bargs⟩).2.getD j.val 0 = bargs j := by
      simp [toRawAtom, List.getD_eq_getElem?_getD, j.isLt]
    obtain ⟨hs_eq, hbo_j⟩ := hbargs j.val hj
    rw [hraw_rEv i, harg_eq] at hs_eq
    have hpos_lt : idxOfNat (rHeadVars (toRawRule (rEv i))) (bargs j) < (rHeadVars (toRawRule (rEv i))).length :=
      idxOfNat_lt hxm
    have hbi := (hfire_info i).choose_spec.2.1 _ (by rw [hraw_rEv i]; exact hpos_lt)
    have hu_eq : ((hBirthsEv i).getD (idxOfNat (rHeadVars (toRawRule (rEv i))) (bargs j)) (0, [])).2 =
        (vals.getD j.val (0, [])).2 :=
      hbirth_uniq _ _ _ (wEv i) hbi.2 (hs_eq.symm ▸ hbo_j)
    have hp_eq : (hBirthsEv i).getD (idxOfNat (rHeadVars (toRawRule (rEv i))) (bargs j)) (0, []) =
        vals.getD j.val (0, []) := Prod.ext (hbi.1.trans hs_eq) hu_eq
    simp only [hEv, (memNat_eq_true _ _).mpr hxm, ite_true, hp_eq]
  -- Helper: converse for a ∈ D gives inD and value births
  have hD_to_inD : ∀ a ∈ D,
      ∃ w, ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧
        (atoms.getD aIdx (0, [])).1 = a.rel.val ∧ (atoms.getD aIdx (0, [])).2.length = rs.arity a.rel ∧
        ∀ j : Fin (rs.arity a.rel),
          ∃ s u, s < k ∧ M.born s u ∧ M.kind s u = false ∧
            (atoms.getD aIdx (0, [])).2.getD j.val 0 = s ∧ M.birthOf s u w ∧ a.args j = valId (s, u) := by
    intro a ha
    rw [hmem_D] at ha
    obtain ⟨w, aIdx, haIdx, hda, hrel, hlen, hargs⟩ := ha
    refine ⟨w, aIdx, haIdx, hda, hrel, hlen, fun j => ?_⟩
    obtain ⟨u, hbo, harg⟩ := hargs j
    have hs_mem : (atoms.getD aIdx (0, [])).2.getD j.val 0 ∈ (atoms.getD aIdx (0, [])).2 :=
      getD_mem_of_lt _ (by have := j.isLt; omega) 0
    have hs_lt : (atoms.getD aIdx (0, [])).2.getD j.val 0 < k :=
      ((mem_allRawAtoms k raw.1 _).mp (getD_mem_of_lt atoms haIdx (0, []))).2.2 _ hs_mem
    have hty := hdAtom_ty aIdx haIdx w hda _ hs_mem
    exact ⟨_, u, hs_lt, hbo.1, (hbirth_kind _ hs_lt u w hbo).symm.trans hty.2, rfl, hbo, harg⟩
  -- Helper: converse for a ∈ F j gives inF and value births
  have hF_to_inF : ∀ (i : ℕ) (a : Atom rs.numRels rs.arity), a ∈ F i →
      ∃ b ∈ (rEv i).head, ∃ hrel_eq : a.rel = b.rel, a = applyAtom (hEv i) b ∧
        ∀ j : Fin (rs.arity a.rel),
          ∃ s u, s < k ∧ M.born s u ∧ M.kind s u = false ∧
            M.birthOf s u (wEv i) ∧ a.args j = valId (s, u) ∧
            (firings.getD (fIdxEv i) (0, 0, [])).2.2.getD
              (idxOfNat (rHeadVars (toRawRule (rEv i))) (b.args (hrel_eq ▸ j))) 0 = s := by
    rintro i a ⟨b0, hb0_mem, rfl⟩
    refine ⟨b0, hb0_mem, rfl, rfl, fun j => ?_⟩
    have hxm : b0.args j ∈ rHeadVars (toRawRule (rEv i)) :=
      (mem_rHeadVars_toRaw (rEv i) _).mpr ⟨b0, hb0_mem, ⟨j, rfl⟩⟩
    have hpos_lt := idxOfNat_lt hxm
    have hbi := (hfire_info i).choose_spec.2.1 _ (by rw [hraw_rEv i]; exact hpos_lt)
    have hsp := hfIdxEv_spec i
    have hf_len := ((mem_allRawFirings k raw.2 _).mp (hf_mem i)).2.2.1
    have hs_mem : (firings.getD (fIdxEv i) (0, 0, [])).2.2.getD (idxOfNat (rHeadVars (toRawRule (rEv i))) (b0.args j)) 0 ∈
        (firings.getD (fIdxEv i) (0, 0, [])).2.2 :=
      getD_mem_of_lt _ (by rw [hf_len, hraw_rEv i]; exact hpos_lt) 0
    have hs_lt : _ < k := ((mem_allRawFirings k raw.2 _).mp (hf_mem i)).2.2.2.1 _ hs_mem
    have hty := (hfire_ty (fIdxEv i) hsp.1 (wEv i) hsp.2.2.2).2.2 _ hs_mem
    refine ⟨_, ((hBirthsEv i).getD (idxOfNat (rHeadVars (toRawRule (rEv i))) (b0.args j)) (0, [])).2,
      hs_lt, hbi.2.1, (hbirth_kind _ hs_lt _ (wEv i) hbi.2).symm.trans hty.2, hbi.2, ?_, rfl⟩
    simp only [applyAtom, hEv, (memNat_eq_true _ _).mpr hxm, ite_true]
    congr 1; exact Prod.ext hbi.1 rfl
  -- Now assemble H3Target!
  refine ⟨D, F, E, ⟨B, p, hB_card, hB_par, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- D covered by B
    intro a ha
    obtain ⟨w, aIdx, haIdx, hda, hrel, hlen, hargs⟩ := hD_to_inD a ha
    refine ⟨treeCode w, fun x ⟨j, hj⟩ => ?_⟩
    obtain ⟨s, u, hs, _, hku, _, hbo, hval⟩ := hargs j
    rw [← hj, hval]
    exact hB_mem_val (treeCode w) s u hs (by rwa [treeUncode_treeCode]) hku
  · -- F i covered by B
    intro i
    refine ⟨treeCode (wEv i), hB_mem_ev (treeCode (wEv i)) i (by rw [treeUncode_treeCode]; exact (hfIdxEv_spec i).2.2.1), ?_⟩
    intro a ha x ⟨j, hj⟩
    obtain ⟨_, _, _, _, hargs⟩ := hF_to_inF i a ha
    obtain ⟨s, u, hs, _, hku, hbo, hval, _⟩ := hargs j
    rw [← hj, hval]
    exact hB_mem_val (treeCode (wEv i)) s u hs (by rwa [treeUncode_treeCode]) hku
  · -- E covered by B
    intro i j hij
    obtain ⟨_, _, w, hb1, hb2, _⟩ := hij
    exact ⟨treeCode w,
      hB_mem_ev (treeCode w) i (by rwa [treeUncode_treeCode]),
      hB_mem_ev (treeCode w) j (by rwa [treeUncode_treeCode])⟩
  · -- Acyclic E
    intro i hcyc
    rw [htrans_iff] at hcyc
    have hev := hevOfNat_mem i
    exact hdag (evOfNat i).1 hev.1 (evOfNat i).2 hev.2.1 hev.2.2 hcyc
  · -- Finite past of E
    intro i
    have hev := hevOfNat_mem i
    have hfin_u : (⋃ s' : Fin k, (fun v => (s'.val, v)) ''
        {v | M.born s'.val v ∧ M.kind s'.val v = true ∧ Relation.TransGen Erel (s'.val, v) (evOfNat i)}).Finite :=
      Set.finite_iUnion fun s' => (hfin_past _ hev.1 _ hev.2.1 hev.2.2 s'.val s'.isLt).image _
    refine (hfin_u.image natOfEv).subset ?_
    intro j hj
    rw [Set.mem_setOf_eq, htrans_iff] at hj
    have hevj := hevOfNat_mem j
    refine ⟨evOfNat j, Set.mem_iUnion.mpr ⟨⟨(evOfNat j).1, hevj.1⟩, (evOfNat j).2,
      ⟨hevj.2.1, hevj.2.2, hj⟩, Prod.eta _⟩, hnatOfEv_left j⟩
  · -- Firing condition for each i
    intro i
    let r0 := rEv i
    let rr := toRawRule r0
    let hv := rHeadVars rr
    let bov := rBodyOnlyVars rr
    let evars := rExistVars rr
    have hfi := (hfire_info i).choose_spec
    have hbo_spec := hfi.2.2.1.choose_spec
    refine ⟨r0, List.getElem_mem (hrIdx_lt i), hEv i, ?_, ?_, rfl, ?_, ?_⟩
    · -- Body matched in L
      intro a0 ha0_mem
      have ha_raw := hbo_spec.2.2 (toRawAtom a0) (by rw [hraw_rEv i]; exact List.mem_map.mpr ⟨a0, ha0_mem, rfl⟩)
      let evalB := fun x =>
        if memNat bov x then (bOnlyEv i).getD (idxOfNat bov x) (0, [])
        else (hBirthsEv i).getD (idxOfNat hv x) (0, [])
      have heval_eq : ∀ j : Fin (rs.arity a0.rel),
          valId (((toRawAtom a0).2.map evalB).getD j.val (0, [])) = hEv i (a0.args j) := by
        intro j
        have hj : j.val < (toRawAtom a0).2.length := by simpa [toRawAtom] using j.isLt
        rw [getD_map evalB _ j.val 0 (0, []) hj]
        have harg : (toRawAtom a0).2.getD j.val 0 = a0.args j := by
          simp [toRawAtom, List.getD_eq_getElem?_getD, j.isLt]
        rw [harg]
        set x := a0.args j
        have hxb : x ∈ bodyVars r0 := ⟨a0, ha0_mem, ⟨j, rfl⟩⟩
        by_cases hxh : memNat hv x = true
        · have hnb : memNat bov x = false := (memNat_eq_false bov x).mpr (fun hm =>
            ((mem_rBodyOnlyVars_toRaw r0 x).mp hm).2 ((mem_rHeadVars_toRaw r0 x).mp ((memNat_eq_true hv x).mp hxh)))
          simp only [evalB, hEv, hv, bov, rr, r0] at hxh hnb ⊢
          simp [hxh, hnb]
        · have hxbov : memNat bov x = true := (memNat_eq_true bov x).mpr
            ((mem_rBodyOnlyVars_toRaw r0 x).mpr ⟨hxb, fun hh => hxh ((memNat_eq_true hv x).mpr ((mem_rHeadVars_toRaw r0 x).mpr hh))⟩)
          simp only [evalB, hEv, hv, bov, rr, r0] at hxh hxbov ⊢
          simp [hxh, hxbov]
      have hat_eq : (⟨⟨(toRawAtom a0).1, a0.rel.isLt⟩,
          fun j : Fin (rs.arity ⟨(toRawAtom a0).1, a0.rel.isLt⟩) =>
            valId (((toRawAtom a0).2.map evalB).getD j.val (0, []))⟩ : Atom rs.numRels rs.arity) =
          applyAtom (hEv i) a0 := by
        unfold applyAtom; congr 1; funext j; exact heval_eq j
      have hlen_m : ((toRawAtom a0).2.map evalB).length = rs.arity ⟨(toRawAtom a0).1, a0.rel.isLt⟩ := by
        simp [toRawAtom]
      have hevalB_eq : (fun x =>
          if memNat (rBodyOnlyVars (raw.2.getD (firings.getD (fIdxEv i) (0, 0, [])).2.1 ([], []))) x then
            (bOnlyEv i).getD (idxOfNat (rBodyOnlyVars (raw.2.getD (firings.getD (fIdxEv i) (0, 0, [])).2.1 ([], []))) x) (0, [])
          else (hBirthsEv i).getD (idxOfNat (rHeadVars (raw.2.getD (firings.getD (fIdxEv i) (0, 0, [])).2.1 ([], []))) x) (0, [])) = evalB := by
        funext x; dsimp only [evalB, bov, hv, rr, r0]; rw [hraw_rEv i]
      rw [hevalB_eq] at ha_raw
      rcases ha_raw with hD_m | ⟨evS, hevS, evU, hbe, hke, htr, hF_m⟩
      · left; exact hat_eq ▸ hD_from_inD (toRawAtom a0).1 a0.rel.isLt _ hlen_m hD_m
      · right
        obtain ⟨j, hj_eq⟩ := hevOfNat_surj (evS, evU) ⟨hevS, hbe, hke⟩
        refine ⟨j, (htrans_iff j i).mpr (hj_eq.symm ▸ htr), ?_⟩
        have hj1 : (evOfNat j).1 = evS := congrArg Prod.fst hj_eq
        have hj2 : (evOfNat j).2 = evU := congrArg Prod.snd hj_eq
        rw [← hj1, ← hj2] at hF_m
        exact hat_eq ▸ hF_from_inF j (toRawAtom a0).1 a0.rel.isLt _ hlen_m hF_m
    · -- ¬ TriggerSatisfied U r0 (hEv i)
      rintro ⟨h', h'ag, h'head⟩
      -- Every x ∈ evars occurs in some b ∈ r0.head, so h' x = valId p for some valid value birth p
      have hex_birth : ∀ x ∈ evars,
          ∃ p : ℕ × List Bool, p.1 < k ∧ M.born p.1 p.2 ∧ M.kind p.1 p.2 = false ∧ h' x = valId p := by
        intro x hx
        obtain ⟨⟨b0, hb0, ⟨idx, hidx⟩⟩, _⟩ := (mem_rExistVars_toRaw r0 x).mp hx
        have hbU := h'head b0 hb0
        rcases hbU with hbD | ⟨j, _, hbF⟩
        · obtain ⟨_, _, _, _, _, _, hargs⟩ := hD_to_inD (applyAtom h' b0) hbD
          obtain ⟨s, u, hs, hbo, hku, _, _, harg⟩ := hargs idx
          exact ⟨(s, u), hs, hbo, hku, by simpa [applyAtom, hidx] using harg⟩
        · obtain ⟨_, _, _, _, hargs⟩ := hF_to_inF j (applyAtom h' b0) hbF
          obtain ⟨s, u, hs, hbo, hku, _, harg, _⟩ := hargs idx
          exact ⟨(s, u), hs, hbo, hku, by simpa [applyAtom, hidx] using harg⟩
      let exVals : List (ℕ × List Bool) :=
        List.ofFn (fun j : Fin evars.length => (hex_birth (evars.getD j.val 0) (getD_mem_of_lt evars j.isLt 0)).choose)
      apply hfi.2.2.2.1
      refine ⟨exVals, by rw [hraw_rEv i]; simp [exVals, evars, rr, r0], fun j hj => ?_, ?_⟩
      · have hj' : j < evars.length := by simpa [exVals] using hj
        have hgj : exVals.getD j (0, []) = (hex_birth (evars.getD j 0) (getD_mem_of_lt evars hj' 0)).choose := by
          simp [exVals, List.getD_eq_getElem?_getD, hj']
        rw [hgj]
        have hsp := (hex_birth (evars.getD j 0) (getD_mem_of_lt evars hj' 0)).choose_spec
        exact ⟨hsp.1, hsp.2.1, hsp.2.2.1⟩
      · dsimp only
        intro b hb_raw
        rw [hraw_rEv i] at hb_raw
        simp only [toRawRule, List.mem_map] at hb_raw
        obtain ⟨b0, hb0_mem, rfl⟩ := hb_raw
        let evalU := fun x =>
          if memNat evars x then exVals.getD (idxOfNat evars x) (0, [])
          else (hBirthsEv i).getD (idxOfNat hv x) (0, [])
        have hevalU_eq : (fun x =>
            if memNat (rExistVars (raw.2.getD (firings.getD (fIdxEv i) (0, 0, [])).2.1 ([], []))) x then
              exVals.getD (idxOfNat (rExistVars (raw.2.getD (firings.getD (fIdxEv i) (0, 0, [])).2.1 ([], []))) x) (0, [])
            else (hBirthsEv i).getD (idxOfNat (rHeadVars (raw.2.getD (firings.getD (fIdxEv i) (0, 0, [])).2.1 ([], []))) x) (0, [])) = evalU := by
          funext x; dsimp only [evalU, evars, hv, rr, r0]; rw [hraw_rEv i]
        rw [hevalU_eq]
        have hevalU_val : ∀ j : Fin (rs.arity b0.rel),
            valId (((toRawAtom b0).2.map evalU).getD j.val (0, [])) = (applyAtom h' b0).args j := by
          intro j
          have hj : j.val < (toRawAtom b0).2.length := by simpa [toRawAtom] using j.isLt
          rw [getD_map evalU _ j.val 0 (0, []) hj]
          have harg : (toRawAtom b0).2.getD j.val 0 = b0.args j := by
            simp [toRawAtom, List.getD_eq_getElem?_getD, j.isLt]
          rw [harg]
          set x := b0.args j
          by_cases he : memNat evars x = true
          · simp only [evalU, he, ite_true, applyAtom]
            have hxm := (memNat_eq_true evars x).mp he
            have hix := idxOfNat_lt hxm
            have hgj : exVals.getD (idxOfNat evars x) (0, []) =
                (hex_birth (evars.getD (idxOfNat evars x) 0) (getD_mem_of_lt evars hix 0)).choose := by
              simp [exVals, List.getD_eq_getElem?_getD, hix]
            rw [hgj]
            have hsp := (hex_birth (evars.getD (idxOfNat evars x) 0) (getD_mem_of_lt evars hix 0)).choose_spec.2.2.2
            exact hsp.symm.trans (congrArg h' (getD_idxOfNat hxm))
          · simp only [evalU, he, Bool.false_eq_true, ite_false, applyAtom]
            have hxh : x ∈ hv := (mem_rHeadVars_toRaw r0 x).mpr ⟨b0, hb0_mem, ⟨j, rfl⟩⟩
            have hxb : x ∈ bodyVars r0 := by
              by_contra hnb
              exact he ((memNat_eq_true evars x).mpr ((mem_rExistVars_toRaw r0 x).mpr ⟨⟨b0, hb0_mem, ⟨j, rfl⟩⟩, hnb⟩))
            rw [h'ag x hxb]
            have hm := (memNat_eq_true hv x).mpr hxh
            simp only [hv, rr, r0] at hm
            simp [hEv, hm, hv, rr, r0]
        rcases h'head b0 hb0_mem with hbD | ⟨j, hne_rt, hbF⟩
        · left
          obtain ⟨w, aIdx, haIdx, hda, hrel, hlen, hargs⟩ := hD_to_inD (applyAtom h' b0) hbD
          refine ⟨w, aIdx, haIdx, hda, hrel, by simpa [toRawAtom, applyAtom] using hlen, fun idx hidx => ?_⟩
          have hj : idx < rs.arity b0.rel := by simpa [toRawAtom] using hidx
          obtain ⟨s, u, _, _, _, hslot, hbo, hval⟩ := hargs ⟨idx, hj⟩
          have hp_eq : ((toRawAtom b0).2.map evalU).getD idx (0, []) = (s, u) :=
            henc_inj ((hevalU_val ⟨idx, hj⟩).trans hval)
          rw [hp_eq]
          exact ⟨hslot, hbo⟩
        · right
          have hevj := hevOfNat_mem j
          have hspj := hfIdxEv_spec j
          refine ⟨(evOfNat j).1, hevj.1, (evOfNat j).2, hevj.2.1, hevj.2.2,
            fun hrt => hne_rt ((hreflTrans_iff i j).mpr hrt),
            wEv j, hspj.2.2.1, fIdxEv j, hspj.1, hspj.2.2.2, hspj.2.1, ?_⟩
          rw [hraw_rEv j]
          obtain ⟨b', hb'_mem, hrel_eq, hbeq, hargs⟩ := hF_to_inF j (applyAtom h' b0) hbF
          have hbrel : b'.rel = b0.rel := hrel_eq.symm
          refine ⟨toRawAtom b', List.mem_map.mpr ⟨b', hb'_mem, rfl⟩, congrArg Fin.val hbrel,
            by simp [toRawAtom, hbrel], fun idx hidx => ?_⟩
          have hj : idx < rs.arity b0.rel := by simpa [toRawAtom] using hidx
          have hj' : idx < rs.arity b'.rel := hbrel.symm ▸ hj
          have harg' : (toRawAtom b').2.getD idx 0 = b'.args ⟨idx, hj'⟩ := by
            simp [toRawAtom, List.getD_eq_getElem?_getD, hj']
          rw [harg']
          obtain ⟨s, u, _, _, _, hbo, hval, hslot⟩ := hargs ⟨idx, hj⟩
          have hp_eq : ((toRawAtom b0).2.map evalU).getD idx (0, []) = (s, u) :=
            henc_inj ((hevalU_val ⟨idx, hj⟩).trans hval)
          rw [hp_eq]
          have hslot' : (firings.getD (fIdxEv j) (0, 0, [])).2.2.getD
              (idxOfNat (rHeadVars (toRawRule (rEv j))) (b'.args ⟨idx, hj'⟩)) 0 = s := by
            cases b' with | mk brel' bargs' =>
            dsimp at hrel_eq hbrel hslot
            subst hrel_eq
            exact hslot
          exact ⟨hslot', hbo⟩
    · -- Set.InjOn (hEv i) {x | x ∉ bodyVars r0}
      intro x hx y hy heq
      change x ∉ bodyVars r0 at hx
      change y ∉ bodyVars r0 at hy
      have hxbov : memNat bov x = false := (memNat_eq_false bov x).mpr (fun hm => hx ((mem_rBodyOnlyVars_toRaw r0 x).mp hm).1)
      have hybov : memNat bov y = false := (memNat_eq_false bov y).mpr (fun hm => hy ((mem_rBodyOnlyVars_toRaw r0 y).mp hm).1)
      by_cases hxh : memNat hv x = true <;> by_cases hyh : memNat hv y = true
      · simp only [hv, rr, r0] at hxh hyh
        simp only [hEv, hxh, hyh, ite_true] at heq
        have hp_eq := henc_inj heq
        have hxm := (memNat_eq_true hv x).mp hxh
        have hym := (memNat_eq_true hv y).mp hyh
        have hxe : x ∈ evars := (mem_rExistVars_toRaw r0 x).mpr ⟨(mem_rHeadVars_toRaw r0 x).mp hxm, hx⟩
        have hye : y ∈ evars := (mem_rExistVars_toRaw r0 y).mpr ⟨(mem_rHeadVars_toRaw r0 y).mp hym, hy⟩
        have hbx := (hfi.2.1 (idxOfNat hv x) (by rw [hraw_rEv i]; exact idxOfNat_lt hxm)).1
        have hby := (hfi.2.1 (idxOfNat hv y) (by rw [hraw_rEv i]; exact idxOfNat_lt hym)).1
        have hslot_eq : (firings.getD (fIdxEv i) (0, 0, [])).2.2.getD (idxOfNat hv x) 0 =
            (firings.getD (fIdxEv i) (0, 0, [])).2.2.getD (idxOfNat hv y) 0 := by
          rw [← hbx, ← hby, hp_eq]
        have hnd := ((mem_allRawFirings k raw.2 _).mp (hf_mem i)).2.2.2.2
        rw [hraw_rEv i] at hnd
        exact (firingExistNodup_iff rr _).mp hnd x hxe y hye hslot_eq
      · exfalso
        simp only [hv, bov, rr, r0] at hxh hyh hybov
        simp only [hEv, hxh, hyh, Bool.false_eq_true, ite_true, ite_false, hybov] at heq
        have hxm := (memNat_eq_true hv x).mp hxh
        have hlt_len : idxOfNat hv x < (hBirthsEv i).length := by rw [hfi.1, hraw_rEv i]; exact idxOfNat_lt hxm
        have hmem_m : valId ((hBirthsEv i).getD (idxOfNat hv x) (0, [])) ∈ (hBirthsEv i).map valId :=
          List.mem_map.mpr ⟨_, getD_mem_of_lt _ hlt_len (0, []), rfl⟩
        have hle := hle_foldr_max _ _ hmem_m
        dsimp only [hv, rr, r0] at hle
        omega
      · exfalso
        simp only [hv, bov, rr, r0] at hxh hyh hxbov
        simp only [hEv, hxh, hyh, Bool.false_eq_true, ite_true, ite_false, hxbov] at heq
        have hym := (memNat_eq_true hv y).mp hyh
        have hlt_len : idxOfNat hv y < (hBirthsEv i).length := by rw [hfi.1, hraw_rEv i]; exact idxOfNat_lt hym
        have hmem_m : valId ((hBirthsEv i).getD (idxOfNat hv y) (0, [])) ∈ (hBirthsEv i).map valId :=
          List.mem_map.mpr ⟨_, getD_mem_of_lt _ hlt_len (0, []), rfl⟩
        have hle := hle_foldr_max _ _ hmem_m
        dsimp only [hv, rr, r0] at hle
        omega
      · simp only [hv, bov, rr, r0] at hxh hyh hxbov hybov
        simp only [hEv, hxh, hyh, Bool.false_eq_true, ite_false, hxbov, hybov] at heq
        omega
    · -- Fresh existential head variables do not occur in U
      intro b0 hb0 x hxb0 hxnB a haU ⟨argIdx, hargIdx⟩
      have hxh : x ∈ hv := (mem_rHeadVars_toRaw r0 x).mpr ⟨b0, hb0, hxb0⟩
      have hxe : x ∈ evars := (mem_rExistVars_toRaw r0 x).mpr ⟨⟨b0, hb0, hxb0⟩, hxnB⟩
      have hval_x : hEv i x = valId ((hBirthsEv i).getD (idxOfNat hv x) (0, [])) := by
        have hm := (memNat_eq_true hv x).mpr hxh
        simp only [hv, rr, r0] at hm
        simp only [hEv, hv, rr, r0, hm, ite_true]
      have hnotocc := hfi.2.2.2.2 x (by rw [hraw_rEv i]; exact hxe)
      apply hnotocc
      have hhv_eq : rHeadVars (raw.2.getD (firings.getD (fIdxEv i) (0, 0, [])).2.1 ([], [])) = hv :=
        congrArg rHeadVars (hraw_rEv i)
      have hval_eq : (hBirthsEv i).getD (idxOfNat (rHeadVars (raw.2.getD (firings.getD (fIdxEv i) (0, 0, [])).2.1 ([], []))) x) (0, []) =
          (hBirthsEv i).getD (idxOfNat hv x) (0, []) := by rw [hhv_eq]
      dsimp only
      rw [hval_eq]
      rcases haU with haD | ⟨j, hne_rt, haF⟩
      · left
        obtain ⟨w, aIdx, haIdx, hda, _, hlen, hargs⟩ := hD_to_inD a haD
        obtain ⟨s, u, _, _, _, hslot, hbo, hval⟩ := hargs argIdx
        have hp_eq : (hBirthsEv i).getD (idxOfNat hv x) (0, []) = (s, u) :=
          henc_inj (hval_x.symm.trans (hargIdx.symm.trans hval))
        rw [hp_eq]
        exact ⟨w, hbo, aIdx, haIdx, hda, hslot ▸ getD_mem_of_lt _ (by have := argIdx.isLt; omega) 0⟩
      · right
        obtain ⟨b', hb'_mem, hrel_eq, hbeq, hargs⟩ := hF_to_inF j a haF
        obtain ⟨s, u, _, _, _, hbo, hval, hslot⟩ := hargs argIdx
        have hp_eq : (hBirthsEv i).getD (idxOfNat hv x) (0, []) = (s, u) :=
          henc_inj (hval_x.symm.trans (hargIdx.symm.trans hval))
        have hevj := hevOfNat_mem j
        have hspj := hfIdxEv_spec j
        have hf_len := ((mem_allRawFirings k raw.2 _).mp (hf_mem j)).2.2.1
        have hb'_arg_mem : b'.args (hrel_eq ▸ argIdx) ∈ rHeadVars (toRawRule (rEv j)) :=
          (mem_rHeadVars_toRaw (rEv j) _).mpr ⟨b', hb'_mem, ⟨_, rfl⟩⟩
        rw [hp_eq]
        exact ⟨(evOfNat j).1, hevj.1, (evOfNat j).2, hevj.2.1, hevj.2.2,
          fun hrt => hne_rt ((hreflTrans_iff i j).mpr hrt),
          wEv j, hspj.2.2.1, hbo, fIdxEv j, hspj.1, hspj.2.2.2, hspj.2.1,
          hslot ▸ getD_mem_of_lt _ (by rw [hf_len, hraw_rEv j]; exact idxOfNat_lt hb'_arg_mem) 0⟩
  · -- Model condition
    intro r0 hr0_mem h hbody_T
    obtain ⟨rIdx, hrIdx, rfl⟩ := List.mem_iff_getElem.mp hr0_mem
    let rr := toRawRule (rs.rules[rIdx]'hrIdx)
    let bv := rBodyVars rr
    let evars := rExistVars rr
    have hraw_r : raw.2.getD rIdx ([], []) = rr := toRaw_rules_getD rs hrIdx
    have hbv_birth : ∀ x ∈ bv,
        ∃ p : ℕ × List Bool, p.1 < k ∧ M.born p.1 p.2 ∧ M.kind p.1 p.2 = false ∧ h x = valId p := by
      intro x hx
      obtain ⟨a0, ha0, ⟨idx, hidx⟩⟩ := (mem_rBodyVars_toRaw _ x).mp hx
      rcases hbody_T a0 ha0 with haD | ⟨j, _, haF⟩
      · obtain ⟨_, _, _, _, _, _, hargs⟩ := hD_to_inD (applyAtom h a0) haD
        obtain ⟨s, u, hs, hbo, hku, _, _, harg⟩ := hargs idx
        exact ⟨(s, u), hs, hbo, hku, by simpa [applyAtom, hidx] using harg⟩
      · obtain ⟨_, _, _, _, hargs⟩ := hF_to_inF j (applyAtom h a0) haF
        obtain ⟨s, u, hs, hbo, hku, _, harg, _⟩ := hargs idx
        exact ⟨(s, u), hs, hbo, hku, by simpa [applyAtom, hidx] using harg⟩
    let bVals : List (ℕ × List Bool) :=
      List.ofFn (fun j : Fin bv.length => (hbv_birth (bv.getD j.val 0) (getD_mem_of_lt bv j.isLt 0)).choose)
    have hbVals_spec : ∀ j (hj : j < bv.length),
        (bVals.getD j (0, [])).1 < k ∧
        M.born (bVals.getD j (0, [])).1 (bVals.getD j (0, [])).2 ∧
        M.kind (bVals.getD j (0, [])).1 (bVals.getD j (0, [])).2 = false ∧
        h (bv.getD j 0) = valId (bVals.getD j (0, [])) := by
      intro j hj
      have hgj : bVals.getD j (0, []) = (hbv_birth (bv.getD j 0) (getD_mem_of_lt bv hj 0)).choose := by
        simp [bVals, List.getD_eq_getElem?_getD, hj]
      rw [hgj]
      exact (hbv_birth (bv.getD j 0) (getD_mem_of_lt bv hj 0)).choose_spec
    have hm := hmodel_cond rIdx (by simpa [raw, toRaw] using hrIdx) bVals (by rw [hraw_r]; simp [bVals, bv])
      (fun j hj => by have h := hbVals_spec j (by simpa [bVals] using hj); exact ⟨h.1, h.2.1, h.2.2.1⟩)
    rw [hraw_r] at hm
    obtain ⟨exVals, hex_len, hex_ok, hhead_sat⟩ := hm (by
      intro a ha_raw
      simp only [rr, toRawRule, List.mem_map] at ha_raw
      obtain ⟨a0, ha0_mem, rfl⟩ := ha_raw
      have hevalB : ∀ j : Fin (rs.arity a0.rel),
          valId (((toRawAtom a0).2.map (fun x => bVals.getD (idxOfNat bv x) (0, []))).getD j.val (0, [])) =
          (applyAtom h a0).args j := by
        intro j
        have hj : j.val < (toRawAtom a0).2.length := by simpa [toRawAtom] using j.isLt
        rw [getD_map _ _ j.val 0 (0, []) hj]
        have harg : (toRawAtom a0).2.getD j.val 0 = a0.args j := by
          simp [toRawAtom, List.getD_eq_getElem?_getD, j.isLt]
        rw [harg]
        have hxm : a0.args j ∈ bv := (mem_rBodyVars_toRaw _ _).mpr ⟨a0, ha0_mem, ⟨j, rfl⟩⟩
        have hsp := (hbVals_spec _ (idxOfNat_lt hxm)).2.2.2
        rw [getD_idxOfNat hxm] at hsp
        simpa [applyAtom] using hsp.symm
      rcases hbody_T a0 ha0_mem with haD | ⟨j, _, haF⟩
      · left
        obtain ⟨w, aIdx, haIdx, hda, hrel, hlen, hargs⟩ := hD_to_inD (applyAtom h a0) haD
        refine ⟨w, aIdx, haIdx, hda, hrel, by simpa [toRawAtom, applyAtom] using hlen, fun idx hidx => ?_⟩
        have hj : idx < rs.arity a0.rel := by simpa [toRawAtom] using hidx
        obtain ⟨s, u, _, _, _, hslot, hbo, hval⟩ := hargs ⟨idx, hj⟩
        have hp_eq : ((toRawAtom a0).2.map (fun x => bVals.getD (idxOfNat bv x) (0, []))).getD idx (0, []) = (s, u) :=
          henc_inj ((hevalB ⟨idx, hj⟩).trans hval)
        rw [hp_eq]
        exact ⟨hslot, hbo⟩
      · right
        have hevj := hevOfNat_mem j
        have hspj := hfIdxEv_spec j
        refine ⟨(evOfNat j).1, hevj.1, (evOfNat j).2, hevj.2.1, hevj.2.2, trivial,
          wEv j, hspj.2.2.1, fIdxEv j, hspj.1, hspj.2.2.2, hspj.2.1, ?_⟩
        dsimp only
        rw [hraw_rEv j]
        obtain ⟨b', hb'_mem, hrel_eq, hbeq, hargs⟩ := hF_to_inF j (applyAtom h a0) haF
        have hbrel : b'.rel = a0.rel := hrel_eq.symm
        refine ⟨toRawAtom b', List.mem_map.mpr ⟨b', hb'_mem, rfl⟩, congrArg Fin.val hbrel,
          by simp [toRawAtom, hbrel], fun idx hidx => ?_⟩
        have hj : idx < rs.arity a0.rel := by simpa [toRawAtom] using hidx
        have hj' : idx < rs.arity b'.rel := hbrel.symm ▸ hj
        have harg' : (toRawAtom b').2.getD idx 0 = b'.args ⟨idx, hj'⟩ := by
          simp [toRawAtom, List.getD_eq_getElem?_getD, hj']
        rw [harg']
        obtain ⟨s, u, _, _, _, hbo, hval, hslot⟩ := hargs ⟨idx, hj⟩
        have hp_eq : ((toRawAtom a0).2.map (fun x => bVals.getD (idxOfNat bv x) (0, []))).getD idx (0, []) = (s, u) :=
          henc_inj ((hevalB ⟨idx, hj⟩).trans hval)
        rw [hp_eq]
        have hslot' : (firings.getD (fIdxEv j) (0, 0, [])).2.2.getD
            (idxOfNat (rHeadVars (toRawRule (rEv j))) (b'.args ⟨idx, hj'⟩)) 0 = s := by
          cases b' with | mk brel' bargs' =>
          dsimp at hrel_eq hbrel hslot
          subst hrel_eq
          exact hslot
        exact ⟨hslot', hbo⟩)
    let evalH := fun x =>
      if memNat evars x then exVals.getD (idxOfNat evars x) (0, [])
      else bVals.getD (idxOfNat bv x) (0, [])
    let h' : ℕ → ℕ := fun x =>
      if memNat evars x then valId (exVals.getD (idxOfNat evars x) (0, []))
      else h x
    refine ⟨h', fun x hx => ?_, fun b0 hb0_mem => ?_⟩
    · have hne : memNat evars x = false := (memNat_eq_false evars x).mpr (fun hm => ((mem_rExistVars_toRaw _ x).mp hm).2 hx)
      simp [h', hne]
    · have hb_sat := hhead_sat (toRawAtom b0) (List.mem_map.mpr ⟨b0, hb0_mem, rfl⟩)
      have heval_eq : ∀ j : Fin (rs.arity b0.rel),
          valId (((toRawAtom b0).2.map evalH).getD j.val (0, [])) = h' (b0.args j) := by
        intro j
        have hj : j.val < (toRawAtom b0).2.length := by simpa [toRawAtom] using j.isLt
        rw [getD_map evalH _ j.val 0 (0, []) hj]
        have harg : (toRawAtom b0).2.getD j.val 0 = b0.args j := by
          simp [toRawAtom, List.getD_eq_getElem?_getD, j.isLt]
        rw [harg]
        set x := b0.args j
        by_cases he : memNat evars x = true
        · simp [evalH, h', he]
        · simp only [evalH, h', he, Bool.false_eq_true, ite_false]
          have hxb : x ∈ bv := by
            by_contra hnb
            exact he ((memNat_eq_true evars x).mpr ((mem_rExistVars_toRaw _ x).mpr
              ⟨⟨b0, hb0_mem, ⟨j, rfl⟩⟩, fun h => hnb ((mem_rBodyVars_toRaw _ x).mpr h)⟩))
          have hsp := (hbVals_spec _ (idxOfNat_lt hxb)).2.2.2
          rw [getD_idxOfNat hxb] at hsp
          exact hsp.symm
      have hat_eq : (⟨⟨(toRawAtom b0).1, b0.rel.isLt⟩,
          fun j : Fin (rs.arity ⟨(toRawAtom b0).1, b0.rel.isLt⟩) =>
            valId (((toRawAtom b0).2.map evalH).getD j.val (0, []))⟩ : Atom rs.numRels rs.arity) =
          applyAtom h' b0 := by
        unfold applyAtom; congr 1; funext j; exact heval_eq j
      have hlen_m : ((toRawAtom b0).2.map evalH).length = rs.arity ⟨(toRawAtom b0).1, b0.rel.isLt⟩ := by
        simp [toRawAtom]
      rcases hb_sat with hD_m | ⟨evS, hevS, evU, hbe, hke, _, hF_m⟩
      · left; exact hat_eq ▸ hD_from_inD (toRawAtom b0).1 b0.rel.isLt _ hlen_m hD_m
      · right
        obtain ⟨j, hj_eq⟩ := hevOfNat_surj (evS, evU) ⟨hevS, hbe, hke⟩
        rw [← hj_eq] at hF_m
        exact ⟨j, trivial, hat_eq ▸ hF_from_inF j (toRawAtom b0).1 b0.rel.isLt _ hlen_m hF_m⟩

lemma h3Target_iff_slotModel {rs : RuleSet} {k : ℕ} :
    H3Target rs k ↔ ∃ M : SlotModel k (toRaw rs), M.Valid :=
  ⟨h3Target_to_slotModel, slotModel_to_h3Target⟩

/-! Part 5: S2S formula builder and semantic equivalence with SlotModel.Valid -/

def fAllN (n : ℕ) (p : S2SProg) : S2SProg :=
  fNeg (fExN n (fNeg p))

def fExSingN : ℕ → ℕ → S2SProg → S2SProg
  | _, 0, p => p
  | ar, n + 1, p => fExSing ar (fExSingN (ar + 1) n p)

def fAllSingN : ℕ → ℕ → S2SProg → S2SProg
  | _, 0, p => p
  | ar, n + 1, p => fAllSing ar (fAllSingN (ar + 1) n p)

def pushSets : List (List Bool → Bool) → (List Bool → ℕ) → (List Bool → ℕ)
  | [], τ => τ
  | X :: Xs, τ => pushSets Xs (pushSet X τ)

lemma testBit_pushSets_shift (Xs : List (List Bool → Bool)) (τ : List Bool → ℕ) (i : ℕ) (w : List Bool) :
    (pushSets Xs τ w).testBit (i + Xs.length) = (τ w).testBit i := by
  induction Xs generalizing τ i with
  | nil => simp [pushSets]
  | cons X Xs ih =>
    simp only [pushSets, List.length_cons, ← Nat.add_assoc]
    have h1 := ih (pushSet X τ) (i + 1)
    rw [show i + 1 + Xs.length = i + Xs.length + 1 from by omega] at h1
    rw [h1, testBit_pushSet_succ]

lemma testBit_pushSets_lt (Xs : List (List Bool → Bool)) (τ : List Bool → ℕ) {j : ℕ}
    (hj : j < Xs.length) (w : List Bool) :
    (pushSets Xs τ w).testBit (Xs.length - 1 - j) = Xs.getD j (fun _ => false) w := by
  induction Xs generalizing τ j with
  | nil => simp at hj
  | cons X Xs ih =>
    cases j with
    | zero =>
      simp only [pushSets, List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, List.getD_cons_zero]
      have h := testBit_pushSets_shift Xs (pushSet X τ) 0 w
      rw [Nat.zero_add, testBit_pushSet_zero] at h
      exact h
    | succ m =>
      simp only [pushSets, List.length_cons, List.getD_cons_succ]
      have hm : m < Xs.length := by simp at hj; omega
      have hidx : Xs.length + 1 - 1 - (m + 1) = Xs.length - 1 - m := by omega
      rw [hidx]
      exact ih (pushSet X τ) hm

lemma rep_fExN {p : S2SProg} {k n : ℕ} {P : (List Bool → ℕ) → Prop}
    (hp : Represents p (k + n) P) :
    Represents (fExN n p) k (fun τ => ∃ Xs : List (List Bool → Bool), Xs.length = n ∧ P (pushSets Xs τ)) := by
  induction n generalizing k P with
  | zero =>
    refine represents_congr (by simpa [fExN] using hp) (fun τ => ?_)
    constructor
    · intro h; exact ⟨[], rfl, h⟩
    · rintro ⟨Xs, hl, h⟩; rw [List.eq_nil_of_length_eq_zero hl] at h; exact h
  | succ m ih =>
    have heq : fExN (m + 1) p = fEx (fExN m p) := by
      simp [fExN, fEx, List.replicate_succ', List.append_assoc]
    rw [heq]
    have h1 : Represents (fExN m p) (k + 1) (fun τ => ∃ Xs : List (List Bool → Bool), Xs.length = m ∧ P (pushSets Xs τ)) :=
      ih (by rw [show k + 1 + m = k + (m + 1) from by omega]; exact hp)
    refine represents_congr (rep_fEx h1) (fun τ => ?_)
    constructor
    · rintro ⟨X, Xs, hl, hP⟩
      exact ⟨X :: Xs, by simp [hl], hP⟩
    · rintro ⟨Xs, hl, hP⟩
      cases Xs with
      | nil => simp at hl
      | cons X Xs' => exact ⟨X, Xs', by simp at hl; omega, hP⟩

lemma rep_fAllN {p : S2SProg} {k n : ℕ} {P : (List Bool → ℕ) → Prop}
    (hp : Represents p (k + n) P) :
    Represents (fAllN n p) k (fun τ => ∀ Xs : List (List Bool → Bool), Xs.length = n → P (pushSets Xs τ)) := by
  refine represents_congr (rep_fNeg (rep_fExN (rep_fNeg hp))) (fun τ => ?_)
  push_neg; rfl

lemma rep_fExSingN {p : S2SProg} {ar n : ℕ} {P : (List Bool → ℕ) → Prop}
    (hp : Represents p (ar + n) P) :
    Represents (fExSingN ar n p) ar
      (fun τ => ∃ us : List (List Bool), us.length = n ∧ P (pushSets (us.map singSet) τ)) := by
  induction n generalizing ar P with
  | zero =>
    refine represents_congr (by simpa [fExSingN] using hp) (fun τ => ?_)
    constructor
    · intro h; exact ⟨[], rfl, h⟩
    · rintro ⟨us, hl, h⟩; rw [List.eq_nil_of_length_eq_zero hl] at h; exact h
  | succ m ih =>
    simp only [fExSingN]
    have h1 := ih (ar := ar + 1) (by rw [show ar + 1 + m = ar + (m + 1) from by omega]; exact hp)
    refine represents_congr (rep_fExSing h1) (fun τ => ?_)
    constructor
    · rintro ⟨u, us, hl, hP⟩; exact ⟨u :: us, by simp [hl], hP⟩
    · rintro ⟨us, hl, hP⟩
      cases us with
      | nil => simp at hl
      | cons u us' => exact ⟨u, us', by simp at hl; omega, hP⟩

lemma rep_fAllSingN {p : S2SProg} {ar n : ℕ} {P : (List Bool → ℕ) → Prop}
    (hp : Represents p (ar + n) P) :
    Represents (fAllSingN ar n p) ar
      (fun τ => ∀ us : List (List Bool), us.length = n → P (pushSets (us.map singSet) τ)) := by
  induction n generalizing ar P with
  | zero =>
    refine represents_congr (by simpa [fAllSingN] using hp) (fun τ => ?_)
    constructor
    · intro h us hl; rw [List.eq_nil_of_length_eq_zero hl]; exact h
    · intro h; exact h [] rfl
  | succ m ih =>
    simp only [fAllSingN]
    have h1 := ih (ar := ar + 1) (by rw [show ar + 1 + m = ar + (m + 1) from by omega]; exact hp)
    refine represents_congr (rep_fAllSing h1) (fun τ => ?_)
    constructor
    · intro h us hl
      cases us with
      | nil => simp at hl
      | cons u us' => exact h u us' (by simp at hl; omega)
    · intro h u us hl; exact h (u :: us) (by simp [hl])

-- Bit layout for SlotModel k raw
def nAtoms (k : ℕ) (raw : RawRuleSet) : ℕ := (allRawAtoms k raw.1).length
def nFirings (k : ℕ) (raw : RawRuleSet) : ℕ := (allRawFirings k raw.2).length
def idxPres (s : ℕ) : ℕ := s
def idxKeep (k s : ℕ) : ℕ := k + s
def idxKind (k s : ℕ) : ℕ := 2 * k + s
def idxEdge (k s₁ s₂ : ℕ) : ℕ := 3 * k + s₁ * k + s₂
def idxDAtom (k aIdx : ℕ) : ℕ := 3 * k + k * k + aIdx
def idxFire (k nA fIdx : ℕ) : ℕ := 3 * k + k * k + nA + fIdx
def baseArity (k : ℕ) (raw : RawRuleSet) : ℕ :=
  3 * k + k * k + nAtoms k raw + nFirings k raw

def slotModelAt (k : ℕ) (raw : RawRuleSet) (off : ℕ) (τ : List Bool → ℕ) : SlotModel k raw where
  pres s w := (τ w).testBit (off + idxPres s)
  keep s w := (τ w).testBit (off + idxKeep k s)
  kind s w := (τ w).testBit (off + idxKind k s)
  edge s₁ s₂ w := (τ w).testBit (off + idxEdge k s₁ s₂)
  dAtom aIdx w := (τ w).testBit (off + idxDAtom k aIdx)
  fire fIdx w := (τ w).testBit (off + idxFire k (nAtoms k raw) fIdx)

lemma slotModelAt_pushSet (k : ℕ) (raw : RawRuleSet) (off : ℕ) (X : List Bool → Bool) (τ : List Bool → ℕ) :
    slotModelAt k raw (off + 1) (pushSet X τ) = slotModelAt k raw off τ := by
  have h : ∀ idx w, (pushSet X τ w).testBit (off + 1 + idx) = (τ w).testBit (off + idx) := by
    intro idx w
    rw [show off + 1 + idx = (off + idx) + 1 from by omega, testBit_pushSet_succ]
  simp only [slotModelAt, h]

lemma slotModelAt_pushSets (k : ℕ) (raw : RawRuleSet) (off : ℕ) (Xs : List (List Bool → Bool)) (τ : List Bool → ℕ) :
    slotModelAt k raw (off + Xs.length) (pushSets Xs τ) = slotModelAt k raw off τ := by
  induction Xs generalizing off τ with
  | nil => simp [pushSets]
  | cons X Xs ih =>
    simp only [pushSets, List.length_cons]
    rw [show off + (Xs.length + 1) = (off + 1) + Xs.length from by omega, ih, slotModelAt_pushSet]

-- Singleton tracking predicate
def IsSing (τ : List Bool → ℕ) (i : ℕ) (u : List Bool) : Prop :=
  ∀ w, (τ w).testBit i = true ↔ w = u

lemma isSing_pushSet_zero (u : List Bool) (τ : List Bool → ℕ) :
    IsSing (pushSet (singSet u) τ) 0 u := by
  intro w; rw [testBit_pushSet_zero]; simp [singSet]

lemma isSing_pushSet_succ {τ : List Bool → ℕ} {i : ℕ} {u : List Bool}
    (h : IsSing τ i u) (X : List Bool → Bool) :
    IsSing (pushSet X τ) (i + 1) u := by
  intro w; rw [testBit_pushSet_succ]; exact h w

lemma isSing_pushSets_shift {τ : List Bool → ℕ} {i : ℕ} {u : List Bool}
    (h : IsSing τ i u) (Xs : List (List Bool → Bool)) :
    IsSing (pushSets Xs τ) (i + Xs.length) u := by
  intro w; rw [testBit_pushSets_shift]; exact h w

lemma isSing_pushSets_map {τ : List Bool → ℕ} {us : List (List Bool)} {j : ℕ} (hj : j < us.length) :
    IsSing (pushSets (us.map singSet) τ) (us.length - 1 - j) (us.getD j []) := by
  intro w
  have hj' : j < (us.map singSet).length := by simpa using hj
  have h1 := testBit_pushSets_lt (us.map singSet) τ hj' w
  simp only [List.length_map] at h1
  rw [h1, getD_map singSet us j [] (fun _ => false) hj]
  simp [singSet]

lemma sing_sub_iff {τ : List Bool → ℕ} {i j : ℕ} {u : List Bool} (hu : IsSing τ i u) :
    (∀ w, (τ w).testBit i = true → (τ w).testBit j = true) ↔ (τ u).testBit j = true := by
  constructor
  · intro h; exact h u ((hu u).mpr rfl)
  · intro h w hw; rw [(hu w).mp hw]; exact h

lemma sing_eq_iff {τ : List Bool → ℕ} {i₁ i₂ : ℕ} {u₁ u₂ : List Bool}
    (h1 : IsSing τ i₁ u₁) (h2 : IsSing τ i₂ u₂) :
    (∀ w, (τ w).testBit i₁ = true → (τ w).testBit i₂ = true) ↔ u₁ = u₂ := by
  rw [sing_sub_iff h1, h2 u₁]

lemma sing_prefix_iff {τ : List Bool → ℕ} {i₁ i₂ : ℕ} {u₁ u₂ : List Bool}
    (h1 : IsSing τ i₁ u₁) (h2 : IsSing τ i₂ u₂) :
    (∀ w₂, (τ w₂).testBit i₂ = true → ∃ w₁, (τ w₁).testBit i₁ = true ∧ w₁ <+: w₂) ↔ u₁ <+: u₂ := by
  constructor
  · intro h
    obtain ⟨w₁, hw1, hp⟩ := h u₂ ((h2 u₂).mpr rfl)
    rw [(h1 w₁).mp hw1] at hp; exact hp
  · intro hp w₂ hw2
    rw [(h2 w₂).mp hw2]
    exact ⟨u₁, (h1 u₁).mpr rfl, hp⟩

lemma rep_fStrictPrefix (k u v : ℕ) :
    Represents (fStrictPrefix k u v) k
      (fun τ => (∀ w₂, (τ w₂).testBit v = true → ∃ w₁, (τ w₁).testBit u = true ∧ w₁ <+: w₂) ∧
        ¬ (∀ w, (τ w).testBit u = true → (τ w).testBit v = true)) :=
  rep_fAnd (rep_fPrefix k u v) (rep_fNeg (rep_fSub k u v))

-- MSO macros for SlotModel predicates
def fBorn (k ar off s u : ℕ) : S2SProg :=
  fAnd (fSub ar u (off + idxPres s)) (fNeg (fSub ar u (off + idxKeep k s)))

def fBirthOf (k ar off s u w : ℕ) : S2SProg :=
  fAnd (fBorn k ar off s u)
    (fAnd (fPrefix ar u w)
      (fAllSing ar (fImp
        (fAnd (fStrictPrefix (ar + 1) (u + 1) 0) (fPrefix (ar + 1) 0 (w + 1)))
        (fSub (ar + 1) 0 (off + 1 + idxKeep k s)))))

def fDirectE (k ar off s₁ u₁ s₂ u₂ : ℕ) : S2SProg :=
  fExSing ar (fAnd (fBirthOf k (ar + 1) (off + 1) s₁ (u₁ + 1) 0)
    (fAnd (fBirthOf k (ar + 1) (off + 1) s₂ (u₂ + 1) 0)
      (fSub (ar + 1) 0 (off + 1 + idxEdge k s₁ s₂))))

def fClosedE (k ar off : ℕ) : S2SProg :=
  -- Assumes bits 0 .. k-1 are Z_{k-1} .. Z_0 (so Z_a is at bit k - 1 - a), and off ≥ k
  fAndList ar ((List.range k).flatMap fun a =>
    (List.range k).map fun b =>
      fAllSing ar (fAllSing (ar + 1) (fImp
        (fAnd (fSub (ar + 2) 1 (k - 1 - a + 2))
          (fDirectE k (ar + 2) (off + 2) a 1 b 0))
        (fSub (ar + 2) 0 (k - 1 - b + 2)))))

def fReflTransE (k ar off s₁ u₁ s₂ u₂ : ℕ) : S2SProg :=
  fAllN k (fImp
    (fAnd (fSub (ar + k) (u₁ + k) (k - 1 - s₁)) (fClosedE k (ar + k) (off + k)))
    (fSub (ar + k) (u₂ + k) (k - 1 - s₂)))

def fTransE (k ar off s₁ u₁ s₂ u₂ : ℕ) : S2SProg :=
  fAllN k (fImp
    (fAnd
      (fAndList (ar + k) ((List.range k).map fun b =>
        fAllSing (ar + k) (fImp
          (fDirectE k (ar + k + 1) (off + k + 1) s₁ (u₁ + k + 1) b 0)
          (fSub (ar + k + 1) 0 (k - 1 - b + 1)))))
      (fClosedE k (ar + k) (off + k)))
    (fSub (ar + k) (u₂ + k) (k - 1 - s₂)))

-- Helper: list of bit positions for a list of (slot, bitIdx) pairs
def fInD (k ar off : ℕ) (atoms : List RawAtom) (rel : ℕ) (vals : List (ℕ × ℕ)) : S2SProg :=
  fOrList ar ((List.range atoms.length).map fun aIdx =>
    let ra := atoms.getD aIdx (0, [])
    if decide (ra.1 = rel ∧ ra.2.length = vals.length ∧
        (List.range vals.length).all (fun j => decide (ra.2.getD j 0 = (vals.getD j (0, 0)).1))) then
      fExSing ar (fAnd (fSub (ar + 1) 0 (off + 1 + idxDAtom k aIdx))
        (fAndList (ar + 1) (vals.map fun p => fBirthOf k (ar + 1) (off + 1) p.1 (p.2 + 1) 0)))
    else fFalse ar)

def fInF (k nA ar off : ℕ) (rules : List RawRule) (firings : List (ℕ × ℕ × List ℕ))
    (evS evU rel : ℕ) (vals : List (ℕ × ℕ)) : S2SProg :=
  fOrList ar ((List.range firings.length).map fun fIdx =>
    let f := firings.getD fIdx (0, 0, [])
    let r := rules.getD f.2.1 ([], [])
    let hv := rHeadVars r
    if decide (f.1 = evS ∧
        r.2.any (fun b => decide (b.1 = rel ∧ b.2.length = vals.length ∧
          (List.range vals.length).all (fun j =>
            decide (f.2.2.getD (idxOfNat hv (b.2.getD j 0)) 0 = (vals.getD j (0, 0)).1))))) then
      fExSing ar (fAnd (fBirthOf k (ar + 1) (off + 1) evS (evU + 1) 0)
        (fAnd (fSub (ar + 1) 0 (off + 1 + idxFire k nA fIdx))
          (fAndList (ar + 1) (vals.map fun p => fBirthOf k (ar + 1) (off + 1) p.1 (p.2 + 1) 0))))
    else fFalse ar)

def fEvCond (k ar off mode curS curU evS evU : ℕ) : S2SProg :=
  match mode with
  | 0 => fTrue ar
  | 1 => fTransE k ar off evS evU curS curU
  | _ => fNeg (fReflTransE k ar off curS curU evS evU)

def fInInst (k nA ar off mode curS curU : ℕ)
    (atoms : List RawAtom) (rules : List RawRule) (firings : List (ℕ × ℕ × List ℕ))
    (rel : ℕ) (vals : List (ℕ × ℕ)) : S2SProg :=
  fOr (fInD k ar off atoms rel vals)
    (fOrList ar ((List.range k).map fun evS =>
      fExSing ar (fAnd (fBorn k (ar + 1) (off + 1) evS 0)
        (fAnd (fSub (ar + 1) 0 (off + 1 + idxKind k evS))
          (fAnd (fEvCond k (ar + 1) (off + 1) mode curS (curU + 1) evS 0)
            (fInF k nA (ar + 1) (off + 1) rules firings evS 0 rel
              (vals.map fun p => (p.1, p.2 + 1))))))))

def fOccInU (k nA ar off curS curU : ℕ)
    (atoms : List RawAtom) (firings : List (ℕ × ℕ × List ℕ)) (valS valU : ℕ) : S2SProg :=
  fOr
    (fExSing ar (fAnd (fBirthOf k (ar + 1) (off + 1) valS (valU + 1) 0)
      (fOrList (ar + 1) ((List.range atoms.length).map fun aIdx =>
        if memNat (atoms.getD aIdx (0, [])).2 valS then
          fSub (ar + 1) 0 (off + 1 + idxDAtom k aIdx)
        else fFalse (ar + 1)))))
    (fOrList ar ((List.range k).map fun evS =>
      fExSing ar (fAnd (fBorn k (ar + 1) (off + 1) evS 0)
        (fAnd (fSub (ar + 1) 0 (off + 1 + idxKind k evS))
          (fAnd (fNeg (fReflTransE k (ar + 1) (off + 1) curS (curU + 1) evS 0))
            (fExSing (ar + 1) (fAnd (fBirthOf k (ar + 2) (off + 2) evS 1 0)
              (fAnd (fBirthOf k (ar + 2) (off + 2) valS (valU + 2) 0)
                (fOrList (ar + 2) ((List.range firings.length).map fun fIdx =>
                  let f := firings.getD fIdx (0, 0, [])
                  if decide (f.1 = evS ∧ memNat f.2.2 valS = true) then
                    fSub (ar + 2) 0 (off + 2 + idxFire k nA fIdx)
                  else fFalse (ar + 2)))))))))))

-- Split SlotModel.Valid S2S body into 4 modular pieces (arity = baseArity k raw, offset = 0)
def fValidStruct (k : ℕ) (raw : RawRuleSet) : S2SProg :=
  let atoms := allRawAtoms k raw.1
  let firings := allRawFirings k raw.2
  let nA := atoms.length
  let ar := baseArity k raw
  let c1 := fAndList ar ((List.range k).map fun s =>
    fAllSing ar (fImp (fIsRoot (ar + 1) 0) (fNeg (fSub (ar + 1) 0 (1 + idxKeep k s)))))
  let c2 := fAndList ar ((List.range k).map fun s =>
    fSub ar (idxKeep k s) (idxPres s))
  let c3 := fAndList ar ((List.range k).map fun s =>
    fAllSing ar (fAnd
      (fImp (fSucc0 (ar + 1) 0 (1 + idxKeep k s))
        (fAnd (fSub (ar + 1) 0 (1 + idxPres s))
          (fIff (fSub (ar + 1) 0 (1 + idxKind k s)) (fSucc0 (ar + 1) 0 (1 + idxKind k s)))))
      (fImp (fSucc1 (ar + 1) 0 (1 + idxKeep k s))
        (fAnd (fSub (ar + 1) 0 (1 + idxPres s))
          (fIff (fSub (ar + 1) 0 (1 + idxKind k s)) (fSucc1 (ar + 1) 0 (1 + idxKind k s)))))))
  let c4 := fAndList ar ((List.range nA).map fun aIdx =>
    fAndList ar ((atoms.getD aIdx (0, [])).2.map fun s =>
      fAnd (fSub ar (idxDAtom k aIdx) (idxPres s))
        (fDisjoint ar (idxDAtom k aIdx) (idxKind k s))))
  let c5 := fAndList ar ((List.range k).flatMap fun s₁ =>
    (List.range k).map fun s₂ =>
      fAnd (fSub ar (idxEdge k s₁ s₂) (idxPres s₁))
        (fAnd (fSub ar (idxEdge k s₁ s₂) (idxKind k s₁))
          (fAnd (fSub ar (idxEdge k s₁ s₂) (idxPres s₂))
            (fSub ar (idxEdge k s₁ s₂) (idxKind k s₂)))))
  let c6 := fAndList ar ((List.range firings.length).map fun fIdx =>
    let f := firings.getD fIdx (0, 0, [])
    fAnd (fSub ar (idxFire k nA fIdx) (idxPres f.1))
      (fAnd (fSub ar (idxFire k nA fIdx) (idxKind k f.1))
        (fAndList ar (f.2.2.map fun s =>
          fAnd (fSub ar (idxFire k nA fIdx) (idxPres s))
            (fDisjoint ar (idxFire k nA fIdx) (idxKind k s))))))
  let c7 := fAndList ar ((List.range nA).map fun aIdx =>
    fFinite ar (idxDAtom k aIdx))
  fAndList ar [c1, c2, c3, c4, c5, c6, c7]

def fValidEv (k : ℕ) (raw : RawRuleSet) : S2SProg :=
  let firings := allRawFirings k raw.2
  let nA := nAtoms k raw
  let ar := baseArity k raw
  let c8 := fOrList ar ((List.range k).map fun s =>
    fEx (fAnd
      (fAllSing (ar + 1) (fIff (fSub (ar + 2) 0 1)
        (fAnd (fBorn k (ar + 2) 2 s 0) (fSub (ar + 2) 0 (2 + idxKind k s)))))
      (fInfinite (ar + 1) 0)))
  let c9 := fAndList ar ((List.range k).map fun s =>
    fAllSing ar (fImp (fAnd (fBorn k (ar + 1) 1 s 0) (fSub (ar + 1) 0 (1 + idxKind k s)))
      (fAnd
        (fExSing (ar + 1) (fOrList (ar + 2) ((List.range firings.length).map fun fIdx =>
          if (firings.getD fIdx (0, 0, [])).1 = s then
            fAnd (fBirthOf k (ar + 2) 2 s 1 0) (fSub (ar + 2) 0 (2 + idxFire k nA fIdx))
          else fFalse (ar + 2))))
        (fAllSing (ar + 1) (fAllSing (ar + 2) (fAndList (ar + 3)
          ((List.range firings.length).flatMap fun f₁ =>
            (List.range firings.length).map fun f₂ =>
              if decide ((firings.getD f₁ (0, 0, [])).1 = s ∧ (firings.getD f₂ (0, 0, [])).1 = s) then
                fImp
                  (fAnd (fBirthOf k (ar + 3) 3 s 2 1)
                    (fAnd (fBirthOf k (ar + 3) 3 s 2 0)
                      (fAnd (fSub (ar + 3) 1 (3 + idxFire k nA f₁))
                        (fSub (ar + 3) 0 (3 + idxFire k nA f₂)))))
                  (if f₁ = f₂ then fSub (ar + 3) 1 0 else fFalse (ar + 3))
              else fTrue (ar + 3))))))))
  let c10 := fAndList ar ((List.range k).map fun s =>
    fAllSing ar (fImp (fAnd (fBorn k (ar + 1) 1 s 0) (fSub (ar + 1) 0 (1 + idxKind k s)))
      (fNeg (fTransE k (ar + 1) 1 s 0 s 0))))
  let c11 := fAndList ar ((List.range k).map fun s =>
    fAllSing ar (fImp (fAnd (fBorn k (ar + 1) 1 s 0) (fSub (ar + 1) 0 (1 + idxKind k s)))
      (fAndList (ar + 1) ((List.range k).map fun s' =>
        fEx (fAnd
          (fAllSing (ar + 2) (fIff (fSub (ar + 3) 0 1)
            (fAnd (fBorn k (ar + 3) 3 s' 0)
              (fAnd (fSub (ar + 3) 0 (3 + idxKind k s'))
                (fTransE k (ar + 3) 3 s' 0 s 2)))))
          (fFinite (ar + 2) 0))))))
  fAndList ar [c8, c9, c10, c11]

def fValidFire (k : ℕ) (raw : RawRuleSet) : S2SProg :=
  let atoms := allRawAtoms k raw.1
  let firings := allRawFirings k raw.2
  let nA := atoms.length
  let ar := baseArity k raw
  fAndList ar ((List.range firings.length).map fun fIdx =>
    let f := firings.getD fIdx (0, 0, [])
    let r := raw.2.getD f.2.1 ([], [])
    let hv := rHeadVars r
    let bov := rBodyOnlyVars r
    let evars := rExistVars r
    let nh := hv.length
    let nb := bov.length
    let ne := evars.length
    fAllSing ar (fImp (fSub (ar + 1) 0 (1 + idxFire k nA fIdx))
      (fExSing (ar + 1) (fAnd (fBirthOf k (ar + 2) 2 f.1 0 1)
        (fExSingN (ar + 2) nh (fAnd
          (fAndList (ar + 2 + nh) ((List.range nh).map fun j =>
            fBirthOf k (ar + 2 + nh) (2 + nh) (f.2.2.getD j 0) (nh - 1 - j) (nh + 1)))
          (fAnd
            (fOrList (ar + 2 + nh) ((allTuples k nb).map fun bSlots =>
              fExSingN (ar + 2 + nh) nb (fAnd
                (fAndList (ar + 2 + nh + nb) ((List.range nb).map fun j =>
                  fAnd (fBorn k (ar + 2 + nh + nb) (2 + nh + nb) (bSlots.getD j 0) (nb - 1 - j))
                    (fNeg (fSub (ar + 2 + nh + nb) (nb - 1 - j) (2 + nh + nb + idxKind k (bSlots.getD j 0))))))
                (fAndList (ar + 2 + nh + nb) (r.1.map fun a =>
                  fInInst k nA (ar + 2 + nh + nb) (2 + nh + nb) 1 f.1 (nh + nb) atoms raw.2 firings a.1
                    (a.2.map fun x =>
                      if memNat bov x then (bSlots.getD (idxOfNat bov x) 0, nb - 1 - idxOfNat bov x)
                      else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + nb)))))))
            (fAnd
              (fNeg (fOrList (ar + 2 + nh) ((allTuples k ne).map fun eSlots =>
                fExSingN (ar + 2 + nh) ne (fAnd
                  (fAndList (ar + 2 + nh + ne) ((List.range ne).map fun j =>
                    fAnd (fBorn k (ar + 2 + nh + ne) (2 + nh + ne) (eSlots.getD j 0) (ne - 1 - j))
                      (fNeg (fSub (ar + 2 + nh + ne) (ne - 1 - j) (2 + nh + ne + idxKind k (eSlots.getD j 0))))))
                  (fAndList (ar + 2 + nh + ne) (r.2.map fun b =>
                    fInInst k nA (ar + 2 + nh + ne) (2 + nh + ne) 2 f.1 (nh + ne) atoms raw.2 firings b.1
                      (b.2.map fun x =>
                        if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
                        else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + ne))))))))
              (fAndList (ar + 2 + nh) (evars.map fun x =>
                fNeg (fOccInU k nA (ar + 2 + nh) (2 + nh) f.1 nh atoms firings
                  (f.2.2.getD (idxOfNat hv x) 0) (nh - 1 - idxOfNat hv x))))))))))))

def fValidModel (k : ℕ) (raw : RawRuleSet) : S2SProg :=
  let atoms := allRawAtoms k raw.1
  let firings := allRawFirings k raw.2
  let nA := atoms.length
  let ar := baseArity k raw
  fAndList ar ((List.range raw.2.length).map fun rIdx =>
    let r := raw.2.getD rIdx ([], [])
    let bv := rBodyVars r
    let evars := rExistVars r
    let nb := bv.length
    let ne := evars.length
    fAndList ar ((allTuples k nb).map fun bSlots =>
      fAllSingN ar nb (fImp
        (fAnd
          (fAndList (ar + nb) ((List.range nb).map fun j =>
            fAnd (fBorn k (ar + nb) nb (bSlots.getD j 0) (nb - 1 - j))
              (fNeg (fSub (ar + nb) (nb - 1 - j) (nb + idxKind k (bSlots.getD j 0))))))
          (fAndList (ar + nb) (r.1.map fun a =>
            fInInst k nA (ar + nb) nb 0 0 0 atoms raw.2 firings a.1
              (a.2.map fun x => (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x)))))
        (fOrList (ar + nb) ((allTuples k ne).map fun eSlots =>
          fExSingN (ar + nb) ne (fAnd
            (fAndList (ar + nb + ne) ((List.range ne).map fun j =>
              fAnd (fBorn k (ar + nb + ne) (nb + ne) (eSlots.getD j 0) (ne - 1 - j))
                (fNeg (fSub (ar + nb + ne) (ne - 1 - j) (nb + ne + idxKind k (eSlots.getD j 0))))))
            (fAndList (ar + nb + ne) (r.2.map fun b =>
              fInInst k nA (ar + nb + ne) (nb + ne) 0 0 0 atoms raw.2 firings b.1
                (b.2.map fun x =>
                  if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
                  else (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x + ne))))))))))

def fValidBody (k : ℕ) (raw : RawRuleSet) : S2SProg :=
  fAnd (fValidStruct k raw) (fAnd (fValidEv k raw) (fAnd (fValidFire k raw) (fValidModel k raw)))

def buildS2S (k : ℕ) (raw : RawRuleSet) : S2SProg :=
  fExN (baseArity k raw) (fValidBody k raw)

/-! Part 5B: HasArity + semOf semantic proofs for buildS2S -/

def semOfRaw (p : S2SProg) : (List Bool → ℕ) → Prop :=
  match p.foldl evalStep [] with
  | (_, P) :: _ => P
  | [] => fun _ => False

structure semOf (p : S2SProg) (τ : List Bool → ℕ) : Prop where
  val : semOfRaw p τ

structure HasArity (p : S2SProg) (ar : ℕ) : Prop where
  rep : Represents p ar (semOf p)

lemma hasArity_of_rep {p : S2SProg} {ar : ℕ} {P : (List Bool → ℕ) → Prop}
    (h : Represents p ar P) : HasArity p ar ∧ ∀ τ, semOf p τ ↔ P τ := by
  have hraw : semOfRaw p = P := by
    unfold semOfRaw; rw [h []]
  have hiff : ∀ τ, semOf p τ ↔ P τ := fun τ =>
    ⟨fun hs => hraw ▸ hs.val, fun hp => ⟨hraw.symm ▸ hp⟩⟩
  have hsem : semOf p = P := funext fun τ => propext (hiff τ)
  exact ⟨⟨by rwa [hsem]⟩, hiff⟩

lemma ha_fSub (k i j : ℕ) : HasArity (fSub k i j) k := (hasArity_of_rep (rep_fSub k i j)).1
lemma sem_fSub (k i j : ℕ) (τ) : semOf (fSub k i j) τ ↔ ∀ w, (τ w).testBit i = true → (τ w).testBit j = true :=
  (hasArity_of_rep (rep_fSub k i j)).2 τ

lemma ha_fSucc0 (k i j : ℕ) : HasArity (fSucc0 k i j) k := (hasArity_of_rep (rep_fSucc0 k i j)).1
lemma sem_fSucc0 (k i j : ℕ) (τ) : semOf (fSucc0 k i j) τ ↔ ∀ w, (τ w).testBit i = true → (τ (w ++ [false])).testBit j = true :=
  (hasArity_of_rep (rep_fSucc0 k i j)).2 τ

lemma ha_fSucc1 (k i j : ℕ) : HasArity (fSucc1 k i j) k := (hasArity_of_rep (rep_fSucc1 k i j)).1
lemma sem_fSucc1 (k i j : ℕ) (τ) : semOf (fSucc1 k i j) τ ↔ ∀ w, (τ w).testBit i = true → (τ (w ++ [true])).testBit j = true :=
  (hasArity_of_rep (rep_fSucc1 k i j)).2 τ

lemma ha_fTrue (k : ℕ) : HasArity (fTrue k) k := (hasArity_of_rep (rep_fTrue k)).1
lemma sem_fTrue (k : ℕ) (τ) : semOf (fTrue k) τ ↔ True := (hasArity_of_rep (rep_fTrue k)).2 τ

lemma ha_fFalse (k : ℕ) : HasArity (fFalse k) k := (hasArity_of_rep (rep_fFalse k)).1
lemma sem_fFalse (k : ℕ) (τ) : semOf (fFalse k) τ ↔ False := (hasArity_of_rep (rep_fFalse k)).2 τ

lemma ha_fOr {p₁ p₂ k} (h₁ : HasArity p₁ k) (h₂ : HasArity p₂ k) : HasArity (fOr p₁ p₂) k :=
  (hasArity_of_rep (rep_fOr h₁.rep h₂.rep)).1
lemma sem_fOr {p₁ p₂ k} (h₁ : HasArity p₁ k) (h₂ : HasArity p₂ k) (τ) :
    semOf (fOr p₁ p₂) τ ↔ semOf p₁ τ ∨ semOf p₂ τ := (hasArity_of_rep (rep_fOr h₁.rep h₂.rep)).2 τ

lemma ha_fNeg {p k} (h : HasArity p k) : HasArity (fNeg p) k := (hasArity_of_rep (rep_fNeg h.rep)).1
lemma sem_fNeg {p k} (h : HasArity p k) (τ) : semOf (fNeg p) τ ↔ ¬ semOf p τ :=
  (hasArity_of_rep (rep_fNeg h.rep)).2 τ

lemma ha_fAnd {p₁ p₂ k} (h₁ : HasArity p₁ k) (h₂ : HasArity p₂ k) : HasArity (fAnd p₁ p₂) k :=
  (hasArity_of_rep (rep_fAnd h₁.rep h₂.rep)).1
lemma sem_fAnd {p₁ p₂ k} (h₁ : HasArity p₁ k) (h₂ : HasArity p₂ k) (τ) :
    semOf (fAnd p₁ p₂) τ ↔ semOf p₁ τ ∧ semOf p₂ τ := (hasArity_of_rep (rep_fAnd h₁.rep h₂.rep)).2 τ

lemma ha_fImp {p₁ p₂ k} (h₁ : HasArity p₁ k) (h₂ : HasArity p₂ k) : HasArity (fImp p₁ p₂) k :=
  (hasArity_of_rep (rep_fImp h₁.rep h₂.rep)).1
lemma sem_fImp {p₁ p₂ k} (h₁ : HasArity p₁ k) (h₂ : HasArity p₂ k) (τ) :
    semOf (fImp p₁ p₂) τ ↔ (semOf p₁ τ → semOf p₂ τ) := (hasArity_of_rep (rep_fImp h₁.rep h₂.rep)).2 τ

lemma ha_fIff {p₁ p₂ k} (h₁ : HasArity p₁ k) (h₂ : HasArity p₂ k) : HasArity (fIff p₁ p₂) k :=
  (hasArity_of_rep (rep_fIff h₁.rep h₂.rep)).1
lemma sem_fIff {p₁ p₂ k} (h₁ : HasArity p₁ k) (h₂ : HasArity p₂ k) (τ) :
    semOf (fIff p₁ p₂) τ ↔ (semOf p₁ τ ↔ semOf p₂ τ) := (hasArity_of_rep (rep_fIff h₁.rep h₂.rep)).2 τ

lemma ha_fEx {p k} (h : HasArity p (k + 1)) : HasArity (fEx p) k := (hasArity_of_rep (rep_fEx h.rep)).1
lemma sem_fEx {p k} (h : HasArity p (k + 1)) (τ) :
    semOf (fEx p) τ ↔ ∃ X, semOf p (pushSet X τ) := (hasArity_of_rep (rep_fEx h.rep)).2 τ

lemma ha_fAll {p k} (h : HasArity p (k + 1)) : HasArity (fAll p) k := (hasArity_of_rep (rep_fAll h.rep)).1
lemma sem_fAll {p k} (h : HasArity p (k + 1)) (τ) :
    semOf (fAll p) τ ↔ ∀ X, semOf p (pushSet X τ) := (hasArity_of_rep (rep_fAll h.rep)).2 τ

lemma ha_fExSing {p k} (h : HasArity p (k + 1)) : HasArity (fExSing k p) k :=
  (hasArity_of_rep (rep_fExSing h.rep)).1
lemma sem_fExSing {p k} (h : HasArity p (k + 1)) (τ) :
    semOf (fExSing k p) τ ↔ ∃ u, semOf p (pushSet (singSet u) τ) :=
  (hasArity_of_rep (rep_fExSing h.rep)).2 τ

lemma ha_fAllSing {p k} (h : HasArity p (k + 1)) : HasArity (fAllSing k p) k :=
  (hasArity_of_rep (rep_fAllSing h.rep)).1
lemma sem_fAllSing {p k} (h : HasArity p (k + 1)) (τ) :
    semOf (fAllSing k p) τ ↔ ∀ u, semOf p (pushSet (singSet u) τ) :=
  (hasArity_of_rep (rep_fAllSing h.rep)).2 τ

lemma ha_fExN {p k n} (h : HasArity p (k + n)) : HasArity (fExN n p) k :=
  (hasArity_of_rep (rep_fExN h.rep)).1
lemma sem_fExN {p k n} (h : HasArity p (k + n)) (τ) :
    semOf (fExN n p) τ ↔ ∃ Xs : List (List Bool → Bool), Xs.length = n ∧ semOf p (pushSets Xs τ) :=
  (hasArity_of_rep (rep_fExN h.rep)).2 τ

lemma ha_fAllN {p k n} (h : HasArity p (k + n)) : HasArity (fAllN n p) k :=
  (hasArity_of_rep (rep_fAllN h.rep)).1
lemma sem_fAllN {p k n} (h : HasArity p (k + n)) (τ) :
    semOf (fAllN n p) τ ↔ ∀ Xs : List (List Bool → Bool), Xs.length = n → semOf p (pushSets Xs τ) :=
  (hasArity_of_rep (rep_fAllN h.rep)).2 τ

lemma ha_fExSingN {p ar n} (h : HasArity p (ar + n)) : HasArity (fExSingN ar n p) ar :=
  (hasArity_of_rep (rep_fExSingN h.rep)).1
lemma sem_fExSingN {p ar n} (h : HasArity p (ar + n)) (τ) :
    semOf (fExSingN ar n p) τ ↔ ∃ us : List (List Bool), us.length = n ∧ semOf p (pushSets (us.map singSet) τ) :=
  (hasArity_of_rep (rep_fExSingN h.rep)).2 τ

lemma ha_fAllSingN {p ar n} (h : HasArity p (ar + n)) : HasArity (fAllSingN ar n p) ar :=
  (hasArity_of_rep (rep_fAllSingN h.rep)).1
lemma sem_fAllSingN {p ar n} (h : HasArity p (ar + n)) (τ) :
    semOf (fAllSingN ar n p) τ ↔ ∀ us : List (List Bool), us.length = n → semOf p (pushSets (us.map singSet) τ) :=
  (hasArity_of_rep (rep_fAllSingN h.rep)).2 τ

lemma ha_fAndList {k : ℕ} {ps : List S2SProg} (h : ∀ p ∈ ps, HasArity p k) :
    HasArity (fAndList k ps) k := by
  induction ps with
  | nil => exact ha_fTrue k
  | cons p ps ih => exact ha_fAnd (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

lemma sem_fAndList {k : ℕ} {ps : List S2SProg} (h : ∀ p ∈ ps, HasArity p k) (τ) :
    semOf (fAndList k ps) τ ↔ ∀ p ∈ ps, semOf p τ := by
  induction ps with
  | nil => simp [fAndList, sem_fTrue]
  | cons p ps ih =>
    change semOf (fAnd p (fAndList k ps)) τ ↔ ∀ q ∈ p :: ps, semOf q τ
    rw [sem_fAnd (h p (by simp)) (ha_fAndList fun q hq => h q (by simp [hq])),
      ih (fun q hq => h q (by simp [hq]))]
    simp

lemma ha_fOrList {k : ℕ} {ps : List S2SProg} (h : ∀ p ∈ ps, HasArity p k) :
    HasArity (fOrList k ps) k := by
  induction ps with
  | nil => exact ha_fFalse k
  | cons p ps ih => exact ha_fOr (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

lemma sem_fOrList {k : ℕ} {ps : List S2SProg} (h : ∀ p ∈ ps, HasArity p k) (τ) :
    semOf (fOrList k ps) τ ↔ ∃ p ∈ ps, semOf p τ := by
  induction ps with
  | nil => simp [fOrList, sem_fFalse]
  | cons p ps ih =>
    change semOf (fOr p (fOrList k ps)) τ ↔ ∃ q ∈ p :: ps, semOf q τ
    rw [sem_fOr (h p (by simp)) (ha_fOrList fun q hq => h q (by simp [hq])),
      ih (fun q hq => h q (by simp [hq]))]
    simp

private lemma ha_fAndList_nil (k : ℕ) : HasArity (fAndList k []) k := ha_fTrue k

private lemma ha_fAndList_cons {k : ℕ} {p : S2SProg} {ps : List S2SProg}
    (hp : HasArity p k) (hps : HasArity (fAndList k ps) k) :
    HasArity (fAndList k (p :: ps)) k :=
  ha_fAnd hp hps

private lemma sem_fAndList_cons {k : ℕ} {p : S2SProg} {ps : List S2SProg}
    (hp : HasArity p k) (hps : HasArity (fAndList k ps) k) (τ) :
    semOf (fAndList k (p :: ps)) τ ↔ semOf p τ ∧ semOf (fAndList k ps) τ :=
  sem_fAnd hp hps τ

private lemma forall_mem_map_iff {α β : Type*} {l : List α} {f : α → β} {P : β → Prop} :
    (∀ y ∈ l.map f, P y) ↔ ∀ x ∈ l, P (f x) := by
  constructor
  · intro h x hx; exact h (f x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro h y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact h x hx

private lemma exists_mem_map_iff {α β : Type*} {l : List α} {f : α → β} {P : β → Prop} :
    (∃ y ∈ l.map f, P y) ↔ ∃ x ∈ l, P (f x) := by
  constructor
  · rintro ⟨_, hy, hP⟩; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact ⟨x, hx, hP⟩
  · rintro ⟨x, hx, hP⟩; exact ⟨f x, List.mem_map.mpr ⟨x, hx, rfl⟩, hP⟩

private lemma ha_fAndList_map {α : Type*} {ar : ℕ} {l : List α} {f : α → S2SProg}
    (h : ∀ x ∈ l, HasArity (f x) ar) : HasArity (fAndList ar (l.map f)) ar :=
  ha_fAndList (by intro p hp; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp; exact h x hx)

private lemma ha_fOrList_map {α : Type*} {ar : ℕ} {l : List α} {f : α → S2SProg}
    (h : ∀ x ∈ l, HasArity (f x) ar) : HasArity (fOrList ar (l.map f)) ar :=
  ha_fOrList (by intro p hp; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp; exact h x hx)

private lemma ha_fAndList_flatMap {α β : Type*} {ar : ℕ} {l₁ : List α} {l₂ : α → List β} {f : α → β → S2SProg}
    (h : ∀ x ∈ l₁, ∀ y ∈ l₂ x, HasArity (f x y) ar) :
    HasArity (fAndList ar (l₁.flatMap fun x => (l₂ x).map fun y => f x y)) ar :=
  ha_fAndList (by
    intro p hp
    obtain ⟨x, hx, hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp'
    exact h x hx y hy)

private lemma sem_fAndList_map {α : Type*} {ar : ℕ} {l : List α} {f : α → S2SProg}
    (h : ∀ x ∈ l, HasArity (f x) ar) (τ) :
    semOf (fAndList ar (l.map f)) τ ↔ ∀ x ∈ l, semOf (f x) τ := by
  rw [sem_fAndList (by intro p hp; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp; exact h x hx), forall_mem_map_iff]

private lemma sem_fOrList_map {α : Type*} {ar : ℕ} {l : List α} {f : α → S2SProg}
    (h : ∀ x ∈ l, HasArity (f x) ar) (τ) :
    semOf (fOrList ar (l.map f)) τ ↔ ∃ x ∈ l, semOf (f x) τ := by
  rw [sem_fOrList (by intro p hp; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp; exact h x hx), exists_mem_map_iff]

private lemma sem_fAndList_flatMap {α β : Type*} {ar : ℕ} {l₁ : List α} {l₂ : α → List β} {f : α → β → S2SProg}
    (h : ∀ x ∈ l₁, ∀ y ∈ l₂ x, HasArity (f x y) ar) (τ) :
    semOf (fAndList ar (l₁.flatMap fun x => (l₂ x).map fun y => f x y)) τ ↔
      ∀ x ∈ l₁, ∀ y ∈ l₂ x, semOf (f x y) τ := by
  rw [sem_fAndList (by
    intro p hp
    obtain ⟨x, hx, hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp'
    exact h x hx y hy)]
  constructor
  · intro hall x hx y hy
    exact hall _ (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩)
  · intro hall p hp
    obtain ⟨x, hx, hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp'
    exact hall x hx y hy

private lemma ha_fAndList7 {ar : ℕ} {p₁ p₂ p₃ p₄ p₅ p₆ p₇ : S2SProg}
    (h1 : HasArity p₁ ar) (h2 : HasArity p₂ ar) (h3 : HasArity p₃ ar) (h4 : HasArity p₄ ar)
    (h5 : HasArity p₅ ar) (h6 : HasArity p₆ ar) (h7 : HasArity p₇ ar) :
    HasArity (fAndList ar [p₁, p₂, p₃, p₄, p₅, p₆, p₇]) ar :=
  ha_fAndList_cons h1 (ha_fAndList_cons h2 (ha_fAndList_cons h3
    (ha_fAndList_cons h4 (ha_fAndList_cons h5 (ha_fAndList_cons h6 (ha_fAndList_cons h7 (ha_fAndList_nil ar)))))))

private lemma ha_fAndList4 {ar : ℕ} {p₁ p₂ p₃ p₄ : S2SProg}
    (h1 : HasArity p₁ ar) (h2 : HasArity p₂ ar) (h3 : HasArity p₃ ar) (h4 : HasArity p₄ ar) :
    HasArity (fAndList ar [p₁, p₂, p₃, p₄]) ar :=
  ha_fAndList_cons h1 (ha_fAndList_cons h2 (ha_fAndList_cons h3 (ha_fAndList_cons h4 (ha_fAndList_nil ar))))

private lemma sem_fAndList7 {ar : ℕ} {p₁ p₂ p₃ p₄ p₅ p₆ p₇ : S2SProg} {τ}
    (h1 : HasArity p₁ ar) (h2 : HasArity p₂ ar) (h3 : HasArity p₃ ar) (h4 : HasArity p₄ ar)
    (h5 : HasArity p₅ ar) (h6 : HasArity p₆ ar) (h7 : HasArity p₇ ar) :
    semOf (fAndList ar [p₁, p₂, p₃, p₄, p₅, p₆, p₇]) τ ↔
      semOf p₁ τ ∧ semOf p₂ τ ∧ semOf p₃ τ ∧ semOf p₄ τ ∧ semOf p₅ τ ∧ semOf p₆ τ ∧ semOf p₇ τ := by
  have ha7 := ha_fAndList_cons h7 (ha_fAndList_nil ar)
  have ha6 := ha_fAndList_cons h6 ha7
  have ha5 := ha_fAndList_cons h5 ha6
  have ha4 := ha_fAndList_cons h4 ha5
  have ha3 := ha_fAndList_cons h3 ha4
  have ha2 := ha_fAndList_cons h2 ha3
  rw [sem_fAndList_cons h1 ha2, sem_fAndList_cons h2 ha3, sem_fAndList_cons h3 ha4,
    sem_fAndList_cons h4 ha5, sem_fAndList_cons h5 ha6, sem_fAndList_cons h6 ha7,
    sem_fAndList_cons h7 (ha_fAndList_nil ar),
    show semOf (fAndList ar []) τ ↔ True from sem_fTrue ar τ, and_true]

private lemma sem_fAndList4 {ar : ℕ} {p₁ p₂ p₃ p₄ : S2SProg} {τ}
    (h1 : HasArity p₁ ar) (h2 : HasArity p₂ ar) (h3 : HasArity p₃ ar) (h4 : HasArity p₄ ar) :
    semOf (fAndList ar [p₁, p₂, p₃, p₄]) τ ↔ semOf p₁ τ ∧ semOf p₂ τ ∧ semOf p₃ τ ∧ semOf p₄ τ := by
  have ha4 := ha_fAndList_cons h4 (ha_fAndList_nil ar)
  have ha3 := ha_fAndList_cons h3 ha4
  have ha2 := ha_fAndList_cons h2 ha3
  rw [sem_fAndList_cons h1 ha2, sem_fAndList_cons h2 ha3, sem_fAndList_cons h3 ha4,
    sem_fAndList_cons h4 (ha_fAndList_nil ar),
    show semOf (fAndList ar []) τ ↔ True from sem_fTrue ar τ, and_true]

lemma ha_fDisjoint (k i j : ℕ) : HasArity (fDisjoint k i j) k := (hasArity_of_rep (rep_fDisjoint k i j)).1
lemma sem_fDisjoint (k i j : ℕ) (τ) :
    semOf (fDisjoint k i j) τ ↔ ∀ w, ¬ ((τ w).testBit i = true ∧ (τ w).testBit j = true) :=
  (hasArity_of_rep (rep_fDisjoint k i j)).2 τ

lemma ha_fIsRoot (k u : ℕ) : HasArity (fIsRoot k u) k := (hasArity_of_rep (rep_fIsRoot k u)).1
lemma sem_fIsRoot (k u : ℕ) (τ) :
    semOf (fIsRoot k u) τ ↔ ∀ w, (τ w).testBit u = true → w = [] :=
  (hasArity_of_rep (rep_fIsRoot k u)).2 τ

lemma ha_fPrefix (k u v : ℕ) : HasArity (fPrefix k u v) k := (hasArity_of_rep (rep_fPrefix k u v)).1
lemma sem_fPrefix (k u v : ℕ) (τ) :
    semOf (fPrefix k u v) τ ↔ ∀ w₂, (τ w₂).testBit v = true → ∃ w₁, (τ w₁).testBit u = true ∧ w₁ <+: w₂ :=
  (hasArity_of_rep (rep_fPrefix k u v)).2 τ

lemma ha_fStrictPrefix (k u v : ℕ) : HasArity (fStrictPrefix k u v) k :=
  (hasArity_of_rep (rep_fStrictPrefix k u v)).1
lemma sem_fStrictPrefix (k u v : ℕ) (τ) :
    semOf (fStrictPrefix k u v) τ ↔
      (∀ w₂, (τ w₂).testBit v = true → ∃ w₁, (τ w₁).testBit u = true ∧ w₁ <+: w₂) ∧
      ¬ (∀ w, (τ w).testBit u = true → (τ w).testBit v = true) :=
  (hasArity_of_rep (rep_fStrictPrefix k u v)).2 τ

lemma ha_fInfinite (k x : ℕ) : HasArity (fInfinite k x) k := (hasArity_of_rep (rep_fInfinite k x)).1
lemma sem_fInfinite (k x : ℕ) (τ) :
    semOf (fInfinite k x) τ ↔ Set.Infinite {w : List Bool | (τ w).testBit x = true} :=
  (hasArity_of_rep (rep_fInfinite k x)).2 τ

lemma ha_fFinite (k x : ℕ) : HasArity (fFinite k x) k := (hasArity_of_rep (rep_fFinite k x)).1
lemma sem_fFinite (k x : ℕ) (τ) :
    semOf (fFinite k x) τ ↔ Set.Finite {w : List Bool | (τ w).testBit x = true} :=
  (hasArity_of_rep (rep_fFinite k x)).2 τ

-- HasArity + semOf for SlotModel macros
lemma ha_fBorn (k ar off s u : ℕ) : HasArity (fBorn k ar off s u) ar :=
  ha_fAnd (ha_fSub _ _ _) (ha_fNeg (ha_fSub _ _ _))

lemma sem_fBorn (k ar off s u : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) (u₀ : List Bool)
    (hu : IsSing τ u u₀) :
    semOf (fBorn k ar off s u) τ ↔ (slotModelAt k raw off τ).born s u₀ := by
  unfold fBorn
  rw [sem_fAnd (ha_fSub _ _ _) (ha_fNeg (ha_fSub _ _ _)),
    sem_fNeg (ha_fSub _ _ _), sem_fSub, sem_fSub, sing_sub_iff hu, sing_sub_iff hu]
  simp [SlotModel.born, slotModelAt]

lemma ha_fBirthOf (k ar off s u w : ℕ) : HasArity (fBirthOf k ar off s u w) ar :=
  ha_fAnd (ha_fBorn _ _ _ _ _)
    (ha_fAnd (ha_fPrefix _ _ _)
      (ha_fAllSing (ha_fImp (ha_fAnd (ha_fStrictPrefix _ _ _) (ha_fPrefix _ _ _)) (ha_fSub _ _ _))))

lemma sem_fBirthOf (k ar off s u w : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) (u₀ w₀ : List Bool)
    (hu : IsSing τ u u₀) (hw : IsSing τ w w₀) :
    semOf (fBirthOf k ar off s u w) τ ↔ (slotModelAt k raw off τ).birthOf s u₀ w₀ := by
  unfold fBirthOf
  rw [sem_fAnd (ha_fBorn _ _ _ _ _)
        (ha_fAnd (ha_fPrefix _ _ _) (ha_fAllSing (ha_fImp (ha_fAnd (ha_fStrictPrefix _ _ _) (ha_fPrefix _ _ _)) (ha_fSub _ _ _)))),
    sem_fBorn k ar off s u raw τ u₀ hu,
    sem_fAnd (ha_fPrefix _ _ _)
        (ha_fAllSing (ha_fImp (ha_fAnd (ha_fStrictPrefix _ _ _) (ha_fPrefix _ _ _)) (ha_fSub _ _ _))),
    sem_fPrefix, sing_prefix_iff hu hw,
    sem_fAllSing (ha_fImp (ha_fAnd (ha_fStrictPrefix _ _ _) (ha_fPrefix _ _ _)) (ha_fSub _ _ _))]
  simp only [SlotModel.birthOf]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun z => ?_
  have hz := isSing_pushSet_zero z τ
  have hu' := isSing_pushSet_succ hu (singSet z)
  have hw' := isSing_pushSet_succ hw (singSet z)
  rw [sem_fImp (ha_fAnd (ha_fStrictPrefix _ _ _) (ha_fPrefix _ _ _)) (ha_fSub _ _ _),
    sem_fAnd (ha_fStrictPrefix _ _ _) (ha_fPrefix _ _ _),
    sem_fStrictPrefix, sem_fPrefix, sem_fSub,
    sing_prefix_iff hu' hz, sing_eq_iff hu' hz, sing_prefix_iff hz hw', sing_sub_iff hz]
  have hkeep : (pushSet (singSet z) τ z).testBit (off + 1 + idxKeep k s) =
      (slotModelAt k raw off τ).keep s z := by
    rw [show off + 1 + idxKeep k s = (off + idxKeep k s) + 1 from by omega, testBit_pushSet_succ]
    rfl
  rw [hkeep]
  tauto

lemma ha_fDirectE (k ar off s₁ u₁ s₂ u₂ : ℕ) : HasArity (fDirectE k ar off s₁ u₁ s₂ u₂) ar :=
  ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fSub _ _ _)))

lemma sem_fDirectE (k ar off s₁ u₁ s₂ u₂ : ℕ) (hs1 : s₁ < k) (hs2 : s₂ < k)
    (raw : RawRuleSet) (τ : List Bool → ℕ) (u₁₀ u₂₀ : List Bool)
    (hu1 : IsSing τ u₁ u₁₀) (hu2 : IsSing τ u₂ u₂₀) :
    semOf (fDirectE k ar off s₁ u₁ s₂ u₂) τ ↔ (slotModelAt k raw off τ).directE s₁ u₁₀ s₂ u₂₀ := by
  unfold fDirectE
  rw [sem_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fSub _ _ _)))]
  simp only [SlotModel.directE, hs1, hs2, true_and]
  refine exists_congr fun w => ?_
  have hw := isSing_pushSet_zero w τ
  have hu1' := isSing_pushSet_succ hu1 (singSet w)
  have hu2' := isSing_pushSet_succ hu2 (singSet w)
  rw [sem_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fSub _ _ _)),
    sem_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fSub _ _ _),
    sem_fBirthOf k (ar + 1) (off + 1) s₁ (u₁ + 1) 0 raw _ u₁₀ w hu1' hw,
    sem_fBirthOf k (ar + 1) (off + 1) s₂ (u₂ + 1) 0 raw _ u₂₀ w hu2' hw,
    slotModelAt_pushSet, sem_fSub, sing_sub_iff hw]
  have hedge : (pushSet (singSet w) τ w).testBit (off + 1 + idxEdge k s₁ s₂) =
      (slotModelAt k raw off τ).edge s₁ s₂ w := by
    rw [show off + 1 + idxEdge k s₁ s₂ = (off + idxEdge k s₁ s₂) + 1 from by omega, testBit_pushSet_succ]
    rfl
  rw [hedge]

lemma ha_fClosedE (k ar off : ℕ) : HasArity (fClosedE k ar off) ar := by
  unfold fClosedE
  refine ha_fAndList ?_
  intro p hp
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hp
  obtain ⟨a, _, b, _, rfl⟩ := hp
  exact ha_fAllSing (ha_fAllSing (ha_fImp (ha_fAnd (ha_fSub _ _ _) (ha_fDirectE _ _ _ _ _ _ _)) (ha_fSub _ _ _)))

lemma sem_fClosedE (k ar off : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fClosedE k ar off) τ ↔
      ∀ a < k, ∀ b < k, ∀ x y : List Bool,
        (τ x).testBit (k - 1 - a) = true →
        (slotModelAt k raw off τ).directE a x b y →
        (τ y).testBit (k - 1 - b) = true := by
  dsimp only [fClosedE]
  rw [sem_fAndList_flatMap fun _ _ _ _ =>
    ha_fAllSing (ha_fAllSing (ha_fImp (ha_fAnd (ha_fSub _ _ _) (ha_fDirectE _ _ _ _ _ _ _)) (ha_fSub _ _ _)))]
  simp only [List.mem_range]
  refine forall_congr' fun a => imp_congr_right fun ha => forall_congr' fun b => imp_congr_right fun hb => ?_
  rw [sem_fAllSing (ha_fAllSing (ha_fImp (ha_fAnd (ha_fSub _ _ _) (ha_fDirectE _ _ _ _ _ _ _)) (ha_fSub _ _ _)))]
  refine forall_congr' fun x => ?_
  rw [sem_fAllSing (ha_fImp (ha_fAnd (ha_fSub _ _ _) (ha_fDirectE _ _ _ _ _ _ _)) (ha_fSub _ _ _))]
  refine forall_congr' fun y => ?_
  let τ2 := pushSet (singSet y) (pushSet (singSet x) τ)
  have hx : IsSing τ2 1 x := isSing_pushSet_succ (isSing_pushSet_zero x τ) (singSet y)
  have hy : IsSing τ2 0 y := isSing_pushSet_zero y _
  rw [sem_fImp (ha_fAnd (ha_fSub _ _ _) (ha_fDirectE _ _ _ _ _ _ _)) (ha_fSub _ _ _),
    sem_fAnd (ha_fSub _ _ _) (ha_fDirectE _ _ _ _ _ _ _),
    sem_fSub, sing_sub_iff hx,
    sem_fDirectE k (ar + 2) (off + 2) a 1 b 0 ha hb raw τ2 x y hx hy,
    sem_fSub, sing_sub_iff hy]
  have hsm : slotModelAt k raw (off + 2) τ2 = slotModelAt k raw off τ := by
    simp only [τ2, show off + 2 = (off + 1) + 1 from rfl, slotModelAt_pushSet]
  have htb : ∀ i w, (τ2 w).testBit (i + 2) = (τ w).testBit i := by
    intro i w; simp only [τ2, testBit_pushSet_succ]
  rw [hsm, htb, htb, and_imp]

lemma ha_fReflTransE (k ar off s₁ u₁ s₂ u₂ : ℕ) : HasArity (fReflTransE k ar off s₁ u₁ s₂ u₂) ar :=
  ha_fAllN (ha_fImp (ha_fAnd (ha_fSub _ _ _) (ha_fClosedE _ _ _)) (ha_fSub _ _ _))

lemma sem_fReflTransE (k ar off s₁ u₁ s₂ u₂ : ℕ) (hs1 : s₁ < k) (hs2 : s₂ < k)
    (raw : RawRuleSet) (τ : List Bool → ℕ) (u₁₀ u₂₀ : List Bool)
    (hu1 : IsSing τ u₁ u₁₀) (hu2 : IsSing τ u₂ u₂₀) :
    semOf (fReflTransE k ar off s₁ u₁ s₂ u₂) τ ↔
      Relation.ReflTransGen (fun p₁ p₂ => (slotModelAt k raw off τ).directE p₁.1 p₁.2 p₂.1 p₂.2)
        (s₁, u₁₀) (s₂, u₂₀) := by
  classical
  let M := slotModelAt k raw off τ
  let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
  unfold fReflTransE
  rw [sem_fAllN (ha_fImp (ha_fAnd (ha_fSub _ _ _) (ha_fClosedE _ _ _)) (ha_fSub _ _ _))]
  constructor
  · intro hall
    let Xs : List (List Bool → Bool) :=
      (List.range k).map (fun a w => decide (Relation.ReflTransGen Erel (s₁, u₁₀) (a, w)))
    have hlen : Xs.length = k := by simp [Xs]
    have h1 := hall Xs hlen
    have hu1' : IsSing (pushSets Xs τ) (u₁ + k) u₁₀ := hlen ▸ isSing_pushSets_shift hu1 Xs
    have hu2' : IsSing (pushSets Xs τ) (u₂ + k) u₂₀ := hlen ▸ isSing_pushSets_shift hu2 Xs
    rw [sem_fImp (ha_fAnd (ha_fSub _ _ _) (ha_fClosedE _ _ _)) (ha_fSub _ _ _),
      sem_fAnd (ha_fSub _ _ _) (ha_fClosedE _ _ _),
      sem_fSub, sing_sub_iff hu1', sem_fClosedE k (ar + k) (off + k) raw,
      sem_fSub, sing_sub_iff hu2'] at h1
    have hsm : slotModelAt k raw (off + k) (pushSets Xs τ) = M := by
      simpa [M, hlen] using slotModelAt_pushSets k raw off Xs τ
    rw [hsm] at h1
    have hbit : ∀ a < k, ∀ w, (pushSets Xs τ w).testBit (k - 1 - a) =
        decide (Relation.ReflTransGen Erel (s₁, u₁₀) (a, w)) := by
      intro a ha w
      have h := testBit_pushSets_lt Xs τ (by rw [hlen]; exact ha) w
      rw [hlen] at h; rw [h]
      simp [Xs, List.getD_eq_getElem?_getD, ha]
    have hres := h1 ⟨by rw [hbit s₁ hs1]; exact decide_eq_true Relation.ReflTransGen.refl,
      fun a ha b hb x y hxa hdir => by
        rw [hbit a ha] at hxa; rw [hbit b hb]
        exact decide_eq_true ((of_decide_eq_true hxa).tail hdir)⟩
    rw [hbit s₂ hs2] at hres
    exact of_decide_eq_true hres
  · intro hrt Xs hlen
    have hu1' : IsSing (pushSets Xs τ) (u₁ + k) u₁₀ := hlen ▸ isSing_pushSets_shift hu1 Xs
    have hu2' : IsSing (pushSets Xs τ) (u₂ + k) u₂₀ := hlen ▸ isSing_pushSets_shift hu2 Xs
    rw [sem_fImp (ha_fAnd (ha_fSub _ _ _) (ha_fClosedE _ _ _)) (ha_fSub _ _ _),
      sem_fAnd (ha_fSub _ _ _) (ha_fClosedE _ _ _),
      sem_fSub, sing_sub_iff hu1', sem_fClosedE k (ar + k) (off + k) raw,
      sem_fSub, sing_sub_iff hu2']
    have hsm : slotModelAt k raw (off + k) (pushSets Xs τ) = M := by
      simpa [M, hlen] using slotModelAt_pushSets k raw off Xs τ
    rw [hsm]
    rintro ⟨hbase, hcl⟩
    have hind : ∀ p, Relation.ReflTransGen Erel (s₁, u₁₀) p → p.1 < k →
        (pushSets Xs τ p.2).testBit (k - 1 - p.1) = true := by
      intro p hp
      induction hp with
      | refl => intro _; exact hbase
      | @tail b c _ hbc ih =>
        intro _
        exact hcl b.1 hbc.1 c.1 hbc.2.1 b.2 c.2 (ih hbc.1) hbc
    exact hind (s₂, u₂₀) hrt hs2

lemma ha_fTransE (k ar off s₁ u₁ s₂ u₂ : ℕ) : HasArity (fTransE k ar off s₁ u₁ s₂ u₂) ar := by
  unfold fTransE
  refine ha_fAllN (ha_fImp (ha_fAnd (ha_fAndList ?_) (ha_fClosedE _ _ _)) (ha_fSub _ _ _))
  intro p hp; simp only [List.mem_map, List.mem_range] at hp
  obtain ⟨b, _, rfl⟩ := hp
  exact ha_fAllSing (ha_fImp (ha_fDirectE _ _ _ _ _ _ _) (ha_fSub _ _ _))

set_option maxHeartbeats 1600000 in
lemma sem_fTransE (k ar off s₁ u₁ s₂ u₂ : ℕ) (hs1 : s₁ < k) (hs2 : s₂ < k)
    (raw : RawRuleSet) (τ : List Bool → ℕ) (u₁₀ u₂₀ : List Bool)
    (hu1 : IsSing τ u₁ u₁₀) (hu2 : IsSing τ u₂ u₂₀) :
    semOf (fTransE k ar off s₁ u₁ s₂ u₂) τ ↔
      Relation.TransGen (fun p₁ p₂ => (slotModelAt k raw off τ).directE p₁.1 p₁.2 p₂.1 p₂.2)
        (s₁, u₁₀) (s₂, u₂₀) := by
  classical
  let M := slotModelAt k raw off τ
  let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
  have ha_base : HasArity (fAndList (ar + k) ((List.range k).map fun b =>
      fAllSing (ar + k) (fImp (fDirectE k (ar + k + 1) (off + k + 1) s₁ (u₁ + k + 1) b 0)
        (fSub (ar + k + 1) 0 (k - 1 - b + 1))))) (ar + k) := by
    refine ha_fAndList ?_; intro p hp; simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨b, _, rfl⟩ := hp; exact ha_fAllSing (ha_fImp (ha_fDirectE _ _ _ _ _ _ _) (ha_fSub _ _ _))
  have hbase_iff : ∀ (Xs : List (List Bool → Bool)), Xs.length = k →
      (semOf (fAndList (ar + k) ((List.range k).map fun b =>
        fAllSing (ar + k) (fImp (fDirectE k (ar + k + 1) (off + k + 1) s₁ (u₁ + k + 1) b 0)
          (fSub (ar + k + 1) 0 (k - 1 - b + 1))))) (pushSets Xs τ) ↔
       ∀ b < k, ∀ y, M.directE s₁ u₁₀ b y → (pushSets Xs τ y).testBit (k - 1 - b) = true) := by
    intro Xs hlen
    rw [sem_fAndList_map fun _ _ => ha_fAllSing (ha_fImp (ha_fDirectE _ _ _ _ _ _ _) (ha_fSub _ _ _))]
    simp only [List.mem_range]
    have hu1' : IsSing (pushSets Xs τ) (u₁ + k) u₁₀ := hlen ▸ isSing_pushSets_shift hu1 Xs
    have hsm : slotModelAt k raw (off + k) (pushSets Xs τ) = M := by
      simpa [M, hlen] using slotModelAt_pushSets k raw off Xs τ
    refine forall_congr' fun b => imp_congr_right fun hb => ?_
    rw [sem_fAllSing (ha_fImp (ha_fDirectE _ _ _ _ _ _ _) (ha_fSub _ _ _))]
    refine forall_congr' fun y => ?_
    have hy : IsSing (pushSet (singSet y) (pushSets Xs τ)) 0 y := isSing_pushSet_zero y _
    have hu1'' : IsSing (pushSet (singSet y) (pushSets Xs τ)) (u₁ + k + 1) u₁₀ := isSing_pushSet_succ hu1' (singSet y)
    rw [sem_fImp (ha_fDirectE _ _ _ _ _ _ _) (ha_fSub _ _ _),
      sem_fDirectE k (ar + k + 1) (off + k + 1) s₁ (u₁ + k + 1) b 0 hs1 hb raw _ u₁₀ y hu1'' hy,
      slotModelAt_pushSet, hsm, sem_fSub, sing_sub_iff hy, testBit_pushSet_succ]
  unfold fTransE
  rw [sem_fAllN (ha_fImp (ha_fAnd ha_base (ha_fClosedE _ _ _)) (ha_fSub _ _ _))]
  constructor
  · intro hall
    let Xs : List (List Bool → Bool) :=
      (List.range k).map (fun a w => decide (Relation.TransGen Erel (s₁, u₁₀) (a, w)))
    have hlen : Xs.length = k := by simp [Xs]
    have h1 := hall Xs hlen
    have hu2' : IsSing (pushSets Xs τ) (u₂ + k) u₂₀ := hlen ▸ isSing_pushSets_shift hu2 Xs
    rw [sem_fImp (ha_fAnd ha_base (ha_fClosedE _ _ _)) (ha_fSub _ _ _),
      sem_fAnd ha_base (ha_fClosedE _ _ _),
      hbase_iff Xs hlen, sem_fClosedE k (ar + k) (off + k) raw,
      sem_fSub, sing_sub_iff hu2'] at h1
    have hsm : slotModelAt k raw (off + k) (pushSets Xs τ) = M := by
      simpa [M, hlen] using slotModelAt_pushSets k raw off Xs τ
    rw [hsm] at h1
    have hbit : ∀ a < k, ∀ w, (pushSets Xs τ w).testBit (k - 1 - a) =
        decide (Relation.TransGen Erel (s₁, u₁₀) (a, w)) := by
      intro a ha w
      have h := testBit_pushSets_lt Xs τ (by rw [hlen]; exact ha) w
      rw [hlen] at h; rw [h]
      simp [Xs, List.getD_eq_getElem?_getD, ha]
    have hres := h1 ⟨fun b hb y hdir => by rw [hbit b hb]; exact decide_eq_true (Relation.TransGen.single hdir),
      fun a ha b hb x y hxa hdir => by
        rw [hbit a ha] at hxa; rw [hbit b hb]
        exact decide_eq_true ((of_decide_eq_true hxa).tail hdir)⟩
    rw [hbit s₂ hs2] at hres
    exact of_decide_eq_true hres
  · intro htr Xs hlen
    have hu2' : IsSing (pushSets Xs τ) (u₂ + k) u₂₀ := hlen ▸ isSing_pushSets_shift hu2 Xs
    rw [sem_fImp (ha_fAnd ha_base (ha_fClosedE _ _ _)) (ha_fSub _ _ _),
      sem_fAnd ha_base (ha_fClosedE _ _ _),
      hbase_iff Xs hlen, sem_fClosedE k (ar + k) (off + k) raw,
      sem_fSub, sing_sub_iff hu2']
    have hsm : slotModelAt k raw (off + k) (pushSets Xs τ) = M := by
      simpa [M, hlen] using slotModelAt_pushSets k raw off Xs τ
    rw [hsm]
    rintro ⟨hbase, hcl⟩
    have hind : ∀ p, Relation.TransGen Erel (s₁, u₁₀) p → (pushSets Xs τ p.2).testBit (k - 1 - p.1) = true := by
      intro p hp
      induction hp with
      | single h => exact hbase _ h.2.1 _ h
      | @tail b c _ hbc ih => exact hcl b.1 hbc.1 c.1 hbc.2.1 b.2 c.2 ih hbc
    exact hind (s₂, u₂₀) htr

-- Now HasArity + semOf for fInD, fInF, fEvCond, fInInst, fOccInU
lemma ha_fInD (k ar off : ℕ) (atoms : List RawAtom) (rel : ℕ) (vals : List (ℕ × ℕ)) :
    HasArity (fInD k ar off atoms rel vals) ar := by
  unfold fInD
  refine ha_fOrList ?_
  intro p hp; simp only [List.mem_map, List.mem_range] at hp
  obtain ⟨aIdx, _, rfl⟩ := hp
  split_ifs
  · exact ha_fExSing (ha_fAnd (ha_fSub _ _ _) (ha_fAndList (by
      intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; exact ha_fBirthOf _ _ _ _ _ _)))
  · exact ha_fFalse ar

lemma sem_fInD (k ar off : ℕ) (raw : RawRuleSet) (rel : ℕ)
    (vals : List (ℕ × ℕ)) (valNodes : List (ℕ × List Bool)) (τ : List Bool → ℕ)
    (hlen : vals.length = valNodes.length)
    (hmatch : ∀ j < vals.length, (vals.getD j (0, 0)).1 = (valNodes.getD j (0, [])).1 ∧
      IsSing τ (vals.getD j (0, 0)).2 (valNodes.getD j (0, [])).2) :
    semOf (fInD k ar off (allRawAtoms k raw.1) rel vals) τ ↔
      let M := slotModelAt k raw off τ
      let atoms := allRawAtoms k raw.1
      ∃ w, ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧
        (atoms.getD aIdx (0, [])).1 = rel ∧ (atoms.getD aIdx (0, [])).2.length = valNodes.length ∧
        ∀ j < valNodes.length,
          (atoms.getD aIdx (0, [])).2.getD j 0 = (valNodes.getD j (0, [])).1 ∧
          M.birthOf (valNodes.getD j (0, [])).1 (valNodes.getD j (0, [])).2 w := by
  let M := slotModelAt k raw off τ
  let atoms := allRawAtoms k raw.1
  have haL : HasArity (fAndList (ar + 1) (vals.map fun p => fBirthOf k (ar + 1) (off + 1) p.1 (p.2 + 1) 0)) (ar + 1) :=
    ha_fAndList_map fun _ _ => ha_fBirthOf _ _ _ _ _ _
  dsimp only [fInD]
  rw [sem_fOrList_map fun aIdx _ => by
    split_ifs
    · exact ha_fExSing (ha_fAnd (ha_fSub _ _ _) haL)
    · exact ha_fFalse ar]
  simp only [List.mem_range]
  have hcond_iff : ∀ aIdx,
      (decide ((atoms.getD aIdx (0, [])).1 = rel ∧ (atoms.getD aIdx (0, [])).2.length = vals.length ∧
        (List.range vals.length).all (fun j => decide ((atoms.getD aIdx (0, [])).2.getD j 0 = (vals.getD j (0, 0)).1))) = true) ↔
      ((atoms.getD aIdx (0, [])).1 = rel ∧ (atoms.getD aIdx (0, [])).2.length = valNodes.length ∧
        ∀ j < valNodes.length, (atoms.getD aIdx (0, [])).2.getD j 0 = (valNodes.getD j (0, [])).1) := by
    intro aIdx
    simp only [decide_eq_true_eq, List.all_eq_true, List.mem_range, hlen]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j => imp_congr_right fun hj => ?_
    rw [(hmatch j (hlen.symm ▸ hj)).1]
  have hbody_iff : ∀ aIdx w,
      semOf (fAnd (fSub (ar + 1) 0 (off + 1 + idxDAtom k aIdx))
        (fAndList (ar + 1) (vals.map fun p => fBirthOf k (ar + 1) (off + 1) p.1 (p.2 + 1) 0)))
        (pushSet (singSet w) τ) ↔
      M.dAtom aIdx w = true ∧ ∀ j < valNodes.length, M.birthOf (valNodes.getD j (0, [])).1 (valNodes.getD j (0, [])).2 w := by
    intro aIdx w
    have hw := isSing_pushSet_zero w τ
    rw [sem_fAnd (ha_fSub _ _ _) haL, sem_fSub, sing_sub_iff hw,
      sem_fAndList_map fun _ _ => ha_fBirthOf _ _ _ _ _ _]
    have hda : (pushSet (singSet w) τ w).testBit (off + 1 + idxDAtom k aIdx) = M.dAtom aIdx w := by
      rw [show off + 1 + idxDAtom k aIdx = (off + idxDAtom k aIdx) + 1 from by omega, testBit_pushSet_succ]; rfl
    rw [hda]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hall j hj
      have hjv : j < vals.length := hlen.symm ▸ hj
      have h1 := hall (vals.getD j (0, 0)) (getD_mem_of_lt vals hjv (0, 0))
      have hm := hmatch j hjv
      rw [sem_fBirthOf k (ar + 1) (off + 1) _ _ 0 raw _ (valNodes.getD j (0, [])).2 w
        (isSing_pushSet_succ hm.2 _) hw, slotModelAt_pushSet, hm.1] at h1
      exact h1
    · intro hall p hp
      obtain ⟨j, hjv, hgj⟩ := exists_idx_of_mem vals hp (0, 0)
      have hm := hmatch j hjv
      rw [← hgj, sem_fBirthOf k (ar + 1) (off + 1) _ _ 0 raw _ (valNodes.getD j (0, [])).2 w
        (isSing_pushSet_succ hm.2 _) hw, slotModelAt_pushSet, hm.1]
      exact hall j (hlen ▸ hjv)
  constructor
  · rintro ⟨aIdx, haIdx, hsem⟩
    split_ifs at hsem with hc
    · rw [sem_fExSing (ha_fAnd (ha_fSub _ _ _) haL)] at hsem
      obtain ⟨w, hw⟩ := hsem
      obtain ⟨hrel, hal, hargs⟩ := (hcond_iff aIdx).mp hc
      obtain ⟨hda, hbo⟩ := (hbody_iff aIdx w).mp hw
      exact ⟨w, aIdx, haIdx, hda, hrel, hal, fun j hj => ⟨hargs j hj, hbo j hj⟩⟩
    · rw [sem_fFalse] at hsem; exact hsem.elim
  · rintro ⟨w, aIdx, haIdx, hda, hrel, hal, hargs⟩
    refine ⟨aIdx, haIdx, ?_⟩
    have hc : decide ((atoms.getD aIdx (0, [])).1 = rel ∧ (atoms.getD aIdx (0, [])).2.length = vals.length ∧
        (List.range vals.length).all (fun j => decide ((atoms.getD aIdx (0, [])).2.getD j 0 = (vals.getD j (0, 0)).1))) = true :=
      (hcond_iff aIdx).mpr ⟨hrel, hal, fun j hj => (hargs j hj).1⟩
    rw [if_pos hc, sem_fExSing (ha_fAnd (ha_fSub _ _ _) haL)]
    exact ⟨w, (hbody_iff aIdx w).mpr ⟨hda, fun j hj => (hargs j hj).2⟩⟩

lemma ha_fInF (k nA ar off : ℕ) (rules : List RawRule) (firings : List (ℕ × ℕ × List ℕ))
    (evS evU rel : ℕ) (vals : List (ℕ × ℕ)) :
    HasArity (fInF k nA ar off rules firings evS evU rel vals) ar := by
  unfold fInF
  refine ha_fOrList ?_
  intro p hp; simp only [List.mem_map, List.mem_range] at hp
  obtain ⟨fIdx, _, rfl⟩ := hp
  split_ifs
  · exact ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
      (ha_fAnd (ha_fSub _ _ _) (ha_fAndList (by
        intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; exact ha_fBirthOf _ _ _ _ _ _))))
  · exact ha_fFalse ar

lemma sem_fInF (k ar off : ℕ) (raw : RawRuleSet) (evS evU rel : ℕ) (evU₀ : List Bool)
    (vals : List (ℕ × ℕ)) (valNodes : List (ℕ × List Bool)) (τ : List Bool → ℕ)
    (hev : IsSing τ evU evU₀) (hlen : vals.length = valNodes.length)
    (hmatch : ∀ j < vals.length, (vals.getD j (0, 0)).1 = (valNodes.getD j (0, [])).1 ∧
      IsSing τ (vals.getD j (0, 0)).2 (valNodes.getD j (0, [])).2) :
    semOf (fInF k (nAtoms k raw) ar off raw.2 (allRawFirings k raw.2) evS evU rel vals) τ ↔
      let M := slotModelAt k raw off τ
      let firings := allRawFirings k raw.2
      ∃ w, M.birthOf evS evU₀ w ∧ ∃ fIdx < firings.length,
        M.fire fIdx w = true ∧ (firings.getD fIdx (0, 0, [])).1 = evS ∧
        let f := firings.getD fIdx (0, 0, [])
        let r := raw.2.getD f.2.1 ([], [])
        let hv := rHeadVars r
        ∃ b ∈ r.2, b.1 = rel ∧ b.2.length = valNodes.length ∧
          ∀ j < valNodes.length,
            f.2.2.getD (idxOfNat hv (b.2.getD j 0)) 0 = (valNodes.getD j (0, [])).1 ∧
            M.birthOf (valNodes.getD j (0, [])).1 (valNodes.getD j (0, [])).2 w := by
  let M := slotModelAt k raw off τ
  let firings := allRawFirings k raw.2
  have haL : HasArity (fAndList (ar + 1) (vals.map fun p => fBirthOf k (ar + 1) (off + 1) p.1 (p.2 + 1) 0)) (ar + 1) :=
    ha_fAndList_map fun _ _ => ha_fBirthOf _ _ _ _ _ _
  dsimp only [fInF]
  rw [sem_fOrList_map fun fIdx _ => by
    split_ifs
    · exact ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) haL))
    · exact ha_fFalse ar]
  simp only [List.mem_range]
  have hcond_iff : ∀ fIdx,
      (decide ((firings.getD fIdx (0, 0, [])).1 = evS ∧
        (raw.2.getD (firings.getD fIdx (0, 0, [])).2.1 ([], [])).2.any (fun b =>
          decide (b.1 = rel ∧ b.2.length = vals.length ∧
            (List.range vals.length).all (fun j =>
              decide ((firings.getD fIdx (0, 0, [])).2.2.getD
                (idxOfNat (rHeadVars (raw.2.getD (firings.getD fIdx (0, 0, [])).2.1 ([], []))) (b.2.getD j 0)) 0 =
                (vals.getD j (0, 0)).1)))) = true) = true) ↔
      ((firings.getD fIdx (0, 0, [])).1 = evS ∧
        ∃ b ∈ (raw.2.getD (firings.getD fIdx (0, 0, [])).2.1 ([], [])).2,
          b.1 = rel ∧ b.2.length = valNodes.length ∧
          ∀ j < valNodes.length,
            (firings.getD fIdx (0, 0, [])).2.2.getD
              (idxOfNat (rHeadVars (raw.2.getD (firings.getD fIdx (0, 0, [])).2.1 ([], []))) (b.2.getD j 0)) 0 =
              (valNodes.getD j (0, [])).1) := by
    intro fIdx
    simp only [decide_eq_true_eq, List.any_eq_true, List.all_eq_true, List.mem_range, hlen]
    refine and_congr_right fun _ => exists_congr fun b => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun j => imp_congr_right fun hj => ?_
    rw [(hmatch j (hlen.symm ▸ hj)).1]
  have hbody_iff : ∀ fIdx w,
      semOf (fAnd (fBirthOf k (ar + 1) (off + 1) evS (evU + 1) 0)
        (fAnd (fSub (ar + 1) 0 (off + 1 + idxFire k (nAtoms k raw) fIdx))
          (fAndList (ar + 1) (vals.map fun p => fBirthOf k (ar + 1) (off + 1) p.1 (p.2 + 1) 0))))
        (pushSet (singSet w) τ) ↔
      M.birthOf evS evU₀ w ∧ M.fire fIdx w = true ∧
        ∀ j < valNodes.length, M.birthOf (valNodes.getD j (0, [])).1 (valNodes.getD j (0, [])).2 w := by
    intro fIdx w
    have hw := isSing_pushSet_zero w τ
    rw [sem_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) haL),
      sem_fAnd (ha_fSub _ _ _) haL,
      sem_fBirthOf k (ar + 1) (off + 1) evS (evU + 1) 0 raw _ evU₀ w (isSing_pushSet_succ hev _) hw,
      slotModelAt_pushSet, sem_fSub, sing_sub_iff hw,
      sem_fAndList_map fun _ _ => ha_fBirthOf _ _ _ _ _ _]
    have hfi : (pushSet (singSet w) τ w).testBit (off + 1 + idxFire k (nAtoms k raw) fIdx) = M.fire fIdx w := by
      rw [show off + 1 + idxFire k (nAtoms k raw) fIdx = (off + idxFire k (nAtoms k raw) fIdx) + 1 from by omega,
        testBit_pushSet_succ]; rfl
    rw [hfi]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro hall j hj
      have hjv : j < vals.length := hlen.symm ▸ hj
      have h1 := hall (vals.getD j (0, 0)) (getD_mem_of_lt vals hjv (0, 0))
      have hm := hmatch j hjv
      rw [sem_fBirthOf k (ar + 1) (off + 1) _ _ 0 raw _ (valNodes.getD j (0, [])).2 w
        (isSing_pushSet_succ hm.2 _) hw, slotModelAt_pushSet, hm.1] at h1
      exact h1
    · intro hall p hp
      obtain ⟨j, hjv, hgj⟩ := exists_idx_of_mem vals hp (0, 0)
      have hm := hmatch j hjv
      rw [← hgj, sem_fBirthOf k (ar + 1) (off + 1) _ _ 0 raw _ (valNodes.getD j (0, [])).2 w
        (isSing_pushSet_succ hm.2 _) hw, slotModelAt_pushSet, hm.1]
      exact hall j (hlen ▸ hjv)
  constructor
  · rintro ⟨fIdx, hfIdx, hsem⟩
    split_ifs at hsem with hc
    · rw [sem_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) haL))] at hsem
      obtain ⟨w, hw⟩ := hsem
      obtain ⟨hf1, b, hb_m, hbrel, hblen, hbargs⟩ := (hcond_iff fIdx).mp hc
      obtain ⟨hbo_ev, hmf, hbo_v⟩ := (hbody_iff fIdx w).mp hw
      exact ⟨w, hbo_ev, fIdx, hfIdx, hmf, hf1, b, hb_m, hbrel, hblen, fun j hj => ⟨hbargs j hj, hbo_v j hj⟩⟩
    · rw [sem_fFalse] at hsem; exact hsem.elim
  · rintro ⟨w, hbo_ev, fIdx, hfIdx, hmf, hf1, b, hb_m, hbrel, hblen, hbargs⟩
    refine ⟨fIdx, hfIdx, ?_⟩
    have hc := (hcond_iff fIdx).mpr ⟨hf1, b, hb_m, hbrel, hblen, fun j hj => (hbargs j hj).1⟩
    rw [if_pos hc, sem_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) haL))]
    exact ⟨w, (hbody_iff fIdx w).mpr ⟨hbo_ev, hmf, fun j hj => (hbargs j hj).2⟩⟩

lemma ha_fEvCond (k ar off mode curS curU evS evU : ℕ) :
    HasArity (fEvCond k ar off mode curS curU evS evU) ar := by
  unfold fEvCond
  cases mode with
  | zero => exact ha_fTrue ar
  | succ m =>
    cases m with
    | zero => exact ha_fTransE _ _ _ _ _ _ _
    | succ _ => exact ha_fNeg (ha_fReflTransE _ _ _ _ _ _ _)

lemma ha_fInInst (k nA ar off mode curS curU : ℕ)
    (atoms : List RawAtom) (rules : List RawRule) (firings : List (ℕ × ℕ × List ℕ))
    (rel : ℕ) (vals : List (ℕ × ℕ)) :
    HasArity (fInInst k nA ar off mode curS curU atoms rules firings rel vals) ar := by
  unfold fInInst
  refine ha_fOr (ha_fInD _ _ _ _ _ _) (ha_fOrList ?_)
  intro p hp; simp only [List.mem_map, List.mem_range] at hp
  obtain ⟨evS, _, rfl⟩ := hp
  exact ha_fExSing (ha_fAnd (ha_fBorn _ _ _ _ _)
    (ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fEvCond _ _ _ _ _ _ _ _) (ha_fInF _ _ _ _ _ _ _ _ _ _))))

set_option maxHeartbeats 1600000 in
lemma sem_fInInst (k ar off mode curS curU : ℕ) (raw : RawRuleSet) (rel : ℕ)
    (curU₀ : List Bool) (vals : List (ℕ × ℕ)) (valNodes : List (ℕ × List Bool)) (τ : List Bool → ℕ)
    (hcur : mode = 0 ∨ (curS < k ∧ IsSing τ curU curU₀))
    (hlen : vals.length = valNodes.length)
    (hmatch : ∀ j < vals.length, (vals.getD j (0, 0)).1 = (valNodes.getD j (0, [])).1 ∧
      IsSing τ (vals.getD j (0, 0)).2 (valNodes.getD j (0, [])).2) :
    let M := slotModelAt k raw off τ
    let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
    let P : (ℕ × List Bool) → Prop :=
      match mode with
      | 0 => fun _ => True
      | 1 => fun ev => Relation.TransGen Erel ev (curS, curU₀)
      | _ => fun ev => ¬ Relation.ReflTransGen Erel (curS, curU₀) ev
    semOf (fInInst k (nAtoms k raw) ar off mode curS curU
      (allRawAtoms k raw.1) raw.2 (allRawFirings k raw.2) rel vals) τ ↔
      let atoms := allRawAtoms k raw.1
      let firings := allRawFirings k raw.2
      (∃ w, ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧
        (atoms.getD aIdx (0, [])).1 = rel ∧ (atoms.getD aIdx (0, [])).2.length = valNodes.length ∧
        ∀ j < valNodes.length,
          (atoms.getD aIdx (0, [])).2.getD j 0 = (valNodes.getD j (0, [])).1 ∧
          M.birthOf (valNodes.getD j (0, [])).1 (valNodes.getD j (0, [])).2 w) ∨
      (∃ evS < k, ∃ evU, M.born evS evU ∧ M.kind evS evU = true ∧ P (evS, evU) ∧
        ∃ w, M.birthOf evS evU w ∧ ∃ fIdx < firings.length,
          M.fire fIdx w = true ∧ (firings.getD fIdx (0, 0, [])).1 = evS ∧
          let f := firings.getD fIdx (0, 0, [])
          let r := raw.2.getD f.2.1 ([], [])
          let hv := rHeadVars r
          ∃ b ∈ r.2, b.1 = rel ∧ b.2.length = valNodes.length ∧
            ∀ j < valNodes.length,
              f.2.2.getD (idxOfNat hv (b.2.getD j 0)) 0 = (valNodes.getD j (0, [])).1 ∧
              M.birthOf (valNodes.getD j (0, [])).1 (valNodes.getD j (0, [])).2 w) := by
  intro M Erel P
  dsimp only [fInInst]
  rw [sem_fOr (ha_fInD _ _ _ _ _ _) (ha_fOrList_map fun _ _ => ha_fExSing (ha_fAnd (ha_fBorn _ _ _ _ _)
      (ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fEvCond _ _ _ _ _ _ _ _) (ha_fInF _ _ _ _ _ _ _ _ _ _))))),
    sem_fInD k ar off raw rel vals valNodes τ hlen hmatch,
    sem_fOrList_map fun _ _ => ha_fExSing (ha_fAnd (ha_fBorn _ _ _ _ _)
      (ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fEvCond _ _ _ _ _ _ _ _) (ha_fInF _ _ _ _ _ _ _ _ _ _))))]
  simp only [List.mem_range]
  refine or_congr_right (exists_congr fun evS => and_congr_right fun hevS => ?_)
  rw [sem_fExSing (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _)
    (ha_fAnd (ha_fEvCond _ _ _ _ _ _ _ _) (ha_fInF _ _ _ _ _ _ _ _ _ _))))]
  refine exists_congr fun evU => ?_
  have hev_s := isSing_pushSet_zero evU τ
  rw [sem_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fEvCond _ _ _ _ _ _ _ _) (ha_fInF _ _ _ _ _ _ _ _ _ _))),
    sem_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fEvCond _ _ _ _ _ _ _ _) (ha_fInF _ _ _ _ _ _ _ _ _ _)),
    sem_fAnd (ha_fEvCond _ _ _ _ _ _ _ _) (ha_fInF _ _ _ _ _ _ _ _ _ _),
    sem_fBorn k (ar + 1) (off + 1) evS 0 raw _ evU hev_s, slotModelAt_pushSet,
    sem_fSub, sing_sub_iff hev_s,
    sem_fInF k (ar + 1) (off + 1) raw evS 0 rel evU _ valNodes _ hev_s (by simpa using hlen) (fun j hj => by
      have hj' : j < vals.length := by simpa using hj
      rw [getD_map _ vals j (0, 0) (0, 0) hj']
      exact ⟨(hmatch j hj').1, isSing_pushSet_succ (hmatch j hj').2 _⟩), slotModelAt_pushSet]
  have hkd : (pushSet (singSet evU) τ evU).testBit (off + 1 + idxKind k evS) = M.kind evS evU := by
    rw [show off + 1 + idxKind k evS = (off + idxKind k evS) + 1 from by omega, testBit_pushSet_succ]; rfl
  rw [hkd]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ?_
  dsimp only [P]
  clear P
  cases mode with
  | zero =>
    exact sem_fTrue (ar + 1) _
  | succ m =>
    cases m with
    | zero =>
      have hc := hcur.resolve_left (by omega)
      exact (sem_fTransE k (ar + 1) (off + 1) evS 0 curS (curU + 1) hevS hc.1 raw (pushSet (singSet evU) τ) evU curU₀
        hev_s (isSing_pushSet_succ hc.2 (singSet evU))).trans (by simp only [slotModelAt_pushSet]; exact Iff.rfl)
    | succ m =>
      have hc := hcur.resolve_left (by omega)
      exact (sem_fNeg (ha_fReflTransE _ _ _ _ _ _ _) _).trans
        (not_congr ((sem_fReflTransE k (ar + 1) (off + 1) curS (curU + 1) evS 0 hc.1 hevS raw (pushSet (singSet evU) τ) curU₀ evU
          (isSing_pushSet_succ hc.2 (singSet evU)) hev_s).trans (by simp only [slotModelAt_pushSet]; exact Iff.rfl)))

lemma ha_fOccInU (k nA ar off curS curU : ℕ)
    (atoms : List RawAtom) (firings : List (ℕ × ℕ × List ℕ)) (valS valU : ℕ) :
    HasArity (fOccInU k nA ar off curS curU atoms firings valS valU) ar := by
  unfold fOccInU
  refine ha_fOr ?_ (ha_fOrList ?_)
  · exact ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fOrList (by
      intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨_, _, rfl⟩ := hp
      split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _)))
  · intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨_, _, rfl⟩ := hp
    exact ha_fExSing (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _)
      (ha_fAnd (ha_fNeg (ha_fReflTransE _ _ _ _ _ _ _))
        (ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
          (ha_fOrList (by
            intro q hq; simp only [List.mem_map, List.mem_range] at hq; obtain ⟨_, _, rfl⟩ := hq
            split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _))))))))

set_option maxHeartbeats 1600000 in
lemma sem_fOccInU (k ar off curS curU : ℕ) (raw : RawRuleSet) (valS valU : ℕ)
    (curU₀ valU₀ : List Bool) (τ : List Bool → ℕ)
    (hcurS : curS < k) (hcurU : IsSing τ curU curU₀) (hvalU : IsSing τ valU valU₀) :
    let M := slotModelAt k raw off τ
    let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
    let atoms := allRawAtoms k raw.1
    let firings := allRawFirings k raw.2
    semOf (fOccInU k (nAtoms k raw) ar off curS curU atoms firings valS valU) τ ↔
      (∃ w, M.birthOf valS valU₀ w ∧ ∃ aIdx < atoms.length,
        M.dAtom aIdx w = true ∧ valS ∈ (atoms.getD aIdx (0, [])).2) ∨
      (∃ evS < k, ∃ evU, M.born evS evU ∧ M.kind evS evU = true ∧
        ¬ Relation.ReflTransGen Erel (curS, curU₀) (evS, evU) ∧
        ∃ w, M.birthOf evS evU w ∧ M.birthOf valS valU₀ w ∧
        ∃ fIdx < firings.length, M.fire fIdx w = true ∧
          (firings.getD fIdx (0, 0, [])).1 = evS ∧ valS ∈ (firings.getD fIdx (0, 0, [])).2.2) := by
  intro M Erel atoms firings
  dsimp only [fOccInU]
  rw [sem_fOr
    (ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _)))
    (ha_fOrList_map fun _ _ => ha_fExSing (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _)
      (ha_fAnd (ha_fNeg (ha_fReflTransE _ _ _ _ _ _ _))
        (ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
          (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _))))))))]
  refine or_congr ?_ ?_
  · rw [sem_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _))]
    refine exists_congr fun w => ?_
    have hw := isSing_pushSet_zero w τ
    rw [sem_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _),
      sem_fBirthOf k (ar + 1) (off + 1) valS (valU + 1) 0 raw _ valU₀ w (isSing_pushSet_succ hvalU _) hw,
      slotModelAt_pushSet,
      sem_fOrList (by
        intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨_, _, rfl⟩ := hp
        split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _)]
    simp only [exists_mem_map_iff, List.mem_range]
    refine and_congr_right fun _ => exists_congr fun aIdx => and_congr_right fun _ => ?_
    constructor
    · intro hsem
      split_ifs at hsem with hm
      · rw [sem_fSub, sing_sub_iff hw] at hsem
        have hda : (pushSet (singSet w) τ w).testBit (off + 1 + idxDAtom k aIdx) = M.dAtom aIdx w := by
          rw [show off + 1 + idxDAtom k aIdx = (off + idxDAtom k aIdx) + 1 from by omega, testBit_pushSet_succ]; rfl
        exact ⟨hda ▸ hsem, (memNat_eq_true _ _).mp hm⟩
      · rw [sem_fFalse] at hsem; exact hsem.elim
    · rintro ⟨hda, hm⟩
      simp only [(memNat_eq_true _ _).mpr hm, ite_true]
      rw [sem_fSub, sing_sub_iff hw]
      have hda' : (pushSet (singSet w) τ w).testBit (off + 1 + idxDAtom k aIdx) = M.dAtom aIdx w := by
        rw [show off + 1 + idxDAtom k aIdx = (off + idxDAtom k aIdx) + 1 from by omega, testBit_pushSet_succ]; rfl
      exact hda'.symm ▸ hda
  · rw [sem_fOrList (by
      intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨_, _, rfl⟩ := hp
      exact ha_fExSing (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _)
        (ha_fAnd (ha_fNeg (ha_fReflTransE _ _ _ _ _ _ _))
          (ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
            (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _))))))))]
    simp only [exists_mem_map_iff, List.mem_range]
    refine exists_congr fun evS => and_congr_right fun hevS => ?_
    rw [sem_fExSing (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fNeg (ha_fReflTransE _ _ _ _ _ _ _))
      (ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
        (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _)))))))]
    refine exists_congr fun evU => ?_
    have hev := isSing_pushSet_zero evU τ
    rw [sem_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fNeg (ha_fReflTransE _ _ _ _ _ _ _))
        (ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
          (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _)))))),
      sem_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fNeg (ha_fReflTransE _ _ _ _ _ _ _))
        (ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
          (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _))))),
      sem_fAnd (ha_fNeg (ha_fReflTransE _ _ _ _ _ _ _))
        (ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
          (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _)))),
      sem_fBorn k (ar + 1) (off + 1) evS 0 raw _ evU hev, slotModelAt_pushSet,
      sem_fSub, sing_sub_iff hev,
      sem_fNeg (ha_fReflTransE _ _ _ _ _ _ _),
      sem_fReflTransE k (ar + 1) (off + 1) curS (curU + 1) evS 0 hcurS hevS raw _ curU₀ evU
        (isSing_pushSet_succ hcurU _) hev, slotModelAt_pushSet,
      sem_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
        (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _)))]
    have hkd : (pushSet (singSet evU) τ evU).testBit (off + 1 + idxKind k evS) = M.kind evS evU := by
      rw [show off + 1 + idxKind k evS = (off + idxKind k evS) + 1 from by omega, testBit_pushSet_succ]; rfl
    rw [hkd]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => exists_congr fun w => ?_
    let τ2 := pushSet (singSet w) (pushSet (singSet evU) τ)
    have hw := isSing_pushSet_zero w (pushSet (singSet evU) τ)
    have hev2 := isSing_pushSet_succ hev (singSet w)
    have hv := isSing_pushSet_succ (isSing_pushSet_succ hvalU (singSet evU)) (singSet w)
    have hsm2 : slotModelAt k raw (off + 2) τ2 = M := by
      simp only [τ2, show off + 2 = (off + 1) + 1 from rfl, slotModelAt_pushSet, M]
    rw [sem_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
        (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _)),
      sem_fAnd (ha_fBirthOf _ _ _ _ _ _)
        (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _),
      sem_fBirthOf k (ar + 2) (off + 2) evS 1 0 raw τ2 evU w hev2 hw,
      sem_fBirthOf k (ar + 2) (off + 2) valS (valU + 2) 0 raw τ2 valU₀ w hv hw,
      hsm2,
      sem_fOrList (by intro q hq; simp only [List.mem_map, List.mem_range] at hq; obtain ⟨_, _, rfl⟩ := hq
                      split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _)]
    simp only [exists_mem_map_iff, List.mem_range]
    refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun fIdx => and_congr_right fun _ => ?_
    constructor
    · intro hsem
      split_ifs at hsem with hc
      · obtain ⟨hf1, hfm⟩ := of_decide_eq_true hc
        rw [sem_fSub, sing_sub_iff hw] at hsem
        have hfi : (τ2 w).testBit (off + 2 + idxFire k (nAtoms k raw) fIdx) = M.fire fIdx w := by
          simp only [τ2, show off + 2 + idxFire k (nAtoms k raw) fIdx = (off + idxFire k (nAtoms k raw) fIdx) + 1 + 1 from by omega,
            testBit_pushSet_succ]; rfl
        exact ⟨hfi ▸ hsem, hf1, (memNat_eq_true _ _).mp hfm⟩
      · rw [sem_fFalse] at hsem; exact hsem.elim
    · rintro ⟨hmf, hf1, hfm⟩
      have hc : decide ((firings.getD fIdx (0, 0, [])).1 = evS ∧ memNat (firings.getD fIdx (0, 0, [])).2.2 valS = true) = true :=
        decide_eq_true ⟨hf1, (memNat_eq_true _ _).mpr hfm⟩
      rw [if_pos hc]
      rw [sem_fSub, sing_sub_iff hw]
      have hfi : (τ2 w).testBit (off + 2 + idxFire k (nAtoms k raw) fIdx) = M.fire fIdx w := by
        simp only [τ2, show off + 2 + idxFire k (nAtoms k raw) fIdx = (off + idxFire k (nAtoms k raw) fIdx) + 1 + 1 from by omega,
          testBit_pushSet_succ]; rfl
      exact hfi.symm ▸ hmf

/-! Part 5C: Semantic proofs for fValidStruct, fValidEv, fValidFire, fValidModel, buildS2S -/

-- Helper: zipping slots and nodes of equal length into List (ℕ × List Bool)
lemma exists_list_pair_iff {k n : ℕ} (P : List (ℕ × List Bool) → Prop) :
    (∃ slots ∈ allTuples k n, ∃ us : List (List Bool), us.length = n ∧ P (slots.zip us)) ↔
    (∃ ps : List (ℕ × List Bool), ps.length = n ∧ (∀ j < ps.length, (ps.getD j (0, [])).1 < k) ∧ P ps) := by
  constructor
  · rintro ⟨slots, hsl, us, hus, hP⟩
    obtain ⟨hsl_len, hsl_lt⟩ := (mem_allTuples k n slots).mp hsl
    refine ⟨slots.zip us, by simp [hsl_len, hus], fun j hj => ?_, hP⟩
    have hj' : j < slots.length := by simp [hsl_len, hus] at hj; omega
    have hj2 : j < us.length := by simp [hsl_len, hus] at hj; omega
    have hgz : ((slots.zip us).getD j (0, [])).1 = slots.getD j 0 := by
      rw [getD_of_lt _ (by simp [hsl_len, hus]; omega), getD_of_lt _ hj']
      simp [List.getElem_zip]
    rw [hgz]
    exact hsl_lt _ (getD_mem_of_lt slots hj' 0)
  · rintro ⟨ps, hlen, hlt, hP⟩
    refine ⟨ps.map Prod.fst, (mem_allTuples k n _).mpr ⟨by simp [hlen], fun s hs => ?_⟩,
      ps.map Prod.snd, by simp [hlen], ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      obtain ⟨j, hj, hgj⟩ := exists_idx_of_mem ps hp (0, [])
      have := hlt j hj; rwa [hgj] at this
    · have hzip : (ps.map Prod.fst).zip (ps.map Prod.snd) = ps := by
        clear hlen hlt hP
        induction ps with
        | nil => rfl
        | cons x xs ih => simp [List.zip_cons_cons, ih]
      rwa [hzip]

lemma forall_list_pair_iff {k n : ℕ} (P : List (ℕ × List Bool) → Prop) :
    (∀ slots ∈ allTuples k n, ∀ us : List (List Bool), us.length = n → P (slots.zip us)) ↔
    (∀ ps : List (ℕ × List Bool), ps.length = n → (∀ j < ps.length, (ps.getD j (0, [])).1 < k) → P ps) := by
  have h := exists_list_pair_iff (k := k) (n := n) (fun ps => ¬ P ps)
  constructor
  · intro hall ps hlen hlt
    by_contra hnp
    obtain ⟨slots, hsl, us, hus, hnp'⟩ := h.mpr ⟨ps, hlen, hlt, hnp⟩
    exact hnp' (hall slots hsl us hus)
  · intro hall slots hsl us hus
    by_contra hnp
    obtain ⟨ps, hlen, hlt, hnp'⟩ := h.mp ⟨slots, hsl, us, hus, hnp⟩
    exact hnp' (hall ps hlen hlt)

lemma getD_zip_eq {slots : List ℕ} {us : List (List Bool)} {j : ℕ}
    (hj1 : j < slots.length) (hj2 : j < us.length) :
    (slots.zip us).getD j (0, []) = (slots.getD j 0, us.getD j []) := by
  rw [getD_of_lt (slots.zip us) (by simp; omega), getD_of_lt slots hj1, getD_of_lt us hj2]
  simp [List.getElem_zip]

-- Helper for all j < n have born and kind = false
lemma sem_valList_ok (k ar off n : ℕ) (raw : RawRuleSet) (slots : List ℕ)
    (us : List (List Bool)) (τ : List Bool → ℕ)
    (hlen_s : slots.length = n) (hlen_u : us.length = n) :
    HasArity (fAndList (ar + n) ((List.range n).map fun j =>
      fAnd (fBorn k (ar + n) (off + n) (slots.getD j 0) (n - 1 - j))
        (fNeg (fSub (ar + n) (n - 1 - j) (off + n + idxKind k (slots.getD j 0)))))) (ar + n) ∧
    (semOf (fAndList (ar + n) ((List.range n).map fun j =>
      fAnd (fBorn k (ar + n) (off + n) (slots.getD j 0) (n - 1 - j))
        (fNeg (fSub (ar + n) (n - 1 - j) (off + n + idxKind k (slots.getD j 0))))))
      (pushSets (us.map singSet) τ) ↔
     ∀ j < (slots.zip us).length,
       (slotModelAt k raw off τ).born ((slots.zip us).getD j (0, [])).1 ((slots.zip us).getD j (0, [])).2 ∧
       (slotModelAt k raw off τ).kind ((slots.zip us).getD j (0, [])).1 ((slots.zip us).getD j (0, [])).2 = false) := by
  have ha : HasArity (fAndList (ar + n) ((List.range n).map fun j =>
      fAnd (fBorn k (ar + n) (off + n) (slots.getD j 0) (n - 1 - j))
        (fNeg (fSub (ar + n) (n - 1 - j) (off + n + idxKind k (slots.getD j 0)))))) (ar + n) :=
    ha_fAndList (by intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨_, _, rfl⟩ := hp
                    exact ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fNeg (ha_fSub _ _ _)))
  refine ⟨ha, ?_⟩
  rw [sem_fAndList (by intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨_, _, rfl⟩ := hp
                       exact ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fNeg (ha_fSub _ _ _)))]
  simp only [List.mem_map, List.mem_range]
  have hlen_z : (slots.zip us).length = n := by simp [hlen_s, hlen_u]
  have hsm : slotModelAt k raw (off + n) (pushSets (us.map singSet) τ) = slotModelAt k raw off τ := by
    have hml : (us.map singSet).length = n := by simp [hlen_u]
    simpa [hml] using slotModelAt_pushSets k raw off (us.map singSet) τ
  have hstep : ∀ j < n,
      semOf (fAnd (fBorn k (ar + n) (off + n) (slots.getD j 0) (n - 1 - j))
        (fNeg (fSub (ar + n) (n - 1 - j) (off + n + idxKind k (slots.getD j 0)))))
        (pushSets (us.map singSet) τ) ↔
      (slotModelAt k raw off τ).born ((slots.zip us).getD j (0, [])).1 ((slots.zip us).getD j (0, [])).2 ∧
      (slotModelAt k raw off τ).kind ((slots.zip us).getD j (0, [])).1 ((slots.zip us).getD j (0, [])).2 = false := by
    intro j hj
    have hj_s : j < slots.length := hlen_s.symm ▸ hj
    have hj_u : j < us.length := hlen_u.symm ▸ hj
    have hsing : IsSing (pushSets (us.map singSet) τ) (n - 1 - j) (us.getD j []) :=
      hlen_u ▸ isSing_pushSets_map hj_u
    rw [sem_fAnd (ha_fBorn _ _ _ _ _) (ha_fNeg (ha_fSub _ _ _)),
      sem_fBorn k (ar + n) (off + n) (slots.getD j 0) (n - 1 - j) raw _ (us.getD j []) hsing, hsm,
      sem_fNeg (ha_fSub _ _ _), sem_fSub, sing_sub_iff hsing, getD_zip_eq hj_s hj_u]
    have hkd : (pushSets (us.map singSet) τ (us.getD j [])).testBit (off + n + idxKind k (slots.getD j 0)) =
        (slotModelAt k raw off τ).kind (slots.getD j 0) (us.getD j []) := by
      have : (slotModelAt k raw (off + n) (pushSets (us.map singSet) τ)).kind (slots.getD j 0) (us.getD j []) =
          (slotModelAt k raw off τ).kind (slots.getD j 0) (us.getD j []) := by rw [hsm]
      exact this
    rw [hkd, Bool.not_eq_true]
  rw [hlen_z]
  constructor
  · intro hall j hj; exact (hstep j hj).mp (hall _ ⟨j, hj, rfl⟩)
  · rintro hall _ ⟨j, hj, rfl⟩; exact (hstep j hj).mpr (hall j hj)

private lemma ha_valList_conj (k ar off' n : ℕ) (slots : List ℕ) :
    HasArity (fAndList (ar + n) ((List.range n).map fun j =>
      fAnd (fBorn k (ar + n) off' (slots.getD j 0) (n - 1 - j))
        (fNeg (fSub (ar + n) (n - 1 - j) (off' + idxKind k (slots.getD j 0)))))) (ar + n) :=
  ha_fAndList_map (fun _ _ => ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fNeg (ha_fSub _ _ _)))

private lemma sem_fValidStruct_c1 (k ar : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fAndList ar ((List.range k).map fun s =>
      fAllSing ar (fImp (fIsRoot (ar + 1) 0) (fNeg (fSub (ar + 1) 0 (1 + idxKeep k s)))))) τ ↔
      ∀ s < k, (slotModelAt k raw 0 τ).keep s [] = false := by
  rw [sem_fAndList_map fun _ _ => ha_fAllSing (ha_fImp (ha_fIsRoot _ _) (ha_fNeg (ha_fSub _ _ _)))]
  simp only [List.mem_range]
  refine forall_congr' fun s => imp_congr_right fun _ => ?_
  rw [sem_fAllSing (ha_fImp (ha_fIsRoot _ _) (ha_fNeg (ha_fSub _ _ _)))]
  constructor
  · intro h
    have h0 := h []
    have hr := isSing_pushSet_zero [] τ
    rw [sem_fImp (ha_fIsRoot _ _) (ha_fNeg (ha_fSub _ _ _)), sem_fIsRoot, sem_fNeg (ha_fSub _ _ _),
      sem_fSub, sing_sub_iff hr] at h0
    have htb : (pushSet (singSet []) τ []).testBit (1 + idxKeep k s) = (slotModelAt k raw 0 τ).keep s [] := by
      rw [show 1 + idxKeep k s = idxKeep k s + 1 from by omega, testBit_pushSet_succ]; simp [slotModelAt]
    rw [htb, Bool.not_eq_true] at h0
    exact h0 (fun w hw => (hr w).mp hw)
  · intro h u
    have hu := isSing_pushSet_zero u τ
    rw [sem_fImp (ha_fIsRoot _ _) (ha_fNeg (ha_fSub _ _ _)), sem_fIsRoot, sem_fNeg (ha_fSub _ _ _),
      sem_fSub, sing_sub_iff hu]
    intro hr
    have hunil : u = [] := hr u ((hu u).mpr rfl)
    subst hunil
    have htb : (pushSet (singSet []) τ []).testBit (1 + idxKeep k s) = (slotModelAt k raw 0 τ).keep s [] := by
      rw [show 1 + idxKeep k s = idxKeep k s + 1 from by omega, testBit_pushSet_succ]; simp [slotModelAt]
    rw [htb, h]; decide

private lemma sem_fValidStruct_c2 (k ar : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fAndList ar ((List.range k).map fun s => fSub ar (idxKeep k s) (idxPres s))) τ ↔
      ∀ s < k, ∀ w, (slotModelAt k raw 0 τ).keep s w = true → (slotModelAt k raw 0 τ).pres s w = true := by
  rw [sem_fAndList_map fun _ _ => ha_fSub _ _ _]
  simp only [List.mem_range, sem_fSub, slotModelAt, Nat.zero_add]

private lemma sem_fValidStruct_c3 (k ar : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fAndList ar ((List.range k).map fun s =>
      fAllSing ar (fAnd
        (fImp (fSucc0 (ar + 1) 0 (1 + idxKeep k s))
          (fAnd (fSub (ar + 1) 0 (1 + idxPres s))
            (fIff (fSub (ar + 1) 0 (1 + idxKind k s)) (fSucc0 (ar + 1) 0 (1 + idxKind k s)))))
        (fImp (fSucc1 (ar + 1) 0 (1 + idxKeep k s))
          (fAnd (fSub (ar + 1) 0 (1 + idxPres s))
            (fIff (fSub (ar + 1) 0 (1 + idxKind k s)) (fSucc1 (ar + 1) 0 (1 + idxKind k s)))))))) τ ↔
      ∀ s < k, ∀ w (b : Bool), (slotModelAt k raw 0 τ).keep s (w ++ [b]) = true →
        (slotModelAt k raw 0 τ).pres s w = true ∧
        (slotModelAt k raw 0 τ).kind s w = (slotModelAt k raw 0 τ).kind s (w ++ [b]) := by
  rw [sem_fAndList_map fun _ _ => ha_fAllSing (ha_fAnd
    (ha_fImp (ha_fSucc0 _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc0 _ _ _))))
    (ha_fImp (ha_fSucc1 _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc1 _ _ _)))))]
  simp only [List.mem_range]
  refine forall_congr' fun s => imp_congr_right fun _ => ?_
  rw [sem_fAllSing (ha_fAnd
    (ha_fImp (ha_fSucc0 _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc0 _ _ _))))
    (ha_fImp (ha_fSucc1 _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc1 _ _ _)))))]
  refine forall_congr' fun w => ?_
  have hw := isSing_pushSet_zero w τ
  have hsucc0_s : ∀ j, (∀ z, (pushSet (singSet w) τ z).testBit 0 = true →
      (pushSet (singSet w) τ (z ++ [false])).testBit (1 + j) = true) ↔ (τ (w ++ [false])).testBit j = true := by
    intro j
    constructor
    · intro h; have := h w ((hw w).mpr rfl)
      rwa [show 1 + j = j + 1 from by omega, testBit_pushSet_succ] at this
    · intro h z hz; rw [(hw z).mp hz, show 1 + j = j + 1 from by omega, testBit_pushSet_succ]; exact h
  have hsucc1_s : ∀ j, (∀ z, (pushSet (singSet w) τ z).testBit 0 = true →
      (pushSet (singSet w) τ (z ++ [true])).testBit (1 + j) = true) ↔ (τ (w ++ [true])).testBit j = true := by
    intro j
    constructor
    · intro h; have := h w ((hw w).mpr rfl)
      rwa [show 1 + j = j + 1 from by omega, testBit_pushSet_succ] at this
    · intro h z hz; rw [(hw z).mp hz, show 1 + j = j + 1 from by omega, testBit_pushSet_succ]; exact h
  have hsub_s : ∀ j, (pushSet (singSet w) τ w).testBit (1 + j) = (τ w).testBit j := by
    intro j; rw [show 1 + j = j + 1 from by omega, testBit_pushSet_succ]
  rw [sem_fAnd (ha_fImp (ha_fSucc0 _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc0 _ _ _))))
      (ha_fImp (ha_fSucc1 _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc1 _ _ _)))),
    sem_fImp (ha_fSucc0 _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc0 _ _ _))),
    sem_fImp (ha_fSucc1 _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc1 _ _ _))),
    sem_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc0 _ _ _)),
    sem_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc1 _ _ _)),
    sem_fIff (ha_fSub _ _ _) (ha_fSucc0 _ _ _),
    sem_fIff (ha_fSub _ _ _) (ha_fSucc1 _ _ _),
    sem_fSucc0, sem_fSucc0, sem_fSucc1, sem_fSucc1, sem_fSub, sem_fSub,
    sing_sub_iff hw, sing_sub_iff hw, hsub_s, hsub_s, hsucc0_s, hsucc0_s, hsucc1_s, hsucc1_s]
  simp [slotModelAt, Bool.forall_bool]

private lemma sem_fValidStruct_c4 (k ar : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fAndList ar ((List.range (allRawAtoms k raw.1).length).map fun aIdx =>
      fAndList ar (((allRawAtoms k raw.1).getD aIdx (0, [])).2.map fun s =>
        fAnd (fSub ar (idxDAtom k aIdx) (idxPres s))
          (fDisjoint ar (idxDAtom k aIdx) (idxKind k s))))) τ ↔
      ∀ aIdx < (allRawAtoms k raw.1).length, ∀ w, (slotModelAt k raw 0 τ).dAtom aIdx w = true →
        ∀ s ∈ ((allRawAtoms k raw.1).getD aIdx (0, [])).2,
          (slotModelAt k raw 0 τ).pres s w = true ∧ (slotModelAt k raw 0 τ).kind s w = false := by
  rw [sem_fAndList_map fun _ _ => ha_fAndList_map fun _ _ => ha_fAnd (ha_fSub _ _ _) (ha_fDisjoint _ _ _)]
  simp only [List.mem_range]
  refine forall_congr' fun aIdx => imp_congr_right fun _ => ?_
  rw [sem_fAndList_map fun _ _ => ha_fAnd (ha_fSub _ _ _) (ha_fDisjoint _ _ _)]
  have h4step : ∀ s, semOf (fAnd (fSub ar (idxDAtom k aIdx) (idxPres s)) (fDisjoint ar (idxDAtom k aIdx) (idxKind k s))) τ ↔
      (∀ w, (slotModelAt k raw 0 τ).dAtom aIdx w = true → (slotModelAt k raw 0 τ).pres s w = true) ∧
      (∀ w, (slotModelAt k raw 0 τ).dAtom aIdx w = true → (slotModelAt k raw 0 τ).kind s w = false) := fun s => by
    rw [sem_fAnd (ha_fSub _ _ _) (ha_fDisjoint _ _ _), sem_fSub, sem_fDisjoint]
    simp [slotModelAt, not_and, Bool.not_eq_true]
  simp only [h4step]
  constructor
  · intro h w hda s hs; exact ⟨(h s hs).1 w hda, (h s hs).2 w hda⟩
  · intro h s hs; exact ⟨fun w hda => (h w hda s hs).1, fun w hda => (h w hda s hs).2⟩

private lemma sem_fValidStruct_c5 (k ar : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fAndList ar ((List.range k).flatMap fun s₁ =>
      (List.range k).map fun s₂ =>
        fAnd (fSub ar (idxEdge k s₁ s₂) (idxPres s₁))
          (fAnd (fSub ar (idxEdge k s₁ s₂) (idxKind k s₁))
            (fAnd (fSub ar (idxEdge k s₁ s₂) (idxPres s₂))
              (fSub ar (idxEdge k s₁ s₂) (idxKind k s₂)))))) τ ↔
      ∀ s₁ < k, ∀ s₂ < k, ∀ w, (slotModelAt k raw 0 τ).edge s₁ s₂ w = true →
        (slotModelAt k raw 0 τ).pres s₁ w = true ∧ (slotModelAt k raw 0 τ).kind s₁ w = true ∧
        (slotModelAt k raw 0 τ).pres s₂ w = true ∧ (slotModelAt k raw 0 τ).kind s₂ w = true := by
  rw [sem_fAndList_flatMap fun _ _ _ _ =>
    ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _)))]
  simp only [List.mem_range]
  refine forall_congr' fun s₁ => imp_congr_right fun _ => forall_congr' fun s₂ => imp_congr_right fun _ => ?_
  rw [sem_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _))),
    sem_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _)),
    sem_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _), sem_fSub, sem_fSub, sem_fSub, sem_fSub]
  simp only [slotModelAt, Nat.zero_add]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ w he; exact ⟨h1 w he, h2 w he, h3 w he, h4 w he⟩
  · intro h; exact ⟨fun w he => (h w he).1, fun w he => (h w he).2.1, fun w he => (h w he).2.2.1, fun w he => (h w he).2.2.2⟩

private lemma sem_fValidStruct_c6 (k ar : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fAndList ar ((List.range (allRawFirings k raw.2).length).map fun fIdx =>
      let f := (allRawFirings k raw.2).getD fIdx (0, 0, [])
      fAnd (fSub ar (idxFire k (allRawAtoms k raw.1).length fIdx) (idxPres f.1))
        (fAnd (fSub ar (idxFire k (allRawAtoms k raw.1).length fIdx) (idxKind k f.1))
          (fAndList ar (f.2.2.map fun s =>
            fAnd (fSub ar (idxFire k (allRawAtoms k raw.1).length fIdx) (idxPres s))
              (fDisjoint ar (idxFire k (allRawAtoms k raw.1).length fIdx) (idxKind k s))))))) τ ↔
      ∀ fIdx < (allRawFirings k raw.2).length, ∀ w, (slotModelAt k raw 0 τ).fire fIdx w = true →
        let f := (allRawFirings k raw.2).getD fIdx (0, 0, [])
        (slotModelAt k raw 0 τ).pres f.1 w = true ∧ (slotModelAt k raw 0 τ).kind f.1 w = true ∧
        ∀ s ∈ f.2.2, (slotModelAt k raw 0 τ).pres s w = true ∧ (slotModelAt k raw 0 τ).kind s w = false := by
  rw [sem_fAndList_map fun _ _ => ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fSub _ _ _)
    (ha_fAndList_map fun _ _ => ha_fAnd (ha_fSub _ _ _) (ha_fDisjoint _ _ _)))]
  simp only [List.mem_range]
  refine forall_congr' fun fIdx => imp_congr_right fun _ => ?_
  have haL : HasArity (fAndList ar (((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.2.map fun s =>
      fAnd (fSub ar (idxFire k (allRawAtoms k raw.1).length fIdx) (idxPres s))
        (fDisjoint ar (idxFire k (allRawAtoms k raw.1).length fIdx) (idxKind k s)))) ar :=
    ha_fAndList_map fun _ _ => ha_fAnd (ha_fSub _ _ _) (ha_fDisjoint _ _ _)
  rw [sem_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fSub _ _ _) haL), sem_fAnd (ha_fSub _ _ _) haL,
    sem_fSub, sem_fSub,
    sem_fAndList_map fun _ _ => ha_fAnd (ha_fSub _ _ _) (ha_fDisjoint _ _ _)]
  have h6step : ∀ s, semOf (fAnd (fSub ar (idxFire k (allRawAtoms k raw.1).length fIdx) (idxPres s))
        (fDisjoint ar (idxFire k (allRawAtoms k raw.1).length fIdx) (idxKind k s))) τ ↔
      (∀ w, (slotModelAt k raw 0 τ).fire fIdx w = true → (slotModelAt k raw 0 τ).pres s w = true) ∧
      (∀ w, (slotModelAt k raw 0 τ).fire fIdx w = true → (slotModelAt k raw 0 τ).kind s w = false) := fun s => by
    rw [sem_fAnd (ha_fSub _ _ _) (ha_fDisjoint _ _ _), sem_fSub, sem_fDisjoint]
    simp [slotModelAt, not_and, Bool.not_eq_true, nAtoms]
  simp only [h6step, slotModelAt, Nat.zero_add, nAtoms]
  constructor
  · rintro ⟨h1, h2, h3⟩ w hf
    exact ⟨h1 w hf, h2 w hf, fun s hs => ⟨(h3 s hs).1 w hf, (h3 s hs).2 w hf⟩⟩
  · intro h
    exact ⟨fun w hf => (h w hf).1, fun w hf => (h w hf).2.1,
      fun s hs => ⟨fun w hf => ((h w hf).2.2 s hs).1, fun w hf => ((h w hf).2.2 s hs).2⟩⟩

private lemma sem_fValidStruct_c7 (k ar : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fAndList ar ((List.range (allRawAtoms k raw.1).length).map fun aIdx =>
      fFinite ar (idxDAtom k aIdx))) τ ↔
      ∀ aIdx < (allRawAtoms k raw.1).length, Set.Finite {w | (slotModelAt k raw 0 τ).dAtom aIdx w = true} := by
  rw [sem_fAndList_map fun _ _ => ha_fFinite _ _]
  simp only [List.mem_range, sem_fFinite, slotModelAt, Nat.zero_add]

lemma ha_sem_fValidStruct (k : ℕ) (raw : RawRuleSet) :
    HasArity (fValidStruct k raw) (baseArity k raw) ∧
    ∀ τ, semOf (fValidStruct k raw) τ ↔
      let M := slotModelAt k raw 0 τ
      let atoms := allRawAtoms k raw.1
      let firings := allRawFirings k raw.2
      (∀ s < k, M.keep s [] = false) ∧
      (∀ s < k, ∀ w, M.keep s w = true → M.pres s w = true) ∧
      (∀ s < k, ∀ w (b : Bool), M.keep s (w ++ [b]) = true →
        M.pres s w = true ∧ M.kind s w = M.kind s (w ++ [b])) ∧
      (∀ aIdx < atoms.length, ∀ w, M.dAtom aIdx w = true →
        ∀ s ∈ (atoms.getD aIdx (0, [])).2, M.pres s w = true ∧ M.kind s w = false) ∧
      (∀ s₁ < k, ∀ s₂ < k, ∀ w, M.edge s₁ s₂ w = true →
        M.pres s₁ w = true ∧ M.kind s₁ w = true ∧ M.pres s₂ w = true ∧ M.kind s₂ w = true) ∧
      (∀ fIdx < firings.length, ∀ w, M.fire fIdx w = true →
        let f := firings.getD fIdx (0, 0, [])
        M.pres f.1 w = true ∧ M.kind f.1 w = true ∧
        ∀ s ∈ f.2.2, M.pres s w = true ∧ M.kind s w = false) ∧
      (∀ aIdx < atoms.length, Set.Finite {w | M.dAtom aIdx w = true}) := by
  have ha1 : HasArity (fAndList (baseArity k raw) ((List.range k).map fun s =>
      fAllSing (baseArity k raw) (fImp (fIsRoot (baseArity k raw + 1) 0)
        (fNeg (fSub (baseArity k raw + 1) 0 (1 + idxKeep k s)))))) (baseArity k raw) :=
    ha_fAndList_map fun _ _ => ha_fAllSing (ha_fImp (ha_fIsRoot _ _) (ha_fNeg (ha_fSub _ _ _)))
  have ha2 : HasArity (fAndList (baseArity k raw) ((List.range k).map fun s =>
      fSub (baseArity k raw) (idxKeep k s) (idxPres s))) (baseArity k raw) :=
    ha_fAndList_map fun _ _ => ha_fSub _ _ _
  have ha3 : HasArity (fAndList (baseArity k raw) ((List.range k).map fun s =>
      fAllSing (baseArity k raw) (fAnd
        (fImp (fSucc0 (baseArity k raw + 1) 0 (1 + idxKeep k s))
          (fAnd (fSub (baseArity k raw + 1) 0 (1 + idxPres s))
            (fIff (fSub (baseArity k raw + 1) 0 (1 + idxKind k s)) (fSucc0 (baseArity k raw + 1) 0 (1 + idxKind k s)))))
        (fImp (fSucc1 (baseArity k raw + 1) 0 (1 + idxKeep k s))
          (fAnd (fSub (baseArity k raw + 1) 0 (1 + idxPres s))
            (fIff (fSub (baseArity k raw + 1) 0 (1 + idxKind k s)) (fSucc1 (baseArity k raw + 1) 0 (1 + idxKind k s)))))))) (baseArity k raw) :=
    ha_fAndList_map fun _ _ => ha_fAllSing (ha_fAnd
      (ha_fImp (ha_fSucc0 _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc0 _ _ _))))
      (ha_fImp (ha_fSucc1 _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fIff (ha_fSub _ _ _) (ha_fSucc1 _ _ _)))))
  have ha4 : HasArity (fAndList (baseArity k raw) ((List.range (allRawAtoms k raw.1).length).map fun aIdx =>
      fAndList (baseArity k raw) (((allRawAtoms k raw.1).getD aIdx (0, [])).2.map fun s =>
        fAnd (fSub (baseArity k raw) (idxDAtom k aIdx) (idxPres s))
          (fDisjoint (baseArity k raw) (idxDAtom k aIdx) (idxKind k s))))) (baseArity k raw) :=
    ha_fAndList_map fun _ _ => ha_fAndList_map fun _ _ => ha_fAnd (ha_fSub _ _ _) (ha_fDisjoint _ _ _)
  have ha5 : HasArity (fAndList (baseArity k raw) ((List.range k).flatMap fun s₁ =>
      (List.range k).map fun s₂ =>
        fAnd (fSub (baseArity k raw) (idxEdge k s₁ s₂) (idxPres s₁))
          (fAnd (fSub (baseArity k raw) (idxEdge k s₁ s₂) (idxKind k s₁))
            (fAnd (fSub (baseArity k raw) (idxEdge k s₁ s₂) (idxPres s₂))
              (fSub (baseArity k raw) (idxEdge k s₁ s₂) (idxKind k s₂)))))) (baseArity k raw) :=
    ha_fAndList_flatMap fun _ _ _ _ =>
      ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _)))
  have ha6 : HasArity (fAndList (baseArity k raw) ((List.range (allRawFirings k raw.2).length).map fun fIdx =>
      let f := (allRawFirings k raw.2).getD fIdx (0, 0, [])
      fAnd (fSub (baseArity k raw) (idxFire k (allRawAtoms k raw.1).length fIdx) (idxPres f.1))
        (fAnd (fSub (baseArity k raw) (idxFire k (allRawAtoms k raw.1).length fIdx) (idxKind k f.1))
          (fAndList (baseArity k raw) (f.2.2.map fun s =>
            fAnd (fSub (baseArity k raw) (idxFire k (allRawAtoms k raw.1).length fIdx) (idxPres s))
              (fDisjoint (baseArity k raw) (idxFire k (allRawAtoms k raw.1).length fIdx) (idxKind k s))))))) (baseArity k raw) :=
    ha_fAndList_map fun _ _ => ha_fAnd (ha_fSub _ _ _) (ha_fAnd (ha_fSub _ _ _)
      (ha_fAndList_map fun _ _ => ha_fAnd (ha_fSub _ _ _) (ha_fDisjoint _ _ _)))
  have ha7 : HasArity (fAndList (baseArity k raw) ((List.range (allRawAtoms k raw.1).length).map fun aIdx =>
      fFinite (baseArity k raw) (idxDAtom k aIdx))) (baseArity k raw) :=
    ha_fAndList_map fun _ _ => ha_fFinite _ _
  refine ⟨by dsimp only [fValidStruct]; exact ha_fAndList7 ha1 ha2 ha3 ha4 ha5 ha6 ha7, fun τ => ?_⟩
  dsimp only [fValidStruct]
  exact (sem_fAndList7 ha1 ha2 ha3 ha4 ha5 ha6 ha7).trans
    (and_congr (sem_fValidStruct_c1 k (baseArity k raw) raw τ)
      (and_congr (sem_fValidStruct_c2 k (baseArity k raw) raw τ)
        (and_congr (sem_fValidStruct_c3 k (baseArity k raw) raw τ)
          (and_congr (sem_fValidStruct_c4 k (baseArity k raw) raw τ)
            (and_congr (sem_fValidStruct_c5 k (baseArity k raw) raw τ)
              (and_congr (sem_fValidStruct_c6 k (baseArity k raw) raw τ)
                (sem_fValidStruct_c7 k (baseArity k raw) raw τ)))))))

private lemma sem_fValidEv_c8 (k ar : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fOrList ar ((List.range k).map fun s =>
      fEx (fAnd
        (fAllSing (ar + 1) (fIff (fSub (ar + 2) 0 1)
          (fAnd (fBorn k (ar + 2) 2 s 0) (fSub (ar + 2) 0 (2 + idxKind k s)))))
        (fInfinite (ar + 1) 0)))) τ ↔
      ∃ s < k, Set.Infinite {u | (slotModelAt k raw 0 τ).born s u ∧ (slotModelAt k raw 0 τ).kind s u = true} := by
  let M := slotModelAt k raw 0 τ
  rw [sem_fOrList_map fun _ _ => ha_fEx (ha_fAnd (ha_fAllSing (ha_fIff (ha_fSub _ _ _)
    (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)))) (ha_fInfinite _ _))]
  simp only [List.mem_range]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [sem_fEx (ha_fAnd (ha_fAllSing (ha_fIff (ha_fSub _ _ _) (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)))) (ha_fInfinite _ _))]
  constructor
  · rintro ⟨X, hX⟩
    rw [sem_fAnd (ha_fAllSing (ha_fIff (ha_fSub _ _ _) (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)))) (ha_fInfinite _ _),
      sem_fAllSing (ha_fIff (ha_fSub _ _ _) (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _))),
      sem_fInfinite] at hX
    have hset : {w : List Bool | (pushSet X τ w).testBit 0 = true} = {u | M.born s u ∧ M.kind s u = true} := by
      ext u
      have hu := hX.1 u
      have hsing := isSing_pushSet_zero u (pushSet X τ)
      rw [sem_fIff (ha_fSub _ _ _) (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)),
        sem_fSub, sing_sub_iff hsing,
        sem_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _),
        sem_fBorn k (ar + 2) 2 s 0 raw _ u hsing,
        show (2 : ℕ) = 0 + 1 + 1 from rfl, slotModelAt_pushSet, slotModelAt_pushSet,
        sem_fSub, sing_sub_iff hsing, testBit_pushSet_succ, testBit_pushSet_zero] at hu
      have hkd : (pushSet (singSet u) (pushSet X τ) u).testBit (0 + 1 + 1 + idxKind k s) = M.kind s u := by
        rw [show 0 + 1 + 1 + idxKind k s = (0 + idxKind k s) + 1 + 1 from by omega,
          testBit_pushSet_succ, testBit_pushSet_succ]; rfl
      rw [hkd] at hu
      simp only [Set.mem_ofPred_eq, testBit_pushSet_zero]
      exact hu
    rw [← hset]; exact hX.2
  · intro hinf
    classical
    let X : List Bool → Bool := fun u => decide (M.born s u ∧ M.kind s u = true)
    refine ⟨X, ?_⟩
    rw [sem_fAnd (ha_fAllSing (ha_fIff (ha_fSub _ _ _) (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)))) (ha_fInfinite _ _),
      sem_fAllSing (ha_fIff (ha_fSub _ _ _) (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _))),
      sem_fInfinite]
    refine ⟨fun u => ?_, ?_⟩
    · have hsing := isSing_pushSet_zero u (pushSet X τ)
      rw [sem_fIff (ha_fSub _ _ _) (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)),
        sem_fSub, sing_sub_iff hsing,
        sem_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _),
        sem_fBorn k (ar + 2) 2 s 0 raw _ u hsing,
        show (2 : ℕ) = 0 + 1 + 1 from rfl, slotModelAt_pushSet, slotModelAt_pushSet,
        sem_fSub, sing_sub_iff hsing, testBit_pushSet_succ, testBit_pushSet_zero]
      have hkd : (pushSet (singSet u) (pushSet X τ) u).testBit (0 + 1 + 1 + idxKind k s) = M.kind s u := by
        rw [show 0 + 1 + 1 + idxKind k s = (0 + idxKind k s) + 1 + 1 from by omega,
          testBit_pushSet_succ, testBit_pushSet_succ]; rfl
      rw [hkd]; simp [X, M]
    · have hset : {w : List Bool | (pushSet X τ w).testBit 0 = true} = {u | M.born s u ∧ M.kind s u = true} := by
        ext u; simp only [Set.mem_ofPred_eq, testBit_pushSet_zero]; simp [X]
      rwa [hset]

private lemma sem_fValidEv_c9 (k ar : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fAndList ar ((List.range k).map fun s =>
      fAllSing ar (fImp (fAnd (fBorn k (ar + 1) 1 s 0) (fSub (ar + 1) 0 (1 + idxKind k s)))
        (fAnd
          (fExSing (ar + 1) (fOrList (ar + 2) ((List.range (allRawFirings k raw.2).length).map fun fIdx =>
            if ((allRawFirings k raw.2).getD fIdx (0, 0, [])).1 = s then
              fAnd (fBirthOf k (ar + 2) 2 s 1 0) (fSub (ar + 2) 0 (2 + idxFire k (nAtoms k raw) fIdx))
            else fFalse (ar + 2))))
          (fAllSing (ar + 1) (fAllSing (ar + 2) (fAndList (ar + 3)
            ((List.range (allRawFirings k raw.2).length).flatMap fun f₁ =>
              (List.range (allRawFirings k raw.2).length).map fun f₂ =>
                if decide (((allRawFirings k raw.2).getD f₁ (0, 0, [])).1 = s ∧
                    ((allRawFirings k raw.2).getD f₂ (0, 0, [])).1 = s) then
                  fImp (fAnd (fBirthOf k (ar + 3) 3 s 2 1) (fAnd (fBirthOf k (ar + 3) 3 s 2 0)
                    (fAnd (fSub (ar + 3) 1 (3 + idxFire k (nAtoms k raw) f₁))
                      (fSub (ar + 3) 0 (3 + idxFire k (nAtoms k raw) f₂)))))
                    (if f₁ = f₂ then fSub (ar + 3) 1 0 else fFalse (ar + 3))
                else fTrue (ar + 3))))))))) τ ↔
      let M := slotModelAt k raw 0 τ
      let firings := allRawFirings k raw.2
      ∀ s < k, ∀ u, M.born s u → M.kind s u = true →
        (∃ w, ∃ fIdx < firings.length, (firings.getD fIdx (0, 0, [])).1 = s ∧
          M.birthOf s u w ∧ M.fire fIdx w = true) ∧
        (∀ w₁ w₂, ∀ f₁ < firings.length, ∀ f₂ < firings.length,
          (firings.getD f₁ (0, 0, [])).1 = s → (firings.getD f₂ (0, 0, [])).1 = s →
          M.birthOf s u w₁ → M.birthOf s u w₂ →
          M.fire f₁ w₁ = true → M.fire f₂ w₂ = true → w₁ = w₂ ∧ f₁ = f₂) := by
  let M := slotModelAt k raw 0 τ
  let firings := allRawFirings k raw.2
  have ha9_ex : ∀ s, HasArity (fExSing (ar + 1) (fOrList (ar + 2) ((List.range firings.length).map fun fIdx =>
      if (firings.getD fIdx (0, 0, [])).1 = s then
        fAnd (fBirthOf k (ar + 2) 2 s 1 0) (fSub (ar + 2) 0 (2 + idxFire k (nAtoms k raw) fIdx))
      else fFalse (ar + 2)))) (ar + 1) := fun s =>
    ha_fExSing (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fSub _ _ _); exact ha_fFalse _)
  have ha9_un : ∀ s, HasArity (fAllSing (ar + 1) (fAllSing (ar + 2) (fAndList (ar + 3)
      ((List.range firings.length).flatMap fun f₁ => (List.range firings.length).map fun f₂ =>
        if decide ((firings.getD f₁ (0, 0, [])).1 = s ∧ (firings.getD f₂ (0, 0, [])).1 = s) then
          fImp (fAnd (fBirthOf k (ar + 3) 3 s 2 1) (fAnd (fBirthOf k (ar + 3) 3 s 2 0)
            (fAnd (fSub (ar + 3) 1 (3 + idxFire k (nAtoms k raw) f₁))
              (fSub (ar + 3) 0 (3 + idxFire k (nAtoms k raw) f₂)))))
            (if f₁ = f₂ then fSub (ar + 3) 1 0 else fFalse (ar + 3))
        else fTrue (ar + 3))))) (ar + 1) := fun s =>
    ha_fAllSing (ha_fAllSing (ha_fAndList_flatMap fun _ _ _ _ => by
      split_ifs with h1 h2
      · exact ha_fImp (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
          (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _)))) (ha_fSub _ _ _)
      · exact ha_fImp (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
          (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _)))) (ha_fFalse _)
      · exact ha_fTrue _))
  rw [sem_fAndList_map fun s _ => ha_fAllSing (ha_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _))
    (ha_fAnd (ha9_ex s) (ha9_un s)))]
  simp only [List.mem_range]
  refine forall_congr' fun s => imp_congr_right fun _ => ?_
  rw [sem_fAllSing (ha_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)) (ha_fAnd (ha9_ex s) (ha9_un s)))]
  refine forall_congr' fun u => ?_
  have hu := isSing_pushSet_zero u τ
  rw [sem_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)) (ha_fAnd (ha9_ex s) (ha9_un s)),
    sem_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _),
    sem_fBorn k (ar + 1) 1 s 0 raw _ u hu, show (1 : ℕ) = 0 + 1 from rfl, slotModelAt_pushSet,
    sem_fSub, sing_sub_iff hu, sem_fAnd (ha9_ex s) (ha9_un s)]
  have hkd : (pushSet (singSet u) τ u).testBit (0 + 1 + idxKind k s) = M.kind s u := by
    rw [show 0 + 1 + idxKind k s = (0 + idxKind k s) + 1 from by omega, testBit_pushSet_succ]; rfl
  rw [hkd, and_imp]
  refine imp_congr_right fun _ => imp_congr_right fun _ => and_congr ?_ ?_
  · rw [sem_fExSing (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fSub _ _ _); exact ha_fFalse _)]
    refine exists_congr fun w => ?_
    rw [sem_fOrList_map fun _ _ => by split_ifs; exact ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fSub _ _ _); exact ha_fFalse _]
    simp only [List.mem_range]
    let τ2 := pushSet (singSet w) (pushSet (singSet u) τ)
    have hw := isSing_pushSet_zero w (pushSet (singSet u) τ)
    have hu2 := isSing_pushSet_succ hu (singSet w)
    have hsm2 : slotModelAt k raw 2 τ2 = M := by simp only [τ2, show (2 : ℕ) = 0 + 1 + 1 from rfl, slotModelAt_pushSet, M]
    refine exists_congr fun fIdx => and_congr_right fun _ => ?_
    by_cases hfs : (firings.getD fIdx (0, 0, [])).1 = s
    · rw [if_pos hfs, sem_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fSub _ _ _),
        sem_fBirthOf k (ar + 2) 2 s 1 0 raw τ2 u w hu2 hw, hsm2, sem_fSub, sing_sub_iff hw]
      have hfi : (τ2 w).testBit (2 + idxFire k (nAtoms k raw) fIdx) = M.fire fIdx w := by
        simp only [τ2, show 2 + idxFire k (nAtoms k raw) fIdx = (0 + idxFire k (nAtoms k raw) fIdx) + 1 + 1 from by omega,
          testBit_pushSet_succ]; rfl
      rw [hfi]
      exact ⟨fun h => ⟨hfs, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩
    · rw [if_neg hfs, sem_fFalse]
      exact ⟨False.elim, fun h => hfs h.1⟩
  · have ha_inner : ∀ f₁ ∈ List.range firings.length, ∀ f₂ ∈ List.range firings.length,
        HasArity (if decide ((firings.getD f₁ (0, 0, [])).1 = s ∧ (firings.getD f₂ (0, 0, [])).1 = s) then
          fImp (fAnd (fBirthOf k (ar + 3) 3 s 2 1) (fAnd (fBirthOf k (ar + 3) 3 s 2 0)
            (fAnd (fSub (ar + 3) 1 (3 + idxFire k (nAtoms k raw) f₁))
              (fSub (ar + 3) 0 (3 + idxFire k (nAtoms k raw) f₂)))))
            (if f₁ = f₂ then fSub (ar + 3) 1 0 else fFalse (ar + 3))
        else fTrue (ar + 3)) (ar + 3) := fun _ _ _ _ => by
      split_ifs with h1 h2
      · exact ha_fImp (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
          (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _)))) (ha_fSub _ _ _)
      · exact ha_fImp (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
          (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _)))) (ha_fFalse _)
      · exact ha_fTrue _
    rw [sem_fAllSing (ha_fAllSing (ha_fAndList_flatMap ha_inner))]
    refine forall_congr' fun w₁ => ?_
    rw [sem_fAllSing (ha_fAndList_flatMap ha_inner)]
    refine forall_congr' fun w₂ => ?_
    rw [sem_fAndList_flatMap ha_inner]
    simp only [List.mem_range]
    let τ3 := pushSet (singSet w₂) (pushSet (singSet w₁) (pushSet (singSet u) τ))
    have hw2 : IsSing τ3 0 w₂ := isSing_pushSet_zero w₂ _
    have hw1 : IsSing τ3 1 w₁ := isSing_pushSet_succ (isSing_pushSet_zero w₁ _) (singSet w₂)
    have hu3 : IsSing τ3 2 u := isSing_pushSet_succ (isSing_pushSet_succ hu (singSet w₁)) (singSet w₂)
    have hsm3 : slotModelAt k raw 3 τ3 = M := by
      simp only [τ3, show (3 : ℕ) = 0 + 1 + 1 + 1 from rfl, slotModelAt_pushSet, M]
    refine forall_congr' fun f₁ => imp_congr_right fun _ => forall_congr' fun f₂ => imp_congr_right fun _ => ?_
    change semOf _ τ3 ↔ _
    by_cases hc : (firings.getD f₁ (0, 0, [])).1 = s ∧ (firings.getD f₂ (0, 0, [])).1 = s
    · rw [if_pos (decide_eq_true hc)]
      have haC : HasArity (if f₁ = f₂ then fSub (ar + 3) 1 0 else fFalse (ar + 3)) (ar + 3) := by
        split_ifs; exact ha_fSub _ _ _; exact ha_fFalse _
      rw [sem_fImp (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _)))) haC,
        sem_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _))),
        sem_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _)),
        sem_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _),
        sem_fBirthOf k (ar + 3) 3 s 2 1 raw τ3 u w₁ hu3 hw1,
        sem_fBirthOf k (ar + 3) 3 s 2 0 raw τ3 u w₂ hu3 hw2, hsm3,
        sem_fSub, sing_sub_iff hw1, sem_fSub, sing_sub_iff hw2]
      have hfi1 : (τ3 w₁).testBit (3 + idxFire k (nAtoms k raw) f₁) = M.fire f₁ w₁ := by
        simp only [τ3, show 3 + idxFire k (nAtoms k raw) f₁ = (0 + idxFire k (nAtoms k raw) f₁) + 1 + 1 + 1 from by omega,
          testBit_pushSet_succ]; rfl
      have hfi2 : (τ3 w₂).testBit (3 + idxFire k (nAtoms k raw) f₂) = M.fire f₂ w₂ := by
        simp only [τ3, show 3 + idxFire k (nAtoms k raw) f₂ = (0 + idxFire k (nAtoms k raw) f₂) + 1 + 1 + 1 from by omega,
          testBit_pushSet_succ]; rfl
      rw [hfi1, hfi2]
      by_cases hf12 : f₁ = f₂
      · rw [if_pos hf12, sem_fSub, sing_eq_iff hw1 hw2]
        exact ⟨fun h _ _ hb1 hb2 hf1 hf2 => ⟨h ⟨hb1, hb2, hf1, hf2⟩, hf12⟩,
          fun h ⟨hb1, hb2, hf1, hf2⟩ => (h hc.1 hc.2 hb1 hb2 hf1 hf2).1⟩
      · rw [if_neg hf12, sem_fFalse]
        exact ⟨fun h _ _ hb1 hb2 hf1 hf2 => (h ⟨hb1, hb2, hf1, hf2⟩).elim,
          fun h ⟨hb1, hb2, hf1, hf2⟩ => hf12 (h hc.1 hc.2 hb1 hb2 hf1 hf2).2⟩
    · rw [if_neg (by rw [decide_eq_false hc]; decide), sem_fTrue]
      exact ⟨fun _ h1 h2 => (hc ⟨h1, h2⟩).elim, fun _ => trivial⟩

private lemma sem_fValidEv_c10 (k ar : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fAndList ar ((List.range k).map fun s =>
      fAllSing ar (fImp (fAnd (fBorn k (ar + 1) 1 s 0) (fSub (ar + 1) 0 (1 + idxKind k s)))
        (fNeg (fTransE k (ar + 1) 1 s 0 s 0))))) τ ↔
      let M := slotModelAt k raw 0 τ
      let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
      ∀ s < k, ∀ u, M.born s u → M.kind s u = true → ¬ Relation.TransGen Erel (s, u) (s, u) := by
  let M := slotModelAt k raw 0 τ
  rw [sem_fAndList_map fun _ _ => ha_fAllSing (ha_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _))
    (ha_fNeg (ha_fTransE _ _ _ _ _ _ _)))]
  simp only [List.mem_range]
  refine forall_congr' fun s => imp_congr_right fun hs => ?_
  rw [sem_fAllSing (ha_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)) (ha_fNeg (ha_fTransE _ _ _ _ _ _ _)))]
  refine forall_congr' fun u => ?_
  have hu := isSing_pushSet_zero u τ
  rw [sem_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)) (ha_fNeg (ha_fTransE _ _ _ _ _ _ _)),
    sem_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _),
    sem_fBorn k (ar + 1) 1 s 0 raw _ u hu, show (1 : ℕ) = 0 + 1 from rfl, slotModelAt_pushSet,
    sem_fSub, sing_sub_iff hu, sem_fNeg (ha_fTransE _ _ _ _ _ _ _),
    sem_fTransE k (ar + 1) 1 s 0 s 0 hs hs raw _ u u hu hu, slotModelAt_pushSet]
  have hkd : (pushSet (singSet u) τ u).testBit (0 + 1 + idxKind k s) = M.kind s u := by
    rw [show 0 + 1 + idxKind k s = (0 + idxKind k s) + 1 from by omega, testBit_pushSet_succ]; rfl
  rw [hkd, and_imp]

private lemma sem_fValidEv_c11 (k ar : ℕ) (raw : RawRuleSet) (τ : List Bool → ℕ) :
    semOf (fAndList ar ((List.range k).map fun s =>
      fAllSing ar (fImp (fAnd (fBorn k (ar + 1) 1 s 0) (fSub (ar + 1) 0 (1 + idxKind k s)))
        (fAndList (ar + 1) ((List.range k).map fun s' =>
          fEx (fAnd
            (fAllSing (ar + 2) (fIff (fSub (ar + 3) 0 1)
              (fAnd (fBorn k (ar + 3) 3 s' 0)
                (fAnd (fSub (ar + 3) 0 (3 + idxKind k s'))
                  (fTransE k (ar + 3) 3 s' 0 s 2)))))
            (fFinite (ar + 2) 0))))))) τ ↔
      let M := slotModelAt k raw 0 τ
      let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
      ∀ s < k, ∀ u, M.born s u → M.kind s u = true →
        ∀ s' < k, Set.Finite {v | M.born s' v ∧ M.kind s' v = true ∧ Relation.TransGen Erel (s', v) (s, u)} := by
  let M := slotModelAt k raw 0 τ
  let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
  have ha_inner : ∀ s s', HasArity (fEx (fAnd
      (fAllSing (ar + 2) (fIff (fSub (ar + 3) 0 1)
        (fAnd (fBorn k (ar + 3) 3 s' 0) (fAnd (fSub (ar + 3) 0 (3 + idxKind k s'))
          (fTransE k (ar + 3) 3 s' 0 s 2)))))
      (fFinite (ar + 2) 0))) (ar + 1) := fun _ _ =>
    ha_fEx (ha_fAnd (ha_fAllSing (ha_fIff (ha_fSub _ _ _)
      (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fTransE _ _ _ _ _ _ _))))) (ha_fFinite _ _))
  rw [sem_fAndList_map fun s _ => ha_fAllSing (ha_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _))
    (ha_fAndList_map fun s' _ => ha_inner s s'))]
  simp only [List.mem_range]
  refine forall_congr' fun s => imp_congr_right fun hs => ?_
  rw [sem_fAllSing (ha_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)) (ha_fAndList_map fun s' _ => ha_inner s s'))]
  refine forall_congr' fun u => ?_
  have hu := isSing_pushSet_zero u τ
  rw [sem_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)) (ha_fAndList_map fun s' _ => ha_inner s s'),
    sem_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _),
    sem_fBorn k (ar + 1) 1 s 0 raw _ u hu, show (1 : ℕ) = 0 + 1 from rfl, slotModelAt_pushSet,
    sem_fSub, sing_sub_iff hu]
  have hkd : (pushSet (singSet u) τ u).testBit (0 + 1 + idxKind k s) = M.kind s u := by
    rw [show 0 + 1 + idxKind k s = (0 + idxKind k s) + 1 from by omega, testBit_pushSet_succ]; rfl
  rw [hkd, and_imp]
  refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [sem_fAndList_map fun s' _ => ha_inner s s']
  simp only [List.mem_range]
  refine forall_congr' fun s' => imp_congr_right fun hs' => ?_
  rw [sem_fEx (ha_fAnd (ha_fAllSing (ha_fIff (ha_fSub _ _ _)
    (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fTransE _ _ _ _ _ _ _))))) (ha_fFinite _ _))]
  have hiff_Y : ∀ Y : List Bool → Bool,
      semOf (fAllSing (ar + 2) (fIff (fSub (ar + 3) 0 1)
        (fAnd (fBorn k (ar + 3) 3 s' 0) (fAnd (fSub (ar + 3) 0 (3 + idxKind k s'))
          (fTransE k (ar + 3) 3 s' 0 s 2))))) (pushSet Y (pushSet (singSet u) τ)) ↔
      ∀ v, Y v = true ↔ (M.born s' v ∧ M.kind s' v = true ∧ Relation.TransGen Erel (s', v) (s, u)) := by
    intro Y
    rw [sem_fAllSing (ha_fIff (ha_fSub _ _ _) (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fTransE _ _ _ _ _ _ _))))]
    refine forall_congr' fun v => ?_
    let τ3 := pushSet (singSet v) (pushSet Y (pushSet (singSet u) τ))
    have hv : IsSing τ3 0 v := isSing_pushSet_zero v _
    have hu3 : IsSing τ3 2 u := isSing_pushSet_succ (isSing_pushSet_succ hu Y) (singSet v)
    have hsm3 : slotModelAt k raw 3 τ3 = M := by
      simp only [τ3, show (3 : ℕ) = 0 + 1 + 1 + 1 from rfl, slotModelAt_pushSet, M]
    rw [sem_fIff (ha_fSub _ _ _) (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fTransE _ _ _ _ _ _ _))),
      sem_fSub, sing_sub_iff hv,
      sem_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fTransE _ _ _ _ _ _ _)),
      sem_fAnd (ha_fSub _ _ _) (ha_fTransE _ _ _ _ _ _ _),
      sem_fBorn k (ar + 3) 3 s' 0 raw τ3 v hv,
      sem_fSub, sing_sub_iff hv,
      sem_fTransE k (ar + 3) 3 s' 0 s 2 hs' hs raw τ3 v u hv hu3, hsm3]
    have hy : (τ3 v).testBit 1 = Y v := by
      dsimp only [τ3]; rw [show (1 : ℕ) = 0 + 1 from rfl, testBit_pushSet_succ, testBit_pushSet_zero]
    have hkd' : (τ3 v).testBit (3 + idxKind k s') = M.kind s' v := by
      simp only [τ3, show 3 + idxKind k s' = (0 + idxKind k s') + 1 + 1 + 1 from by omega, testBit_pushSet_succ]; rfl
    rw [hy, hkd']
  constructor
  · rintro ⟨Y, hY⟩
    rw [sem_fAnd (ha_fAllSing (ha_fIff (ha_fSub _ _ _)
      (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fTransE _ _ _ _ _ _ _))))) (ha_fFinite _ _),
      hiff_Y Y, sem_fFinite] at hY
    have hset : {v | (pushSet Y (pushSet (singSet u) τ) v).testBit 0 = true} =
        {v | M.born s' v ∧ M.kind s' v = true ∧ Relation.TransGen Erel (s', v) (s, u)} := by
      ext v; simp only [Set.mem_ofPred_eq, testBit_pushSet_zero, hY.1 v]
    rw [← hset]; exact hY.2
  · intro hfin
    classical
    let Y : List Bool → Bool := fun v => decide (M.born s' v ∧ M.kind s' v = true ∧ Relation.TransGen Erel (s', v) (s, u))
    refine ⟨Y, ?_⟩
    rw [sem_fAnd (ha_fAllSing (ha_fIff (ha_fSub _ _ _)
      (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fTransE _ _ _ _ _ _ _))))) (ha_fFinite _ _),
      hiff_Y Y, sem_fFinite]
    refine ⟨fun v => by simp [Y], ?_⟩
    have hset : {v | (pushSet Y (pushSet (singSet u) τ) v).testBit 0 = true} =
        {v | M.born s' v ∧ M.kind s' v = true ∧ Relation.TransGen Erel (s', v) (s, u)} := by
      ext v; simp only [Set.mem_ofPred_eq, testBit_pushSet_zero]; simp [Y]
    rwa [hset]

lemma ha_sem_fValidEv (k : ℕ) (raw : RawRuleSet) :
    HasArity (fValidEv k raw) (baseArity k raw) ∧
    ∀ τ, semOf (fValidEv k raw) τ ↔
      let M := slotModelAt k raw 0 τ
      let firings := allRawFirings k raw.2
      let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
      (∃ s < k, Set.Infinite {u | M.born s u ∧ M.kind s u = true}) ∧
      (∀ s < k, ∀ u, M.born s u → M.kind s u = true →
        (∃ w, ∃ fIdx < firings.length, (firings.getD fIdx (0, 0, [])).1 = s ∧
          M.birthOf s u w ∧ M.fire fIdx w = true) ∧
        (∀ w₁ w₂, ∀ f₁ < firings.length, ∀ f₂ < firings.length,
          (firings.getD f₁ (0, 0, [])).1 = s → (firings.getD f₂ (0, 0, [])).1 = s →
          M.birthOf s u w₁ → M.birthOf s u w₂ →
          M.fire f₁ w₁ = true → M.fire f₂ w₂ = true → w₁ = w₂ ∧ f₁ = f₂)) ∧
      (∀ s < k, ∀ u, M.born s u → M.kind s u = true → ¬ Relation.TransGen Erel (s, u) (s, u)) ∧
      (∀ s < k, ∀ u, M.born s u → M.kind s u = true →
        ∀ s' < k, Set.Finite {v | M.born s' v ∧ M.kind s' v = true ∧ Relation.TransGen Erel (s', v) (s, u)}) := by
  have ha8 : HasArity (fOrList (baseArity k raw) ((List.range k).map fun s =>
      fEx (fAnd
        (fAllSing (baseArity k raw + 1) (fIff (fSub (baseArity k raw + 2) 0 1)
          (fAnd (fBorn k (baseArity k raw + 2) 2 s 0) (fSub (baseArity k raw + 2) 0 (2 + idxKind k s)))))
        (fInfinite (baseArity k raw + 1) 0)))) (baseArity k raw) :=
    ha_fOrList_map fun _ _ => ha_fEx (ha_fAnd (ha_fAllSing (ha_fIff (ha_fSub _ _ _)
      (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _)))) (ha_fInfinite _ _))
  have ha9 : HasArity (fAndList (baseArity k raw) ((List.range k).map fun s =>
      fAllSing (baseArity k raw) (fImp (fAnd (fBorn k (baseArity k raw + 1) 1 s 0) (fSub (baseArity k raw + 1) 0 (1 + idxKind k s)))
        (fAnd
          (fExSing (baseArity k raw + 1) (fOrList (baseArity k raw + 2) ((List.range (allRawFirings k raw.2).length).map fun fIdx =>
            if ((allRawFirings k raw.2).getD fIdx (0, 0, [])).1 = s then
              fAnd (fBirthOf k (baseArity k raw + 2) 2 s 1 0) (fSub (baseArity k raw + 2) 0 (2 + idxFire k (nAtoms k raw) fIdx))
            else fFalse (baseArity k raw + 2))))
          (fAllSing (baseArity k raw + 1) (fAllSing (baseArity k raw + 2) (fAndList (baseArity k raw + 3)
            ((List.range (allRawFirings k raw.2).length).flatMap fun f₁ =>
              (List.range (allRawFirings k raw.2).length).map fun f₂ =>
                if decide (((allRawFirings k raw.2).getD f₁ (0, 0, [])).1 = s ∧
                    ((allRawFirings k raw.2).getD f₂ (0, 0, [])).1 = s) then
                  fImp (fAnd (fBirthOf k (baseArity k raw + 3) 3 s 2 1) (fAnd (fBirthOf k (baseArity k raw + 3) 3 s 2 0)
                    (fAnd (fSub (baseArity k raw + 3) 1 (3 + idxFire k (nAtoms k raw) f₁))
                      (fSub (baseArity k raw + 3) 0 (3 + idxFire k (nAtoms k raw) f₂)))))
                    (if f₁ = f₂ then fSub (baseArity k raw + 3) 1 0 else fFalse (baseArity k raw + 3))
                else fTrue (baseArity k raw + 3))))))))) (baseArity k raw) :=
    ha_fAndList_map fun _ _ => ha_fAllSing (ha_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _))
      (ha_fAnd
        (ha_fExSing (ha_fOrList_map fun _ _ => by split_ifs; exact ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fSub _ _ _); exact ha_fFalse _))
        (ha_fAllSing (ha_fAllSing (ha_fAndList_flatMap fun _ _ _ _ => by
          split_ifs with h1 h2
          · exact ha_fImp (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
              (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _)))) (ha_fSub _ _ _)
          · exact ha_fImp (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
              (ha_fAnd (ha_fSub _ _ _) (ha_fSub _ _ _)))) (ha_fFalse _)
          · exact ha_fTrue _)))))
  have ha10 : HasArity (fAndList (baseArity k raw) ((List.range k).map fun s =>
      fAllSing (baseArity k raw) (fImp (fAnd (fBorn k (baseArity k raw + 1) 1 s 0) (fSub (baseArity k raw + 1) 0 (1 + idxKind k s)))
        (fNeg (fTransE k (baseArity k raw + 1) 1 s 0 s 0))))) (baseArity k raw) :=
    ha_fAndList_map fun _ _ => ha_fAllSing (ha_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _))
      (ha_fNeg (ha_fTransE _ _ _ _ _ _ _)))
  have ha11 : HasArity (fAndList (baseArity k raw) ((List.range k).map fun s =>
      fAllSing (baseArity k raw) (fImp (fAnd (fBorn k (baseArity k raw + 1) 1 s 0) (fSub (baseArity k raw + 1) 0 (1 + idxKind k s)))
        (fAndList (baseArity k raw + 1) ((List.range k).map fun s' =>
          fEx (fAnd
            (fAllSing (baseArity k raw + 2) (fIff (fSub (baseArity k raw + 3) 0 1)
              (fAnd (fBorn k (baseArity k raw + 3) 3 s' 0)
                (fAnd (fSub (baseArity k raw + 3) 0 (3 + idxKind k s'))
                  (fTransE k (baseArity k raw + 3) 3 s' 0 s 2)))))
            (fFinite (baseArity k raw + 2) 0))))))) (baseArity k raw) :=
    ha_fAndList_map fun _ _ => ha_fAllSing (ha_fImp (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fSub _ _ _))
      (ha_fAndList_map fun _ _ => ha_fEx (ha_fAnd (ha_fAllSing (ha_fIff (ha_fSub _ _ _)
        (ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fAnd (ha_fSub _ _ _) (ha_fTransE _ _ _ _ _ _ _)))))
        (ha_fFinite _ _))))
  refine ⟨by dsimp only [fValidEv]; exact ha_fAndList4 ha8 ha9 ha10 ha11, fun τ => ?_⟩
  dsimp only [fValidEv]
  exact (sem_fAndList4 ha8 ha9 ha10 ha11).trans
    (and_congr (sem_fValidEv_c8 k (baseArity k raw) raw τ)
      (and_congr (sem_fValidEv_c9 k (baseArity k raw) raw τ)
        (and_congr (sem_fValidEv_c10 k (baseArity k raw) raw τ)
          (sem_fValidEv_c11 k (baseArity k raw) raw τ))))

lemma list_eq_zip_snd {slots : List ℕ} {ps : List (ℕ × List Bool)}
    (hlen : ps.length = slots.length)
    (hfst : ∀ j < slots.length, (ps.getD j (0, [])).1 = slots.getD j 0) :
    slots.zip (ps.map Prod.snd) = ps := by
  apply List.ext_getElem
  · simp [hlen]
  · intro j h1 h2
    have hjs : j < slots.length := by simp [hlen] at h1; exact h1
    have hjp : j < ps.length := h2
    have hgz := getD_zip_eq (slots := slots) (us := ps.map Prod.snd) hjs (by simpa using hjp)
    rw [getD_of_lt _ h1, getD_of_lt _ hjs] at hgz
    have hgetp : ps[j]'hjp = ps.getD j (0, []) := (getD_of_lt ps hjp (0, [])).symm
    rw [hgz, getD_map Prod.snd ps j (0, []) [] hjp, hgetp]
    rw [← getD_of_lt slots hjs 0]
    exact Prod.ext (hfst j hjs).symm rfl

set_option maxHeartbeats 1600000 in
lemma ha_sem_fValidFire (k : ℕ) (raw : RawRuleSet) :
    HasArity (fValidFire k raw) (baseArity k raw) ∧
    ∀ τ, semOf (fValidFire k raw) τ ↔
      let M := slotModelAt k raw 0 τ
      let atoms := allRawAtoms k raw.1
      let firings := allRawFirings k raw.2
      let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
      let inD := fun (rel : ℕ) (vals : List (ℕ × List Bool)) =>
        ∃ w, ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧
          (atoms.getD aIdx (0, [])).1 = rel ∧ (atoms.getD aIdx (0, [])).2.length = vals.length ∧
          ∀ j < vals.length, (atoms.getD aIdx (0, [])).2.getD j 0 = (vals.getD j (0, [])).1 ∧
            M.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w
      let inF := fun (ev : ℕ × List Bool) (rel : ℕ) (vals : List (ℕ × List Bool)) =>
        ∃ w, M.birthOf ev.1 ev.2 w ∧ ∃ fIdx < firings.length,
          M.fire fIdx w = true ∧ (firings.getD fIdx (0, 0, [])).1 = ev.1 ∧
          let f := firings.getD fIdx (0, 0, [])
          let r := raw.2.getD f.2.1 ([], [])
          let hv := rHeadVars r
          ∃ b ∈ r.2, b.1 = rel ∧ b.2.length = vals.length ∧
            ∀ j < vals.length, f.2.2.getD (idxOfNat hv (b.2.getD j 0)) 0 = (vals.getD j (0, [])).1 ∧
              M.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w
      let inInst := fun (P : (ℕ × List Bool) → Prop) (rel : ℕ) (vals : List (ℕ × List Bool)) =>
        inD rel vals ∨ ∃ evS < k, ∃ evU, M.born evS evU ∧ M.kind evS evU = true ∧ P (evS, evU) ∧ inF (evS, evU) rel vals
      let occInInst := fun (P : (ℕ × List Bool) → Prop) (val : ℕ × List Bool) =>
        (∃ w, M.birthOf val.1 val.2 w ∧ ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧ val.1 ∈ (atoms.getD aIdx (0, [])).2) ∨
        (∃ evS < k, ∃ evU, M.born evS evU ∧ M.kind evS evU = true ∧ P (evS, evU) ∧
          ∃ w, M.birthOf evS evU w ∧ M.birthOf val.1 val.2 w ∧
          ∃ fIdx < firings.length, M.fire fIdx w = true ∧ (firings.getD fIdx (0, 0, [])).1 = evS ∧
            val.1 ∈ (firings.getD fIdx (0, 0, [])).2.2)
      ∀ fIdx < firings.length, ∀ w, M.fire fIdx w = true →
        let f := firings.getD fIdx (0, 0, [])
        let r := raw.2.getD f.2.1 ([], [])
        let hv := rHeadVars r
        ∃ evU, M.birthOf f.1 evU w ∧
        ∃ hBirths : List (ℕ × List Bool), hBirths.length = hv.length ∧
          (∀ j < hv.length, (hBirths.getD j (0, [])).1 = f.2.2.getD j 0 ∧
            M.birthOf (f.2.2.getD j 0) (hBirths.getD j (0, [])).2 w) ∧
          let evalHead := fun x => hBirths.getD (idxOfNat hv x) (0, [])
          (∃ bOnly : List (ℕ × List Bool), bOnly.length = (rBodyOnlyVars r).length ∧
            (∀ j < bOnly.length, (bOnly.getD j (0, [])).1 < k ∧
              M.born (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 ∧
              M.kind (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 = false) ∧
            let evalB := fun x =>
              if memNat (rBodyOnlyVars r) x then bOnly.getD (idxOfNat (rBodyOnlyVars r) x) (0, [])
              else evalHead x
            ∀ a ∈ r.1, inInst (fun ev => Relation.TransGen Erel ev (f.1, evU)) a.1 (a.2.map evalB)) ∧
          (¬ ∃ exVals : List (ℕ × List Bool), exVals.length = (rExistVars r).length ∧
            (∀ j < exVals.length, (exVals.getD j (0, [])).1 < k ∧
              M.born (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 ∧
              M.kind (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 = false) ∧
            let evalU := fun x =>
              if memNat (rExistVars r) x then exVals.getD (idxOfNat (rExistVars r) x) (0, [])
              else evalHead x
            ∀ b ∈ r.2, inInst (fun ev => ¬ Relation.ReflTransGen Erel (f.1, evU) ev) b.1 (b.2.map evalU)) ∧
          (∀ x ∈ rExistVars r, ¬ occInInst (fun ev => ¬ Relation.ReflTransGen Erel (f.1, evU) ev) (evalHead x)) := by
  let atoms := allRawAtoms k raw.1
  let firings := allRawFirings k raw.2
  let nA := atoms.length
  let ar := baseArity k raw
  have ha_one : ∀ fIdx,
      let f := firings.getD fIdx (0, 0, [])
      let r := raw.2.getD f.2.1 ([], [])
      let hv := rHeadVars r
      let bov := rBodyOnlyVars r
      let evars := rExistVars r
      let nh := hv.length
      let nb := bov.length
      let ne := evars.length
      HasArity
        (fAllSing ar (fImp (fSub (ar + 1) 0 (1 + idxFire k nA fIdx))
          (fExSing (ar + 1) (fAnd (fBirthOf k (ar + 2) 2 f.1 0 1)
            (fExSingN (ar + 2) nh (fAnd
              (fAndList (ar + 2 + nh) ((List.range nh).map fun j =>
                fBirthOf k (ar + 2 + nh) (2 + nh) (f.2.2.getD j 0) (nh - 1 - j) (nh + 1)))
              (fAnd
                (fOrList (ar + 2 + nh) ((allTuples k nb).map fun bSlots =>
                  fExSingN (ar + 2 + nh) nb (fAnd
                    (fAndList (ar + 2 + nh + nb) ((List.range nb).map fun j =>
                      fAnd (fBorn k (ar + 2 + nh + nb) (2 + nh + nb) (bSlots.getD j 0) (nb - 1 - j))
                        (fNeg (fSub (ar + 2 + nh + nb) (nb - 1 - j) (2 + nh + nb + idxKind k (bSlots.getD j 0))))))
                    (fAndList (ar + 2 + nh + nb) (r.1.map fun a =>
                      fInInst k nA (ar + 2 + nh + nb) (2 + nh + nb) 1 f.1 (nh + nb) atoms raw.2 firings a.1
                        (a.2.map fun x =>
                          if memNat bov x then (bSlots.getD (idxOfNat bov x) 0, nb - 1 - idxOfNat bov x)
                          else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + nb)))))))
                (fAnd
                  (fNeg (fOrList (ar + 2 + nh) ((allTuples k ne).map fun eSlots =>
                    fExSingN (ar + 2 + nh) ne (fAnd
                      (fAndList (ar + 2 + nh + ne) ((List.range ne).map fun j =>
                        fAnd (fBorn k (ar + 2 + nh + ne) (2 + nh + ne) (eSlots.getD j 0) (ne - 1 - j))
                          (fNeg (fSub (ar + 2 + nh + ne) (ne - 1 - j) (2 + nh + ne + idxKind k (eSlots.getD j 0))))))
                      (fAndList (ar + 2 + nh + ne) (r.2.map fun b =>
                        fInInst k nA (ar + 2 + nh + ne) (2 + nh + ne) 2 f.1 (nh + ne) atoms raw.2 firings b.1
                          (b.2.map fun x =>
                            if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
                            else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + ne))))))))
                  (fAndList (ar + 2 + nh) (evars.map fun x =>
                    fNeg (fOccInU k nA (ar + 2 + nh) (2 + nh) f.1 nh atoms firings
                      (f.2.2.getD (idxOfNat hv x) 0) (nh - 1 - idxOfNat hv x)))))))))))) ar := by
    intro fIdx
    refine ha_fAllSing (ha_fImp (ha_fSub _ _ _) (ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _)
      (ha_fExSingN (ha_fAnd
        (ha_fAndList (by intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨_, _, rfl⟩ := hp; exact ha_fBirthOf _ _ _ _ _ _))
        (ha_fAnd
          (ha_fOrList (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
                          exact ha_fExSingN (ha_fAnd
                            (ha_fAndList (by intro q hq; simp only [List.mem_map, List.mem_range] at hq; obtain ⟨_, _, rfl⟩ := hq
                                             exact ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fNeg (ha_fSub _ _ _))))
                            (ha_fAndList (by intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; exact ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _)))))
          (ha_fAnd
            (ha_fNeg (ha_fOrList (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
                                     exact ha_fExSingN (ha_fAnd
                                       (ha_fAndList (by intro q hq; simp only [List.mem_map, List.mem_range] at hq; obtain ⟨_, _, rfl⟩ := hq
                                                        exact ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fNeg (ha_fSub _ _ _))))
                                       (ha_fAndList (by intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; exact ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))))))
            (ha_fAndList (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; exact ha_fNeg (ha_fOccInU _ _ _ _ _ _ _ _ _ _))))))))))
  have ha_all : HasArity (fValidFire k raw) ar := by
    unfold fValidFire
    exact ha_fAndList (by intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨fIdx, _, rfl⟩ := hp; exact ha_one fIdx)
  refine ⟨ha_all, fun τ => ?_⟩
  let M := slotModelAt k raw 0 τ
  let Erel : (ℕ × List Bool) → (ℕ × List Bool) → Prop := fun p₁ p₂ => M.directE p₁.1 p₁.2 p₂.1 p₂.2
  unfold fValidFire
  rw [sem_fAndList (by intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨fIdx, _, rfl⟩ := hp; exact ha_one fIdx)]
  simp only [forall_mem_map_iff, List.mem_range]
  refine forall_congr' fun fIdx => imp_congr_right fun hfIdx => ?_
  have hf_sp := (mem_allRawFirings k raw.2 _).mp (getD_mem_of_lt firings hfIdx (0, 0, []))
  let f := firings.getD fIdx (0, 0, [])
  let r := raw.2.getD f.2.1 ([], [])
  let hv := rHeadVars r
  let bov := rBodyOnlyVars r
  let evars := rExistVars r
  let nh := hv.length
  let nb := bov.length
  let ne := evars.length
  have hf1_lt : f.1 < k := hf_sp.1
  have hf2_len : f.2.2.length = nh := hf_sp.2.2.1
  have ha_hb : HasArity (fAndList (ar + 2 + nh) ((List.range nh).map fun j =>
      fBirthOf k (ar + 2 + nh) (2 + nh) (f.2.2.getD j 0) (nh - 1 - j) (nh + 1))) (ar + 2 + nh) :=
    ha_fAndList_map (fun _ _ => ha_fBirthOf _ _ _ _ _ _)
  have ha_b : HasArity (fOrList (ar + 2 + nh) ((allTuples k nb).map fun bSlots =>
      fExSingN (ar + 2 + nh) nb (fAnd
        (fAndList (ar + 2 + nh + nb) ((List.range nb).map fun j =>
          fAnd (fBorn k (ar + 2 + nh + nb) (2 + nh + nb) (bSlots.getD j 0) (nb - 1 - j))
            (fNeg (fSub (ar + 2 + nh + nb) (nb - 1 - j) (2 + nh + nb + idxKind k (bSlots.getD j 0))))))
        (fAndList (ar + 2 + nh + nb) (r.1.map fun a =>
          fInInst k nA (ar + 2 + nh + nb) (2 + nh + nb) 1 f.1 (nh + nb) atoms raw.2 firings a.1
            (a.2.map fun x =>
              if memNat bov x then (bSlots.getD (idxOfNat bov x) 0, nb - 1 - idxOfNat bov x)
              else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + nb))))))) (ar + 2 + nh) :=
    ha_fOrList_map (fun _ _ => ha_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _)))
  have ha_u : HasArity (fNeg (fOrList (ar + 2 + nh) ((allTuples k ne).map fun eSlots =>
      fExSingN (ar + 2 + nh) ne (fAnd
        (fAndList (ar + 2 + nh + ne) ((List.range ne).map fun j =>
          fAnd (fBorn k (ar + 2 + nh + ne) (2 + nh + ne) (eSlots.getD j 0) (ne - 1 - j))
            (fNeg (fSub (ar + 2 + nh + ne) (ne - 1 - j) (2 + nh + ne + idxKind k (eSlots.getD j 0))))))
        (fAndList (ar + 2 + nh + ne) (r.2.map fun b =>
          fInInst k nA (ar + 2 + nh + ne) (2 + nh + ne) 2 f.1 (nh + ne) atoms raw.2 firings b.1
            (b.2.map fun x =>
              if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
              else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + ne)))))))) (ar + 2 + nh) :=
    ha_fNeg (ha_fOrList_map (fun _ _ => ha_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))))
  have ha_f : HasArity (fAndList (ar + 2 + nh) (evars.map fun x =>
      fNeg (fOccInU k nA (ar + 2 + nh) (2 + nh) f.1 nh atoms firings
        (f.2.2.getD (idxOfNat hv x) 0) (nh - 1 - idxOfNat hv x)))) (ar + 2 + nh) :=
    ha_fAndList_map (fun _ _ => ha_fNeg (ha_fOccInU _ _ _ _ _ _ _ _ _ _))
  have ha_body := ha_fAnd ha_hb (ha_fAnd ha_b (ha_fAnd ha_u ha_f))
  rw [sem_fAllSing (ha_fImp (ha_fSub _ _ _) (ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fExSingN ha_body))))]
  refine forall_congr' fun w => ?_
  have hw := isSing_pushSet_zero w τ
  rw [sem_fImp (ha_fSub _ _ _) (ha_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fExSingN ha_body))), sem_fSub, sing_sub_iff hw]
  have hfi : (pushSet (singSet w) τ w).testBit (1 + idxFire k nA fIdx) = M.fire fIdx w := by
    rw [show 1 + idxFire k nA fIdx = (0 + idxFire k nA fIdx) + 1 from by omega, testBit_pushSet_succ]; rfl
  rw [hfi]
  refine imp_congr_right fun _ => ?_
  rw [sem_fExSing (ha_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fExSingN ha_body))]
  refine exists_congr fun evU => ?_
  let τ2 := pushSet (singSet evU) (pushSet (singSet w) τ)
  have hev2 : IsSing τ2 0 evU := isSing_pushSet_zero evU _
  have hw2 : IsSing τ2 1 w := isSing_pushSet_succ hw (singSet evU)
  have hsm2 : slotModelAt k raw 2 τ2 = M := by simp only [τ2, show (2 : ℕ) = 0 + 1 + 1 from rfl, slotModelAt_pushSet, M]
  rw [sem_fAnd (ha_fBirthOf _ _ _ _ _ _) (ha_fExSingN ha_body),
    sem_fBirthOf k (ar + 2) 2 f.1 0 1 raw τ2 evU w hev2 hw2, hsm2]
  refine and_congr_right fun _ => ?_
  rw [sem_fExSingN ha_body]
  -- Show correspondence between hUs : List (List Bool) of length nh and hBirths = f.2.2.zip hUs
  have hbody_eq : ∀ (hUs : List (List Bool)), hUs.length = nh →
      let τh := pushSets (hUs.map singSet) τ2
      let hBirths := f.2.2.zip hUs
      semOf (fAnd
        (fAndList (ar + 2 + nh) ((List.range nh).map fun j =>
          fBirthOf k (ar + 2 + nh) (2 + nh) (f.2.2.getD j 0) (nh - 1 - j) (nh + 1)))
        (fAnd
          (fOrList (ar + 2 + nh) ((allTuples k nb).map fun bSlots =>
            fExSingN (ar + 2 + nh) nb (fAnd
              (fAndList (ar + 2 + nh + nb) ((List.range nb).map fun j =>
                fAnd (fBorn k (ar + 2 + nh + nb) (2 + nh + nb) (bSlots.getD j 0) (nb - 1 - j))
                  (fNeg (fSub (ar + 2 + nh + nb) (nb - 1 - j) (2 + nh + nb + idxKind k (bSlots.getD j 0))))))
              (fAndList (ar + 2 + nh + nb) (r.1.map fun a =>
                fInInst k nA (ar + 2 + nh + nb) (2 + nh + nb) 1 f.1 (nh + nb) atoms raw.2 firings a.1
                  (a.2.map fun x =>
                    if memNat bov x then (bSlots.getD (idxOfNat bov x) 0, nb - 1 - idxOfNat bov x)
                    else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + nb)))))))
          (fAnd
            (fNeg (fOrList (ar + 2 + nh) ((allTuples k ne).map fun eSlots =>
              fExSingN (ar + 2 + nh) ne (fAnd
                (fAndList (ar + 2 + nh + ne) ((List.range ne).map fun j =>
                  fAnd (fBorn k (ar + 2 + nh + ne) (2 + nh + ne) (eSlots.getD j 0) (ne - 1 - j))
                    (fNeg (fSub (ar + 2 + nh + ne) (ne - 1 - j) (2 + nh + ne + idxKind k (eSlots.getD j 0))))))
                (fAndList (ar + 2 + nh + ne) (r.2.map fun b =>
                  fInInst k nA (ar + 2 + nh + ne) (2 + nh + ne) 2 f.1 (nh + ne) atoms raw.2 firings b.1
                    (b.2.map fun x =>
                      if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
                      else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + ne))))))))
            (fAndList (ar + 2 + nh) (evars.map fun x =>
              fNeg (fOccInU k nA (ar + 2 + nh) (2 + nh) f.1 nh atoms firings
                (f.2.2.getD (idxOfNat hv x) 0) (nh - 1 - idxOfNat hv x))))))) τh ↔
      ((∀ j < nh, (hBirths.getD j (0, [])).1 = f.2.2.getD j 0 ∧
          M.birthOf (f.2.2.getD j 0) (hBirths.getD j (0, [])).2 w) ∧
       let evalHead := fun x => hBirths.getD (idxOfNat hv x) (0, [])
       (∃ bOnly : List (ℕ × List Bool), bOnly.length = nb ∧
         (∀ j < bOnly.length, (bOnly.getD j (0, [])).1 < k ∧
           M.born (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 ∧
           M.kind (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 = false) ∧
         let evalB := fun x => if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else evalHead x
         ∀ a ∈ r.1,
           (∃ w', ∃ aIdx < atoms.length, M.dAtom aIdx w' = true ∧
             (atoms.getD aIdx (0, [])).1 = a.1 ∧ (atoms.getD aIdx (0, [])).2.length = (a.2.map evalB).length ∧
             ∀ j < (a.2.map evalB).length, (atoms.getD aIdx (0, [])).2.getD j 0 = ((a.2.map evalB).getD j (0, [])).1 ∧
               M.birthOf ((a.2.map evalB).getD j (0, [])).1 ((a.2.map evalB).getD j (0, [])).2 w') ∨
           (∃ evS < k, ∃ evU', M.born evS evU' ∧ M.kind evS evU' = true ∧
             Relation.TransGen Erel (evS, evU') (f.1, evU) ∧
             ∃ w', M.birthOf evS evU' w' ∧ ∃ fIdx' < firings.length, M.fire fIdx' w' = true ∧
               (firings.getD fIdx' (0, 0, [])).1 = evS ∧
               ∃ b ∈ (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], [])).2,
                 b.1 = a.1 ∧ b.2.length = (a.2.map evalB).length ∧
                 ∀ j < (a.2.map evalB).length,
                   (firings.getD fIdx' (0, 0, [])).2.2.getD (idxOfNat (rHeadVars (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], []))) (b.2.getD j 0)) 0 =
                     ((a.2.map evalB).getD j (0, [])).1 ∧
                   M.birthOf ((a.2.map evalB).getD j (0, [])).1 ((a.2.map evalB).getD j (0, [])).2 w')) ∧
       (¬ ∃ exVals : List (ℕ × List Bool), exVals.length = ne ∧
         (∀ j < exVals.length, (exVals.getD j (0, [])).1 < k ∧
           M.born (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 ∧
           M.kind (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 = false) ∧
         let evalU := fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else evalHead x
         ∀ b ∈ r.2,
           (∃ w', ∃ aIdx < atoms.length, M.dAtom aIdx w' = true ∧
             (atoms.getD aIdx (0, [])).1 = b.1 ∧ (atoms.getD aIdx (0, [])).2.length = (b.2.map evalU).length ∧
             ∀ j < (b.2.map evalU).length, (atoms.getD aIdx (0, [])).2.getD j 0 = ((b.2.map evalU).getD j (0, [])).1 ∧
               M.birthOf ((b.2.map evalU).getD j (0, [])).1 ((b.2.map evalU).getD j (0, [])).2 w') ∨
           (∃ evS < k, ∃ evU', M.born evS evU' ∧ M.kind evS evU' = true ∧
             ¬ Relation.ReflTransGen Erel (f.1, evU) (evS, evU') ∧
             ∃ w', M.birthOf evS evU' w' ∧ ∃ fIdx' < firings.length, M.fire fIdx' w' = true ∧
               (firings.getD fIdx' (0, 0, [])).1 = evS ∧
               ∃ b' ∈ (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], [])).2,
                 b'.1 = b.1 ∧ b'.2.length = (b.2.map evalU).length ∧
                 ∀ j < (b.2.map evalU).length,
                   (firings.getD fIdx' (0, 0, [])).2.2.getD (idxOfNat (rHeadVars (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], []))) (b'.2.getD j 0)) 0 =
                     ((b.2.map evalU).getD j (0, [])).1 ∧
                   M.birthOf ((b.2.map evalU).getD j (0, [])).1 ((b.2.map evalU).getD j (0, [])).2 w')) ∧
       (∀ x ∈ evars, ¬ ((∃ w', M.birthOf (evalHead x).1 (evalHead x).2 w' ∧ ∃ aIdx < atoms.length,
           M.dAtom aIdx w' = true ∧ (evalHead x).1 ∈ (atoms.getD aIdx (0, [])).2) ∨
         (∃ evS < k, ∃ evU', M.born evS evU' ∧ M.kind evS evU' = true ∧
           ¬ Relation.ReflTransGen Erel (f.1, evU) (evS, evU') ∧
           ∃ w', M.birthOf evS evU' w' ∧ M.birthOf (evalHead x).1 (evalHead x).2 w' ∧
           ∃ fIdx' < firings.length, M.fire fIdx' w' = true ∧ (firings.getD fIdx' (0, 0, [])).1 = evS ∧
             (evalHead x).1 ∈ (firings.getD fIdx' (0, 0, [])).2.2)))) := by
    intro hUs hhUs τh hBirths
    have hml : (hUs.map singSet).length = nh := by simp [hhUs]
    have hsmh : slotModelAt k raw (2 + nh) τh = M := by
      simpa [τh, hml, hsm2] using slotModelAt_pushSets k raw 2 (hUs.map singSet) τ2
    have hw_h : IsSing τh (nh + 1) w := by
      simpa [τh, hml, Nat.add_comm] using isSing_pushSets_shift hw2 (hUs.map singSet)
    have hev_h : IsSing τh nh evU := by
      simpa [τh, hml] using isSing_pushSets_shift hev2 (hUs.map singSet)
    have hh_sing : ∀ j < nh, IsSing τh (nh - 1 - j) (hUs.getD j []) := fun j hj =>
      hhUs ▸ isSing_pushSets_map (hhUs.symm ▸ hj)
    have ha_hb : HasArity (fAndList (ar + 2 + nh) ((List.range nh).map fun j =>
        fBirthOf k (ar + 2 + nh) (2 + nh) (f.2.2.getD j 0) (nh - 1 - j) (nh + 1))) (ar + 2 + nh) :=
      ha_fAndList (by intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨_, _, rfl⟩ := hp; exact ha_fBirthOf _ _ _ _ _ _)
    have ha_b : HasArity (fOrList (ar + 2 + nh) ((allTuples k nb).map fun bSlots =>
        fExSingN (ar + 2 + nh) nb (fAnd
          (fAndList (ar + 2 + nh + nb) ((List.range nb).map fun j =>
            fAnd (fBorn k (ar + 2 + nh + nb) (2 + nh + nb) (bSlots.getD j 0) (nb - 1 - j))
              (fNeg (fSub (ar + 2 + nh + nb) (nb - 1 - j) (2 + nh + nb + idxKind k (bSlots.getD j 0))))))
          (fAndList (ar + 2 + nh + nb) (r.1.map fun a =>
            fInInst k nA (ar + 2 + nh + nb) (2 + nh + nb) 1 f.1 (nh + nb) atoms raw.2 firings a.1
              (a.2.map fun x =>
                if memNat bov x then (bSlots.getD (idxOfNat bov x) 0, nb - 1 - idxOfNat bov x)
                else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + nb))))))) (ar + 2 + nh) :=
      ha_fOrList (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
                     exact ha_fExSingN (ha_fAnd
                       (ha_fAndList (by intro q hq; simp only [List.mem_map, List.mem_range] at hq; obtain ⟨_, _, rfl⟩ := hq
                                        exact ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fNeg (ha_fSub _ _ _))))
                       (ha_fAndList (by intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; exact ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))))
    have ha_u : HasArity (fNeg (fOrList (ar + 2 + nh) ((allTuples k ne).map fun eSlots =>
        fExSingN (ar + 2 + nh) ne (fAnd
          (fAndList (ar + 2 + nh + ne) ((List.range ne).map fun j =>
            fAnd (fBorn k (ar + 2 + nh + ne) (2 + nh + ne) (eSlots.getD j 0) (ne - 1 - j))
              (fNeg (fSub (ar + 2 + nh + ne) (ne - 1 - j) (2 + nh + ne + idxKind k (eSlots.getD j 0))))))
          (fAndList (ar + 2 + nh + ne) (r.2.map fun b =>
            fInInst k nA (ar + 2 + nh + ne) (2 + nh + ne) 2 f.1 (nh + ne) atoms raw.2 firings b.1
              (b.2.map fun x =>
                if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
                else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + ne)))))))) (ar + 2 + nh) :=
      ha_fNeg (ha_fOrList (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
                              exact ha_fExSingN (ha_fAnd
                                (ha_fAndList (by intro q hq; simp only [List.mem_map, List.mem_range] at hq; obtain ⟨_, _, rfl⟩ := hq
                                                 exact ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fNeg (ha_fSub _ _ _))))
                                (ha_fAndList (by intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; exact ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _)))))
    have ha_f : HasArity (fAndList (ar + 2 + nh) (evars.map fun x =>
        fNeg (fOccInU k nA (ar + 2 + nh) (2 + nh) f.1 nh atoms firings
          (f.2.2.getD (idxOfNat hv x) 0) (nh - 1 - idxOfNat hv x)))) (ar + 2 + nh) :=
      ha_fAndList (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; exact ha_fNeg (ha_fOccInU _ _ _ _ _ _ _ _ _ _))
    rw [sem_fAnd ha_hb (ha_fAnd ha_b (ha_fAnd ha_u ha_f)),
      sem_fAnd ha_b (ha_fAnd ha_u ha_f), sem_fAnd ha_u ha_f]
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
    · -- hBirths match f.2.2 and birthOf at w
      rw [sem_fAndList (by intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨_, _, rfl⟩ := hp; exact ha_fBirthOf _ _ _ _ _ _)]
      simp only [forall_mem_map_iff, List.mem_range]
      refine forall_congr' fun j => imp_congr_right fun hj => ?_
      rw [sem_fBirthOf k (ar + 2 + nh) (2 + nh) (f.2.2.getD j 0) (nh - 1 - j) (nh + 1) raw τh (hUs.getD j []) w (hh_sing j hj) hw_h,
        hsmh, getD_zip_eq (hf2_len.symm ▸ hj) (hhUs.symm ▸ hj)]
      simp
    · -- Body matched in L
      rw [sem_fOrList (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
                          exact ha_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))),
        exists_mem_map_iff]
      let PbF : List (ℕ × List Bool) → Prop := fun bOnly =>
        (∀ j < bOnly.length, M.born (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 ∧
          M.kind (bOnly.getD j (0, [])).1 (bOnly.getD j (0, [])).2 = false) ∧
        ∀ a ∈ r.1,
          (∃ w', ∃ aIdx < atoms.length, M.dAtom aIdx w' = true ∧
            (atoms.getD aIdx (0, [])).1 = a.1 ∧ (atoms.getD aIdx (0, [])).2.length = (a.2.map fun x => if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).length ∧
            ∀ j < (a.2.map fun x => if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).length,
              (atoms.getD aIdx (0, [])).2.getD j 0 = ((a.2.map fun x => if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).1 ∧
              M.birthOf ((a.2.map fun x => if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).1
                ((a.2.map fun x => if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).2 w') ∨
          (∃ evS < k, ∃ evU', M.born evS evU' ∧ M.kind evS evU' = true ∧
            Relation.TransGen Erel (evS, evU') (f.1, evU) ∧
            ∃ w', M.birthOf evS evU' w' ∧ ∃ fIdx' < firings.length, M.fire fIdx' w' = true ∧
              (firings.getD fIdx' (0, 0, [])).1 = evS ∧
              ∃ b ∈ (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], [])).2,
                b.1 = a.1 ∧ b.2.length = (a.2.map fun x => if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).length ∧
                ∀ j < (a.2.map fun x => if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).length,
                  (firings.getD fIdx' (0, 0, [])).2.2.getD (idxOfNat (rHeadVars (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], []))) (b.2.getD j 0)) 0 =
                    ((a.2.map fun x => if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).1 ∧
                  M.birthOf ((a.2.map fun x => if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).1
                    ((a.2.map fun x => if memNat bov x then bOnly.getD (idxOfNat bov x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).2 w')
      refine (exists_congr fun bSlots => and_congr_right fun hbS => ?_).trans ((exists_list_pair_iff PbF).trans ?_)
      · obtain ⟨hbs_len, _⟩ := (mem_allTuples k nb bSlots).mp hbS
        rw [sem_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))]
        refine exists_congr fun bUs => and_congr_right fun hbU => ?_
        dsimp only [PbF]
        have hok := sem_valList_ok k (ar + 2 + nh) (2 + nh) nb raw bSlots bUs τh hbs_len hbU
        rw [sem_fAnd hok.1 (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _), hok.2, hsmh,
          sem_fAndList (by intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; exact ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _),
          forall_mem_map_iff]
        refine and_congr_right fun _ => forall_congr' fun a => imp_congr_right fun ha_m => ?_
        let τb := pushSets (bUs.map singSet) τh
        have hmlb : (bUs.map singSet).length = nb := by simp [hbU]
        have hsmb : slotModelAt k raw (2 + nh + nb) τb = M := by
          simpa [τb, hmlb, hsmh] using slotModelAt_pushSets k raw (2 + nh) (bUs.map singSet) τh
        have hev_b : IsSing τb (nh + nb) evU := hmlb ▸ isSing_pushSets_shift hev_h (bUs.map singSet)
        have hmatch : ∀ j < (a.2.map fun x => if memNat bov x then (bSlots.getD (idxOfNat bov x) 0, nb - 1 - idxOfNat bov x)
            else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + nb)).length,
            (((a.2.map fun x => if memNat bov x then (bSlots.getD (idxOfNat bov x) 0, nb - 1 - idxOfNat bov x)
              else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + nb)).getD j (0, 0)).1 =
             ((a.2.map fun x => if memNat bov x then (bSlots.zip bUs).getD (idxOfNat bov x) (0, [])
              else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).1) ∧
            IsSing τb ((a.2.map fun x => if memNat bov x then (bSlots.getD (idxOfNat bov x) 0, nb - 1 - idxOfNat bov x)
              else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + nb)).getD j (0, 0)).2
              ((a.2.map fun x => if memNat bov x then (bSlots.zip bUs).getD (idxOfNat bov x) (0, [])
              else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).2 := by
          intro j hj
          have hja : j < a.2.length := by simpa using hj
          rw [getD_map _ a.2 j 0 (0, 0) hja, getD_map _ a.2 j 0 (0, []) hja]
          set x := a.2.getD j 0
          have hxm_a : x ∈ a.2 := getD_mem_of_lt a.2 hja 0
          by_cases hbx : memNat bov x = true
          · simp only [hbx, ite_true]
            have hix := idxOfNat_lt ((memNat_eq_true bov x).mp hbx)
            rw [getD_zip_eq (hbs_len.symm ▸ hix) (hbU.symm ▸ hix)]
            exact ⟨rfl, hbU ▸ isSing_pushSets_map (hbU.symm ▸ hix)⟩
          · simp only [hbx, Bool.false_eq_true, ite_false]
            have hxbv : x ∈ rBodyVars r := (mem_atomListVars r.1 x).mpr ⟨a, ha_m, hxm_a⟩
            have hxhv : x ∈ hv := by
              by_contra hnh
              exact hbx ((memNat_eq_true bov x).mpr (List.mem_filter.mpr ⟨hxbv, by simp [memNat_eq_false]; exact hnh⟩))
            have hix := idxOfNat_lt hxhv
            rw [getD_zip_eq (hf2_len.symm ▸ hix) (hhUs.symm ▸ hix)]
            exact ⟨rfl, hmlb ▸ isSing_pushSets_shift (hh_sing _ hix) (bUs.map singSet)⟩
        simpa [hsmb, nAtoms] using sem_fInInst k (ar + 2 + nh + nb) (2 + nh + nb) 1 f.1 (nh + nb) raw a.1 evU _ _ τb
          (Or.inr ⟨hf1_lt, hev_b⟩) (by simp) hmatch
      · refine exists_congr fun bOnly => and_congr_right fun _ => ?_
        constructor
        · rintro ⟨hlt, hbk, hat⟩; exact ⟨fun j hj => ⟨hlt j hj, (hbk j hj).1, (hbk j hj).2⟩, hat⟩
        · rintro ⟨h1, hat⟩; exact ⟨fun j hj => (h1 j hj).1, fun j hj => ⟨(h1 j hj).2.1, (h1 j hj).2.2⟩, hat⟩
    · -- Head NOT satisfied in U
      rw [sem_fNeg (ha_fOrList_map fun _ _ => ha_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _)))]
      refine not_congr ?_
      rw [sem_fOrList (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
                          exact ha_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))),
        exists_mem_map_iff]
      let PeF : List (ℕ × List Bool) → Prop := fun exVals =>
        (∀ j < exVals.length, M.born (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 ∧
          M.kind (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 = false) ∧
        ∀ b ∈ r.2,
          (∃ w', ∃ aIdx < atoms.length, M.dAtom aIdx w' = true ∧
            (atoms.getD aIdx (0, [])).1 = b.1 ∧ (atoms.getD aIdx (0, [])).2.length = (b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).length ∧
            ∀ j < (b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).length,
              (atoms.getD aIdx (0, [])).2.getD j 0 = ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).1 ∧
              M.birthOf ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).1
                ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).2 w') ∨
          (∃ evS < k, ∃ evU', M.born evS evU' ∧ M.kind evS evU' = true ∧
            ¬ Relation.ReflTransGen Erel (f.1, evU) (evS, evU') ∧
            ∃ w', M.birthOf evS evU' w' ∧ ∃ fIdx' < firings.length, M.fire fIdx' w' = true ∧
              (firings.getD fIdx' (0, 0, [])).1 = evS ∧
              ∃ b' ∈ (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], [])).2,
                b'.1 = b.1 ∧ b'.2.length = (b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).length ∧
                ∀ j < (b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).length,
                  (firings.getD fIdx' (0, 0, [])).2.2.getD (idxOfNat (rHeadVars (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], []))) (b'.2.getD j 0)) 0 =
                    ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).1 ∧
                  M.birthOf ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).1
                    ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).2 w')
      refine (exists_congr fun eSlots => and_congr_right fun heS => ?_).trans ((exists_list_pair_iff PeF).trans ?_)
      · obtain ⟨hes_len, _⟩ := (mem_allTuples k ne eSlots).mp heS
        rw [sem_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))]
        refine exists_congr fun eUs => and_congr_right fun heU => ?_
        dsimp only [PeF]
        have hok := sem_valList_ok k (ar + 2 + nh) (2 + nh) ne raw eSlots eUs τh hes_len heU
        rw [sem_fAnd hok.1 (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _), hok.2, hsmh,
          sem_fAndList (by intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; exact ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _),
          forall_mem_map_iff]
        refine and_congr_right fun _ => forall_congr' fun b => imp_congr_right fun hb_m => ?_
        let τe := pushSets (eUs.map singSet) τh
        have hmle : (eUs.map singSet).length = ne := by simp [heU]
        have hsme : slotModelAt k raw (2 + nh + ne) τe = M := by
          simpa [τe, hmle, hsmh] using slotModelAt_pushSets k raw (2 + nh) (eUs.map singSet) τh
        have hev_e : IsSing τe (nh + ne) evU := hmle ▸ isSing_pushSets_shift hev_h (eUs.map singSet)
        have hmatch : ∀ j < (b.2.map fun x => if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
            else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + ne)).length,
            (((b.2.map fun x => if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
              else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + ne)).getD j (0, 0)).1 =
             ((b.2.map fun x => if memNat evars x then (eSlots.zip eUs).getD (idxOfNat evars x) (0, [])
              else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).1) ∧
            IsSing τe ((b.2.map fun x => if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
              else (f.2.2.getD (idxOfNat hv x) 0, nh - 1 - idxOfNat hv x + ne)).getD j (0, 0)).2
              ((b.2.map fun x => if memNat evars x then (eSlots.zip eUs).getD (idxOfNat evars x) (0, [])
              else hBirths.getD (idxOfNat hv x) (0, [])).getD j (0, [])).2 := by
          intro j hj
          have hjb : j < b.2.length := by simpa using hj
          rw [getD_map _ b.2 j 0 (0, 0) hjb, getD_map _ b.2 j 0 (0, []) hjb]
          set x := b.2.getD j 0
          have hxm_b : x ∈ b.2 := getD_mem_of_lt b.2 hjb 0
          by_cases hex : memNat evars x = true
          · simp only [hex, ite_true]
            have hix := idxOfNat_lt ((memNat_eq_true evars x).mp hex)
            rw [getD_zip_eq (hes_len.symm ▸ hix) (heU.symm ▸ hix)]
            exact ⟨rfl, heU ▸ isSing_pushSets_map (heU.symm ▸ hix)⟩
          · simp only [hex, Bool.false_eq_true, ite_false]
            have hxhv : x ∈ hv := (mem_atomListVars r.2 x).mpr ⟨b, hb_m, hxm_b⟩
            have hix := idxOfNat_lt hxhv
            rw [getD_zip_eq (hf2_len.symm ▸ hix) (hhUs.symm ▸ hix)]
            exact ⟨rfl, hmle ▸ isSing_pushSets_shift (hh_sing _ hix) (eUs.map singSet)⟩
        simpa [hsme, nAtoms] using sem_fInInst k (ar + 2 + nh + ne) (2 + nh + ne) 2 f.1 (nh + ne) raw b.1 evU _ _ τe
          (Or.inr ⟨hf1_lt, hev_e⟩) (by simp) hmatch
      · refine exists_congr fun exVals => and_congr_right fun _ => ?_
        constructor
        · rintro ⟨hlt, hbk, hat⟩; exact ⟨fun j hj => ⟨hlt j hj, (hbk j hj).1, (hbk j hj).2⟩, hat⟩
        · rintro ⟨h1, hat⟩; exact ⟨fun j hj => (h1 j hj).1, fun j hj => ⟨(h1 j hj).2.1, (h1 j hj).2.2⟩, hat⟩
    · -- Fresh existential vars do not occur in U
      rw [sem_fAndList (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; exact ha_fNeg (ha_fOccInU _ _ _ _ _ _ _ _ _ _))]
      simp only [forall_mem_map_iff]
      refine forall_congr' fun x => imp_congr_right fun hx => ?_
      have hxhv : x ∈ hv := (List.mem_filter.mp hx).1
      have hix := idxOfNat_lt hxhv
      have hocc := sem_fOccInU k (ar + 2 + nh) (2 + nh) f.1 nh raw (f.2.2.getD (idxOfNat hv x) 0) (nh - 1 - idxOfNat hv x)
          evU (hUs.getD (idxOfNat hv x) []) τh hf1_lt hev_h (hh_sing _ hix)
      dsimp only at hocc
      rw [sem_fNeg (ha_fOccInU _ _ _ _ _ _ _ _ _ _)]
      refine not_congr ?_
      have hocc' : semOf (fOccInU k nA (ar + 2 + nh) (2 + nh) f.1 nh atoms firings
          (f.2.2.getD (idxOfNat hv x) 0) (nh - 1 - idxOfNat hv x)) τh ↔ _ := hocc
      rw [hocc', hsmh, getD_zip_eq (hf2_len.symm ▸ hix) (hhUs.symm ▸ hix)]
  constructor
  · rintro ⟨hUs, hhUs, hsem⟩
    exact ⟨f.2.2.zip hUs, by rw [List.length_zip, hf2_len, hhUs, min_self], (hbody_eq hUs hhUs).mp hsem⟩
  · rintro ⟨hBirths, hblen, hrest⟩
    have hblen' : hBirths.length = nh := hblen
    have hzip : f.2.2.zip (hBirths.map Prod.snd) = hBirths :=
      list_eq_zip_snd (hblen'.trans hf2_len.symm) (fun j hj => (hrest.1 j (by change j < nh; rw [← hf2_len]; exact hj)).1)
    refine ⟨hBirths.map Prod.snd, by simp [hblen'], (hbody_eq (hBirths.map Prod.snd) (by simp [hblen'])).mpr ?_⟩
    rwa [hzip]

set_option maxHeartbeats 1600000 in
lemma ha_sem_fValidModel (k : ℕ) (raw : RawRuleSet) :
    HasArity (fValidModel k raw) (baseArity k raw) ∧
    ∀ τ, semOf (fValidModel k raw) τ ↔
      let M := slotModelAt k raw 0 τ
      let atoms := allRawAtoms k raw.1
      let firings := allRawFirings k raw.2
      let inD := fun (rel : ℕ) (vals : List (ℕ × List Bool)) =>
        ∃ w, ∃ aIdx < atoms.length, M.dAtom aIdx w = true ∧
          (atoms.getD aIdx (0, [])).1 = rel ∧ (atoms.getD aIdx (0, [])).2.length = vals.length ∧
          ∀ j < vals.length, (atoms.getD aIdx (0, [])).2.getD j 0 = (vals.getD j (0, [])).1 ∧
            M.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w
      let inF := fun (ev : ℕ × List Bool) (rel : ℕ) (vals : List (ℕ × List Bool)) =>
        ∃ w, M.birthOf ev.1 ev.2 w ∧ ∃ fIdx < firings.length,
          M.fire fIdx w = true ∧ (firings.getD fIdx (0, 0, [])).1 = ev.1 ∧
          let f := firings.getD fIdx (0, 0, [])
          let r := raw.2.getD f.2.1 ([], [])
          let hv := rHeadVars r
          ∃ b ∈ r.2, b.1 = rel ∧ b.2.length = vals.length ∧
            ∀ j < vals.length, f.2.2.getD (idxOfNat hv (b.2.getD j 0)) 0 = (vals.getD j (0, [])).1 ∧
              M.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w
      let inInst := fun (rel : ℕ) (vals : List (ℕ × List Bool)) =>
        inD rel vals ∨ ∃ evS < k, ∃ evU, M.born evS evU ∧ M.kind evS evU = true ∧ True ∧ inF (evS, evU) rel vals
      ∀ rIdx < raw.2.length,
        let r := raw.2.getD rIdx ([], [])
        ∀ bVals : List (ℕ × List Bool), bVals.length = (rBodyVars r).length →
          (∀ j < bVals.length, (bVals.getD j (0, [])).1 < k ∧
            M.born (bVals.getD j (0, [])).1 (bVals.getD j (0, [])).2 ∧
            M.kind (bVals.getD j (0, [])).1 (bVals.getD j (0, [])).2 = false) →
          let evalB := fun x => bVals.getD (idxOfNat (rBodyVars r) x) (0, [])
          (∀ a ∈ r.1, inInst a.1 (a.2.map evalB)) →
          ∃ exVals : List (ℕ × List Bool), exVals.length = (rExistVars r).length ∧
            (∀ j < exVals.length, (exVals.getD j (0, [])).1 < k ∧
              M.born (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 ∧
              M.kind (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 = false) ∧
            let evalH := fun x =>
              if memNat (rExistVars r) x then exVals.getD (idxOfNat (rExistVars r) x) (0, [])
              else evalB x
            ∀ b ∈ r.2, inInst b.1 (b.2.map evalH) := by
  let atoms := allRawAtoms k raw.1
  let firings := allRawFirings k raw.2
  let nA := atoms.length
  let ar := baseArity k raw
  have ha_one : ∀ rIdx,
      let r := raw.2.getD rIdx ([], [])
      let bv := rBodyVars r
      let evars := rExistVars r
      let nb := bv.length
      let ne := evars.length
      HasArity (fAndList ar ((allTuples k nb).map fun bSlots =>
        fAllSingN ar nb (fImp
          (fAnd
            (fAndList (ar + nb) ((List.range nb).map fun j =>
              fAnd (fBorn k (ar + nb) nb (bSlots.getD j 0) (nb - 1 - j))
                (fNeg (fSub (ar + nb) (nb - 1 - j) (nb + idxKind k (bSlots.getD j 0))))))
            (fAndList (ar + nb) (r.1.map fun a =>
              fInInst k nA (ar + nb) nb 0 0 0 atoms raw.2 firings a.1
                (a.2.map fun x => (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x)))))
          (fOrList (ar + nb) ((allTuples k ne).map fun eSlots =>
            fExSingN (ar + nb) ne (fAnd
              (fAndList (ar + nb + ne) ((List.range ne).map fun j =>
                fAnd (fBorn k (ar + nb + ne) (nb + ne) (eSlots.getD j 0) (ne - 1 - j))
                  (fNeg (fSub (ar + nb + ne) (ne - 1 - j) (nb + ne + idxKind k (eSlots.getD j 0))))))
              (fAndList (ar + nb + ne) (r.2.map fun b =>
                fInInst k nA (ar + nb + ne) (nb + ne) 0 0 0 atoms raw.2 firings b.1
                  (b.2.map fun x =>
                    if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
                    else (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x + ne)))))))))) ar := by
    intro rIdx
    refine ha_fAndList (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
                           exact ha_fAllSingN (ha_fImp
                             (ha_fAnd
                               (ha_fAndList (by intro q hq; simp only [List.mem_map, List.mem_range] at hq; obtain ⟨_, _, rfl⟩ := hq
                                                exact ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fNeg (ha_fSub _ _ _))))
                               (ha_fAndList (by intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; exact ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _)))
                             (ha_fOrList (by intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
                                             exact ha_fExSingN (ha_fAnd
                                               (ha_fAndList (by intro z hz; simp only [List.mem_map, List.mem_range] at hz; obtain ⟨_, _, rfl⟩ := hz
                                                                exact ha_fAnd (ha_fBorn _ _ _ _ _) (ha_fNeg (ha_fSub _ _ _))))
                                               (ha_fAndList (by intro z hz; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; exact ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _)))))))
  have ha_all : HasArity (fValidModel k raw) ar := by
    unfold fValidModel
    exact ha_fAndList (by intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨rIdx, _, rfl⟩ := hp; exact ha_one rIdx)
  refine ⟨ha_all, fun τ => ?_⟩
  let M := slotModelAt k raw 0 τ
  unfold fValidModel
  rw [sem_fAndList (by intro p hp; simp only [List.mem_map, List.mem_range] at hp; obtain ⟨rIdx, _, rfl⟩ := hp; exact ha_one rIdx)]
  simp only [forall_mem_map_iff, List.mem_range]
  refine forall_congr' fun rIdx => imp_congr_right fun hrIdx => ?_
  let r := raw.2.getD rIdx ([], [])
  let bv := rBodyVars r
  let evars := rExistVars r
  let nb := bv.length
  let ne := evars.length
  rw [sem_fAndList (by intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
                       exact ha_fAllSingN (ha_fImp
                         (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))
                         (ha_fOrList_map fun _ _ => ha_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _)))))]
  simp only [forall_mem_map_iff]
  let Pb : List (ℕ × List Bool) → Prop := fun bVals =>
    ((∀ j < bVals.length, M.born (bVals.getD j (0, [])).1 (bVals.getD j (0, [])).2 ∧
        M.kind (bVals.getD j (0, [])).1 (bVals.getD j (0, [])).2 = false) →
      let evalB := fun x => bVals.getD (idxOfNat bv x) (0, [])
      (∀ a ∈ r.1,
        (∃ w', ∃ aIdx < atoms.length, M.dAtom aIdx w' = true ∧
          (atoms.getD aIdx (0, [])).1 = a.1 ∧ (atoms.getD aIdx (0, [])).2.length = (a.2.map evalB).length ∧
          ∀ j < (a.2.map evalB).length, (atoms.getD aIdx (0, [])).2.getD j 0 = ((a.2.map evalB).getD j (0, [])).1 ∧
            M.birthOf ((a.2.map evalB).getD j (0, [])).1 ((a.2.map evalB).getD j (0, [])).2 w') ∨
        (∃ evS < k, ∃ evU', M.born evS evU' ∧ M.kind evS evU' = true ∧ True ∧
          ∃ w', M.birthOf evS evU' w' ∧ ∃ fIdx' < firings.length, M.fire fIdx' w' = true ∧
            (firings.getD fIdx' (0, 0, [])).1 = evS ∧
            ∃ b' ∈ (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], [])).2,
              b'.1 = a.1 ∧ b'.2.length = (a.2.map evalB).length ∧
              ∀ j < (a.2.map evalB).length,
                (firings.getD fIdx' (0, 0, [])).2.2.getD (idxOfNat (rHeadVars (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], []))) (b'.2.getD j 0)) 0 =
                  ((a.2.map evalB).getD j (0, [])).1 ∧
                M.birthOf ((a.2.map evalB).getD j (0, [])).1 ((a.2.map evalB).getD j (0, [])).2 w')) →
      ∃ exVals : List (ℕ × List Bool), exVals.length = ne ∧
        (∀ j < exVals.length, (exVals.getD j (0, [])).1 < k ∧
          M.born (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 ∧
          M.kind (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 = false) ∧
        let evalH := fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else evalB x
        ∀ b ∈ r.2,
          (∃ w', ∃ aIdx < atoms.length, M.dAtom aIdx w' = true ∧
            (atoms.getD aIdx (0, [])).1 = b.1 ∧ (atoms.getD aIdx (0, [])).2.length = (b.2.map evalH).length ∧
            ∀ j < (b.2.map evalH).length, (atoms.getD aIdx (0, [])).2.getD j 0 = ((b.2.map evalH).getD j (0, [])).1 ∧
              M.birthOf ((b.2.map evalH).getD j (0, [])).1 ((b.2.map evalH).getD j (0, [])).2 w') ∨
          (∃ evS < k, ∃ evU', M.born evS evU' ∧ M.kind evS evU' = true ∧ True ∧
            ∃ w', M.birthOf evS evU' w' ∧ ∃ fIdx' < firings.length, M.fire fIdx' w' = true ∧
              (firings.getD fIdx' (0, 0, [])).1 = evS ∧
              ∃ b' ∈ (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], [])).2,
                b'.1 = b.1 ∧ b'.2.length = (b.2.map evalH).length ∧
                ∀ j < (b.2.map evalH).length,
                  (firings.getD fIdx' (0, 0, [])).2.2.getD (idxOfNat (rHeadVars (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], []))) (b'.2.getD j 0)) 0 =
                    ((b.2.map evalH).getD j (0, [])).1 ∧
                  M.birthOf ((b.2.map evalH).getD j (0, [])).1 ((b.2.map evalH).getD j (0, [])).2 w'))
  have hinner : ∀ bSlots ∈ allTuples k nb, ∀ bUs : List (List Bool), bUs.length = nb →
      (semOf (fImp
        (fAnd
          (fAndList (ar + nb) ((List.range nb).map fun j =>
            fAnd (fBorn k (ar + nb) nb (bSlots.getD j 0) (nb - 1 - j))
              (fNeg (fSub (ar + nb) (nb - 1 - j) (nb + idxKind k (bSlots.getD j 0))))))
          (fAndList (ar + nb) (r.1.map fun a =>
            fInInst k nA (ar + nb) nb 0 0 0 atoms raw.2 firings a.1
              (a.2.map fun x => (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x)))))
        (fOrList (ar + nb) ((allTuples k ne).map fun eSlots =>
          fExSingN (ar + nb) ne (fAnd
            (fAndList (ar + nb + ne) ((List.range ne).map fun j =>
              fAnd (fBorn k (ar + nb + ne) (nb + ne) (eSlots.getD j 0) (ne - 1 - j))
                (fNeg (fSub (ar + nb + ne) (ne - 1 - j) (nb + ne + idxKind k (eSlots.getD j 0))))))
            (fAndList (ar + nb + ne) (r.2.map fun b =>
              fInInst k nA (ar + nb + ne) (nb + ne) 0 0 0 atoms raw.2 firings b.1
                (b.2.map fun x =>
                  if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
                  else (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x + ne))))))))
        (pushSets (bUs.map singSet) τ) ↔ Pb (bSlots.zip bUs)) := by
    intro bSlots hbS bUs hbU
    dsimp only [Pb]
    obtain ⟨hbs_len, _⟩ := (mem_allTuples k nb bSlots).mp hbS
    let τb := pushSets (bUs.map singSet) τ
    have hmlb : (bUs.map singSet).length = nb := by simp [hbU]
    have hsmb : slotModelAt k raw nb τb = M := by
      simpa [τb, hmlb, M] using slotModelAt_pushSets k raw 0 (bUs.map singSet) τ
    have hokB := sem_valList_ok k ar 0 nb raw bSlots bUs τ hbs_len hbU
    simp only [Nat.zero_add] at hokB
    rw [sem_fImp
        (ha_fAnd hokB.1 (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))
        (ha_fOrList_map fun _ _ => ha_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))),
      sem_fAnd hokB.1 (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _), hokB.2, and_imp]
    refine imp_congr_right fun _ => imp_congr ?_ ?_
    · rw [sem_fAndList (by intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq; exact ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _)]
      simp only [forall_mem_map_iff]
      refine forall_congr' fun a => imp_congr_right fun ha_m => ?_
      have hmatch : ∀ j < (a.2.map fun x => (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x)).length,
          ((a.2.map fun x => (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x)).getD j (0, 0)).1 =
            ((a.2.map fun x => (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).getD j (0, [])).1 ∧
          IsSing τb ((a.2.map fun x => (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x)).getD j (0, 0)).2
            ((a.2.map fun x => (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).getD j (0, [])).2 := by
        intro j hj
        have hja : j < a.2.length := by simpa using hj
        rw [getD_map _ a.2 j 0 (0, 0) hja, getD_map _ a.2 j 0 (0, []) hja]
        have hxbv : a.2.getD j 0 ∈ bv := (mem_atomListVars r.1 _).mpr ⟨a, ha_m, getD_mem_of_lt a.2 hja 0⟩
        have hix := idxOfNat_lt hxbv
        rw [getD_zip_eq (hbs_len.symm ▸ hix) (hbU.symm ▸ hix)]
        exact ⟨rfl, hbU ▸ isSing_pushSets_map (hbU.symm ▸ hix)⟩
      simpa [hsmb, nAtoms] using sem_fInInst k (ar + nb) nb 0 0 0 raw a.1 [] _ _ τb (Or.inl rfl) (by simp) hmatch
    · rw [sem_fOrList (by intro q hq; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
                          exact ha_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))),
        exists_mem_map_iff]
      let PeM : List (ℕ × List Bool) → Prop := fun exVals =>
        (∀ j < exVals.length, M.born (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 ∧
          M.kind (exVals.getD j (0, [])).1 (exVals.getD j (0, [])).2 = false) ∧
        ∀ b ∈ r.2,
          (∃ w', ∃ aIdx < atoms.length, M.dAtom aIdx w' = true ∧
            (atoms.getD aIdx (0, [])).1 = b.1 ∧ (atoms.getD aIdx (0, [])).2.length = (b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).length ∧
            ∀ j < (b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).length,
              (atoms.getD aIdx (0, [])).2.getD j 0 = ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).getD j (0, [])).1 ∧
              M.birthOf ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).getD j (0, [])).1
                ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).getD j (0, [])).2 w') ∨
          (∃ evS < k, ∃ evU', M.born evS evU' ∧ M.kind evS evU' = true ∧ True ∧
            ∃ w', M.birthOf evS evU' w' ∧ ∃ fIdx' < firings.length, M.fire fIdx' w' = true ∧
              (firings.getD fIdx' (0, 0, [])).1 = evS ∧
              ∃ b' ∈ (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], [])).2,
                b'.1 = b.1 ∧ b'.2.length = (b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).length ∧
                ∀ j < (b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).length,
                  (firings.getD fIdx' (0, 0, [])).2.2.getD (idxOfNat (rHeadVars (raw.2.getD (firings.getD fIdx' (0, 0, [])).2.1 ([], []))) (b'.2.getD j 0)) 0 =
                    ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).getD j (0, [])).1 ∧
                  M.birthOf ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).getD j (0, [])).1
                    ((b.2.map fun x => if memNat evars x then exVals.getD (idxOfNat evars x) (0, []) else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).getD j (0, [])).2 w')
      refine (exists_congr fun eSlots => and_congr_right fun heS => ?_).trans ((exists_list_pair_iff PeM).trans ?_)
      · obtain ⟨hes_len, _⟩ := (mem_allTuples k ne eSlots).mp heS
        rw [sem_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))]
        refine exists_congr fun eUs => and_congr_right fun heU => ?_
        dsimp only [PeM]
        have hokE := sem_valList_ok k (ar + nb) nb ne raw eSlots eUs τb hes_len heU
        rw [sem_fAnd hokE.1 (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _), hokE.2, hsmb,
          sem_fAndList (by intro z hz; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz; exact ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _),
          forall_mem_map_iff]
        refine and_congr_right fun _ => forall_congr' fun b => imp_congr_right fun hb_m => ?_
        let τe := pushSets (eUs.map singSet) τb
        have hmle : (eUs.map singSet).length = ne := by simp [heU]
        have hsme : slotModelAt k raw (nb + ne) τe = M := by
          simpa [τe, hmle, hsmb] using slotModelAt_pushSets k raw nb (eUs.map singSet) τb
        have hmatch : ∀ j < (b.2.map fun x => if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
            else (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x + ne)).length,
            ((b.2.map fun x => if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
              else (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x + ne)).getD j (0, 0)).1 =
              ((b.2.map fun x => if memNat evars x then (eSlots.zip eUs).getD (idxOfNat evars x) (0, [])
                else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).getD j (0, [])).1 ∧
            IsSing τe ((b.2.map fun x => if memNat evars x then (eSlots.getD (idxOfNat evars x) 0, ne - 1 - idxOfNat evars x)
              else (bSlots.getD (idxOfNat bv x) 0, nb - 1 - idxOfNat bv x + ne)).getD j (0, 0)).2
              ((b.2.map fun x => if memNat evars x then (eSlots.zip eUs).getD (idxOfNat evars x) (0, [])
                else (bSlots.zip bUs).getD (idxOfNat bv x) (0, [])).getD j (0, [])).2 := by
          intro j hj
          have hjb : j < b.2.length := by simpa using hj
          rw [getD_map _ b.2 j 0 (0, 0) hjb, getD_map _ b.2 j 0 (0, []) hjb]
          set x := b.2.getD j 0
          have hxm_b : x ∈ b.2 := getD_mem_of_lt b.2 hjb 0
          by_cases hex : memNat evars x = true
          · simp only [hex, ite_true]
            have hix := idxOfNat_lt ((memNat_eq_true evars x).mp hex)
            rw [getD_zip_eq (hes_len.symm ▸ hix) (heU.symm ▸ hix)]
            exact ⟨rfl, heU ▸ isSing_pushSets_map (heU.symm ▸ hix)⟩
          · simp only [hex, Bool.false_eq_true, ite_false]
            have hxhv : x ∈ rHeadVars r := (mem_atomListVars r.2 x).mpr ⟨b, hb_m, hxm_b⟩
            have hxbv : x ∈ bv := by
              by_contra hnb
              exact hex ((memNat_eq_true evars x).mpr (List.mem_filter.mpr ⟨hxhv, by simp [memNat_eq_false]; exact hnb⟩))
            have hix := idxOfNat_lt hxbv
            rw [getD_zip_eq (hbs_len.symm ▸ hix) (hbU.symm ▸ hix)]
            exact ⟨rfl, hmle ▸ isSing_pushSets_shift (hbU ▸ isSing_pushSets_map (hbU.symm ▸ hix)) (eUs.map singSet)⟩
        simpa [hsme, nAtoms] using sem_fInInst k (ar + nb + ne) (nb + ne) 0 0 0 raw b.1 [] _ _ τe
          (Or.inl rfl) (by simp) hmatch
      · refine exists_congr fun exVals => and_congr_right fun _ => ?_
        constructor
        · rintro ⟨hlt, hbk, hat⟩; exact ⟨fun j hj => ⟨hlt j hj, (hbk j hj).1, (hbk j hj).2⟩, hat⟩
        · rintro ⟨h1, hat⟩; exact ⟨fun j hj => (h1 j hj).1, fun j hj => ⟨(h1 j hj).2.1, (h1 j hj).2.2⟩, hat⟩
  refine (forall_congr' fun bSlots => imp_congr_right fun hbS =>
    (sem_fAllSingN (ha_fImp
      (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _))
      (ha_fOrList_map fun _ _ => ha_fExSingN (ha_fAnd (ha_valList_conj _ _ _ _ _) (ha_fAndList_map fun _ _ => ha_fInInst _ _ _ _ _ _ _ _ _ _ _ _)))) τ).trans
    (forall_congr' fun bUs => imp_congr_right fun hbU => hinner bSlots hbS bUs hbU)).trans
    ((forall_list_pair_iff Pb).trans ?_)
  refine forall_congr' fun bVals => imp_congr_right fun _ => ?_
  dsimp only [Pb]
  constructor
  · intro h hok; exact h (fun j hj => (hok j hj).1) (fun j hj => ⟨(hok j hj).2.1, (hok j hj).2.2⟩)
  · intro h hlt hbk; exact h (fun j hj => ⟨hlt j hj, (hbk j hj).1, (hbk j hj).2⟩)

lemma ha_sem_fValidBody (k : ℕ) (raw : RawRuleSet) :
    HasArity (fValidBody k raw) (baseArity k raw) ∧
    ∀ τ, semOf (fValidBody k raw) τ ↔ (slotModelAt k raw 0 τ).Valid := by
  have h1 := ha_sem_fValidStruct k raw
  have h2 := ha_sem_fValidEv k raw
  have h3 := ha_sem_fValidFire k raw
  have h4 := ha_sem_fValidModel k raw
  refine ⟨ha_fAnd h1.1 (ha_fAnd h2.1 (ha_fAnd h3.1 h4.1)), fun τ => ?_⟩
  unfold fValidBody SlotModel.Valid
  rw [sem_fAnd h1.1 (ha_fAnd h2.1 (ha_fAnd h3.1 h4.1)),
    sem_fAnd h2.1 (ha_fAnd h3.1 h4.1), sem_fAnd h3.1 h4.1,
    h1.2 τ, h2.2 τ, h3.2 τ, h4.2 τ]
  tauto

-- Congruence: SlotModel.Valid only inspects valid indices (< k, < nAtoms, < nFirings)
lemma slotModel_valid_congr {k : ℕ} {raw : RawRuleSet} {M₁ M₂ : SlotModel k raw}
    (hpres : ∀ s < k, ∀ w, M₁.pres s w = M₂.pres s w)
    (hkeep : ∀ s < k, ∀ w, M₁.keep s w = M₂.keep s w)
    (hkind : ∀ s < k, ∀ w, M₁.kind s w = M₂.kind s w)
    (hedge : ∀ s₁ < k, ∀ s₂ < k, ∀ w, M₁.edge s₁ s₂ w = M₂.edge s₁ s₂ w)
    (hdAtom : ∀ aIdx < (allRawAtoms k raw.1).length, ∀ w, M₁.dAtom aIdx w = M₂.dAtom aIdx w)
    (hfire : ∀ fIdx < (allRawFirings k raw.2).length, ∀ w, M₁.fire fIdx w = M₂.fire fIdx w) :
    M₁.Valid ↔ M₂.Valid := by
  have hborn : ∀ s < k, ∀ u, M₁.born s u ↔ M₂.born s u := fun s hs u => by
    simp [SlotModel.born, hpres s hs u, hkeep s hs u]
  have hbirth : ∀ s < k, ∀ u w, M₁.birthOf s u w ↔ M₂.birthOf s u w := fun s hs u w => by
    simp only [SlotModel.birthOf, hborn s hs u]
    refine and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun z => imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
    rw [hkeep s hs z]
  have hdir : ∀ p₁ p₂ : ℕ × List Bool, M₁.directE p₁.1 p₁.2 p₂.1 p₂.2 ↔ M₂.directE p₁.1 p₁.2 p₂.1 p₂.2 := fun p₁ p₂ => by
    simp only [SlotModel.directE]
    refine and_congr_right fun h1 => and_congr_right fun h2 => exists_congr fun w => ?_
    rw [hbirth p₁.1 h1 p₁.2 w, hbirth p₂.1 h2 p₂.2 w, hedge p₁.1 h1 p₂.1 h2 w]
  have hEeq : (fun p₁ p₂ : ℕ × List Bool => M₁.directE p₁.1 p₁.2 p₂.1 p₂.2) =
      (fun p₁ p₂ : ℕ × List Bool => M₂.directE p₁.1 p₁.2 p₂.1 p₂.2) :=
    funext fun p₁ => funext fun p₂ => propext (hdir p₁ p₂)
  have hinD : ∀ rel (vals : List (ℕ × List Bool)),
      (∃ w, ∃ aIdx < (allRawAtoms k raw.1).length, M₁.dAtom aIdx w = true ∧
        ((allRawAtoms k raw.1).getD aIdx (0, [])).1 = rel ∧ ((allRawAtoms k raw.1).getD aIdx (0, [])).2.length = vals.length ∧
        ∀ j < vals.length, ((allRawAtoms k raw.1).getD aIdx (0, [])).2.getD j 0 = (vals.getD j (0, [])).1 ∧
          M₁.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) ↔
      (∃ w, ∃ aIdx < (allRawAtoms k raw.1).length, M₂.dAtom aIdx w = true ∧
        ((allRawAtoms k raw.1).getD aIdx (0, [])).1 = rel ∧ ((allRawAtoms k raw.1).getD aIdx (0, [])).2.length = vals.length ∧
        ∀ j < vals.length, ((allRawAtoms k raw.1).getD aIdx (0, [])).2.getD j 0 = (vals.getD j (0, [])).1 ∧
          M₂.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) := by
    intro rel vals
    refine exists_congr fun w => exists_congr fun aIdx => and_congr_right fun haIdx => ?_
    rw [hdAtom aIdx haIdx w]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hlen =>
      forall_congr' fun j => imp_congr_right fun hj => and_congr_right fun hslot => ?_
    have hs_lt : ((allRawAtoms k raw.1).getD aIdx (0, [])).2.getD j 0 < k :=
      ((mem_allRawAtoms k raw.1 _).mp (getD_mem_of_lt _ haIdx (0, []))).2.2 _
        (getD_mem_of_lt _ (hlen.symm ▸ hj) 0)
    rw [← hslot, hbirth _ hs_lt]
  have hinF : ∀ (ev : ℕ × List Bool), ev.1 < k → ∀ rel (vals : List (ℕ × List Bool)),
      (∃ w, M₁.birthOf ev.1 ev.2 w ∧ ∃ fIdx < (allRawFirings k raw.2).length,
        M₁.fire fIdx w = true ∧ ((allRawFirings k raw.2).getD fIdx (0, 0, [])).1 = ev.1 ∧
        let f := (allRawFirings k raw.2).getD fIdx (0, 0, [])
        let r := raw.2.getD f.2.1 ([], [])
        ∃ b ∈ r.2, b.1 = rel ∧ b.2.length = vals.length ∧
          ∀ j < vals.length, f.2.2.getD (idxOfNat (rHeadVars r) (b.2.getD j 0)) 0 = (vals.getD j (0, [])).1 ∧
            M₁.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) ↔
      (∃ w, M₂.birthOf ev.1 ev.2 w ∧ ∃ fIdx < (allRawFirings k raw.2).length,
        M₂.fire fIdx w = true ∧ ((allRawFirings k raw.2).getD fIdx (0, 0, [])).1 = ev.1 ∧
        let f := (allRawFirings k raw.2).getD fIdx (0, 0, [])
        let r := raw.2.getD f.2.1 ([], [])
        ∃ b ∈ r.2, b.1 = rel ∧ b.2.length = vals.length ∧
          ∀ j < vals.length, f.2.2.getD (idxOfNat (rHeadVars r) (b.2.getD j 0)) 0 = (vals.getD j (0, [])).1 ∧
            M₂.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) := by
    intro ev hev rel vals
    refine exists_congr fun w => and_congr (hbirth ev.1 hev ev.2 w) ?_
    refine exists_congr fun fIdx => and_congr_right fun hfIdx => ?_
    rw [hfire fIdx hfIdx w]
    refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun b =>
      and_congr_right fun hb_m => and_congr_right fun _ => and_congr_right fun hblen =>
      forall_congr' fun j => imp_congr_right fun hj => and_congr_right fun hslot => ?_
    have hfsp := (mem_allRawFirings k raw.2 _).mp (getD_mem_of_lt _ hfIdx (0, 0, []))
    have hxm : b.2.getD j 0 ∈ rHeadVars (raw.2.getD ((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.1 ([], [])) :=
      (mem_atomListVars _ _).mpr ⟨b, hb_m, getD_mem_of_lt b.2 (hblen.symm ▸ hj) 0⟩
    have hs_lt : ((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.2.getD (idxOfNat _ (b.2.getD j 0)) 0 < k :=
      hfsp.2.2.2.1 _ (getD_mem_of_lt _ (hfsp.2.2.1.symm ▸ idxOfNat_lt hxm) 0)
    rw [← hslot, hbirth _ hs_lt]
  have hinInst : ∀ (P : (ℕ × List Bool) → Prop) rel (vals : List (ℕ × List Bool)),
      ((∃ w, ∃ aIdx < (allRawAtoms k raw.1).length, M₁.dAtom aIdx w = true ∧
          ((allRawAtoms k raw.1).getD aIdx (0, [])).1 = rel ∧ ((allRawAtoms k raw.1).getD aIdx (0, [])).2.length = vals.length ∧
          ∀ j < vals.length, ((allRawAtoms k raw.1).getD aIdx (0, [])).2.getD j 0 = (vals.getD j (0, [])).1 ∧
            M₁.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) ∨
        ∃ evS < k, ∃ evU, M₁.born evS evU ∧ M₁.kind evS evU = true ∧ P (evS, evU) ∧
          ∃ w, M₁.birthOf evS evU w ∧ ∃ fIdx < (allRawFirings k raw.2).length,
            M₁.fire fIdx w = true ∧ ((allRawFirings k raw.2).getD fIdx (0, 0, [])).1 = evS ∧
            let f := (allRawFirings k raw.2).getD fIdx (0, 0, [])
            let r := raw.2.getD f.2.1 ([], [])
            ∃ b ∈ r.2, b.1 = rel ∧ b.2.length = vals.length ∧
              ∀ j < vals.length, f.2.2.getD (idxOfNat (rHeadVars r) (b.2.getD j 0)) 0 = (vals.getD j (0, [])).1 ∧
                M₁.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) ↔
      ((∃ w, ∃ aIdx < (allRawAtoms k raw.1).length, M₂.dAtom aIdx w = true ∧
          ((allRawAtoms k raw.1).getD aIdx (0, [])).1 = rel ∧ ((allRawAtoms k raw.1).getD aIdx (0, [])).2.length = vals.length ∧
          ∀ j < vals.length, ((allRawAtoms k raw.1).getD aIdx (0, [])).2.getD j 0 = (vals.getD j (0, [])).1 ∧
            M₂.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) ∨
        ∃ evS < k, ∃ evU, M₂.born evS evU ∧ M₂.kind evS evU = true ∧ P (evS, evU) ∧
          ∃ w, M₂.birthOf evS evU w ∧ ∃ fIdx < (allRawFirings k raw.2).length,
            M₂.fire fIdx w = true ∧ ((allRawFirings k raw.2).getD fIdx (0, 0, [])).1 = evS ∧
            let f := (allRawFirings k raw.2).getD fIdx (0, 0, [])
            let r := raw.2.getD f.2.1 ([], [])
            ∃ b ∈ r.2, b.1 = rel ∧ b.2.length = vals.length ∧
              ∀ j < vals.length, f.2.2.getD (idxOfNat (rHeadVars r) (b.2.getD j 0)) 0 = (vals.getD j (0, [])).1 ∧
                M₂.birthOf (vals.getD j (0, [])).1 (vals.getD j (0, [])).2 w) := by
    intro P rel vals
    refine or_congr (hinD rel vals) (exists_congr fun evS => and_congr_right fun hevS => exists_congr fun evU => ?_)
    rw [hborn evS hevS evU, hkind evS hevS evU]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => hinF (evS, evU) hevS rel vals
  have hocc : ∀ (P : (ℕ × List Bool) → Prop) (val : ℕ × List Bool), val.1 < k →
      (((∃ w, M₁.birthOf val.1 val.2 w ∧ ∃ aIdx < (allRawAtoms k raw.1).length,
          M₁.dAtom aIdx w = true ∧ val.1 ∈ ((allRawAtoms k raw.1).getD aIdx (0, [])).2) ∨
        (∃ evS < k, ∃ evU, M₁.born evS evU ∧ M₁.kind evS evU = true ∧ P (evS, evU) ∧
          ∃ w, M₁.birthOf evS evU w ∧ M₁.birthOf val.1 val.2 w ∧
          ∃ fIdx < (allRawFirings k raw.2).length, M₁.fire fIdx w = true ∧
            ((allRawFirings k raw.2).getD fIdx (0, 0, [])).1 = evS ∧ val.1 ∈ ((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.2)) ↔
      ((∃ w, M₂.birthOf val.1 val.2 w ∧ ∃ aIdx < (allRawAtoms k raw.1).length,
          M₂.dAtom aIdx w = true ∧ val.1 ∈ ((allRawAtoms k raw.1).getD aIdx (0, [])).2) ∨
        (∃ evS < k, ∃ evU, M₂.born evS evU ∧ M₂.kind evS evU = true ∧ P (evS, evU) ∧
          ∃ w, M₂.birthOf evS evU w ∧ M₂.birthOf val.1 val.2 w ∧
          ∃ fIdx < (allRawFirings k raw.2).length, M₂.fire fIdx w = true ∧
            ((allRawFirings k raw.2).getD fIdx (0, 0, [])).1 = evS ∧ val.1 ∈ ((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.2))) := by
    intro P val hval
    refine or_congr
      (exists_congr fun w => and_congr (hbirth val.1 hval val.2 w)
        (exists_congr fun aIdx => and_congr_right fun haIdx => by rw [hdAtom aIdx haIdx w]))
      (exists_congr fun evS => and_congr_right fun hevS => exists_congr fun evU => by
        rw [hborn evS hevS evU, hkind evS hevS evU]
        exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
          exists_congr fun w => and_congr (hbirth evS hevS evU w) (and_congr (hbirth val.1 hval val.2 w)
            (exists_congr fun fIdx => and_congr_right fun hfIdx => by rw [hfire fIdx hfIdx w])))
  unfold SlotModel.Valid
  refine and_congr (forall_congr' fun s => imp_congr_right fun hs => by rw [hkeep s hs])
    (and_congr (forall_congr' fun s => imp_congr_right fun hs => forall_congr' fun w => by rw [hkeep s hs, hpres s hs])
    (and_congr (forall_congr' fun s => imp_congr_right fun hs => forall_congr' fun w => forall_congr' fun b => by rw [hkeep s hs, hpres s hs, hkind s hs, hkind s hs])
    (and_congr (forall_congr' fun aIdx => imp_congr_right fun haIdx => forall_congr' fun w => by
      rw [hdAtom aIdx haIdx w]
      exact imp_congr_right fun _ => forall_congr' fun s => imp_congr_right fun hs_m => by
        have hs := ((mem_allRawAtoms k raw.1 _).mp (getD_mem_of_lt _ haIdx (0, []))).2.2 s hs_m
        rw [hpres s hs, hkind s hs])
    (and_congr (forall_congr' fun s₁ => imp_congr_right fun h1 => forall_congr' fun s₂ => imp_congr_right fun h2 =>
      forall_congr' fun w => by rw [hedge s₁ h1 s₂ h2, hpres s₁ h1, hkind s₁ h1, hpres s₂ h2, hkind s₂ h2])
    (and_congr (forall_congr' fun fIdx => imp_congr_right fun hfIdx => forall_congr' fun w => by
      rw [hfire fIdx hfIdx w]
      have hfsp := (mem_allRawFirings k raw.2 _).mp (getD_mem_of_lt _ hfIdx (0, 0, []))
      exact imp_congr_right fun _ => by
        dsimp only
        rw [hpres _ hfsp.1, hkind _ hfsp.1]
        exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun s => imp_congr_right fun hs_m => by
          have hs := hfsp.2.2.2.1 s hs_m
          rw [hpres s hs, hkind s hs])
    (and_congr (forall_congr' fun aIdx => imp_congr_right fun haIdx => by
      have : {w | M₁.dAtom aIdx w = true} = {w | M₂.dAtom aIdx w = true} := by ext w; simp only [Set.mem_setOf_eq, hdAtom aIdx haIdx w]
      rw [this])
    (and_congr (exists_congr fun s => and_congr_right fun hs => by
      have : {u | M₁.born s u ∧ M₁.kind s u = true} = {u | M₂.born s u ∧ M₂.kind s u = true} := by
        ext u; simp [hborn s hs u, hkind s hs u]
      rw [this])
    (and_congr (forall_congr' fun s => imp_congr_right fun hs => forall_congr' fun u => by
      rw [hborn s hs u, hkind s hs u]
      exact imp_congr_right fun _ => imp_congr_right fun _ => and_congr
        (exists_congr fun w => exists_congr fun fIdx => and_congr_right fun hfIdx => by
          rw [hbirth s hs u w, hfire fIdx hfIdx w])
        (forall_congr' fun w₁ => forall_congr' fun w₂ => forall_congr' fun f₁ => imp_congr_right fun hf1 =>
          forall_congr' fun f₂ => imp_congr_right fun hf2 => by
            rw [hbirth s hs u w₁, hbirth s hs u w₂, hfire f₁ hf1 w₁, hfire f₂ hf2 w₂]))
    (and_congr (forall_congr' fun s => imp_congr_right fun hs => forall_congr' fun u => by
      rw [hborn s hs u, hkind s hs u, hEeq])
    (and_congr (forall_congr' fun s => imp_congr_right fun hs => forall_congr' fun u => by
      rw [hborn s hs u, hkind s hs u]
      exact imp_congr_right fun _ => imp_congr_right fun _ => forall_congr' fun s' => imp_congr_right fun hs' => by
        have : {v | M₁.born s' v ∧ M₁.kind s' v = true ∧ Relation.TransGen (fun p₁ p₂ => M₁.directE p₁.1 p₁.2 p₂.1 p₂.2) (s', v) (s, u)} =
            {v | M₂.born s' v ∧ M₂.kind s' v = true ∧ Relation.TransGen (fun p₁ p₂ => M₂.directE p₁.1 p₁.2 p₂.1 p₂.2) (s', v) (s, u)} := by
          ext v; simp [hborn s' hs' v, hkind s' hs' v, hEeq]
        rw [this])
    (and_congr ?_ ?_)))))))))))
  · -- Firing condition
    refine forall_congr' fun fIdx => imp_congr_right fun hfIdx => forall_congr' fun w => ?_
    rw [hfire fIdx hfIdx w]
    have hfsp := (mem_allRawFirings k raw.2 _).mp (getD_mem_of_lt _ hfIdx (0, 0, []))
    refine imp_congr_right fun _ => exists_congr fun evU => and_congr (hbirth _ hfsp.1 evU w) ?_
    refine exists_congr fun hBirths => and_congr_right fun hblen => ?_
    have hhb_iff : (∀ j < (rHeadVars (raw.2.getD ((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.1 ([], []))).length,
        (hBirths.getD j (0, [])).1 = ((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.2.getD j 0 ∧
        M₁.birthOf (((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.2.getD j 0) (hBirths.getD j (0, [])).2 w) ↔
      (∀ j < (rHeadVars (raw.2.getD ((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.1 ([], []))).length,
        (hBirths.getD j (0, [])).1 = ((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.2.getD j 0 ∧
        M₂.birthOf (((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.2.getD j 0) (hBirths.getD j (0, [])).2 w) := by
      refine forall_congr' fun j => imp_congr_right fun hj => and_congr_right fun _ => ?_
      have hs_lt : ((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.2.getD j 0 < k :=
        hfsp.2.2.2.1 _ (getD_mem_of_lt _ (hfsp.2.2.1.symm ▸ hj) 0)
      exact hbirth _ hs_lt _ w
    refine ⟨fun ⟨hhb, hB, hU, hF⟩ => ⟨hhb_iff.mp hhb, ?_, ?_, ?_⟩,
            fun ⟨hhb, hB, hU, hF⟩ => ⟨hhb_iff.mpr hhb, ?_, ?_, ?_⟩⟩
    · rcases hB with ⟨bOnly, hl, hok, hat⟩
      exact ⟨bOnly, hl, fun j hj => ⟨(hok j hj).1, (hborn _ (hok j hj).1 _).mp (hok j hj).2.1,
        (hkind _ (hok j hj).1 _).symm.trans (hok j hj).2.2⟩,
        fun a ha => by
          rw [← hEeq]
          exact (hinInst (fun ev => Relation.TransGen (fun p₁ p₂ => M₁.directE p₁.1 p₁.2 p₂.1 p₂.2) ev _) a.1 _).mp (hat a ha)⟩
    · intro ⟨exVals, hl, hok, hat⟩
      apply hU
      exact ⟨exVals, hl, fun j hj => ⟨(hok j hj).1, (hborn _ (hok j hj).1 _).mpr (hok j hj).2.1,
        (hkind _ (hok j hj).1 _).trans (hok j hj).2.2⟩,
        fun b hb => by
          rw [hEeq]
          exact (hinInst (fun ev => ¬ Relation.ReflTransGen (fun p₁ p₂ => M₂.directE p₁.1 p₁.2 p₂.1 p₂.2) _ ev) b.1 _).mpr (hat b hb)⟩
    · intro x hx
      let hv := rHeadVars (raw.2.getD ((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.1 ([], []))
      have hxhv : x ∈ hv := (List.mem_filter.mp hx).1
      have hix := idxOfNat_lt hxhv
      have hlt : (hBirths.getD (idxOfNat hv x) (0, [])).1 < k := by
        rw [(hhb _ hix).1]
        exact hfsp.2.2.2.1 _ (getD_mem_of_lt _ (hfsp.2.2.1.symm ▸ hix) 0)
      rw [← hEeq]
      exact fun h => hF x hx ((hocc (fun ev => ¬ Relation.ReflTransGen (fun p₁ p₂ => M₁.directE p₁.1 p₁.2 p₂.1 p₂.2) _ ev) _ hlt).mpr h)
    · rcases hB with ⟨bOnly, hl, hok, hat⟩
      exact ⟨bOnly, hl, fun j hj => ⟨(hok j hj).1, (hborn _ (hok j hj).1 _).mpr (hok j hj).2.1,
        (hkind _ (hok j hj).1 _).trans (hok j hj).2.2⟩,
        fun a ha => by
          rw [hEeq]
          exact (hinInst (fun ev => Relation.TransGen (fun p₁ p₂ => M₂.directE p₁.1 p₁.2 p₂.1 p₂.2) ev _) a.1 _).mpr (hat a ha)⟩
    · intro ⟨exVals, hl, hok, hat⟩
      apply hU
      exact ⟨exVals, hl, fun j hj => ⟨(hok j hj).1, (hborn _ (hok j hj).1 _).mp (hok j hj).2.1,
        (hkind _ (hok j hj).1 _).symm.trans (hok j hj).2.2⟩,
        fun b hb => by
          rw [← hEeq]
          exact (hinInst (fun ev => ¬ Relation.ReflTransGen (fun p₁ p₂ => M₁.directE p₁.1 p₁.2 p₂.1 p₂.2) _ ev) b.1 _).mp (hat b hb)⟩
    · intro x hx
      let hv := rHeadVars (raw.2.getD ((allRawFirings k raw.2).getD fIdx (0, 0, [])).2.1 ([], []))
      have hxhv : x ∈ hv := (List.mem_filter.mp hx).1
      have hix := idxOfNat_lt hxhv
      have hlt : (hBirths.getD (idxOfNat hv x) (0, [])).1 < k := by
        rw [(hhb _ hix).1]
        exact hfsp.2.2.2.1 _ (getD_mem_of_lt _ (hfsp.2.2.1.symm ▸ hix) 0)
      rw [hEeq]
      exact fun h => hF x hx ((hocc (fun ev => ¬ Relation.ReflTransGen (fun p₁ p₂ => M₂.directE p₁.1 p₁.2 p₂.1 p₂.2) _ ev) _ hlt).mp h)
  · -- Model condition
    refine forall_congr' fun rIdx => imp_congr_right fun _ => forall_congr' fun bVals => imp_congr_right fun _ =>
      imp_congr (forall_congr' fun j => imp_congr_right fun _ => and_congr_right fun hlt => by rw [hborn _ hlt, hkind _ hlt])
      (imp_congr (forall_congr' fun a => imp_congr_right fun _ => hinInst (fun _ => True) a.1 _)
        (exists_congr fun exVals => and_congr_right fun _ => and_congr
          (forall_congr' fun j => imp_congr_right fun _ => and_congr_right fun hlt => by rw [hborn _ hlt, hkind _ hlt])
          (forall_congr' fun b => imp_congr_right fun _ => hinInst (fun _ => True) b.1 _)))

lemma ha_sem_buildS2S (k : ℕ) (raw : RawRuleSet) :
    HasArity (buildS2S k raw) 0 ∧
    (semOf (buildS2S k raw) (fun _ => 0) ↔ ∃ M : SlotModel k raw, M.Valid) := by
  have hvb := ha_sem_fValidBody k raw
  have ha : HasArity (buildS2S k raw) 0 := by
    unfold buildS2S
    exact ha_fExN (k := 0) (by simpa using hvb.1)
  refine ⟨ha, ?_⟩
  unfold buildS2S
  rw [sem_fExN (k := 0) (by simpa using hvb.1)]
  constructor
  · rintro ⟨Xs, _, hsem⟩
    exact ⟨slotModelAt k raw 0 (pushSets Xs (fun _ => 0)), (hvb.2 _).mp hsem⟩
  · rintro ⟨M, hMV⟩
    let nA := nAtoms k raw
    let N := baseArity k raw
    let bitFn : ℕ → List Bool → Bool := fun i =>
      if i < k then M.pres i
      else if i < 2 * k then M.keep (i - k)
      else if i < 3 * k then M.kind (i - 2 * k)
      else if i < 3 * k + k * k then M.edge ((i - 3 * k) / k) ((i - 3 * k) % k)
      else if i < 3 * k + k * k + nA then M.dAtom (i - (3 * k + k * k))
      else M.fire (i - (3 * k + k * k + nA))
    let Xs : List (List Bool → Bool) := (List.range N).map (fun j => bitFn (N - 1 - j))
    have hlen : Xs.length = N := by simp [Xs]
    refine ⟨Xs, hlen, (hvb.2 _).mpr ?_⟩
    have hbit : ∀ i < N, ∀ w, (pushSets Xs (fun _ => 0) w).testBit i = bitFn i w := by
      intro i hi w
      have hj : N - 1 - i < Xs.length := by rw [hlen]; omega
      have h := testBit_pushSets_lt Xs (fun _ => 0) hj w
      rw [hlen, show N - 1 - (N - 1 - i) = i from by omega] at h
      rw [h]
      simp [Xs, List.getD_eq_getElem?_getD, show N - 1 - i < N from by omega,
        show N - 1 - (N - 1 - i) = i from by omega]
    have hcongr := slotModel_valid_congr
      (M₁ := slotModelAt k raw 0 (pushSets Xs (fun _ => 0))) (M₂ := M)
      (fun s hs w => by
        simp only [slotModelAt, Nat.zero_add, idxPres]
        rw [hbit s (by unfold N baseArity; omega) w]
        simp [bitFn, hs])
      (fun s hs w => by
        simp only [slotModelAt, Nat.zero_add, idxKeep]
        rw [hbit (k + s) (by unfold N baseArity; omega) w]
        simp only [bitFn, show ¬ (k + s < k) from by omega, show k + s < 2 * k from by omega,
          ite_false, ite_true, Nat.add_sub_cancel_left])
      (fun s hs w => by
        simp only [slotModelAt, Nat.zero_add, idxKind]
        rw [hbit (2 * k + s) (by unfold N baseArity; omega) w]
        simp only [bitFn, show ¬ (2 * k + s < k) from by omega, show ¬ (2 * k + s < 2 * k) from by omega,
          show 2 * k + s < 3 * k from by omega, ite_false, ite_true, Nat.add_sub_cancel_left])
      (fun s₁ h1 s₂ h2 w => by
        simp only [slotModelAt, Nat.zero_add, idxEdge]
        have hlt_kk : s₁ * k + s₂ < k * k := by nlinarith
        rw [hbit (3 * k + s₁ * k + s₂) (by unfold N baseArity; omega) w]
        have hsub : 3 * k + s₁ * k + s₂ - 3 * k = s₁ * k + s₂ := by omega
        have hdiv : (s₁ * k + s₂) / k = s₁ := by
          rw [Nat.mul_comm s₁ k, Nat.mul_add_div (by omega : 0 < k), Nat.div_eq_of_lt h2, Nat.add_zero]
        have hmod : (s₁ * k + s₂) % k = s₂ := by
          rw [Nat.mul_comm s₁ k, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
        simp only [bitFn, show ¬ (3 * k + s₁ * k + s₂ < k) from by omega,
          show ¬ (3 * k + s₁ * k + s₂ < 2 * k) from by omega,
          show ¬ (3 * k + s₁ * k + s₂ < 3 * k) from by omega,
          show 3 * k + s₁ * k + s₂ < 3 * k + k * k from by omega,
          ite_false, ite_true, hsub, hdiv, hmod])
      (fun aIdx haIdx w => by
        simp only [slotModelAt, Nat.zero_add, idxDAtom]
        have ha' : aIdx < nA := haIdx
        rw [hbit (3 * k + k * k + aIdx) (by unfold N baseArity; omega) w]
        simp only [bitFn, show ¬ (3 * k + k * k + aIdx < k) from by omega,
          show ¬ (3 * k + k * k + aIdx < 2 * k) from by omega,
          show ¬ (3 * k + k * k + aIdx < 3 * k) from by omega,
          show ¬ (3 * k + k * k + aIdx < 3 * k + k * k) from by omega,
          show 3 * k + k * k + aIdx < 3 * k + k * k + nA from by omega,
          ite_false, ite_true, Nat.add_sub_cancel_left])
      (fun fIdx hfIdx w => by
        simp only [slotModelAt, Nat.zero_add, idxFire]
        have hf' : fIdx < nFirings k raw := hfIdx
        rw [hbit (3 * k + k * k + nA + fIdx) (by unfold N baseArity; omega) w]
        simp only [bitFn, show ¬ (3 * k + k * k + nA + fIdx < k) from by omega,
          show ¬ (3 * k + k * k + nA + fIdx < 2 * k) from by omega,
          show ¬ (3 * k + k * k + nA + fIdx < 3 * k) from by omega,
          show ¬ (3 * k + k * k + nA + fIdx < 3 * k + k * k) from by omega,
          show ¬ (3 * k + k * k + nA + fIdx < 3 * k + k * k + nA) from by omega,
          ite_false, Nat.add_sub_cancel_left])
    exact hcongr.mpr hMV

/-! Part 6: Primrec proofs for decRuleSet and buildS2S, and OMA.solution -/

lemma pr_eq_b {α : Type} [Primcodable α] [DecidableEq α] :
    Primrec₂ (fun a b : α => decide (a = b)) :=
  Primrec.to₂ (PrimrecPred.decide Primrec.eq)

lemma pr_and_b : Primrec₂ (fun a b : Bool => a && b) := by
  change Primrec (fun p : Bool × Bool => p.1 && p.2)
  refine Primrec.of_eq (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)) ?_
  rintro ⟨a, b⟩; cases a <;> rfl

lemma pr_or_b : Primrec₂ (fun a b : Bool => a || b) := by
  change Primrec (fun p : Bool × Bool => p.1 || p.2)
  refine Primrec.of_eq (Primrec.cond Primrec.fst (Primrec.const true) Primrec.snd) ?_
  rintro ⟨a, b⟩; cases a <;> rfl

lemma pr_not_b : Primrec (fun a : Bool => !a) := by
  refine Primrec.of_eq (Primrec.cond Primrec.id (Primrec.const false) (Primrec.const true)) ?_
  intro a; cases a <;> rfl

lemma pr_list_foldr {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {fl : α → List β} {fi : α → γ} {fs : α → β → γ → γ}
    (hfl : Primrec fl) (hfi : Primrec fi)
    (hfs : Primrec (fun p : α × β × γ => fs p.1 p.2.1 p.2.2)) :
    Primrec (fun a => (fl a).foldr (fs a) (fi a)) := by
  have heq : (fun a => (fl a).foldr (fs a) (fi a)) =
      fun a => List.rec (fi a) (fun b _ acc => fs a b acc) (fl a) := by
    funext a
    induction fl a with
    | nil => rfl
    | cons b bs ih => simp [List.foldr_cons, ih]
  rw [heq]
  exact Primrec.list_rec hfl hfi
    (Primrec.to₂ (hfs.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))

lemma pr_list_foldl {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {fl : α → List β} {fi : α → γ} {fs : α → γ → β → γ}
    (hfl : Primrec fl) (hfi : Primrec fi)
    (hfs : Primrec (fun p : α × γ × β => fs p.1 p.2.1 p.2.2)) :
    Primrec (fun a => (fl a).foldl (fs a) (fi a)) := by
  have heq : (fun a => (fl a).foldl (fs a) (fi a)) =
      fun a => (fl a).reverse.foldr (fun b acc => fs a acc b) (fi a) := by
    funext a
    rw [List.foldr_reverse]
  rw [heq]
  exact pr_list_foldr (Primrec.list_reverse.comp hfl) hfi
    (hfs.comp (Primrec.fst.pair ((Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd))))

lemma pr_list_flatMap {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {fl : α → List β} {f : α → β → List γ}
    (hfl : Primrec fl) (hf : Primrec₂ f) :
    Primrec (fun a => (fl a).flatMap (f a)) := by
  have heq : (fun a => (fl a).flatMap (f a)) =
      fun a => (fl a).foldr (fun b acc => f a b ++ acc) [] := by
    funext a
    induction fl a with
    | nil => rfl
    | cons b bs ih => simp [List.flatMap_cons, List.foldr_cons, ih]
  rw [heq]
  exact pr_list_foldr hfl (Primrec.const [])
    (Primrec.list_append.comp (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))

lemma pr_list_any {α β : Type} [Primcodable α] [Primcodable β]
    {fl : α → List β} {f : α → β → Bool}
    (hfl : Primrec fl) (hf : Primrec₂ f) :
    Primrec (fun a => (fl a).any (f a)) := by
  have heq : (fun a => (fl a).any (f a)) =
      fun a => (fl a).foldr (fun b acc => f a b || acc) false := by
    funext a
    induction fl a with
    | nil => rfl
    | cons b bs ih => simp [List.any_cons, List.foldr_cons, ih]
  rw [heq]
  exact pr_list_foldr hfl (Primrec.const false)
    (pr_or_b.comp (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))

lemma pr_list_all {α β : Type} [Primcodable α] [Primcodable β]
    {fl : α → List β} {f : α → β → Bool}
    (hfl : Primrec fl) (hf : Primrec₂ f) :
    Primrec (fun a => (fl a).all (f a)) := by
  have heq : (fun a => (fl a).all (f a)) =
      fun a => (fl a).foldr (fun b acc => f a b && acc) true := by
    funext a
    induction fl a with
    | nil => rfl
    | cons b bs ih => simp [List.all_cons, List.foldr_cons, ih]
  rw [heq]
  exact pr_list_foldr hfl (Primrec.const true)
    (pr_and_b.comp (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))

lemma pr_list_replicate {α : Type} [Primcodable α] :
    Primrec₂ (fun n : ℕ => fun a : α => List.replicate n a) := by
  have heq : (fun p : ℕ × α => List.replicate p.1 p.2) =
      fun p => Nat.rec (motive := fun _ => List α) [] (fun _ acc => p.2 :: acc) p.1 := by
    funext ⟨n, a⟩
    induction n with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, ih]
  change Primrec (fun p : ℕ × α => List.replicate p.1 p.2)
  rw [heq]
  exact Primrec.nat_rec' (Primrec.fst : Primrec (fun p : ℕ × α => p.1)) (Primrec.const ([] : List α))
    (Primrec.to₂ (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))

lemma pr_getD {β : Type} [Primcodable β] (d : β) :
    Primrec₂ (fun l : List β => fun i : ℕ => l.getD i d) := by
  change Primrec (fun p : List β × ℕ => p.1.getD p.2 d)
  refine Primrec.of_eq
    (Primrec.option_casesOn Primrec.list_getElem? (Primrec.const d) (Primrec.to₂ Primrec.snd)) ?_
  rintro ⟨l, i⟩
  dsimp only
  rw [List.getD_eq_getElem?_getD]
  cases l[i]? <;> rfl

lemma pr_list_cases {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {fl : α → List β} {fnil : α → γ} {fcons : α → β → List β → γ}
    (hfl : Primrec fl) (hnil : Primrec fnil)
    (hcons : Primrec (fun p : α × β × List β => fcons p.1 p.2.1 p.2.2)) :
    Primrec (fun a => match fl a with | [] => fnil a | b :: bs => fcons a b bs) := by
  have heq : (fun a => match fl a with | [] => fnil a | b :: bs => fcons a b bs) =
      fun a => List.rec (fnil a) (fun b bs _ => fcons a b bs) (fl a) := by
    funext a; cases fl a <;> rfl
  rw [heq]
  exact Primrec.list_rec hfl hnil
    (Primrec.to₂ (hcons.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))))

lemma pr_list_cases' {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {fl : α → List β} {fnil : α → γ} {fcons : α × β × List β → γ}
    (hfl : Primrec fl) (hnil : Primrec fnil) (hcons : Primrec fcons) :
    Primrec (fun a => match fl a with | [] => fnil a | b :: bs => fcons (a, b, bs)) :=
  pr_list_cases hfl hnil hcons

lemma pr_nat_cases {α γ : Type} [Primcodable α] [Primcodable γ]
    {fn : α → ℕ} {f0 : α → γ} {fs : α → ℕ → γ}
    (hfn : Primrec fn) (hf0 : Primrec f0) (hfs : Primrec₂ fs) :
    Primrec (fun a => match fn a with | 0 => f0 a | m + 1 => fs a m) := by
  have heq : (fun a => match fn a with | 0 => f0 a | m + 1 => fs a m) =
      fun a => Nat.rec (f0 a) (fun m _ => fs a m) (fn a) := by
    funext a; cases fn a <;> rfl
  rw [heq]
  exact Primrec.nat_rec' hfn hf0 (Primrec.to₂ (hfs.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))

lemma pr_nat_iter {α β : Type} [Primcodable α] [Primcodable β]
    {fn : α → ℕ} {fi : α → β} {fs : α → β → β}
    (hfn : Primrec fn) (hfi : Primrec fi) (hfs : Primrec₂ fs) :
    Primrec (fun a => Nat.rec (motive := fun _ => β) (fi a) (fun _ st => fs a st) (fn a)) :=
  Primrec.nat_rec' hfn hfi (Primrec.to₂ (hfs.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))

lemma pr_ite_bool {α β : Type} [Primcodable α] [Primcodable β]
    {c : α → Bool} {t f : α → β}
    (hc : Primrec c) (ht : Primrec t) (hf : Primrec f) :
    Primrec (fun a => if c a then t a else f a) :=
  Primrec.of_eq (Primrec.cond hc ht hf) (fun a => by cases c a <;> rfl)

lemma pr_option_match {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {fo : α → Option β} {fnone : α → γ} {fsome : α → β → γ}
    (hfo : Primrec fo) (hnone : Primrec fnone) (hsome : Primrec₂ fsome) :
    Primrec (fun a => match fo a with | none => fnone a | some b => fsome a b) :=
  Primrec.of_eq (Primrec.option_casesOn hfo hnone hsome) (fun a => by cases fo a <;> rfl)

lemma pr_ite_eq {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [DecidableEq β]
    {f1 f2 : α → β} {t e : α → γ}
    (h1 : Primrec f1) (h2 : Primrec f2) (ht : Primrec t) (he : Primrec e) :
    Primrec (fun a => if f1 a = f2 a then t a else e a) :=
  Primrec.of_eq (Primrec.cond (pr_eq_b.comp h1 h2) ht he) (fun a => by by_cases h : f1 a = f2 a <;> simp [h])

lemma pr_ite_and_eq {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [DecidableEq β]
    {a1 b1 a2 b2 : α → β} {t e : α → γ}
    (ha1 : Primrec a1) (hb1 : Primrec b1) (ha2 : Primrec a2) (hb2 : Primrec b2)
    (ht : Primrec t) (he : Primrec e) :
    Primrec (fun x => if decide (a1 x = b1 x ∧ a2 x = b2 x) then t x else e x) :=
  Primrec.of_eq (Primrec.cond (pr_and_b.comp (pr_eq_b.comp ha1 hb1) (pr_eq_b.comp ha2 hb2)) ht he)
    (fun x => by by_cases h1 : a1 x = b1 x <;> by_cases h2 : a2 x = b2 x <;> simp [h1, h2])

lemma pr_ite_eq_and_bool {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [DecidableEq β]
    {a1 b1 : α → β} {c : α → Bool} {t e : α → γ}
    (ha1 : Primrec a1) (hb1 : Primrec b1) (hc : Primrec c)
    (ht : Primrec t) (he : Primrec e) :
    Primrec (fun x => if decide (a1 x = b1 x ∧ c x = true) then t x else e x) :=
  Primrec.of_eq (Primrec.cond (pr_and_b.comp (pr_eq_b.comp ha1 hb1) hc) ht he)
    (fun x => by by_cases h1 : a1 x = b1 x <;> cases h2 : c x <;> simp [h1, h2])

-- Primrec for decRuleSet
lemma pr_bitsToNat : Primrec bitsToNat := by
  unfold bitsToNat
  refine pr_list_foldr Primrec.id (Primrec.const 0) ?_
  have hbit : Primrec (fun p : List Bool × Bool × ℕ =>
      if p.2.1 then 2 * p.2.2 + 1 else 2 * p.2.2) :=
    pr_ite_bool (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)) (Primrec.const 1))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
  exact Primrec.of_eq hbit (fun ⟨_, b, n⟩ => by cases b <;> simp [Nat.bit])

lemma pr_decNatStep : Primrec decNatStep := by
  have hcons2 : Primrec (fun p : ((ℕ × List Bool × List Bool) × Bool × List Bool) × Bool × List Bool =>
      if p.1.2.1 then (0, p.2.1 :: p.1.1.2.1, p.2.2)
      else if !p.2.1 then (1, p.1.1.2.1, p.2.2)
      else (2, p.1.1.2.1, ([] : List Bool))) := by
    have hacc : Primrec (fun p : ((ℕ × List Bool × List Bool) × Bool × List Bool) × Bool × List Bool => p.1.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hb1 : Primrec (fun p : ((ℕ × List Bool × List Bool) × Bool × List Bool) × Bool × List Bool => p.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hb2 : Primrec (fun p : ((ℕ × List Bool × List Bool) × Bool × List Bool) × Bool × List Bool => p.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hrest : Primrec (fun p : ((ℕ × List Bool × List Bool) × Bool × List Bool) × Bool × List Bool => p.2.2) :=
      Primrec.snd.comp Primrec.snd
    exact pr_ite_bool hb1
      ((Primrec.const 0).pair ((Primrec.list_cons.comp hb2 hacc).pair hrest))
      (pr_ite_bool (pr_not_b.comp hb2)
        ((Primrec.const 1).pair (hacc.pair hrest))
        ((Primrec.const 2).pair (hacc.pair (Primrec.const ([] : List Bool)))))
  have hcons1 := pr_list_cases' (α := (ℕ × List Bool × List Bool) × Bool × List Bool) (β := Bool) (γ := ℕ × List Bool × List Bool)
    (Primrec.snd.comp Primrec.snd)
    ((Primrec.const 2).pair ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.const ([] : List Bool))))
    hcons2
  have h0 := pr_list_cases' (α := ℕ × List Bool × List Bool) (β := Bool) (γ := ℕ × List Bool × List Bool)
    (Primrec.snd.comp Primrec.snd)
    ((Primrec.const 2).pair ((Primrec.fst.comp Primrec.snd).pair (Primrec.const ([] : List Bool))))
    hcons1
  refine Primrec.of_eq (pr_nat_cases Primrec.fst h0 (Primrec.to₂ Primrec.fst)) ?_
  rintro ⟨tag, acc, cur⟩
  cases tag with
  | succ _ => rfl
  | zero =>
    cases cur with
    | nil => rfl
    | cons b1 r1 =>
      cases r1 with
      | nil => cases b1 <;> rfl
      | cons b2 rest => cases b1 <;> cases b2 <;> rfl

lemma pr_decNat : Primrec decNat := by
  have hiter : Primrec (fun l : List Bool =>
      Nat.rec (motive := fun _ => ℕ × List Bool × List Bool) (0, [], l) (fun _ st => decNatStep st) l.length) :=
    pr_nat_iter Primrec.list_length
      ((Primrec.const 0).pair ((Primrec.const []).pair Primrec.id))
      (Primrec.to₂ (pr_decNatStep.comp Primrec.snd))
  have hfin : Primrec (fun st : ℕ × List Bool × List Bool =>
      match st.1 with
      | 1 => some (bitsToNat st.2.1.reverse, st.2.2)
      | _ => none) := by
    refine Primrec.of_eq (pr_nat_cases Primrec.fst (Primrec.const none)
      (Primrec.to₂ (pr_nat_cases Primrec.snd
        (Primrec.option_some.comp ((pr_bitsToNat.comp (Primrec.list_reverse.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.to₂ (Primrec.const none))))) ?_
    rintro ⟨tag, acc, rest⟩
    match tag with | 0 | 1 | _ + 2 => rfl
  exact Primrec.of_eq (hfin.comp hiter) (fun l => by
    unfold decNat
    generalize Nat.rec (motive := fun _ => ℕ × List Bool × List Bool) (0, [], l) (fun _ st => decNatStep st) l.length = st
    rcases st with ⟨tag, acc, rest⟩
    match tag with | 0 | 1 | _ + 2 => rfl)

lemma pr_decNatsStep : Primrec decNatsStep := by
  have h0 := Primrec.option_casesOn (α := ℕ × List ℕ × List Bool) (β := ℕ × List Bool) (σ := ℕ × List ℕ × List Bool)
    (pr_decNat.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.const (1, ([] : List ℕ), ([] : List Bool)))
    (Primrec.to₂ ((Primrec.const 0).pair
      ((Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
        (Primrec.snd.comp Primrec.snd))))
  refine Primrec.of_eq (pr_nat_cases Primrec.fst h0 (Primrec.to₂ Primrec.fst)) ?_
  rintro ⟨tag, acc, cur⟩
  cases tag with
  | succ _ => rfl
  | zero => cases h : decNat cur <;> simp [decNatsStep, h]

lemma pr_decNats : Primrec₂ decNats := by
  have hiter : Primrec (fun p : ℕ × List Bool =>
      Nat.rec (motive := fun _ => ℕ × List ℕ × List Bool) (0, [], p.2) (fun _ st => decNatsStep st) p.1) :=
    pr_nat_iter Primrec.fst
      ((Primrec.const 0).pair ((Primrec.const []).pair Primrec.snd))
      (Primrec.to₂ (pr_decNatsStep.comp Primrec.snd))
  have hfin : Primrec (fun st : ℕ × List ℕ × List Bool =>
      match st.1 with
      | 0 => some (st.2.1.reverse, st.2.2)
      | _ => none) :=
    Primrec.of_eq (pr_nat_cases Primrec.fst
      (Primrec.option_some.comp ((Primrec.list_reverse.comp (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.snd.comp Primrec.snd)))
      (Primrec.to₂ (Primrec.const (none : Option (List ℕ × List Bool)))))
      (fun ⟨tag, acc, rest⟩ => by cases tag <;> rfl)
  change Primrec (fun p : ℕ × List Bool => decNats p.1 p.2)
  refine Primrec.of_eq (hfin.comp hiter) ?_
  rintro ⟨cnt, l⟩
  unfold decNats
  generalize Nat.rec (motive := fun _ => ℕ × List ℕ × List Bool) (0, [], l) (fun _ st => decNatsStep st) cnt = st
  rcases st with ⟨tag, acc, rest⟩
  cases tag <;> rfl

lemma pr_decAtom : Primrec₂ decAtom := by
  change Primrec (fun p : List ℕ × List Bool => decAtom p.1 p.2)
  refine Primrec.of_eq
    (Primrec.option_casesOn (pr_decNat.comp Primrec.snd) (Primrec.const (none : Option (RawAtom × List Bool))) (Primrec.to₂
      (Primrec.option_casesOn
        (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.const (none : Option (RawAtom × List Bool))) (Primrec.to₂
          (Primrec.option_casesOn
            (pr_decNats.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.const (none : Option (RawAtom × List Bool))) (Primrec.to₂
              (Primrec.option_some.comp
                (((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
                  (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))))))))) ?_
  rintro ⟨arities, l⟩
  unfold decAtom
  cases decNat l with
  | none => rfl
  | some p1 =>
    dsimp only
    cases arities[p1.1]? with
    | none => rfl
    | some ar =>
      dsimp only
      cases decNats ar p1.2 <;> rfl

lemma pr_decAtomListStep : Primrec₂ decAtomListStep := by
  have har : Primrec (fun p : (List ℕ × (ℕ × List RawAtom × List Bool)) × Bool × List Bool => p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hacc : Primrec (fun p : (List ℕ × (ℕ × List RawAtom × List Bool)) × Bool × List Bool => p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hb : Primrec (fun p : (List ℕ × (ℕ × List RawAtom × List Bool)) × Bool × List Bool => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hrest : Primrec (fun p : (List ℕ × (ℕ × List RawAtom × List Bool)) × Bool × List Bool => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hcons := pr_ite_bool hb
    (Primrec.option_casesOn (pr_decAtom.comp har hrest) (Primrec.const (2, ([] : List RawAtom), ([] : List Bool)))
      (Primrec.to₂ ((Primrec.const 0).pair
        ((Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (hacc.comp Primrec.fst)).pair
          (Primrec.snd.comp Primrec.snd)))))
    ((Primrec.const 1).pair (hacc.pair hrest))
  have h0 := pr_list_cases' (α := List ℕ × (ℕ × List RawAtom × List Bool)) (β := Bool) (γ := ℕ × List RawAtom × List Bool)
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.const (2, ([] : List RawAtom), ([] : List Bool))) hcons
  change Primrec (fun p : List ℕ × (ℕ × List RawAtom × List Bool) => decAtomListStep p.1 p.2)
  refine Primrec.of_eq (pr_nat_cases (Primrec.fst.comp Primrec.snd) h0 (Primrec.to₂ (Primrec.snd.comp Primrec.fst))) ?_
  rintro ⟨arities, tag, acc, cur⟩
  cases tag with
  | succ _ => rfl
  | zero =>
    cases cur with
    | nil => rfl
    | cons b rest =>
      cases b with
      | false => rfl
      | true => cases h : decAtom arities rest <;> simp [decAtomListStep, h]

lemma pr_decAtomList : Primrec₂ decAtomList := by
  have hiter : Primrec (fun p : List ℕ × List Bool =>
      Nat.rec (motive := fun _ => ℕ × List RawAtom × List Bool) (0, [], p.2) (fun _ st => decAtomListStep p.1 st) p.2.length) :=
    pr_nat_iter (Primrec.list_length.comp Primrec.snd)
      ((Primrec.const 0).pair ((Primrec.const []).pair Primrec.snd))
      (Primrec.to₂ (pr_decAtomListStep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
  have hfin : Primrec (fun st : ℕ × List RawAtom × List Bool =>
      match st.1 with
      | 1 => some (st.2.1.reverse, st.2.2)
      | _ => none) :=
    Primrec.of_eq (pr_nat_cases Primrec.fst (Primrec.const (none : Option (List RawAtom × List Bool)))
      (Primrec.to₂ (pr_nat_cases Primrec.snd
        (Primrec.option_some.comp ((Primrec.list_reverse.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.to₂ (Primrec.const (none : Option (List RawAtom × List Bool)))))))
      (fun ⟨tag, acc, rest⟩ => by match tag with | 0 | 1 | _ + 2 => rfl)
  change Primrec (fun p : List ℕ × List Bool => decAtomList p.1 p.2)
  refine Primrec.of_eq (hfin.comp hiter) ?_
  rintro ⟨arities, l⟩
  unfold decAtomList
  generalize Nat.rec (motive := fun _ => ℕ × List RawAtom × List Bool) (0, [], l) (fun _ st => decAtomListStep arities st) l.length = st
  rcases st with ⟨tag, acc, rest⟩
  match tag with | 0 | 1 | _ + 2 => rfl

lemma pr_decRuleListStep : Primrec₂ decRuleListStep := by
  have har : Primrec (fun p : (List ℕ × (ℕ × List RawRule × List Bool)) × Bool × List Bool => p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hacc : Primrec (fun p : (List ℕ × (ℕ × List RawRule × List Bool)) × Bool × List Bool => p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hb : Primrec (fun p : (List ℕ × (ℕ × List RawRule × List Bool)) × Bool × List Bool => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hrest : Primrec (fun p : (List ℕ × (ℕ × List RawRule × List Bool)) × Bool × List Bool => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hcons := pr_ite_bool hb
    (Primrec.option_casesOn (pr_decAtomList.comp har hrest) (Primrec.const (2, ([] : List RawRule), ([] : List Bool)))
      (Primrec.to₂
        (Primrec.option_casesOn (pr_decAtomList.comp (har.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
          (Primrec.const (2, ([] : List RawRule), ([] : List Bool)))
          (Primrec.to₂ ((Primrec.const 0).pair
            ((Primrec.list_cons.comp
              ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.fst.comp Primrec.snd))
              (hacc.comp (Primrec.fst.comp Primrec.fst))).pair
              (Primrec.snd.comp Primrec.snd)))))))
    ((Primrec.const 1).pair (hacc.pair hrest))
  have h0 := pr_list_cases' (α := List ℕ × (ℕ × List RawRule × List Bool)) (β := Bool) (γ := ℕ × List RawRule × List Bool)
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.const (2, ([] : List RawRule), ([] : List Bool))) hcons
  change Primrec (fun p : List ℕ × (ℕ × List RawRule × List Bool) => decRuleListStep p.1 p.2)
  refine Primrec.of_eq (pr_nat_cases (Primrec.fst.comp Primrec.snd) h0 (Primrec.to₂ (Primrec.snd.comp Primrec.fst))) ?_
  rintro ⟨arities, tag, acc, cur⟩
  cases tag with
  | succ _ => rfl
  | zero =>
    cases cur with
    | nil => rfl
    | cons b rest =>
      cases b with
      | false => rfl
      | true =>
        cases h1 : decAtomList arities rest with
        | none => simp [decRuleListStep, h1]
        | some q1 => cases h2 : decAtomList arities q1.2 <;> simp [decRuleListStep, h1, h2]

lemma pr_decRuleList : Primrec₂ decRuleList := by
  have hiter : Primrec (fun p : List ℕ × List Bool =>
      Nat.rec (motive := fun _ => ℕ × List RawRule × List Bool) (0, [], p.2) (fun _ st => decRuleListStep p.1 st) p.2.length) :=
    pr_nat_iter (Primrec.list_length.comp Primrec.snd)
      ((Primrec.const 0).pair ((Primrec.const []).pair Primrec.snd))
      (Primrec.to₂ (pr_decRuleListStep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
  have hfin : Primrec (fun st : ℕ × List RawRule × List Bool =>
      match st.1 with
      | 1 => some (st.2.1.reverse, st.2.2)
      | _ => none) :=
    Primrec.of_eq (pr_nat_cases Primrec.fst (Primrec.const (none : Option (List RawRule × List Bool)))
      (Primrec.to₂ (pr_nat_cases Primrec.snd
        (Primrec.option_some.comp ((Primrec.list_reverse.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.to₂ (Primrec.const (none : Option (List RawRule × List Bool)))))))
      (fun ⟨tag, acc, rest⟩ => by match tag with | 0 | 1 | _ + 2 => rfl)
  change Primrec (fun p : List ℕ × List Bool => decRuleList p.1 p.2)
  refine Primrec.of_eq (hfin.comp hiter) ?_
  rintro ⟨arities, l⟩
  unfold decRuleList
  generalize Nat.rec (motive := fun _ => ℕ × List RawRule × List Bool) (0, [], l) (fun _ st => decRuleListStep arities st) l.length = st
  rcases st with ⟨tag, acc, rest⟩
  match tag with | 0 | 1 | _ + 2 => rfl

lemma pr_decRuleSet : Primrec decRuleSet := by
  refine Primrec.of_eq
    (Primrec.option_casesOn pr_decNat (Primrec.const (none : Option RawRuleSet)) (Primrec.to₂
      (Primrec.option_casesOn
        (pr_decNats.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (Primrec.const (none : Option RawRuleSet)) (Primrec.to₂
          (Primrec.option_casesOn
            (pr_decRuleList.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
            (Primrec.const (none : Option RawRuleSet)) (Primrec.to₂
              (Primrec.option_some.comp ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
                (Primrec.fst.comp Primrec.snd))))))))) ?_
  intro l; unfold decRuleSet
  cases decNat l with
  | none => rfl
  | some p1 =>
    dsimp only
    cases decNats p1.1 p1.2 with
    | none => rfl
    | some p2 =>
      dsimp only
      cases decRuleList p2.1 p2.2 <;> rfl

-- Primrec for list/rule helpers
lemma pr_memNat : Primrec₂ memNat :=
  Primrec.to₂ (pr_list_any Primrec.fst (Primrec.to₂ (pr_eq_b.comp Primrec.snd (Primrec.snd.comp Primrec.fst))))

lemma pr_idxOfNat : Primrec₂ idxOfNat := by
  change Primrec (fun p : List ℕ × ℕ => idxOfNat p.1 p.2)
  exact pr_list_foldr Primrec.fst (Primrec.const 0)
    (pr_ite_eq (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
      (Primrec.const 0) (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)))

lemma pr_dedup : Primrec dedup :=
  pr_list_foldl Primrec.id (Primrec.const [])
    (pr_ite_bool (pr_memNat.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
      (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))))

lemma pr_listNodupB : Primrec listNodupB := by
  unfold listNodupB
  refine Primrec.fst.comp (pr_list_foldr Primrec.id (Primrec.const (true, [])) ?_)
  exact (pr_and_b.comp (pr_not_b.comp (pr_memNat.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.fst.comp Primrec.snd)))
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
    (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

lemma pr_allTuples : Primrec₂ allTuples := by
  have heq : (fun p : ℕ × ℕ => allTuples p.1 p.2) =
      fun p => Nat.rec (motive := fun _ => List (List ℕ)) [[]]
        (fun _ acc => (List.range p.1).flatMap (fun x => acc.map (fun xs => x :: xs))) p.2 := by
    funext ⟨k, m⟩
    induction m with
    | zero => rfl
    | succ m ih => simp [allTuples, ih]
  change Primrec (fun p : ℕ × ℕ => allTuples p.1 p.2)
  rw [heq]
  let D0 := ℕ × ℕ
  let D1 := D0 × List (List ℕ)
  let D2 := D1 × ℕ
  let D3 := D2 × List ℕ
  have hcons : Primrec (fun q : D3 => q.1.2 :: q.2) :=
    Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hmap : Primrec (fun q : D2 => q.1.2.map (fun xs => q.2 :: xs)) :=
    primrec_list_map (Primrec.snd.comp (Primrec.fst : Primrec (fun q : D2 => q.1))) (Primrec.to₂ hcons)
  have hstep : Primrec (fun q : D1 => (List.range q.1.1).flatMap (fun x => q.2.map (fun xs => x :: xs))) :=
    pr_list_flatMap (primrec_list_range.comp (Primrec.fst.comp (Primrec.fst : Primrec (fun q : D1 => q.1)))) (Primrec.to₂ hmap)
  exact pr_nat_iter (Primrec.snd : Primrec (fun p : D0 => p.2))
    (Primrec.const ([[]] : List (List ℕ))) (Primrec.to₂ hstep)

lemma pr_atomListVars : Primrec atomListVars :=
  pr_dedup.comp (pr_list_flatMap Primrec.id (Primrec.to₂ (Primrec.snd.comp Primrec.snd)))

lemma pr_rBodyVars : Primrec rBodyVars := pr_atomListVars.comp Primrec.fst
lemma pr_rHeadVars : Primrec rHeadVars := pr_atomListVars.comp Primrec.snd

lemma pr_rExistVars : Primrec rExistVars :=
  primrec_list_filter pr_rHeadVars
    (Primrec.to₂ (pr_not_b.comp (pr_memNat.comp (pr_rBodyVars.comp Primrec.fst) Primrec.snd)))

lemma pr_rBodyOnlyVars : Primrec rBodyOnlyVars :=
  primrec_list_filter pr_rBodyVars
    (Primrec.to₂ (pr_not_b.comp (pr_memNat.comp (pr_rHeadVars.comp Primrec.fst) Primrec.snd)))

lemma pr_allRawAtoms : Primrec₂ allRawAtoms :=
  Primrec.to₂ (pr_list_flatMap (primrec_list_range.comp (Primrec.list_length.comp Primrec.snd))
    (Primrec.to₂ (primrec_list_map
      (pr_allTuples.comp (Primrec.fst.comp Primrec.fst)
        (primrec_getD0.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
      (Primrec.to₂ ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))))

lemma pr_firingExistNodup : Primrec₂ firingExistNodup :=
  Primrec.to₂ (pr_listNodupB.comp
    (primrec_list_map (pr_rExistVars.comp Primrec.fst)
      (Primrec.to₂ (primrec_getD0.comp (Primrec.snd.comp Primrec.fst)
        (pr_idxOfNat.comp (pr_rHeadVars.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)))))

lemma pr_allRawFirings : Primrec₂ allRawFirings :=
  Primrec.to₂ (pr_list_flatMap (primrec_list_range.comp Primrec.fst)
    (Primrec.to₂ (pr_list_flatMap (primrec_list_range.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.to₂ (primrec_list_map
        (primrec_list_filter
          (pr_allTuples.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.list_length.comp (pr_rHeadVars.comp
              ((pr_getD ([], [])).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))))
          (Primrec.to₂ (pr_firingExistNodup.comp
            ((pr_getD ([], [])).comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
              (Primrec.snd.comp Primrec.fst))
            Primrec.snd)))
        (Primrec.to₂ ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
          ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))))))))

-- Primrec for S2S combinators
lemma pr_fSub : Primrec (fun p : ℕ × ℕ × ℕ => fSub p.1 p.2.1 p.2.2) :=
  Primrec.list_cons.comp ((Primrec.const 0).pair Primrec.id) (Primrec.const [])
lemma pr_fSucc0 : Primrec (fun p : ℕ × ℕ × ℕ => fSucc0 p.1 p.2.1 p.2.2) :=
  Primrec.list_cons.comp ((Primrec.const 1).pair Primrec.id) (Primrec.const [])
lemma pr_fSucc1 : Primrec (fun p : ℕ × ℕ × ℕ => fSucc1 p.1 p.2.1 p.2.2) :=
  Primrec.list_cons.comp ((Primrec.const 2).pair Primrec.id) (Primrec.const [])
lemma pr_fOr : Primrec₂ fOr :=
  Primrec.to₂ (Primrec.list_append.comp (Primrec.list_append.comp Primrec.fst Primrec.snd) (Primrec.const [(3, 0, 0, 0)]))
lemma pr_fNeg : Primrec fNeg :=
  Primrec.list_append.comp Primrec.id (Primrec.const [(4, 0, 0, 0)])
lemma pr_fEx : Primrec fEx :=
  Primrec.list_append.comp Primrec.id (Primrec.const [(5, 0, 0, 0)])
lemma pr_fAnd : Primrec₂ fAnd :=
  Primrec.to₂ (pr_fNeg.comp (pr_fOr.comp (pr_fNeg.comp Primrec.fst) (pr_fNeg.comp Primrec.snd)))
lemma pr_fImp : Primrec₂ fImp :=
  Primrec.to₂ (pr_fOr.comp (pr_fNeg.comp Primrec.fst) Primrec.snd)
lemma pr_fIff : Primrec₂ fIff :=
  Primrec.to₂ (pr_fAnd.comp (pr_fImp.comp Primrec.fst Primrec.snd) (pr_fImp.comp Primrec.snd Primrec.fst))
lemma pr_fAll : Primrec fAll := pr_fNeg.comp (pr_fEx.comp pr_fNeg)
lemma pr_fTrue : Primrec fTrue := pr_fSub.comp (Primrec.id.pair ((Primrec.const 0).pair (Primrec.const 0)))
lemma pr_fFalse : Primrec fFalse := pr_fNeg.comp pr_fTrue
lemma pr_fAndList : Primrec₂ fAndList := by
  change Primrec (fun p : ℕ × List S2SProg => fAndList p.1 p.2)
  exact pr_list_foldr Primrec.snd (pr_fTrue.comp Primrec.fst)
    (pr_fAnd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
lemma pr_fOrList : Primrec₂ fOrList := by
  change Primrec (fun p : ℕ × List S2SProg => fOrList p.1 p.2)
  exact pr_list_foldr Primrec.snd (pr_fFalse.comp Primrec.fst)
    (pr_fOr.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
lemma pr_fExN : Primrec₂ fExN :=
  Primrec.to₂ (Primrec.list_append.comp Primrec.snd (pr_list_replicate.comp Primrec.fst (Primrec.const (5, 0, 0, 0))))
lemma pr_fAllN : Primrec₂ fAllN :=
  Primrec.to₂ (pr_fNeg.comp (pr_fExN.comp Primrec.fst (pr_fNeg.comp Primrec.snd)))

lemma pr_fEmpty : Primrec₂ fEmpty :=
  Primrec.to₂ (pr_fAll.comp (pr_fSub.comp
    ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair
      ((Primrec.nat_add.comp Primrec.snd (Primrec.const 1)).pair (Primrec.const 0)))))
lemma pr_fNonempty : Primrec₂ fNonempty := Primrec.to₂ (pr_fNeg.comp pr_fEmpty)
lemma pr_fDisjoint : Primrec (fun p : ℕ × ℕ × ℕ => fDisjoint p.1 p.2.1 p.2.2) :=
  pr_fNeg.comp (pr_fEx.comp (pr_fAnd.comp
    (pr_fNonempty.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)) (Primrec.const 0))
    (pr_fAnd.comp
      (pr_fSub.comp ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair
        ((Primrec.const 0).pair (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)))))
      (pr_fSub.comp ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair
        ((Primrec.const 0).pair (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1))))))))
lemma pr_fSing : Primrec₂ fSing :=
  Primrec.to₂ (pr_fAnd.comp pr_fNonempty
    (pr_fAll.comp (pr_fImp.comp
      (pr_fSub.comp ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair
        ((Primrec.const 0).pair (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))))
      (pr_fOr.comp
        (pr_fEmpty.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)) (Primrec.const 0))
        (pr_fSub.comp ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair
          ((Primrec.nat_add.comp Primrec.snd (Primrec.const 1)).pair (Primrec.const 0))))))))
lemma pr_fExSing : Primrec₂ fExSing :=
  Primrec.to₂ (pr_fEx.comp (pr_fAnd.comp
    (pr_fSing.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)) (Primrec.const 0)) Primrec.snd))
lemma pr_fAllSing : Primrec₂ fAllSing :=
  Primrec.to₂ (pr_fAll.comp (pr_fImp.comp
    (pr_fSing.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)) (Primrec.const 0)) Primrec.snd))
lemma pr_fIsRoot : Primrec₂ fIsRoot :=
  Primrec.to₂ (pr_fNeg.comp (pr_fExSing.comp Primrec.fst
    (pr_fOr.comp
      (pr_fSucc0.comp ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair
        ((Primrec.const 0).pair (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))))
      (pr_fSucc1.comp ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair
        ((Primrec.const 0).pair (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))))))))
lemma pr_fPrefix : Primrec (fun p : ℕ × ℕ × ℕ => fPrefix p.1 p.2.1 p.2.2) :=
  pr_fAll.comp (pr_fImp.comp
    (pr_fAnd.comp
      (pr_fSub.comp ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair
        ((Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)).pair (Primrec.const 0))))
      (pr_fAnd.comp
        (pr_fSucc0.comp ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair ((Primrec.const 0).pair (Primrec.const 0))))
        (pr_fSucc1.comp ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair ((Primrec.const 0).pair (Primrec.const 0))))))
    (pr_fSub.comp ((Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).pair
      ((Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)).pair (Primrec.const 0)))))
lemma pr_fStrictPrefix : Primrec (fun p : ℕ × ℕ × ℕ => fStrictPrefix p.1 p.2.1 p.2.2) :=
  pr_fAnd.comp pr_fPrefix (pr_fNeg.comp pr_fSub)
lemma pr_fInfinite : Primrec₂ fInfinite := by
  change Primrec (fun p : ℕ × ℕ => fInfinite p.1 p.2)
  have hk : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have hx : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  have c0 : Primrec (fun _ : ℕ × ℕ => 0) := Primrec.const 0
  have c1 : Primrec (fun _ : ℕ × ℕ => 1) := Primrec.const 1
  have c2 : Primrec (fun _ : ℕ × ℕ => 2) := Primrec.const 2
  have c3 : Primrec (fun _ : ℕ × ℕ => 3) := Primrec.const 3
  have hk1 := Primrec.nat_add.comp hk c1
  have hk2 := Primrec.nat_add.comp hk c2
  have hk3 := Primrec.nat_add.comp hk c3
  have h := pr_fEx.comp (pr_fAnd.comp
    (pr_fExSing.comp hk1 (pr_fAnd.comp (pr_fIsRoot.comp hk2 c0)
      (pr_fSub.comp (hk2.pair (c0.pair c1)))))
    (pr_fAllSing.comp hk1 (pr_fImp.comp
      (pr_fSub.comp (hk2.pair (c0.pair c1)))
      (pr_fAnd.comp
        (pr_fAllSing.comp hk2 (pr_fImp.comp
          (pr_fSub.comp (hk3.pair (c0.pair c2)))
          (pr_fOr.comp
            (pr_fPrefix.comp (hk3.pair (c1.pair c0)))
            (pr_fPrefix.comp (hk3.pair (c0.pair c1))))))
        (pr_fAnd.comp
          (pr_fOr.comp
            (pr_fSucc0.comp (hk2.pair (c0.pair c1)))
            (pr_fSucc1.comp (hk2.pair (c0.pair c1))))
          (pr_fExSing.comp hk2 (pr_fAnd.comp
            (pr_fSub.comp (hk3.pair (c0.pair (Primrec.nat_add.comp hx c3))))
            (pr_fPrefix.comp (hk3.pair (c1.pair c0))))))))))
  exact Primrec.of_eq h (fun p => by dsimp only [fInfinite])

lemma pr_fFinite : Primrec₂ fFinite := by
  change Primrec (fun p : ℕ × ℕ => fFinite p.1 p.2)
  exact Primrec.of_eq (pr_fNeg.comp pr_fInfinite) (fun p => by dsimp only [fFinite, Function.uncurry])

lemma fExSingN_eq_foldr (ar n : ℕ) (p : S2SProg) :
    fExSingN ar n p = (List.range n).foldr (fun j acc => fExSing (ar + j) acc) p := by
  induction n generalizing ar with
  | zero => simp [fExSingN]
  | succ m ih =>
    rw [fExSingN, ih (ar + 1)]
    have hrange : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [hrange, List.foldr_cons, List.foldr_map]
    have hfn : (fun j acc => fExSing (ar + 1 + j) acc) = (fun x y => fExSing (ar + (x + 1)) y) := by
      funext j acc; congr 1; omega
    simp only [Nat.add_zero, hfn]

lemma fAllSingN_eq_foldr (ar n : ℕ) (p : S2SProg) :
    fAllSingN ar n p = (List.range n).foldr (fun j acc => fAllSing (ar + j) acc) p := by
  induction n generalizing ar with
  | zero => simp [fAllSingN]
  | succ m ih =>
    rw [fAllSingN, ih (ar + 1)]
    have hrange : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [hrange, List.foldr_cons, List.foldr_map]
    have hfn : (fun j acc => fAllSing (ar + 1 + j) acc) = (fun x y => fAllSing (ar + (x + 1)) y) := by
      funext j acc; congr 1; omega
    simp only [Nat.add_zero, hfn]

lemma pr_fExSingN : Primrec (fun p : (ℕ × ℕ) × S2SProg => fExSingN p.1.1 p.1.2 p.2) := by
  have heq : (fun p : (ℕ × ℕ) × S2SProg => fExSingN p.1.1 p.1.2 p.2) =
      fun p => (List.range p.1.2).foldr (fun j acc => fExSing (p.1.1 + j) acc) p.2 :=
    funext fun ⟨⟨ar, n⟩, p⟩ => fExSingN_eq_foldr ar n p
  rw [heq]
  exact pr_list_foldr (primrec_list_range.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
    (pr_fExSing.comp (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))

lemma pr_fAllSingN : Primrec (fun p : (ℕ × ℕ) × S2SProg => fAllSingN p.1.1 p.1.2 p.2) := by
  have heq : (fun p : (ℕ × ℕ) × S2SProg => fAllSingN p.1.1 p.1.2 p.2) =
      fun p => (List.range p.1.2).foldr (fun j acc => fAllSing (p.1.1 + j) acc) p.2 :=
    funext fun ⟨⟨ar, n⟩, p⟩ => fAllSingN_eq_foldr ar n p
  rw [heq]
  exact pr_list_foldr (primrec_list_range.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
    (pr_fAllSing.comp (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))

-- Primrec for SlotModel S2S macros and fValid*
lemma pr_idxKeep : Primrec₂ idxKeep := Primrec.nat_add
lemma pr_idxKind : Primrec₂ idxKind :=
  Primrec.to₂ (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) Primrec.snd)
lemma pr_idxEdge : Primrec (fun p : ℕ × ℕ × ℕ => idxEdge p.1 p.2.1 p.2.2) :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) Primrec.fst))
    (Primrec.snd.comp Primrec.snd)
lemma pr_idxDAtom : Primrec₂ idxDAtom :=
  Primrec.to₂ (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst)
      (Primrec.nat_mul.comp Primrec.fst Primrec.fst))
    Primrec.snd)
lemma pr_idxFire : Primrec (fun p : ℕ × ℕ × ℕ => idxFire p.1 p.2.1 p.2.2) :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst)
        (Primrec.nat_mul.comp Primrec.fst Primrec.fst))
      (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

lemma pr_nAtoms : Primrec₂ nAtoms :=
  Primrec.to₂ (Primrec.list_length.comp (pr_allRawAtoms.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))
lemma pr_nFirings : Primrec₂ nFirings :=
  Primrec.to₂ (Primrec.list_length.comp (pr_allRawFirings.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
lemma pr_baseArity : Primrec₂ baseArity :=
  Primrec.to₂ (Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst)
        (Primrec.nat_mul.comp Primrec.fst Primrec.fst))
      (pr_nAtoms.comp Primrec.fst Primrec.snd))
    (pr_nFirings.comp Primrec.fst Primrec.snd))

lemma pr_fBorn : Primrec (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ) => fBorn p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  let D := (ℕ × ℕ × ℕ) × (ℕ × ℕ)
  have hk : Primrec (fun p : D => p.1.1) := Primrec.fst.comp Primrec.fst
  have har : Primrec (fun p : D => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hoff : Primrec (fun p : D => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hs : Primrec (fun p : D => p.2.1) := Primrec.fst.comp Primrec.snd
  have hu : Primrec (fun p : D => p.2.2) := Primrec.snd.comp Primrec.snd
  have h := pr_fAnd.comp
    (pr_fSub.comp (har.pair (hu.pair (Primrec.nat_add.comp hoff hs))))
    (pr_fNeg.comp (pr_fSub.comp (har.pair (hu.pair (Primrec.nat_add.comp hoff (pr_idxKeep.comp hk hs))))))
  exact Primrec.of_eq h (fun p => by dsimp only [fBorn, idxPres])

lemma pr_fBirthOf : Primrec (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => fBirthOf p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) := by
  let D := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
  have hk : Primrec (fun p : D => p.1.1) := Primrec.fst.comp Primrec.fst
  have har : Primrec (fun p : D => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hoff : Primrec (fun p : D => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hs : Primrec (fun p : D => p.2.1) := Primrec.fst.comp Primrec.snd
  have hu : Primrec (fun p : D => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hw : Primrec (fun p : D => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have har1 := Primrec.nat_add.comp har (Primrec.const 1)
  have hoff1 := Primrec.nat_add.comp hoff (Primrec.const 1)
  have h := pr_fAnd.comp
    (pr_fBorn.comp ((hk.pair (har.pair hoff)).pair (hs.pair hu)))
    (pr_fAnd.comp
      (pr_fPrefix.comp (har.pair (hu.pair hw)))
      (pr_fAllSing.comp har (pr_fImp.comp
        (pr_fAnd.comp
          (pr_fStrictPrefix.comp (har1.pair ((Primrec.nat_add.comp hu (Primrec.const 1)).pair (Primrec.const 0))))
          (pr_fPrefix.comp (har1.pair ((Primrec.const 0).pair (Primrec.nat_add.comp hw (Primrec.const 1))))))
        (pr_fSub.comp (har1.pair ((Primrec.const 0).pair (Primrec.nat_add.comp hoff1 (pr_idxKeep.comp hk hs))))))))
  exact Primrec.of_eq h (fun p => by dsimp only [fBirthOf])

lemma pr_fDirectE : Primrec (fun p : (ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
    fDirectE p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) := by
  let D := (ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))
  have hk : Primrec (fun p : D => p.1.1) := Primrec.fst.comp Primrec.fst
  have har : Primrec (fun p : D => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hoff : Primrec (fun p : D => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hs1 : Primrec (fun p : D => p.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hu1 : Primrec (fun p : D => p.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hs2 : Primrec (fun p : D => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hu2 : Primrec (fun p : D => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have har1 := Primrec.nat_add.comp har (Primrec.const 1)
  have hoff1 := Primrec.nat_add.comp hoff (Primrec.const 1)
  have h := pr_fExSing.comp har (pr_fAnd.comp
    (pr_fBirthOf.comp ((hk.pair (har1.pair hoff1)).pair (hs1.pair ((Primrec.nat_add.comp hu1 (Primrec.const 1)).pair (Primrec.const 0)))))
    (pr_fAnd.comp
      (pr_fBirthOf.comp ((hk.pair (har1.pair hoff1)).pair (hs2.pair ((Primrec.nat_add.comp hu2 (Primrec.const 1)).pair (Primrec.const 0)))))
      (pr_fSub.comp (har1.pair ((Primrec.const 0).pair (Primrec.nat_add.comp hoff1 (pr_idxEdge.comp (hk.pair (hs1.pair hs2)))))))))
  exact Primrec.of_eq h (fun p => by dsimp only [fDirectE])

lemma pr_fClosedE : Primrec (fun p : ℕ × ℕ × ℕ => fClosedE p.1 p.2.1 p.2.2) := by
  let D0 := ℕ × ℕ × ℕ
  have hk0 : Primrec (fun p : D0 => p.1) := Primrec.fst
  have har0 : Primrec (fun p : D0 => p.2.1) := Primrec.fst.comp Primrec.snd
  have hoff0 : Primrec (fun p : D0 => p.2.2) := Primrec.snd.comp Primrec.snd
  let D1 := D0 × ℕ
  have hk1 : Primrec (fun q : D1 => q.1.1) := hk0.comp Primrec.fst
  let D2 := D1 × ℕ
  have p0 : Primrec (fun q : D2 => q.1.1) := Primrec.fst.comp Primrec.fst
  have hk := hk0.comp p0
  have har := har0.comp p0
  have hoff := hoff0.comp p0
  have ha : Primrec (fun q : D2 => q.1.2) := Primrec.snd.comp Primrec.fst
  have hb : Primrec (fun q : D2 => q.2) := Primrec.snd
  have har1 := Primrec.nat_add.comp har (Primrec.const 1)
  have har2 := Primrec.nat_add.comp har (Primrec.const 2)
  have hoff2 := Primrec.nat_add.comp hoff (Primrec.const 2)
  have hka := Primrec.nat_add.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hk (Primrec.const 1)) ha) (Primrec.const 2)
  have hkb := Primrec.nat_add.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hk (Primrec.const 1)) hb) (Primrec.const 2)
  have hbody2 := pr_fAllSing.comp har (pr_fAllSing.comp har1 (pr_fImp.comp
    (pr_fAnd.comp (pr_fSub.comp (har2.pair ((Primrec.const 1).pair hka)))
      (pr_fDirectE.comp ((hk.pair (har2.pair hoff2)).pair ((ha.pair (Primrec.const 1)).pair (hb.pair (Primrec.const 0))))))
    (pr_fSub.comp (har2.pair ((Primrec.const 0).pair hkb)))))
  have hbody1 := primrec_list_map (primrec_list_range.comp hk1) (Primrec.to₂ hbody2)
  have h := pr_fAndList.comp har0 (pr_list_flatMap (primrec_list_range.comp hk0) (Primrec.to₂ hbody1))
  exact Primrec.of_eq h (fun p => by dsimp only [fClosedE])

lemma pr_fReflTransE : Primrec (fun p : (ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
    fReflTransE p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) := by
  let D := (ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))
  have hk : Primrec (fun p : D => p.1.1) := Primrec.fst.comp Primrec.fst
  have har : Primrec (fun p : D => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hoff : Primrec (fun p : D => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hs1 : Primrec (fun p : D => p.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hu1 : Primrec (fun p : D => p.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hs2 : Primrec (fun p : D => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hu2 : Primrec (fun p : D => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hark := Primrec.nat_add.comp har hk
  have hoffk := Primrec.nat_add.comp hoff hk
  have h := pr_fAllN.comp hk (pr_fImp.comp
    (pr_fAnd.comp
      (pr_fSub.comp (hark.pair ((Primrec.nat_add.comp hu1 hk).pair (Primrec.nat_sub.comp (Primrec.nat_sub.comp hk (Primrec.const 1)) hs1))))
      (pr_fClosedE.comp (hk.pair (hark.pair hoffk))))
    (pr_fSub.comp (hark.pair ((Primrec.nat_add.comp hu2 hk).pair (Primrec.nat_sub.comp (Primrec.nat_sub.comp hk (Primrec.const 1)) hs2)))))
  exact Primrec.of_eq h (fun p => by dsimp only [fReflTransE])

lemma pr_fTransE : Primrec (fun p : (ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
    fTransE p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) := by
  let D := (ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))
  have hk : Primrec (fun p : D => p.1.1) := Primrec.fst.comp Primrec.fst
  have har : Primrec (fun p : D => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hoff : Primrec (fun p : D => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hs1 : Primrec (fun p : D => p.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hu1 : Primrec (fun p : D => p.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hs2 : Primrec (fun p : D => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hu2 : Primrec (fun p : D => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hark := Primrec.nat_add.comp har hk
  have hoffk := Primrec.nat_add.comp hoff hk
  have hbase :=
    let D1 := D × ℕ
    let p0 : Primrec (fun q : D1 => q.1) := Primrec.fst
    let hb : Primrec (fun q : D1 => q.2) := Primrec.snd
    let hk' := hk.comp p0
    let hark' := hark.comp p0
    let hoffk' := hoffk.comp p0
    let hs1' := hs1.comp p0
    let hu1' := hu1.comp p0
    let hark1 := Primrec.nat_add.comp hark' (Primrec.const 1)
    let hoffk1 := Primrec.nat_add.comp hoffk' (Primrec.const 1)
    pr_fAndList.comp hark (primrec_list_map (primrec_list_range.comp hk) (Primrec.to₂
      (pr_fAllSing.comp hark' (pr_fImp.comp
        (pr_fDirectE.comp ((hk'.pair (hark1.pair hoffk1)).pair
          ((hs1'.pair (Primrec.nat_add.comp (Primrec.nat_add.comp hu1' hk') (Primrec.const 1))).pair (hb.pair (Primrec.const 0)))))
        (pr_fSub.comp (hark1.pair ((Primrec.const 0).pair
          (Primrec.nat_add.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hk' (Primrec.const 1)) hb) (Primrec.const 1)))))))))
  have h := pr_fAllN.comp hk (pr_fImp.comp
    (pr_fAnd.comp hbase (pr_fClosedE.comp (hk.pair (hark.pair hoffk))))
    (pr_fSub.comp (hark.pair ((Primrec.nat_add.comp hu2 hk).pair (Primrec.nat_sub.comp (Primrec.nat_sub.comp hk (Primrec.const 1)) hs2)))))
  exact Primrec.of_eq h (fun p => by dsimp only [fTransE])

lemma pr_fInD : Primrec (fun p : (ℕ × ℕ × ℕ) × (List RawAtom × ℕ × List (ℕ × ℕ)) =>
    fInD p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) := by
  let D0 := (ℕ × ℕ × ℕ) × (List RawAtom × ℕ × List (ℕ × ℕ))
  have hk0 : Primrec (fun p : D0 => p.1.1) := Primrec.fst.comp Primrec.fst
  have har0 : Primrec (fun p : D0 => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hoff0 : Primrec (fun p : D0 => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hatoms0 : Primrec (fun p : D0 => p.2.1) := Primrec.fst.comp Primrec.snd
  have hrel0 : Primrec (fun p : D0 => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hvals0 : Primrec (fun p : D0 => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  let D1 := D0 × ℕ
  have p0 : Primrec (fun q : D1 => q.1) := Primrec.fst
  have haIdx : Primrec (fun q : D1 => q.2) := Primrec.snd
  have hk := hk0.comp p0
  have har := har0.comp p0
  have hoff := hoff0.comp p0
  have hat := hatoms0.comp p0
  have hrel := hrel0.comp p0
  have hvals := hvals0.comp p0
  have hra := (pr_getD (0, [])).comp hat haIdx
  have hcond : Primrec (fun q : D1 =>
      decide ((q.1.2.1.getD q.2 (0, [])).1 = q.1.2.2.1 ∧
        (q.1.2.1.getD q.2 (0, [])).2.length = q.1.2.2.2.length ∧
        (List.range q.1.2.2.2.length).all (fun j =>
          decide ((q.1.2.1.getD q.2 (0, [])).2.getD j 0 = (q.1.2.2.2.getD j (0, 0)).1)))) := by
    have h1 := pr_eq_b.comp (Primrec.fst.comp hra) hrel
    have h2 := pr_eq_b.comp (Primrec.list_length.comp (Primrec.snd.comp hra)) (Primrec.list_length.comp hvals)
    let D2 := D1 × ℕ
    have p1 : Primrec (fun q : D2 => q.1) := Primrec.fst
    have hj : Primrec (fun q : D2 => q.2) := Primrec.snd
    have h3 := pr_list_all (primrec_list_range.comp (Primrec.list_length.comp hvals)) (Primrec.to₂
      (pr_eq_b.comp (primrec_getD0.comp (Primrec.snd.comp (hra.comp p1)) hj)
        (Primrec.fst.comp ((pr_getD (0, 0)).comp (hvals.comp p1) hj))))
    refine Primrec.of_eq (pr_and_b.comp h1 (pr_and_b.comp h2 h3)) ?_
    intro q; apply Bool.eq_iff_iff.mpr; simp [Bool.and_eq_true, decide_eq_true_eq]
  have har1 := Primrec.nat_add.comp har (Primrec.const 1)
  have hoff1 := Primrec.nat_add.comp hoff (Primrec.const 1)
  have hthen :=
    let D2 := D1 × (ℕ × ℕ)
    let p1 : Primrec (fun q : D2 => q.1) := Primrec.fst
    let hp : Primrec (fun q : D2 => q.2) := Primrec.snd
    pr_fExSing.comp har (pr_fAnd.comp
      (pr_fSub.comp (har1.pair ((Primrec.const 0).pair (Primrec.nat_add.comp hoff1 (pr_idxDAtom.comp hk haIdx)))))
      (pr_fAndList.comp har1 (primrec_list_map hvals (Primrec.to₂
        (pr_fBirthOf.comp (((hk.comp p1).pair ((har1.comp p1).pair (hoff1.comp p1))).pair
          ((Primrec.fst.comp hp).pair ((Primrec.nat_add.comp (Primrec.snd.comp hp) (Primrec.const 1)).pair (Primrec.const 0)))))))))
  have hbody1 := pr_ite_bool hcond hthen (pr_fFalse.comp har)
  have h := pr_fOrList.comp har0 (primrec_list_map (primrec_list_range.comp (Primrec.list_length.comp hatoms0)) (Primrec.to₂ hbody1))
  exact Primrec.of_eq h (fun p => by dsimp only [fInD])

lemma pr_fInF : Primrec (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((List RawRule × List (ℕ × ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × List (ℕ × ℕ)))) =>
    fInF p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.1.1 p.2.2.1.2 p.2.2.2.1 p.2.2.2.2) := by
  let D0 := ((ℕ × ℕ) × (ℕ × ℕ)) × ((List RawRule × List (ℕ × ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × List (ℕ × ℕ))))
  have hk0 : Primrec (fun p : D0 => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hnA0 : Primrec (fun p : D0 => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have har0 : Primrec (fun p : D0 => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hoff0 : Primrec (fun p : D0 => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hrules0 : Primrec (fun p : D0 => p.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hfirs0 : Primrec (fun p : D0 => p.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hevS0 : Primrec (fun p : D0 => p.2.2.1.1) := Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hevU0 : Primrec (fun p : D0 => p.2.2.1.2) := Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hrel0 : Primrec (fun p : D0 => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hvals0 : Primrec (fun p : D0 => p.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  let D1 := D0 × ℕ
  have p0 : Primrec (fun q : D1 => q.1) := Primrec.fst
  have hfIdx : Primrec (fun q : D1 => q.2) := Primrec.snd
  have hk := hk0.comp p0
  have hnA := hnA0.comp p0
  have har := har0.comp p0
  have hoff := hoff0.comp p0
  have hrules := hrules0.comp p0
  have hfirs := hfirs0.comp p0
  have hevS := hevS0.comp p0
  have hevU := hevU0.comp p0
  have hrel := hrel0.comp p0
  have hvals := hvals0.comp p0
  have hf := (pr_getD (0, 0, [])).comp hfirs hfIdx
  have hr := (pr_getD ([], [])).comp hrules (Primrec.fst.comp (Primrec.snd.comp hf))
  have hhv := pr_rHeadVars.comp hr
  have hcond_any :=
    let D2 := D1 × RawAtom
    let p1 : Primrec (fun q : D2 => q.1) := Primrec.fst
    let hb : Primrec (fun q : D2 => q.2) := Primrec.snd
    let h1 := pr_eq_b.comp (Primrec.fst.comp hb) (hrel.comp p1)
    let h2 := pr_eq_b.comp (Primrec.list_length.comp (Primrec.snd.comp hb)) (Primrec.list_length.comp (hvals.comp p1))
    let D3 := D2 × ℕ
    let p2 : Primrec (fun q : D3 => q.1) := Primrec.fst
    let p1' : Primrec (fun q : D3 => q.1.1) := p1.comp p2
    let hj : Primrec (fun q : D3 => q.2) := Primrec.snd
    let h3 := pr_list_all (primrec_list_range.comp (Primrec.list_length.comp (hvals.comp p1))) (Primrec.to₂
      (pr_eq_b.comp
        (primrec_getD0.comp (Primrec.snd.comp (Primrec.snd.comp (hf.comp p1')))
          (pr_idxOfNat.comp (hhv.comp p1')
            (primrec_getD0.comp (Primrec.snd.comp (hb.comp p2)) hj)))
        (Primrec.fst.comp ((pr_getD (0, 0)).comp (hvals.comp p1') hj))))
    pr_list_any (Primrec.snd.comp hr) (Primrec.to₂ (pr_and_b.comp h1 (pr_and_b.comp h2 h3)))
  have hcond : Primrec (fun q : D1 =>
      decide ((q.1.2.1.2.getD q.2 (0, 0, [])).1 = q.1.2.2.1.1 ∧
      (q.1.2.1.1.getD (q.1.2.1.2.getD q.2 (0, 0, [])).2.1 ([], [])).2.any (fun b =>
        decide (b.1 = q.1.2.2.2.1 ∧ b.2.length = q.1.2.2.2.2.length ∧
          (List.range q.1.2.2.2.2.length).all (fun j =>
            decide ((q.1.2.1.2.getD q.2 (0, 0, [])).2.2.getD
              (idxOfNat (rHeadVars (q.1.2.1.1.getD (q.1.2.1.2.getD q.2 (0, 0, [])).2.1 ([], []))) (b.2.getD j 0)) 0 =
              (q.1.2.2.2.2.getD j (0, 0)).1)))) = true)) :=
    Primrec.of_eq (pr_and_b.comp (pr_eq_b.comp (Primrec.fst.comp hf) hevS) hcond_any)
      (fun q => by
        apply Bool.eq_iff_iff.mpr
        simp [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true])
  have har1 := Primrec.nat_add.comp har (Primrec.const 1)
  have hoff1 := Primrec.nat_add.comp hoff (Primrec.const 1)
  have hthen :=
    let D2 := D1 × (ℕ × ℕ)
    let p1 : Primrec (fun q : D2 => q.1) := Primrec.fst
    let hp : Primrec (fun q : D2 => q.2) := Primrec.snd
    pr_fExSing.comp har (pr_fAnd.comp
      (pr_fBirthOf.comp ((hk.pair (har1.pair hoff1)).pair (hevS.pair ((Primrec.nat_add.comp hevU (Primrec.const 1)).pair (Primrec.const 0)))))
      (pr_fAnd.comp
        (pr_fSub.comp (har1.pair ((Primrec.const 0).pair (Primrec.nat_add.comp hoff1 (pr_idxFire.comp (hk.pair (hnA.pair hfIdx)))))))
        (pr_fAndList.comp har1 (primrec_list_map hvals (Primrec.to₂
          (pr_fBirthOf.comp (((hk.comp p1).pair ((har1.comp p1).pair (hoff1.comp p1))).pair
            ((Primrec.fst.comp hp).pair ((Primrec.nat_add.comp (Primrec.snd.comp hp) (Primrec.const 1)).pair (Primrec.const 0))))))))))
  have hbody1 := pr_ite_bool hcond hthen (pr_fFalse.comp har)
  have h := pr_fOrList.comp har0 (primrec_list_map (primrec_list_range.comp (Primrec.list_length.comp hfirs0)) (Primrec.to₂ hbody1))
  exact Primrec.of_eq h (fun p => by dsimp only [fInF])

lemma pr_fEvCond : Primrec (fun p : (ℕ × ℕ × ℕ) × (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) =>
    fEvCond p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1.1 p.2.2.1.2 p.2.2.2.1 p.2.2.2.2) := by
  let D := (ℕ × ℕ × ℕ) × (ℕ × ((ℕ × ℕ) × (ℕ × ℕ)))
  have hk : Primrec (fun p : D => p.1.1) := Primrec.fst.comp Primrec.fst
  have har : Primrec (fun p : D => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hoff : Primrec (fun p : D => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hmode : Primrec (fun p : D => p.2.1) := Primrec.fst.comp Primrec.snd
  have hcur : Primrec (fun p : D => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hev : Primrec (fun p : D => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  refine Primrec.of_eq (pr_nat_cases hmode (pr_fTrue.comp har) (Primrec.to₂
    (pr_nat_cases Primrec.snd
      (pr_fTransE.comp (((hk.comp Primrec.fst).pair ((har.comp Primrec.fst).pair (hoff.comp Primrec.fst))).pair
        ((hev.comp Primrec.fst).pair (hcur.comp Primrec.fst))))
      (Primrec.to₂ (pr_fNeg.comp (pr_fReflTransE.comp
        (((hk.comp (Primrec.fst.comp Primrec.fst)).pair
          ((har.comp (Primrec.fst.comp Primrec.fst)).pair (hoff.comp (Primrec.fst.comp Primrec.fst)))).pair
        ((hcur.comp (Primrec.fst.comp Primrec.fst)).pair (hev.comp (Primrec.fst.comp Primrec.fst)))))))))) ?_
  rintro ⟨⟨k, ar, off⟩, mode, ⟨curS, curU⟩, ⟨evS, evU⟩⟩
  match mode with | 0 | 1 | _ + 2 => rfl

lemma pr_fInInst : Primrec (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × (ℕ × ℕ)) × ((List RawAtom × List RawRule × List (ℕ × ℕ × List ℕ)) × (ℕ × List (ℕ × ℕ)))) =>
    fInInst p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2.1.1 p.2.2.1.2.1 p.2.2.1.2.2 p.2.2.2.1 p.2.2.2.2) := by
  let D := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × (ℕ × ℕ)) × ((List RawAtom × List RawRule × List (ℕ × ℕ × List ℕ)) × (ℕ × List (ℕ × ℕ))))
  have hk : Primrec (fun p : D => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hnA : Primrec (fun p : D => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have har : Primrec (fun p : D => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hoff : Primrec (fun p : D => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hmode : Primrec (fun p : D => p.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hcurS : Primrec (fun p : D => p.2.1.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hcurU : Primrec (fun p : D => p.2.1.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hatoms : Primrec (fun p : D => p.2.2.1.1) := Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hrules : Primrec (fun p : D => p.2.2.1.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have hfirs : Primrec (fun p : D => p.2.2.1.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have hrel : Primrec (fun p : D => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hvals : Primrec (fun p : D => p.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  let D1 := D × ℕ
  have p0 : Primrec (fun q : D1 => q.1) := Primrec.fst
  have hevS : Primrec (fun q : D1 => q.2) := Primrec.snd
  have hk' := hk.comp p0
  have hnA' := hnA.comp p0
  have har' := har.comp p0
  have hoff' := hoff.comp p0
  have har1 := Primrec.nat_add.comp har' (Primrec.const 1)
  have hoff1 := Primrec.nat_add.comp hoff' (Primrec.const 1)
  have hvals' :=
    let D2 := D1 × (ℕ × ℕ)
    let hp : Primrec (fun q : D2 => q.2) := Primrec.snd
    primrec_list_map (hvals.comp p0)
      (Primrec.to₂ ((Primrec.fst.comp hp).pair (Primrec.nat_add.comp (Primrec.snd.comp hp) (Primrec.const 1))))
  have hbody1 := pr_fExSing.comp har' (pr_fAnd.comp
    (pr_fBorn.comp ((hk'.pair (har1.pair hoff1)).pair (hevS.pair (Primrec.const 0))))
    (pr_fAnd.comp
      (pr_fSub.comp (har1.pair ((Primrec.const 0).pair (Primrec.nat_add.comp hoff1 (pr_idxKind.comp hk' hevS)))))
      (pr_fAnd.comp
        (pr_fEvCond.comp ((hk'.pair (har1.pair hoff1)).pair
          ((hmode.comp p0).pair (((hcurS.comp p0).pair (Primrec.nat_add.comp (hcurU.comp p0) (Primrec.const 1))).pair (hevS.pair (Primrec.const 0))))))
        (pr_fInF.comp (((hk'.pair hnA').pair (har1.pair hoff1)).pair
          (((hrules.comp p0).pair (hfirs.comp p0)).pair
            ((hevS.pair (Primrec.const 0)).pair ((hrel.comp p0).pair hvals'))))))))
  have h := pr_fOr.comp
    (pr_fInD.comp ((hk.pair (har.pair hoff)).pair (hatoms.pair (hrel.pair hvals))))
    (pr_fOrList.comp har (primrec_list_map (primrec_list_range.comp hk) (Primrec.to₂ hbody1)))
  exact Primrec.of_eq h (fun p => by dsimp only [fInInst])

lemma pr_fOccInU : Primrec (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ((List RawAtom × List (ℕ × ℕ × List ℕ)) × (ℕ × ℕ))) =>
    fOccInU p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.1.1 p.2.2.1.2 p.2.2.2.1 p.2.2.2.2) := by
  let D := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ((List RawAtom × List (ℕ × ℕ × List ℕ)) × (ℕ × ℕ)))
  have hk : Primrec (fun p : D => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hnA : Primrec (fun p : D => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have har : Primrec (fun p : D => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hoff : Primrec (fun p : D => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hcurS : Primrec (fun p : D => p.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hcurU : Primrec (fun p : D => p.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hatoms : Primrec (fun p : D => p.2.2.1.1) := Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hfirs : Primrec (fun p : D => p.2.2.1.2) := Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hvalS : Primrec (fun p : D => p.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hvalU : Primrec (fun p : D => p.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have har1 := Primrec.nat_add.comp har (Primrec.const 1)
  have hoff1 := Primrec.nat_add.comp hoff (Primrec.const 1)
  have hleft :=
    let D1 := D × ℕ
    let p0 : Primrec (fun q : D1 => q.1) := Primrec.fst
    let haIdx : Primrec (fun q : D1 => q.2) := Primrec.snd
    pr_fExSing.comp har (pr_fAnd.comp
      (pr_fBirthOf.comp ((hk.pair (har1.pair hoff1)).pair (hvalS.pair ((Primrec.nat_add.comp hvalU (Primrec.const 1)).pair (Primrec.const 0)))))
      (pr_fOrList.comp har1 (primrec_list_map (primrec_list_range.comp (Primrec.list_length.comp hatoms)) (Primrec.to₂
        (pr_ite_bool (pr_memNat.comp (Primrec.snd.comp ((pr_getD (0, [])).comp (hatoms.comp p0) haIdx)) (hvalS.comp p0))
          (pr_fSub.comp ((har1.comp p0).pair ((Primrec.const 0).pair
            (Primrec.nat_add.comp (hoff1.comp p0) (pr_idxDAtom.comp (hk.comp p0) haIdx)))))
          (pr_fFalse.comp (har1.comp p0)))))))
  have hright :=
    let D1 := D × ℕ
    let p0 : Primrec (fun q : D1 => q.1) := Primrec.fst
    let hevS : Primrec (fun q : D1 => q.2) := Primrec.snd
    let hk' := hk.comp p0
    let hnA' := hnA.comp p0
    let har' := har.comp p0
    let hoff' := hoff.comp p0
    let har1' := Primrec.nat_add.comp har' (Primrec.const 1)
    let hoff1' := Primrec.nat_add.comp hoff' (Primrec.const 1)
    let har2' := Primrec.nat_add.comp har' (Primrec.const 2)
    let hoff2' := Primrec.nat_add.comp hoff' (Primrec.const 2)
    let hvalS' := hvalS.comp p0
    let hvalU' := hvalU.comp p0
    let hfirs' := hfirs.comp p0
    let horF :=
      let D2 := D1 × ℕ
      let p1 : Primrec (fun q : D2 => q.1) := Primrec.fst
      let hfIdx : Primrec (fun q : D2 => q.2) := Primrec.snd
      let hf := (pr_getD (0, 0, [])).comp (hfirs'.comp p1) hfIdx
      pr_fOrList.comp har2' (primrec_list_map (primrec_list_range.comp (Primrec.list_length.comp hfirs')) (Primrec.to₂
        (pr_ite_eq_and_bool (Primrec.fst.comp hf) (hevS.comp p1)
          (pr_memNat.comp (Primrec.snd.comp (Primrec.snd.comp hf)) (hvalS'.comp p1))
          (pr_fSub.comp ((har2'.comp p1).pair ((Primrec.const 0).pair
            (Primrec.nat_add.comp (hoff2'.comp p1)
              (pr_idxFire.comp ((hk'.comp p1).pair ((hnA'.comp p1).pair hfIdx)))))))
          (pr_fFalse.comp (har2'.comp p1)))))
    pr_fOrList.comp har (primrec_list_map (primrec_list_range.comp hk) (Primrec.to₂
      (pr_fExSing.comp har' (pr_fAnd.comp
        (pr_fBorn.comp ((hk'.pair (har1'.pair hoff1')).pair (hevS.pair (Primrec.const 0))))
        (pr_fAnd.comp
          (pr_fSub.comp (har1'.pair ((Primrec.const 0).pair (Primrec.nat_add.comp hoff1' (pr_idxKind.comp hk' hevS)))))
          (pr_fAnd.comp
            (pr_fNeg.comp (pr_fReflTransE.comp ((hk'.pair (har1'.pair hoff1')).pair
              (((hcurS.comp p0).pair (Primrec.nat_add.comp (hcurU.comp p0) (Primrec.const 1))).pair (hevS.pair (Primrec.const 0))))))
            (pr_fExSing.comp har1' (pr_fAnd.comp
              (pr_fBirthOf.comp ((hk'.pair (har2'.pair hoff2')).pair (hevS.pair ((Primrec.const 1).pair (Primrec.const 0)))))
              (pr_fAnd.comp
                (pr_fBirthOf.comp ((hk'.pair (har2'.pair hoff2')).pair (hvalS'.pair ((Primrec.nat_add.comp hvalU' (Primrec.const 2)).pair (Primrec.const 0)))))
                horF)))))))))
  exact Primrec.of_eq (pr_fOr.comp hleft hright) (fun p => by dsimp only [fOccInU])

lemma pr_fValidStruct : Primrec₂ fValidStruct := by
  change Primrec (fun p : ℕ × RawRuleSet => fValidStruct p.1 p.2)
  let D0 := ℕ × RawRuleSet
  have hk : Primrec (fun p : D0 => p.1) := Primrec.fst
  have hraw : Primrec (fun p : D0 => p.2) := Primrec.snd
  have hatoms := pr_allRawAtoms.comp hk (Primrec.fst.comp hraw)
  have hfirs := pr_allRawFirings.comp hk (Primrec.snd.comp hraw)
  have hnA := Primrec.list_length.comp hatoms
  have har := pr_baseArity.comp hk hraw
  have hc1 :=
    let D1 := D0 × ℕ
    let hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
    let har1 : Primrec (fun q : D1 => baseArity q.1.1 q.1.2) := har.comp Primrec.fst
    let har1p := Primrec.nat_add.comp har1 (Primrec.const 1)
    let hs : Primrec (fun q : D1 => q.2) := Primrec.snd
    pr_fAndList.comp har (primrec_list_map (primrec_list_range.comp hk) (Primrec.to₂
      (pr_fAllSing.comp har1 (pr_fImp.comp (pr_fIsRoot.comp har1p (Primrec.const 0))
        (pr_fNeg.comp (pr_fSub.comp (har1p.pair ((Primrec.const 0).pair
          (Primrec.nat_add.comp (Primrec.const 1) (pr_idxKeep.comp hk1 hs))))))))))
  have hc2 :=
    let D1 := D0 × ℕ
    let hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
    let har1 : Primrec (fun q : D1 => baseArity q.1.1 q.1.2) := har.comp Primrec.fst
    let hs : Primrec (fun q : D1 => q.2) := Primrec.snd
    pr_fAndList.comp har (primrec_list_map (primrec_list_range.comp hk) (Primrec.to₂
      (pr_fSub.comp (har1.pair ((pr_idxKeep.comp hk1 hs).pair hs)))))
  have hc3 :=
    let D1 := D0 × ℕ
    let hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
    let har1 : Primrec (fun q : D1 => baseArity q.1.1 q.1.2) := har.comp Primrec.fst
    let har1p := Primrec.nat_add.comp har1 (Primrec.const 1)
    let hs : Primrec (fun q : D1 => q.2) := Primrec.snd
    let hkp := Primrec.nat_add.comp (Primrec.const 1) (pr_idxKeep.comp hk1 hs)
    let hpr := Primrec.nat_add.comp (Primrec.const 1) hs
    let hkd := Primrec.nat_add.comp (Primrec.const 1) (pr_idxKind.comp hk1 hs)
    pr_fAndList.comp har (primrec_list_map (primrec_list_range.comp hk) (Primrec.to₂
      (pr_fAllSing.comp har1 (pr_fAnd.comp
        (pr_fImp.comp (pr_fSucc0.comp (har1p.pair ((Primrec.const 0).pair hkp)))
          (pr_fAnd.comp (pr_fSub.comp (har1p.pair ((Primrec.const 0).pair hpr)))
            (pr_fIff.comp (pr_fSub.comp (har1p.pair ((Primrec.const 0).pair hkd)))
              (pr_fSucc0.comp (har1p.pair ((Primrec.const 0).pair hkd))))))
        (pr_fImp.comp (pr_fSucc1.comp (har1p.pair ((Primrec.const 0).pair hkp)))
          (pr_fAnd.comp (pr_fSub.comp (har1p.pair ((Primrec.const 0).pair hpr)))
            (pr_fIff.comp (pr_fSub.comp (har1p.pair ((Primrec.const 0).pair hkd)))
              (pr_fSucc1.comp (har1p.pair ((Primrec.const 0).pair hkd))))))))))
  have hc4 :=
    let D1 := D0 × ℕ
    let hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
    let har1 : Primrec (fun q : D1 => baseArity q.1.1 q.1.2) := har.comp Primrec.fst
    let hat1 := hatoms.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
    let haIdx : Primrec (fun q : D1 => q.2) := Primrec.snd
    let hda := pr_idxDAtom.comp hk1 haIdx
    let D2 := D1 × ℕ
    let hk2 : Primrec (fun q : D2 => q.1.1.1) := hk1.comp Primrec.fst
    let har2 := har1.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
    let hda2 := hda.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
    let hs2 : Primrec (fun q : D2 => q.2) := Primrec.snd
    let hinner := pr_fAndList.comp har1 (primrec_list_map
      (Primrec.snd.comp ((pr_getD (0, [])).comp hat1 haIdx)) (Primrec.to₂
        (pr_fAnd.comp
          (pr_fSub.comp (har2.pair (hda2.pair hs2)))
          (pr_fDisjoint.comp (har2.pair (hda2.pair (pr_idxKind.comp hk2 hs2)))))))
    pr_fAndList.comp har (primrec_list_map (primrec_list_range.comp hnA) (Primrec.to₂ hinner))
  have hc5 :=
    let D1 := D0 × ℕ
    let hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
    let D2 := D1 × ℕ
    let hk2 : Primrec (fun q : D2 => q.1.1.1) := hk1.comp Primrec.fst
    let har2 := har.comp (Primrec.fst.comp (Primrec.fst : Primrec (fun q : D2 => q.1)))
    let hs1 : Primrec (fun q : D2 => q.1.2) := Primrec.snd.comp Primrec.fst
    let hs2 : Primrec (fun q : D2 => q.2) := Primrec.snd
    let hed := pr_idxEdge.comp (hk2.pair (hs1.pair hs2))
    let hinner := primrec_list_map (primrec_list_range.comp hk1) (Primrec.to₂
      (pr_fAnd.comp (pr_fSub.comp (har2.pair (hed.pair hs1)))
        (pr_fAnd.comp (pr_fSub.comp (har2.pair (hed.pair (pr_idxKind.comp hk2 hs1))))
          (pr_fAnd.comp (pr_fSub.comp (har2.pair (hed.pair hs2)))
            (pr_fSub.comp (har2.pair (hed.pair (pr_idxKind.comp hk2 hs2))))))))
    pr_fAndList.comp har (pr_list_flatMap (primrec_list_range.comp hk) (Primrec.to₂ hinner))
  have hc6 :=
    let D1 := D0 × ℕ
    let hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
    let hnA1 := hnA.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
    let har1 := har.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
    let hfirs1 := hfirs.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
    let hfIdx : Primrec (fun q : D1 => q.2) := Primrec.snd
    let hf := (pr_getD (0, 0, [])).comp hfirs1 hfIdx
    let hfi := pr_idxFire.comp (hk1.pair (hnA1.pair hfIdx))
    let D2 := D1 × ℕ
    let hk2 := hk1.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
    let har2 := har1.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
    let hfi2 := hfi.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
    let hs2 : Primrec (fun q : D2 => q.2) := Primrec.snd
    let hinner := pr_fAnd.comp (pr_fSub.comp (har1.pair (hfi.pair (Primrec.fst.comp hf))))
      (pr_fAnd.comp (pr_fSub.comp (har1.pair (hfi.pair (pr_idxKind.comp hk1 (Primrec.fst.comp hf)))))
        (pr_fAndList.comp har1 (primrec_list_map (Primrec.snd.comp (Primrec.snd.comp hf)) (Primrec.to₂
          (pr_fAnd.comp
            (pr_fSub.comp (har2.pair (hfi2.pair hs2)))
            (pr_fDisjoint.comp (har2.pair (hfi2.pair (pr_idxKind.comp hk2 hs2)))))))))
    pr_fAndList.comp har (primrec_list_map (primrec_list_range.comp (Primrec.list_length.comp hfirs)) (Primrec.to₂ hinner))
  have hc7 :=
    let D1 := D0 × ℕ
    let hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
    let har1 := har.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
    let haIdx : Primrec (fun q : D1 => q.2) := Primrec.snd
    pr_fAndList.comp har (primrec_list_map (primrec_list_range.comp hnA) (Primrec.to₂
      (pr_fFinite.comp har1 (pr_idxDAtom.comp hk1 haIdx))))
  have h := pr_fAndList.comp har
    (Primrec.list_cons.comp hc1 (Primrec.list_cons.comp hc2 (Primrec.list_cons.comp hc3
      (Primrec.list_cons.comp hc4 (Primrec.list_cons.comp hc5 (Primrec.list_cons.comp hc6
        (Primrec.list_cons.comp hc7 (Primrec.const ([] : List S2SProg)))))))))
  exact Primrec.of_eq h (fun p => by dsimp only [fValidStruct, idxPres])

lemma pr_fValidEv : Primrec₂ fValidEv := by
  change Primrec (fun p : ℕ × RawRuleSet => fValidEv p.1 p.2)
  let D0 := ℕ × RawRuleSet
  have hk : Primrec (fun p : D0 => p.1) := Primrec.fst
  have hraw : Primrec (fun p : D0 => p.2) := Primrec.snd
  have hfirs := pr_allRawFirings.comp hk (Primrec.snd.comp hraw)
  have hnA := pr_nAtoms.comp hk hraw
  have har := pr_baseArity.comp hk hraw
  have hc8 :=
    let D1 := D0 × ℕ
    let hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
    let har1 := har.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
    let har1p := Primrec.nat_add.comp har1 (Primrec.const 1)
    let har2p := Primrec.nat_add.comp har1 (Primrec.const 2)
    let hs : Primrec (fun q : D1 => q.2) := Primrec.snd
    pr_fOrList.comp har (primrec_list_map (primrec_list_range.comp hk) (Primrec.to₂
      (pr_fEx.comp (pr_fAnd.comp
        (pr_fAllSing.comp har1p (pr_fIff.comp (pr_fSub.comp (har2p.pair ((Primrec.const 0).pair (Primrec.const 1))))
          (pr_fAnd.comp (pr_fBorn.comp ((hk1.pair (har2p.pair (Primrec.const 2))).pair (hs.pair (Primrec.const 0))))
            (pr_fSub.comp (har2p.pair ((Primrec.const 0).pair (Primrec.nat_add.comp (Primrec.const 2) (pr_idxKind.comp hk1 hs))))))))
        (pr_fInfinite.comp har1p (Primrec.const 0))))))
  have hc9 :=
    let D1 := D0 × ℕ
    let hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
    let hnA1 := hnA.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
    let hfirs1 := hfirs.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
    let har1 := har.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
    let har1p := Primrec.nat_add.comp har1 (Primrec.const 1)
    let har2p := Primrec.nat_add.comp har1 (Primrec.const 2)
    let har3p := Primrec.nat_add.comp har1 (Primrec.const 3)
    let hs : Primrec (fun q : D1 => q.2) := Primrec.snd
    let hex_part :=
      let D2 := D1 × ℕ
      let hk2 := hk1.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
      let hnA2 := hnA1.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
      let hfirs2 := hfirs1.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
      let har2p2 := har2p.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
      let hs2 := hs.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
      let hfIdx : Primrec (fun q : D2 => q.2) := Primrec.snd
      pr_fExSing.comp har1p (pr_fOrList.comp har2p
        (primrec_list_map (primrec_list_range.comp (Primrec.list_length.comp hfirs1)) (Primrec.to₂
          (pr_ite_eq (Primrec.fst.comp ((pr_getD (0, 0, [])).comp hfirs2 hfIdx)) hs2
            (pr_fAnd.comp
              (pr_fBirthOf.comp ((hk2.pair (har2p2.pair (Primrec.const 2))).pair (hs2.pair ((Primrec.const 1).pair (Primrec.const 0)))))
              (pr_fSub.comp (har2p2.pair ((Primrec.const 0).pair
                (Primrec.nat_add.comp (Primrec.const 2) (pr_idxFire.comp (hk2.pair (hnA2.pair hfIdx))))))))
            (pr_fFalse.comp har2p2)))))
    let hun_part :=
      let D2 := D1 × ℕ
      let hfirs2 := hfirs1.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
      let D3 := D2 × ℕ
      let hbase : Primrec (fun q : D3 => q.1.1) := Primrec.fst.comp Primrec.fst
      let hk3 := hk1.comp hbase
      let hnA3 := hnA1.comp hbase
      let hfirs3 := hfirs1.comp hbase
      let har3p3 := har3p.comp hbase
      let hs3 := hs.comp hbase
      let hf1 : Primrec (fun q : D3 => q.1.2) := Primrec.snd.comp Primrec.fst
      let hf2 : Primrec (fun q : D3 => q.2) := Primrec.snd
      let hconcl := pr_ite_eq hf1 hf2
        (pr_fSub.comp (har3p3.pair ((Primrec.const 1).pair (Primrec.const 0))))
        (pr_fFalse.comp har3p3)
      let hthen := pr_fImp.comp
        (pr_fAnd.comp (pr_fBirthOf.comp ((hk3.pair (har3p3.pair (Primrec.const 3))).pair (hs3.pair ((Primrec.const 2).pair (Primrec.const 1)))))
          (pr_fAnd.comp (pr_fBirthOf.comp ((hk3.pair (har3p3.pair (Primrec.const 3))).pair (hs3.pair ((Primrec.const 2).pair (Primrec.const 0)))))
            (pr_fAnd.comp
              (pr_fSub.comp (har3p3.pair ((Primrec.const 1).pair (Primrec.nat_add.comp (Primrec.const 3) (pr_idxFire.comp (hk3.pair (hnA3.pair hf1)))))))
              (pr_fSub.comp (har3p3.pair ((Primrec.const 0).pair (Primrec.nat_add.comp (Primrec.const 3) (pr_idxFire.comp (hk3.pair (hnA3.pair hf2))))))))))
        hconcl
      let hbody3 := pr_ite_and_eq
        (Primrec.fst.comp ((pr_getD (0, 0, [])).comp hfirs3 hf1)) hs3
        (Primrec.fst.comp ((pr_getD (0, 0, [])).comp hfirs3 hf2)) hs3
        hthen (pr_fTrue.comp har3p3)
      pr_fAllSing.comp har1p (pr_fAllSing.comp har2p (pr_fAndList.comp har3p
        (pr_list_flatMap (primrec_list_range.comp (Primrec.list_length.comp hfirs1)) (Primrec.to₂
          (primrec_list_map (primrec_list_range.comp (Primrec.list_length.comp hfirs2)) (Primrec.to₂ hbody3))))))
    pr_fAndList.comp har (primrec_list_map (primrec_list_range.comp hk) (Primrec.to₂
      (pr_fAllSing.comp har1 (pr_fImp.comp
        (pr_fAnd.comp (pr_fBorn.comp ((hk1.pair (har1p.pair (Primrec.const 1))).pair (hs.pair (Primrec.const 0))))
          (pr_fSub.comp (har1p.pair ((Primrec.const 0).pair (Primrec.nat_add.comp (Primrec.const 1) (pr_idxKind.comp hk1 hs))))))
        (pr_fAnd.comp hex_part hun_part)))))
  have hc10 :=
    let D1 := D0 × ℕ
    let hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
    let har1 := har.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
    let har1p := Primrec.nat_add.comp har1 (Primrec.const 1)
    let hs : Primrec (fun q : D1 => q.2) := Primrec.snd
    pr_fAndList.comp har (primrec_list_map (primrec_list_range.comp hk) (Primrec.to₂
      (pr_fAllSing.comp har1 (pr_fImp.comp
        (pr_fAnd.comp (pr_fBorn.comp ((hk1.pair (har1p.pair (Primrec.const 1))).pair (hs.pair (Primrec.const 0))))
          (pr_fSub.comp (har1p.pair ((Primrec.const 0).pair (Primrec.nat_add.comp (Primrec.const 1) (pr_idxKind.comp hk1 hs))))))
        (pr_fNeg.comp (pr_fTransE.comp ((hk1.pair (har1p.pair (Primrec.const 1))).pair ((hs.pair (Primrec.const 0)).pair (hs.pair (Primrec.const 0))))))))))
  have hc11 :=
    let D1 := D0 × ℕ
    let hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
    let har1 := har.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
    let har1p := Primrec.nat_add.comp har1 (Primrec.const 1)
    let hs : Primrec (fun q : D1 => q.2) := Primrec.snd
    let D2 := D1 × ℕ
    let hk2 := hk1.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
    let har2 := har1.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
    let har2p := Primrec.nat_add.comp har2 (Primrec.const 2)
    let har3p := Primrec.nat_add.comp har2 (Primrec.const 3)
    let hs2 := hs.comp (Primrec.fst : Primrec (fun q : D2 => q.1))
    let hs' : Primrec (fun q : D2 => q.2) := Primrec.snd
    let hinner := pr_fAndList.comp har1p (primrec_list_map (primrec_list_range.comp hk1) (Primrec.to₂
      (pr_fEx.comp (pr_fAnd.comp
        (pr_fAllSing.comp har2p (pr_fIff.comp (pr_fSub.comp (har3p.pair ((Primrec.const 0).pair (Primrec.const 1))))
          (pr_fAnd.comp (pr_fBorn.comp ((hk2.pair (har3p.pair (Primrec.const 3))).pair (hs'.pair (Primrec.const 0))))
            (pr_fAnd.comp (pr_fSub.comp (har3p.pair ((Primrec.const 0).pair (Primrec.nat_add.comp (Primrec.const 3) (pr_idxKind.comp hk2 hs')))))
              (pr_fTransE.comp ((hk2.pair (har3p.pair (Primrec.const 3))).pair ((hs'.pair (Primrec.const 0)).pair (hs2.pair (Primrec.const 2)))))))))
        (pr_fFinite.comp har2p (Primrec.const 0))))))
    pr_fAndList.comp har (primrec_list_map (primrec_list_range.comp hk) (Primrec.to₂
      (pr_fAllSing.comp har1 (pr_fImp.comp
        (pr_fAnd.comp (pr_fBorn.comp ((hk1.pair (har1p.pair (Primrec.const 1))).pair (hs.pair (Primrec.const 0))))
          (pr_fSub.comp (har1p.pair ((Primrec.const 0).pair (Primrec.nat_add.comp (Primrec.const 1) (pr_idxKind.comp hk1 hs))))))
        hinner))))
  have h := pr_fAndList.comp har
    (Primrec.list_cons.comp hc8 (Primrec.list_cons.comp hc9
      (Primrec.list_cons.comp hc10 (Primrec.list_cons.comp hc11 (Primrec.const ([] : List S2SProg))))))
  exact Primrec.of_eq h (fun p => by dsimp only [fValidEv])

lemma pr_fValidFire : Primrec₂ fValidFire := by
  change Primrec (fun p : ℕ × RawRuleSet => fValidFire p.1 p.2)
  let D0 := ℕ × RawRuleSet
  have hk : Primrec (fun p : D0 => p.1) := Primrec.fst
  have hraw : Primrec (fun p : D0 => p.2) := Primrec.snd
  have hatoms := pr_allRawAtoms.comp hk (Primrec.fst.comp hraw)
  have hfirs := pr_allRawFirings.comp hk (Primrec.snd.comp hraw)
  have hnA := Primrec.list_length.comp hatoms
  have har := pr_baseArity.comp hk hraw
  let D1 := D0 × ℕ
  have hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
  have hraw1 : Primrec (fun q : D1 => q.1.2) := hraw.comp Primrec.fst
  have hatoms1 := hatoms.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
  have hfirs1 := hfirs.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
  have hnA1 := hnA.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
  have har1 := har.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
  have hfIdx : Primrec (fun q : D1 => q.2) := Primrec.snd
  have hf := (pr_getD (0, 0, [])).comp hfirs1 hfIdx
  have hr := (pr_getD ([], [])).comp (Primrec.snd.comp hraw1) (Primrec.fst.comp (Primrec.snd.comp hf))
  have hhv := pr_rHeadVars.comp hr
  have hbov := pr_rBodyOnlyVars.comp hr
  have hevars := pr_rExistVars.comp hr
  have hnh := Primrec.list_length.comp hhv
  have hnb := Primrec.list_length.comp hbov
  have hne := Primrec.list_length.comp hevars
  have har1p := Primrec.nat_add.comp har1 (Primrec.const 1)
  have har2p := Primrec.nat_add.comp har1 (Primrec.const 2)
  have har2h := Primrec.nat_add.comp har2p hnh
  have hoff2h := Primrec.nat_add.comp (Primrec.const 2) hnh
  have hhb_part :=
    let D2 := D1 × ℕ
    let p1 : Primrec (fun q : D2 => q.1) := Primrec.fst
    let hj : Primrec (fun q : D2 => q.2) := Primrec.snd
    pr_fAndList.comp har2h (primrec_list_map (primrec_list_range.comp hnh) (Primrec.to₂
      (pr_fBirthOf.comp (((hk1.comp p1).pair ((har2h.comp p1).pair (hoff2h.comp p1))).pair
        ((primrec_getD0.comp (Primrec.snd.comp (Primrec.snd.comp (hf.comp p1))) hj).pair
          ((Primrec.nat_sub.comp (Primrec.nat_sub.comp (hnh.comp p1) (Primrec.const 1)) hj).pair
            (Primrec.nat_add.comp (hnh.comp p1) (Primrec.const 1))))))))
  have hbody_part :=
    let D2 := D1 × List ℕ
    let p1 : Primrec (fun q : D2 => q.1) := Primrec.fst
    let hk2 := hk1.comp p1
    let hraw2 := hraw1.comp p1
    let hatoms2 := hatoms1.comp p1
    let hfirs2 := hfirs1.comp p1
    let hnA2 := hnA1.comp p1
    let hf2 := hf.comp p1
    let hr2 := hr.comp p1
    let hhv2 := hhv.comp p1
    let hbov2 := hbov.comp p1
    let har2h2 := har2h.comp p1
    let hoff2h2 := hoff2h.comp p1
    let hnb2 := hnb.comp p1
    let hnh2 := hnh.comp p1
    let harB := Primrec.nat_add.comp har2h2 hnb2
    let hoffB := Primrec.nat_add.comp hoff2h2 hnb2
    let hbSlots : Primrec (fun q : D2 => q.2) := Primrec.snd
    let hokB :=
      let D3 := D2 × ℕ
      let p2 : Primrec (fun q : D3 => q.1) := Primrec.fst
      let hj : Primrec (fun q : D3 => q.2) := Primrec.snd
      let hsl := primrec_getD0.comp (hbSlots.comp p2) hj
      let hidx := Primrec.nat_sub.comp (Primrec.nat_sub.comp (hnb2.comp p2) (Primrec.const 1)) hj
      pr_fAndList.comp harB (primrec_list_map (primrec_list_range.comp hnb2) (Primrec.to₂
        (pr_fAnd.comp
          (pr_fBorn.comp (((hk2.comp p2).pair ((harB.comp p2).pair (hoffB.comp p2))).pair (hsl.pair hidx)))
          (pr_fNeg.comp (pr_fSub.comp ((harB.comp p2).pair (hidx.pair
            (Primrec.nat_add.comp (hoffB.comp p2) (pr_idxKind.comp (hk2.comp p2) hsl)))))))))
    let hatB :=
      let D3 := D2 × RawAtom
      let p2 : Primrec (fun q : D3 => q.1) := Primrec.fst
      let ha : Primrec (fun q : D3 => q.2) := Primrec.snd
      let D4 := D3 × ℕ
      let p3 : Primrec (fun q : D4 => q.1.1) := Primrec.fst.comp Primrec.fst
      let hx : Primrec (fun q : D4 => q.2) := Primrec.snd
      let hbov4 := hbov2.comp p3
      let hhv4 := hhv2.comp p3
      let hf4 := hf2.comp p3
      let hnb4 := hnb2.comp p3
      let hnh4 := hnh2.comp p3
      let hbSlots4 := hbSlots.comp p3
      let hmap := primrec_list_map (Primrec.snd.comp ha) (Primrec.to₂
        (pr_ite_bool (pr_memNat.comp hbov4 hx)
          ((primrec_getD0.comp hbSlots4 (pr_idxOfNat.comp hbov4 hx)).pair
            (Primrec.nat_sub.comp (Primrec.nat_sub.comp hnb4 (Primrec.const 1)) (pr_idxOfNat.comp hbov4 hx)))
          ((primrec_getD0.comp (Primrec.snd.comp (Primrec.snd.comp hf4)) (pr_idxOfNat.comp hhv4 hx)).pair
            (Primrec.nat_add.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hnh4 (Primrec.const 1)) (pr_idxOfNat.comp hhv4 hx)) hnb4))))
      pr_fAndList.comp harB (primrec_list_map (Primrec.fst.comp hr2) (Primrec.to₂
        (pr_fInInst.comp ((((hk2.comp p2).pair (hnA2.comp p2)).pair ((harB.comp p2).pair (hoffB.comp p2))).pair
          (((Primrec.const 1).pair ((Primrec.fst.comp (hf2.comp p2)).pair (Primrec.nat_add.comp (hnh2.comp p2) (hnb2.comp p2)))).pair
            (((hatoms2.comp p2).pair ((Primrec.snd.comp (hraw2.comp p2)).pair (hfirs2.comp p2))).pair
              ((Primrec.fst.comp ha).pair hmap)))))))
    pr_fOrList.comp har2h (primrec_list_map (pr_allTuples.comp hk1 hnb) (Primrec.to₂
      (pr_fExSingN.comp ((har2h2.pair hnb2).pair (pr_fAnd.comp hokB hatB)))))
  have hhead_part :=
    let D2 := D1 × List ℕ
    let p1 : Primrec (fun q : D2 => q.1) := Primrec.fst
    let hk2 := hk1.comp p1
    let hraw2 := hraw1.comp p1
    let hatoms2 := hatoms1.comp p1
    let hfirs2 := hfirs1.comp p1
    let hnA2 := hnA1.comp p1
    let hf2 := hf.comp p1
    let hr2 := hr.comp p1
    let hhv2 := hhv.comp p1
    let hev2 := hevars.comp p1
    let har2h2 := har2h.comp p1
    let hoff2h2 := hoff2h.comp p1
    let hne2 := hne.comp p1
    let hnh2 := hnh.comp p1
    let harE := Primrec.nat_add.comp har2h2 hne2
    let hoffE := Primrec.nat_add.comp hoff2h2 hne2
    let heSlots : Primrec (fun q : D2 => q.2) := Primrec.snd
    let hokE :=
      let D3 := D2 × ℕ
      let p2 : Primrec (fun q : D3 => q.1) := Primrec.fst
      let hj : Primrec (fun q : D3 => q.2) := Primrec.snd
      let hsl := primrec_getD0.comp (heSlots.comp p2) hj
      let hidx := Primrec.nat_sub.comp (Primrec.nat_sub.comp (hne2.comp p2) (Primrec.const 1)) hj
      pr_fAndList.comp harE (primrec_list_map (primrec_list_range.comp hne2) (Primrec.to₂
        (pr_fAnd.comp
          (pr_fBorn.comp (((hk2.comp p2).pair ((harE.comp p2).pair (hoffE.comp p2))).pair (hsl.pair hidx)))
          (pr_fNeg.comp (pr_fSub.comp ((harE.comp p2).pair (hidx.pair
            (Primrec.nat_add.comp (hoffE.comp p2) (pr_idxKind.comp (hk2.comp p2) hsl)))))))))
    let hatE :=
      let D3 := D2 × RawAtom
      let p2 : Primrec (fun q : D3 => q.1) := Primrec.fst
      let hb : Primrec (fun q : D3 => q.2) := Primrec.snd
      let D4 := D3 × ℕ
      let p3 : Primrec (fun q : D4 => q.1.1) := Primrec.fst.comp Primrec.fst
      let hx : Primrec (fun q : D4 => q.2) := Primrec.snd
      let hev4 := hev2.comp p3
      let hhv4 := hhv2.comp p3
      let hf4 := hf2.comp p3
      let hne4 := hne2.comp p3
      let hnh4 := hnh2.comp p3
      let heSlots4 := heSlots.comp p3
      let hmap := primrec_list_map (Primrec.snd.comp hb) (Primrec.to₂
        (pr_ite_bool (pr_memNat.comp hev4 hx)
          ((primrec_getD0.comp heSlots4 (pr_idxOfNat.comp hev4 hx)).pair
            (Primrec.nat_sub.comp (Primrec.nat_sub.comp hne4 (Primrec.const 1)) (pr_idxOfNat.comp hev4 hx)))
          ((primrec_getD0.comp (Primrec.snd.comp (Primrec.snd.comp hf4)) (pr_idxOfNat.comp hhv4 hx)).pair
            (Primrec.nat_add.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hnh4 (Primrec.const 1)) (pr_idxOfNat.comp hhv4 hx)) hne4))))
      pr_fAndList.comp harE (primrec_list_map (Primrec.snd.comp hr2) (Primrec.to₂
        (pr_fInInst.comp ((((hk2.comp p2).pair (hnA2.comp p2)).pair ((harE.comp p2).pair (hoffE.comp p2))).pair
          (((Primrec.const 2).pair ((Primrec.fst.comp (hf2.comp p2)).pair (Primrec.nat_add.comp (hnh2.comp p2) (hne2.comp p2)))).pair
            (((hatoms2.comp p2).pair ((Primrec.snd.comp (hraw2.comp p2)).pair (hfirs2.comp p2))).pair
              ((Primrec.fst.comp hb).pair hmap)))))))
    pr_fNeg.comp (pr_fOrList.comp har2h (primrec_list_map (pr_allTuples.comp hk1 hne) (Primrec.to₂
      (pr_fExSingN.comp ((har2h2.pair hne2).pair (pr_fAnd.comp hokE hatE))))))
  have hfresh_part :=
    let D2 := D1 × ℕ
    let p1 : Primrec (fun q : D2 => q.1) := Primrec.fst
    let hx : Primrec (fun q : D2 => q.2) := Primrec.snd
    let hix := pr_idxOfNat.comp (hhv.comp p1) hx
    pr_fAndList.comp har2h (primrec_list_map hevars (Primrec.to₂
      (pr_fNeg.comp (pr_fOccInU.comp ((((hk1.comp p1).pair (hnA1.comp p1)).pair ((har2h.comp p1).pair (hoff2h.comp p1))).pair
        (((Primrec.fst.comp (hf.comp p1)).pair (hnh.comp p1)).pair
          (((hatoms1.comp p1).pair (hfirs1.comp p1)).pair
            ((primrec_getD0.comp (Primrec.snd.comp (Primrec.snd.comp (hf.comp p1))) hix).pair
              (Primrec.nat_sub.comp (Primrec.nat_sub.comp (hnh.comp p1) (Primrec.const 1)) hix)))))))))
  have hbody1 := pr_fAllSing.comp har1 (pr_fImp.comp
    (pr_fSub.comp (har1p.pair ((Primrec.const 0).pair (Primrec.nat_add.comp (Primrec.const 1) (pr_idxFire.comp (hk1.pair (hnA1.pair hfIdx)))))))
    (pr_fExSing.comp har1p (pr_fAnd.comp
      (pr_fBirthOf.comp ((hk1.pair (har2p.pair (Primrec.const 2))).pair ((Primrec.fst.comp hf).pair ((Primrec.const 0).pair (Primrec.const 1)))))
      (pr_fExSingN.comp ((har2p.pair hnh).pair (pr_fAnd.comp hhb_part (pr_fAnd.comp hbody_part (pr_fAnd.comp hhead_part hfresh_part))))))))
  have h := pr_fAndList.comp har (primrec_list_map (primrec_list_range.comp (Primrec.list_length.comp hfirs)) (Primrec.to₂ hbody1))
  exact Primrec.of_eq h (fun p => by dsimp only [fValidFire])

lemma pr_fValidModel : Primrec₂ fValidModel := by
  change Primrec (fun p : ℕ × RawRuleSet => fValidModel p.1 p.2)
  let D0 := ℕ × RawRuleSet
  have hk : Primrec (fun p : D0 => p.1) := Primrec.fst
  have hraw : Primrec (fun p : D0 => p.2) := Primrec.snd
  have hatoms := pr_allRawAtoms.comp hk (Primrec.fst.comp hraw)
  have hfirs := pr_allRawFirings.comp hk (Primrec.snd.comp hraw)
  have hnA := Primrec.list_length.comp hatoms
  have har := pr_baseArity.comp hk hraw
  let D1 := D0 × ℕ
  have hk1 : Primrec (fun q : D1 => q.1.1) := hk.comp Primrec.fst
  have hraw1 : Primrec (fun q : D1 => q.1.2) := hraw.comp Primrec.fst
  have hatoms1 := hatoms.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
  have hfirs1 := hfirs.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
  have hnA1 := hnA.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
  have har1 := har.comp (Primrec.fst : Primrec (fun q : D1 => q.1))
  have hrIdx : Primrec (fun q : D1 => q.2) := Primrec.snd
  have hr := (pr_getD ([], [])).comp (Primrec.snd.comp hraw1) hrIdx
  have hbv := pr_rBodyVars.comp hr
  have hevars := pr_rExistVars.comp hr
  have hnb := Primrec.list_length.comp hbv
  have hne := Primrec.list_length.comp hevars
  let D2 := D1 × List ℕ
  have p1 : Primrec (fun q : D2 => q.1) := Primrec.fst
  have hk2 := hk1.comp p1
  have hraw2 := hraw1.comp p1
  have hatoms2 := hatoms1.comp p1
  have hfirs2 := hfirs1.comp p1
  have hnA2 := hnA1.comp p1
  have har2 := har1.comp p1
  have hr2 := hr.comp p1
  have hbv2 := hbv.comp p1
  have hev2 := hevars.comp p1
  have hnb2 := hnb.comp p1
  have hne2 := hne.comp p1
  have harB := Primrec.nat_add.comp har2 hnb2
  have hbSlots : Primrec (fun q : D2 => q.2) := Primrec.snd
  have hokB :=
    let D3 := D2 × ℕ
    let p2 : Primrec (fun q : D3 => q.1) := Primrec.fst
    let hj : Primrec (fun q : D3 => q.2) := Primrec.snd
    let hsl := primrec_getD0.comp (hbSlots.comp p2) hj
    let hidx := Primrec.nat_sub.comp (Primrec.nat_sub.comp (hnb2.comp p2) (Primrec.const 1)) hj
    pr_fAndList.comp harB (primrec_list_map (primrec_list_range.comp hnb2) (Primrec.to₂
      (pr_fAnd.comp
        (pr_fBorn.comp (((hk2.comp p2).pair ((harB.comp p2).pair (hnb2.comp p2))).pair (hsl.pair hidx)))
        (pr_fNeg.comp (pr_fSub.comp ((harB.comp p2).pair (hidx.pair
          (Primrec.nat_add.comp (hnb2.comp p2) (pr_idxKind.comp (hk2.comp p2) hsl)))))))))
  have hatB :=
    let D3 := D2 × RawAtom
    let p2 : Primrec (fun q : D3 => q.1) := Primrec.fst
    let ha : Primrec (fun q : D3 => q.2) := Primrec.snd
    let D4 := D3 × ℕ
    let p3 : Primrec (fun q : D4 => q.1.1) := Primrec.fst.comp Primrec.fst
    let hx : Primrec (fun q : D4 => q.2) := Primrec.snd
    let hbv4 := hbv2.comp p3
    let hnb4 := hnb2.comp p3
    let hbSlots4 := hbSlots.comp p3
    let hmap := primrec_list_map (Primrec.snd.comp ha) (Primrec.to₂
      ((primrec_getD0.comp hbSlots4 (pr_idxOfNat.comp hbv4 hx)).pair
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp hnb4 (Primrec.const 1)) (pr_idxOfNat.comp hbv4 hx))))
    pr_fAndList.comp harB (primrec_list_map (Primrec.fst.comp hr2) (Primrec.to₂
      (pr_fInInst.comp ((((hk2.comp p2).pair (hnA2.comp p2)).pair ((harB.comp p2).pair (hnb2.comp p2))).pair
        (((Primrec.const 0).pair ((Primrec.const 0).pair (Primrec.const 0))).pair
          (((hatoms2.comp p2).pair ((Primrec.snd.comp (hraw2.comp p2)).pair (hfirs2.comp p2))).pair
            ((Primrec.fst.comp ha).pair hmap)))))))
  have hex_part :=
    let D3 := D2 × List ℕ
    let p2 : Primrec (fun q : D3 => q.1) := Primrec.fst
    let hk3 := hk2.comp p2
    let hraw3 := hraw2.comp p2
    let hatoms3 := hatoms2.comp p2
    let hfirs3 := hfirs2.comp p2
    let hnA3 := hnA2.comp p2
    let hr3 := hr2.comp p2
    let hbv3 := hbv2.comp p2
    let hev3 := hev2.comp p2
    let hbSlots3 := hbSlots.comp p2
    let harB3 := harB.comp p2
    let hnb3 := hnb2.comp p2
    let hne3 := hne2.comp p2
    let harE := Primrec.nat_add.comp harB3 hne3
    let hoffE := Primrec.nat_add.comp hnb3 hne3
    let heSlots : Primrec (fun q : D3 => q.2) := Primrec.snd
    let hokE :=
      let D4 := D3 × ℕ
      let p3 : Primrec (fun q : D4 => q.1) := Primrec.fst
      let hj : Primrec (fun q : D4 => q.2) := Primrec.snd
      let hsl := primrec_getD0.comp (heSlots.comp p3) hj
      let hidx := Primrec.nat_sub.comp (Primrec.nat_sub.comp (hne3.comp p3) (Primrec.const 1)) hj
      pr_fAndList.comp harE (primrec_list_map (primrec_list_range.comp hne3) (Primrec.to₂
        (pr_fAnd.comp
          (pr_fBorn.comp (((hk3.comp p3).pair ((harE.comp p3).pair (hoffE.comp p3))).pair (hsl.pair hidx)))
          (pr_fNeg.comp (pr_fSub.comp ((harE.comp p3).pair (hidx.pair
            (Primrec.nat_add.comp (hoffE.comp p3) (pr_idxKind.comp (hk3.comp p3) hsl)))))))))
    let hatE :=
      let D4 := D3 × RawAtom
      let p3 : Primrec (fun q : D4 => q.1) := Primrec.fst
      let hb : Primrec (fun q : D4 => q.2) := Primrec.snd
      let D5 := D4 × ℕ
      let p4 : Primrec (fun q : D5 => q.1.1) := Primrec.fst.comp Primrec.fst
      let hx : Primrec (fun q : D5 => q.2) := Primrec.snd
      let hev5 := hev3.comp p4
      let hbv5 := hbv3.comp p4
      let hnb5 := hnb3.comp p4
      let hne5 := hne3.comp p4
      let hbSlots5 := hbSlots3.comp p4
      let heSlots5 := heSlots.comp p4
      let hmap := primrec_list_map (Primrec.snd.comp hb) (Primrec.to₂
        (pr_ite_bool (pr_memNat.comp hev5 hx)
          ((primrec_getD0.comp heSlots5 (pr_idxOfNat.comp hev5 hx)).pair
            (Primrec.nat_sub.comp (Primrec.nat_sub.comp hne5 (Primrec.const 1)) (pr_idxOfNat.comp hev5 hx)))
          ((primrec_getD0.comp hbSlots5 (pr_idxOfNat.comp hbv5 hx)).pair
            (Primrec.nat_add.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hnb5 (Primrec.const 1)) (pr_idxOfNat.comp hbv5 hx)) hne5))))
      pr_fAndList.comp harE (primrec_list_map (Primrec.snd.comp hr3) (Primrec.to₂
        (pr_fInInst.comp ((((hk3.comp p3).pair (hnA3.comp p3)).pair ((harE.comp p3).pair (hoffE.comp p3))).pair
          (((Primrec.const 0).pair ((Primrec.const 0).pair (Primrec.const 0))).pair
            (((hatoms3.comp p3).pair ((Primrec.snd.comp (hraw3.comp p3)).pair (hfirs3.comp p3))).pair
              ((Primrec.fst.comp hb).pair hmap)))))))
    pr_fOrList.comp harB (primrec_list_map (pr_allTuples.comp hk2 hne2) (Primrec.to₂
      (pr_fExSingN.comp ((harB3.pair hne3).pair (pr_fAnd.comp hokE hatE)))))
  have hbody2 := pr_fAllSingN.comp ((har2.pair hnb2).pair (pr_fImp.comp (pr_fAnd.comp hokB hatB) hex_part))
  have hbody1 := pr_fAndList.comp har1 (primrec_list_map (pr_allTuples.comp hk1 hnb) (Primrec.to₂ hbody2))
  have h := pr_fAndList.comp har (primrec_list_map (primrec_list_range.comp (Primrec.list_length.comp (Primrec.snd.comp hraw))) (Primrec.to₂ hbody1))
  exact Primrec.of_eq h (fun p => by dsimp only [fValidModel])

lemma pr_fValidBody : Primrec₂ fValidBody := by
  change Primrec (fun p : ℕ × RawRuleSet => fValidBody p.1 p.2)
  exact Primrec.of_eq
    (pr_fAnd.comp pr_fValidStruct (pr_fAnd.comp pr_fValidEv (pr_fAnd.comp pr_fValidFire pr_fValidModel)))
    (fun p => by dsimp only [fValidBody, Function.uncurry])

lemma pr_buildS2S : Primrec₂ buildS2S := by
  change Primrec (fun p : ℕ × RawRuleSet => buildS2S p.1 p.2)
  exact Primrec.of_eq (pr_fExN.comp pr_baseArity pr_fValidBody)
    (fun p => by dsimp only [buildS2S, Function.uncurry])

theorem solve_H1 : OMA.R_restricted_chase_termination_guarded_multihead_R1_H3_R2.H1 := by
  intro W cW
  let c : List Bool → List (ℕ × ℕ × ℕ × ℕ) := fun l =>
    match decRuleSet l with
    | none => []
    | some raw => buildS2S (W l) raw
  have hc : Computable c :=
    Computable.of_eq
      (Computable.option_casesOn pr_decRuleSet.to_comp (Computable.const ([] : List (ℕ × ℕ × ℕ × ℕ)))
        (Computable.to₂ (pr_buildS2S.to_comp.comp (cW.comp Computable.fst) Computable.snd)))
      (fun l => by cases h : decRuleSet l <;> simp [c, h])
  refine ⟨c, hc, fun rs _ => ?_⟩
  have hdec : c (encRuleSet rs) = buildS2S (W (encRuleSet rs)) (toRaw rs) := by
    simp [c, decRuleSet_encRuleSet]
  rw [hdec]
  have hsem := ha_sem_buildS2S (W (encRuleSet rs)) (toRaw rs)
  have hfold : (buildS2S (W (encRuleSet rs)) (toRaw rs)).foldl evalStep [] =
      [(0, semOf (buildS2S (W (encRuleSet rs)) (toRaw rs)))] := hsem.1.rep []
  change (match (buildS2S (W (encRuleSet rs)) (toRaw rs)).foldl evalStep [] with
      | (0, P) :: _ => P (fun _ => 0)
      | _ => False) ↔ H3Target rs (W (encRuleSet rs))
  rw [hfold]
  exact hsem.2.trans h3Target_iff_slotModel.symm

end OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H1

theorem chase_r1_h3_r2_h1 : OMA.R_restricted_chase_termination_guarded_multihead_R1_H3_R2.H1 :=
  OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H1.solve_H1

end

section -- restricted-chase-termination-guarded-multihead.R1.H3.R2.H2.lean (verbatim; 0 declarations already emitted)
-- Credit: @bigdegenenergy

namespace OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H2

open OMA.R_restricted_chase_termination_guarded_multihead_R1_H3_R2

/-! Local PTA definitions matching H2's raw tuple type -/

structure PTA where
  arity : ℕ
  states : ℕ
  init : List ℕ
  prio : List ℕ
  trans : List (ℕ × ℕ × ℕ × ℕ)

def PTA.toTuple (A : PTA) : ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ) :=
  (A.arity, A.states, A.init, A.prio, A.trans)

def PTA.ofTuple (t : ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ)) : PTA :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩

def PTA.equivTuple : PTA ≃ ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ) where
  toFun := PTA.toTuple
  invFun := PTA.ofTuple
  left_inv := fun ⟨_, _, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _, _⟩ => rfl

instance : Primcodable PTA := Primcodable.ofEquiv _ PTA.equivTuple

def treePath (dir : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => treePath dir n ++ [dir n]

lemma treePath_eq_ofFn (dir : ℕ → Bool) (n : ℕ) :
    treePath dir n = List.ofFn (fun i : Fin n => dir i.val) := by
  induction n with
  | zero => simp [treePath]
  | succ m ih =>
    rw [treePath, ih, List.ofFn_succ', List.concat_eq_append]; rfl

def ParityGood (p : ℕ → ℕ) : Prop :=
  ∃ c, Even c ∧ (∀ N, ∃ n ≥ N, p n = c) ∧ (∃ N, ∀ n ≥ N, c ≤ p n)

def PTA.Accepts (A : PTA) (τ : List Bool → ℕ) : Prop :=
  ∃ ρ : List Bool → ℕ,
    ρ [] ∈ A.init ∧
    (∀ w, ρ w < A.states) ∧
    (∀ w, (ρ w, τ w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ A.trans) ∧
    (∀ dir : ℕ → Bool, ParityGood (fun n => A.prio.getD (ρ (treePath dir n)) 0))

/-! Part 1: Parity conditions on sequences with finite range -/

def ParityOdd (p : ℕ → ℕ) : Prop :=
  ∃ c, Odd c ∧ (∀ N, ∃ n ≥ N, p n = c) ∧ (∃ N, ∀ n ≥ N, c ≤ p n)

def ParityWin (pl : Bool) (p : ℕ → ℕ) : Prop :=
  match pl with
  | false => ParityGood p
  | true => ParityOdd p

lemma parityWin_shift {pl : Bool} {p : ℕ → ℕ} (k : ℕ) :
    ParityWin pl (fun n => p (n + k)) ↔ ParityWin pl p := by
  have aux : ∀ (P : ℕ → Prop),
      (∃ c, P c ∧ (∀ N, ∃ n ≥ N, p (n + k) = c) ∧ (∃ N, ∀ n ≥ N, c ≤ p (n + k))) ↔
      (∃ c, P c ∧ (∀ N, ∃ n ≥ N, p n = c) ∧ (∃ N, ∀ n ≥ N, c ≤ p n)) := by
    intro P
    constructor
    · rintro ⟨c, hc, hinf, ⟨N, hge⟩⟩
      refine ⟨c, hc, fun M => ?_, ⟨N + k, fun m hm => ?_⟩⟩
      · obtain ⟨n, hn, heq⟩ := hinf M
        exact ⟨n + k, by omega, heq⟩
      · have := hge (m - k) (by omega)
        rwa [Nat.sub_add_cancel (by omega)] at this
    · rintro ⟨c, hc, hinf, ⟨N, hge⟩⟩
      refine ⟨c, hc, fun M => ?_, ⟨N, fun n hn => hge (n + k) (by omega)⟩⟩
      · obtain ⟨m, hm, heq⟩ := hinf (M + k)
        refine ⟨m - k, by omega, ?_⟩
        rwa [Nat.sub_add_cancel (by omega)]
  cases pl <;> exact aux _

lemma parityWin_not_both {p : ℕ → ℕ} (h0 : ParityWin false p) (h1 : ParityWin true p) : False := by
  obtain ⟨c0, he0, hinf0, N0, hge0⟩ := h0
  obtain ⟨c1, ho1, hinf1, N1, hge1⟩ := h1
  obtain ⟨n0, hn0, eq0⟩ := hinf0 N1
  have hle1 : c1 ≤ c0 := eq0 ▸ hge1 n0 hn0
  obtain ⟨n1, hn1, eq1⟩ := hinf1 N0
  have hle0 : c0 ≤ c1 := eq1 ▸ hge0 n1 hn1
  have heq : c0 = c1 := le_antisymm hle0 hle1
  rw [heq] at he0
  exact (Nat.not_even_iff_odd.mpr ho1) he0

lemma parity_of_finite_range {n : ℕ} (f : Fin n → ℕ) (seq : ℕ → Fin n) :
    ∃ c, (∀ N, ∃ k ≥ N, f (seq k) = c) ∧ (∃ N, ∀ k ≥ N, c ≤ f (seq k)) := by
  classical
  let infSet : Finset (Fin n) := Finset.univ.filter (fun v => ∀ N, ∃ k ≥ N, seq k = v)
  have hne : infSet.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hfin : ∀ v : Fin n, ∃ N, ∀ k ≥ N, seq k ≠ v := by
      intro v
      have hv : v ∉ infSet := by rw [hemp]; simp
      simp only [infSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
        not_exists, not_and] at hv
      exact hv
    choose B hB using hfin
    let M := Finset.univ.sup B
    have hM : seq M ≠ seq M := hB (seq M) M (Finset.le_sup (f := B) (Finset.mem_univ _))
    exact hM rfl
  let vals : Finset ℕ := infSet.image f
  have hvne : vals.Nonempty := hne.image f
  let c := vals.min' hvne
  have hc_mem : c ∈ vals := Finset.min'_mem vals hvne
  obtain ⟨v0, hv0, hv0eq⟩ := Finset.mem_image.mp hc_mem
  have hinf_c : ∀ N, ∃ k ≥ N, f (seq k) = c := by
    intro N
    simp only [infSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv0
    obtain ⟨k, hk, heq⟩ := hv0 N
    exact ⟨k, hk, by rw [heq, hv0eq]⟩
  have hfin_out : ∀ v : Fin n, v ∉ infSet → ∃ N, ∀ k ≥ N, seq k ≠ v := by
    intro v hv
    simp only [infSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
      not_exists, not_and] at hv
    exact hv
  let B : Fin n → ℕ := fun v =>
    if hv : v ∉ infSet then Classical.choose (hfin_out v hv) else 0
  let M := Finset.univ.sup B
  refine ⟨c, hinf_c, M, fun k hk => ?_⟩
  have hmem : seq k ∈ infSet := by
    by_contra hnot
    have hle : B (seq k) ≤ M := Finset.le_sup (f := B) (Finset.mem_univ _)
    have hspec := Classical.choose_spec (hfin_out (seq k) hnot)
    have : B (seq k) = Classical.choose (hfin_out (seq k) hnot) := dif_pos hnot
    exact hspec k (by omega) rfl
  exact Finset.min'_le vals _ (Finset.mem_image.mpr ⟨seq k, hmem, rfl⟩)

lemma parityGood_iff_not_parityOdd {n : ℕ} (f : Fin n → ℕ) (seq : ℕ → Fin n) :
    ParityGood (fun k => f (seq k)) ↔ ¬ ParityOdd (fun k => f (seq k)) := by
  constructor
  · intro hg ho; exact parityWin_not_both hg ho
  · intro hno
    obtain ⟨c, hinf, hge⟩ := parity_of_finite_range f seq
    by_cases he : Even c
    · exact ⟨c, he, hinf, hge⟩
    · exact absurd ⟨c, Nat.not_even_iff_odd.mp he, hinf, hge⟩ hno

/-! Part 2: Finite 2-player parity games and Zielonka determinacy -/

structure PGame (n : ℕ) where
  owner : Fin n → Bool
  prio : Fin n → ℕ
  edge : Fin n → Fin n → Prop

def IsTotal {n : ℕ} (G : PGame n) (S : Finset (Fin n)) : Prop :=
  ∀ v ∈ S, ∃ u ∈ S, G.edge v u

def Consistent {n : ℕ} (G : PGame n) (S : Finset (Fin n)) (pl : Bool)
    (σ : Fin n → Fin n) (π : ℕ → Fin n) : Prop :=
  (∀ k, π k ∈ S) ∧
  (∀ k, G.edge (π k) (π (k + 1))) ∧
  (∀ k, G.owner (π k) = pl → π (k + 1) = σ (π k))

def Wins {n : ℕ} (G : PGame n) (S : Finset (Fin n)) (pl : Bool)
    (W : Finset (Fin n)) (σ : Fin n → Fin n) : Prop :=
  W ⊆ S ∧
  (∀ v ∈ W, G.owner v = pl → σ v ∈ W ∧ G.edge v (σ v)) ∧
  (∀ v ∈ W, G.owner v ≠ pl → ∀ u ∈ S, G.edge v u → u ∈ W) ∧
  (∀ π, π 0 ∈ W → Consistent G S pl σ π → ParityWin pl (fun k => G.prio (π k)))

lemma wins_stay {n : ℕ} {G : PGame n} {S W : Finset (Fin n)} {pl : Bool} {σ : Fin n → Fin n}
    (hw : Wins G S pl W σ) {π : ℕ → Fin n} (h0 : π 0 ∈ W) (hc : Consistent G S pl σ π) :
    ∀ k, π k ∈ W := by
  intro k
  induction k with
  | zero => exact h0
  | succ m ih =>
    by_cases ho : G.owner (π m) = pl
    · rw [hc.2.2 m ho]; exact (hw.2.1 (π m) ih ho).1
    · exact hw.2.2.1 (π m) ih ho (π (m + 1)) (hc.1 (m + 1)) (hc.2.1 m)

lemma wins_disjoint {n : ℕ} {G : PGame n} {S W₀ W₁ : Finset (Fin n)} {σ₀ σ₁ : Fin n → Fin n}
    (h0 : Wins G S false W₀ σ₀) (h1 : Wins G S true W₁ σ₁) :
    Disjoint W₀ W₁ := by
  rw [Finset.disjoint_left]
  intro v hv0 hv1
  let π : ℕ → Fin n := Nat.rec v (fun _ u => if G.owner u = false then σ₀ u else σ₁ u)
  have hmem : ∀ k, π k ∈ W₀ ∧ π k ∈ W₁ := by
    intro k
    induction k with
    | zero => exact ⟨hv0, hv1⟩
    | succ m ih =>
      have hπs : π (m + 1) = if G.owner (π m) = false then σ₀ (π m) else σ₁ (π m) := rfl
      rw [hπs]
      by_cases ho : G.owner (π m) = false
      · rw [if_pos ho]
        have hstep := h0.2.1 (π m) ih.1 ho
        have ho1 : G.owner (π m) ≠ true := by simp [ho]
        exact ⟨hstep.1, h1.2.2.1 (π m) ih.2 ho1 (σ₀ (π m)) (h0.1 hstep.1) hstep.2⟩
      · rw [if_neg ho]
        have ho1 : G.owner (π m) = true := by cases h : G.owner (π m) <;> simp_all
        have hstep := h1.2.1 (π m) ih.2 ho1
        exact ⟨h0.2.2.1 (π m) ih.1 ho (σ₁ (π m)) (h1.1 hstep.1) hstep.2, hstep.1⟩
  have hedge : ∀ k, G.edge (π k) (π (k + 1)) := by
    intro k
    have hπs : π (k + 1) = if G.owner (π k) = false then σ₀ (π k) else σ₁ (π k) := rfl
    rw [hπs]
    by_cases ho : G.owner (π k) = false
    · rw [if_pos ho]; exact (h0.2.1 (π k) (hmem k).1 ho).2
    · rw [if_neg ho]
      have ho1 : G.owner (π k) = true := by cases h : G.owner (π k) <;> simp_all
      exact (h1.2.1 (π k) (hmem k).2 ho1).2
  have hc0 : Consistent G S false σ₀ π :=
    ⟨fun k => h0.1 (hmem k).1, hedge, fun k ho => by
      change (if G.owner (π k) = false then σ₀ (π k) else σ₁ (π k)) = σ₀ (π k)
      rw [if_pos ho]⟩
  have hc1 : Consistent G S true σ₁ π :=
    ⟨fun k => h1.1 (hmem k).2, hedge, fun k ho => by
      change (if G.owner (π k) = false then σ₀ (π k) else σ₁ (π k)) = σ₁ (π k)
      have hnf : G.owner (π k) ≠ false := by simp [ho]
      rw [if_neg hnf]⟩
  exact parityWin_not_both (h0.2.2.2 π hv0 hc0) (h1.2.2.2 π hv1 hc1)

noncomputable section Attractor

open Classical

def attrStep {n : ℕ} (G : PGame n) (S : Finset (Fin n)) (pl : Bool)
    (X : Finset (Fin n)) : Finset (Fin n) :=
  X ∪ S.filter (fun v =>
    (G.owner v = pl ∧ ∃ u ∈ X, G.edge v u) ∨
    (G.owner v ≠ pl ∧ ∀ u ∈ S, G.edge v u → u ∈ X))

def attrIter {n : ℕ} (G : PGame n) (S : Finset (Fin n)) (pl : Bool)
    (T : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => T ∩ S
  | k + 1 => attrStep G S pl (attrIter G S pl T k)

def attr {n : ℕ} (G : PGame n) (S : Finset (Fin n)) (pl : Bool)
    (T : Finset (Fin n)) : Finset (Fin n) :=
  attrIter G S pl T S.card

lemma attrStep_mono {n : ℕ} (G : PGame n) (S : Finset (Fin n)) (pl : Bool)
    {X Y : Finset (Fin n)} (h : X ⊆ Y) :
    attrStep G S pl X ⊆ attrStep G S pl Y := by
  intro v hv
  simp only [attrStep, Finset.mem_union, Finset.mem_filter] at hv ⊢
  rcases hv with hx | ⟨hvS, ⟨ho, u, hu, he⟩ | ⟨ho, hall⟩⟩
  · exact Or.inl (h hx)
  · exact Or.inr ⟨hvS, Or.inl ⟨ho, u, h hu, he⟩⟩
  · exact Or.inr ⟨hvS, Or.inr ⟨ho, fun u huS he => h (hall u huS he)⟩⟩

lemma attrIter_subset_S {n : ℕ} (G : PGame n) (S : Finset (Fin n)) (pl : Bool)
    (T : Finset (Fin n)) (k : ℕ) :
    attrIter G S pl T k ⊆ S := by
  induction k with
  | zero => exact Finset.inter_subset_right
  | succ m ih =>
    intro v hv
    simp only [attrIter, attrStep, Finset.mem_union, Finset.mem_filter] at hv
    rcases hv with h | ⟨h, _⟩
    · exact ih h
    · exact h

lemma attrIter_mono_step {n : ℕ} (G : PGame n) (S : Finset (Fin n)) (pl : Bool)
    (T : Finset (Fin n)) (k : ℕ) :
    attrIter G S pl T k ⊆ attrIter G S pl T (k + 1) :=
  Finset.subset_union_left

lemma attrIter_mono {n : ℕ} (G : PGame n) (S : Finset (Fin n)) (pl : Bool)
    (T : Finset (Fin n)) {a b : ℕ} (h : a ≤ b) :
    attrIter G S pl T a ⊆ attrIter G S pl T b := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact Finset.Subset.trans ih (attrIter_mono_step G S pl T _)

lemma attr_fixpoint {n : ℕ} (G : PGame n) (S : Finset (Fin n)) (pl : Bool)
    (T : Finset (Fin n)) :
    attrStep G S pl (attr G S pl T) = attr G S pl T := by
  have hst : ∃ k ≤ S.card, attrIter G S pl T (k + 1) = attrIter G S pl T k := by
    by_contra hno
    push_neg at hno
    have hlt : ∀ k ≤ S.card, (attrIter G S pl T k).card < (attrIter G S pl T (k + 1)).card := by
      intro k hk
      exact Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨attrIter_mono_step G S pl T k, (hno k hk).symm⟩)
    have hge : ∀ k ≤ S.card + 1, k ≤ (attrIter G S pl T k).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have h1 := ih (by omega)
        have h2 := hlt m (by omega)
        omega
    have h1 := hge (S.card + 1) le_rfl
    have h2 := Finset.card_le_card (attrIter_subset_S G S pl T (S.card + 1))
    omega
  obtain ⟨k, hk, heq⟩ := hst
  have hconst : ∀ m, attrIter G S pl T (k + m) = attrIter G S pl T k := by
    intro m
    induction m with
    | zero => rfl
    | succ r ih =>
      show attrStep G S pl (attrIter G S pl T (k + r)) = _
      rw [ih]; exact heq
  have h1 := hconst (S.card - k)
  have h2 := hconst (S.card - k + 1)
  rw [Nat.add_sub_of_le hk] at h1
  have h3 : k + (S.card - k + 1) = S.card + 1 := by omega
  rw [h3] at h2
  show attrIter G S pl T (S.card + 1) = attrIter G S pl T S.card
  rw [h2, h1]

lemma attr_sub_total {n : ℕ} {G : PGame n} {S : Finset (Fin n)} (htot : IsTotal G S)
    (pl : Bool) (T : Finset (Fin n)) :
    IsTotal G (S \ attr G S pl T) := by
  intro v hv
  rw [Finset.mem_sdiff] at hv
  have hfix := attr_fixpoint G S pl T
  have hnot : v ∉ attrStep G S pl (attr G S pl T) := hfix.symm ▸ hv.2
  simp only [attrStep, Finset.mem_union, Finset.mem_filter, not_or, not_and] at hnot
  by_cases ho : G.owner v = pl
  · obtain ⟨u, huS, he⟩ := htot v hv.1
    refine ⟨u, Finset.mem_sdiff.mpr ⟨huS, fun huA => ?_⟩, he⟩
    exact (hnot.2 hv.1).1 ho ⟨u, huA, he⟩
  · have h2 := (hnot.2 hv.1).2
    push_neg at h2
    obtain ⟨u, huS, he, huA⟩ := h2 ho
    exact ⟨u, Finset.mem_sdiff.mpr ⟨huS, huA⟩, he⟩

lemma attr_trap_other {n : ℕ} {G : PGame n} {S : Finset (Fin n)} (pl : Bool)
    (T : Finset (Fin n)) {v u : Fin n} (hv : v ∈ S \ attr G S pl T)
    (ho : G.owner v = pl) (huS : u ∈ S) (he : G.edge v u) :
    u ∈ S \ attr G S pl T := by
  rw [Finset.mem_sdiff] at hv ⊢
  refine ⟨huS, fun huA => ?_⟩
  have hfix := attr_fixpoint G S pl T
  have hmem : v ∈ attrStep G S pl (attr G S pl T) := by
    simp only [attrStep, Finset.mem_union, Finset.mem_filter]
    exact Or.inr ⟨hv.1, Or.inl ⟨ho, u, huA, he⟩⟩
  rw [hfix] at hmem
  exact hv.2 hmem

lemma exists_attr_strategy {n : ℕ} (G : PGame n) (S : Finset (Fin n)) (pl : Bool)
    (T : Finset (Fin n)) (hTS : T ⊆ S) :
    ∃ σ : Fin n → Fin n,
      (∀ v ∈ attr G S pl T \ T, G.owner v = pl → σ v ∈ attr G S pl T ∧ G.edge v (σ v)) ∧
      (∀ v ∈ attr G S pl T \ T, G.owner v ≠ pl → ∀ u ∈ S, G.edge v u → u ∈ attr G S pl T) ∧
      (∀ π, π 0 ∈ attr G S pl T → Consistent G S pl σ π → ∃ k, π k ∈ T) := by
  have hidx : ∀ v ∈ attr G S pl T, ∃ m, v ∈ attrIter G S pl T m := fun v hv => ⟨S.card, hv⟩
  let rank : Fin n → ℕ := fun v =>
    if hv : v ∈ attr G S pl T then Nat.find (hidx v hv) else 0
  have hrank_mem : ∀ v (hv : v ∈ attr G S pl T), v ∈ attrIter G S pl T (rank v) := by
    intro v hv; simp only [rank, dif_pos hv]; exact Nat.find_spec (hidx v hv)
  have hrank_min : ∀ v (hv : v ∈ attr G S pl T) m, m < rank v → v ∉ attrIter G S pl T m := by
    intro v hv m hm; simp only [rank, dif_pos hv] at hm; exact Nat.find_min (hidx v hv) hm
  have hrank_zero : ∀ v ∈ attr G S pl T, rank v = 0 ↔ v ∈ T := by
    intro v hv
    constructor
    · intro h0
      have hm := hrank_mem v hv
      rw [h0] at hm
      exact (Finset.mem_inter.mp hm).1
    · intro hvT
      have hm : v ∈ attrIter G S pl T 0 := Finset.mem_inter.mpr ⟨hvT, attrIter_subset_S _ _ _ _ _ hv⟩
      by_contra hne
      exact hrank_min v hv 0 (Nat.pos_of_ne_zero hne) hm
  have hstep_p : ∀ v (hv : v ∈ attr G S pl T), rank v ≠ 0 → G.owner v = pl →
      ∃ u ∈ attr G S pl T, G.edge v u ∧ rank u < rank v := by
    intro v hv hnz ho
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hnz
    have hmem := hrank_mem v hv
    rw [hm] at hmem
    have hnot : v ∉ attrIter G S pl T m := hrank_min v hv m (by omega)
    simp only [attrIter, attrStep, Finset.mem_union, Finset.mem_filter] at hmem
    rcases hmem with h | ⟨_, ⟨_, u, hu, he⟩ | ⟨hne, _⟩⟩
    · exact absurd h hnot
    · have huA : u ∈ attr G S pl T := by
        have hle : m ≤ S.card := by
          have : rank v ≤ S.card := by simp only [rank, dif_pos hv]; exact Nat.find_min' (hidx v hv) hv
          omega
        exact attrIter_mono G S pl T hle hu
      have hru : rank u ≤ m := by
        simp only [rank, dif_pos huA]; exact Nat.find_min' (hidx u huA) hu
      exact ⟨u, huA, he, by omega⟩
    · exact absurd ho hne
  have hstep_opp : ∀ v (hv : v ∈ attr G S pl T), rank v ≠ 0 → G.owner v ≠ pl →
      ∀ u ∈ S, G.edge v u → u ∈ attr G S pl T ∧ rank u < rank v := by
    intro v hv hnz ho u huS he
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hnz
    have hmem := hrank_mem v hv
    rw [hm] at hmem
    have hnot : v ∉ attrIter G S pl T m := hrank_min v hv m (by omega)
    simp only [attrIter, attrStep, Finset.mem_union, Finset.mem_filter] at hmem
    rcases hmem with h | ⟨_, ⟨heq, _⟩ | ⟨_, hall⟩⟩
    · exact absurd h hnot
    · exact absurd heq ho
    · have hu := hall u huS he
      have huA : u ∈ attr G S pl T := by
        have hle : m ≤ S.card := by
          have : rank v ≤ S.card := by simp only [rank, dif_pos hv]; exact Nat.find_min' (hidx v hv) hv
          omega
        exact attrIter_mono G S pl T hle hu
      have hru : rank u ≤ m := by
        simp only [rank, dif_pos huA]; exact Nat.find_min' (hidx u huA) hu
      exact ⟨huA, by omega⟩
  let σ : Fin n → Fin n := fun v =>
    if h : v ∈ attr G S pl T ∧ rank v ≠ 0 ∧ G.owner v = pl then
      Classical.choose (hstep_p v h.1 h.2.1 h.2.2)
    else v
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro v hv ho
    rw [Finset.mem_sdiff] at hv
    have hnz : rank v ≠ 0 := fun h0 => hv.2 ((hrank_zero v hv.1).mp h0)
    have hcond : v ∈ attr G S pl T ∧ rank v ≠ 0 ∧ G.owner v = pl := ⟨hv.1, hnz, ho⟩
    simp only [σ, dif_pos hcond]
    have hs := Classical.choose_spec (hstep_p v hv.1 hnz ho)
    exact ⟨hs.1, hs.2.1⟩
  · intro v hv ho u huS he
    rw [Finset.mem_sdiff] at hv
    have hnz : rank v ≠ 0 := fun h0 => hv.2 ((hrank_zero v hv.1).mp h0)
    exact (hstep_opp v hv.1 hnz ho u huS he).1
  · intro π h0 hc
    suffices ∀ r, ∀ k, π k ∈ attr G S pl T → rank (π k) ≤ r → ∃ j, π j ∈ T by
      exact this (rank (π 0)) 0 h0 le_rfl
    intro r
    induction r with
    | zero =>
      intro k hk hr
      exact ⟨k, (hrank_zero (π k) hk).mp (Nat.eq_zero_of_le_zero hr)⟩
    | succ r ih =>
      intro k hk hr
      by_cases h0r : rank (π k) = 0
      · exact ⟨k, (hrank_zero (π k) hk).mp h0r⟩
      · by_cases ho : G.owner (π k) = pl
        · have hcond : π k ∈ attr G S pl T ∧ rank (π k) ≠ 0 ∧ G.owner (π k) = pl := ⟨hk, h0r, ho⟩
          have hnext : π (k + 1) = Classical.choose (hstep_p (π k) hk h0r ho) := by
            rw [hc.2.2 k ho]; simp only [σ, dif_pos hcond]
          have hs := Classical.choose_spec (hstep_p (π k) hk h0r ho)
          rw [← hnext] at hs
          exact ih (k + 1) hs.1 (by omega)
        · have hs := hstep_opp (π k) hk h0r ho (π (k + 1)) (hc.1 (k + 1)) (hc.2.1 k)
          exact ih (k + 1) hs.1 (by omega)

theorem zielonka {n : ℕ} (G : PGame n) :
    ∀ S : Finset (Fin n), IsTotal G S →
      ∃ (W₀ W₁ : Finset (Fin n)) (σ₀ σ₁ : Fin n → Fin n),
        W₀ ∪ W₁ = S ∧ Wins G S false W₀ σ₀ ∧ Wins G S true W₁ σ₁ := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h m ih =>
    intro htot
    by_cases hemp : S = ∅
    · subst hemp
      refine ⟨∅, ∅, id, id, by simp, ?_, ?_⟩
      · exact ⟨Finset.Subset.refl _, by simp, by simp, fun π h0 _ => by simp at h0⟩
      · exact ⟨Finset.Subset.refl _, by simp, by simp, fun π h0 _ => by simp at h0⟩
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      let vals := S.image G.prio
      let c := vals.min' (hne.image G.prio)
      have hc_le : ∀ v ∈ S, c ≤ G.prio v :=
        fun v hv => Finset.min'_le vals _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
      let pl : Bool := decide (Odd c)
      let opp : Bool := !pl
      have hpl_win : ∀ p : ℕ → ℕ, (∀ k, c ≤ p k) → (∀ N, ∃ k ≥ N, p k = c) → ParityWin pl p := by
        intro p hle hinf
        by_cases ho : Odd c
        · have hpl : pl = true := by simp [pl, ho]
          rw [hpl]; exact ⟨c, ho, hinf, 0, fun k _ => hle k⟩
        · have hpl : pl = false := by simp [pl, ho]
          have hev : Even c := by
            rcases Nat.mod_two_eq_zero_or_one c with hm | hm
            · exact ⟨c / 2, by omega⟩
            · exact absurd ⟨c / 2, by omega⟩ ho
          rw [hpl]; exact ⟨c, hev, hinf, 0, fun k _ => hle k⟩
      let Vc := S.filter (fun v => G.prio v = c)
      have hVc_sub : Vc ⊆ S := Finset.filter_subset _ S
      have hVc_ne : Vc.Nonempty := by
        obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp (Finset.min'_mem vals (hne.image G.prio))
        exact ⟨v, Finset.mem_filter.mpr ⟨hv, hveq⟩⟩
      let A := attr G S pl Vc
      have hA_sub : A ⊆ S := attrIter_subset_S G S pl Vc S.card
      have hVc_A : Vc ⊆ A :=
        Finset.Subset.trans (Finset.subset_inter (Finset.Subset.refl _) hVc_sub)
          (attrIter_mono G S pl Vc (Nat.zero_le _))
      have hA_ne : A.Nonempty := hVc_ne.mono hVc_A
      let S' := S \ A
      have hS'_card : S'.card < m := by
        rw [← hcard]
        exact Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => by
            obtain ⟨v, hv⟩ := hA_ne
            have : v ∈ S' := heq ▸ hA_sub hv
            exact (Finset.mem_sdiff.mp this).2 hv⟩)
      have hS'_tot : IsTotal G S' := attr_sub_total htot pl Vc
      obtain ⟨W'₀, W'₁, σ'₀, σ'₁, hpart', hw'₀, hw'₁⟩ := ih S'.card hS'_card S' rfl hS'_tot
      obtain ⟨σA, hσA_p, hσA_o, hσA_reach⟩ := exists_attr_strategy G S pl Vc hVc_sub
      -- Helper to unpack W'_p and W'_opp uniformly
      let W'_p := if pl = false then W'₀ else W'₁
      let W'_opp := if pl = false then W'₁ else W'₀
      let σ'_p := if pl = false then σ'₀ else σ'₁
      let σ'_opp := if pl = false then σ'₁ else σ'₀
      have hw'_p : Wins G S' pl W'_p σ'_p := by
        dsimp only [W'_p, σ'_p]
        by_cases hpl : pl = false
        · simp only [if_pos hpl]; exact hpl ▸ hw'₀
        · simp only [if_neg hpl]
          have hpl1 : pl = true := by revert hpl; generalize pl = b; cases b <;> decide
          exact hpl1 ▸ hw'₁
      have hw'_opp : Wins G S' opp W'_opp σ'_opp := by
        dsimp only [W'_opp, σ'_opp, opp]
        by_cases hpl : pl = false
        · simp only [if_pos hpl, hpl]; exact hw'₁
        · simp only [if_neg hpl]
          have hpl1 : pl = true := by revert hpl; generalize pl = b; cases b <;> decide
          simp only [hpl1]; exact hw'₀
      have hpart'_po : W'_p ∪ W'_opp = S' := by
        dsimp only [W'_p, W'_opp]
        by_cases hpl : pl = false
        · simp only [if_pos hpl]; exact hpart'
        · simp only [if_neg hpl]; rw [Finset.union_comm]; exact hpart'
      -- Helper to pack (W_p, W_opp) back into (W_0, W_1)
      have pack : ∀ (Wp Wopp : Finset (Fin n)) (σp σopp : Fin n → Fin n),
          Wp ∪ Wopp = S → Wins G S pl Wp σp → Wins G S opp Wopp σopp →
          ∃ (W₀ W₁ : Finset (Fin n)) (σ₀ σ₁ : Fin n → Fin n),
            W₀ ∪ W₁ = S ∧ Wins G S false W₀ σ₀ ∧ Wins G S true W₁ σ₁ := by
        intro Wp Wopp σp σopp hu hwp hwopp
        dsimp only [opp] at hwopp
        by_cases hpl : pl = false
        · rw [hpl] at hwp hwopp
          exact ⟨Wp, Wopp, σp, σopp, hu, hwp, hwopp⟩
        · have hpl1 : pl = true := by revert hpl; generalize pl = b; cases b <;> decide
          rw [hpl1] at hwp hwopp
          exact ⟨Wopp, Wp, σopp, σp, by rw [Finset.union_comm]; exact hu, hwopp, hwp⟩
      by_cases hWopp_empty : W'_opp = ∅
      · -- Case 1: pl wins all of S
        have hWp_eq : W'_p = S' := by rw [← hpart'_po, hWopp_empty, Finset.union_empty]
        let σp : Fin n → Fin n := fun v =>
          if v ∈ S' then σ'_p v
          else if v ∈ A \ Vc then σA v
          else if hv : v ∈ S then Classical.choose (htot v hv) else v
        have hw_all : Wins G S pl S σp := by
          refine ⟨Finset.Subset.refl _, ?_, fun _ _ _ u hu _ => hu, ?_⟩
          · intro v hvS ho
            by_cases h1 : v ∈ S'
            · simp only [σp, if_pos h1]
              have hstep := hw'_p.2.1 v (hWp_eq ▸ h1) ho
              exact ⟨Finset.sdiff_subset (hw'_p.1 hstep.1), hstep.2⟩
            · simp only [σp, if_neg h1]
              by_cases h2 : v ∈ A \ Vc
              · simp only [if_pos h2]
                have hstep := hσA_p v h2 ho
                exact ⟨hA_sub hstep.1, hstep.2⟩
              · simp only [if_neg h2, dif_pos hvS]
                exact Classical.choose_spec (htot v hvS)
          · intro π _ hc
            by_cases hinf : ∀ N, ∃ k ≥ N, G.prio (π k) = c
            · exact hpl_win _ (fun k => hc_le (π k) (hc.1 k)) hinf
            · push_neg at hinf
              obtain ⟨N, hN⟩ := hinf
              have hstay : ∀ k ≥ N, π k ∈ S' := by
                intro k hk
                by_contra hnot
                have hkA : π k ∈ A := by
                  have := hc.1 k
                  simp only [S', Finset.mem_sdiff] at hnot
                  tauto
                -- Follow π shifted by k; while in A \ Vc it matches σA
                have hreach : ∃ j ≥ k, π j ∈ Vc := by
                  -- Construct a play from π k agreeing with σA until hitting Vc
                  by_contra hnoVc
                  push_neg at hnoVc
                  have hconA : Consistent G S pl σA (fun t => π (k + t)) := by
                    refine ⟨fun t => hc.1 (k + t), fun t => ?_, fun t ho => ?_⟩
                    · dsimp only; rw [show k + (t + 1) = k + t + 1 by omega]; exact hc.2.1 (k + t)
                    · have hmemA : ∀ r, π (k + r) ∈ A := by
                        intro r
                        induction r with
                        | zero => exact hkA
                        | succ s ihs =>
                          have hnotVc : π (k + s) ∉ Vc := hnoVc (k + s) (by omega)
                          have hsdiff : π (k + s) ∈ A \ Vc := Finset.mem_sdiff.mpr ⟨ihs, hnotVc⟩
                          have hnotS' : π (k + s) ∉ S' := fun h => (Finset.mem_sdiff.mp h).2 ihs
                          rw [show k + (s + 1) = k + s + 1 by omega]
                          by_cases hos : G.owner (π (k + s)) = pl
                          · rw [hc.2.2 (k + s) hos]
                            simp only [σp, if_neg hnotS', if_pos hsdiff]
                            exact (hσA_p _ hsdiff hos).1
                          · exact hσA_o _ hsdiff hos _ (hc.1 (k + s + 1)) (hc.2.1 (k + s))
                      have htA := hmemA t
                      have hnotS' : π (k + t) ∉ S' := fun h => (Finset.mem_sdiff.mp h).2 htA
                      have htdiff : π (k + t) ∈ A \ Vc :=
                        Finset.mem_sdiff.mpr ⟨htA, hnoVc (k + t) (by omega)⟩
                      dsimp only
                      rw [show k + (t + 1) = k + t + 1 by omega, hc.2.2 (k + t) ho]
                      simp only [σp, if_neg hnotS', if_pos htdiff]
                  obtain ⟨t, ht⟩ := hσA_reach (fun t => π (k + t)) hkA hconA
                  exact hnoVc (k + t) (by omega) ht
                obtain ⟨j, hj, hjVc⟩ := hreach
                exact hN j (by omega) (Finset.mem_filter.mp hjVc).2
              have hcon' : Consistent G S' pl σ'_p (fun t => π (t + N)) := by
                refine ⟨fun t => hstay (t + N) (by omega), fun t => ?_, fun t ho => ?_⟩
                · dsimp only; rw [show t + 1 + N = t + N + 1 by omega]; exact hc.2.1 (t + N)
                · dsimp only; rw [show t + 1 + N = t + N + 1 by omega, hc.2.2 (t + N) ho]
                  simp only [σp, if_pos (hstay (t + N) (by omega))]
              exact (parityWin_shift N).mp
                (hw'_p.2.2.2 (fun t => π (t + N)) (by simpa [hWp_eq] using hstay N le_rfl) hcon')
        exact pack S ∅ σp id (Finset.union_empty S) hw_all
          ⟨Finset.empty_subset S, by simp, by simp, fun _ h0 _ => by simp at h0⟩
      · -- Case 2: W'_opp is nonempty
        have hWopp_ne : W'_opp.Nonempty := Finset.nonempty_iff_ne_empty.mpr hWopp_empty
        have hWopp_S : W'_opp ⊆ S := Finset.Subset.trans hw'_opp.1 Finset.sdiff_subset
        let B := attr G S opp W'_opp
        have hB_sub : B ⊆ S := attrIter_subset_S G S opp W'_opp S.card
        have hWopp_B : W'_opp ⊆ B :=
          Finset.Subset.trans (Finset.subset_inter (Finset.Subset.refl _) hWopp_S)
            (attrIter_mono G S opp W'_opp (Nat.zero_le _))
        obtain ⟨σB, hσB_p, hσB_o, hσB_reach⟩ := exists_attr_strategy G S opp W'_opp hWopp_S
        let σoppB : Fin n → Fin n := fun v => if v ∈ W'_opp then σ'_opp v else σB v
        have hWopp_closed_S : ∀ v ∈ W'_opp, G.owner v ≠ opp → ∀ u ∈ S, G.edge v u → u ∈ W'_opp := by
          intro v hv ho u huS he
          have ho_pl : G.owner v = pl := by
            dsimp only [opp] at ho; revert ho; generalize G.owner v = a; generalize pl = b; cases a <;> cases b <;> decide
          have huS' : u ∈ S' := attr_trap_other pl Vc (hw'_opp.1 hv) ho_pl huS he
          exact hw'_opp.2.2.1 v hv ho u huS' he
        have hw_B : Wins G S opp B σoppB := by
          refine ⟨hB_sub, ?_, ?_, ?_⟩
          · intro v hvB ho
            by_cases hw : v ∈ W'_opp
            · simp only [σoppB, if_pos hw]
              have hstep := hw'_opp.2.1 v hw ho
              exact ⟨hWopp_B hstep.1, hstep.2⟩
            · simp only [σoppB, if_neg hw]
              exact hσB_p v (Finset.mem_sdiff.mpr ⟨hvB, hw⟩) ho
          · intro v hvB ho u huS he
            by_cases hw : v ∈ W'_opp
            · exact hWopp_B (hWopp_closed_S v hw ho u huS he)
            · exact hσB_o v (Finset.mem_sdiff.mpr ⟨hvB, hw⟩) ho u huS he
          · intro π h0 hc
            -- Either π hits W'_opp at some k, or stays in B \ W'_opp (impossible by σB)
            have hhit : ∃ k, π k ∈ W'_opp := by
              by_contra hno
              push_neg at hno
              have hconB : Consistent G S opp σB π := by
                refine ⟨hc.1, hc.2.1, fun k ho => ?_⟩
                rw [hc.2.2 k ho]
                simp only [σoppB, if_neg (hno k)]
              obtain ⟨k, hk⟩ := hσB_reach π h0 hconB
              exact hno k hk
            obtain ⟨k, hk⟩ := hhit
            have hstayW : ∀ t, π (t + k) ∈ W'_opp := by
              intro t
              induction t with
              | zero => simpa using hk
              | succ r ihr =>
                have heq : r + 1 + k = (r + k) + 1 := by omega
                rw [heq]
                by_cases ho : G.owner (π (r + k)) = opp
                · rw [hc.2.2 (r + k) ho]
                  simp only [σoppB, if_pos ihr]
                  exact (hw'_opp.2.1 _ ihr ho).1
                · exact hWopp_closed_S _ ihr ho _ (hc.1 _) (hc.2.1 _)
            have hcon' : Consistent G S' opp σ'_opp (fun t => π (t + k)) := by
              refine ⟨fun t => hw'_opp.1 (hstayW t), fun t => ?_, fun t ho => ?_⟩
              · dsimp only; rw [show t + 1 + k = t + k + 1 by omega]; exact hc.2.1 (t + k)
              · dsimp only; rw [show t + 1 + k = t + k + 1 by omega, hc.2.2 (t + k) ho]
                simp only [σoppB, if_pos (hstayW t)]
            exact (parityWin_shift k).mp (hw'_opp.2.2.2 (fun t => π (t + k)) (by simpa using hk) hcon')
        let S'' := S \ B
        have hS''_card : S''.card < m := by
          rw [← hcard]
          exact Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => by
              obtain ⟨v, hv⟩ := hWopp_ne
              have : v ∈ S'' := heq ▸ hB_sub (hWopp_B hv)
              exact (Finset.mem_sdiff.mp this).2 (hWopp_B hv)⟩)
        have hS''_tot : IsTotal G S'' := attr_sub_total htot opp W'_opp
        obtain ⟨W''₀, W''₁, σ''₀, σ''₁, hpart'', hw''₀, hw''₁⟩ := ih S''.card hS''_card S'' rfl hS''_tot
        let W''_p := if pl = false then W''₀ else W''₁
        let W''_opp := if pl = false then W''₁ else W''₀
        let σ''_p := if pl = false then σ''₀ else σ''₁
        let σ''_opp := if pl = false then σ''₁ else σ''₀
        have hw''_p : Wins G S'' pl W''_p σ''_p := by
          dsimp only [W''_p, σ''_p]
          by_cases hpl : pl = false
          · simp only [if_pos hpl]; exact hpl ▸ hw''₀
          · simp only [if_neg hpl]
            have hpl1 : pl = true := by revert hpl; generalize pl = b; cases b <;> decide
            exact hpl1 ▸ hw''₁
        have hw''_opp : Wins G S'' opp W''_opp σ''_opp := by
          dsimp only [W''_opp, σ''_opp, opp]
          by_cases hpl : pl = false
          · simp only [if_pos hpl, hpl]; exact hw''₁
          · simp only [if_neg hpl]
            have hpl1 : pl = true := by revert hpl; generalize pl = b; cases b <;> decide
            simp only [hpl1]; exact hw''₀
        have hpart''_po : W''_p ∪ W''_opp = S'' := by
          dsimp only [W''_p, W''_opp]
          by_cases hpl : pl = false
          · simp only [if_pos hpl]; exact hpart''
          · simp only [if_neg hpl]; rw [Finset.union_comm]; exact hpart''
        have hw_p_full : Wins G S pl W''_p σ''_p := by
          refine ⟨Finset.Subset.trans hw''_p.1 Finset.sdiff_subset, hw''_p.2.1, ?_, ?_⟩
          · intro v hv ho u huS he
            have ho_opp : G.owner v = opp := by
              dsimp only [opp]; revert ho; generalize G.owner v = a; generalize pl = b; cases a <;> cases b <;> decide
            have huS'' : u ∈ S'' := attr_trap_other opp W'_opp (hw''_p.1 hv) ho_opp huS he
            exact hw''_p.2.2.1 v hv ho u huS'' he
          · intro π h0 hc
            have hstay : ∀ k, π k ∈ W''_p := by
              intro k
              induction k with
              | zero => exact h0
              | succ r ihr =>
                by_cases ho : G.owner (π r) = pl
                · rw [hc.2.2 r ho]; exact (hw''_p.2.1 _ ihr ho).1
                · have ho_opp : G.owner (π r) = opp := by
                    dsimp only [opp]; revert ho; generalize G.owner (π r) = a; generalize pl = b; cases a <;> cases b <;> decide
                  have huS'' : π (r + 1) ∈ S'' :=
                    attr_trap_other opp W'_opp (hw''_p.1 ihr) ho_opp (hc.1 _) (hc.2.1 _)
                  exact hw''_p.2.2.1 _ ihr ho _ huS'' (hc.2.1 _)
            exact hw''_p.2.2.2 π h0 ⟨fun k => hw''_p.1 (hstay k), hc.2.1, hc.2.2⟩
        let σopp_full : Fin n → Fin n := fun v => if v ∈ B then σoppB v else σ''_opp v
        have hw_opp_full : Wins G S opp (B ∪ W''_opp) σopp_full := by
          refine ⟨Finset.union_subset hB_sub (Finset.Subset.trans hw''_opp.1 Finset.sdiff_subset),
            ?_, ?_, ?_⟩
          · intro v hv ho
            by_cases hvB : v ∈ B
            · simp only [σopp_full, if_pos hvB]
              have hs := hw_B.2.1 v hvB ho
              exact ⟨Finset.mem_union_left _ hs.1, hs.2⟩
            · simp only [σopp_full, if_neg hvB]
              have hvW : v ∈ W''_opp := (Finset.mem_union.mp hv).resolve_left hvB
              have hs := hw''_opp.2.1 v hvW ho
              exact ⟨Finset.mem_union_right _ hs.1, hs.2⟩
          · intro v hv ho u huS he
            by_cases hvB : v ∈ B
            · exact Finset.mem_union_left _ (hw_B.2.2.1 v hvB ho u huS he)
            · have hvW : v ∈ W''_opp := (Finset.mem_union.mp hv).resolve_left hvB
              by_cases huB : u ∈ B
              · exact Finset.mem_union_left _ huB
              · exact Finset.mem_union_right _
                  (hw''_opp.2.2.1 v hvW ho u (Finset.mem_sdiff.mpr ⟨huS, huB⟩) he)
          · intro π h0 hc
            by_cases hhitB : ∃ k, π k ∈ B
            · obtain ⟨k, hk⟩ := hhitB
              have hstayB : ∀ t, π (t + k) ∈ B := by
                intro t
                induction t with
                | zero => simpa using hk
                | succ r ihr =>
                  have heq : r + 1 + k = (r + k) + 1 := by omega
                  rw [heq]
                  by_cases ho : G.owner (π (r + k)) = opp
                  · rw [hc.2.2 (r + k) ho]; simp only [σopp_full, if_pos ihr]
                    exact (hw_B.2.1 _ ihr ho).1
                  · exact hw_B.2.2.1 _ ihr ho _ (hc.1 _) (hc.2.1 _)
              have hconB : Consistent G S opp σoppB (fun t => π (t + k)) := by
                refine ⟨fun t => hc.1 (t + k), fun t => ?_, fun t ho => ?_⟩
                · dsimp only; rw [show t + 1 + k = t + k + 1 by omega]; exact hc.2.1 (t + k)
                · dsimp only; rw [show t + 1 + k = t + k + 1 by omega, hc.2.2 (t + k) ho]; simp only [σopp_full, if_pos (hstayB t)]
              exact (parityWin_shift k).mp (hw_B.2.2.2 (fun t => π (t + k)) (by simpa using hk) hconB)
            · push_neg at hhitB
              have h0W : π 0 ∈ W''_opp := (Finset.mem_union.mp h0).resolve_left (hhitB 0)
              have hcon'' : Consistent G S'' opp σ''_opp π := by
                refine ⟨fun k => Finset.mem_sdiff.mpr ⟨hc.1 k, hhitB k⟩, hc.2.1, fun k ho => ?_⟩
                rw [hc.2.2 k ho]; simp only [σopp_full, if_neg (hhitB k)]
              exact hw''_opp.2.2.2 π h0W hcon''
        have hunion : W''_p ∪ (B ∪ W''_opp) = S := by
          ext v
          simp only [Finset.mem_union]
          constructor
          · rintro (h | h | h)
            · exact Finset.sdiff_subset (hw''_p.1 h)
            · exact hB_sub h
            · exact Finset.sdiff_subset (hw''_opp.1 h)
          · intro hvS
            by_cases hvB : v ∈ B
            · exact Or.inr (Or.inl hvB)
            · have hvS'' : v ∈ W''_p ∪ W''_opp := hpart''_po.symm ▸ Finset.mem_sdiff.mpr ⟨hvS, hvB⟩
              rcases Finset.mem_union.mp hvS'' with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
        exact pack W''_p (B ∪ W''_opp) σ''_p σopp_full hunion hw_p_full hw_opp_full

end Attractor

/-! Part 3: Memoryless PTA emptiness characterization and Primrec decision procedure -/

def ptaEdges (A : PTA) : List (ℕ × ℕ × ℕ) :=
  (A.trans.filter (fun t =>
    decide (t.1 < A.states ∧ t.2.1 < 2 ^ A.arity ∧ t.2.2.1 < A.states ∧ t.2.2.2 < A.states))).map
    (fun t => (t.1, t.2.2.1, t.2.2.2))

def MemStrategyOK (A : PTA) (q₀ : ℕ) (σ : ℕ → ℕ × ℕ) : Prop :=
  q₀ ∈ A.init ∧ q₀ < A.states ∧
  (∀ q, q < A.states → (σ q).1 < A.states ∧ (σ q).2 < A.states) ∧
  let step := fun u v => u < A.states ∧ (v = (σ u).1 ∨ v = (σ u).2)
  (∀ q, Relation.ReflTransGen step q₀ q → (q, (σ q).1, (σ q).2) ∈ ptaEdges A) ∧
  (∀ π : ℕ → ℕ, π 0 = q₀ → (∀ k, step (π k) (π (k + 1))) →
    ParityGood (fun k => A.prio.getD (π k) 0))

lemma pta_accepts_iff_memStrategy (A : PTA) :
    (∃ τ : List Bool → ℕ, (∀ w, τ w < 2 ^ A.arity) ∧ PTA.Accepts A τ) ↔
    ∃ q₀ σ, MemStrategyOK A q₀ σ := by
  classical
  constructor
  · rintro ⟨τ, hτlt, ρ, hinit, hlt, htr, hpar⟩
    let n := A.states
    let es := ptaEdges A
    let m := es.length
    let V := n + m + 1
    let sink : Fin V := ⟨n + m, by omega⟩
    let G : PGame V :=
      { owner := fun v => decide (n ≤ v.val ∧ v.val < n + m)
        prio := fun v =>
          if h1 : v.val < n then A.prio.getD v.val 0
          else if h2 : v.val < n + m then
            A.prio.getD (es[v.val - n]'(by omega)).1 0
          else 1
        edge := fun u v =>
          if h1 : u.val < n then
            (∃ (idx : ℕ) (hi : idx < m), v.val = n + idx ∧ (es[idx]'hi).1 = u.val) ∨
            ((∀ (idx : ℕ) (hi : idx < m), (es[idx]'hi).1 ≠ u.val) ∧ v = sink)
          else if h2 : u.val < n + m then
            v.val = (es[u.val - n]'(by omega)).2.1 ∨ v.val = (es[u.val - n]'(by omega)).2.2
          else v = sink }
    have htot : IsTotal G Finset.univ := by
      intro u _
      by_cases h1 : u.val < n
      · by_cases hex : ∃ (idx : ℕ) (hi : idx < m), (es[idx]'hi).1 = u.val
        · obtain ⟨idx, hi, hq⟩ := hex
          refine ⟨⟨n + idx, by omega⟩, Finset.mem_univ _, ?_⟩
          simp only [G, dif_pos h1]
          exact Or.inl ⟨idx, hi, rfl, hq⟩
        · push_neg at hex
          refine ⟨sink, Finset.mem_univ _, ?_⟩
          simp only [G, dif_pos h1]
          exact Or.inr ⟨hex, trivial⟩
      · by_cases h2 : u.val < n + m
        · have hmem : es[u.val - n]'(by omega) ∈ ptaEdges A := List.getElem_mem _
          simp only [ptaEdges, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
          obtain ⟨t, ⟨_, _, _, hqL, _⟩, heq⟩ := hmem
          have hLlt : (es[u.val - n]'(by omega)).2.1 < n := by rw [← heq]; exact hqL
          refine ⟨⟨(es[u.val - n]'(by omega)).2.1, by omega⟩, Finset.mem_univ _, ?_⟩
          simp only [G, dif_neg h1, dif_pos h2, true_or]
        · refine ⟨sink, Finset.mem_univ _, ?_⟩
          simp only [G, dif_neg h1, dif_neg h2]
    obtain ⟨W₀, W₁, σ₀, σ₁, hpart, hw₀, hw₁⟩ := zielonka G Finset.univ htot
    let q₀ : Fin V := ⟨ρ [], by have := hlt []; omega⟩
    have hq₀_not_W₁ : q₀ ∉ W₁ := by
      intro hq₁
      -- Simulate ρ against σ₁ to obtain a branch of ρ consistent with σ₁
      have hedge_w : ∀ w, ∃ (idx : ℕ) (hi : idx < m),
          es[idx]'hi = (ρ w, ρ (w ++ [false]), ρ (w ++ [true])) := by
        intro w
        have hmem : (ρ w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ es := by
          simp only [es, ptaEdges, List.mem_map, List.mem_filter, decide_eq_true_eq]
          exact ⟨(ρ w, τ w, ρ (w ++ [false]), ρ (w ++ [true])),
            ⟨htr w, hlt w, hτlt w, hlt _, hlt _⟩, rfl⟩
        obtain ⟨idx, hi, heq⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨idx, hi, heq⟩
      let pickIdx : List Bool → { idx : ℕ // idx < m } := fun w =>
        ⟨Classical.choose (hedge_w w), Classical.choose (Classical.choose_spec (hedge_w w))⟩
      have hpick_spec : ∀ w, es[(pickIdx w).1]'(pickIdx w).2 =
          (ρ w, ρ (w ++ [false]), ρ (w ++ [true])) :=
        fun w => Classical.choose_spec (Classical.choose_spec (hedge_w w))
      -- Build infinite branch dir : ℕ → Bool driven by σ₁
      let recBuild : ℕ → List Bool :=
        Nat.rec [] (fun _ w =>
          let u : Fin V := ⟨n + (pickIdx w).1, by have := (pickIdx w).2; omega⟩
          let nxt := σ₁ u
          if nxt.val = ρ (w ++ [false]) then w ++ [false] else w ++ [true])
      let dir : ℕ → Bool := fun k =>
        let w := recBuild k
        let u : Fin V := ⟨n + (pickIdx w).1, by have := (pickIdx w).2; omega⟩
        if (σ₁ u).val = ρ (w ++ [false]) then false else true
      have hpath : ∀ k, treePath dir k = recBuild k := by
        intro k
        induction k with
        | zero => rfl
        | succ r ih =>
          dsimp [treePath, dir, recBuild]
          rw [ih]
          split_ifs <;> rfl
      -- Build the alternating play π : ℕ → Fin V
      let π : ℕ → Fin V := fun t =>
        if t % 2 = 0 then ⟨ρ (recBuild (t / 2)), by have := hlt (recBuild (t / 2)); omega⟩
        else ⟨n + (pickIdx (recBuild (t / 2))).1, by have := (pickIdx (recBuild (t / 2))).2; omega⟩
      have hπ0 : π 0 = q₀ := by simp [π, q₀, recBuild]
      -- Prove by induction that π t ∈ W₁ and steps are valid and consistent with σ₁
      have hvalid : ∀ t, π t ∈ W₁ ∧ G.edge (π t) (π (t + 1)) ∧
          (G.owner (π t) = true → π (t + 1) = σ₁ (π t)) := by
        intro t
        induction t with
        | zero =>
          have h0 : π 0 ∈ W₁ := hπ0 ▸ hq₁
          have hlt0 : (π 0).val < n := by simp [π]; exact hlt _
          have ho0 : G.owner (π 0) = false := by simp [G]; omega
          have he0 : G.edge (π 0) (π 1) := by
            simp only [G, dif_pos hlt0]
            left
            refine ⟨(pickIdx (recBuild 0)).1, (pickIdx _).2, by simp [π], ?_⟩
            simpa [π] using congrArg Prod.fst (hpick_spec (recBuild 0))
          exact ⟨h0, he0, fun h => by rw [ho0] at h; exact absurd h (by decide)⟩
        | succ t iht =>
          have hmem : π (t + 1) ∈ W₁ := by
            by_cases ho : G.owner (π t) = true
            · rw [iht.2.2 ho]; exact (hw₁.2.1 _ iht.1 ho).1
            · exact hw₁.2.2.1 _ iht.1 ho _ (Finset.mem_univ _) iht.2.1
          by_cases hev : (t + 1) % 2 = 0
          · have hlt1 : (π (t + 1)).val < n := by simp [π, hev]; exact hlt _
            have ho1 : G.owner (π (t + 1)) = false := by simp [G]; omega
            have hdiv : (t + 1 + 1) / 2 = (t + 1) / 2 := by omega
            have hodd : (t + 1 + 1) % 2 ≠ 0 := by omega
            have he1 : G.edge (π (t + 1)) (π (t + 1 + 1)) := by
              simp only [G, dif_pos hlt1]
              left
              refine ⟨(pickIdx (recBuild ((t + 1) / 2))).1, (pickIdx _).2,
                by simp [π, hodd, hdiv], ?_⟩
              simpa [π, hev] using congrArg Prod.fst (hpick_spec (recBuild ((t + 1) / 2)))
            exact ⟨hmem, he1, fun h => by rw [ho1] at h; exact absurd h (by decide)⟩
          · have hge1 : n ≤ (π (t + 1)).val := by simp [π, hev]
            have hlt1 : (π (t + 1)).val < n + m := by
              simp [π, hev]; exact (pickIdx _).2
            have ho1 : G.owner (π (t + 1)) = true := by
              simp [G, hge1, hlt1]
            have hσstep := hw₁.2.1 _ hmem ho1
            have hσedge := hσstep.2
            have hnotlt : ¬ (π (t + 1)).val < n := by omega
            simp only [G, dif_neg hnotlt, dif_pos hlt1] at hσedge
            have hsub : (π (t + 1)).val - n = (pickIdx (recBuild ((t + 1) / 2))).1 := by
              simp [π, hev]
            have hsp := hpick_spec (recBuild ((t + 1) / 2))
            have hσeq : (σ₁ (π (t + 1))).val = ρ (recBuild ((t + 1) / 2) ++ [false]) ∨
                (σ₁ (π (t + 1))).val = ρ (recBuild ((t + 1) / 2) ++ [true]) := by
              rcases hσedge with hL | hR
              · left; rw [hL]; simpa [hsub] using congrArg (fun x => x.2.1) hsp
              · right; rw [hR]; simpa [hsub] using congrArg (fun x => x.2.2) hsp
            have hev2 : (t + 1 + 1) % 2 = 0 := by omega
            have hdiv2 : (t + 1 + 1) / 2 = (t + 1) / 2 + 1 := by omega
            have hnext_eq : π (t + 1 + 1) = σ₁ (π (t + 1)) := by
              apply Fin.ext
              have hlhs : (π (t + 1 + 1)).val = ρ (recBuild ((t + 1) / 2 + 1)) := by
                simp only [π, if_pos hev2, hdiv2]
              rw [hlhs]
              have hrec : recBuild ((t + 1) / 2 + 1) =
                  if (σ₁ (π (t + 1))).val = ρ (recBuild ((t + 1) / 2) ++ [false])
                  then recBuild ((t + 1) / 2) ++ [false]
                  else recBuild ((t + 1) / 2) ++ [true] := by
                have hu_eq : (⟨n + (pickIdx (recBuild ((t + 1) / 2))).1, by
                    have := (pickIdx (recBuild ((t + 1) / 2))).2; omega⟩ : Fin V) = π (t + 1) := by
                  apply Fin.ext; simp [π, hev]
                dsimp only [recBuild]
                rw [hu_eq]
              rw [hrec]
              rcases hσeq with hL | hR
              · simp [hL]
              · split_ifs with hL'
                · exact hL'.symm
                · exact hR.symm
            exact ⟨hmem, hnext_eq ▸ hσstep.2, fun _ => hnext_eq⟩
      have hcon : Consistent G Finset.univ true σ₁ π :=
        ⟨fun _ => Finset.mem_univ _, fun t => (hvalid t).2.1, fun t => (hvalid t).2.2⟩
      have hodd : ParityOdd (fun t => G.prio (π t)) := hw₁.2.2.2 π (hπ0 ▸ hq₁) hcon
      have hgood : ParityGood (fun k => A.prio.getD (ρ (treePath dir k)) 0) := hpar dir
      -- Note G.prio (π t) = A.prio.getD (ρ (treePath dir (t / 2))) 0
      have hprio_eq : ∀ t, G.prio (π t) = A.prio.getD (ρ (treePath dir (t / 2))) 0 := by
        intro t
        rw [hpath]
        by_cases hev : t % 2 = 0
        · simp only [G, π, if_pos hev]
          exact dif_pos (hlt _)
        · have hge_t : ¬ (π t).val < n := by simp [π, hev]
          have hlt_t : (π t).val < n + m := by simp [π, hev]; exact (pickIdx _).2
          simp only [G, dif_neg hge_t, dif_pos hlt_t]
          have hsub : (π t).val - n = (pickIdx (recBuild (t / 2))).1 := by simp [π, hev]
          have hsp := congrArg Prod.fst (hpick_spec (recBuild (t / 2)))
          simpa [hsub] using congrArg (fun x => A.prio.getD x 0) hsp
      have hgood2 : ParityGood (fun t => G.prio (π t)) := by
        obtain ⟨c, he, hinf, N, hge⟩ := hgood
        refine ⟨c, he, fun M => ?_, 2 * N, fun t ht => ?_⟩
        · obtain ⟨k, hk, heq⟩ := hinf M
          exact ⟨2 * k, by omega, by dsimp only; rw [hprio_eq (2 * k), show 2 * k / 2 = k by omega]; exact heq⟩
        · dsimp only; rw [hprio_eq t]; exact hge (t / 2) (by omega)
      exact parityWin_not_both hgood2 hodd
    have hq₀_W₀ : q₀ ∈ W₀ := by
      have : q₀ ∈ W₀ ∪ W₁ := hpart.symm ▸ Finset.mem_univ q₀
      exact (Finset.mem_union.mp this).resolve_right hq₀_not_W₁
    have hsink_not_W₀ : sink ∉ W₀ := by
      intro hs
      have ho : G.owner sink = false := by simp [G, sink]
      have hcon : Consistent G Finset.univ false σ₀ (fun _ => sink) := by
        refine ⟨fun _ => Finset.mem_univ _, fun _ => ?_, fun _ _ => ?_⟩
        · simp [G, sink]
        · have hst := (hw₀.2.1 sink hs ho).2
          simp [G, sink] at hst
          exact hst.symm
      have hg := hw₀.2.2.2 (fun _ => sink) hs hcon
      have hp : G.prio sink = 1 := by simp [G, sink]
      obtain ⟨c, he, hinf, _⟩ := hg
      obtain ⟨k, _, hck⟩ := hinf 0
      rw [hp] at hck
      rw [← hck] at he
      exact (by decide : ¬ Even 1) he
    -- Extract memoryless strategy σ : ℕ → ℕ × ℕ from σ₀ on W₀
    have hW₀_edge : ∀ (v : Fin V), v ∈ W₀ → v.val < n →
        ∃ (idx : ℕ) (hi : idx < m), (σ₀ v).val = n + idx ∧ (es[idx]'hi).1 = v.val ∧
          ∃ (hL : (es[idx]'hi).2.1 < n) (hR : (es[idx]'hi).2.2 < n),
          (⟨(es[idx]'hi).2.1, by omega⟩ : Fin V) ∈ W₀ ∧
          (⟨(es[idx]'hi).2.2, by omega⟩ : Fin V) ∈ W₀ := by
      intro v hv hltv
      have ho : G.owner v = false := by simp [G]; omega
      have hst := hw₀.2.1 v hv ho
      have hedge := hst.2
      simp only [G, dif_pos hltv] at hedge
      rcases hedge with ⟨idx, hi, hσeq, hqeq⟩ | ⟨_, hsink⟩
      · have hmem : es[idx]'hi ∈ es := List.getElem_mem hi
        simp only [es, ptaEdges, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
        obtain ⟨t, ⟨_, _, _, hL, hR⟩, hteq⟩ := hmem
        have hteq' : es[idx]'hi = (t.1, t.2.2.1, t.2.2.2) := hteq.symm
        have hL' : (es[idx]'hi).2.1 < n := by rw [hteq']; exact hL
        have hR' : (es[idx]'hi).2.2 < n := by rw [hteq']; exact hR
        have ho_mid : G.owner (σ₀ v) ≠ false := by
          simp only [G]; rw [hσeq]; simp [hi]
        have hnotlt : ¬ (σ₀ v).val < n := by omega
        have hltmid : (σ₀ v).val < n + m := by omega
        have hsub : (σ₀ v).val - n = idx := by omega
        have hL_in : (⟨(es[idx]'hi).2.1, by omega⟩ : Fin V) ∈ W₀ := by
          refine hw₀.2.2.1 (σ₀ v) hst.1 ho_mid _ (Finset.mem_univ _) ?_
          simp only [G, dif_neg hnotlt, dif_pos hltmid, hsub, true_or]
        have hR_in : (⟨(es[idx]'hi).2.2, by omega⟩ : Fin V) ∈ W₀ := by
          refine hw₀.2.2.1 (σ₀ v) hst.1 ho_mid _ (Finset.mem_univ _) ?_
          simp only [G, dif_neg hnotlt, dif_pos hltmid, hsub, or_true]
        exact ⟨idx, hi, hσeq, hqeq, hL', hR', hL_in, hR_in⟩
      · exact absurd (hsink ▸ hst.1) hsink_not_W₀
    let σ : ℕ → ℕ × ℕ := fun q =>
      if h : ∃ (hq : q < n), (⟨q, by omega⟩ : Fin V) ∈ W₀ then
        let idx := Classical.choose (hW₀_edge ⟨q, by have := h.1; omega⟩ h.2 h.1)
        let hi := Classical.choose (Classical.choose_spec (hW₀_edge ⟨q, by have := h.1; omega⟩ h.2 h.1))
        ((es[idx]'hi).2.1, (es[idx]'hi).2.2)
      else (0, 0)
    have hσ_spec : ∀ (q : ℕ) (hq : q < n) (hw : (⟨q, by omega⟩ : Fin V) ∈ W₀),
        (q, (σ q).1, (σ q).2) ∈ es ∧
        ∃ (h1 : (σ q).1 < n) (h2 : (σ q).2 < n),
        (⟨(σ q).1, by omega⟩ : Fin V) ∈ W₀ ∧
        (⟨(σ q).2, by omega⟩ : Fin V) ∈ W₀ ∧
        ∃ (idx : ℕ) (hi : idx < m), (σ₀ ⟨q, by omega⟩).val = n + idx ∧
          es[idx]'hi = (q, (σ q).1, (σ q).2) := by
      intro q hq hw
      have hcond : ∃ (hq : q < n), (⟨q, by omega⟩ : Fin V) ∈ W₀ := ⟨hq, hw⟩
      have hspec := Classical.choose_spec (Classical.choose_spec (hW₀_edge ⟨q, by omega⟩ hw hq))
      let idx := Classical.choose (hW₀_edge ⟨q, by omega⟩ hw hq)
      let hi := Classical.choose (Classical.choose_spec (hW₀_edge ⟨q, by omega⟩ hw hq))
      obtain ⟨hσ0_eq, hq_eq, hL_lt, hR_lt, hL_W, hR_W⟩ := hspec
      have hσeq : σ q = ((es[idx]'hi).2.1, (es[idx]'hi).2.2) := dif_pos hcond
      have hσ1 : (σ q).1 = (es[idx]'hi).2.1 := congrArg Prod.fst hσeq
      have hσ2 : (σ q).2 = (es[idx]'hi).2.2 := congrArg Prod.snd hσeq
      have htri : es[idx]'hi = (q, (es[idx]'hi).2.1, (es[idx]'hi).2.2) :=
        Prod.ext hq_eq rfl
      refine ⟨by rw [hσ1, hσ2]; exact htri ▸ List.getElem_mem hi,
        hσ1.symm ▸ hL_lt, hσ2.symm ▸ hR_lt,
        by convert hL_W using 1; exact Fin.ext hσ1,
        by convert hR_W using 1; exact Fin.ext hσ2,
        idx, hi, hσ0_eq, by rw [hσ1, hσ2]; exact htri⟩
    refine ⟨ρ [], σ, hinit, hlt [], ?_, ?_, ?_⟩
    · intro q hq
      by_cases hw : (⟨q, by omega⟩ : Fin V) ∈ W₀
      · obtain ⟨_, h1, h2, _⟩ := hσ_spec q hq hw; exact ⟨h1, h2⟩
      · have hnc : ¬ ∃ (hq' : q < n), (⟨q, by omega⟩ : Fin V) ∈ W₀ := by
          rintro ⟨hq', h⟩; exact hw h
        simp only [σ, dif_neg hnc]; exact ⟨by omega, by omega⟩
    · intro q hreach
      have hq_in : ∃ hq : q < n, (⟨q, by omega⟩ : Fin V) ∈ W₀ := by
        induction hreach with
        | refl => exact ⟨hlt [], hq₀_W₀⟩
        | tail _ hstep ih =>
          obtain ⟨hq', hw'⟩ := ih
          obtain ⟨_, h1, h2, hW1, hW2, _⟩ := hσ_spec _ hq' hw'
          rcases hstep.2 with rfl | rfl
          · exact ⟨h1, hW1⟩
          · exact ⟨h2, hW2⟩
      exact (hσ_spec q hq_in.1 hq_in.2).1
    · intro π hπ0 hsteps
      have hπ_in : ∀ k, ∃ hlt_k : π k < n, (⟨π k, by omega⟩ : Fin V) ∈ W₀ := by
        intro k
        induction k with
        | zero => exact ⟨hπ0 ▸ hlt [], by convert hq₀_W₀ using 1; exact Fin.ext hπ0⟩
        | succ r ihr =>
          obtain ⟨hr_lt, hr_W⟩ := ihr
          obtain ⟨_, h1, h2, hW1, hW2, _⟩ := hσ_spec _ hr_lt hr_W
          rcases (hsteps r).2 with heq | heq
          · exact ⟨heq ▸ h1, by convert hW1 using 1; exact Fin.ext heq⟩
          · exact ⟨heq ▸ h2, by convert hW2 using 1; exact Fin.ext heq⟩
      let ψ : ℕ → Fin V := fun t =>
        if t % 2 = 0 then ⟨π (t / 2), by have := (hπ_in (t / 2)).1; omega⟩
        else σ₀ ⟨π (t / 2), by have := (hπ_in (t / 2)).1; omega⟩
      have hψ0 : ψ 0 = q₀ := by apply Fin.ext; simp [ψ, q₀, hπ0]
      have hcon : Consistent G Finset.univ false σ₀ ψ := by
        refine ⟨fun _ => Finset.mem_univ _, fun t => ?_, fun t ho => ?_⟩
        · by_cases hev : t % 2 = 0
          · have hodd : (t + 1) % 2 ≠ 0 := by omega
            have hdiv : (t + 1) / 2 = t / 2 := by omega
            simp only [ψ, if_pos hev, if_neg hodd, hdiv]
            have ho : G.owner ⟨π (t / 2), by have := (hπ_in (t / 2)).1; omega⟩ = false := by
              simp [G]; have := (hπ_in (t / 2)).1; omega
            exact (hw₀.2.1 _ (hπ_in (t / 2)).2 ho).2
          · have hev2 : (t + 1) % 2 = 0 := by omega
            have hdiv2 : (t + 1) / 2 = t / 2 + 1 := by omega
            simp only [ψ, if_neg hev, if_pos hev2, hdiv2]
            obtain ⟨_, _, _, _, _, idx, hi, hσeq, htri⟩ :=
              hσ_spec _ (hπ_in (t / 2)).1 (hπ_in (t / 2)).2
            have hnotlt : ¬ (σ₀ ⟨π (t / 2), by have := (hπ_in (t / 2)).1; omega⟩).val < n := by omega
            have hltm : (σ₀ ⟨π (t / 2), by have := (hπ_in (t / 2)).1; omega⟩).val < n + m := by omega
            have hsub : (σ₀ ⟨π (t / 2), by have := (hπ_in (t / 2)).1; omega⟩).val - n = idx := by omega
            simp only [G, dif_neg hnotlt, dif_pos hltm, hsub, htri]
            exact (hsteps (t / 2)).2
        · by_cases hev : t % 2 = 0
          · have hodd : (t + 1) % 2 ≠ 0 := by omega
            have hdiv : (t + 1) / 2 = t / 2 := by omega
            simp only [ψ, if_pos hev, if_neg hodd, hdiv]
          · obtain ⟨_, _, _, _, _, idx, hi, hσeq, _⟩ :=
              hσ_spec _ (hπ_in (t / 2)).1 (hπ_in (t / 2)).2
            simp only [ψ, if_neg hev, G] at ho
            rw [hσeq] at ho
            simp [hi] at ho
      have hg := hw₀.2.2.2 ψ (hψ0 ▸ hq₀_W₀) hcon
      have hprio_eq : ∀ t, G.prio (ψ t) = A.prio.getD (π (t / 2)) 0 := by
        intro t
        by_cases hev : t % 2 = 0
        · simp only [G, ψ, if_pos hev]
          exact dif_pos (hπ_in (t / 2)).1
        · obtain ⟨_, _, _, _, _, idx, hi, hσeq, htri⟩ :=
            hσ_spec _ (hπ_in (t / 2)).1 (hπ_in (t / 2)).2
          have hnotlt : ¬ (ψ t).val < n := by simp only [ψ, if_neg hev]; omega
          have hltm : (ψ t).val < n + m := by simp only [ψ, if_neg hev]; omega
          have hsub : (ψ t).val - n = idx := by simp only [ψ, if_neg hev]; omega
          simp only [G, dif_neg hnotlt, dif_pos hltm, hsub, htri]
      obtain ⟨c, he, hinf, N, hge⟩ := hg
      refine ⟨c, he, fun M => ?_, N, fun k hk => ?_⟩
      · obtain ⟨t, ht, htq⟩ := hinf (2 * M)
        dsimp only at htq
        rw [hprio_eq t] at htq
        exact ⟨t / 2, by omega, htq⟩
      · have h := hge (2 * k) (by omega)
        dsimp only at h ⊢
        rw [hprio_eq (2 * k), show 2 * k / 2 = k by omega] at h
        exact h
  · rintro ⟨q₀, σ, hinit, hlt0, hσlt, hreach, hpar⟩
    let ρ : List Bool → ℕ := fun w =>
      w.foldl (fun q b => if b = false then (σ q).1 else (σ q).2) q₀
    have hρ0 : ρ [] = q₀ := rfl
    have hρL : ∀ w, ρ (w ++ [false]) = (σ (ρ w)).1 := fun w => by simp [ρ]
    have hρR : ∀ w, ρ (w ++ [true]) = (σ (ρ w)).2 := fun w => by simp [ρ]
    let step := fun u v => u < A.states ∧ (v = (σ u).1 ∨ v = (σ u).2)
    have hρ_reach : ∀ w, ρ w < A.states ∧ Relation.ReflTransGen step q₀ (ρ w) := by
      intro w
      induction w using List.reverseRecOn with
      | nil => exact ⟨hlt0, Relation.ReflTransGen.refl⟩
      | append_singleton u b ih =>
        cases b
        · rw [hρL u]
          exact ⟨(hσlt _ ih.1).1, ih.2.tail ⟨ih.1, Or.inl rfl⟩⟩
        · rw [hρR u]
          exact ⟨(hσlt _ ih.1).2, ih.2.tail ⟨ih.1, Or.inr rfl⟩⟩
    have hex_a : ∀ w, ∃ a < 2 ^ A.arity,
        (ρ w, a, (σ (ρ w)).1, (σ (ρ w)).2) ∈ A.trans := by
      intro w
      have hmem := hreach (ρ w) (hρ_reach w).2
      simp only [ptaEdges, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
      obtain ⟨⟨q, a, qL, qR⟩, ⟨ht, _, ha, _, _⟩, heq⟩ := hmem
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨a, ha, ht⟩
    choose τ hτ using hex_a
    refine ⟨τ, fun w => (hτ w).1, ρ, hρ0 ▸ hinit, fun w => (hρ_reach w).1, fun w => ?_, fun dir => ?_⟩
    · rw [hρL w, hρR w]; exact (hτ w).2
    · refine hpar (fun k => ρ (treePath dir k)) rfl (fun k => ?_)
      refine ⟨(hρ_reach _).1, ?_⟩
      dsimp [treePath]
      cases dir k
      · rw [hρL]; exact Or.inl rfl
      · rw [hρR]; exact Or.inr rfl

/-! Part 4: Finite cycle check and Primrec emptiness test -/

-- Bake < n into adj and use a direct step-bounded reachability predicate.
def reachLe (n : ℕ) (adj : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v =>
    reachLe n adj k u v ||
      (List.range n).any (fun w => reachLe n adj k u w && adj w v)

lemma reachLe_iff_exists_path (n : ℕ) (adj : ℕ → ℕ → Bool)
    (hadj : ∀ u v, adj u v = true → u < n ∧ v < n) (k u v : ℕ) :
    reachLe n adj k u v = true ↔
      ∃ m ≤ k, ∃ p : ℕ → ℕ, p 0 = u ∧ p m = v ∧ ∀ i < m, adj (p i) (p (i + 1)) = true := by
  induction k generalizing v with
  | zero =>
    simp only [reachLe, decide_eq_true_eq]
    constructor
    · rintro rfl; exact ⟨0, le_rfl, fun _ => u, rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    · rintro ⟨m, hm, p, h0, hm', _⟩
      have : m = 0 := Nat.eq_zero_of_le_zero hm
      subst this; rw [← h0, hm']
  | succ k ih =>
    simp only [reachLe, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    constructor
    · rintro (h | ⟨w, _, hr, ha⟩)
      · obtain ⟨m, hm, p, h0, hv, hp⟩ := (ih v).mp h
        exact ⟨m, by omega, p, h0, hv, hp⟩
      · obtain ⟨m, hm, p, h0, hw, hp⟩ := (ih w).mp hr
        refine ⟨m + 1, by omega, fun i => if i ≤ m then p i else v, by simp [h0], by simp, fun i hi => ?_⟩
        by_cases hlt : i < m
        · have h1 : i ≤ m := by omega
          have h2 : i + 1 ≤ m := by omega
          simp only [if_pos h1, if_pos h2]; exact hp i hlt
        · have him : i = m := by omega
          rw [him]
          simp only [le_refl, ite_true, show ¬ (m + 1 ≤ m) by omega, ite_false, hw]
          exact ha
    · rintro ⟨m, hm, p, h0, hv, hp⟩
      by_cases hle : m ≤ k
      · left; exact (ih v).mpr ⟨m, hle, p, h0, hv, hp⟩
      · have hmk : m = k + 1 := by omega
        subst hmk
        right
        have hstep := hp k (Nat.lt_succ_self k)
        rw [hv] at hstep
        refine ⟨p k, (hadj _ _ hstep).1, (ih (p k)).mpr ⟨k, le_rfl, p, h0, rfl, fun i hi => hp i (by omega)⟩, hstep⟩

lemma short_path_of_path {n : ℕ} {adj : ℕ → ℕ → Bool}
    (hadj : ∀ u v, adj u v = true → u < n ∧ v < n)
    {u v : ℕ} {m : ℕ} {p : ℕ → ℕ}
    (h0 : p 0 = u) (hm : p m = v) (hp : ∀ i < m, adj (p i) (p (i + 1)) = true) :
    ∃ m' ≤ n, (m > 0 → m' > 0) ∧ ∃ p' : ℕ → ℕ,
      p' 0 = u ∧ p' m' = v ∧ ∀ i < m', adj (p' i) (p' (i + 1)) = true := by
  induction m using Nat.strong_induction_on generalizing p with
  | h m ih =>
    by_cases hle : m ≤ n
    · exact ⟨m, hle, id, p, h0, hm, hp⟩
    · -- Since m > n, the n+1 values p 0, ..., p n are all < n, so by pigeonhole two coincide
      have hlt : ∀ i : Fin (n + 1), p i.val < n := fun i => (hadj _ _ (hp i.val (by omega))).1
      let f : Fin (n + 1) → Fin n := fun i => ⟨p i.val, hlt i⟩
      have hnotinj : ¬ Function.Injective f := by
        intro hinj
        have := Fintype.card_le_of_injective f hinj
        simp at this
      rw [Function.Injective] at hnotinj
      push_neg at hnotinj
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
      have hij_val : p i.val = p j.val := congrArg Fin.val hij_eq
      wlog hlt_ij : i.val < j.val generalizing i j
      · exact this j i hij_eq.symm hij_ne.symm hij_val.symm (by
          have : i.val ≠ j.val := fun h => hij_ne (Fin.ext h)
          omega)
      let d := j.val - i.val
      have hd : 0 < d := by omega
      let q : ℕ → ℕ := fun t => if t ≤ i.val then p t else p (t + d)
      have hq0 : q 0 = u := by simp [q, h0]
      have hqm : q (m - d) = v := by
        simp only [q]
        have hgt : ¬ (m - d ≤ i.val) := by omega
        rw [if_neg hgt, show m - d + d = m by omega, hm]
      have hqp : ∀ t < m - d, adj (q t) (q (t + 1)) = true := by
        intro t ht
        simp only [q]
        by_cases h1 : t < i.val
        · simp only [show t ≤ i.val by omega, ite_true, show t + 1 ≤ i.val by omega]
          exact hp t (by omega)
        · by_cases h2 : t = i.val
          · subst h2
            simp only [le_refl, ite_true, show ¬ (i.val + 1 ≤ i.val) by omega, ite_false]
            rw [hij_val, show i.val + 1 + d = j.val + 1 by omega]
            exact hp j.val (by omega)
          · simp only [show ¬ (t ≤ i.val) by omega, ite_false, show ¬ (t + 1 ≤ i.val) by omega]
            rw [show t + 1 + d = (t + d) + 1 by omega]
            exact hp (t + d) (by omega)
      have hmd_pos : 0 < m - d := by omega
      obtain ⟨m', hm', hpos, p', hp0, hpm', hpp⟩ := ih (m - d) (by omega) hq0 hqm hqp
      exact ⟨m', hm', fun _ => hpos hmd_pos, p', hp0, hpm', hpp⟩

def posReach (n : ℕ) (adj : ℕ → ℕ → Bool) (u v : ℕ) : Bool :=
  (List.range n).any (fun w => adj u w && reachLe n adj n w v)

lemma posReach_iff (n : ℕ) (adj : ℕ → ℕ → Bool)
    (hadj : ∀ u v, adj u v = true → u < n ∧ v < n) (u v : ℕ) :
    posReach n adj u v = true ↔
      ∃ m > 0, ∃ p : ℕ → ℕ, p 0 = u ∧ p m = v ∧ ∀ i < m, adj (p i) (p (i + 1)) = true := by
  simp only [posReach, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    reachLe_iff_exists_path n adj hadj]
  constructor
  · rintro ⟨w, _, ha, m, _, p, h0, hv, hp⟩
    refine ⟨m + 1, Nat.succ_pos m, fun i => match i with | 0 => u | k + 1 => p k,
      rfl, hv, fun i hi => ?_⟩
    cases i with
    | zero => simpa [h0] using ha
    | succ k => exact hp k (by omega)
  · rintro ⟨m, hm, p, h0, hv, hp⟩
    obtain ⟨m', hm'le, hm'pos, p', hp0, hpv, hpp⟩ := short_path_of_path hadj h0 hv hp
    have h1 := hpp 0 (hm'pos hm)
    rw [hp0] at h1
    refine ⟨p' 1, (hadj _ _ h1).2, h1, m' - 1, by omega, fun i => p' (i + 1), rfl, ?_, fun i hi => ?_⟩
    · dsimp only
      have : m' - 1 + 1 = m' := by omega
      rw [this]; exact hpv
    · exact hpp (i + 1) (by omega)

def decodeStrat (n code q : ℕ) : ℕ × ℕ :=
  let b := n * n
  let cell := if b = 0 then 0 else (code / b ^ q) % b
  (if n = 0 then 0 else cell / n, if n = 0 then 0 else cell % n)

def stratAdj (n code : ℕ) (u v : ℕ) : Bool :=
  decide (u < n ∧ v < n ∧ (v = (decodeStrat n code u).1 ∨ v = (decodeStrat n code u).2))

def stratAdjGe (n : ℕ) (prio : List ℕ) (code c : ℕ) (u v : ℕ) : Bool :=
  stratAdj n code u v && decide (c ≤ prio.getD u 0 ∧ c ≤ prio.getD v 0)

def checkStrat (A : PTA) (q₀ code : ℕ) : Bool :=
  let n := A.states
  let es := ptaEdges A
  let adj := stratAdj n code
  decide (q₀ < n) &&
  (List.range n).all (fun q =>
    if reachLe n adj n q₀ q then
      let s := decodeStrat n code q
      decide ((q, s.1, s.2) ∈ es) &&
      (if A.prio.getD q 0 % 2 = 1 then
        !posReach n (stratAdjGe n A.prio code (A.prio.getD q 0)) q q
      else true)
    else true)

def ptaEmptyBool (A : PTA) : Bool :=
  let n := A.states
  let bound := (n * n) ^ n
  A.init.any (fun q₀ => (List.range bound).any (fun code => checkStrat A q₀ code))

lemma exists_code_of_strat {n : ℕ} (hn : 0 < n) (σ : ℕ → ℕ × ℕ)
    (hσ : ∀ q < n, (σ q).1 < n ∧ (σ q).2 < n) :
    ∃ code < (n * n) ^ n, ∀ q < n, decodeStrat n code q = σ q := by
  let b := n * n
  have hb : 0 < b := Nat.mul_pos hn hn
  suffices ∀ m ≤ n, ∃ code < b ^ m, ∀ q < m, (code / b ^ q) % b = (σ q).1 * n + (σ q).2 by
    obtain ⟨code, hcode, hdig⟩ := this n le_rfl
    refine ⟨code, hcode, fun q hq => ?_⟩
    have hd := hdig q hq
    have hlt := hσ q hq
    have hdiv : ((σ q).1 * n + (σ q).2) / n = (σ q).1 := by
      rw [Nat.mul_comm (σ q).1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt hlt.2, Nat.add_zero]
    have hmod : ((σ q).1 * n + (σ q).2) % n = (σ q).2 := by
      rw [Nat.mul_comm (σ q).1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt.2]
    unfold decodeStrat
    have hbn' : n * n ≠ 0 := by omega
    have hnn : n ≠ 0 := by omega
    simp only [if_neg hbn', if_neg hnn]
    change (((code / b ^ q) % b) / n, ((code / b ^ q) % b) % n) = σ q
    rw [hd, hdiv, hmod]
  intro m hm
  induction m with
  | zero => exact ⟨0, by simp, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    obtain ⟨c, hc, hdig⟩ := ih (by omega)
    let digit := (σ m).1 * n + (σ m).2
    have hltm := hσ m (by omega)
    have hdigit_lt : digit < b := by
      dsimp [digit, b]
      have : (σ m).1 * n + (σ m).2 < (σ m).1 * n + n := Nat.add_lt_add_left hltm.2 _
      have : ((σ m).1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n hltm.1
      nlinarith
    let c' := c + digit * b ^ m
    have hc' : c' < b ^ (m + 1) := by
      dsimp [c']
      rw [pow_succ']
      have : digit * b ^ m + b ^ m = (digit + 1) * b ^ m := by ring
      have : (digit + 1) * b ^ m ≤ b * b ^ m := Nat.mul_le_mul_right _ hdigit_lt
      omega
    refine ⟨c', hc', fun q hq => ?_⟩
    by_cases hqm : q < m
    · have hpow : b ^ m = b ^ q * b ^ (m - q) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hdiv : c' / b ^ q = c / b ^ q + digit * b ^ (m - q) := by
        dsimp [c']
        rw [hpow, ← mul_assoc, mul_comm digit (b ^ q), mul_assoc,
          Nat.add_mul_div_left _ _ (Nat.pow_pos hb)]
      rw [hdiv]
      have hge1 : 1 ≤ m - q := by omega
      have hbm : b ∣ b ^ (m - q) := by
        rw [show m - q = (m - q - 1) + 1 by omega, pow_succ]
        exact dvd_mul_left b _
      obtain ⟨k, hk⟩ := hbm
      rw [hk, ← mul_assoc, mul_comm digit b, mul_assoc, Nat.add_mul_mod_self_left]
      exact hdig q hqm
    · have hqe : q = m := by omega
      subst hqe
      dsimp [c']
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hb), Nat.div_eq_of_lt hc, Nat.zero_add,
        Nat.mod_eq_of_lt hdigit_lt]

lemma checkStrat_iff (A : PTA) (q₀ code : ℕ) (hinit : q₀ ∈ A.init) :
    checkStrat A q₀ code = true ↔ MemStrategyOK A q₀ (decodeStrat A.states code) := by
  let n := A.states
  let σ := decodeStrat n code
  let adj := stratAdj n code
  have hadj_lt : ∀ u v, adj u v = true → u < n ∧ v < n := by
    intro u v h
    simp only [adj, stratAdj, decide_eq_true_eq] at h
    exact ⟨h.1, h.2.1⟩
  have hσ_lt : ∀ q < n, (σ q).1 < n ∧ (σ q).2 < n := by
    intro q hq
    have hn : 0 < n := by omega
    have hnn : n ≠ 0 := by omega
    have hbn : n * n ≠ 0 := by positivity
    simp only [σ, decodeStrat, if_neg hbn, if_neg hnn]
    refine ⟨?_, Nat.mod_lt _ hn⟩
    exact Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hn hn))
  let step := fun u v => u < n ∧ (v = (σ u).1 ∨ v = (σ u).2)
  have hstep_iff : ∀ u v, step u v ↔ adj u v = true := by
    intro u v
    simp only [step, adj, stratAdj, decide_eq_true_eq]
    constructor
    · rintro ⟨hu, h | h⟩
      · exact ⟨hu, h ▸ (hσ_lt u hu).1, Or.inl h⟩
      · exact ⟨hu, h ▸ (hσ_lt u hu).2, Or.inr h⟩
    · rintro ⟨hu, _, h⟩; exact ⟨hu, h⟩
  have hreach_iff : ∀ q, reachLe n adj n q₀ q = true ↔ Relation.ReflTransGen step q₀ q := by
    intro q
    rw [reachLe_iff_exists_path n adj hadj_lt]
    constructor
    · rintro ⟨m, hm, p, h0, hq, hp⟩
      clear hm
      subst h0; subst hq
      induction m with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        exact (ih (fun i hi => hp i (by omega))).tail ((hstep_iff _ _).mpr (hp k (Nat.lt_succ_self k)))
    · intro hrt
      have hex : ∃ m, ∃ p : ℕ → ℕ, p 0 = q₀ ∧ p m = q ∧ ∀ i < m, adj (p i) (p (i + 1)) = true := by
        induction hrt with
        | refl => exact ⟨0, fun _ => q₀, rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
        | @tail b c _ hbc ih =>
          obtain ⟨m, p, h0, hb, hp⟩ := ih
          refine ⟨m + 1, fun i => if i ≤ m then p i else c, by simp [h0], by simp, fun i hi => ?_⟩
          by_cases hlt : i < m
          · simp only [show i ≤ m by omega, ite_true, show i + 1 ≤ m by omega]; exact hp i hlt
          · have him : i = m := by omega
            rw [him]
            simp only [le_refl, ite_true, show ¬ (m + 1 ≤ m) by omega, ite_false, hb]
            exact (hstep_iff _ _).mp hbc
      obtain ⟨m, p, h0, hq, hp⟩ := hex
      obtain ⟨m', hm', _, p', hp0, hpq, hpp⟩ := short_path_of_path hadj_lt h0 hq hp
      exact ⟨m', hm', p', hp0, hpq, hpp⟩
  constructor
  · intro hchk
    simp only [checkStrat, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hchk
    obtain ⟨hq₀, hall⟩ := hchk
    refine ⟨hinit, hq₀, hσ_lt, ?_, ?_⟩
    · intro q hrt
      have hqlt : q < n := by
        cases hrt with
        | refl => exact hq₀
        | tail _ hst => exact (hadj_lt _ _ ((hstep_iff _ _).mp hst)).2
      have hq := hall q hqlt
      have hr : reachLe n adj n q₀ q = true := (hreach_iff q).mpr hrt
      dsimp only [n, adj] at hr
      simp only [hr, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hq
      exact hq.1
    · intro π hπ0 hsteps
      have hπlt : ∀ k, π k < n := fun k => (hsteps k).1
      let seq : ℕ → Fin n := fun k => ⟨π k, hπlt k⟩
      let pf : Fin n → ℕ := fun v => A.prio.getD v.val 0
      rw [show (fun k => A.prio.getD (π k) 0) = fun k => pf (seq k) from rfl,
        parityGood_iff_not_parityOdd pf seq]
      rintro ⟨c, hodd, hinf, N, hge⟩
      -- Pick a vertex q with pf q = c visited at least twice after N
      have hfin_v : ∃ i ≥ N, ∃ j > i, π i = π j ∧ A.prio.getD (π i) 0 = c := by
        -- Infinitely many k ≥ N have A.prio.getD (π k) 0 = c; values π k < n so two repeat
        have hstep_ex : ∀ r, ∃ k ≥ r, A.prio.getD (π k) 0 = c := hinf
        let g : ℕ → ℕ := Nat.rec (Classical.choose (hstep_ex N))
          (fun _ prev => Classical.choose (hstep_ex (prev + 1)))
        have hg_ge : ∀ r, N ≤ g r ∧ A.prio.getD (π (g r)) 0 = c := by
          intro r
          induction r with
          | zero => exact Classical.choose_spec (hstep_ex N)
          | succ s ih =>
            have hs := Classical.choose_spec (hstep_ex (g s + 1))
            have hgs : g (s + 1) = Classical.choose (hstep_ex (g s + 1)) := rfl
            rw [hgs]
            exact ⟨by omega, hs.2⟩
        have hg_mono : StrictMono g := strictMono_nat_of_lt_succ fun s => by
          have hs := Classical.choose_spec (hstep_ex (g s + 1))
          have hgs : g (s + 1) = Classical.choose (hstep_ex (g s + 1)) := rfl
          rw [hgs]
          omega
        let f : Fin (n + 1) → Fin n := fun r => ⟨π (g r.val), hπlt _⟩
        have hni : ¬ Function.Injective f := by
          intro hi; have := Fintype.card_le_of_injective f hi; simp at this
        rw [Function.Injective] at hni; push_neg at hni
        obtain ⟨a, b, hab, hne⟩ := hni
        have hval : π (g a.val) = π (g b.val) := congrArg Fin.val hab
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · exact ⟨g a.val, (hg_ge a.val).1, g b.val, hg_mono hlt, hval, (hg_ge a.val).2⟩
        · exact ⟨g b.val, (hg_ge b.val).1, g a.val, hg_mono hgt, hval.symm, (hg_ge b.val).2⟩
      obtain ⟨i, hiN, j, hij, hπeq, hpc⟩ := hfin_v
      have hreach_i : Relation.ReflTransGen step q₀ (π i) := by
        rw [← hπ0]
        clear hiN hij hπeq hpc
        induction i with
        | zero => exact Relation.ReflTransGen.refl
        | succ k ih => exact ih.tail (hsteps k)
      have hq := hall (π i) (hπlt i)
      have hr : reachLe n adj n q₀ (π i) = true := (hreach_iff (π i)).mpr hreach_i
      have hmod : A.prio.getD (π i) 0 % 2 = 1 := by rw [hpc]; exact Nat.odd_iff.mp hodd
      dsimp only [n, adj] at hr
      simp only [hr, ite_true, hmod, Bool.and_eq_true, Bool.not_eq_true'] at hq
      have hge_lt : ∀ u v, stratAdjGe n A.prio code c u v = true → u < n ∧ v < n := by
        intro u v h
        simp only [stratAdjGe, Bool.and_eq_true] at h
        exact hadj_lt u v h.1
      have hpos : posReach n (stratAdjGe n A.prio code c) (π i) (π i) = true := by
        rw [posReach_iff n _ hge_lt]
        refine ⟨j - i, by omega, fun t => π (i + t), by simp, by dsimp only; rw [Nat.add_sub_of_le (by omega), hπeq],
          fun t ht => ?_⟩
        simp only [stratAdjGe, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨(hstep_iff _ _).mp (hsteps (i + t)), hge (i + t) (by omega), hge (i + t + 1) (by omega)⟩
      rw [hpc] at hq
      exact absurd hpos (by rw [hq.2]; decide)
  · rintro ⟨_, hq₀, _, hreach, hpar⟩
    simp only [checkStrat, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range]
    refine ⟨hq₀, fun q hqlt => ?_⟩
    by_cases hr : reachLe n adj n q₀ q = true
    · have hr' : reachLe A.states (stratAdj A.states code) A.states q₀ q = true := hr
      simp only [hr', ite_true, Bool.and_eq_true, decide_eq_true_eq]
      have hrt : Relation.ReflTransGen step q₀ q := (hreach_iff q).mp hr
      refine ⟨hreach q hrt, ?_⟩
      by_cases hmod : A.prio.getD q 0 % 2 = 1
      · simp only [hmod, ite_true, Bool.not_eq_true']
        by_contra hpos
        simp only [Bool.not_eq_false] at hpos
        let c := A.prio.getD q 0
        have hge_lt : ∀ u v, stratAdjGe n A.prio code c u v = true → u < n ∧ v < n := by
          intro u v h; simp only [stratAdjGe, Bool.and_eq_true] at h; exact hadj_lt u v h.1
        obtain ⟨m, hm, p, hp0, hpm, hpp⟩ := (posReach_iff n _ hge_lt q q).mp hpos
        -- Prepend path from q₀ to q, then loop p
        obtain ⟨k, _, pre, hpre0, hpreq, hprep⟩ := (reachLe_iff_exists_path n adj hadj_lt n q₀ q).mp hr
        let π : ℕ → ℕ := fun t => if t ≤ k then pre t else p ((t - k) % m)
        have hπ0 : π 0 = q₀ := by simp [π, hpre0]
        have hπsteps : ∀ t, step (π t) (π (t + 1)) := by
          intro t
          apply (hstep_iff _ _).mpr
          simp only [π]
          by_cases h1 : t < k
          · simp only [show t ≤ k by omega, ite_true, show t + 1 ≤ k by omega]
            exact hprep t h1
          · by_cases h2 : t = k
            · rw [h2]
              simp only [le_refl, ite_true, show ¬ (k + 1 ≤ k) by omega, ite_false, hpreq]
              have h1m : (k + 1 - k) % m = 1 % m := by congr 1; omega
              rw [h1m]
              have h0step := hpp 0 hm
              simp only [stratAdjGe, Bool.and_eq_true] at h0step
              by_cases hm1 : m = 1
              · subst hm1; simpa [hp0, hpm] using h0step.1
              · rw [Nat.mod_eq_of_lt (by omega)]; simpa [hp0] using h0step.1
            · simp only [show ¬ (t ≤ k) by omega, ite_false, show ¬ (t + 1 ≤ k) by omega]
              let r := (t - k) % m
              have hr_lt : r < m := Nat.mod_lt _ hm
              have hrstep := hpp r hr_lt
              simp only [stratAdjGe, Bool.and_eq_true] at hrstep
              have hnext : (t + 1 - k) % m = (r + 1) % m := by
                rw [show t + 1 - k = (t - k) + 1 by omega, Nat.add_mod (t - k) 1, Nat.add_mod r 1,
                  show r % m = (t - k) % m from Nat.mod_mod _ _]
              rw [hnext]
              by_cases hlast : r + 1 = m
              · have hnext0 : (r + 1) % m = 0 := by rw [hlast, Nat.mod_self]
                rw [hnext0, hp0, ← hpm]
                have hstep' : stratAdj n code (p r) (p m) = true := hlast ▸ hrstep.1
                exact hstep'
              · rw [show (r + 1) % m = r + 1 from Nat.mod_eq_of_lt (by omega)]
                exact hrstep.1
        have hg := hpar π hπ0 hπsteps
        have hodd_c : Odd c := Nat.odd_iff.mpr hmod
        have ho : ParityOdd (fun t => A.prio.getD (π t) 0) := by
          refine ⟨c, hodd_c, fun N => ?_, k + 1, fun t ht => ?_⟩
          · let j := (N + 1) * m + k
            refine ⟨j, by dsimp only [j]; nlinarith, ?_⟩
            have hnotle : ¬ (j ≤ k) := by dsimp only [j]; nlinarith
            simp only [π, if_neg hnotle]
            rw [show j - k = (N + 1) * m by dsimp only [j]; omega, Nat.mul_mod_left, hp0]
          · have hnotle : ¬ (t ≤ k) := by omega
            simp only [π, if_neg hnotle]
            have hr_lt : (t - k) % m < m := Nat.mod_lt _ hm
            have hs := hpp ((t - k) % m) hr_lt
            simp only [stratAdjGe, Bool.and_eq_true, decide_eq_true_eq] at hs
            exact hs.2.1
        exact parityWin_not_both hg ho
      · simp only [hmod, ite_false]
    · have hr' : ¬ reachLe A.states (stratAdj A.states code) A.states q₀ q = true := hr
      simp [hr']

lemma ptaEmptyBool_iff (A : PTA) :
    ptaEmptyBool A = true ↔
      ∃ τ : List Bool → ℕ, (∀ w, τ w < 2 ^ A.arity) ∧ PTA.Accepts A τ := by
  rw [pta_accepts_iff_memStrategy]
  simp only [ptaEmptyBool, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨q₀, hinit, code, _, hchk⟩
    exact ⟨q₀, decodeStrat A.states code, (checkStrat_iff A q₀ code hinit).mp hchk⟩
  · rintro ⟨q₀, σ, hok⟩
    have hn : 0 < A.states := by have := hok.2.1; omega
    obtain ⟨code, hcode, heq⟩ := exists_code_of_strat hn σ hok.2.2.1
    refine ⟨q₀, hok.1, code, hcode, (checkStrat_iff A q₀ code hok.1).mpr ?_⟩
    obtain ⟨hinit, hlt0, hσlt, hreach, hpar⟩ := hok
    have hstep_eq : ∀ u v, (u < A.states ∧ (v = (decodeStrat A.states code u).1 ∨
        v = (decodeStrat A.states code u).2)) ↔
        (u < A.states ∧ (v = (σ u).1 ∨ v = (σ u).2)) := by
      intro u v
      constructor <;> rintro ⟨hu, h⟩ <;> [rw [heq u hu] at h; rw [← heq u hu] at h] <;> exact ⟨hu, h⟩
    have hrt_eq : ∀ q,
        Relation.ReflTransGen (fun u v => u < A.states ∧ (v = (decodeStrat A.states code u).1 ∨
          v = (decodeStrat A.states code u).2)) q₀ q ↔
        Relation.ReflTransGen (fun u v => u < A.states ∧ (v = (σ u).1 ∨ v = (σ u).2)) q₀ q := by
      intro q
      have : (fun u v => u < A.states ∧ (v = (decodeStrat A.states code u).1 ∨
          v = (decodeStrat A.states code u).2)) =
          (fun u v => u < A.states ∧ (v = (σ u).1 ∨ v = (σ u).2)) := by
        funext u v; exact propext (hstep_eq u v)
      rw [this]
    refine ⟨hinit, hlt0, fun q hq => by rw [heq q hq]; exact hσlt q hq, ?_, ?_⟩
    · intro q hrt
      have hrt' := (hrt_eq q).mp hrt
      have hqlt : q < A.states := by
        cases hrt' with
        | refl => exact hlt0
        | tail _ h => rcases h.2 with rfl | rfl; exact (hσlt _ h.1).1; exact (hσlt _ h.1).2
      rw [heq q hqlt]
      exact hreach q hrt'
    · intro π hπ0 hsteps
      exact hpar π hπ0 (fun k => (hstep_eq _ _).mp (hsteps k))

/-! Part 5: Primrec proof for ptaEmptyBool -/

private lemma primrec_pow : Primrec₂ (fun a n : ℕ => a ^ n) := by
  have h : (fun p : ℕ × ℕ => p.1 ^ p.2) = fun p => Nat.rec (motive := fun _ => ℕ) 1 (fun _ v => v * p.1) p.2 := by
    funext ⟨a, n⟩
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih]
  rw [show (fun a n : ℕ => a ^ n) = fun a n => Nat.rec (motive := fun _ => ℕ) 1 (fun _ v => v * a) n from
    funext fun a => funext fun n => congrFun h (a, n)]
  exact Primrec.to₂ (Primrec.nat_rec' Primrec.snd (Primrec.const 1)
    (Primrec.to₂ (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))))

private lemma primrec_list_range : Primrec List.range := by
  have h : List.range = fun n => (Nat.rec (motive := fun _ => List ℕ) [] (fun m acc => m :: acc) n).reverse := by
    funext n
    induction n with
    | zero => simp
    | succ n ih => simp only [List.range_succ, ih, List.reverse_cons]
  rw [h]
  exact Primrec.list_reverse.comp
    (Primrec.nat_rec' Primrec.id (Primrec.const ([] : List ℕ))
      (Primrec.to₂ (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))

private lemma primrec_list_any {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).any (p a)) := by
  have h : (fun a => (f a).any (p a)) =
      fun a => List.rec (motive := fun _ => Bool) false (fun x _ acc => p a x || acc) (f a) := by
    funext a
    induction f a with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [h]
  exact Primrec.list_rec hf (Primrec.const false)
    (Primrec.to₂ (Primrec.cond
      (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.const true)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

private lemma primrec_list_all {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).all (p a)) := by
  have h : (fun a => (f a).all (p a)) =
      fun a => List.rec (motive := fun _ => Bool) true (fun x _ acc => bif p a x then acc else false) (f a) := by
    funext a
    induction f a with
    | nil => rfl
    | cons x xs ih => cases hpx : p a x <;> simp [hpx, ih]
  rw [h]
  exact Primrec.list_rec hf (Primrec.const true)
    (Primrec.to₂ (Primrec.cond
      (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const false)))

private lemma primrec_list_filter {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).filter (p a)) := by
  have h : (fun a => (f a).filter (p a)) =
      fun a => List.rec (motive := fun _ => List β) [] (fun x _ acc => bif p a x then x :: acc else acc) (f a) := by
    funext a
    induction f a with
    | nil => rfl
    | cons x xs ih => simp [List.filter_cons, ih]
  rw [h]
  exact Primrec.list_rec hf (Primrec.const [])
    (Primrec.to₂ (Primrec.cond
      (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

private lemma primrec_list_map {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → β → γ}
    (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (f a).map (g a)) := by
  have h : (fun a => (f a).map (g a)) =
      fun a => List.rec (motive := fun _ => List γ) [] (fun x _ acc => g a x :: acc) (f a) := by
    funext a
    induction f a with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [h]
  exact Primrec.list_rec hf (Primrec.const [])
    (Primrec.to₂ (Primrec.list_cons.comp
      (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

private lemma primrec_lt_b : Primrec₂ (fun a b : ℕ => decide (a < b)) :=
  Primrec.to₂ (PrimrecPred.decide Primrec.nat_lt)

private lemma primrec_le_b : Primrec₂ (fun a b : ℕ => decide (a ≤ b)) :=
  Primrec.to₂ (PrimrecPred.decide Primrec.nat_le)

private lemma primrec_eq_b {α : Type} [Primcodable α] [DecidableEq α] :
    Primrec₂ (fun a b : α => decide (a = b)) :=
  Primrec.to₂ (PrimrecPred.decide Primrec.eq)

private lemma primrec_and_b : Primrec₂ (fun a b : Bool => a && b) := by
  change Primrec (fun p : Bool × Bool => p.1 && p.2)
  refine Primrec.of_eq (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)) ?_
  rintro ⟨a, b⟩; cases a <;> rfl

private lemma primrec_or_b : Primrec₂ (fun a b : Bool => a || b) := by
  change Primrec (fun p : Bool × Bool => p.1 || p.2)
  refine Primrec.of_eq (Primrec.cond Primrec.fst (Primrec.const true) Primrec.snd) ?_
  rintro ⟨a, b⟩; cases a <;> rfl

private lemma primrec_not_b : Primrec (fun a : Bool => !a) := by
  refine Primrec.of_eq (Primrec.cond Primrec.id (Primrec.const false) (Primrec.const true)) ?_
  intro a; cases a <;> rfl

private lemma primrec_getD0 : Primrec₂ (fun l : List ℕ => fun q : ℕ => l.getD q 0) := by
  change Primrec (fun p : List ℕ × ℕ => p.1.getD p.2 0)
  refine Primrec.of_eq
    (Primrec.option_casesOn Primrec.list_getElem? (Primrec.const 0) (Primrec.to₂ Primrec.snd)) ?_
  rintro ⟨l, q⟩
  dsimp only
  rw [List.getD_eq_getElem?_getD]
  cases l[q]? <;> rfl

private lemma primrec_pta_arity : Primrec PTA.arity := Primrec.fst.comp Primrec.of_equiv
private lemma primrec_pta_states : Primrec PTA.states := (Primrec.fst.comp Primrec.snd).comp Primrec.of_equiv
private lemma primrec_pta_init : Primrec PTA.init := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp Primrec.of_equiv
private lemma primrec_pta_prio : Primrec PTA.prio :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp Primrec.of_equiv
private lemma primrec_pta_trans : Primrec PTA.trans :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp Primrec.of_equiv

private lemma primrec_ptaEdges : Primrec ptaEdges := by
  unfold ptaEdges
  refine primrec_list_map ?_
    ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  refine primrec_list_filter primrec_pta_trans ?_
  have hs : Primrec (fun p : PTA × (ℕ × ℕ × ℕ × ℕ) => p.1.states) := primrec_pta_states.comp Primrec.fst
  have ha : Primrec (fun p : PTA × (ℕ × ℕ × ℕ × ℕ) => 2 ^ p.1.arity) :=
    primrec_pow.comp (Primrec.const 2) (primrec_pta_arity.comp Primrec.fst)
  have c1 := primrec_lt_b.comp (Primrec.fst.comp Primrec.snd) hs
  have c2 := primrec_lt_b.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) ha
  have c3 := primrec_lt_b.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) hs
  have c4 := primrec_lt_b.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) hs
  exact Primrec.of_eq
    (primrec_and_b.comp c1 (primrec_and_b.comp c2 (primrec_and_b.comp c3 c4)))
    (fun ⟨A, t⟩ => by
      by_cases h1 : t.1 < A.states <;> by_cases h2 : t.2.1 < 2 ^ A.arity <;>
        by_cases h3 : t.2.2.1 < A.states <;> by_cases h4 : t.2.2.2 < A.states <;>
        simp [h1, h2, h3, h4])

private lemma primrec_decodeStrat : Primrec (fun p : (ℕ × ℕ) × ℕ => decodeStrat p.1.1 p.1.2 p.2) := by
  unfold decodeStrat
  have hn : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hcode : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have hq : Primrec (fun p : (ℕ × ℕ) × ℕ => p.2) := Primrec.snd
  have hb := Primrec.nat_mul.comp hn hn
  have hcell : Primrec (fun p : (ℕ × ℕ) × ℕ =>
      if p.1.1 * p.1.1 = 0 then 0 else (p.1.2 / (p.1.1 * p.1.1) ^ p.2) % (p.1.1 * p.1.1)) :=
    Primrec.of_eq
      (Primrec.cond (primrec_eq_b.comp hb (Primrec.const 0))
        (Primrec.const 0)
        (Primrec.nat_mod.comp (Primrec.nat_div.comp hcode (primrec_pow.comp hb hq)) hb))
      (fun p => by by_cases h : p.1.1 * p.1.1 = 0 <;> simp [h])
  refine Primrec.pair ?_ ?_
  · exact Primrec.of_eq
      (Primrec.cond (primrec_eq_b.comp hn (Primrec.const 0))
        (Primrec.const 0) (Primrec.nat_div.comp hcell hn))
      (fun p => by by_cases h : p.1.1 = 0 <;> simp [h])
  · exact Primrec.of_eq
      (Primrec.cond (primrec_eq_b.comp hn (Primrec.const 0))
        (Primrec.const 0) (Primrec.nat_mod.comp hcell hn))
      (fun p => by by_cases h : p.1.1 = 0 <;> simp [h])

private lemma primrec_stratAdj : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => stratAdj p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hn : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) := Primrec.fst.comp Primrec.fst
  have hcode : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) := Primrec.snd.comp Primrec.fst
  have hu : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hv : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
  have hdec := primrec_decodeStrat.comp ((hn.pair hcode).pair hu)
  have c1 := primrec_lt_b.comp hu hn
  have c2 := primrec_lt_b.comp hv hn
  have c3 := primrec_or_b.comp (primrec_eq_b.comp hv (Primrec.fst.comp hdec))
    (primrec_eq_b.comp hv (Primrec.snd.comp hdec))
  exact Primrec.of_eq (primrec_and_b.comp c1 (primrec_and_b.comp c2 c3))
    (fun ⟨⟨n, code⟩, ⟨u, v⟩⟩ => by
      simp only [stratAdj]
      by_cases h1 : u < n <;> by_cases h2 : v < n <;>
        by_cases h3 : v = (decodeStrat n code u).1 <;>
        by_cases h4 : v = (decodeStrat n code u).2 <;> simp [h1, h2, h3, h4])

private lemma primrec_stratAdjGe :
    Primrec (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
      stratAdjGe p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  have hn : Primrec (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hprio : Primrec (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hcode : Primrec (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hc : Primrec (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hu : Primrec (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hv : Primrec (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hbase := primrec_stratAdj.comp ((hn.pair hcode).pair (hu.pair hv))
  have c1 := primrec_le_b.comp hc (primrec_getD0.comp hprio hu)
  have c2 := primrec_le_b.comp hc (primrec_getD0.comp hprio hv)
  exact Primrec.of_eq (primrec_and_b.comp hbase (primrec_and_b.comp c1 c2))
    (fun ⟨⟨⟨n, prio⟩, ⟨code, c⟩⟩, ⟨u, v⟩⟩ => by
      simp only [stratAdjGe]
      by_cases h1 : c ≤ prio.getD u 0 <;> by_cases h2 : c ≤ prio.getD v 0 <;> simp [h1, h2])

-- Reachability via a flat Boolean list representing the n × n matrix
private def reachList (n : ℕ) (adj : ℕ → ℕ → Bool) : ℕ → List Bool
  | 0 => (List.range (n * n)).map (fun idx => decide (idx / n = idx % n))
  | k + 1 =>
    let prev := reachList n adj k
    (List.range (n * n)).map (fun idx =>
      let u := idx / n
      let v := idx % n
      prev.getD idx false ||
        (List.range n).any (fun w => prev.getD (u * n + w) false && adj w v))

private lemma reachList_len (n : ℕ) (adj : ℕ → ℕ → Bool) (k : ℕ) :
    (reachList n adj k).length = n * n := by
  cases k <;> simp [reachList]

private lemma reachList_getD (n : ℕ) (adj : ℕ → ℕ → Bool) (k u v : ℕ) (hu : u < n) (hv : v < n) :
    (reachList n adj k).getD (u * n + v) false = reachLe n adj k u v := by
  have hn : 0 < n := by omega
  induction k generalizing u v with
  | zero =>
    have hidx : u * n + v < n * n := by
      have : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right n hu
      nlinarith
    have hdiv : (u * n + v) / n = u := by
      rw [Nat.mul_comm u n, Nat.mul_add_div hn, Nat.div_eq_of_lt hv, Nat.add_zero]
    have hmod : (u * n + v) % n = v := by
      rw [Nat.mul_comm u n, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
    simp only [reachList, reachLe, List.getD_eq_getElem?_getD]
    rw [List.getElem?_map, List.getElem?_range hidx]
    simp [hdiv, hmod]
  | succ k ih =>
    have hidx : u * n + v < n * n := by
      have : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right n hu
      nlinarith
    have hdiv : (u * n + v) / n = u := by
      rw [Nat.mul_comm u n, Nat.mul_add_div hn, Nat.div_eq_of_lt hv, Nat.add_zero]
    have hmod : (u * n + v) % n = v := by
      rw [Nat.mul_comm u n, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
    simp only [reachList, reachLe, List.getD_eq_getElem?_getD]
    rw [List.getElem?_map, List.getElem?_range hidx]
    simp only [Option.map_some, Option.getD_some, hdiv, hmod]
    have h1 := ih u v hu hv
    simp only [List.getD_eq_getElem?_getD] at h1
    rw [h1]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range]
    refine exists_congr fun w => and_congr_right fun hwlt => ?_
    have h2 := ih u w hu hwlt
    simp only [List.getD_eq_getElem?_getD] at h2
    rw [h2]

private lemma primrec_getD_false : Primrec₂ (fun l : List Bool => fun idx : ℕ => l.getD idx false) := by
  change Primrec (fun p : List Bool × ℕ => p.1.getD p.2 false)
  refine Primrec.of_eq
    (Primrec.option_casesOn Primrec.list_getElem? (Primrec.const false) (Primrec.to₂ Primrec.snd)) ?_
  rintro ⟨l, q⟩
  dsimp only
  rw [List.getD_eq_getElem?_getD]
  cases l[q]? <;> rfl

private lemma primrec_reachList {α : Type} [Primcodable α]
    {fn : α → ℕ} {fadj : α → ℕ × ℕ → Bool}
    (hfn : Primrec fn) (hfadj : Primrec₂ fadj) :
    Primrec (fun a => reachList (fn a) (fun u v => fadj a (u, v)) (fn a)) := by
  have hbase : Primrec (fun a =>
      (List.range (fn a * fn a)).map (fun idx => decide (idx / fn a = idx % fn a))) :=
    primrec_list_map (primrec_list_range.comp (Primrec.nat_mul.comp hfn hfn))
      (primrec_eq_b.comp
        (Primrec.nat_div.comp Primrec.snd (hfn.comp Primrec.fst))
        (Primrec.nat_mod.comp Primrec.snd (hfn.comp Primrec.fst)))
  have hstep : Primrec₂ (fun a : α => fun p : ℕ × List Bool =>
      (List.range (fn a * fn a)).map (fun idx =>
        p.2.getD idx false ||
          (List.range (fn a)).any (fun w =>
            p.2.getD ((idx / fn a) * fn a + w) false && fadj a (w, idx % fn a)))) := by
    refine primrec_list_map
      (primrec_list_range.comp (Primrec.nat_mul.comp (hfn.comp Primrec.fst) (hfn.comp Primrec.fst))) ?_
    have ha : Primrec (fun q : (α × (ℕ × List Bool)) × ℕ => q.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hprev : Primrec (fun q : (α × (ℕ × List Bool)) × ℕ => q.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hidx : Primrec (fun q : (α × (ℕ × List Bool)) × ℕ => q.2) := Primrec.snd
    refine primrec_or_b.comp (primrec_getD_false.comp hprev hidx) ?_
    refine primrec_list_any (primrec_list_range.comp (hfn.comp ha)) ?_
    have ha' : Primrec (fun r : ((α × (ℕ × List Bool)) × ℕ) × ℕ => r.1.1.1) := ha.comp Primrec.fst
    have hprev' : Primrec (fun r : ((α × (ℕ × List Bool)) × ℕ) × ℕ => r.1.1.2.2) := hprev.comp Primrec.fst
    have hidx' : Primrec (fun r : ((α × (ℕ × List Bool)) × ℕ) × ℕ => r.1.2) := hidx.comp Primrec.fst
    have hw : Primrec (fun r : ((α × (ℕ × List Bool)) × ℕ) × ℕ => r.2) := Primrec.snd
    have hn' := hfn.comp ha'
    have hu' := Primrec.nat_div.comp hidx' hn'
    have hv' := Primrec.nat_mod.comp hidx' hn'
    exact primrec_and_b.comp
      (primrec_getD_false.comp hprev' (Primrec.nat_add.comp (Primrec.nat_mul.comp hu' hn') hw))
      (hfadj.comp ha' (hw.pair hv'))
  have hrec := Primrec.nat_rec' hfn hbase hstep
  refine Primrec.of_eq hrec fun a => ?_
  suffices ∀ k, Nat.rec
      ((List.range (fn a * fn a)).map (fun idx => decide (idx / fn a = idx % fn a)))
      (fun _ prev => (List.range (fn a * fn a)).map (fun idx =>
        prev.getD idx false ||
          (List.range (fn a)).any (fun w =>
            prev.getD ((idx / fn a) * fn a + w) false && fadj a (w, idx % fn a)))) k =
      reachList (fn a) (fun u v => fadj a (u, v)) k from this (fn a)
  intro k
  induction k with
  | zero => rfl
  | succ m ih => simp only [reachList, ← ih]

private lemma primrec_reachLe_n {α : Type} [Primcodable α]
    {fn : α → ℕ} {fadj : α → ℕ × ℕ → Bool} {fu fv : α → ℕ}
    (hfn : Primrec fn) (hfadj : Primrec₂ fadj) (hfu : Primrec fu) (hfv : Primrec fv)
    (hbd : ∀ a, fu a < fn a ∧ fv a < fn a) :
    Primrec (fun a => reachLe (fn a) (fun u v => fadj a (u, v)) (fn a) (fu a) (fv a)) := by
  have hr := primrec_reachList hfn hfadj
  exact Primrec.of_eq
    (primrec_getD_false.comp hr (Primrec.nat_add.comp (Primrec.nat_mul.comp hfu hfn) hfv))
    (fun a => reachList_getD (fn a) (fun u v => fadj a (u, v)) (fn a) (fu a) (fv a)
      (hbd a).1 (hbd a).2)

private lemma primrec_mem_list {α β : Type} [Primcodable α] [Primcodable β] [DecidableEq β]
    {fl : α → List β} {fx : α → β} (hfl : Primrec fl) (hfx : Primrec fx) :
    Primrec (fun a => decide (fx a ∈ fl a)) := by
  have h : (fun a => decide (fx a ∈ fl a)) = fun a => (fl a).any (fun y => decide (fx a = y)) := by
    funext a
    by_cases hm : fx a ∈ fl a
    · simp only [hm, decide_true]; exact (List.any_eq_true.mpr ⟨fx a, hm, by simp⟩).symm
    · simp only [hm, decide_false]
      cases h2 : (fl a).any (fun y => decide (fx a = y))
      · rfl
      · obtain ⟨y, hy, heq⟩ := List.any_eq_true.mp h2
        simp only [decide_eq_true_eq] at heq
        exact absurd (heq ▸ hy) hm
  rw [h]
  exact primrec_list_any hfl (primrec_eq_b.comp (hfx.comp Primrec.fst) Primrec.snd)

private lemma primrec_rl_main_nat :
    Primrec (fun p : ℕ × ℕ => reachList p.1 (stratAdj p.1 p.2) p.1) :=
  primrec_reachList (fn := fun p : ℕ × ℕ => p.1)
    (fadj := fun p uv => stratAdj p.1 p.2 uv.1 uv.2)
    Primrec.fst primrec_stratAdj

private lemma primrec_rl_ge_nat :
    Primrec (fun p : (ℕ × List ℕ) × (ℕ × ℕ) =>
      reachList p.1.1 (stratAdjGe p.1.1 p.1.2 p.2.1 p.2.2) p.1.1) :=
  primrec_reachList (fn := fun p : (ℕ × List ℕ) × (ℕ × ℕ) => p.1.1)
    (fadj := fun p uv => stratAdjGe p.1.1 p.1.2 p.2.1 p.2.2 uv.1 uv.2)
    (Primrec.fst.comp Primrec.fst) primrec_stratAdjGe

private lemma primrec_pos_ge_nat :
    Primrec (fun r : ((ℕ × List ℕ) × ℕ) × ℕ =>
      (List.range r.1.1.1).any (fun w =>
        stratAdjGe r.1.1.1 r.1.1.2 r.1.2 (r.1.1.2.getD r.2 0) r.2 w &&
        (reachList r.1.1.1
          (stratAdjGe r.1.1.1 r.1.1.2 r.1.2 (r.1.1.2.getD r.2 0))
          r.1.1.1).getD (w * r.1.1.1 + r.2) false)) := by
  have hn : Primrec (fun r : ((ℕ × List ℕ) × ℕ) × ℕ => r.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hprio : Primrec (fun r : ((ℕ × List ℕ) × ℕ) × ℕ => r.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hcode : Primrec (fun r : ((ℕ × List ℕ) × ℕ) × ℕ => r.1.2) := Primrec.snd.comp Primrec.fst
  have hq : Primrec (fun r : ((ℕ × List ℕ) × ℕ) × ℕ => r.2) := Primrec.snd
  have hprio_q := primrec_getD0.comp hprio hq
  have hrl_ge := primrec_rl_ge_nat.comp ((hn.pair hprio).pair (hcode.pair hprio_q))
  refine primrec_list_any (primrec_list_range.comp hn) ?_
  have hr' : Primrec (fun s : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ => s.1) := Primrec.fst
  have hw : Primrec (fun s : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ => s.2) := Primrec.snd
  exact primrec_and_b.comp
    (primrec_stratAdjGe.comp
      ((((hn.comp hr').pair (hprio.comp hr')).pair ((hcode.comp hr').pair (hprio_q.comp hr'))).pair
        ((hq.comp hr').pair hw)))
    (primrec_getD_false.comp (hrl_ge.comp hr')
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hw (hn.comp hr')) (hq.comp hr')))

private lemma primrec_checkStrat_row_nat :
    Primrec (fun r : (((ℕ × List ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
      if (reachList r.1.1.1.1 (stratAdj r.1.1.1.1 r.1.2.2) r.1.1.1.1).getD
          (r.1.2.1 * r.1.1.1.1 + r.2) false then
        let s := decodeStrat r.1.1.1.1 r.1.2.2 r.2
        decide ((r.2, s.1, s.2) ∈ r.1.1.2) &&
        (if r.1.1.1.2.getD r.2 0 % 2 = 1 then
          !((List.range r.1.1.1.1).any (fun w =>
            stratAdjGe r.1.1.1.1 r.1.1.1.2 r.1.2.2 (r.1.1.1.2.getD r.2 0) r.2 w &&
            (reachList r.1.1.1.1
              (stratAdjGe r.1.1.1.1 r.1.1.1.2 r.1.2.2 (r.1.1.1.2.getD r.2 0))
              r.1.1.1.1).getD (w * r.1.1.1.1 + r.2) false))
        else true)
      else true) := by
  have hn : Primrec (fun r : (((ℕ × List ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => r.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hprio : Primrec (fun r : (((ℕ × List ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => r.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hedges : Primrec (fun r : (((ℕ × List ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => r.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hq0 : Primrec (fun r : (((ℕ × List ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => r.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hcode : Primrec (fun r : (((ℕ × List ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => r.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hq : Primrec (fun r : (((ℕ × List ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => r.2) :=
    Primrec.snd
  have hcond1 := primrec_getD_false.comp (primrec_rl_main_nat.comp (hn.pair hcode))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hq0 hn) hq)
  have hdec := primrec_decodeStrat.comp ((hn.pair hcode).pair hq)
  have hmem := primrec_mem_list hedges (hq.pair hdec)
  have hprio_q := primrec_getD0.comp hprio hq
  have hodd := primrec_eq_b.comp (Primrec.nat_mod.comp hprio_q (Primrec.const 2)) (Primrec.const 1)
  have hpos_ge := primrec_pos_ge_nat.comp (((hn.pair hprio).pair hcode).pair hq)
  have hodd_part : Primrec (fun r : (((ℕ × List ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
      if r.1.1.1.2.getD r.2 0 % 2 = 1 then
        !((List.range r.1.1.1.1).any (fun w =>
          stratAdjGe r.1.1.1.1 r.1.1.1.2 r.1.2.2 (r.1.1.1.2.getD r.2 0) r.2 w &&
          (reachList r.1.1.1.1
            (stratAdjGe r.1.1.1.1 r.1.1.1.2 r.1.2.2 (r.1.1.1.2.getD r.2 0))
            r.1.1.1.1).getD (w * r.1.1.1.1 + r.2) false))
      else true) :=
    Primrec.of_eq (Primrec.cond hodd (primrec_not_b.comp hpos_ge) (Primrec.const true))
      (fun r => by by_cases h : r.1.1.1.2.getD r.2 0 % 2 = 1 <;> simp [h])
  have hbody := primrec_and_b.comp hmem hodd_part
  refine Primrec.of_eq (Primrec.cond hcond1 hbody (Primrec.const true)) ?_
  intro r
  dsimp only
  cases (reachList r.1.1.1.1 (stratAdj r.1.1.1.1 r.1.2.2) r.1.1.1.1).getD
      (r.1.2.1 * r.1.1.1.1 + r.2) false
  · simp only [cond_false, ite_false, Bool.false_eq_true]
  · simp only [cond_true, ite_true, Prod.mk.eta]
    congr 1
    exact decide_eq_decide.mpr Iff.rfl

private lemma primrec_checkStrat_nat :
    Primrec (fun p : ((ℕ × List ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ) =>
      decide (p.2.1 < p.1.1.1) &&
      (List.range p.1.1.1).all (fun q =>
        if (reachList p.1.1.1 (stratAdj p.1.1.1 p.2.2) p.1.1.1).getD (p.2.1 * p.1.1.1 + q) false then
          let s := decodeStrat p.1.1.1 p.2.2 q
          decide ((q, s.1, s.2) ∈ p.1.2) &&
          (if p.1.1.2.getD q 0 % 2 = 1 then
            !((List.range p.1.1.1).any (fun w =>
              stratAdjGe p.1.1.1 p.1.1.2 p.2.2 (p.1.1.2.getD q 0) q w &&
              (reachList p.1.1.1
                (stratAdjGe p.1.1.1 p.1.1.2 p.2.2 (p.1.1.2.getD q 0))
                p.1.1.1).getD (w * p.1.1.1 + q) false))
          else true)
        else true)) := by
  have hn : Primrec (fun p : ((ℕ × List ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ) => p.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hq0 : Primrec (fun p : ((ℕ × List ℕ) × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  exact primrec_and_b.comp (primrec_lt_b.comp hq0 hn)
    (primrec_list_all (primrec_list_range.comp hn) primrec_checkStrat_row_nat)

private lemma primrec_checkStrat :
    Primrec (fun p : (PTA × ℕ) × ℕ => checkStrat p.1.1 p.1.2 p.2) := by
  have hA : Primrec (fun p : (PTA × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hq0 : Primrec (fun p : (PTA × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have hcode : Primrec (fun p : (PTA × ℕ) × ℕ => p.2) := Primrec.snd
  have hcomp := primrec_checkStrat_nat.comp
    ((((primrec_pta_states.comp hA).pair (primrec_pta_prio.comp hA)).pair (primrec_ptaEdges.comp hA)).pair
      (hq0.pair hcode))
  refine Primrec.of_eq hcomp ?_
  rintro ⟨⟨A, q₀⟩, code⟩
  dsimp only
  unfold checkStrat
  by_cases hq : q₀ < A.states
  · simp only [hq, decide_true, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range]
    refine forall_congr' fun q => imp_congr_right fun hqlt => ?_
    rw [reachList_getD A.states (stratAdj A.states code) A.states q₀ q hq hqlt]
    cases reachLe A.states (stratAdj A.states code) A.states q₀ q with
    | false => simp
    | true =>
      simp only [ite_true]
      by_cases hodd : A.prio.getD q 0 % 2 = 1
      · simp only [hodd, ite_true]
        have hpos : ((List.range A.states).any (fun w =>
            stratAdjGe A.states A.prio code (A.prio.getD q 0) q w &&
            (reachList A.states (stratAdjGe A.states A.prio code (A.prio.getD q 0)) A.states).getD (w * A.states + q) false)) =
            posReach A.states (stratAdjGe A.states A.prio code (A.prio.getD q 0)) q q := by
          unfold posReach
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, List.mem_range]
          refine exists_congr fun w => and_congr_right fun hwlt => ?_
          rw [reachList_getD A.states _ A.states w q hwlt hqlt]
        rw [hpos]
      · simp only [hodd, ite_false]
  · simp [hq]

private lemma primrec_ptaEmptyBool : Primrec ptaEmptyBool := by
  unfold ptaEmptyBool
  refine primrec_list_any primrec_pta_init ?_
  have hA : Primrec (fun p : PTA × ℕ => p.1) := Primrec.fst
  have hn := primrec_pta_states.comp hA
  have hbound := primrec_pow.comp (Primrec.nat_mul.comp hn hn) hn
  exact primrec_list_any (primrec_list_range.comp hbound) primrec_checkStrat

theorem primrec_ptaEmptyTuple :
    Primrec (fun t : ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ) => ptaEmptyBool (PTA.ofTuple t)) :=
  primrec_ptaEmptyBool.comp Primrec.of_equiv_symm

theorem ptaEmptyTuple_iff (A : ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ)) :
    ptaEmptyBool (PTA.ofTuple A) = true ↔
      ∃ (τ : List Bool → ℕ) (ρ : List Bool → ℕ),
        (∀ w, τ w < 2 ^ A.1) ∧
        ρ [] ∈ A.2.2.1 ∧ (∀ w, ρ w < A.2.1) ∧
        (∀ w, (ρ w, τ w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ A.2.2.2.2) ∧
        ∀ dir : ℕ → Bool,
          ParityGood (fun n => A.2.2.2.1.getD (ρ (List.ofFn (fun i : Fin n => dir i.val))) 0) := by
  rw [ptaEmptyBool_iff (PTA.ofTuple A)]
  simp only [PTA.ofTuple, PTA.Accepts, treePath_eq_ofFn]
  constructor
  · rintro ⟨τ, hlt, ρ, h1, h2, h3, h4⟩
    exact ⟨τ, ρ, hlt, h1, h2, h3, h4⟩
  · rintro ⟨τ, ρ, hlt, h1, h2, h3, h4⟩
    exact ⟨τ, hlt, ρ, h1, h2, h3, h4⟩

end OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H2

theorem chase_r1_h3_r2_h2 : OMA.R_restricted_chase_termination_guarded_multihead_R1_H3_R2.H2 :=
  ⟨fun t => OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H2.ptaEmptyBool
      (OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H2.PTA.ofTuple t),
   OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H2.primrec_ptaEmptyTuple.to_comp,
   OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H2.ptaEmptyTuple_iff⟩

end

section -- restricted-chase-termination-guarded-multihead.R1.H3.R2.H3.lean (verbatim; 0 declarations already emitted)
-- Credit: @bigdegenenergy
-- Rabin complementation: positional determinacy of parity games, then a merging
-- determinisation of the word language of refuted branches, then primitive recursive tables.

namespace OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H3

def Good (p : ℕ → ℕ) : Prop :=
  ∃ c, Even c ∧ (∀ N, ∃ n ≥ N, p n = c) ∧ (∃ N, ∀ n ≥ N, c ≤ p n)

lemma good_tail (p : ℕ → ℕ) (k : ℕ) : Good (fun n => p (n + k)) ↔ Good p := by
  constructor
  · rintro ⟨c, ec, h1, N, h2⟩
    refine ⟨c, ec, fun M => ?_, N + k, fun n hn => ?_⟩
    · obtain ⟨n, hn, e⟩ := h1 M
      exact ⟨n + k, by omega, e⟩
    · have := h2 (n - k) (by omega)
      simpa [Nat.sub_add_cancel (show k ≤ n by omega)] using this
  · rintro ⟨c, ec, h1, N, h2⟩
    refine ⟨c, ec, fun M => ?_, N, fun n hn => h2 _ (by omega)⟩
    obtain ⟨n, hn, e⟩ := h1 (M + k)
    exact ⟨n - k, by omega, by simpa [Nat.sub_add_cancel (show k ≤ n by omega)] using e⟩

section Game
variable {V : Type}

structure Reg (E : V → V → Prop) (own : V → Bool) (O : (ℕ → V) → Prop) (b : Bool)
    (U X Z : Set V) (σ : V → V) : Prop where
  sub : Z ⊆ U
  dis : ∀ v ∈ Z, v ∉ X
  me : ∀ v ∈ Z, own v = b → E v (σ v) ∧ (σ v ∈ Z ∨ σ v ∈ X)
  opp : ∀ v ∈ Z, own v ≠ b → ∀ v' ∈ U, E v v' → v' ∈ Z ∨ v' ∈ X
  play : ∀ π : ℕ → V, (∀ n, π n ∈ Z) → (∀ n, E (π n) (π (n+1))) →
    (∀ n, own (π n) = b → π (n+1) = σ (π n)) → O π

variable {E : V → V → Prop} {own : V → Bool} {O : (ℕ → V) → Prop} {b : Bool} {U X : Set V}

lemma reg_max (hO : ∀ π k, O (fun n => π (n + k)) → O π) :
    ∃ Z σ, Reg E own O b U X Z σ ∧ ∀ Z' σ', Reg E own O b U X Z' σ' → Z' ⊆ Z := by
  classical
  let I := {p : Set V × (V → V) // Reg E own O b U X p.1 p.2}
  obtain ⟨_, _⟩ := exists_wellOrder I
  let Z : Set V := {v | ∃ i : I, v ∈ i.1.1}
  have key : ∀ v, v ∈ Z → ∃ i : I, v ∈ i.1.1 ∧ ∀ j : I, v ∈ j.1.1 → i ≤ j := by
    rintro v ⟨i, hi⟩
    obtain ⟨m, hm, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := I)) {i : I | v ∈ i.1.1} ⟨i, hi⟩
    exact ⟨m, hm, fun j hj => not_lt.mp (hmin j hj)⟩
  choose m hm hmin using key
  have disj : ∀ v ∈ Z, v ∉ X := fun v ⟨i, hi⟩ => i.2.dis v hi
  have subU : Z ⊆ U := fun v ⟨i, hi⟩ => i.2.sub hi
  refine ⟨Z, fun v => if h : v ∈ Z then (m v h).1.2 v else v, ⟨subU, disj, ?_, ?_, ?_⟩, ?_⟩
  · intro v hv ov
    simp only [hv, dif_pos]
    obtain ⟨e, h⟩ := (m v hv).2.me v (hm v hv) ov
    exact ⟨e, h.imp (fun h => ⟨_, h⟩) id⟩
  · intro v hv ov v' hv' e
    exact ((m v hv).2.opp v (hm v hv) ov v' hv' e).imp (fun h => ⟨_, h⟩) id
  · intro π hπ hE hσ
    let i := fun n => m (π n) (hπ n)
    have stay : ∀ n, ∀ j : I, π n ∈ j.1.1 → j = i n → π (n+1) ∈ j.1.1 := by
      rintro n j hj rfl
      by_cases ov : own (π n) = b
      · have e := hσ n ov
        simp only [hπ n, dif_pos] at e
        rcases ((i n).2.me (π n) hj ov).2 with h | h
        · rw [e]; exact h
        · rw [← e] at h
          exact absurd h (disj _ (hπ _))
      · exact ((i n).2.opp (π n) hj ov _ (subU (hπ _)) (hE n)).resolve_right (disj _ (hπ _))
    have anti : Antitone i := antitone_nat_of_succ_le fun n =>
      hmin _ _ _ (stay n (i n) (hm _ _) rfl)
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := WellFounded.has_min (wellFounded_lt (α := I)) (Set.range i) ⟨_, 0, rfl⟩
    have const : ∀ n, i (n + k) = i k := fun n =>
      le_antisymm (anti (by omega)) (not_lt.mp (hk _ ⟨_, rfl⟩))
    apply hO π k
    refine (i k).2.play _ (fun n => ?_) (fun n => ?_) (fun n ov => ?_)
    · rw [← const n]; exact hm _ _
    · have := hE (n + k)
      simpa [Nat.add_right_comm] using this
    · have := hσ (n + k) ov
      simp only [hπ (n+k), dif_pos] at this
      rw [← const n]
      simpa [Nat.add_right_comm] using this
  · intro Z' σ' h v hv
    exact ⟨⟨(Z', σ'), h⟩, hv⟩

open Classical in
lemma reg_ext (hO : ∀ π k, O (fun n => π (n + k)) → O π) {Z Z' : Set V} {σ σ' : V → V}
    (h : Reg E own O b U X Z σ) (h' : Reg E own O b U (X ∪ Z) Z' σ') :
    Reg E own O b U X (Z ∪ Z') (fun v => if v ∈ Z then σ v else σ' v) := by
  have nZ : ∀ v ∈ Z', v ∉ Z := fun v hv hz => h'.dis v hv (Or.inr hz)
  have disj : ∀ v ∈ Z ∪ Z', v ∉ X := by
    rintro v (hv | hv)
    · exact h.dis v hv
    · exact fun hx => h'.dis v hv (Or.inl hx)
  refine ⟨Set.union_subset h.sub h'.sub, disj, ?_, ?_, ?_⟩
  · rintro v hv ov
    by_cases z : v ∈ Z
    · simp only [z, if_true]
      obtain ⟨e, g⟩ := h.me v z ov
      exact ⟨e, g.imp Or.inl id⟩
    · simp only [z, if_false]
      obtain ⟨e, g⟩ := h'.me v (hv.resolve_left z) ov
      refine ⟨e, ?_⟩
      rcases g with g | g | g
      exacts [Or.inl (Or.inr g), Or.inr g, Or.inl (Or.inl g)]
  · rintro v (hv | hv) ov v' hv' e
    · exact (h.opp v hv ov v' hv' e).imp Or.inl id
    · rcases h'.opp v hv ov v' hv' e with g | g | g
      exacts [Or.inl (Or.inr g), Or.inr g, Or.inl (Or.inl g)]
  · intro π hπ hE hσ
    by_cases ex : ∃ k, π k ∈ Z
    · obtain ⟨k, hk⟩ := ex
      have all : ∀ n, π (n + k) ∈ Z := by
        intro n
        induction n with
        | zero => simpa using hk
        | succ n ih =>
          have e : n + 1 + k = n + k + 1 := by omega
          rw [e]
          by_cases ov : own (π (n+k)) = b
          · have q := hσ (n+k) ov
            simp only [ih, if_true] at q
            have g := (h.me _ ih ov).2
            rw [← q] at g
            exact g.resolve_right (disj _ (hπ _))
          · refine (h.opp _ ih ov _ ?_ (hE _)).resolve_right (disj _ (hπ _))
            exact (Set.union_subset h.sub h'.sub) (hπ _)
      apply hO π k
      refine h.play _ all (fun n => ?_) (fun n ov => ?_)
      · simpa [Nat.add_right_comm] using hE (n+k)
      · have := hσ (n+k) ov
        simp only [all n, if_true] at this
        simpa [Nat.add_right_comm] using this
    · push Not at ex
      refine h'.play π (fun n => (hπ n).resolve_left (ex n)) hE (fun n ov => ?_)
      have := hσ n ov
      simpa only [ex n, if_false] using this

lemma reg_closed (hO : ∀ π k, O (fun n => π (n + k)) → O π) {Z : Set V} {σ : V → V}
    (h : Reg E own O b U X Z σ) (mx : ∀ Z' σ', Reg E own O b U X Z' σ' → Z' ⊆ Z)
    {v : V} (hv : v ∈ U) (hx : v ∉ X)
    (c : (own v = b ∧ ∃ v', (v' ∈ Z ∨ v' ∈ X) ∧ E v v') ∨
      (own v ≠ b ∧ ∀ v' ∈ U, E v v' → v' ∈ Z ∨ v' ∈ X)) : v ∈ Z := by
  classical
  by_contra hz
  have hxz : v ∉ X ∪ Z := by rintro (g | g) <;> contradiction
  have : ∃ τ, Reg E own O b U (X ∪ Z) {v} τ := by
    rcases c with ⟨ov, v', m, e⟩ | ⟨ov, all⟩
    · refine ⟨fun _ => v', by simpa using hv, by simpa using hxz, ?_, ?_, ?_⟩
      · rintro w rfl _
        exact ⟨e, Or.inr (m.elim Or.inr Or.inl)⟩
      · rintro w rfl g; exact absurd ov g
      · intro π hπ _ hσ
        exfalso
        have h0 : π 0 = v := hπ 0
        have h1 : π 1 = v := hπ 1
        have := hσ 0 (by rw [h0]; exact ov)
        simp only [zero_add, h1] at this
        rw [← this] at m
        exact m.elim hz hx
    · refine ⟨fun _ => v, by simpa using hv, by simpa using hxz, ?_, ?_, ?_⟩
      · rintro w rfl g; exact absurd g ov
      · rintro w rfl _ v' hv' e
        exact Or.inr ((all v' hv' e).elim Or.inr Or.inl)
      · intro π hπ hE _
        exfalso
        have h0 : π 0 = v := hπ 0
        have h1 : π 1 = v := hπ 1
        have := hE 0
        simp only [zero_add, h1, h0] at this
        exact (all v hv this).elim hz hx
  obtain ⟨τ, hτ⟩ := this
  exact hz (mx _ _ (reg_ext hO h hτ) (Or.inr rfl))

lemma reg_empty (σ : V → V) : Reg E own O b U X ∅ σ :=
  ⟨by simp, by simp, by simp, by simp, fun π h => (h 0).elim⟩

def Wn (pr : V → ℕ) (b : Bool) (π : ℕ → V) : Prop := Good (fun n => pr (π n)) ↔ b = true

lemma wn_tail (pr : V → ℕ) (b : Bool) (π : ℕ → V) (k : ℕ)
    (h : Wn pr b (fun n => π (n + k))) : Wn pr b π := by
  unfold Wn at *
  rwa [good_tail (fun n => pr (π n)) k] at h

theorem determined (E : V → V → Prop) (own : V → Bool) (pr : V → ℕ) : ∀ (k c : ℕ) (U : Set V),
    (∀ v ∈ U, ∃ v' ∈ U, E v v') → (∀ v ∈ U, c ≤ pr v ∧ pr v < c + k) →
    ∃ (Z : Bool → Set V) (σ : Bool → V → V),
      (∀ b, Reg E own (Wn pr b) b U ∅ (Z b) (σ b)) ∧ ∀ v ∈ U, ∃ b, v ∈ Z b := by
  classical
  intro k
  induction k with
  | zero =>
    intro c U _ hp
    exact ⟨fun _ => ∅, fun _ => id, fun b => reg_empty _, fun v hv => by have := hp v hv; omega⟩
  | succ k ih =>
    intro c U tot hp
    obtain ⟨b, hb⟩ : ∃ b : Bool, (Even c ↔ b = true) := ⟨decide (Even c), by simp⟩
    obtain ⟨X, σX, rX, mX⟩ := reg_max (E := E) (own := own) (b := !b) (U := U) (X := ∅)
      (O := Wn pr (!b)) (wn_tail pr (!b))
    have notb : ∀ v, own v ≠ b → own v = !b := fun v h => by
      cases b <;> cases h' : own v <;> simp_all
    have notb' : ∀ v, own v = b → own v ≠ !b := fun v h => by rw [h]; cases b <;> simp
    let U1 := U \ X
    have opU1 : ∀ v ∈ U1, own v ≠ b → ∀ v' ∈ U, E v v' → v' ∈ U1 := by
      intro v hv ov v' hv' e
      refine ⟨hv', fun hx => hv.2 ?_⟩
      exact reg_closed (wn_tail pr (!b)) rX mX hv.1 (by simp) (Or.inl ⟨notb v ov, v', Or.inl hx, e⟩)
    have totU1 : ∀ v ∈ U1, ∃ v' ∈ U1, E v v' := by
      intro v hv
      by_cases ov : own v = b
      · by_contra g
        push Not at g
        refine hv.2 (reg_closed (wn_tail pr (!b)) rX mX hv.1 (by simp) (Or.inr ⟨notb' v ov, ?_⟩))
        intro v' hv' e
        by_contra g'
        exact g v' ⟨hv', fun hx => g' (Or.inl hx)⟩ e
      · obtain ⟨v', hv', e⟩ := tot v hv.1
        exact ⟨v', opU1 v hv ov v' hv' e, e⟩
    let N : Set V := {v | v ∈ U1 ∧ pr v = c}
    have hF : ∀ (π : ℕ → V) (k : ℕ), (fun _ : ℕ → V => False) (fun n => π (n+k)) →
      (fun _ : ℕ → V => False) π := fun _ _ h => h
    obtain ⟨Y, σY, rY, mY⟩ := reg_max (E := E) (own := own) (b := b) (U := U1) (X := N)
      (O := fun _ => False) hF
    let U2 : Set V := {v | v ∈ U1 ∧ v ∉ N ∧ v ∉ Y}
    have bU2 : ∀ v ∈ U2, own v = b → ∀ v' ∈ U1, E v v' → v' ∈ U2 := by
      intro v hv ov v' hv' e
      by_contra g
      apply hv.2.2
      refine reg_closed hF rY mY hv.1 hv.2.1 (Or.inl ⟨ov, v', ?_, e⟩)
      by_contra g'
      push Not at g'
      exact g ⟨hv', g'.2, g'.1⟩
    have totU2 : ∀ v ∈ U2, ∃ v' ∈ U2, E v v' := by
      intro v hv
      by_cases ov : own v = b
      · obtain ⟨v', hv', e⟩ := totU1 v hv.1
        exact ⟨v', bU2 v hv ov v' hv' e, e⟩
      · by_contra g
        push Not at g
        apply hv.2.2
        refine reg_closed hF rY mY hv.1 hv.2.1 (Or.inr ⟨ov, fun v' hv' e => ?_⟩)
        by_contra g'
        push Not at g'
        exact g v' ⟨hv', g'.2, g'.1⟩ e
    obtain ⟨Z, σ, rZ, cov⟩ := ih (c+1) U2 totU2 (fun v hv => by
      have h1 := hp v hv.1.1
      have h2 : pr v ≠ c := fun e => hv.2.1 ⟨hv.1, e⟩
      omega)
    have r' : Reg E own (Wn pr (!b)) (!b) U (∅ ∪ X) (Z (!b)) (σ (!b)) := by
      have r := rZ (!b)
      refine ⟨fun v hv => (r.sub hv).1.1, fun v hv => ?_, fun v hv ov => ?_, fun v hv ov v' hv' e => ?_, r.play⟩
      · rw [Set.empty_union]; exact (r.sub hv).1.2
      · obtain ⟨e, g⟩ := r.me v hv ov
        exact ⟨e, Or.inl (g.resolve_right (by simp))⟩
      · rw [Set.empty_union]
        by_cases hx : v' ∈ X
        · exact Or.inr hx
        · have ov' : own v = b := by
            by_contra g; exact ov (notb v g)
          have := bU2 v (r.sub hv) ov' v' ⟨hv', hx⟩ e
          exact Or.inl ((r.opp v hv ov v' this e).resolve_right (by simp))
    have empt : ∀ v ∈ U2, v ∈ Z b := by
      intro v hv
      obtain ⟨b', hb'⟩ := cov v hv
      by_cases h : b' = b
      · rwa [h] at hb'
      · have : b' = !b := by cases b <;> cases b' <;> simp_all
        rw [this] at hb'
        exact absurd (mX _ _ (reg_ext (wn_tail pr (!b)) rX r') (Or.inr hb')) hv.1.2
    choose! nx hnx using totU1
    let s : V → V := fun v => if v ∈ Y then σY v else if v ∈ U2 then σ b v else nx v
    have rU1 : Reg E own (Wn pr b) b U ∅ U1 s := by
      refine ⟨fun v hv => hv.1, by simp, fun v hv ov => ?_, fun v hv ov v' hv' e =>
        Or.inl (opU1 v hv ov v' hv' e), ?_⟩
      · by_cases hy : v ∈ Y
        · obtain ⟨e, g⟩ := rY.me v hy ov
          simp only [s, hy, if_true]
          exact ⟨e, Or.inl (g.elim (fun g => rY.sub g) (fun g => g.1))⟩
        · by_cases h2 : v ∈ U2
          · obtain ⟨e, g⟩ := (rZ b).me v (empt v h2) ov
            simp only [s, hy, h2, if_true, if_false]
            exact ⟨e, Or.inl ((rZ b).sub (g.resolve_right (by simp))).1⟩
          · simp only [s, hy, h2, if_false]
            exact ⟨(hnx v hv).2, Or.inl (hnx v hv).1⟩
      · intro π hπ hE hσ
        by_cases inf : ∀ M, ∃ n ≥ M, π n ∈ N
        · have ge : ∀ n, c ≤ pr (π n) := fun n => (hp _ (hπ n).1).1
          have io : ∀ M, ∃ n ≥ M, pr (π n) = c := fun M => by
            obtain ⟨n, hn, g⟩ := inf M
            exact ⟨n, hn, g.2⟩
          unfold Wn
          rw [← hb]
          constructor
          · rintro ⟨c', ec, h1, M, h2⟩
            obtain ⟨n, hn, g⟩ := io M
            obtain ⟨n', _, g'⟩ := h1 0
            have a1 := h2 n hn
            have a2 := ge n'
            dsimp only at a1 g'
            have : c' = c := by omega
            rwa [this] at ec
          · intro ec
            exact ⟨c, ec, io, 0, fun n _ => ge n⟩
        · push Not at inf
          obtain ⟨M, hM⟩ := inf
          have hY : ∀ n ≥ M, π n ∉ Y := by
            intro n hn hy
            have all : ∀ j, π (j + n) ∈ Y := by
              intro j
              induction j with
              | zero => simpa using hy
              | succ j ihj =>
                have e : j + 1 + n = j + n + 1 := by omega
                rw [e]
                have nN := hM (j+n+1) (by omega)
                by_cases ov : own (π (j+n)) = b
                · have q := hσ (j+n) ov
                  simp only [s, ihj, if_true] at q
                  have g := (rY.me _ ihj ov).2
                  rw [← q] at g
                  exact g.resolve_right nN
                · exact (rY.opp _ ihj ov _ (hπ _) (hE _)).resolve_right nN
            refine rY.play (fun j => π (j+n)) all (fun j => ?_) (fun j ov => ?_)
            · simpa [Nat.add_right_comm] using hE (j+n)
            · have := hσ (j+n) ov
              simp only [s, all j, if_true] at this
              simpa [Nat.add_right_comm] using this
          have h2 : ∀ n, π (n + M) ∈ U2 := fun n =>
            ⟨hπ _, hM _ (by omega), hY _ (by omega)⟩
          apply wn_tail pr b π M
          refine (rZ b).play _ (fun n => empt _ (h2 n)) (fun n => ?_) (fun n ov => ?_)
          · simpa [Nat.add_right_comm] using hE (n+M)
          · have := hσ (n+M) ov
            simp only [s, h2 n, hY (n+M) (by omega), if_true, if_false] at this
            simpa [Nat.add_right_comm] using this
    refine ⟨fun b' => if b' = b then U1 else X, fun b' => if b' = b then s else σX, ?_, ?_⟩
    · intro b'
      by_cases h : b' = b
      · subst h; simpa using rU1
      · have : b' = !b := by cases b <;> cases b' <;> simp_all
        subst this
        simpa using rX
    · intro v hv
      by_cases hx : v ∈ X
      · exact ⟨!b, by simpa using hx⟩
      · exact ⟨b, by simpa using ⟨hv, hx⟩⟩

end Game

section DPA
variable {S : Type} [DecidableEq S] (one : S) (acc : S → S → Bool)

def cnd (f : S → S) (L : List (S × List S)) : List (S × List S) :=
  L.map (fun x => (f x.1, x.2)) ++ [(one, L.map (fun x => f x.1))]
def slot (C : List (S × List S)) (j : ℕ) : ℕ :=
  (C.map Prod.fst).idxOf (C.getD j (one, [])).1
def kp (C : List (S × List S)) : List (S × List S) :=
  ((List.range C.length).filter (fun j => decide (slot one C j = j))).map
    (fun j => C.getD j (one, []))
def ev (C : List (S × List S)) : List ℕ :=
  (List.range C.length).flatMap fun j => if slot one C j = j then [] else
    (2*j+1) :: if acc ((C.getD j (one, [])).2.getD 0 one)
      ((C.getD j (one, [])).2.getD (slot one C j) one) = true then [2 * slot one C j + 2] else []
def prj (C : List (S × List S)) : ℕ := (ev one acc C).foldr min (2 * C.length + 1)
def dstep (f : S → S) (d : ℕ × List (S × List S)) : ℕ × List (S × List S) :=
  (prj one acc (cnd one f d.2), kp one (cnd one f d.2))
def dinit : ℕ × List (S × List S) := (1, [(one, [])])

variable (f : ℕ → S → S)

def vv (p : ℕ) : ℕ → S
  | 0 => one
  | n+1 => if n + 1 ≤ p then one else f n (vv p n)

def DD : ℕ → ℕ × List (S × List S)
  | 0 => dinit one
  | n+1 => dstep one acc (f n) (DD n)

lemma vv_le {p n : ℕ} (h : n ≤ p) : vv one f p n = one := by
  cases n with
  | zero => rfl
  | succ n => simp [vv, h]

lemma vv_succ {p n : ℕ} (h : p ≤ n) : vv one f p (n+1) = f n (vv one f p n) := by
  simp [vv, show ¬ n + 1 ≤ p by omega]

lemma vv_persist {p q m : ℕ} (hp : p ≤ m) (hq : q ≤ m) (h : vv one f p m = vv one f q m) :
    ∀ n ≥ m, vv one f p n = vv one f q n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih => rw [vv_succ one f (by omega), vv_succ one f (by omega), ih]

def act (n p : ℕ) : Prop := ∀ p' < p, vv one f p' n ≠ vv one f p n

lemma act_anti {p m n : ℕ} (hp : p ≤ m) (hm : m ≤ n) (h : act one f n p) : act one f m p :=
  fun p' hp' e => h p' hp' (vv_persist one f (by omega) hp e n hm)

lemma act_rep (n p : ℕ) : ∃ r ≤ p, act one f n r ∧ vv one f r n = vv one f p n := by
  classical
  have ex : ∃ r, vv one f r n = vv one f p n := ⟨p, rfl⟩
  refine ⟨Nat.find ex, Nat.find_min' ex rfl, fun p' hp' e => ?_, Nat.find_spec ex⟩
  exact Nat.find_min ex hp' (e.trans (Nat.find_spec ex))

open Classical in
noncomputable def PL (n : ℕ) : List ℕ := (List.range (n+1)).filter (fun p => decide (act one f n p))

noncomputable def QQ (n : ℕ) : List ℕ := PL one f n ++ [n+1]

noncomputable def sn : ℕ → List S
  | 0 => []
  | q+1 => (PL one f q).map (fun p => vv one f p (q+1))

lemma mem_PL {n p : ℕ} : p ∈ PL one f n ↔ p ≤ n ∧ act one f n p := by
  simp [PL, Nat.lt_succ_iff]

lemma mem_QQ {n p : ℕ} : p ∈ QQ one f n ↔ (p ≤ n ∧ act one f n p) ∨ p = n + 1 := by
  simp [QQ, mem_PL]

open Classical in
lemma PL_succ (n : ℕ) :
    PL one f (n+1) = (QQ one f n).filter (fun p => decide (act one f (n+1) p)) := by
  unfold QQ PL
  rw [List.range_succ (n := n+1), List.filter_append, List.filter_append, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro p hp
  have hp' : p ≤ n := by simpa [Nat.lt_succ_iff] using hp
  have := act_anti one f hp' (Nat.le_succ n)
  by_cases h : act one f (n+1) p
  · simp [h, this h]
  · simp [h]

lemma QQ_sorted (n : ℕ) : (QQ one f n).Pairwise (· < ·) := by
  unfold QQ
  rw [List.pairwise_append]
  refine ⟨List.Pairwise.filter _ List.pairwise_lt_range, by simp, fun a ha b hb => ?_⟩
  have := (mem_PL one f).1 ha
  simp at hb
  omega

lemma QQ_lt {n i j a b : ℕ} (hi : (QQ one f n)[i]? = some a) (hj : (QQ one f n)[j]? = some b)
    (h : i < j) : a < b := by
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hj
  exact List.pairwise_iff_getElem.1 (QQ_sorted one f n) i j hi' hj' h

noncomputable def gg (n p : ℕ) : S × List S := (vv one f p (n+1), sn one f p)

lemma list_range_eq (Q : List ℕ) : Q = (List.range Q.length).map (fun j => Q.getD j 0) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h1]

lemma slot_eq {n i j r q : ℕ} (hi : (QQ one f n)[i]? = some r) (ar : act one f (n+1) r)
    (hj : (QQ one f n)[j]? = some q) (e : vv one f r (n+1) = vv one f q (n+1)) :
    slot one ((QQ one f n).map (gg one f n)) j = i := by
  have h1 : slot one ((QQ one f n).map (gg one f n)) j =
      ((QQ one f n).map (fun p => vv one f p (n+1))).idxOf (vv one f q (n+1)) := by
    unfold slot
    simp [List.getD_eq_getElem?_getD, hj, gg, Function.comp_def]
  rw [h1]
  set l := (QQ one f n).map (fun p => vv one f p (n+1)) with hl
  have hil : l[i]? = some (vv one f q (n+1)) := by simp [hl, hi, e]
  obtain ⟨hi', hie⟩ := List.getElem?_eq_some_iff.1 hil
  have mem : vv one f q (n+1) ∈ l := hie ▸ List.getElem_mem hi'
  have lt := List.idxOf_lt_length_of_mem mem
  have ge := List.getElem_idxOf lt
  apply le_antisymm
  · by_contra g
    push Not at g
    have := List.not_of_lt_findIdx (p := (· == vv one f q (n+1))) (xs := l) (i := i) g
    simp [hie] at this
  · by_contra g
    push Not at g
    have lt' : l.idxOf (vv one f q (n+1)) < (QQ one f n).length := by simpa [hl] using lt
    have h2 := QQ_lt one f (List.getElem?_eq_getElem lt') hi g
    refine ar _ h2 ?_
    rw [e]
    simp only [hl, List.getElem_map] at ge
    exact ge

lemma QQ_rep {n j q : ℕ} (hj : (QQ one f n)[j]? = some q) :
    ∃ i r : ℕ, (QQ one f n)[i]? = some r ∧ act one f (n+1) r ∧
      vv one f r (n+1) = vv one f q (n+1) := by
  classical
  obtain ⟨r, hr, ar, e⟩ := act_rep one f (n+1) q
  have hq : q ≤ n + 1 := by
    have := (mem_QQ one f).1 (List.mem_of_getElem? hj)
    omega
  have : r ∈ PL one f (n+1) := (mem_PL one f).2 ⟨by omega, ar⟩
  rw [PL_succ] at this
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (List.mem_of_mem_filter this)
  exact ⟨i, r, hi, ar, e⟩

lemma slot_self {n j q : ℕ} (hj : (QQ one f n)[j]? = some q) :
    slot one ((QQ one f n).map (gg one f n)) j = j ↔ act one f (n+1) q := by
  constructor
  · intro h
    obtain ⟨i, r, hi, ar, e⟩ := QQ_rep one f hj
    rw [slot_eq one f hi ar hj e] at h
    subst h
    rw [hi] at hj
    cases hj
    exact ar
  · intro h
    exact slot_eq one f hj h hj rfl

lemma kp_eq (n : ℕ) : kp one ((QQ one f n).map (gg one f n)) =
    (PL one f (n+1)).map (gg one f n) := by
  classical
  rw [PL_succ]
  conv_rhs => rw [list_range_eq (QQ one f n), List.filter_map, List.map_map]
  unfold kp
  rw [List.length_map]
  have : (List.range (QQ one f n).length).filter
      (fun j => decide (slot one ((QQ one f n).map (gg one f n)) j = j)) =
      (List.range (QQ one f n).length).filter
      ((fun p => decide (act one f (n+1) p)) ∘ fun j => (QQ one f n).getD j 0) := by
    apply List.filter_congr
    intro j hj
    have hj' : j < (QQ one f n).length := by simpa using hj
    have := slot_self one f (List.getElem?_eq_getElem hj')
    simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj',
      Option.getD_some, decide_eq_decide]
    exact this
  rw [this]
  apply List.map_congr_left
  intro j hj
  have hj' : j < (QQ one f n).length := by
    simpa using List.mem_of_mem_filter hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']

lemma cnd_eq {n : ℕ} (h : (DD one acc f n).2 = (PL one f n).map (fun p => (vv one f p n, sn one f p))) :
    cnd one (f n) (DD one acc f n).2 = (QQ one f n).map (gg one f n) := by
  rw [h]
  unfold cnd QQ
  rw [List.map_append, List.map_map, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro p hp
    have := ((mem_PL one f).1 hp).1
    simp [gg, vv_succ one f this]
  · simp only [List.map_cons, List.map_nil, gg, vv_le one f (le_refl (n+1)), sn]
    congr 2
    apply List.map_congr_left
    intro p hp
    have := ((mem_PL one f).1 hp).1
    simp [vv_succ one f this]

lemma DD_inv (n : ℕ) :
    (DD one acc f n).2 = (PL one f n).map (fun p => (vv one f p n, sn one f p)) := by
  induction n with
  | zero => simp [DD, dinit, PL, act, vv, sn]
  | succ n ih =>
    change kp one (cnd one (f n) (DD one acc f n).2) = _
    rw [cnd_eq one acc f ih, kp_eq]
    rfl

lemma DD_pr (n : ℕ) :
    (DD one acc f (n+1)).1 = prj one acc ((QQ one f n).map (gg one f n)) := by
  change prj one acc (cnd one (f n) (DD one acc f n).2) = _
  rw [cnd_eq one acc f (DD_inv one acc f n)]

lemma foldr_min_spec (l : List ℕ) (b : ℕ) :
    (∀ x ∈ l, l.foldr min b ≤ x) ∧ (l.foldr min b = b ∨ l.foldr min b ∈ l) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (h1 x hx)
    · simp only [List.foldr_cons]
      rcases min_choice a (t.foldr min b) with h | h
      · right; rw [h]; simp
      · rw [h]
        rcases h2 with h2 | h2
        · left; exact h2
        · right; exact List.mem_cons_of_mem _ h2

lemma mem_ev (C : List (S × List S)) (x : ℕ) : x ∈ ev one acc C ↔ ∃ j < C.length,
    slot one C j ≠ j ∧ (x = 2*j+1 ∨ (acc ((C.getD j (one, [])).2.getD 0 one)
      ((C.getD j (one, [])).2.getD (slot one C j) one) = true ∧ x = 2 * slot one C j + 2)) := by
  unfold ev
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j, hj, h⟩
    refine ⟨j, by simpa using hj, ?_⟩
    split_ifs at h with h1 h2
    · simp at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact ⟨h1, h.imp id fun h => ⟨h2, h⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact ⟨h1, Or.inl h⟩
  · rintro ⟨j, hj, h1, h⟩
    refine ⟨j, by simpa using hj, ?_⟩
    rw [if_neg h1]
    rcases h with h | ⟨h2, h⟩
    · simp [h]
    · rw [if_pos h2]; simp [h]

lemma gg_getD {n j q : ℕ} (hj : (QQ one f n)[j]? = some q) :
    (((QQ one f n).map (gg one f n)).getD j (one, [])).2 = sn one f q := by
  simp [List.getD_eq_getElem?_getD, hj, gg]

lemma E1 {n j q : ℕ} (hj : (QQ one f n)[j]? = some q) (h : ¬ act one f (n+1) q) :
    (DD one acc f (n+1)).1 ≤ 2*j+1 := by
  rw [DD_pr]
  apply (foldr_min_spec _ _).1
  rw [mem_ev]
  refine ⟨j, ?_, fun e => h ((slot_self one f hj).1 e), Or.inl rfl⟩
  simpa using (List.getElem?_eq_some_iff.1 hj).1

lemma E2 {n i j q r : ℕ} (hj : (QQ one f n)[j]? = some q) (h : ¬ act one f (n+1) q)
    (hi : (QQ one f n)[i]? = some r) (ar : act one f (n+1) r)
    (e : vv one f r (n+1) = vv one f q (n+1))
    (ha : acc ((sn one f q).getD 0 one) ((sn one f q).getD i one) = true) :
    (DD one acc f (n+1)).1 ≤ 2*i+2 := by
  rw [DD_pr]
  apply (foldr_min_spec _ _).1
  rw [mem_ev]
  refine ⟨j, ?_, fun e => h ((slot_self one f hj).1 e), Or.inr ?_⟩
  · simpa using (List.getElem?_eq_some_iff.1 hj).1
  · rw [slot_eq one f hi ar hj e, gg_getD one f hj]
    exact ⟨ha, rfl⟩

lemma E3 (n : ℕ) : (DD one acc f (n+1)).1 = 2*(QQ one f n).length+1 ∨
    ∃ j q : ℕ, (QQ one f n)[j]? = some q ∧ ¬ act one f (n+1) q ∧
      ((DD one acc f (n+1)).1 = 2*j+1 ∨ ∃ i r : ℕ, (QQ one f n)[i]? = some r ∧ act one f (n+1) r ∧
        vv one f r (n+1) = vv one f q (n+1) ∧
        acc ((sn one f q).getD 0 one) ((sn one f q).getD i one) = true ∧
        (DD one acc f (n+1)).1 = 2*i+2) := by
  rw [DD_pr]
  rcases (foldr_min_spec (ev one acc ((QQ one f n).map (gg one f n)))
    (2*((QQ one f n).map (gg one f n)).length+1)).2 with h | h
  · left; unfold prj; rw [h]; simp
  · right
    rw [mem_ev] at h
    obtain ⟨j, hj, h1, h⟩ := h
    have hj' : j < (QQ one f n).length := by simpa using hj
    have hq := List.getElem?_eq_getElem hj'
    refine ⟨j, _, hq, fun a => h1 ((slot_self one f hq).2 a), ?_⟩
    refine h.imp id ?_
    rintro ⟨ha, h⟩
    obtain ⟨i, r, hi, ar, e⟩ := QQ_rep one f hq
    rw [slot_eq one f hi ar hq e] at ha h
    rw [gg_getD one f hq] at ha
    exact ⟨i, r, hi, ar, e, ha, h⟩

lemma filt (P : ℕ → Bool) (p : ℕ) (hp : P p = true) : ∀ (l : List ℕ) (k : ℕ), l[k]? = some p →
    ∃ k' ≤ k, (l.filter P)[k']? = some p ∧
      ((∀ j < k, ∀ x, l[j]? = some x → P x = true) → k' = k) ∧
      ((∃ j < k, ∃ x, l[j]? = some x ∧ ¬ P x = true) → k' < k) := by
  intro l
  induction l with
  | nil => intro k h; simp at h
  | cons a t ih =>
    intro k h
    cases k with
    | zero =>
      simp at h
      subst h
      exact ⟨0, le_rfl, by simp [hp], fun _ => rfl, by rintro ⟨j, hj, _⟩; omega⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨k', hk, h1, h2, h3⟩ := ih k h
      by_cases ha : P a = true
      · refine ⟨k'+1, by omega, by simp [ha, h1], fun g => ?_, ?_⟩
        · rw [h2 fun j hj x hx => g (j+1) (by omega) x (by simpa using hx)]
        · rintro ⟨j, hj, x, hx, nx⟩
          cases j with
          | zero => simp at hx; subst hx; exact absurd ha nx
          | succ j =>
            have := h3 ⟨j, by omega, x, by simpa using hx, nx⟩
            omega
      · refine ⟨k', by omega, by simp [ha, h1], fun g => ?_, fun _ => by omega⟩
        exact absurd (g 0 (by omega) a (by simp)) ha

lemma QQ_next {n k p : ℕ} (h : (QQ one f n)[k]? = some p) (ap : act one f (n+1) p) :
    ∃ k' ≤ k, (QQ one f (n+1))[k']? = some p ∧
      ((∀ j < k, ∀ x, (QQ one f n)[j]? = some x → act one f (n+1) x) → k' = k) ∧
      ((∃ j < k, ∃ x, (QQ one f n)[j]? = some x ∧ ¬ act one f (n+1) x) → k' < k) := by
  classical
  obtain ⟨k', hk, h1, h2, h3⟩ := filt (fun p => decide (act one f (n+1) p)) p (by simpa using ap) _ k h
  refine ⟨k', hk, ?_, by simpa using h2, by simpa using h3⟩
  rw [← PL_succ] at h1
  unfold QQ
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1]
  exact h1

lemma snap {m i p : ℕ} (h : (QQ one f m)[i]? = some p) (hp : p ≤ m) :
    (sn one f (m+1)).getD i one = vv one f p (m+1) := by
  have : (PL one f m)[i]? = some p := by
    unfold QQ at h
    by_cases l : i < (PL one f m).length
    · rwa [List.getElem?_append_left l] at h
    · rw [List.getElem?_append_right (by omega)] at h
      have := List.mem_of_getElem? h
      simp at this
      omega
  simp [sn, List.getD_eq_getElem?_getD, this]

lemma snap0 (m : ℕ) : (sn one f (m+1)).getD 0 one = vv one f 0 (m+1) := by
  have : (PL one f m)[0]? = some 0 := by
    unfold PL
    rw [List.range_succ_eq_map, List.filter_cons_of_pos (by simp [act])]
    rfl
  simp [sn, List.getD_eq_getElem?_getD, this]

lemma pigeon {α : Type} {F : Set α} (hF : F.Finite) (T : ℕ → Prop) (g : ℕ → α) (hg : ∀ q, g q ∈ F)
    (h : ∀ M, ∃ q ≥ M, T q) : ∃ a, ∀ M, ∃ q ≥ M, T q ∧ g q = a := by
  by_contra c
  push Not at c
  choose M hM using c
  obtain ⟨B, hB⟩ := (hF.image M).bddAbove
  obtain ⟨q, hq, tq⟩ := h B
  exact hM (g q) q (le_trans (hB ⟨_, hg q, rfl⟩) hq) tq rfl

lemma goodOf (x : ℕ → ℕ) (K : ℕ) (h1 : ∀ M, ∃ n ≥ M, x n ≤ 2*K+2)
    (h2 : ∃ N, ∀ n ≥ N, ∀ j ≤ K, x n ≠ 2*j+1) : Good x := by
  classical
  have ex : ∃ c, ∀ M, ∃ n ≥ M, x n = c := by
    obtain ⟨a, ha⟩ := pigeon (Set.finite_Iic (2*K+2)) (fun n => x n ≤ 2*K+2)
      (fun n => min (x n) (2*K+2)) (fun n => Set.mem_Iic.2 (min_le_right _ _)) h1
    refine ⟨a, fun M => ?_⟩
    obtain ⟨n, hn, l, e⟩ := ha M
    exact ⟨n, hn, by omega⟩
  have hc := Nat.find_spec ex
  have hm := fun c' => Nat.find_min ex (m := c')
  set c := Nat.find ex
  have evt : ∀ c' ≤ c, ∃ N, ∀ n ≥ N, c' ≤ x n := by
    intro c'
    induction c' with
    | zero => exact fun _ => ⟨0, fun _ _ => Nat.zero_le _⟩
    | succ c' ih =>
      intro h
      obtain ⟨N, hN⟩ := ih (by omega)
      have := hm c' (by omega)
      push Not at this
      obtain ⟨M, hM⟩ := this
      refine ⟨max N M, fun n hn => ?_⟩
      have a1 := hN n (le_trans (le_max_left _ _) hn)
      have a2 := hM n (le_trans (le_max_right _ _) hn)
      omega
  refine ⟨c, ?_, hc, evt c le_rfl⟩
  obtain ⟨N, hN⟩ := h2
  obtain ⟨N', hN'⟩ := evt c le_rfl
  obtain ⟨n1, hn1, e1⟩ := h1 N'
  have := hN' n1 hn1
  by_contra odd
  obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 odd
  obtain ⟨n, hn, e⟩ := hc N
  exact hN n hn j (by omega) (by omega)

/-- old positions stop moving -/
lemma F2 (M : ℕ) : ∃ T, ∀ n ≥ T, ∀ q < M, q ∈ QQ one f n → act one f (n+1) q := by
  induction M with
  | zero => exact ⟨0, fun _ _ q hq => by omega⟩
  | succ M ih =>
    obtain ⟨T, hT⟩ := ih
    by_cases h : ∀ n ≥ M, act one f n M
    · refine ⟨max T M, fun n hn q hq m => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
      · exact hT n (le_trans (le_max_left _ _) hn) q hq m
      · exact h _ (by have := le_trans (le_max_right T q) hn; omega)
    · push Not at h
      obtain ⟨m0, hm0, nm⟩ := h
      refine ⟨max T m0, fun n hn q hq m => ?_⟩
      have h1 := le_trans (le_max_left _ _) hn
      have h2 := le_trans (le_max_right _ _) hn
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
      · exact hT n h1 q hq m
      · rcases (mem_QQ one f).1 m with g | g
        · exact absurd (act_anti one f hm0 h2 g.2) nm
        · omega

lemma ramsey {F : Set S} (hF : F.Finite) (hv : ∀ p n, vv one f p n ∈ F) {P : Prop}
    (H : ∀ s e, (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i, vv one f 0 (n i) = s) ∧
      ∀ i j, i < j → vv one f (n i) (n j) = e) → (acc s e = true ↔ P))
    (p : ℕ) (G : ℕ → Prop) (hG : ∀ M, ∃ q ≥ M, G q)
    (mg : ∀ q, G q → p < q ∧ ∃ m ≥ q, vv one f p m = vv one f q m) :
    ∃ s e, (acc s e = true ↔ P) ∧ ∀ M, ∃ q ≥ M, G q ∧ vv one f 0 q = s ∧ vv one f p q = e := by
  obtain ⟨⟨s, e⟩, h⟩ := pigeon (hF.prod hF) G (fun q => (vv one f 0 q, vv one f p q))
    (fun q => ⟨hv _ _, hv _ _⟩) hG
  have h' : ∀ M, ∃ q ≥ M, G q ∧ vv one f 0 q = s ∧ vv one f p q = e := fun M => by
    obtain ⟨q, hq, g, e⟩ := h M
    simp only [Prod.mk.injEq] at e
    exact ⟨q, hq, g, e⟩
  refine ⟨s, e, H s e ?_, h'⟩
  let T := {q // G q ∧ vv one f 0 q = s ∧ vv one f p q = e}
  have nx : ∀ q : T, ∃ q' : T, q.1 < q'.1 ∧ vv one f p q'.1 = vv one f q.1 q'.1 := by
    rintro ⟨q, g, _⟩
    obtain ⟨hpq, m, hm, em⟩ := mg q g
    obtain ⟨q', hq', g'⟩ := h' (max m (q+1))
    have l1 := le_trans (le_max_left _ _) hq'
    have l2 := le_trans (le_max_right _ _) hq'
    exact ⟨⟨q', g'⟩, l2, vv_persist one f (by omega) hm em q' l1⟩
  choose nxt hn1 hn2 using nx
  obtain ⟨q0, _, g0⟩ := h' 0
  let n : ℕ → T := fun i => nxt^[i] ⟨q0, g0⟩
  have ns : ∀ i, n (i+1) = nxt (n i) := fun i => Function.iterate_succ_apply' _ _ _
  have mono : StrictMono (fun i => (n i).1) := strictMono_nat_of_lt_succ fun i => by
    rw [ns]; exact hn1 _
  refine ⟨fun i => (n i).1, mono, fun i => (n i).2.2.1, fun i j hij => ?_⟩
  have h1 := hn2 (n i)
  rw [← ns] at h1
  have l1 := mono (Nat.lt_succ_self i)
  have := vv_persist one f (le_of_lt (lt_trans (mg _ (n i).2.1).1 l1)) (le_of_lt l1) h1 (n j).1
    (mono.monotone hij)
  rw [← this]
  exact (n j).2.2.2

lemma dpa_mp {F : Set S} (hF : F.Finite) (hv : ∀ p n, vv one f p n ∈ F) {P : Prop}
    (H : ∀ s e, (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i, vv one f 0 (n i) = s) ∧
      ∀ i j, i < j → vv one f (n i) (n j) = e) → (acc s e = true ↔ P))
    (g : Good (fun n => (DD one acc f (n+1)).1)) : P := by
  obtain ⟨c, ec, h1, N0, h2⟩ := g
  dsimp only at h1 h2
  have form : ∀ n, (DD one acc f (n+1)).1 = c → ∃ i j q r : ℕ, (QQ one f n)[j]? = some q ∧
      ¬ act one f (n+1) q ∧ (QQ one f n)[i]? = some r ∧ act one f (n+1) r ∧
      vv one f r (n+1) = vv one f q (n+1) ∧
      acc ((sn one f q).getD 0 one) ((sn one f q).getD i one) = true ∧ c = 2*i+2 := by
    intro n e
    obtain ⟨c', hc'⟩ := ec
    rcases E3 one acc f n with h | ⟨j, q, hj, nq, h | ⟨i, r, hi, ar, ev, ha, h⟩⟩
    · omega
    · omega
    · exact ⟨i, j, q, r, hj, nq, hi, ar, ev, ha, by omega⟩
  obtain ⟨n1, hn1, e1⟩ := h1 N0
  obtain ⟨K, _, _, p, _, _, hp, ap, _, _, cK⟩ := form n1 e1
  have keep : ∀ n ≥ N0, ∀ j ≤ K, ∀ x, (QQ one f n)[j]? = some x → act one f (n+1) x := by
    intro n hn j hj x hx
    by_contra na
    have := E1 one acc f hx na
    have := h2 n hn
    omega
  have st : ∀ n ≥ n1, (QQ one f n)[K]? = some p := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hp
    | succ n hn ih =>
      obtain ⟨k', _, h, h', _⟩ := QQ_next one f ih (keep n (by omega) K le_rfl p ih)
      rwa [h' fun j hj x hx => keep n (by omega) j (by omega) x hx] at h
  have pn1 : p ≤ n1 + 1 := by
    have := (mem_QQ one f).1 (List.mem_of_getElem? hp)
    omega
  let G : ℕ → Prop := fun q => n1 + 2 < q ∧ (∃ m ≥ q, vv one f p m = vv one f q m) ∧
    acc (vv one f 0 q) (vv one f p q) = true
  obtain ⟨s, e, ha, hs⟩ := ramsey one acc f hF hv H p G (by
    intro M
    obtain ⟨T, hT⟩ := F2 one f (max M (n1+3))
    obtain ⟨n, hn, en⟩ := h1 (max T n1)
    have l1 := le_trans (le_max_left _ _) hn
    have l2 := le_trans (le_max_right _ _) hn
    obtain ⟨i, j, q, r, hj, nq, hi, ar, ev, ac, ci⟩ := form n en
    have : i = K := by omega
    subst this
    rw [st n l2] at hi
    cases hi
    have hq : max M (n1+3) ≤ q := by
      by_contra g
      exact nq (hT n l1 q (by omega) (List.mem_of_getElem? hj))
    have q1 := le_trans (le_max_left _ _) hq
    have q2 := le_trans (le_max_right _ _) hq
    have qn : q ≤ n + 1 := by
      have := (mem_QQ one f).1 (List.mem_of_getElem? hj)
      omega
    refine ⟨q, q1, by omega, ⟨n+1, qn, ev⟩, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    rwa [snap0, snap one f (st m (by omega)) (by omega)] at ac) (fun q hq => ⟨by have := hq.1; omega, hq.2.1⟩)
  obtain ⟨q, _, hq, rfl, rfl⟩ := hs 0
  exact ha.1 hq.2.2

lemma alw_finite {F : Set S} (hF : F.Finite) (hv : ∀ p n, vv one f p n ∈ F) :
    {p | ∀ m ≥ p, act one f m p}.Finite := by
  classical
  by_contra inf
  obtain ⟨t, ht, tc⟩ := Set.Infinite.exists_subset_card_eq inf (hF.toFinset.card + 1)
  have inj : Set.InjOn (fun p => vv one f p (t.sup id)) t := by
    intro p hp q hq e
    have l1 : p ≤ t.sup id := Finset.le_sup (f := id) hp
    have l2 : q ≤ t.sup id := Finset.le_sup (f := id) hq
    rcases lt_trichotomy p q with h | h | h
    · exact absurd e (ht hq _ l2 p h)
    · exact h
    · exact absurd e.symm (ht hp _ l1 q h)
  have := Finset.card_le_card_of_injOn (s := t) (t := hF.toFinset) _
    (fun p _ => by simpa using hv p (t.sup id)) inj
  omega

lemma limit_rep (n : ℕ) : ∃ p ≤ n, (∀ m ≥ p, act one f m p) ∧ ∃ m ≥ n, vv one f p m = vv one f n m := by
  classical
  have ex : ∃ p, p ≤ n ∧ ∃ m ≥ n, vv one f p m = vv one f n m := ⟨n, le_rfl, n, le_rfl, rfl⟩
  obtain ⟨hp, m, hm, e⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, hp, fun t ht p' hp' e' => ?_, m, hm, e⟩
  refine Nat.find_min ex hp' ⟨by omega, max t m, by omega, ?_⟩
  rw [vv_persist one f (by omega) ht e' _ (le_max_left _ _)]
  exact vv_persist one f (by omega) hm e _ (le_max_right _ _)

lemma dpa_mpr {F : Set S} (hF : F.Finite) (hv : ∀ p n, vv one f p n ∈ F) {P : Prop}
    (H : ∀ s e, (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i, vv one f 0 (n i) = s) ∧
      ∀ i j, i < j → vv one f (n i) (n j) = e) → (acc s e = true ↔ P))
    (hP : P) : Good (fun n => (DD one acc f (n+1)).1) := by
  classical
  choose rep hr1 hr2 hr3 using limit_rep one f
  obtain ⟨p, hp⟩ := pigeon (alw_finite one f hF hv) (fun _ => True) rep hr2 (fun M => ⟨M, le_rfl, trivial⟩)
  have ap : ∀ m ≥ p, act one f m p := by
    obtain ⟨q, _, _, rfl⟩ := hp 0
    exact hr2 q
  have inQ : ∀ n ≥ p, ∃ k : ℕ, (QQ one f n)[k]? = some p := fun n hn =>
    List.mem_iff_getElem?.1 ((mem_QQ one f).2 (Or.inl ⟨hn, ap n hn⟩))
  have exK : ∃ k : ℕ, ∃ n ≥ p, (QQ one f n)[k]? = some p := by
    obtain ⟨k, hk⟩ := inQ p le_rfl
    exact ⟨k, p, le_rfl, hk⟩
  obtain ⟨n0, hn0, hK⟩ := Nat.find_spec exK
  have minK := fun k => Nat.find_min' exK (m := k)
  set K := Nat.find exK
  have st : ∀ n ≥ n0, (QQ one f n)[K]? = some p := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hK
    | succ n hn ih =>
      obtain ⟨k', hk, h, _⟩ := QQ_next one f ih (ap _ (by omega))
      have := minK k' ⟨n+1, by omega, h⟩
      rwa [show k' = K by omega] at h
  have keep : ∀ n ≥ n0, ∀ j ≤ K, ∀ x, (QQ one f n)[j]? = some x → act one f (n+1) x := by
    intro n hn j hj x hx
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · by_contra na
      obtain ⟨k', _, h, _, h'⟩ := QQ_next one f (st n hn) (ap (n+1) (by omega))
      have := h' ⟨j, hj, x, hx, na⟩
      have := minK k' ⟨n+1, by omega, h⟩
      omega
    · rw [st n hn] at hx
      cases hx
      exact ap _ (by omega)
  let G : ℕ → Prop := fun q => p < q ∧ ∃ n, n0 ≤ n ∧ q ≤ n + 1 ∧ q ∈ QQ one f n ∧
    ¬ act one f (n+1) q ∧ vv one f p (n+1) = vv one f q (n+1)
  obtain ⟨s, e, ha, hs⟩ := ramsey one acc f hF hv H p G (by
    intro M
    obtain ⟨T, hT⟩ := F2 one f M
    obtain ⟨n, hn, _, rn⟩ := hp (T + M + p + n0 + 2)
    have ex : ∃ t, n ≤ t ∧ vv one f p t = vv one f n t := by
      obtain ⟨m, hm, e⟩ := hr3 n
      rw [rn] at e
      exact ⟨m, hm, e⟩
    obtain ⟨ht, et⟩ := Nat.find_spec ex
    have mt := fun k => Nat.find_min ex (m := k)
    set t := Nat.find ex
    obtain ⟨u, hu⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [hu] at ht et
    rcases Nat.lt_or_ge u n with h | h
    · have : n = u + 1 := by omega
      subst this
      refine ⟨u+1, by omega, by omega, u, by omega, le_rfl, (mem_QQ one f).2 (Or.inr rfl), ?_, et⟩
      exact fun a => a p (by omega) et
    · obtain ⟨q, hq, aq, eq⟩ := act_rep one f u n
      have ne : vv one f p u ≠ vv one f n u := fun e => mt u (by omega) ⟨h, e⟩
      have eq' := vv_persist one f (by omega) h eq (u+1) (by omega)
      have e2 : vv one f p (u+1) = vv one f q (u+1) := et.trans eq'.symm
      have pq : p < q := by
        rcases lt_trichotomy p q with g | g | g
        · exact g
        · subst g; exact absurd eq ne
        · exact absurd e2.symm (ap (u+1) (by omega) q g)
      have na : ¬ act one f (u+1) q := fun a => a p pq e2
      have qm : q ∈ QQ one f u := (mem_QQ one f).2 (Or.inl ⟨by omega, aq⟩)
      refine ⟨q, ?_, pq, u, by omega, by omega, qm, na, e2⟩
      by_contra g
      exact na (hT u (by omega) q (by omega) qm)) (by
    rintro q ⟨h, n, _, h1, _, _, h2⟩
    exact ⟨h, n+1, h1, h2⟩)
  have hac := ha.2 hP
  apply goodOf _ K
  · intro M
    obtain ⟨q, hq, ⟨pq, n, hn, qn, qm, na, e2⟩, h0, h1⟩ := hs (M + n0 + 2)
    refine ⟨n, by omega, ?_⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 qm
    refine E2 one acc f hj na (st n hn) (ap _ (by omega)) e2 ?_
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    rw [snap0, snap one f (st m (by omega)) (by omega), h0, h1]
    exact hac
  · refine ⟨n0, fun n hn j hj e => ?_⟩
    have lK := (List.getElem?_eq_some_iff.1 (st n hn)).1
    rcases E3 one acc f n with h | ⟨j', q, hj', nq, h | ⟨i, r, _, _, _, _, h⟩⟩
    · omega
    · exact nq (keep n hn j' (by omega) q hj')
    · omega

theorem dpa {F : Set S} (hF : F.Finite) (hv : ∀ p n, vv one f p n ∈ F) {P : Prop}
    (H : ∀ s e, (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i, vv one f 0 (n i) = s) ∧
      ∀ i j, i < j → vv one f (n i) (n j) = e) → (acc s e = true ↔ P)) :
    Good (fun n => (DD one acc f n).1) ↔ P := by
  rw [← good_tail _ 1]
  exact ⟨dpa_mp one acc f hF hv H, dpa_mpr one acc f hF hv H⟩

end DPA

abbrev PT := ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ)
abbrev Pf := List (ℕ × ℕ × ℕ)

def prA (A : PT) (q : ℕ) : ℕ := A.2.2.2.1.getD q 0
def cap (A : PT) : ℕ := A.2.2.2.1.foldr max 0
def tgt (d : Bool) (t : ℕ × ℕ × ℕ × ℕ) : ℕ := if d = true then t.2.2.2 else t.2.2.1
def tra (A : PT) (i : ℕ) : ℕ × ℕ × ℕ × ℕ := A.2.2.2.2.getD i (0,0,0,0)
def Stp (A : PT) (a s : ℕ) (d : Bool) (q q' : ℕ) : Prop :=
  ∃ i < A.2.2.2.2.length, (tra A i).1 = q ∧ (tra A i).2.1 = a ∧ q < A.2.1 ∧
    (tra A i).2.2.1 < A.2.1 ∧ (tra A i).2.2.2 < A.2.1 ∧ s.testBit i = d ∧ tgt d (tra A i) = q'

instance (A : PT) (a s : ℕ) (d : Bool) (q q' : ℕ) : Decidable (Stp A a s d q q') := by
  unfold Stp; infer_instance

lemma Stp.lt1 {A : PT} {a s : ℕ} {d : Bool} {q q' : ℕ} (h : Stp A a s d q q') : q < A.2.1 := by
  obtain ⟨i, _, _, _, h, _⟩ := h; exact h

lemma Stp.lt2 {A : PT} {a s : ℕ} {d : Bool} {q q' : ℕ} (h : Stp A a s d q q') : q' < A.2.1 := by
  obtain ⟨i, _, _, _, _, h1, h2, _, rfl⟩ := h
  cases d <;> simp [tgt, h1, h2]

def uni (A : PT) : Pf := (List.range A.2.1).flatMap fun q => (List.range (cap A + 1)).flatMap fun c =>
  (List.range A.2.1).map fun q' => (q, c, q')
def oneA (A : PT) : Pf := (uni A).filter fun x => decide (x.2.2 = x.1 ∧ x.2.1 = cap A)
def stA (A : PT) (a s : ℕ) (d : Bool) (v : Pf) : Pf := (uni A).filter fun x =>
  decide (∃ y ∈ v, y.1 = x.1 ∧ Stp A a s d y.2.2 x.2.2 ∧ x.2.1 = min y.2.1 (prA A x.2.2))
def accA (A : PT) (s e : Pf) : Bool :=
  decide (¬ ∃ y ∈ s, y.1 ∈ A.2.2.1 ∧ ∃ z ∈ e, y.2.2 = z.1 ∧ z.2.2 = z.1 ∧ z.2.1 % 2 = 0)

lemma mem_uni (A : PT) (q c q' : ℕ) : (q, c, q') ∈ uni A ↔ q < A.2.1 ∧ c ≤ cap A ∧ q' < A.2.1 := by
  simp [uni, Nat.lt_succ_iff]

lemma prA_le (A : PT) (q : ℕ) : prA A q ≤ cap A := by
  have key : ∀ (l : List ℕ) (q : ℕ), l.getD q 0 ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      intro q
      cases q with
      | zero => simp
      | succ q => simpa using Or.inr (ih q)
  exact key _ _

def mn (B : ℕ) (g : ℕ → ℕ) (p : ℕ) : ℕ → ℕ
  | 0 => B
  | n+1 => if n + 1 ≤ p then B else min (mn B g p n) (g (n+1))

lemma mn_self (B : ℕ) (g : ℕ → ℕ) (p : ℕ) : mn B g p p = B := by
  cases p <;> simp [mn]

lemma mn_le (B : ℕ) (g : ℕ → ℕ) (p n : ℕ) : mn B g p n ≤ B := by
  induction n with
  | zero => simp [mn]
  | succ n ih => unfold mn; split_ifs; exacts [le_rfl, le_trans (min_le_left _ _) ih]

lemma mn_le' (B : ℕ) (g : ℕ → ℕ) (p n : ℕ) : ∀ m, p < m → m ≤ n → mn B g p n ≤ g m := by
  induction n with
  | zero => intro m h1 h2; omega
  | succ n ih =>
    intro m h1 h2
    unfold mn
    rw [if_neg (by omega)]
    rcases Nat.lt_or_eq_of_le h2 with h | rfl
    · exact le_trans (min_le_left _ _) (ih m h1 (by omega))
    · exact min_le_right _ _

lemma mn_att (B : ℕ) (g : ℕ → ℕ) (hg : ∀ m, g m ≤ B) (p n : ℕ) (h : p < n) :
    ∃ m, p < m ∧ m ≤ n ∧ g m = mn B g p n := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold mn
    rw [if_neg (by omega)]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 h) with h | rfl
    · obtain ⟨m, h1, h2, h3⟩ := ih h
      rcases min_choice (mn B g p n) (g (n+1)) with e | e
      · exact ⟨m, h1, by omega, by rw [e, h3]⟩
      · exact ⟨n+1, by omega, le_rfl, e.symm⟩
    · refine ⟨p+1, by omega, le_rfl, ?_⟩
      rw [mn_self]
      exact (min_eq_right (hg _)).symm

lemma mn_congr (B : ℕ) (g g' : ℕ → ℕ) (p n : ℕ) (h : ∀ m, m ≤ n → g m = g' m) :
    mn B g p n = mn B g' p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold mn
    rw [ih fun m hm => h m (by omega), h (n+1) le_rfl]

section Trace
variable (A : PT) (a s : ℕ → ℕ) (d : ℕ → Bool)

abbrev fA : ℕ → Pf → Pf := fun n => stA A (a n) (s n) (d n)

lemma mem_vv (p n : ℕ) (hpn : p ≤ n) : ∀ q c q', (q, c, q') ∈ vv (oneA A) (fA A a s d) p n ↔
    q < A.2.1 ∧ q' < A.2.1 ∧ ∃ x : ℕ → ℕ, x p = q ∧ x n = q' ∧
      (∀ m, p ≤ m → m < n → Stp A (a m) (s m) (d m) (x m) (x (m+1))) ∧
      c = mn (cap A) (fun m => prA A (x m)) p n := by
  induction n, hpn using Nat.le_induction with
  | base =>
    intro q c q'
    rw [vv_le _ _ le_rfl]
    simp only [oneA, List.mem_filter, mem_uni, decide_eq_true_eq, mn_self]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, rfl, h5⟩
      exact ⟨h1, h1, fun _ => q', rfl, rfl, fun m h h' => by omega, h5⟩
    · rintro ⟨h1, h2, x, rfl, rfl, _, rfl⟩
      exact ⟨⟨h1, le_rfl, h1⟩, rfl, rfl⟩
  | succ n hn ih =>
    intro q c q'
    rw [vv_succ _ _ hn]
    simp only [fA, stA, List.mem_filter, mem_uni, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, _, h3⟩, ⟨q1, c1, r⟩, hy, rfl, st, hc⟩
      obtain ⟨_, _, x, hx1, hx2, hx3, hx4⟩ := (ih _ _ _).1 hy
      refine ⟨h1, h3, fun m => if m ≤ n then x m else q', by simp [hn, hx1], by simp, ?_, ?_⟩
      · intro m hm hm'
        by_cases e : m = n
        · subst e; simp only [le_refl, if_true, hx2]; simpa using st
        · simp only [show m ≤ n by omega, show m + 1 ≤ n by omega, if_true]
          exact hx3 m hm (by omega)
      · unfold mn
        rw [if_neg (by omega)]
        simp only at hc
        rw [hc, hx4]
        congr 1
        · apply mn_congr
          intro m hm; simp [hm]
        · simp
    · rintro ⟨h1, h2, x, rfl, rfl, hx, hc⟩
      refine ⟨⟨h1, hc ▸ mn_le _ _ _ _, h2⟩, (x p, mn (cap A) (fun m => prA A (x m)) p n, x n), ?_, rfl,
        hx n hn (by omega), ?_⟩
      · exact (ih _ _ _).2 ⟨h1, (hx n hn (by omega)).lt1, x, rfl, rfl,
          fun m h h' => hx m h (by omega), rfl⟩
      · rw [hc]
        conv_lhs => unfold mn
        rw [if_neg (by omega)]

lemma glue (N : ℕ → ℕ) (hN : StrictMono N) (h0 : N 0 = 0) (R : ℕ → ℕ → ℕ → Prop) (w : ℕ → ℕ → ℕ)
    (steps : ∀ i m, N i ≤ m → m < N (i+1) → R m (w i m) (w i (m+1)))
    (join : ∀ i, w i (N (i+1)) = w (i+1) (N (i+1))) :
    (∀ m, ∃ i, N i ≤ m ∧ m < N (i+1)) ∧
    ∃ x : ℕ → ℕ, (∀ m, R m (x m) (x (m+1))) ∧ ∀ i m, N i ≤ m → m ≤ N (i+1) → x m = w i m := by
  have ex : ∀ m, ∃ i, N i ≤ m ∧ m < N (i+1) := by
    intro m
    induction m with
    | zero => exact ⟨0, by omega, by have := hN (show 0 < 1 by omega); simpa using lt_of_le_of_lt (Nat.zero_le _) this⟩
    | succ m ih =>
      obtain ⟨i, h1, h2⟩ := ih
      by_cases h : m + 1 < N (i+1)
      · exact ⟨i, by omega, h⟩
      · exact ⟨i+1, by omega, by have := hN (Nat.lt_succ_self (i+1)); simp only [Nat.succ_eq_add_one] at this; omega⟩
  refine ⟨ex, ?_⟩
  choose I h1 h2 using ex
  have uq : ∀ i m, N i ≤ m → m < N (i+1) → I m = i := by
    intro i m l1 l2
    have a1 := hN.lt_iff_lt.1 (lt_of_le_of_lt (h1 m) l2)
    have a2 := hN.lt_iff_lt.1 (lt_of_le_of_lt l1 (h2 m))
    omega
  have val : ∀ i m, N i ≤ m → m ≤ N (i+1) → w (I m) m = w i m := by
    intro i m l1 l2
    rcases Nat.lt_or_eq_of_le l2 with l | rfl
    · rw [uq i m l1 l]
    · rw [uq (i+1) _ le_rfl (hN (Nat.lt_succ_self _)), join]
  refine ⟨fun m => w (I m) m, fun m => ?_, val⟩
  change R m (w (I m) m) (w (I (m+1)) (m+1))
  rw [val (I m) (m+1) (by have := h1 m; omega) (h2 m)]
  exact steps _ _ (h1 m) (h2 m)

def Bad : Prop := ∃ x : ℕ → ℕ, x 0 ∈ A.2.2.1 ∧ (∀ m, Stp A (a m) (s m) (d m) (x m) (x (m+1))) ∧
  Good (fun m => prA A (x m))

lemma acc_iff (σ e : Pf) (n : ℕ → ℕ) (hn : StrictMono n)
    (h0 : ∀ i, vv (oneA A) (fA A a s d) 0 (n i) = σ)
    (h1 : ∀ i j, i < j → vv (oneA A) (fA A a s d) (n i) (n j) = e) :
    accA A σ e = true ↔ ¬ Bad A a s d := by
  unfold accA
  rw [decide_eq_true_eq, not_iff_not]
  constructor
  · rintro ⟨⟨q0, c0, q⟩, hy, hi, ⟨q1, c, q2⟩, hz, e1, e2, ec⟩
    simp only at hi e1 e2 ec
    subst e1; subst e2
    rw [← h0 1] at hy
    obtain ⟨_, _, y, hy1, hy2, hy3, _⟩ := (mem_vv A a s d _ _ (Nat.zero_le _) _ _ _).1 hy
    have hz' : ∀ i, ∃ x : ℕ → ℕ, x (n (i+1)) = q2 ∧ x (n (i+2)) = q2 ∧
        (∀ m, n (i+1) ≤ m → m < n (i+2) → Stp A (a m) (s m) (d m) (x m) (x (m+1))) ∧
        c = mn (cap A) (fun m => prA A (x m)) (n (i+1)) (n (i+2)) := by
      intro i
      rw [← h1 (i+1) (i+2) (by omega)] at hz
      exact ((mem_vv A a s d _ _ (hn.monotone (by omega)) _ _ _).1 hz).2.2
    choose z z1 z2 z3 z4 using hz'
    let N : ℕ → ℕ := fun i => if i = 0 then 0 else n i
    have hN : StrictMono N := strictMono_nat_of_lt_succ fun i => by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have := hn (Nat.lt_succ_self 0)
        simp only [N]; simp; exact lt_of_le_of_lt (Nat.zero_le _) this
      · simp only [N, show i ≠ 0 by omega, show i + 1 ≠ 0 by omega, if_false]
        exact hn (Nat.lt_succ_self i)
    obtain ⟨ex, x, hx1, hx2⟩ := glue N hN rfl (fun m u v => Stp A (a m) (s m) (d m) u v)
      (fun i => if i = 0 then y else z (i-1)) (by
        intro i m l1 l2
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · exact hy3 m (Nat.zero_le _) (by simpa [N] using l2)
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i-1, by omega⟩
          simp only [N, Nat.succ_ne_zero, if_false] at l1 l2 ⊢
          exact z3 j m l1 l2) (by
        intro i
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · simp only [N]; simp [hy2, z1]
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i-1, by omega⟩
          simp only [N, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
          rw [z2 j]
          exact (z1 (j+1)).symm)
    have seg : ∀ i m, n (i+1) ≤ m → m ≤ n (i+2) → x m = z i m := by
      intro i m l1 l2
      have := hx2 (i+1) m (by simpa [N] using l1) (by simpa [N] using l2)
      simpa using this
    have segc : ∀ i, c = mn (cap A) (fun m => prA A (z i m)) (n (i+1)) (n (i+2)) := z4
    refine ⟨x, ?_, hx1, c, Nat.even_iff.2 ec, fun M => ?_, n 1 + 1, fun m hm => ?_⟩
    · have := hx2 0 0 (by simp [N]) (Nat.zero_le _)
      rw [this]; simpa [hy1] using hi
    · obtain ⟨m, g1, g2, g3⟩ := mn_att (cap A) (fun m => prA A (z M m)) (fun m => prA_le A _)
        (n (M+1)) (n (M+2)) (hn (by omega))
      have := hn.le_apply (x := M+1)
      refine ⟨m, by omega, ?_⟩
      dsimp only at g3 ⊢
      rw [seg M m (by omega) g2, g3, ← segc M]
    · obtain ⟨i, l1, l2⟩ := ex (m-1)
      have hi : i ≠ 0 := by
        rintro rfl
        simp [N] at l2
        omega
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i-1, by omega⟩
      simp only [N, Nat.succ_ne_zero, if_false] at l1 l2
      change m - 1 < n (j+2) at l2
      dsimp only
      rw [seg j m (by omega) (by omega), segc j]
      exact mn_le' _ (fun m => prA A (z j m)) _ _ m (by omega) (by omega)
  · rintro ⟨x, hx0, hx, c, ec, hc1, M, hc2⟩
    dsimp only at hc1 hc2
    obtain ⟨q, hq⟩ := pigeon (Set.finite_Iio A.2.1) (fun _ => True) (fun i => x (n i))
      (fun i => (hx _).lt1) (fun M => ⟨M, le_rfl, trivial⟩)
    obtain ⟨i, hi, _, xi⟩ := hq M
    obtain ⟨m, hm, em⟩ := hc1 (n i + 1)
    obtain ⟨j, hj, _, xj⟩ := hq (m + i + 1)
    have li := hn.le_apply (x := i)
    have lj := hn.le_apply (x := j)
    have hql : q < A.2.1 := xi ▸ (hx (n i)).lt1
    refine ⟨(x 0, mn (cap A) (fun m => prA A (x m)) 0 (n i), q), ?_, hx0, (q, c, q), ?_, rfl, rfl,
      Nat.even_iff.1 ec⟩
    · rw [← h0 i, mem_vv A a s d _ _ (Nat.zero_le _)]
      exact ⟨(hx 0).lt1, hql, x, rfl, xi, fun m _ _ => hx m, rfl⟩
    · rw [← h1 i j (by omega), mem_vv A a s d _ _ (hn.monotone (by omega))]
      refine ⟨hql, hql, x, xi, xj, fun m _ _ => hx m, ?_⟩
      apply le_antisymm
      · obtain ⟨m', g1, g2, g3⟩ := mn_att (cap A) (fun m => prA A (x m)) (fun m => prA_le A _)
          (n i) (n j) (hn (by omega))
        rw [← g3]
        exact hc2 m' (by omega)
      · rw [← em]
        exact mn_le' _ (fun m => prA A (x m)) _ _ m (by omega) (by omega)

lemma vv_sub (p n : ℕ) : vv (oneA A) (fA A a s d) p n ∈ {l | l ∈ (uni A).sublists} := by
  simp only [Set.mem_setOf_eq, List.mem_sublists]
  cases n with
  | zero => exact List.filter_sublist
  | succ n =>
    unfold vv
    split_ifs
    · exact List.filter_sublist
    · exact List.filter_sublist

theorem word_iff : Good (fun n => (DD (oneA A) (accA A) (fA A a s d) n).1) ↔ ¬ Bad A a s d :=
  dpa (oneA A) (accA A) (fA A a s d) (List.finite_toSet _) (vv_sub A a s d)
    (fun σ e ⟨n, hn, h0, h1⟩ => acc_iff A a s d σ e n hn h0 h1)

end Trace

def pth (dir : ℕ → Bool) (n : ℕ) : List Bool := List.ofFn (fun i : Fin n => dir i.val)

lemma pth_succ (dir : ℕ → Bool) (n : ℕ) : pth dir (n+1) = pth dir n ++ [dir n] := by
  unfold pth
  rw [List.ofFn_succ_last]
  simp

lemma good_half (p : ℕ → ℕ) : Good (fun n => p (n / 2)) ↔ Good p := by
  constructor
  · rintro ⟨c, ec, h1, N, h2⟩
    refine ⟨c, ec, fun M => ?_, N, fun n hn => ?_⟩
    · obtain ⟨n, hn, e⟩ := h1 (2*M)
      exact ⟨n/2, by omega, e⟩
    · have := h2 (2*n) (by omega)
      simpa using this
  · rintro ⟨c, ec, h1, N, h2⟩
    refine ⟨c, ec, fun M => ?_, 2*N, fun n hn => h2 _ (by omega)⟩
    obtain ⟨n, hn, e⟩ := h1 M
    exact ⟨2*n, by omega, by simpa using e⟩

inductive Vt where
  | st (w : List Bool) (q : ℕ)
  | tr (w : List Bool) (t : ℕ × ℕ × ℕ × ℕ)
  | sk

def ownT : Vt → Bool
  | .st _ _ => true
  | .tr _ _ => false
  | .sk => true

def prT (A : PT) : Vt → ℕ
  | .st _ q => prA A q
  | .tr _ t => prA A t.1
  | .sk => 1

def ET (A : PT) (τ : List Bool → ℕ) : Vt → Vt → Prop
  | .st w q, .tr w' t => w' = w ∧ t ∈ A.2.2.2.2 ∧ t.1 = q ∧ t.2.1 = τ w ∧ t.2.2.1 < A.2.1 ∧ t.2.2.2 < A.2.1
  | .st _ _, .sk => True
  | .tr w t, .st w' q => ∃ d : Bool, w' = w ++ [d] ∧ q = tgt d t
  | .sk, .sk => True
  | _, _ => False

def AccT (A : PT) (τ : List Bool → ℕ) : Prop := ∃ ρ : List Bool → ℕ,
  ρ [] ∈ A.2.2.1 ∧ (∀ w, ρ w < A.2.1) ∧
  (∀ w, (ρ w, τ w, ρ (w ++ [false]), ρ (w ++ [true])) ∈ A.2.2.2.2) ∧
  ∀ dir : ℕ → Bool, Good (fun n => prA A (ρ (pth dir n)))

lemma run_of_region (A : PT) (τ : List Bool → ℕ) (Z : Set Vt) (f : Vt → Vt)
    (h : Reg (ET A τ) ownT (Wn (prT A) true) true Set.univ ∅ Z f) (q0 : ℕ) (h0 : q0 ∈ A.2.2.1)
    (hn : q0 < A.2.1) (hz : Vt.st [] q0 ∈ Z) : AccT A τ := by
  have nsk : Vt.sk ∉ Z := by
    intro hs
    have e := (h.me _ hs rfl).1
    have e' : f Vt.sk = Vt.sk := by
      cases hf : f Vt.sk <;> rw [hf] at e <;> simp [ET] at e ⊢
    have := h.play (fun _ => Vt.sk) (fun _ => hs) (fun _ => trivial) (fun _ _ => e'.symm)
    obtain ⟨c, ec, h1, _⟩ := this.2 rfl
    obtain ⟨n, _, e⟩ := h1 0
    simp only [prT] at e
    subst e
    exact absurd ec (by decide)
  have step : ∀ w q, Vt.st w q ∈ Z → ∃ t, f (Vt.st w q) = Vt.tr w t ∧ Vt.tr w t ∈ Z ∧
      (t ∈ A.2.2.2.2 ∧ t.1 = q ∧ t.2.1 = τ w ∧ t.2.2.1 < A.2.1 ∧ t.2.2.2 < A.2.1) ∧
      ∀ d, Vt.st (w ++ [d]) (tgt d t) ∈ Z := by
    intro w q hq
    obtain ⟨e, g'⟩ := h.me _ hq rfl
    have g : f (Vt.st w q) ∈ Z := g'.resolve_right (by simp)
    clear g'
    cases hf : f (Vt.st w q) with
    | st w' q' => rw [hf] at e; simp [ET] at e
    | sk => rw [hf] at g; exact absurd g nsk
    | tr w' t =>
      rw [hf] at e g
      obtain ⟨rfl, e⟩ := e
      refine ⟨t, rfl, g, e, fun d => ?_⟩
      exact (h.opp _ g (by simp [ownT]) _ (Set.mem_univ _)
        (show ET A τ (Vt.tr w' t) (Vt.st (w' ++ [d]) (tgt d t)) from ⟨d, rfl, rfl⟩)).resolve_right (by simp)
  choose! t t1 t2 t3 t4 using step
  let r : List Bool → List Bool × ℕ := fun w =>
    w.foldl (fun u d => (u.1 ++ [d], tgt d (t u.1 u.2))) ([], q0)
  have rs : ∀ w d, r (w ++ [d]) = ((r w).1 ++ [d], tgt d (t (r w).1 (r w).2)) := by
    intro w d; simp [r, List.foldl_append]
  have r1 : ∀ w, (r w).1 = w := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w d ih => rw [rs, ih]
  have r2 : ∀ w d, (r (w ++ [d])).2 = tgt d (t w (r w).2) := by
    intro w d; rw [rs, r1]
  have rz : ∀ w, Vt.st w (r w).2 ∈ Z := by
    intro w
    induction w using List.reverseRecOn with
    | nil => exact hz
    | append_singleton w d ih => rw [r2]; exact t4 _ _ ih d
  refine ⟨fun w => (r w).2, h0, fun w => ?_, fun w => ?_, fun dir => ?_⟩
  · induction w using List.reverseRecOn with
    | nil => exact hn
    | append_singleton w d _ =>
      dsimp only
      rw [r2]
      have := t3 _ _ (rz w)
      cases d <;> simp [tgt, this]
  · dsimp only
    rw [r2, r2]
    obtain ⟨a1, a2, a3, _⟩ := t3 _ _ (rz w)
    have : t w (r w).2 = ((r w).2, τ w, tgt false (t w (r w).2), tgt true (t w (r w).2)) := by
      rw [Prod.ext_iff, Prod.ext_iff, Prod.ext_iff]
      exact ⟨a2, a3, rfl, rfl⟩
    rwa [this] at a1
  · let π : ℕ → Vt := fun n => if n % 2 = 0 then Vt.st (pth dir (n/2)) (r (pth dir (n/2))).2
      else Vt.tr (pth dir (n/2)) (t (pth dir (n/2)) (r (pth dir (n/2))).2)
    have g := h.play π (fun n => by
        simp only [π]; split_ifs
        · exact rz _
        · exact t2 _ _ (rz _)) (fun n => by
        rcases Nat.mod_two_eq_zero_or_one n with e | e
        · have e1 : (n+1) % 2 = 1 := by omega
          have e2 : (n+1)/2 = n/2 := by omega
          simp only [π, e, e1, e2, if_true, one_ne_zero, if_false]
          exact ⟨rfl, t3 _ _ (rz _)⟩
        · have e1 : (n+1) % 2 = 0 := by omega
          have e2 : (n+1)/2 = n/2+1 := by omega
          simp only [π, e, e1, e2, if_true, one_ne_zero, if_false]
          refine ⟨dir (n/2), pth_succ _ _, ?_⟩
          rw [pth_succ, r2]) (fun n ov => by
        rcases Nat.mod_two_eq_zero_or_one n with e | e
        · have e1 : (n+1) % 2 = 1 := by omega
          have e2 : (n+1)/2 = n/2 := by omega
          simp only [π, e, e1, e2, if_true, one_ne_zero, if_false]
          exact (t1 _ _ (rz _)).symm
        · simp [π, e, ownT] at ov)
    have g := g.2 rfl
    rw [← good_half]
    convert g using 2 with n
    rcases Nat.mod_two_eq_zero_or_one n with e | e
    · simp [π, e, prT]
    · simp only [π, e, prT, one_ne_zero, if_false]
      rw [(t3 _ _ (rz (pth dir (n/2)))).2.1]

theorem rabin_core (A : PT) (τ : List Bool → ℕ) : ¬ AccT A τ ↔
    ∃ s : List Bool → ℕ, (∀ w, s w < 2 ^ A.2.2.2.2.length) ∧ ∀ dir : ℕ → Bool,
      ¬ Bad A (fun m => τ (pth dir m)) (fun m => s (pth dir m)) dir := by
  constructor
  · intro na
    obtain ⟨Z, σ, hZ, cov⟩ := determined (ET A τ) ownT (prT A) (cap A + 2) 0 Set.univ
      (by
        rintro (⟨w, q⟩ | ⟨w, t⟩ | _) _
        · exact ⟨Vt.sk, trivial, trivial⟩
        · exact ⟨Vt.st (w ++ [true]) (tgt true t), trivial, true, rfl, rfl⟩
        · exact ⟨Vt.sk, trivial, trivial⟩)
      (by
        rintro (⟨w, q⟩ | ⟨w, t⟩ | _) _
        · have := prA_le A q; simp only [prT]; omega
        · have := prA_le A t.1; simp only [prT]; omega
        · simp only [prT]; omega)
    have h := hZ false
    set f := σ false
    classical
    let bt : List Bool → Fin A.2.2.2.2.length → Bool := fun w i =>
      decide (f (Vt.tr w (tra A i)) = Vt.st (w ++ [true]) (tgt true (tra A i)))
    refine ⟨fun w => Nat.ofBits (bt w), fun w => Nat.ofBits_lt_two_pow _, fun dir => ?_⟩
    rintro ⟨x, x0, hx, gd⟩
    choose i i1 i2 i3 i4 i5 i6 i7 i8 using hx
    have root : Vt.st [] (x 0) ∈ Z false := by
      obtain ⟨b, hb⟩ := cov (Vt.st [] (x 0)) (Set.mem_univ _)
      cases b with
      | false => exact hb
      | true => exact absurd (run_of_region A τ _ _ (hZ true) _ x0 (i4 0) hb) na
    have next : ∀ m, Vt.tr (pth dir m) (tra A (i m)) ∈ Z false →
        f (Vt.tr (pth dir m) (tra A (i m))) = Vt.st (pth dir (m+1)) (x (m+1)) := by
      intro m hm
      have e := (h.me _ hm rfl).1
      have b := i7 m
      rw [Nat.testBit_ofBits_lt _ _ (i1 m)] at b
      simp only [bt] at b
      rw [pth_succ, ← i8 m]
      cases hd : dir m with
      | true => rw [hd] at b; exact of_decide_eq_true b
      | false =>
        rw [hd] at b
        have b := of_decide_eq_false b
        cases hf : f (Vt.tr (pth dir m) (tra A (i m))) with
        | st w q =>
          rw [hf] at e b
          obtain ⟨d', rfl, rfl⟩ := e
          cases d' with
          | true => exact absurd rfl b
          | false => rfl
        | tr w t => rw [hf] at e; exact e.elim
        | sk => rw [hf] at e; exact e.elim
    have mv : ∀ m, ET A τ (Vt.st (pth dir m) (x m)) (Vt.tr (pth dir m) (tra A (i m))) := by
      intro m
      refine ⟨rfl, ?_, i2 m, i3 m, i5 m, i6 m⟩
      unfold tra
      rw [List.getD_eq_getElem _ _ (i1 m)]
      exact List.getElem_mem _
    have s2t : ∀ m, Vt.st (pth dir m) (x m) ∈ Z false → Vt.tr (pth dir m) (tra A (i m)) ∈ Z false :=
      fun m hm => (h.opp _ hm (by simp [ownT]) _ (Set.mem_univ _) (mv m)).resolve_right (by simp)
    have inZ : ∀ m, Vt.st (pth dir m) (x m) ∈ Z false := by
      intro m
      induction m with
      | zero => exact root
      | succ m ih =>
        have t := s2t m ih
        rw [← next m t]
        exact (h.me _ t rfl).2.resolve_right (by simp)
    let π : ℕ → Vt := fun n => if n % 2 = 0 then Vt.st (pth dir (n/2)) (x (n/2))
      else Vt.tr (pth dir (n/2)) (tra A (i (n/2)))
    have g := h.play π (fun n => by
        simp only [π]; split_ifs
        · exact inZ _
        · exact s2t _ (inZ _)) (fun n => by
        rcases Nat.mod_two_eq_zero_or_one n with e | e
        · have e1 : (n+1) % 2 = 1 := by omega
          have e2 : (n+1)/2 = n/2 := by omega
          simp only [π, e, e1, e2, if_true, one_ne_zero, if_false]
          exact mv _
        · have e1 : (n+1) % 2 = 0 := by omega
          have e2 : (n+1)/2 = n/2+1 := by omega
          simp only [π, e, e1, e2, if_true, one_ne_zero, if_false]
          exact ⟨dir (n/2), pth_succ _ _, (i8 _).symm⟩) (fun n ov => by
        rcases Nat.mod_two_eq_zero_or_one n with e | e
        · simp [π, e, ownT] at ov
        · have e1 : (n+1) % 2 = 0 := by omega
          have e2 : (n+1)/2 = n/2+1 := by omega
          simp only [π, e, e1, e2, if_true, one_ne_zero, if_false]
          exact (next _ (s2t _ (inZ _))).symm)
    refine absurd (g.1 ?_) (by simp)
    rw [← good_half] at gd
    convert gd using 2 with n
    rcases Nat.mod_two_eq_zero_or_one n with e | e
    · simp [π, e, prT]
    · simp only [π, e, prT, one_ne_zero, if_false]
      rw [i2]
  · rintro ⟨s, _, hs⟩ ⟨ρ, h0, hlt, htr, hg⟩
    have ix : ∀ w, ∃ i < A.2.2.2.2.length, tra A i = (ρ w, τ w, ρ (w ++ [false]), ρ (w ++ [true])) := by
      intro w
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 (htr w)
      exact ⟨i, hi, by unfold tra; rw [List.getD_eq_getElem _ _ hi, e]⟩
    choose i hi ei using ix
    let W : ℕ → List Bool := fun n => Nat.rec [] (fun _ w => w ++ [(s w).testBit (i w)]) n
    let dir : ℕ → Bool := fun n => (s (W n)).testBit (i (W n))
    have hW : ∀ n, pth dir n = W n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [pth_succ, ih]
    refine hs dir ⟨fun n => ρ (pth dir n), h0, fun m => ?_, hg dir⟩
    refine ⟨i (pth dir m), hi _, ?_⟩
    rw [ei]
    refine ⟨rfl, rfl, hlt _, hlt _, hlt _, ?_, ?_⟩
    · change (s (pth dir m)).testBit _ = _
      rw [hW]
    · dsimp only
      rw [pth_succ]
      cases dir m <;> rfl

lemma primrec_pow2 : Primrec (fun n : ℕ => 2 ^ n) := by
  have h : (fun n : ℕ => 2 ^ n) = fun n => Nat.rec (motive := fun _ => ℕ) 1 (fun _ v => 2 * v) n := by
    funext n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ih]
  rw [h]
  exact Primrec.nat_rec' Primrec.id (Primrec.const 1)
    (Primrec.to₂ (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)))

lemma primrec_testBit : Primrec₂ (fun a i : ℕ => a.testBit i) := by
  have hbodd : ∀ n : ℕ, (n % 2 != 0) = n.bodd := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [Nat.bodd_succ]
      cases hm : m.bodd <;> simp [hm] at ih ⊢ <;> omega
  have h : (fun p : ℕ × ℕ => p.1.testBit p.2) = fun p => Nat.bodd (p.1 / 2 ^ p.2) := by
    funext ⟨a, i⟩
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, hbodd]
  exact Primrec.to₂ (Primrec.of_eq
    (Primrec.nat_bodd.comp (Primrec.nat_div.comp Primrec.fst (primrec_pow2.comp Primrec.snd)))
    (fun p => (congrFun h p).symm))


abbrev ST := ℕ × List (Pf × List Pf)

def stT (A : PT) (a s : ℕ) (d : Bool) (x : ST) : ST := dstep (oneA A) (accA A) (stA A a s d) x

def bl (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | L+1 => Nat.succ (Nat.pair B (bl B L))

lemma pair_mono {a a' b b' : ℕ} (h : a ≤ a') (h' : b ≤ b') : Nat.pair a b ≤ Nat.pair a' b' := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · rcases Nat.lt_or_eq_of_le h' with h' | rfl
    · exact le_of_lt (lt_trans (Nat.pair_lt_pair_left _ h) (Nat.pair_lt_pair_right _ h'))
    · exact le_of_lt (Nat.pair_lt_pair_left _ h)
  · rcases Nat.lt_or_eq_of_le h' with h' | rfl
    · exact le_of_lt (Nat.pair_lt_pair_right _ h')
    · exact le_rfl

lemma bl_bound {α : Type} [Encodable α] (B : ℕ) : ∀ (L : ℕ) (l : List α),
    (∀ x ∈ l, Encodable.encode x ≤ B) → l.length ≤ L → Encodable.encode l ≤ bl B L := by
  intro L
  induction L with
  | zero =>
    intro l _ h
    have : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; simp [bl]
  | succ L ih =>
    intro l h1 h2
    cases l with
    | nil => simp
    | cons a t =>
      rw [Encodable.encode_list_cons]
      exact Nat.succ_le_succ (pair_mono (h1 a (by simp))
        (ih t (fun x hx => h1 x (by simp [hx])) (by simpa using h2)))

def MM (A : PT) : ℕ := 2 ^ (uni A).length
def bP (A : PT) : ℕ := bl (Nat.pair A.2.1 (Nat.pair (cap A) A.2.1)) (uni A).length
def NN (A : PT) : ℕ := Nat.pair (2 * MM A + 3) (bl (Nat.pair (bP A) (bl (bP A) (MM A))) (MM A)) + 1

lemma pf_bound (A : PT) (l : Pf) (h : l.Sublist (uni A)) : Encodable.encode l ≤ bP A := by
  refine bl_bound _ _ _ ?_ h.length_le
  rintro ⟨q, c, q'⟩ hx
  obtain ⟨h1, h2, h3⟩ := (mem_uni A q c q').1 (h.subset hx)
  simp only [Encodable.encode_prod_val, Encodable.encode_nat]
  exact pair_mono h1.le (pair_mono h2 h3.le)

lemma PL_len (A : PT) (a s : ℕ → ℕ) (d : ℕ → Bool) (n : ℕ) :
    (PL (oneA A) (fA A a s d) n).length ≤ MM A := by
  classical
  have nd : (PL (oneA A) (fA A a s d) n).Nodup := List.Nodup.filter _ List.nodup_range
  have nd' : ((PL (oneA A) (fA A a s d) n).map (fun p => vv (oneA A) (fA A a s d) p n)).Nodup := by
    refine List.Nodup.map_on ?_ nd
    intro p hp q hq e
    have h1 := ((mem_PL _ _).1 hp).2
    have h2 := ((mem_PL _ _).1 hq).2
    rcases lt_trichotomy p q with h | h | h
    · exact absurd e (h2 p h)
    · exact h
    · exact absurd e.symm (h1 q h)
  have sub : ((PL (oneA A) (fA A a s d) n).map (fun p => vv (oneA A) (fA A a s d) p n)) ⊆
      (uni A).sublists := by
    intro l hl
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hl
    exact vv_sub A a s d p n
  have := (nd'.subperm sub).length_le
  simpa [List.length_sublists, MM] using this

lemma DD_bound (A : PT) (a s : ℕ → ℕ) (d : ℕ → Bool) (n : ℕ) :
    Encodable.encode (DD (oneA A) (accA A) (fA A a s d) n) < NN A := by
  have vb : ∀ p m, Encodable.encode (vv (oneA A) (fA A a s d) p m) ≤ bP A := fun p m =>
    pf_bound A _ (List.mem_sublists.1 (vv_sub A a s d p m))
  have h1 : (DD (oneA A) (accA A) (fA A a s d) n).1 ≤ 2 * MM A + 3 := by
    cases n with
    | zero => simp [DD, dinit]
    | succ n =>
      rw [DD_pr]
      have key : ∀ (l : List ℕ) (b : ℕ), l.foldr min b ≤ b := by
        intro l b
        induction l with
        | nil => simp
        | cons x t ih => exact le_trans (min_le_right _ _) ih
      refine le_trans (key _ _) ?_
      have := PL_len A a s d n
      simp only [List.length_map, QQ, List.length_append, List.length_cons, List.length_nil]
      omega
  have h2 : Encodable.encode (DD (oneA A) (accA A) (fA A a s d) n).2 ≤
      bl (Nat.pair (bP A) (bl (bP A) (MM A))) (MM A) := by
    rw [DD_inv]
    refine bl_bound _ _ _ ?_ (by simpa using PL_len A a s d n)
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
    rw [Encodable.encode_prod_val]
    refine pair_mono (vb _ _) ?_
    cases p with
    | zero => simp [sn]
    | succ p =>
      refine bl_bound _ _ _ ?_ (by simpa [sn] using PL_len A a s d p)
      intro y hy
      obtain ⟨p', _, rfl⟩ := List.mem_map.1 hy
      exact vb _ _
  have e : Encodable.encode (DD (oneA A) (accA A) (fA A a s d) n) =
      Nat.pair (DD (oneA A) (accA A) (fA A a s d) n).1
        (Encodable.encode (DD (oneA A) (accA A) (fA A a s d) n).2) := by
    rw [← Encodable.encode_nat (DD (oneA A) (accA A) (fA A a s d) n).1, ← Encodable.encode_prod_val]
  rw [e]
  exact Nat.lt_succ_of_le (pair_mono h1 h2)

def dc (c : ℕ) : ST := (Encodable.decode (α := ST) c).getD (0, [])

lemma dc_enc (x : ST) : dc (Encodable.encode x) = x := by
  unfold dc
  rw [Encodable.encodek]; rfl

def comp (A : PT) : PT :=
  (A.1, NN A, [Encodable.encode (dinit (oneA A) : ST)], (List.range (NN A)).map (fun c => (dc c).1),
    (List.range (NN A)).flatMap fun c => (List.range (2 ^ A.1)).flatMap fun a =>
      (List.range (2 ^ A.2.2.2.2.length)).map fun s =>
        (c, a, Encodable.encode (stT A a s false (dc c)), Encodable.encode (stT A a s true (dc c))))

lemma mem_comp (A : PT) (c a x y : ℕ) : (c, a, x, y) ∈ (comp A).2.2.2.2 ↔
    c < NN A ∧ a < 2 ^ A.1 ∧ ∃ s < 2 ^ A.2.2.2.2.length,
      Encodable.encode (stT A a s false (dc c)) = x ∧ Encodable.encode (stT A a s true (dc c)) = y := by
  simp only [comp, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨c', h1, a', h2, s, h3, rfl, rfl, h4, h5⟩
    exact ⟨h1, h2, s, h3, h4, h5⟩
  · rintro ⟨h1, h2, s, h3, h4, h5⟩
    exact ⟨c, h1, a, h2, s, h3, rfl, rfl, h4, h5⟩

lemma pr_comp (A : PT) (x : ST) (h : Encodable.encode x < NN A) :
    prA (comp A) (Encodable.encode x) = x.1 := by
  unfold prA comp
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h, Option.map_some,
    Option.getD_some, dc_enc]

theorem comp_iff (A : PT) (τ : List Bool → ℕ) (hτ : ∀ w, τ w < 2 ^ A.1) :
    AccT (comp A) τ ↔ ¬ AccT A τ := by
  rw [rabin_core]
  constructor
  · rintro ⟨ρ, h0, hlt, htr, hg⟩
    have h : ∀ w, ∃ s < 2 ^ A.2.2.2.2.length,
        Encodable.encode (stT A (τ w) s false (dc (ρ w))) = ρ (w ++ [false]) ∧
        Encodable.encode (stT A (τ w) s true (dc (ρ w))) = ρ (w ++ [true]) := fun w =>
      ((mem_comp A _ _ _ _).1 (htr w)).2.2
    choose s hs hs0 hs1 using h
    refine ⟨s, hs, fun dir => ?_⟩
    rw [← word_iff]
    have key : ∀ n, ρ (pth dir n) = Encodable.encode (DD (oneA A) (accA A)
        (fA A (fun m => τ (pth dir m)) (fun m => s (pth dir m)) dir) n) := by
      intro n
      induction n with
      | zero =>
        rw [show pth dir 0 = [] by simp [pth]]
        simpa [comp, DD] using h0
      | succ n ih =>
        have : ρ (pth dir n ++ [dir n]) =
            Encodable.encode (stT A (τ (pth dir n)) (s (pth dir n)) (dir n) (dc (ρ (pth dir n)))) := by
          cases dir n
          · exact (hs0 _).symm
          · exact (hs1 _).symm
        rw [pth_succ, this, ih, dc_enc]
        rfl
    convert hg dir using 2 with n
    rw [key, pr_comp _ _ (DD_bound _ _ _ _ _)]
  · rintro ⟨s, hs, hd⟩
    let r : List Bool → List Bool × ST := fun w =>
      w.foldl (fun u d => (u.1 ++ [d], stT A (τ u.1) (s u.1) d u.2)) ([], dinit (oneA A))
    have rs : ∀ w d, r (w ++ [d]) = ((r w).1 ++ [d], stT A (τ (r w).1) (s (r w).1) d (r w).2) := by
      intro w d; simp [r, List.foldl_append]
    have r1 : ∀ w, (r w).1 = w := by
      intro w
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w d ih => rw [rs, ih]
    have r2 : ∀ w d, (r (w ++ [d])).2 = stT A (τ w) (s w) d (r w).2 := by
      intro w d; rw [rs, r1]
    have key : ∀ dir n, (r (pth dir n)).2 = DD (oneA A) (accA A)
        (fA A (fun m => τ (pth dir m)) (fun m => s (pth dir m)) dir) n := by
      intro dir n
      induction n with
      | zero => rfl
      | succ n ih => rw [pth_succ, r2, ih]; rfl
    have lt : ∀ w, Encodable.encode (r w).2 < NN A := by
      intro w
      have : w = pth (fun i => w.getD i false) w.length := by
        unfold pth
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp [List.getD_eq_getElem?_getD, h1]
      rw [this, key]
      exact DD_bound _ _ _ _ _
    refine ⟨fun w => Encodable.encode (r w).2, ?_, lt, fun w => ?_, fun dir => ?_⟩
    · simp [comp, r]
    · rw [mem_comp]
      refine ⟨lt w, hτ w, s w, hs w, ?_, ?_⟩ <;> rw [dc_enc] <;>
        exact congrArg Encodable.encode (r2 _ _).symm
    · have := (word_iff A _ _ dir).2 (hd dir)
      convert this using 2 with n
      rw [pr_comp _ _ (lt _), key]

section Prim
open Primrec

lemma p_pr : Primrec₂ prA :=
  (Primrec.list_getD 0).comp (fst.comp (snd.comp (snd.comp (snd.comp fst)))) snd

lemma p_cap : Primrec cap :=
  Primrec.list_foldr (f := fun A : PT => A.2.2.2.1) (g := fun _ => 0) (h := fun _ x => max x.1 x.2)
    (fst.comp (snd.comp (snd.comp snd))) (Primrec.const 0)
    (Primrec.nat_max.comp (fst.comp snd) (snd.comp snd))

lemma p_tra : Primrec₂ tra :=
  (Primrec.list_getD (0,0,0,0)).comp (snd.comp (snd.comp (snd.comp (snd.comp fst)))) snd

lemma p_tgt : Primrec₂ tgt :=
  Primrec.ite (Primrec.eq.comp fst (Primrec.const true))
    (snd.comp (snd.comp (snd.comp snd))) (fst.comp (snd.comp (snd.comp snd)))

lemma p_uni : Primrec uni := by
  unfold uni
  refine Primrec.list_flatMap (Primrec.list_range.comp (fst.comp snd)) ?_
  refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp (p_cap.comp fst))) ?_
  refine Primrec.list_map (Primrec.list_range.comp (fst.comp (snd.comp (fst.comp fst)))) ?_
  exact Primrec.pair (snd.comp (fst.comp fst)) (Primrec.pair (snd.comp fst) snd)

abbrev Env := PT × ℕ × ℕ × Bool

lemma g_conj {E : Type} [Primcodable E] {t : E → ℕ × ℕ × ℕ × ℕ} {q a n s i q' : E → ℕ} {d : E → Bool}
    (ht : Primrec t) (hq : Primrec q) (ha : Primrec a) (hn : Primrec n) (hs : Primrec s)
    (hi : Primrec i) (hq' : Primrec q') (hd : Primrec d) :
    PrimrecPred (fun e => (t e).1 = q e ∧ (t e).2.1 = a e ∧ q e < n e ∧ (t e).2.2.1 < n e ∧
      (t e).2.2.2 < n e ∧ (s e).testBit (i e) = d e ∧ tgt (d e) (t e) = q' e) := by
  have hb : Primrec (fun e => (s e).testBit (i e)) := primrec_testBit.comp hs hi
  have hg : Primrec (fun e => tgt (d e) (t e)) := p_tgt.comp hd ht
  have c1 : PrimrecPred (fun e => (t e).1 = q e) := Primrec.eq.comp (fst.comp ht) hq
  have c2 : PrimrecPred (fun e => (t e).2.1 = a e) := Primrec.eq.comp (fst.comp (snd.comp ht)) ha
  have c3 : PrimrecPred (fun e => q e < n e) := Primrec.nat_lt.comp hq hn
  have c4 : PrimrecPred (fun e => (t e).2.2.1 < n e) :=
    Primrec.nat_lt.comp (fst.comp (snd.comp (snd.comp ht))) hn
  have c5 : PrimrecPred (fun e => (t e).2.2.2 < n e) :=
    Primrec.nat_lt.comp (snd.comp (snd.comp (snd.comp ht))) hn
  have c6 : PrimrecPred (fun e => (s e).testBit (i e) = d e) := Primrec.eq.comp hb hd
  have c7 : PrimrecPred (fun e => tgt (d e) (t e) = q' e) := Primrec.eq.comp hg hq'
  exact c1.and (c2.and (c3.and (c4.and (c5.and (c6.and c7)))))

def StpR (i : ℕ) (e : Env × ℕ × ℕ) : Prop := (tra e.1.1 i).1 = e.2.1 ∧
  (tra e.1.1 i).2.1 = e.1.2.1 ∧ e.2.1 < e.1.1.2.1 ∧
  (tra e.1.1 i).2.2.1 < e.1.1.2.1 ∧ (tra e.1.1 i).2.2.2 < e.1.1.2.1 ∧
  e.1.2.2.1.testBit i = e.1.2.2.2 ∧ tgt e.1.2.2.2 (tra e.1.1 i) = e.2.2

lemma p_StpR : PrimrecRel StpR := by
  have hv : Primrec (fun x : ℕ × Env × ℕ × ℕ => x.2.1) := fst.comp snd
  have hA : Primrec (fun x : ℕ × Env × ℕ × ℕ => x.2.1.1) := fst.comp hv
  have hn : Primrec (fun x : ℕ × Env × ℕ × ℕ => x.2.1.1.2.1) := fst.comp (snd.comp hA)
  have ha : Primrec (fun x : ℕ × Env × ℕ × ℕ => x.2.1.2.1) := fst.comp (snd.comp hv)
  have hs : Primrec (fun x : ℕ × Env × ℕ × ℕ => x.2.1.2.2.1) := fst.comp (snd.comp (snd.comp hv))
  have hd : Primrec (fun x : ℕ × Env × ℕ × ℕ => x.2.1.2.2.2) := snd.comp (snd.comp (snd.comp hv))
  have hq : Primrec (fun x : ℕ × Env × ℕ × ℕ => x.2.2.1) := fst.comp (snd.comp snd)
  have hq' : Primrec (fun x : ℕ × Env × ℕ × ℕ => x.2.2.2) := snd.comp (snd.comp snd)
  have ht : Primrec (fun x : ℕ × Env × ℕ × ℕ => tra x.2.1.1 x.1) := p_tra.comp hA fst
  have h := g_conj ht hq ha hn hs (fst : Primrec (fun x : ℕ × Env × ℕ × ℕ => x.1)) hq' hd
  exact h

lemma g_ex {E : Type} [Primcodable E] {R : ℕ → E → Prop} {l : E → ℕ} (hR : PrimrecRel R)
    (hl : Primrec l) : PrimrecPred (fun e => ∃ i < l e, R i e) := by
  have hi : Primrec (fun e : E => e) := Primrec.id
  have h := PrimrecRel.exists_mem_list hR
  have h' : PrimrecPred (fun e => ∃ i ∈ List.range (l e), R i e) :=
    h.comp (Primrec.list_range.comp hl) hi
  exact h'.of_eq (fun e => by simp only [List.mem_range])

lemma p_len : Primrec (fun e : Env × ℕ × ℕ => e.1.1.2.2.2.2.length) :=
  Primrec.list_length.comp (snd.comp (snd.comp (snd.comp (snd.comp (fst.comp fst)))))

lemma p_StpE : PrimrecPred (fun e : Env × ℕ × ℕ => ∃ i < e.1.1.2.2.2.2.length, StpR i e) :=
  g_ex p_StpR p_len

lemma stp_iff (e : Env × ℕ × ℕ) : (∃ i < e.1.1.2.2.2.2.length, StpR i e) ↔
    Stp e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 e.2.1 e.2.2 := Iff.rfl

lemma p_Stp : PrimrecPred (fun e : Env × ℕ × ℕ => Stp e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 e.2.1 e.2.2) :=
  p_StpE.of_eq stp_iff

lemma p_oneA : Primrec oneA := by
  have hR : PrimrecRel (fun (x : ℕ × ℕ × ℕ) (A : PT) => x.2.2 = x.1 ∧ x.2.1 = cap A) :=
    (Primrec.eq.comp (snd.comp (snd.comp fst)) (fst.comp fst)).and
      (Primrec.eq.comp (fst.comp (snd.comp fst)) (p_cap.comp snd))
  exact (PrimrecRel.listFilter hR).comp p_uni Primrec.id

lemma p_stA : Primrec (fun e : Env × Pf => stA e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 e.2) := by
  have h1 : PrimrecRel (fun (y : ℕ × ℕ × ℕ) (z : (ℕ × ℕ × ℕ) × Env) => y.1 = z.1.1 ∧
      Stp z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 y.2.2 z.1.2.2 ∧
      z.1.2.1 = min y.2.1 (prA z.2.1 z.1.2.2)) := by
    have hx : Primrec (fun w : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × Env => w.2.1) := fst.comp snd
    have he : Primrec (fun w : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × Env => w.2.2) := snd.comp snd
    exact (Primrec.eq.comp (fst.comp fst) (fst.comp hx)).and
      ((p_Stp.comp (Primrec.pair he (Primrec.pair (snd.comp (snd.comp fst)) (snd.comp (snd.comp hx))))).and
      (Primrec.eq.comp (fst.comp (snd.comp hx)) (Primrec.nat_min.comp (fst.comp (snd.comp fst))
        (p_pr.comp (fst.comp he) (snd.comp (snd.comp hx))))))
  have hR : PrimrecRel (fun (x : ℕ × ℕ × ℕ) (e : Env × Pf) => ∃ y ∈ e.2, y.1 = x.1 ∧
      Stp e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 y.2.2 x.2.2 ∧ x.2.1 = min y.2.1 (prA e.1.1 x.2.2)) :=
    (PrimrecRel.exists_mem_list h1).comp (snd.comp snd) (Primrec.pair fst (fst.comp snd))
  exact (PrimrecRel.listFilter hR).comp (p_uni.comp (fst.comp fst)) Primrec.id

lemma p_accA : Primrec (fun e : PT × Pf × Pf => accA e.1 e.2.1 e.2.2) := by
  have h1 : PrimrecRel (fun (z y : ℕ × ℕ × ℕ) => y.2.2 = z.1 ∧ z.2.2 = z.1 ∧ z.2.1 % 2 = 0) :=
    (Primrec.eq.comp (snd.comp (snd.comp snd)) (fst.comp fst)).and
      ((Primrec.eq.comp (snd.comp (snd.comp fst)) (fst.comp fst)).and
      (Primrec.eq.comp (Primrec.nat_mod.comp (fst.comp (snd.comp fst)) (Primrec.const 2)) (Primrec.const 0)))
  have hm : PrimrecRel (fun (L : List ℕ) (b : ℕ) => ∃ a ∈ L, a = b) :=
    PrimrecRel.exists_mem_list Primrec.eq
  have h2 : PrimrecRel (fun (y : ℕ × ℕ × ℕ) (e : PT × Pf) => y.1 ∈ e.1.2.2.1 ∧
      ∃ z ∈ e.2, y.2.2 = z.1 ∧ z.2.2 = z.1 ∧ z.2.1 % 2 = 0) := by
    refine PrimrecPred.and ?_ ((PrimrecRel.exists_mem_list h1).comp (snd.comp snd) fst)
    exact (hm.comp (fst.comp (snd.comp (snd.comp (fst.comp snd)))) (fst.comp fst)).of_eq
      (fun x => by simp)
  have h3 : PrimrecPred (fun e : PT × Pf × Pf => ¬ ∃ y ∈ e.2.1, y.1 ∈ e.1.2.2.1 ∧
      ∃ z ∈ e.2.2, y.2.2 = z.1 ∧ z.2.2 = z.1 ∧ z.2.1 % 2 = 0) :=
    ((PrimrecRel.exists_mem_list h2).comp (fst.comp snd) (Primrec.pair fst (snd.comp snd))).not
  exact h3.decide

section Gen
variable {E S : Type} [Primcodable E] [Primcodable S] [DecidableEq S]

lemma g_cnd {one : E → S} {f : E → S → S} {L : E → List (S × List S)} (h1 : Primrec one)
    (hf : Primrec₂ f) (hL : Primrec L) : Primrec (fun e => cnd (one e) (f e) (L e)) := by
  have a1 : Primrec₂ (fun (e : E) (x : S × List S) => f e x.1) := hf.comp fst (fst.comp snd)
  have a2 : Primrec₂ (fun (e : E) (x : S × List S) => (f e x.1, x.2)) :=
    Primrec.pair a1 (snd.comp snd)
  have a3 : Primrec (fun e => (L e).map (fun x => f e x.1)) := Primrec.list_map hL a1
  have a4 : Primrec (fun e => (L e).map (fun x => (f e x.1, x.2))) := Primrec.list_map hL a2
  have a5 : Primrec (fun e => [(one e, (L e).map (fun x => f e x.1))]) :=
    Primrec.list_cons.comp (Primrec.pair h1 a3) (Primrec.const [])
  exact Primrec.list_append.comp a4 a5

lemma g_getD {T : Type} [Primcodable T] {L : E → List T} {i : E → ℕ} {d : E → T} (hL : Primrec L)
    (hi : Primrec i) (hd : Primrec d) : Primrec (fun e => (L e).getD (i e) (d e)) := by
  have h : Primrec (fun e => ((L e)[i e]?).getD (d e)) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp hL hi) hd
  exact h.of_eq (fun e => by simp [List.getD_eq_getElem?_getD])

variable {one : E → S} {C : E → List (S × List S)}

lemma g_el (h1 : Primrec one) (hC : Primrec C) :
    Primrec (fun e : E × ℕ => (C e.1).getD e.2 (one e.1, [])) :=
  g_getD (hC.comp fst) snd (Primrec.pair (h1.comp fst) (Primrec.const []))

lemma g_slot (h1 : Primrec one) (hC : Primrec C) :
    Primrec (fun e : E × ℕ => slot (one e.1) (C e.1) e.2) := by
  have a1 : Primrec (fun e : E × ℕ => ((C e.1).getD e.2 (one e.1, [])).1) := fst.comp (g_el h1 hC)
  have a2 : Primrec (fun e : E × ℕ => (C e.1).map Prod.fst) :=
    Primrec.list_map (hC.comp fst) (fst.comp snd)
  exact Primrec.list_idxOf.comp a1 a2

lemma g_rng (hC : Primrec C) : Primrec (fun e => List.range (C e).length) :=
  Primrec.list_range.comp (Primrec.list_length.comp hC)

lemma g_kp (h1 : Primrec one) (hC : Primrec C) : Primrec (fun e => kp (one e) (C e)) := by
  have sw : Primrec (fun x : ℕ × E => (x.2, x.1)) := Primrec.pair snd fst
  have hs : Primrec (fun x : ℕ × E => slot (one x.2) (C x.2) x.1) := (g_slot h1 hC).comp sw
  have hR : PrimrecRel (fun (j : ℕ) (e : E) => slot (one e) (C e) j = j) := Primrec.eq.comp hs fst
  have hi : Primrec (fun e : E => e) := Primrec.id
  have hf : Primrec (fun e : E =>
      (List.range (C e).length).filter (fun j => decide (slot (one e) (C e) j = j))) :=
    (PrimrecRel.listFilter hR).comp (g_rng hC) hi
  have hg : Primrec₂ (fun (e : E) (j : ℕ) => (C e).getD j (one e, [])) := g_el h1 hC
  exact Primrec.list_map hf hg

lemma g_ev {acc : E → S → S → Bool} (h1 : Primrec one) (hC : Primrec C)
    (ha : Primrec (fun e : E × S × S => acc e.1 e.2.1 e.2.2)) :
    Primrec (fun e => ev (one e) (acc e) (C e)) := by
  have hs := g_slot h1 hC
  have h1' : Primrec (fun e : E × ℕ => one e.1) := h1.comp fst
  have b : Primrec (fun e : E × ℕ => ((C e.1).getD e.2 (one e.1, [])).2) := snd.comp (g_el h1 hC)
  have c0 := g_getD b (Primrec.const 0) h1'
  have ck := g_getD b hs h1'
  have hacc : Primrec (fun e : E × ℕ => acc e.1 (((C e.1).getD e.2 (one e.1, [])).2.getD 0 (one e.1))
      (((C e.1).getD e.2 (one e.1, [])).2.getD (slot (one e.1) (C e.1) e.2) (one e.1))) :=
    ha.comp (Primrec.pair fst (Primrec.pair c0 ck))
  have hi : Primrec (fun e : E × ℕ => if acc e.1 (((C e.1).getD e.2 (one e.1, [])).2.getD 0 (one e.1))
      (((C e.1).getD e.2 (one e.1, [])).2.getD (slot (one e.1) (C e.1) e.2) (one e.1)) = true
      then [2 * slot (one e.1) (C e.1) e.2 + 2] else []) :=
    Primrec.ite (Primrec.eq.comp hacc (Primrec.const true))
      (Primrec.list_cons.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hs)
        (Primrec.const 2)) (Primrec.const [])) (Primrec.const [])
  have ho : Primrec (fun e : E × ℕ => 2 * e.2 + 1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) snd)
  have hb := Primrec.ite (Primrec.eq.comp hs snd) (Primrec.const []) (Primrec.list_cons.comp ho hi)
  exact Primrec.list_flatMap (g_rng hC) hb

lemma g_prj {acc : E → S → S → Bool} (h1 : Primrec one) (hC : Primrec C)
    (ha : Primrec (fun e : E × S × S => acc e.1 e.2.1 e.2.2)) :
    Primrec (fun e => prj (one e) (acc e) (C e)) := by
  have hb : Primrec (fun e => 2 * (C e).length + 1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.list_length.comp hC))
  have hm : Primrec₂ (fun (_ : E) (x : ℕ × ℕ) => min x.1 x.2) :=
    Primrec.nat_min.comp (fst.comp snd) (snd.comp snd)
  exact Primrec.list_foldr (g_ev h1 hC ha) hb hm

lemma g_dstep {acc : E → S → S → Bool} {f : E → S → S} {x : E → ℕ × List (S × List S)}
    (h1 : Primrec one) (ha : Primrec (fun e : E × S × S => acc e.1 e.2.1 e.2.2))
    (hf : Primrec₂ f) (hx : Primrec x) : Primrec (fun e => dstep (one e) (acc e) (f e) (x e)) := by
  have hc := g_cnd h1 hf (snd.comp hx)
  exact Primrec.pair (g_prj h1 hc ha) (g_kp h1 hc)

end Gen

lemma g_acc {E : Type} [Primcodable E] {A : E → PT} {u v : E → Pf} (hA : Primrec A) (hu : Primrec u)
    (hv : Primrec v) : Primrec (fun e => accA (A e) (u e) (v e)) :=
  p_accA.comp (Primrec.pair hA (Primrec.pair hu hv))

lemma g_stA {E : Type} [Primcodable E] {w : E → Env} {v : E → Pf} (hw : Primrec w)
    (hv : Primrec v) : Primrec (fun e => stA (w e).1 (w e).2.1 (w e).2.2.1 (w e).2.2.2 (v e)) :=
  p_stA.comp (Primrec.pair hw hv)

set_option maxHeartbeats 2000000 in
lemma g_stT {E : Type} [Primcodable E] {w : E → Env} {x : E → ST} (hw : Primrec w)
    (hx : Primrec x) : Primrec (fun e => stT (w e).1 (w e).2.1 (w e).2.2.1 (w e).2.2.2 (x e)) := by
  have hA : Primrec (fun e => (w e).1) := fst.comp hw
  have h1 : Primrec (fun e => oneA (w e).1) := p_oneA.comp hA
  have ha : Primrec (fun e : E × Pf × Pf => accA (w e.1).1 e.2.1 e.2.2) :=
    g_acc (hA.comp fst) (fst.comp snd) (snd.comp snd)
  have hf : Primrec₂ (fun (e : E) (v : Pf) =>
      stA (w e).1 (w e).2.1 (w e).2.2.1 (w e).2.2.2 v) := g_stA (hw.comp fst) snd
  unfold stT
  exact g_dstep h1 ha hf hx

lemma p_stT : Primrec (fun e : Env × ST => stT e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 e.2) :=
  g_stT fst snd

lemma p_bl : Primrec₂ bl := by
  have h : Primrec₂ (fun (B : ℕ) (x : ℕ × ℕ) => Nat.succ (Nat.pair B x.2)) :=
    Primrec.succ.comp (Primrec₂.natPair.comp fst (snd.comp snd))
  have hr : Primrec₂ (fun B L : ℕ => (Nat.rec 0 (fun n IH => Nat.succ (Nat.pair B (n, IH).2)) L : ℕ)) :=
    Primrec.nat_rec (f := fun _ : ℕ => 0) (Primrec.const 0) h
  refine hr.of_eq fun B L => ?_
  induction L with
  | zero => rfl
  | succ L ih => exact congrArg (fun z => Nat.succ (Nat.pair B z)) ih

lemma p_MM : Primrec MM := primrec_pow2.comp (Primrec.list_length.comp p_uni)

lemma p_bP : Primrec bP :=
  p_bl.comp (Primrec₂.natPair.comp (fst.comp snd) (Primrec₂.natPair.comp p_cap (fst.comp snd)))
    (Primrec.list_length.comp p_uni)

lemma p_NN : Primrec NN :=
  Primrec.succ.comp (Primrec₂.natPair.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) p_MM) (Primrec.const 3))
    (p_bl.comp (Primrec₂.natPair.comp p_bP (p_bl.comp p_bP p_MM)) p_MM))

lemma p_dc : Primrec dc :=
  Primrec.option_getD.comp (Primrec.decode (α := ST)) (Primrec.const (0, []))

lemma p_init : Primrec (fun A : PT => [Encodable.encode (dinit (oneA A) : ST)]) := by
  have h : Primrec (fun A : PT => ((1, [(oneA A, [])]) : ST)) :=
    Primrec.pair (Primrec.const 1) (Primrec.list_cons.comp
      (Primrec.pair p_oneA (Primrec.const [])) (Primrec.const []))
  exact Primrec.list_cons.comp (Primrec.encode.comp h) (Primrec.const [])

lemma p_rN : Primrec (fun A : PT => List.range (NN A)) := Primrec.list_range.comp p_NN

lemma p_prs : Primrec (fun A : PT => (List.range (NN A)).map (fun c => (dc c).1)) := by
  have h : Primrec₂ (fun (_ : PT) (c : ℕ) => (dc c).1) := fst.comp (p_dc.comp snd)
  exact Primrec.list_map p_rN h

lemma p_ent (d : Bool) : Primrec (fun x : ((PT × ℕ) × ℕ) × ℕ =>
    Encodable.encode (stT x.1.1.1 x.1.2 x.2 d (dc x.1.1.2))) := by
  have hA : Primrec (fun x : ((PT × ℕ) × ℕ) × ℕ => x.1.1.1) := fst.comp (fst.comp fst)
  have hc : Primrec (fun x : ((PT × ℕ) × ℕ) × ℕ => dc x.1.1.2) := p_dc.comp (snd.comp (fst.comp fst))
  have ha : Primrec (fun x : ((PT × ℕ) × ℕ) × ℕ => x.1.2) := snd.comp fst
  have hv : Primrec (fun x : ((PT × ℕ) × ℕ) × ℕ =>
      (((x.1.1.1, x.1.2, x.2, d), dc x.1.1.2) : Env × ST)) :=
    Primrec.pair (Primrec.pair hA (Primrec.pair ha (Primrec.pair snd (Primrec.const d)))) hc
  have hs := p_stT.comp hv
  exact Primrec.encode.comp hs

lemma p_trs : Primrec (fun A : PT => (List.range (NN A)).flatMap fun c =>
    (List.range (2 ^ A.1)).flatMap fun a => (List.range (2 ^ A.2.2.2.2.length)).map fun s =>
      (c, a, Encodable.encode (stT A a s false (dc c)), Encodable.encode (stT A a s true (dc c)))) := by
  have hc : Primrec (fun x : ((PT × ℕ) × ℕ) × ℕ => x.1.1.2) := snd.comp (fst.comp fst)
  have ha : Primrec (fun x : ((PT × ℕ) × ℕ) × ℕ => x.1.2) := snd.comp fst
  have k1 : Primrec₂ (fun (x : (PT × ℕ) × ℕ) (s : ℕ) => (x.1.2, x.2,
      Encodable.encode (stT x.1.1 x.2 s false (dc x.1.2)),
      Encodable.encode (stT x.1.1 x.2 s true (dc x.1.2)))) :=
    Primrec.pair hc (Primrec.pair ha (Primrec.pair (p_ent false) (p_ent true)))
  have r1 : Primrec (fun x : (PT × ℕ) × ℕ => List.range (2 ^ x.1.1.2.2.2.2.length)) :=
    Primrec.list_range.comp (primrec_pow2.comp (Primrec.list_length.comp
      (snd.comp (snd.comp (snd.comp (snd.comp (fst.comp fst)))))))
  have k2 : Primrec₂ (fun (x : PT × ℕ) (a : ℕ) => (List.range (2 ^ x.1.2.2.2.2.length)).map fun s =>
      (x.2, a, Encodable.encode (stT x.1 a s false (dc x.2)),
        Encodable.encode (stT x.1 a s true (dc x.2)))) := Primrec.list_map r1 k1
  have r2 : Primrec (fun x : PT × ℕ => List.range (2 ^ x.1.1)) :=
    Primrec.list_range.comp (primrec_pow2.comp (fst.comp fst))
  have k3 : Primrec₂ (fun (A : PT) (c : ℕ) => (List.range (2 ^ A.1)).flatMap fun a =>
      (List.range (2 ^ A.2.2.2.2.length)).map fun s =>
      (c, a, Encodable.encode (stT A a s false (dc c)), Encodable.encode (stT A a s true (dc c)))) :=
    Primrec.list_flatMap r2 k2
  exact Primrec.list_flatMap p_rN k3

lemma p_comp : Primrec comp :=
  Primrec.pair fst (Primrec.pair p_NN (Primrec.pair p_init (Primrec.pair p_prs p_trs)))

end Prim

end OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H3

open OMA.P_restricted_chase_termination_guarded_multihead_R1_H3_R2_H3 in
theorem chase_r1_h3_r2_h3 : OMA.R_restricted_chase_termination_guarded_multihead_R1_H3_R2.H3 :=
  ⟨comp, p_comp.to_comp, fun A => ⟨rfl, fun τ hτ => comp_iff A τ hτ⟩⟩

end

theorem OMA.solution : type_of% @OMA.S_restricted_chase_termination_guarded_multihead.main :=
  OMA.R_restricted_chase_termination_guarded_multihead_R1.main chase_r1_h1 chase_r1_h2
    (OMA.R_restricted_chase_termination_guarded_multihead_R1_H3_R2.main
      chase_r1_h3_r2_h1 chase_r1_h3_r2_h2 chase_r1_h3_r2_h3)
