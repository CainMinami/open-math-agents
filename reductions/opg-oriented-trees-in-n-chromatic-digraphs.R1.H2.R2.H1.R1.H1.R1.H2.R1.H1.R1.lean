import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R2_H1_R1_H1_R1_H2_R1

-- Credit: @Qwert-ly

/-!
# Peeling leaves under one-sided domination

Reverse both digraphs if needed so that the available sets send arcs into
their complements. Work inside a minimal induced host at the required
chromatic threshold. A source leaf costs at most two colors. A sink leaf
can also be removed whenever a sufficiently chromatic subset has an exit
from each vertex to its complement.

H1 supplies the elementary outdegree bound for outward stars. H2 concerns
the remaining sink extension at a specified root. Induction supplies copies
of the pruned tree in every subset at the lower threshold.
-/

namespace OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1

open SimpleGraph OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical

private def turn {V : Type} (d : Bool) (D : Digraph V) : Digraph V :=
  ⟨fun x y => if d then D.Adj x y else D.Adj y x⟩

private theorem underlying_turn {V : Type} (d : Bool) (D : Digraph V) :
    fromRel (turn d D).Adj = fromRel D.Adj := by
  ext x y
  cases d <;> simp [fromRel_adj, turn, or_comm]

private theorem turn_tree {W : Type} (d : Bool) (T : Digraph W) (ht : IsOrientedTree T) :
    IsOrientedTree (turn d T) := by
  refine ⟨?_, by rw [underlying_turn]; exact ht.2⟩
  intro i j
  cases d
  · exact ht.1 j i
  · exact ht.1 i j

private def CopyIn {V W : Type} (D : Digraph V) (T : Digraph W) (S : Set V) : Prop :=
  ∃ f : W → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
    ∀ i j, T.Adj i j → D.Adj (f i) (f j)

private theorem unturn {V W : Type} (d : Bool) (D : Digraph V) (T : Digraph W)
    (h : CopyIn (turn d D) (turn d T) Set.univ) : ContainsSubdigraph D T := by
  obtain ⟨f, inj, _, edges⟩ := h
  refine ⟨f, inj, ?_⟩
  intro i j hij
  cases d
  · exact edges j i hij
  · exact edges i j hij

private theorem full_bound {V : Type} (G : SimpleGraph V) {n : ℕ}
    (h : (n : ℕ∞) ≤ G.chromaticNumber) :
    (n : ℕ∞) ≤ (G.induce Set.univ).chromaticNumber := by
  apply le_chromaticNumber_iff_colorable.mpr
  rintro m ⟨c⟩
  exact le_chromaticNumber_iff_colorable.mp h m
    ⟨Coloring.mk (fun v => c ⟨v, Set.mem_univ v⟩) (fun {_ _} e => c.valid e)⟩

private theorem delete_two {V : Type} (G : SimpleGraph V) (S B : Set V) {n : ℕ}
    (bound : ((n + 2 : ℕ) : ℕ∞) ≤ (G.induce S).chromaticNumber)
    (col : (G.induce B).Colorable 2) :
    (n : ℕ∞) ≤ (G.induce (S \ B)).chromaticNumber := by
  classical
  apply le_chromaticNumber_iff_colorable.mpr
  rintro m ⟨b⟩
  obtain ⟨a⟩ := col
  let f (x : S) : Fin 2 ⊕ Fin m :=
    if hx : x.val ∈ B then Sum.inl (a ⟨x.val, hx⟩) else Sum.inr (b ⟨x.val, x.property, hx⟩)
  have proper : ∀ {x y : S}, (G.induce S).Adj x y → f x ≠ f y := by
    intro x y e
    by_cases hx : x.val ∈ B <;> by_cases hy : y.val ∈ B
    · simpa only [f, dif_pos hx, dif_pos hy, ne_eq, Sum.inl.injEq] using
        (a.valid (show (G.induce B).Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ from e))
    · simp [f, hx, hy]
    · simp [f, hx, hy]
    · simpa only [f, dif_neg hx, dif_neg hy, ne_eq, Sum.inr.injEq] using
        (b.valid (show (G.induce (S \ B)).Adj ⟨x.val, x.property, hx⟩
          ⟨y.val, y.property, hy⟩ from e))
  let c : (G.induce S).Coloring (Fin 2 ⊕ Fin m) := Coloring.mk f proper
  have hc : (G.induce S).Colorable (2 + m) := by simpa using c.colorable
  have h := le_chromaticNumber_iff_colorable.mp bound (2 + m) hc
  omega

private theorem critical_set {V : Type} [Fintype V] (G : SimpleGraph V) (A : Set V)
    {t : ℕ∞} (h : t ≤ (G.induce A).chromaticNumber) :
    ∃ S ⊆ A, t ≤ (G.induce S).chromaticNumber ∧
      ∀ U ⊂ S, (G.induce U).chromaticNumber < t := by
  classical
  have ex : ∃ m : ℕ, ∃ S ⊆ A, t ≤ (G.induce S).chromaticNumber ∧ S.ncard = m :=
    ⟨A.ncard, A, Set.Subset.rfl, h, rfl⟩
  obtain ⟨S, sub, high, size⟩ := Nat.find_spec ex
  refine ⟨S, sub, high, ?_⟩
  intro U hu
  apply lt_of_not_ge
  intro big
  have lt : U.ncard < Nat.find ex := by
    rw [← size]
    exact Set.ncard_lt_ncard hu
  exact Nat.find_min ex lt ⟨U, hu.1.trans sub, big, rfl⟩

private theorem pair_star {W : Type} [Fintype W] (T : Digraph W) (ht : IsOrientedTree T)
    (size : Fintype.card W = 2) : ∃ c, ∀ i j, T.Adj i j → i = c := by
  classical
  let _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, ab⟩ := exists_pair_ne W
  have full : ({a, b} : Finset W) = Finset.univ := Finset.eq_univ_of_card _ (by simp [ab, size])
  have all (i : W) : i = a ∨ i = b := by
    have hi : i ∈ ({a, b} : Finset W) := full.symm ▸ Finset.mem_univ i
    simpa using hi
  have aux (x y : W) (cover : ∀ i, i = x ∨ i = y) (back : ¬ T.Adj y x) :
      ∀ i j, T.Adj i j → i = x := by
    intro i j e
    rcases cover i with h | h
    · exact h
    subst i
    rcases cover j with h | h
    · subst j
      exact (back e).elim
    · subst j
      exact (ht.1 y y e e).elim
  by_cases edge : T.Adj a b
  · exact ⟨a, aux a b all (ht.1 a b edge)⟩
  · exact ⟨b, aux b a (fun i => (all i).symm) edge⟩

private theorem star_copy {V W : Type} [Fintype W] (D : Digraph V) (S : Set V)
    (T : Digraph W) (ht : IsOrientedTree T) {n : ℕ} (size : Fintype.card W = n + 1)
    (c : W) (center : ∀ i j, T.Adj i j → i = c)
    (large : ∃ x ∈ S, ∃ e : Fin n ↪ V, ∀ i, e i ∈ S ∧ e i ≠ x ∧ D.Adj x (e i)) :
    CopyIn D T S := by
  classical
  obtain ⟨x, hx, e, he⟩ := large
  let L : Set W := ({c} : Set W)ᶜ
  have card : Fintype.card L = n := by
    rw [show Fintype.card L = Fintype.card W - Fintype.card ({c} : Set W) from
      Fintype.card_compl_set ({c} : Set W)]
    simp [size]
  let a : L ≃ Fin n := Fintype.equivFinOfCardEq card
  let f (i : W) := if hi : i = c then x else e (a ⟨i, hi⟩)
  have fc : f c = x := dif_pos rfl
  have other (i : W) (hi : i ≠ c) : f i = e (a ⟨i, hi⟩) := dif_neg hi
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j eq
    by_cases hi : i = c <;> by_cases hj : j = c
    · exact hi.trans hj.symm
    · rw [hi, fc, other j hj] at eq
      exact ((he _).2.1 eq.symm).elim
    · rw [hj, fc, other i hi] at eq
      exact ((he _).2.1 eq).elim
    · rw [other i hi, other j hj] at eq
      exact congrArg Subtype.val (a.injective (e.injective eq))
  · intro i
    by_cases hi : i = c
    · rw [hi, fc]
      exact hx
    · rw [other i hi]
      exact (he _).1
  · intro i j h
    have hi := center i j h
    subst i
    have hj : j ≠ c := by
      intro eq
      subst j
      exact ht.1 c c h h
    rw [fc, other j hj]
    exact (he _).2.2

private theorem choose_leaf {W : Type} [Fintype W] [Nontrivial W]
    (T : Digraph W) (ht : IsOrientedTree T) :
    ∃ v w, (fromRel T.Adj).Adj v w ∧ (∀ z, (fromRel T.Adj).Adj v z → z = w) ∧
      (T.Adj v w ∨ ∀ i j, T.Adj i j → (∀ z, (fromRel T.Adj).Adj i z → z = j) → False) := by
  classical
  by_cases src : ∃ i j, T.Adj i j ∧ ∀ z, (fromRel T.Adj).Adj i z → z = j
  · obtain ⟨i, j, h, uniq⟩ := src
    have ne : i ≠ j := by
      intro eq
      subst j
      exact ht.1 i i h h
    exact ⟨i, j, (fromRel_adj T.Adj i j).mpr ⟨ne, .inl h⟩, uniq, .inl h⟩
  · obtain ⟨v, hv⟩ := ht.2.exists_vert_degree_one_of_nontrivial
    obtain ⟨w, e, uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
    exact ⟨v, w, e, uniq, .inr fun i j h u => src ⟨i, j, h, u⟩⟩

private theorem extend_leaf {V W : Type} (D : Digraph V) (T : Digraph W)
    (ht : IsOrientedTree T) (S : Set V) (v w : W) (hne : w ≠ v)
    (unique : ∀ z, (fromRel T.Adj).Adj v z → z = w)
    (f : ↥(({v} : Set W)ᶜ) → V) (inj : Function.Injective f) (inside : ∀ i, f i ∈ S)
    (pres : ∀ i j : ↥(({v} : Set W)ᶜ), T.Adj i.val j.val → D.Adj (f i) (f j))
    (y : V) (hy : y ∈ S) (fresh : ∀ i, f i ≠ y)
    (toward : T.Adj v w → D.Adj y (f ⟨w, hne⟩))
    (away : T.Adj w v → D.Adj (f ⟨w, hne⟩) y) : CopyIn D T S := by
  classical
  let g (i : W) := if hi : i = v then y else f ⟨i, hi⟩
  have leaf : g v = y := dif_pos rfl
  have old (i : W) (hi : i ≠ v) : g i = f ⟨i, hi⟩ := dif_neg hi
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i j he
    by_cases hi : i = v <;> by_cases hj : j = v
    · exact hi.trans hj.symm
    · rw [hi, leaf, old j hj] at he
      exact (fresh _ he.symm).elim
    · rw [hj, leaf, old i hi] at he
      exact (fresh _ he).elim
    · rw [old i hi, old j hj] at he
      exact congrArg Subtype.val (inj he)
  · intro i
    by_cases hi : i = v
    · rw [hi, leaf]
      exact hy
    · rw [old i hi]
      exact inside _
  · intro i j h
    have ne : i ≠ j := by
      intro eq
      subst j
      exact ht.1 i i h h
    by_cases hi : i = v
    · subst i
      have eq : j = w := unique j ((fromRel_adj T.Adj v j).mpr ⟨ne, .inl h⟩)
      subst j
      rw [leaf, old w hne]
      exact toward h
    by_cases hj : j = v
    · subst j
      have eq : i = w := unique i ((fromRel_adj T.Adj v i).mpr ⟨ne.symm, .inr h⟩)
      subst i
      rw [old w hne, leaf]
      exact away h
    rw [old i hi, old j hj]
    exact pres ⟨i, hi⟩ ⟨j, hj⟩ h

private theorem peel {V W : Type} [Fintype W] (D : Digraph V) (T : Digraph W)
    (ht : IsOrientedTree T) {n : ℕ} (size : Fintype.card W = n + 1) (S : Set V)
    (high : ((2 * n : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce S).chromaticNumber)
    (hn : 2 ≤ n)
    (other : ∀ c, ∃ i j, T.Adj i j ∧ i ≠ c)
    (dom : ∃ B ⊆ S, ((fromRel D.Adj).induce B).Colorable 2 ∧
      ∀ x ∈ S \ B, ∃ y ∈ B, D.Adj y x)
    (ih : ∀ (U : Type) [Fintype U] (R : Digraph U), IsOrientedTree R → Fintype.card U = n →
      ∀ A ⊆ S, ((2*n-2 : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce A).chromaticNumber → CopyIn D R A)
    (residual : (∀ A ⊆ S, ((2*n-2 : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce A).chromaticNumber →
        ∃ x ∈ A, ∀ y ∈ S, D.Adj x y → y ∈ A) →
      ∀ (U : Type) [Fintype U] (R : Digraph U) (p : U), IsOrientedTree R → Fintype.card U = n →
        (∃ i j, R.Adj i j ∧ i ≠ p) →
        (∀ i j, R.Adj i j → (∀ z, (fromRel R.Adj).Adj i z → z = j) → i = p) →
        ∃ f : U → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
          (∀ i j, R.Adj i j → D.Adj (f i) (f j)) ∧
          ∃ y ∈ S, (∀ i, f i ≠ y) ∧ D.Adj (f p) y) :
    CopyIn D T S := by
  classical
  let _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, w, vw, unique, choiceDir⟩ := choose_leaf T ht
  have hne : w ≠ v := vw.ne.symm
  let L : Set W := ({v} : Set W)ᶜ
  let R : Digraph L := ⟨fun i j => T.Adj i.val j.val⟩
  let p : L := ⟨w, hne⟩
  have underlying : fromRel R.Adj = (fromRel T.Adj).induce L := by
    ext i j
    change (i ≠ j ∧ (T.Adj i.val j.val ∨ T.Adj j.val i.val)) ↔
      (i.val ≠ j.val ∧ (T.Adj i.val j.val ∨ T.Adj j.val i.val))
    simp [Subtype.ext_iff]
  have tree : IsOrientedTree R := by
    have hv : (fromRel T.Adj).degree v = 1 :=
      degree_eq_one_iff_existsUnique_adj.mpr ⟨w, vw, unique⟩
    refine ⟨fun i j => ht.1 i.val j.val, ?_⟩
    rw [underlying]
    exact ⟨ht.2.connected.induce_compl_singleton_of_degree_eq_one hv, ht.2.isAcyclic.induce L⟩
  have card : Fintype.card L = n := by
    rw [show Fintype.card L = Fintype.card W - Fintype.card ({v} : Set W) from
      Fintype.card_compl_set ({v} : Set W)]
    simp [size]
  have smaller := ih L R tree card
  rcases choiceDir with forward | sinks
  · obtain ⟨B, sub, col, hit⟩ := dom
    have enough : ((2*n-2+2 : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce S).chromaticNumber := by
      rw [show 2*n-2+2 = 2*n by omega]
      exact high
    obtain ⟨f, inj, inside, pres⟩ := smaller (S \ B) (fun _ h => h.1)
      (delete_two (fromRel D.Adj) S B enough col)
    obtain ⟨y, hy, edge⟩ := hit (f p) (inside p)
    refine extend_leaf D T ht S v w hne unique f inj (fun i => (inside i).1) pres y
      (sub hy) ?_ (fun _ => edge) (fun h => (ht.1 v w forward h).elim)
    intro i eq
    exact (inside i).2 (eq.symm ▸ hy)
  · have back : ¬ T.Adj v w := fun h => sinks v w h unique
    by_cases exits : ∃ A ⊆ S, ((2*n-2 : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce A).chromaticNumber ∧
        ∀ x ∈ A, ∃ y ∈ S \ A, D.Adj x y
    · obtain ⟨A, sub, big, hit⟩ := exits
      obtain ⟨f, inj, inside, pres⟩ := smaller A sub big
      obtain ⟨y, hy, edge⟩ := hit (f p) (inside p)
      refine extend_leaf D T ht S v w hne unique f inj (fun i => sub (inside i)) pres y
        hy.1 ?_ (fun h => (back h).elim) (fun _ => edge)
      intro i eq
      exact hy.2 (eq ▸ inside i)
    have trapped : ∀ A ⊆ S, ((2*n-2 : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce A).chromaticNumber →
        ∃ x ∈ A, ∀ y ∈ S, D.Adj x y → y ∈ A := by
      intro A sub big
      by_contra! noTrap
      apply exits
      refine ⟨A, sub, big, ?_⟩
      intro x hx
      obtain ⟨y, hy, e, out⟩ := noTrap x hx
      exact ⟨y, ⟨hy, out⟩, e⟩
    have root : ∀ i j, R.Adj i j → (∀ z, (fromRel R.Adj).Adj i z → z = j) → i = p := by
      intro i j e uniq
      by_contra ne
      apply sinks i.val j.val e
      intro z hz
      by_cases eq : z = v
      · subst z
        exact (ne (Subtype.ext (unique i.val hz.symm))).elim
      · have adj : (fromRel R.Adj).Adj i ⟨z, eq⟩ := by
          rw [underlying]
          exact hz
        exact congrArg Subtype.val (uniq ⟨z, eq⟩ adj)
    have branch : ∃ i j, R.Adj i j ∧ i ≠ p := by
      obtain ⟨i, j, e, ne⟩ := other w
      have diff : i ≠ j := by
        intro eq
        subst j
        exact ht.1 i i e e
      have hi : i ≠ v := by
        intro eq
        subst i
        have jw := unique j ((fromRel_adj T.Adj v j).mpr ⟨diff, .inl e⟩)
        subst j
        exact back e
      have hj : j ≠ v := by
        intro eq
        subst j
        exact ne (unique i ((fromRel_adj T.Adj v i).mpr ⟨diff.symm, .inr e⟩))
      exact ⟨⟨i, hi⟩, ⟨j, hj⟩, e, fun eq => ne (congrArg Subtype.val eq)⟩
    obtain ⟨f, inj, inside, pres, y, hy, fresh, edge⟩ :=
      residual trapped L R p tree card branch root
    exact extend_leaf D T ht S v w hne unique f inj inside pres y hy fresh
      (fun h => (back h).elim) (fun _ => edge)

def H1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (V : Type) [Fintype V] (D : Digraph V) (S : Set V),
    ((2*n : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce S).chromaticNumber →
      ∃ x ∈ S, ∃ e : Fin n ↪ V, ∀ i, e i ∈ S ∧ e i ≠ x ∧ D.Adj x (e i)

def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (V : Type) [Fintype V] (D : Digraph V) (S : Set V),
    ((2*n : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce S).chromaticNumber →
    (∀ A ⊂ S, ((fromRel D.Adj).induce A).chromaticNumber < ((2*n : ℕ) : ℕ∞)) →
    (∀ A ⊆ S, ∃ B ⊆ A, ((fromRel D.Adj).induce B).Colorable 2 ∧
      ∀ x ∈ A \ B, ∃ y ∈ B, D.Adj y x) →
    (∀ A ⊆ S, ((2*n-2 : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce A).chromaticNumber →
      ∃ x ∈ A, ∀ y ∈ S, D.Adj x y → y ∈ A) →
    ∀ (U : Type) [Fintype U] (R : Digraph U) (p : U), IsOrientedTree R → Fintype.card U = n →
      (∃ i j, R.Adj i j ∧ i ≠ p) →
      (∀ i j, R.Adj i j → (∀ z, (fromRel R.Adj).Adj i z → z = j) → i = p) →
      (∀ A ⊆ S, ((2*n-2 : ℕ) : ℕ∞) ≤ ((fromRel D.Adj).induce A).chromaticNumber →
        ∃ f : U → V, Function.Injective f ∧ (∀ i, f i ∈ A) ∧
          ∀ i j, R.Adj i j → D.Adj (f i) (f j)) →
      ∃ f : U → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
        (∀ i j, R.Adj i j → D.Adj (f i) (f j)) ∧
        ∃ y ∈ S, (∀ i, f i ≠ y) ∧ D.Adj (f p) y

theorem main : H1 → H2 → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro large rooted k _ _ _ hk V _ D bound T ht _ directions
  obtain ⟨d, good, _⟩ := directions
  let E := turn d D
  have dom : ∀ A : Set V, ∃ B ⊆ A, ((fromRel E.Adj).induce B).Colorable 2 ∧
      ∀ x ∈ A \ B, ∃ y ∈ B, E.Adj y x := by
    intro A
    obtain ⟨B, sub, col, hit⟩ := good A
    refine ⟨B, sub, ?_, hit⟩
    change ((fromRel (turn d D).Adj).induce B).Colorable 2
    rw [underlying_turn]
    exact col
  suffices solve : ∀ r : ℕ, ∀ (W : Type) [Fintype W] (P : Digraph W),
      IsOrientedTree P → Fintype.card W = r + 2 →
      ∀ A : Set V, ((2*(r+1) : ℕ) : ℕ∞) ≤ ((fromRel E.Adj).induce A).chromaticNumber →
        CopyIn E P A by
    apply unturn d D T
    refine solve (k-2) (Fin k) (turn d T) (turn_tree d T ht) ?_ Set.univ ?_
    · rw [Fintype.card_fin]
      omega
    · apply full_bound
      change ((2*(k-2+1) : ℕ) : ℕ∞) ≤ (fromRel (turn d D).Adj).chromaticNumber
      rw [underlying_turn, show 2*(k-2+1) = 2*k-2 by omega]
      exact bound
  intro r
  induction r with
  | zero =>
    intro W _ P hp size A high
    obtain ⟨c, center⟩ := pair_star P hp size
    exact star_copy E A P hp (n := 1) size c center (large 1 le_rfl V E A high)
  | succ r ih =>
    intro W _ P hp size A high
    by_cases star : ∃ c, ∀ i j, P.Adj i j → i = c
    · obtain ⟨c, center⟩ := star
      exact star_copy E A P hp (n := r+2) size c center (large (r+2) (by omega) V E A high)
    push Not at star
    obtain ⟨S, sub, big, critical⟩ := critical_set (fromRel E.Adj) A high
    have smaller : ∀ (U : Type) [Fintype U] (R : Digraph U), IsOrientedTree R →
        Fintype.card U = r+2 → ∀ B ⊆ S,
        ((2*(r+2)-2 : ℕ) : ℕ∞) ≤ ((fromRel E.Adj).induce B).chromaticNumber → CopyIn E R B := by
      intro U _ R tree card B _ hB
      rw [show 2*(r+2)-2 = 2*(r+1) by omega] at hB
      exact ih U R tree card B hB
    have localCopy : CopyIn E P S := by
      refine peel E P hp (n := r+2) size S big (by omega) star (dom S) smaller ?_
      intro trapped U _ R p tree card branch root
      exact rooted (r+2) (by omega) V E S big critical (fun B _ => dom B)
        trapped U R p tree card branch root (smaller U R tree card)
    obtain ⟨f, inj, inside, pres⟩ := localCopy
    exact ⟨f, inj, fun i => sub (inside i), pres⟩

end OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1
