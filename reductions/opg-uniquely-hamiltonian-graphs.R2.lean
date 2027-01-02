import OMAStatements.S_opg_uniquely_hamiltonian_graphs

-- Reduction opg-uniquely-hamiltonian-graphs.R2 of R-regular graphs are not uniquely hamiltonian.
-- Credit: @Ethant35
/-!
# Regular Hamiltonian graphs via fixed paths and binary interval matrices

Label the given tour by the cyclic order on Fin n. Odd degree is handled
by rotation parity. At even degree we extract an oriented two-factor q
off the tour. Its edges are the available chords in the two finite statements.

We eliminate two cases unconditionally.

* An involution matches the vertices by chords, allowing unmatched vertices
  only at the ends of one edge of the given tour.
* After a cyclic shift by a, mark a set I containing zero. Consecutive marks
  are allowed only across the first edge. A prefix with no further marks can
  be frozen. Every unmarked vertex beyond the frozen prefix and adjacent to
  a mark on the original tour has a chord to a mark. Rotating paths in a
  graph of selected chords gives a second tour.

For the remaining chord patterns a jump from i to j is allowed when i has
a chord to j+1. A jump permutation τ redirects the old successor of i to
τ i + 1. Vertices outside its support keep their old successors. The binary
matrix has row i equal to the indicator of the closed prefix through τ i
minus the indicator of the open prefix before i. We prove that it has
nonzero determinant exactly when the new successors form one orbit.

A single successful jump cycle must have odd length. The two open
hypotheses ask for a pair of disjoint jump cycles in the all-even case
and one jump cycle when some odd jump cycle is available. These are
sufficient conditions. Their necessity for Sheehan is not assumed.
-/

namespace OMA.R_opg_uniquely_hamiltonian_graphs_R2
open SimpleGraph Finset OMA.S_opg_uniquely_hamiltonian_graphs
open scoped BigOperators

/-- Even case. If every directed cycle of jumps has even length, find a pair
with disjoint supports whose combined interval matrix is nonsingular. -/
def H1 : Prop :=
  ∀ n : ℕ, [NeZero n] → 5 ≤ n → ∀ q : Equiv.Perm (Fin n),
    (∀ x, q (q x) ≠ x ∧ q x ≠ x+1 ∧ x ≠ q x+1) →
    (¬ ∃ (a : Fin n) (m : Fin n → Fin n), Function.Involutive m ∧
      (∀ i, i ≠ 0 → i ≠ 1 → m i ≠ i) ∧
      ∀ i, m i ≠ i → q (i+a) = m i+a ∨ q (m i+a) = i+a) →
    (¬ ∃ (a : Fin n) (I : Finset (Fin n)) (cut : ℕ),
      0 ∈ I ∧ (∀ x ∈ I, x+1 ∈ I → x = 0) ∧ cut < n ∧
      (∀ i : Fin n, 0 < i.val → i.val < cut → i ∉ I) ∧
      ∀ u : Fin n, u ∉ I → cut ≤ u.val → (u-1 ∈ I ∨ u+1 ∈ I) →
        ∃ w ∈ I, q (u+a) = w+a ∨ q (w+a) = u+a) →
    let jump := fun τ : Equiv.Perm (Fin n) =>
      ∀ i, τ i ≠ i → q i = τ i+1 ∨ q (τ i+1) = i
    (∀ τ : Equiv.Perm (Fin n), τ.IsCycle → jump τ → Even τ.support.card) →
      ∃ α β : Equiv.Perm (Fin n), α.IsCycle ∧ β.IsCycle ∧
        Disjoint α.support β.support ∧ jump α ∧ jump β ∧
        (Matrix.of fun i j : Fin n =>
          (if j ≤ (α * β) i then (1:ZMod 2) else 0) -
          (if j < i then (1:ZMod 2) else 0)).det ≠ 0

/-- Odd case. Given an odd directed cycle of jumps, find one directed cycle
of jumps with a nonsingular interval matrix. The two cycles may differ. -/
def H2 : Prop :=
  ∀ n : ℕ, [NeZero n] → 5 ≤ n → ∀ q : Equiv.Perm (Fin n),
    (∀ x, q (q x) ≠ x ∧ q x ≠ x+1 ∧ x ≠ q x+1) →
    (¬ ∃ (a : Fin n) (m : Fin n → Fin n), Function.Involutive m ∧
      (∀ i, i ≠ 0 → i ≠ 1 → m i ≠ i) ∧
      ∀ i, m i ≠ i → q (i+a) = m i+a ∨ q (m i+a) = i+a) →
    (¬ ∃ (a : Fin n) (I : Finset (Fin n)) (cut : ℕ),
      0 ∈ I ∧ (∀ x ∈ I, x+1 ∈ I → x = 0) ∧ cut < n ∧
      (∀ i : Fin n, 0 < i.val → i.val < cut → i ∉ I) ∧
      ∀ u : Fin n, u ∉ I → cut ≤ u.val → (u-1 ∈ I ∨ u+1 ∈ I) →
        ∃ w ∈ I, q (u+a) = w+a ∨ q (w+a) = u+a) →
    let jump := fun τ : Equiv.Perm (Fin n) =>
      ∀ i, τ i ≠ i → q i = τ i+1 ∨ q (τ i+1) = i
    (∃ τ : Equiv.Perm (Fin n), τ.IsCycle ∧ jump τ ∧ Odd τ.support.card) →
      ∃ τ : Equiv.Perm (Fin n), τ.IsCycle ∧ jump τ ∧
        (Matrix.of fun i j : Fin n =>
          (if j ≤ τ i then (1:ZMod 2) else 0) -
          (if j < i then (1:ZMod 2) else 0)).det ≠ 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H2.lean#L43-L152 (via LTS Wiki)
lemma cycle_indexing {V : Type} [Fintype V] [DecidableEq V] [NeZero (Fintype.card V)]
    (G : SimpleGraph V) (v : V) (c : G.Walk v v)
    (hc : OMA.S_opg_uniquely_hamiltonian_graphs.IsHamiltonCycle G c) :
    3 ≤ Fintype.card V ∧
    ∃ (e : Fin (Fintype.card V) ≃ V),
      (∀ i : Fin (Fintype.card V), G.Adj (e i) (e (i + 1))) ∧
      (∀ x y : V, s(x, y) ∈ c.edges ↔
        ∃ i : Fin (Fintype.card V), s(x, y) = s(e i, e (i + 1))) := by
  have hcyc : c.IsCycle := hc.1
  have hham : ∀ w, w ∈ c.support := hc.2
  have h3 : 3 ≤ c.length := hcyc.three_le_length
  have hnodup : c.support.dropLast.Nodup := hcyc.nodup_dropLast_support
  have hlen_sup : c.support.length = c.length + 1 := Walk.length_support c
  have hlen_dl : c.support.dropLast.length = c.length := by
    rw [List.length_dropLast, hlen_sup]; omega
  have hmem_dl : ∀ w : V, w ∈ c.support.dropLast := by
    intro w
    have hw := hham w
    have hne : c.support ≠ [] := Walk.support_ne_nil c
    have hsplit : c.support = c.support.dropLast ++ [c.support.getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    rw [hsplit, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact hw
    · have hlast : c.support.getLast hne = v := Walk.getLast_support c
      have hpos : 0 < c.support.dropLast.length := by rw [hlen_dl]; omega
      have h0 : c.support.dropLast[0] = v := by
        rw [List.getElem_dropLast (by omega), ← List.head_eq_getElem_zero hne, Walk.head_support c]
      have hmem : v ∈ c.support.dropLast :=
        Eq.subst (motive := fun x => x ∈ c.support.dropLast) h0 (List.getElem_mem hpos)
      rw [hlast]
      exact hmem
  have hcard : c.length = Fintype.card V := by
    have h1 : c.support.dropLast.toFinset = Finset.univ := by
      ext w; simp [hmem_dl w]
    have h2 := congrArg Finset.card h1
    rw [List.toFinset_card_of_nodup hnodup, Finset.card_univ, hlen_dl] at h2
    exact h2
  have hn3 : 3 ≤ Fintype.card V := hcard ▸ h3
  have hbij : Function.Bijective (fun i : Fin (Fintype.card V) =>
      c.support.dropLast[i.val]'(by rw [hlen_dl, hcard]; exact i.isLt)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j hij => ?_, by simp⟩
    exact Fin.ext (hnodup.getElem_inj_iff.mp hij)
  let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective _ hbij
  have he_def : ∀ i : Fin (Fintype.card V),
      e i = c.support.dropLast[i.val]'(by rw [hlen_dl, hcard]; exact i.isLt) :=
    fun _ => rfl
  have hgetVert_eq : ∀ i : ℕ, (hi : i < Fintype.card V) →
      c.getVert i = e ⟨i, hi⟩ := by
    intro i hi
    rw [he_def, Walk.getVert_eq_support_getElem c (by rw [hcard]; omega),
      List.getElem_dropLast]
  have hlast_eq : c.getVert (Fintype.card V) = e ⟨0, by omega⟩ := by
    calc
      c.getVert (Fintype.card V) = c.getVert c.length := by rw [hcard]
      _ = v := Walk.getVert_length c
      _ = c.support.head (Walk.support_ne_nil c) := (Walk.head_support c).symm
      _ = c.support[0]'(by rw [hlen_sup]; omega) := List.head_eq_getElem_zero _
      _ = c.support.dropLast[0]'(by rw [hlen_dl]; omega) := (List.getElem_dropLast _).symm
      _ = e ⟨0, by omega⟩ := (he_def ⟨0, by omega⟩).symm
  have hfin_last : ∀ i : Fin (Fintype.card V), i.val + 1 = Fintype.card V →
      i + 1 = ⟨0, by omega⟩ := fun i h => by
    ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < Fintype.card V), h]
  have hfin_lt : ∀ (i : Fin (Fintype.card V)) (hlt : i.val + 1 < Fintype.card V),
      i + 1 = ⟨i.val + 1, hlt⟩ := fun i hlt => by
    ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < Fintype.card V),
      Nat.mod_eq_of_lt hlt]
  have hadj : ∀ i : Fin (Fintype.card V), G.Adj (e i) (e (i + 1)) := by
    intro i
    have hi_len : i.val < c.length := by rw [hcard]; exact i.isLt
    have hadj_i := c.adj_getVert_succ hi_len
    rw [hgetVert_eq i.val i.isLt] at hadj_i
    by_cases hlast : i.val + 1 = Fintype.card V
    · have hi1 := hfin_last i hlast
      have hgv : c.getVert (i.val + 1) = e (i + 1) := by
        rw [hlast, hi1]; exact hlast_eq
      rwa [hgv] at hadj_i
    · have hi_lt : i.val + 1 < Fintype.card V := by omega
      have hi1 := hfin_lt i hi_lt
      have hgv : c.getVert (i.val + 1) = e (i + 1) := by
        rw [hi1]; exact hgetVert_eq (i.val + 1) hi_lt
      rwa [hgv] at hadj_i
  have hedges : ∀ x y : V, s(x, y) ∈ c.edges ↔
      ∃ i : Fin (Fintype.card V), s(x, y) = s(e i, e (i + 1)) := by
    intro x y
    rw [Walk.mk_mem_edges_iff_exists]
    constructor
    · rintro ⟨i, hi, hs⟩
      have hiV : i < Fintype.card V := hcard ▸ hi
      refine ⟨⟨i, hiV⟩, ?_⟩
      rw [← hs, hgetVert_eq i hiV]
      by_cases hlast : i + 1 = Fintype.card V
      · have hi1 := hfin_last ⟨i, hiV⟩ hlast
        rw [hlast, hi1, hlast_eq]
      · have hi_lt : i + 1 < Fintype.card V := by omega
        have hi1 := hfin_lt ⟨i, hiV⟩ hi_lt
        rw [hi1, hgetVert_eq (i + 1) hi_lt]
    · rintro ⟨i, hs⟩
      refine ⟨i.val, by rw [hcard]; exact i.isLt, ?_⟩
      rw [hs, hgetVert_eq i.val i.isLt]
      by_cases hlast : i.val + 1 = Fintype.card V
      · have hi1 := hfin_last i hlast
        rw [hlast, hi1, hlast_eq]
      · have hi_lt : i.val + 1 < Fintype.card V := by omega
        have hi1 := hfin_lt i hi_lt
        rw [hi1, hgetVert_eq (i.val + 1) hi_lt]
  exact ⟨hn3, e, hadj, hedges⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H2.lean#L998-L1036 (via LTS Wiki)
lemma walkOfChain_exists {V : Type*} (G : SimpleGraph V) (l : List V) (hl : l ≠ [])
    (hadj : ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj l[i] l[i + 1]) :
    ∃ p : G.Walk (l.head hl) (l.getLast hl),
      p.support = l ∧ p.length + 1 = l.length ∧
      ∀ e, e ∈ p.edges ↔ ∃ i : ℕ, ∃ (hi : i + 1 < l.length), e = s(l[i], l[i + 1]) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨Walk.nil, by simp, by simp, ?_⟩
      intro e
      simp
    | cons b t' =>
      have ht_ne : b :: t' ≠ [] := List.cons_ne_nil _ _
      have hadj_t : ∀ i : ℕ, (hi : i + 1 < (b :: t').length) →
          G.Adj (b :: t')[i] (b :: t')[i + 1] := by
        intro i hi
        have h1 := hadj (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
        simpa only [List.getElem_cons_succ] using h1
      obtain ⟨q, hq_sup, hq_len, hq_edges⟩ := ih ht_ne hadj_t
      have hab : G.Adj a ((b :: t').head ht_ne) := hadj 0 (by simp)
      refine ⟨(Walk.cons hab q).copy (List.head_cons (a := a) (l := b :: t') (h := hl)).symm
          (List.getLast_cons ht_ne).symm, ?_, ?_, ?_⟩
      · simp only [Walk.support_copy, Walk.support_cons, hq_sup]
      · rw [Walk.length_copy, Walk.length_cons, hq_len]
        rfl
      · intro e
        simp only [Walk.edges_copy, Walk.edges_cons, List.mem_cons, hq_edges]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨0, by simp, rfl⟩
          · exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, by simp⟩
        · rintro ⟨i, hi, rfl⟩
          cases i with
          | zero => left; rfl
          | succ i' =>
            right
            exact ⟨i', by simp only [List.length_cons] at hi ⊢; omega, by simp⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H4.R1.H1.lean#L21-L24 (via LTS Wiki)
theorem sum_indicator {X : Type*} (S : Finset X) (P : X → Prop) [DecidablePred P] :
    (∑ x ∈ S, if P x then (1 : ℕ) else 0) = (S.filter P).card := by
  rw [← sum_filter]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H4.R1.H1.lean#L26-L64 (via LTS Wiki)
theorem card_mul_le_incident {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hG : G.IsRegularOfDegree (2*k))
    (T : Finset V) : T.card * k ≤ (T.biUnion fun v => G.incidenceFinset v).card := by
  classical
  let E := T.biUnion fun v => G.incidenceFinset v
  have hsub : E ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨v, _, hv⟩ := mem_biUnion.mp he
    exact G.incidenceFinset_subset v hv
  have hrow (v : V) (hv : v ∈ T) : E.filter (fun e : Sym2 V => v ∈ e) = G.incidenceFinset v := by
    ext e
    rw [G.incidenceFinset_eq_filter, mem_filter, mem_filter]
    exact ⟨fun h => ⟨hsub h.1, h.2⟩,
      fun h => ⟨mem_biUnion.mpr ⟨v, hv, by
        rw [G.incidenceFinset_eq_filter]
        exact mem_filter.mpr h⟩, h.2⟩⟩
  have hcounts : 2 * (T.card*k) ≤ 2 * E.card := by
    calc
      2 * (T.card*k) = ∑ _v ∈ T, 2*k := by simp; ring
      _ = ∑ v ∈ T, ∑ e ∈ E, if v ∈ (e : Sym2 V) then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro v hv
        calc
          2*k = (G.incidenceFinset v).card :=
            ((G.card_incidenceFinset_eq_degree v).trans (hG.degree_eq v)).symm
          _ = (E.filter (fun e : Sym2 V => v ∈ e)).card := congrArg card (hrow v hv).symm
          _ = _ := (sum_indicator E (fun e : Sym2 V => v ∈ e)).symm
      _ = ∑ e ∈ E, ∑ v ∈ T, if v ∈ (e : Sym2 V) then (1 : ℕ) else 0 := sum_comm
      _ ≤ ∑ _e ∈ E, 2 := by
        apply sum_le_sum
        intro e _
        calc
          _ = (T.filter (fun v : V => v ∈ e)).card := sum_indicator T (fun v : V => v ∈ e)
          _ ≤ e.toFinset.card := card_le_card fun _ hv =>
            Sym2.mem_toFinset.mpr (mem_filter.mp hv).2
          _ ≤ _ := by rw [Sym2.card_toFinset]; split <;> omega
      _ = 2 * E.card := by simp [mul_comm]
  change T.card * k ≤ E.card
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H4.R1.H1.lean#L66-L91 (via LTS Wiki)
theorem exists_incident_slot_assignment {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hG : G.IsRegularOfDegree (2*k)) :
    ∃ f : V × Fin k → Sym2 V, Function.Injective f ∧
      ∀ s, f s ∈ G.incidenceFinset s.1 := by
  classical
  apply (all_card_le_biUnion_card_iff_exists_injective
    (fun s : V × Fin k => G.incidenceFinset s.1)).mp
  intro U
  let T := U.image Prod.fst
  have hU : U ⊆ T ×ˢ (univ : Finset (Fin k)) := by
    intro s hs
    exact mem_product.mpr ⟨mem_image_of_mem _ hs, mem_univ _⟩
  have hE : (T.biUnion fun v => G.incidenceFinset v) =
      U.biUnion (fun s => G.incidenceFinset s.1) := by
    ext e
    simp only [T, mem_biUnion, mem_image]
    constructor
    · rintro ⟨_, ⟨slot, hslot, rfl⟩, he⟩
      exact ⟨slot, hslot, he⟩
    · rintro ⟨slot, hslot, he⟩
      exact ⟨slot.1, ⟨slot, hslot, rfl⟩, he⟩
  calc
    U.card ≤ (T ×ˢ (univ : Finset (Fin k))).card := card_le_card hU
    _ = T.card*k := by simp
    _ ≤ (T.biUnion fun v => G.incidenceFinset v).card := card_mul_le_incident G k hG T
    _ = _ := congrArg Finset.card hE

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H4.R1.H1.lean#L93-L175 (via LTS Wiki)
theorem exists_balanced_orientation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hG : G.IsRegularOfDegree (2*k)) :
    ∃ D : V → V → Prop, ∃ dD : DecidableRel D,
      letI := dD
      (∀ x y, D x y → G.Adj x y) ∧ (∀ x y, D x y → ¬ D y x) ∧
      (∀ x, (univ.filter (D x)).card = k) ∧
      (∀ y, (univ.filter (fun x => D x y)).card = k) := by
  classical
  obtain ⟨f, hinj, hf⟩ := exists_incident_slot_assignment G k hG
  let D (u v : V) : Prop := ∃ i : Fin k, f (u,i) = s(u,v)
  let decD : DecidableRel D := Classical.decRel _
  let _ : DecidableRel D := decD
  have hD (u v : V) (h : D u v) : G.Adj u v := by
    obtain ⟨i, hi⟩ := h
    exact G.mk'_mem_incidenceSet_left_iff.mp <|
      hi ▸ (G.mem_incidenceFinset _ _).mp (hf (u,i))
  have hAsym (u v : V) (hu : D u v) (hv : D v u) : False := by
    obtain ⟨i, hi⟩ := hu
    obtain ⟨j, hj⟩ := hv
    have hs : (u,i) = (v,j) := hinj (hi.trans (Sym2.eq_swap.trans hj.symm))
    exact (hD u v ⟨i,hi⟩).ne (congrArg Prod.fst hs)
  have hEdgeCard : G.edgeFinset.card = Fintype.card V*k := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hEq : (∑ v : V, G.degree v) = 2*(Fintype.card V*k) := by
      simp_rw [hG.degree_eq]
      simp [sum_const, mul_assoc, mul_left_comm, mul_comm]
    rw [hEq] at hsum
    omega
  have hfcover : univ.image f = G.edgeFinset := by
    apply eq_of_subset_of_card_le
    · intro e he
      obtain ⟨s, _, hs⟩ := mem_image.mp he
      exact hs ▸ G.incidenceFinset_subset s.1 (hf s)
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_prod,
        Fintype.card_fin, hEdgeCard]
  have hwhole (u v : V) (hadj : G.Adj u v) : D u v ∨ D v u := by
    have he : s(u,v) ∈ G.edgeFinset := by simpa using hadj
    rw [← hfcover] at he
    obtain ⟨⟨x,i⟩, _, hi⟩ := mem_image.mp he
    have hx : s(u,v) ∈ G.incidenceFinset x := hi ▸ hf (x,i)
    have hpair := (G.mk'_mem_incidenceSet_iff.mp ((G.mem_incidenceFinset _ _).mp hx)).2
    rcases hpair with rfl | rfl
    · exact Or.inl ⟨i, hi⟩
    · exact Or.inr ⟨i, hi.trans Sym2.eq_swap⟩
  have hOut (u : V) : (univ.filter (D u)).card = k := by
    have hstem (i : Fin k) : ∃ v : V, f (u,i) = s(u,v) := by
      apply Sym2.mem_iff_exists.mp
      have hi := hf (u,i)
      rw [G.incidenceFinset_eq_filter] at hi
      exact (mem_filter.mp hi).2
    let w (i : Fin k) : V := (hstem i).choose
    have hw (i : Fin k) : f (u,i) = s(u,w i) := (hstem i).choose_spec
    have hwinj : Function.Injective w := by
      intro i j h
      exact congrArg Prod.snd (hinj ((hw i).trans (h ▸ hw j).symm))
    have heq : univ.image w = univ.filter (D u) := by
      ext v
      simp only [mem_image, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, hw i⟩
      · rintro ⟨i, hi⟩
        have he : s(u,w i) = s(u,v) := (hw i).symm.trans hi
        have hm : w i ∈ s(u,v) := he ▸ Sym2.mem_mk_right _ _
        exact ⟨i, (Sym2.mem_iff.mp hm).resolve_left (hD u _ ⟨i,hw i⟩).ne.symm⟩
    rw [← heq, card_image_of_injective _ hwinj, card_univ, Fintype.card_fin]
  refine ⟨D, decD, hD, hAsym, hOut, ?_⟩
  intro u
  let A := univ.filter (D u)
  let B := univ.filter (fun v => D v u)
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hva hvb
    exact hAsym u v (mem_filter.mp hva).2 (mem_filter.mp hvb).2
  have hu : A ∪ B = G.neighborFinset u := by
    ext v
    simp only [A, B, mem_union, mem_filter, mem_univ, true_and, G.mem_neighborFinset]
    exact ⟨fun h => h.elim (hD u v) (fun hv => (hD v u hv).symm), hwhole u v⟩
  have hs : (A ∪ B).card = 2*k := by
    rw [hu, card_neighborFinset_eq_degree, hG.degree_eq]
  rw [card_union_of_disjoint hd, show A.card = k from hOut u] at hs
  change B.card = k
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H4.R1.H1.lean#L184-L217 (via LTS Wiki)
theorem exists_perm_of_biregular
    {V : Type*} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (k : ℕ) (hk : 0 < k)
    (hOut : ∀ x, (univ.filter (D x)).card = k)
    (hIn : ∀ y, (univ.filter (fun x => D x y)).card = k) :
    ∃ f : Equiv.Perm V, ∀ x, D x (f x) := by
  have hall (S : Finset V) : S.card ≤ (univ.filter (fun y => ∃ x ∈ S, D x y)).card := by
    let N := univ.filter (fun y => ∃ x ∈ S, D x y)
    have oneSum (T : Finset V) (p : V → Prop) [DecidablePred p] :
        (∑ y ∈ T, if p y then (1 : ℕ) else 0) = (T.filter p).card := by
      rw [← Finset.sum_filter]
      simp
    have row (x : V) (hx : x ∈ S) : N.filter (D x) = univ.filter (D x) := by
      ext y
      simp only [N, mem_filter, mem_univ, true_and]
      exact ⟨And.right, fun h => ⟨⟨x, hx, h⟩, h⟩⟩
    have col (y : V) : S.filter (fun x => D x y) ⊆ univ.filter (fun x => D x y) :=
      filter_subset_filter _ (subset_univ S)
    have hCounts : S.card * k ≤ N.card * k := calc
      S.card * k = ∑ _x ∈ S, k := by simp
      _ = ∑ x ∈ S, ∑ y ∈ N, if D x y then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro x hx
        rw [oneSum, row x hx, hOut]
      _ = ∑ y ∈ N, ∑ x ∈ S, if D x y then (1 : ℕ) else 0 := sum_comm
      _ ≤ ∑ _y ∈ N, k := by
        apply sum_le_sum
        intro y _
        rw [oneSum, ← hIn y]
        exact card_le_card (col y)
      _ = N.card * k := by simp
    exact Nat.le_of_mul_le_mul_right hCounts hk
  obtain ⟨f, hFi, hF⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective D).mp hall
  exact ⟨Equiv.ofBijective f ⟨hFi, Finite.injective_iff_surjective.mp hFi⟩, hF⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H3.R1.H1.R1.H1.lean#L205-L482 (via LTS Wiki)
set_option maxHeartbeats 2200000 in
lemma second_ordering (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : ∀ i : Fin n, G.Adj i (i + 1))
    (oddAway : ∀ z : Fin n, z ≠ 0 → z ≠ 1 → G.degree z % 2 = 1) :
    ∃ (p : Fin n → Fin n), Function.Injective p ∧
      p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
      (∀ i : ℕ, (hi : i + 1 < n) → G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) ∧
      G.Adj (p ⟨n - 1, by omega⟩) 0 ∧
      ∃ i : ℕ, ∃ (hi : i < n), p ⟨i, hi⟩ ≠ ⟨i, hi⟩ := by
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H2.lean#L963-L964 (via LTS Wiki)
  let rotIdx (n k j : ℕ) : ℕ :=
    if j ≤ k then j else n + k - j
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H2.lean#L966-L968 (via LTS Wiki)
  have rotIdx_lt {n k j : ℕ} (_hk : k + 2 < n) (hj : j < n) : rotIdx n k j < n := by
    unfold rotIdx
    split_ifs <;> omega
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H2.lean#L970-L973 (via LTS Wiki)
  have rotIdx_invol {n k j : ℕ} (_hk : k + 2 < n) (hj : j < n) :
      rotIdx n k (rotIdx n k j) = j := by
    unfold rotIdx
    split_ifs <;> omega
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H2.lean#L975-L981 (via LTS Wiki)
  have rotIdx_eq_iff {n k j₁ j₂ : ℕ} (hk : k + 2 < n) (h1 : j₁ < n) (h2 : j₂ < n) :
      rotIdx n k j₁ = rotIdx n k j₂ ↔ j₁ = j₂ := by
    constructor
    · intro h
      have := congrArg (rotIdx n k) h
      rwa [rotIdx_invol hk h1, rotIdx_invol hk h2] at this
    · rintro rfl; rfl
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H2.lean#L983-L984 (via LTS Wiki)
  let rotFin {n : ℕ} (P : Fin n → Fin n) (k : ℕ) (hk : k + 2 < n) : Fin n → Fin n :=
    fun j => P ⟨rotIdx n k j.val, rotIdx_lt hk j.isLt⟩
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H2.lean#L986-L989 (via LTS Wiki)
  have rotFin_invol {n : ℕ} (P : Fin n → Fin n) (k : ℕ) (hk : k + 2 < n) :
      rotFin (rotFin P k hk) k hk = P := by
    ext ⟨j, hj⟩
    simp only [rotFin, rotIdx_invol hk hj]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H2.lean#L991-L996 (via LTS Wiki)
  have rotFin_inj {n : ℕ} {P : Fin n → Fin n} (hP : Function.Injective P)
      {k : ℕ} (hk : k + 2 < n) : Function.Injective (rotFin P k hk) := by
    intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h
    have h1 := hP h
    simp only [Fin.mk.injEq, rotIdx_eq_iff hk hj₁ hj₂] at h1
    exact Fin.ext h1
  classical
  let IsGood (P : Fin n → Fin n) : Prop :=
    Function.Injective P ∧
    P ⟨0, by omega⟩ = 0 ∧
    P ⟨1, by omega⟩ = 1 ∧
    (∀ i : ℕ, (hi : i + 1 < n) → G.Adj (P ⟨i, by omega⟩) (P ⟨i + 1, hi⟩))
  let LVert := { P : Fin n → Fin n // IsGood P }
  let LAdj : LVert → LVert → Prop := fun P Q =>
    ∃ k : ℕ, ∃ hk : k + 2 < n, 1 ≤ k ∧
      G.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 ⟨k, by omega⟩) ∧
      Q.1 = rotFin P.1 k hk
  have hL_symm : ∀ P Q, LAdj P Q → LAdj Q P := by
    rintro ⟨P, hP⟩ ⟨Q, hQ⟩ ⟨k, hk, hk1, hadj, hQ_eq⟩
    dsimp only at hadj hQ_eq
    refine ⟨k, hk, hk1, ?_, ?_⟩
    · have hQ_n1 : Q ⟨n - 1, by omega⟩ = P ⟨k + 1, by omega⟩ := by
        rw [hQ_eq]
        dsimp only [rotFin]
        have hidx : (⟨rotIdx n k (n - 1), rotIdx_lt hk (by omega : n - 1 < n)⟩ : Fin n) =
            ⟨k + 1, by omega⟩ := by
          ext; simp only [rotIdx, show ¬ (n - 1 ≤ k) by omega, ↓reduceIte]; omega
        rw [hidx]
      have hQ_k : Q ⟨k, by omega⟩ = P ⟨k, by omega⟩ := by
        rw [hQ_eq]
        dsimp only [rotFin]
        have hidx : (⟨rotIdx n k k, rotIdx_lt hk (by omega : k < n)⟩ : Fin n) =
            ⟨k, by omega⟩ := by
          ext; simp only [rotIdx, le_refl, ↓reduceIte]
        rw [hidx]
      change G.Adj (Q ⟨n - 1, by omega⟩) (Q ⟨k, by omega⟩)
      rw [hQ_n1, hQ_k]
      exact (hP.2.2.2 k (by omega)).symm
    · exact (rotFin_invol P k hk).symm.trans (congrArg (fun f => rotFin f k hk) hQ_eq.symm)
  have hL_irrefl : ∀ P, ¬ LAdj P P := by
    rintro ⟨P, hP⟩ ⟨k, hk, _, _, hP_eq⟩
    dsimp only at hP_eq
    have hv := congrArg (fun f => f ⟨k + 1, by omega⟩) hP_eq
    have hidx : (⟨rotIdx n k (k + 1), rotIdx_lt hk (by omega : k + 1 < n)⟩ : Fin n) =
        ⟨n - 1, by omega⟩ := by
      ext; simp only [rotIdx, show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]; omega
    have hrot : rotFin P k hk ⟨k + 1, by omega⟩ = P ⟨n - 1, by omega⟩ := by
      dsimp only [rotFin]; rw [hidx]
    rw [hrot] at hv
    have hval := congrArg Fin.val (hP.1 hv)
    simp at hval
    omega
  let L : SimpleGraph LVert := ⟨LAdj, ⟨fun _ _ => hL_symm _ _⟩, ⟨hL_irrefl⟩⟩
  have hrot_good : ∀ (P : LVert) (k : ℕ) (hk : k + 2 < n), 1 ≤ k →
      G.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 ⟨k, by omega⟩) →
      IsGood (rotFin P.1 k hk) := by
    intro ⟨P, hP⟩ k hk hk1 hadj
    dsimp only at hadj
    refine ⟨rotFin_inj hP.1 hk, ?_, ?_, ?_⟩
    · dsimp only [rotFin]
      have hidx : (⟨rotIdx n k 0, rotIdx_lt hk (by omega : 0 < n)⟩ : Fin n) = ⟨0, by omega⟩ := by
        ext; simp [rotIdx]
      rw [hidx]; exact hP.2.1
    · dsimp only [rotFin]
      have hidx : (⟨rotIdx n k 1, rotIdx_lt hk (by omega : 1 < n)⟩ : Fin n) = ⟨1, by omega⟩ := by
        ext; simp [rotIdx, hk1]
      rw [hidx]; exact hP.2.2.1
    · intro i hi
      dsimp only [rotFin]
      by_cases hik : i + 1 ≤ k
      · have hidx1 : (⟨rotIdx n k i, rotIdx_lt hk (by omega : i < n)⟩ : Fin n) = ⟨i, by omega⟩ := by
          ext; simp [rotIdx, show i ≤ k by omega]
        have hidx2 : (⟨rotIdx n k (i + 1), rotIdx_lt hk hi⟩ : Fin n) = ⟨i + 1, hi⟩ := by
          ext; simp [rotIdx, hik]
        rw [hidx1, hidx2]
        exact hP.2.2.2 i hi
      · by_cases hik0 : i ≤ k
        · have hik_eq : i = k := by omega
          subst i
          have hidx1 : (⟨rotIdx n k k, rotIdx_lt hk (by omega : k < n)⟩ : Fin n) = ⟨k, by omega⟩ := by
            ext; simp [rotIdx]
          have hidx2 : (⟨rotIdx n k (k + 1), rotIdx_lt hk hi⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
            ext; simp only [rotIdx, show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]; omega
          rw [hidx1, hidx2]
          exact hadj.symm
        · have hidx1 : (⟨rotIdx n k i, rotIdx_lt hk (by omega : i < n)⟩ : Fin n) =
              ⟨n + k - i, by omega⟩ := by
            ext; simp [rotIdx, hik0]
          have hidx2 : (⟨rotIdx n k (i + 1), rotIdx_lt hk hi⟩ : Fin n) =
              ⟨n + k - (i + 1), by omega⟩ := by
            ext; simp [rotIdx, hik]
          rw [hidx1, hidx2]
          have hm_lt : n + k - (i + 1) + 1 < n := by omega
          have hchain := (hP.2.2.2 (n + k - (i + 1)) hm_lt).symm
          convert hchain using 2
          ext
          dsimp
          omega
  have hP0_good : IsGood (fun i : Fin n => i) := by
    refine ⟨Function.injective_id, rfl, by ext; simp [Nat.mod_eq_of_lt (by omega : 1 < n)], ?_⟩
    intro i hi
    have hnext : (⟨i, by omega⟩ : Fin n) + 1 = ⟨i + 1, hi⟩ := by
      ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hi]
    exact hnext ▸ hc ⟨i, by omega⟩
  let P0 : LVert := ⟨fun i : Fin n => i, hP0_good⟩
  have hdeg_eq : ∀ P : LVert, L.degree P =
      (Finset.univ.filter fun k : Fin n =>
        1 ≤ k.val ∧ k.val < n - 2 ∧ G.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 k)).card := by
    intro P
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    have hmap :
        (Finset.univ.filter fun k : Fin n =>
          1 ≤ k.val ∧ k.val < n - 2 ∧ G.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 k)).card =
        (L.neighborSet P).toFinset.card := by
      have inj_lt : ∀ (a b : Fin n), 1 ≤ a.val → ∀ (hlt : a.val < b.val) (hb2 : b.val + 2 < n),
          rotFin P.1 a.val (lt_trans (Nat.add_lt_add_right hlt 2) hb2) ≠
            rotFin P.1 b.val hb2 := by
        intro a b _ hlt hb2 heq
        have ha2 : a.val + 2 < n := lt_trans (Nat.add_lt_add_right hlt 2) hb2
        have hv := congrArg (fun f => f ⟨a.val + 1, by omega⟩) heq
        have hidx1 : (⟨rotIdx n a.val (a.val + 1), rotIdx_lt ha2
            (by omega : a.val + 1 < n)⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
          ext; simp only [rotIdx, show ¬ (a.val + 1 ≤ a.val) by omega, ↓reduceIte]; omega
        have hidx2 : (⟨rotIdx n b.val (a.val + 1), rotIdx_lt hb2
            (by omega : a.val + 1 < n)⟩ : Fin n) = ⟨a.val + 1, by omega⟩ := by
          ext; simp only [rotIdx, show a.val + 1 ≤ b.val by omega, ↓reduceIte]
        have h1 : rotFin P.1 a.val ha2 ⟨a.val + 1, by omega⟩ = P.1 ⟨n - 1, by omega⟩ := by
          dsimp only [rotFin]; rw [hidx1]
        have h2 : rotFin P.1 b.val hb2 ⟨a.val + 1, by omega⟩ = P.1 ⟨a.val + 1, by omega⟩ := by
          dsimp only [rotFin]; rw [hidx2]
        rw [h1, h2] at hv
        have hval := congrArg Fin.val (P.2.1 hv)
        simp at hval; omega
      refine Finset.card_bij
        (fun k hk =>
          have hkm := (mem_filter.mp hk).2
          have hk2 : k.val + 2 < n := by omega
          ⟨rotFin P.1 k.val hk2, hrot_good P k.val hk2 hkm.1 hkm.2.2⟩)
        ?_ ?_ ?_
      · intro k hk
        have hkm := (mem_filter.mp hk).2
        rw [Set.mem_toFinset, mem_neighborSet]
        exact ⟨k.val, by omega, hkm.1, hkm.2.2, rfl⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        have hk1_mem := (mem_filter.mp hk₁).2
        have hk2_mem := (mem_filter.mp hk₂).2
        have hfun : rotFin P.1 k₁.val (by omega) = rotFin P.1 k₂.val (by omega) :=
          congrArg Subtype.val heq
        rcases lt_trichotomy k₁.val k₂.val with hlt | heqv | hgt
        · exact absurd hfun (inj_lt k₁ k₂ hk1_mem.1 hlt (by omega))
        · exact Fin.ext heqv
        · exact absurd hfun.symm (inj_lt k₂ k₁ hk2_mem.1 hgt (by omega))
      · rintro ⟨Q, hQ⟩ hmem
        rw [Set.mem_toFinset, mem_neighborSet] at hmem
        rcases hmem with ⟨k, hk, hk1, hadj, hQ_eq⟩
        refine ⟨⟨k, by omega⟩, mem_filter.mpr ⟨mem_univ _, hk1, by simp; omega, hadj⟩, ?_⟩
        exact Subtype.ext hQ_eq.symm
    exact hmap.symm.trans (by simp)
  have hdeg_char : ∀ P : LVert,
      (Odd (L.degree P) ↔ G.Adj (P.1 ⟨n - 1, by omega⟩) 0) := by
    intro P
    rw [hdeg_eq P]
    set z := P.1 ⟨n - 1, by omega⟩
    have hzOdd : G.degree z % 2 = 1 := by
      apply oddAway
      · intro h
        have heq := P.2.1 (h.trans P.2.2.1.symm)
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega
      · intro h
        have heq := P.2.1 (h.trans P.2.2.2.1.symm)
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega
    have hP_bij : Function.Bijective P.1 := (Fintype.bijective_iff_injective_and_card _).mpr ⟨P.2.1, rfl⟩
    let S_idx : Finset (Fin n) := (Finset.univ.filter fun i : Fin n => G.Adj z (P.1 i))
    have hS_card : S_idx.card = G.degree z := by
      have : S_idx.card = (G.neighborFinset z).card := by
        refine Finset.card_bij (fun i _ => P.1 i) ?_ ?_ ?_
        · intro i hi; rw [mem_neighborFinset]; exact (mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact P.2.1 h
        · intro w hw
          rw [mem_neighborFinset] at hw
          obtain ⟨i, rfl⟩ := hP_bij.2 w
          exact ⟨i, mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩
      exact this
    let nm2 : Fin n := ⟨n - 2, by omega⟩
    have hnm2_mem : nm2 ∈ S_idx := by
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hnm1_eq : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
        ext; simp; omega
      have hadj_nm2 := (P.2.2.2.2 (n - 2) (by omega)).symm
      rwa [hnm1_eq] at hadj_nm2
    have hS_sub : ∀ i ∈ S_idx, i = nm2 ∨ i = ⟨0, by omega⟩ ∨ (1 ≤ i.val ∧ i.val < n - 2) := by
      intro i hi
      by_cases h1 : i = nm2
      · left; exact h1
      · by_cases h0 : i = ⟨0, by omega⟩
        · right; left; exact h0
        · right; right
          have hne_last : i ≠ ⟨n - 1, by omega⟩ := by
            intro heq
            exact G.loopless.irrefl z (by simpa [z, heq] using (mem_filter.mp hi).2)
          have hiv0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
          have hiv2 : i.val ≠ n - 2 := fun h => h1 (Fin.ext h)
          have hiv1 : i.val ≠ n - 1 := fun h => hne_last (Fin.ext h)
          omega
    let K_idx : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
      1 ≤ i.val ∧ i.val < n - 2 ∧ G.Adj z (P.1 i)
    change Odd K_idx.card ↔ G.Adj z 0
    have hS_part : (S_idx.erase nm2).card = G.degree z - 1 := by
      rw [Finset.card_erase_of_mem hnm2_mem, hS_card]
    by_cases hadj0 : G.Adj z 0
    · have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ S_idx.erase nm2 := by
        rw [mem_erase, mem_filter]
        refine ⟨?_, mem_univ _, by rw [P.2.2.1]; exact hadj0⟩
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only [nm2] at hval
        omega
      have hK_eq_erase : K_idx = (S_idx.erase nm2).erase ⟨0, by omega⟩ := by
        ext i
        simp only [K_idx, S_idx, mem_filter, mem_erase, mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2, hiH⟩
          refine ⟨fun h => by have hv : i.val = 0 := congrArg Fin.val h; omega,
            fun h => by have hv : i.val = n - 2 := congrArg Fin.val h; omega, hiH⟩
        · rintro ⟨h0, h2, hiH⟩
          have hiS : i ∈ S_idx := mem_filter.mpr ⟨mem_univ _, hiH⟩
          rcases hS_sub i hiS with rfl | rfl | hk
          · exact absurd rfl h2
          · exact absurd rfl h0
          · exact ⟨hk.1, hk.2, hiH⟩
      rw [hK_eq_erase, Finset.card_erase_of_mem h0_mem, hS_part]
      have hpos := Finset.card_pos.mpr ⟨_, h0_mem⟩
      rw [hS_part] at hpos
      simp only [hadj0, iff_true, Nat.odd_iff]
      omega
    · have hK_eq_erase : K_idx = S_idx.erase nm2 := by
        ext i
        simp only [K_idx, S_idx, mem_filter, mem_erase, mem_univ, true_and]
        constructor
        · rintro ⟨_, h2, hiH⟩
          exact ⟨fun h => by have hv : i.val = n - 2 := congrArg Fin.val h; omega, hiH⟩
        · rintro ⟨h2, hiH⟩
          have hiS : i ∈ S_idx := mem_filter.mpr ⟨mem_univ _, hiH⟩
          rcases hS_sub i hiS with rfl | rfl | hk
          · exact absurd rfl h2
          · exfalso
            apply hadj0
            rwa [P.2.2.1] at hiH
          · exact ⟨hk.1, hk.2, hiH⟩
      rw [hK_eq_erase, hS_part]
      simp only [hadj0, iff_false, Nat.odd_iff]
      omega
  have hP0_odd : Odd (L.degree P0) := by
    rw [hdeg_char P0]
    change G.Adj ⟨n - 1, by omega⟩ 0
    have wrap : (⟨n - 1, by omega⟩ : Fin n) + 1 = 0 := by
      ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
    exact wrap ▸ hc ⟨n - 1, by omega⟩
  obtain ⟨P1, hP1_ne, hP1_odd⟩ := L.exists_ne_odd_degree_of_exists_odd_degree P0 hP0_odd
  have hP1_closes : G.Adj (P1.1 ⟨n - 1, by omega⟩) 0 := (hdeg_char P1).mp hP1_odd
  have hP1_ne_fun : P1.1 ≠ fun i : Fin n => i := by
    intro heq
    exact hP1_ne (Subtype.ext heq)
  have hdiff : ∃ i : Fin n, P1.1 i ≠ i := by
    by_contra h
    push Not at h
    exact hP1_ne_fun (funext h)
  rcases hdiff with ⟨i_diff, hi_diff⟩
  exact ⟨P1.1, P1.2.1, P1.2.2.1, P1.2.2.2.1, P1.2.2.2.2, hP1_closes,
    i_diff.val, i_diff.isLt, hi_diff⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H2.lean#L1038-L1545 (via LTS Wiki)
/- Boundary version of the rotation argument. Marked neighbors may occur across the first edge.
A good path fixes every index below cut, and every rotation pivot is at least cut. The last
vertex lies outside this prefix, so only the exposed boundary needs an extra neighbor. -/
set_option maxHeartbeats 2200000 in
lemma gap_on_fin (n : ℕ) [NeZero n] (hn4 : 4 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc : ∀ i : Fin n, G.Adj i (i + 1))
    (I : Finset (Fin n)) (h0I : (0 : Fin n) ∈ I)
    (hI_ind : ∀ x ∈ I, x + 1 ∈ I → x = 0)
    (cut : ℕ) (hcut : cut < n)
    (hskip : ∀ i : Fin n, 0 < i.val → i.val < cut → i ∉ I)
    (hI_dom : ∀ u : Fin n, u ∉ I → cut ≤ u.val → (u - 1 ∈ I ∨ u + 1 ∈ I) → ∃ w ∈ I, G.Adj u w ∧ w ≠ u + 1 ∧ u ≠ w + 1) :
    ∃ (p : Fin n → Fin n), Function.Injective p ∧
      p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
      (∀ i : ℕ, (hi : i + 1 < n) → G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)) ∧
      G.Adj (p ⟨n - 1, by omega⟩) 0 ∧
      ∃ i : ℕ, ∃ (hi : i < n), p ⟨i, hi⟩ ≠ ⟨i, hi⟩ := by
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H2.lean#L963-L964 (via LTS Wiki)
  let rotIdx (n k j : ℕ) : ℕ :=
    if j ≤ k then j else n + k - j
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H2.lean#L966-L968 (via LTS Wiki)
  have rotIdx_lt {n k j : ℕ} (_hk : k + 2 < n) (hj : j < n) : rotIdx n k j < n := by
    unfold rotIdx
    split_ifs <;> omega
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H2.lean#L970-L973 (via LTS Wiki)
  have rotIdx_invol {n k j : ℕ} (_hk : k + 2 < n) (hj : j < n) :
      rotIdx n k (rotIdx n k j) = j := by
    unfold rotIdx
    split_ifs <;> omega
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H2.lean#L975-L981 (via LTS Wiki)
  have rotIdx_eq_iff {n k j₁ j₂ : ℕ} (hk : k + 2 < n) (h1 : j₁ < n) (h2 : j₂ < n) :
      rotIdx n k j₁ = rotIdx n k j₂ ↔ j₁ = j₂ := by
    constructor
    · intro h
      have := congrArg (rotIdx n k) h
      rwa [rotIdx_invol hk h1, rotIdx_invol hk h2] at this
    · rintro rfl; rfl
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H2.lean#L983-L984 (via LTS Wiki)
  let rotFin {n : ℕ} (P : Fin n → Fin n) (k : ℕ) (hk : k + 2 < n) : Fin n → Fin n :=
    fun j => P ⟨rotIdx n k j.val, rotIdx_lt hk j.isLt⟩
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H2.lean#L986-L989 (via LTS Wiki)
  have rotFin_invol {n : ℕ} (P : Fin n → Fin n) (k : ℕ) (hk : k + 2 < n) :
      rotFin (rotFin P k hk) k hk = P := by
    ext ⟨j, hj⟩
    simp only [rotFin, rotIdx_invol hk hj]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H2.lean#L991-L996 (via LTS Wiki)
  have rotFin_inj {n : ℕ} {P : Fin n → Fin n} (hP : Function.Injective P)
      {k : ℕ} (hk : k + 2 < n) : Function.Injective (rotFin P k hk) := by
    intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h
    have h1 := hP h
    simp only [Fin.mk.injEq, rotIdx_eq_iff hk hj₁ hj₂] at h1
    exact Fin.ext h1
  classical
  have h2ne0 : (2 : Fin n) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 2 < n)] at hv
  have hprev_ne_next : ∀ u : Fin n, u - 1 ≠ u + 1 := by
    intro u h
    apply h2ne0
    have h1 := congrArg (fun x => x - (u - 1)) h
    have h2 : u + 1 - (u - 1) = (2 : Fin n) := by
      have htwo : (2 : Fin n) = (1 : Fin n) + 1 := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : 2 < n)]
      rw [htwo]
      abel
    simpa [sub_self, h2] using h1.symm
  let B : Finset (Fin n) := Finset.univ.filter fun u => u ∉ I ∧ cut ≤ u.val ∧ (u - 1 ∈ I ∨ u + 1 ∈ I)
  have hg_exists : ∀ u : Fin n, u ∈ B → ∃ w ∈ I, G.Adj u w ∧ w ≠ u + 1 ∧ u ≠ w + 1 := by
    intro u hu
    rw [mem_filter] at hu
    exact hI_dom u hu.2.1 hu.2.2.1 hu.2.2.2
  let g : Fin n → Fin n := fun u =>
    if hu : u ∈ B then Classical.choose (hg_exists u hu) else 0
  have hg_spec : ∀ u ∈ B, g u ∈ I ∧ G.Adj u (g u) ∧ g u ≠ u + 1 ∧ u ≠ g u + 1 := by
    intro u hu
    simp only [g, dif_pos hu]
    exact Classical.choose_spec (hg_exists u hu)
  let CAdj : Fin n → Fin n → Prop := fun u w => w = u + 1 ∨ u = w + 1
  let HAdj : Fin n → Fin n → Prop := fun u w =>
    CAdj u w ∨ (u ∈ B ∧ w = g u) ∨ (w ∈ B ∧ u = g w)
  have hH_symm : ∀ u w, HAdj u w → HAdj w u := by
    rintro u w (h | h | h)
    · exact Or.inl (Or.symm h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hH_irrefl : ∀ u, ¬ HAdj u u := by
    rintro u (⟨h | h⟩ | ⟨hu, hgu⟩ | ⟨hu, hgu⟩)
    · have : (1 : Fin n) = 0 := by
        have := congrArg (· - u) h
        simpa using this.symm
      have hv := congrArg Fin.val this
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
    · have : (1 : Fin n) = 0 := by
        have := congrArg (· - u) h
        simpa using this
      have hv := congrArg Fin.val this
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
    · have huB := (mem_filter.mp hu).2.1
      have hgI := (hg_spec u hu).1
      exact huB (hgu ▸ hgI)
    · have huB := (mem_filter.mp hu).2.1
      have hgI := (hg_spec u hu).1
      exact huB (hgu ▸ hgI)
  let H : SimpleGraph (Fin n) := ⟨HAdj, ⟨fun _ _ => hH_symm _ _⟩, ⟨hH_irrefl⟩⟩
  have hH_le_G : H ≤ G := by
    rintro u w (⟨rfl | rfl⟩ | ⟨hu, rfl⟩ | ⟨hw, rfl⟩)
    · exact hc u
    · exact (hc w).symm
    · exact (hg_spec u hu).2.1
    · exact (hg_spec w hw).2.1.symm
  have hH_ind : ∀ u w : Fin n, u ≠ 0 → w ≠ 0 → H.Adj u w → u ∉ I ∨ w ∉ I := by
    intro u w hu0 hw0 hadj
    by_contra h
    push Not at h
    rcases hadj with (⟨rfl | rfl⟩ | ⟨hu, _⟩ | ⟨hw, _⟩)
    · exact hu0 (hI_ind u h.1 h.2)
    · exact hw0 (hI_ind w h.2 h.1)
    · exact (mem_filter.mp hu).2.1 h.1
    · exact (mem_filter.mp hw).2.1 h.2
  have hH_nbr_B : ∀ u ∈ B, ∀ w : Fin n, H.Adj u w ↔ w = u - 1 ∨ w = u + 1 ∨ w = g u := by
    intro u hu w
    constructor
    · rintro (⟨rfl | rfl⟩ | ⟨_, rfl⟩ | ⟨hw, hgw⟩)
      · right; left; rfl
      · left; abel
      · right; right; rfl
      · exfalso
        exact (mem_filter.mp hu).2.1 (hgw ▸ (hg_spec w hw).1)
    · rintro (rfl | rfl | rfl)
      · left; right; abel
      · left; left; rfl
      · right; left; exact ⟨hu, rfl⟩
  have hH_nbr_nonB : ∀ u : Fin n, u ∉ I → u ∉ B → ∀ w : Fin n,
      H.Adj u w ↔ w = u - 1 ∨ w = u + 1 := by
    intro u huI huB w
    constructor
    · rintro (⟨rfl | rfl⟩ | ⟨hu, _⟩ | ⟨hw, hgw⟩)
      · right; rfl
      · left; abel
      · exact absurd hu huB
      · exact absurd (hgw ▸ (hg_spec w hw).1) huI
    · rintro (rfl | rfl)
      · left; right; abel
      · left; left; rfl
  let IsGood (P : Fin n → Fin n) : Prop :=
    Function.Injective P ∧
    P ⟨0, by omega⟩ = 0 ∧
    P ⟨1, by omega⟩ = 1 ∧
    (∀ i : ℕ, (hi : i + 1 < n) → H.Adj (P ⟨i, by omega⟩) (P ⟨i + 1, hi⟩)) ∧
    (∀ u : Fin n, u ∉ I → u + 1 ∉ I →
      ∃ i : ℕ, ∃ (hi : i + 1 < n),
        ((P ⟨i, by omega⟩ = u ∧ P ⟨i + 1, hi⟩ = u + 1) ∨
          (P ⟨i, by omega⟩ = u + 1 ∧ P ⟨i + 1, hi⟩ = u))) ∧
    P ⟨n - 1, by omega⟩ ∉ I ∧
    ∀ i : Fin n, i.val < cut → P i = i
  let LVert := { P : Fin n → Fin n // IsGood P }
  have hgood_end_B : ∀ P : LVert, P.1 ⟨n - 1, by omega⟩ ∈ B := by
    intro ⟨P, hP⟩
    set z := P ⟨n - 1, by omega⟩
    have hzI : z ∉ I := hP.2.2.2.2.2.1
    have hzcut : cut ≤ z.val := by
      by_contra! h
      have he := hP.2.2.2.2.2.2 z h
      have hi : z = ⟨n - 1, by omega⟩ := hP.1 he
      rw [hi] at h
      simp only at h
      omega
    by_contra hzB
    have hzm1 : z - 1 ∉ I := fun h => hzB (mem_filter.mpr ⟨mem_univ _, hzI, hzcut, Or.inl h⟩)
    have hzp1 : z + 1 ∉ I := fun h => hzB (mem_filter.mpr ⟨mem_univ _, hzI, hzcut, Or.inr h⟩)
    have hp1 := hP.2.2.2.2.1 z hzI hzp1
    have hzm1p1 : (z - 1) + 1 = z := by abel
    have hm1 := hP.2.2.2.2.1 (z - 1) hzm1 (by rwa [hzm1p1])
    rw [hzm1p1] at hm1
    have extract_prev : ∀ w : Fin n,
        (∃ i : ℕ, ∃ (hi : i + 1 < n),
          ((P ⟨i, by omega⟩ = z ∧ P ⟨i + 1, hi⟩ = w) ∨
            (P ⟨i, by omega⟩ = w ∧ P ⟨i + 1, hi⟩ = z))) →
        w = P ⟨n - 2, by omega⟩ := by
      intro w ⟨i, hi, hpair⟩
      rcases hpair with ⟨hi_z, _⟩ | ⟨hi_w, hi1_z⟩
      · have heq := hP.1 hi_z
        have hval := congrArg Fin.val heq
        simp at hval
        omega
      · have heq := hP.1 hi1_z
        have hval := congrArg Fin.val heq
        simp at hval
        have hi2 : i = n - 2 := by omega
        subst hi2
        exact hi_w.symm
    have hm1' : ∃ i : ℕ, ∃ (hi : i + 1 < n),
        (P ⟨i, by omega⟩ = z ∧ P ⟨i + 1, hi⟩ = z - 1) ∨
          (P ⟨i, by omega⟩ = z - 1 ∧ P ⟨i + 1, hi⟩ = z) :=
      let ⟨i, hi, hp⟩ := hm1; ⟨i, hi, hp.symm⟩
    exact hprev_ne_next z ((extract_prev (z - 1) hm1').trans (extract_prev (z + 1) hp1).symm)
  have hgood_nbr_I : ∀ P : LVert, ∀ w : Fin n,
      H.Adj (P.1 ⟨n - 1, by omega⟩) w → w ≠ P.1 ⟨n - 2, by omega⟩ → w ∈ I := by
    intro ⟨P, hP⟩ w hw hne
    set z := P ⟨n - 1, by omega⟩
    have hzB : z ∈ B := hgood_end_B ⟨P, hP⟩
    have hzI : z ∉ I := hP.2.2.2.2.2.1
    rw [hH_nbr_B z hzB] at hw
    rcases hw with rfl | rfl | rfl
    · by_contra hzmI
      have hzm1p1 : (z - 1) + 1 = z := by abel
      obtain ⟨i, hi, hpair⟩ := hP.2.2.2.2.1 (z - 1) hzmI (by rwa [hzm1p1])
      rw [hzm1p1] at hpair
      apply hne
      rcases hpair with ⟨hi_w, hi1_z⟩ | ⟨hi_z, _⟩
      · have hval := congrArg Fin.val (hP.1 hi1_z)
        simp at hval
        have : i = n - 2 := by omega
        subst this; exact hi_w.symm
      · have hval := congrArg Fin.val (hP.1 hi_z)
        simp at hval; omega
    · by_contra hzpI
      obtain ⟨i, hi, hpair⟩ := hP.2.2.2.2.1 z hzI hzpI
      apply hne
      rcases hpair with ⟨hi_z, hi1_w⟩ | ⟨hi_w, hi1_z⟩
      · have hval := congrArg Fin.val (hP.1 hi_z)
        simp at hval; omega
      · have hval := congrArg Fin.val (hP.1 hi1_z)
        simp at hval
        have : i = n - 2 := by omega
        subst this; exact hi_w.symm
    · exact (hg_spec z hzB).1
  let LAdj : LVert → LVert → Prop := fun P Q =>
    ∃ k : ℕ, ∃ hk : k + 2 < n, 1 ≤ k ∧
      H.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 ⟨k, by omega⟩) ∧
      Q.1 = rotFin P.1 k hk
  have hL_symm : ∀ P Q, LAdj P Q → LAdj Q P := by
    rintro ⟨P, hP⟩ ⟨Q, hQ⟩ ⟨k, hk, hk1, hadj, hQ_eq⟩
    dsimp only at hadj hQ_eq
    refine ⟨k, hk, hk1, ?_, ?_⟩
    · have hQ_n1 : Q ⟨n - 1, by omega⟩ = P ⟨k + 1, by omega⟩ := by
        rw [hQ_eq]
        dsimp only [rotFin]
        have hidx : (⟨rotIdx n k (n - 1), rotIdx_lt hk (by omega : n - 1 < n)⟩ : Fin n) =
            ⟨k + 1, by omega⟩ := by
          ext; simp only [rotIdx, show ¬ (n - 1 ≤ k) by omega, ↓reduceIte]; omega
        rw [hidx]
      have hQ_k : Q ⟨k, by omega⟩ = P ⟨k, by omega⟩ := by
        rw [hQ_eq]
        dsimp only [rotFin]
        have hidx : (⟨rotIdx n k k, rotIdx_lt hk (by omega : k < n)⟩ : Fin n) =
            ⟨k, by omega⟩ := by
          ext; simp only [rotIdx, le_refl, ↓reduceIte]
        rw [hidx]
      change H.Adj (Q ⟨n - 1, by omega⟩) (Q ⟨k, by omega⟩)
      rw [hQ_n1, hQ_k]
      exact (hP.2.2.2.1 k (by omega)).symm
    · exact (rotFin_invol P k hk).symm.trans (congrArg (fun f => rotFin f k hk) hQ_eq.symm)
  have hL_irrefl : ∀ P, ¬ LAdj P P := by
    rintro ⟨P, hP⟩ ⟨k, hk, _, _, hP_eq⟩
    dsimp only at hP_eq
    have hv := congrArg (fun f => f ⟨k + 1, by omega⟩) hP_eq
    have hidx : (⟨rotIdx n k (k + 1), rotIdx_lt hk (by omega : k + 1 < n)⟩ : Fin n) =
        ⟨n - 1, by omega⟩ := by
      ext; simp only [rotIdx, show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]; omega
    have hrot : rotFin P k hk ⟨k + 1, by omega⟩ = P ⟨n - 1, by omega⟩ := by
      dsimp only [rotFin]; rw [hidx]
    rw [hrot] at hv
    have hval := congrArg Fin.val (hP.1 hv)
    simp at hval
    omega
  let L : SimpleGraph LVert := ⟨LAdj, ⟨fun _ _ => hL_symm _ _⟩, ⟨hL_irrefl⟩⟩
  have hrot_good : ∀ (P : LVert) (k : ℕ) (hk : k + 2 < n), 1 ≤ k →
      H.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 ⟨k, by omega⟩) →
      IsGood (rotFin P.1 k hk) := by
    intro ⟨P, hP⟩ k hk hk1 hadj
    dsimp only at hadj
    have hPkI : P ⟨k, by omega⟩ ∈ I := by
      apply hgood_nbr_I ⟨P, hP⟩ _ hadj
      intro heq
      have hval := congrArg Fin.val (hP.1 heq)
      simp at hval
      omega
    have hPk1_notI : P ⟨k + 1, by omega⟩ ∉ I := by
      have hne (j : ℕ) (hj : j < n) (hp : 0 < j) : P ⟨j,hj⟩ ≠ 0 := by
        intro he
        have h := congrArg Fin.val (hP.1 (he.trans hP.2.1.symm))
        simp only at h
        omega
      rcases hH_ind _ _ (hne k (by omega) hk1) (hne (k+1) (by omega) (by omega))
        (hP.2.2.2.1 k (by omega)) with h | h
      · exact absurd hPkI h
      · exact h
    have hkc : cut ≤ k := by
      by_contra! h
      rw [hP.2.2.2.2.2.2 ⟨k,by omega⟩ h] at hPkI
      exact hskip ⟨k,by omega⟩ hk1 h hPkI
    refine ⟨rotFin_inj hP.1 hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [rotFin]
      have hidx : (⟨rotIdx n k 0, rotIdx_lt hk (by omega : 0 < n)⟩ : Fin n) = ⟨0, by omega⟩ := by
        ext; simp [rotIdx]
      rw [hidx]; exact hP.2.1
    · dsimp only [rotFin]
      have hidx : (⟨rotIdx n k 1, rotIdx_lt hk (by omega : 1 < n)⟩ : Fin n) = ⟨1, by omega⟩ := by
        ext; simp [rotIdx, hk1]
      rw [hidx]; exact hP.2.2.1
    · intro i hi
      dsimp only [rotFin]
      by_cases hik : i + 1 ≤ k
      · have hidx1 : (⟨rotIdx n k i, rotIdx_lt hk (by omega : i < n)⟩ : Fin n) = ⟨i, by omega⟩ := by
          ext; simp [rotIdx, show i ≤ k by omega]
        have hidx2 : (⟨rotIdx n k (i + 1), rotIdx_lt hk hi⟩ : Fin n) = ⟨i + 1, hi⟩ := by
          ext; simp [rotIdx, hik]
        rw [hidx1, hidx2]
        exact hP.2.2.2.1 i hi
      · by_cases hik0 : i ≤ k
        · have hik_eq : i = k := by omega
          subst i
          have hidx1 : (⟨rotIdx n k k, rotIdx_lt hk (by omega : k < n)⟩ : Fin n) = ⟨k, by omega⟩ := by
            ext; simp [rotIdx]
          have hidx2 : (⟨rotIdx n k (k + 1), rotIdx_lt hk hi⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
            ext; simp only [rotIdx, show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]; omega
          rw [hidx1, hidx2]
          exact hadj.symm
        · have hidx1 : (⟨rotIdx n k i, rotIdx_lt hk (by omega : i < n)⟩ : Fin n) =
              ⟨n + k - i, by omega⟩ := by
            ext; simp [rotIdx, hik0]
          have hidx2 : (⟨rotIdx n k (i + 1), rotIdx_lt hk hi⟩ : Fin n) =
              ⟨n + k - (i + 1), by omega⟩ := by
            ext; simp [rotIdx, hik]
          rw [hidx1, hidx2]
          have hm_lt : n + k - (i + 1) + 1 < n := by omega
          have hchain := (hP.2.2.2.1 (n + k - (i + 1)) hm_lt).symm
          convert hchain using 2
          ext
          dsimp
          omega
    · intro u huI hu1I
      obtain ⟨i, hi, hpair⟩ := hP.2.2.2.2.1 u huI hu1I
      have hineq : i ≠ k := by
        rintro rfl
        rcases hpair with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact huI (h1 ▸ hPkI)
        · exact hu1I (h2 ▸ hPkI)
      by_cases hik : i + 1 ≤ k
      · refine ⟨i, hi, ?_⟩
        dsimp only [rotFin]
        have hidx1 : (⟨rotIdx n k i, rotIdx_lt hk (by omega : i < n)⟩ : Fin n) = ⟨i, by omega⟩ := by
          ext; simp [rotIdx, show i ≤ k by omega]
        have hidx2 : (⟨rotIdx n k (i + 1), rotIdx_lt hk hi⟩ : Fin n) = ⟨i + 1, hi⟩ := by
          ext; simp [rotIdx, hik]
        rw [hidx1, hidx2]
        exact hpair
      · have ik_gt : k < i := by omega
        let j := n + k - 1 - i
        have hj_lt : j + 1 < n := by omega
        have hj_gt : ¬ (j ≤ k) := by omega
        have hj1_gt : ¬ (j + 1 ≤ k) := by omega
        refine ⟨j, hj_lt, ?_⟩
        have hidx1 : (⟨rotIdx n k j, rotIdx_lt hk (by omega : j < n)⟩ : Fin n) = ⟨i + 1, hi⟩ := by
          ext; simp only [rotIdx, hj_gt, ↓reduceIte, j]; omega
        have hidx2 : (⟨rotIdx n k (j + 1), rotIdx_lt hk hj_lt⟩ : Fin n) = ⟨i, by omega⟩ := by
          ext; simp only [rotIdx, hj1_gt, ↓reduceIte, j]; omega
        dsimp only [rotFin]
        rw [hidx1, hidx2]
        rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr ⟨hb, ha⟩
        · exact Or.inl ⟨hb, ha⟩
    · dsimp only [rotFin]
      have hidx : (⟨rotIdx n k (n - 1), rotIdx_lt hk (by omega : n - 1 < n)⟩ : Fin n) =
          ⟨k + 1, by omega⟩ := by
        ext; simp only [rotIdx, show ¬ (n - 1 ≤ k) by omega, ↓reduceIte]; omega
      rw [hidx]
      exact hPk1_notI
    · intro i hi
      have hh : (⟨rotIdx n k i.val,rotIdx_lt hk i.isLt⟩ : Fin n) = i := by
        ext
        simp [rotIdx, show i.val ≤ k by omega]
      dsimp only [rotFin]
      rw [hh]
      exact hP.2.2.2.2.2.2 i hi
  have hP0_good : IsGood (fun i : Fin n => i) := by
    refine ⟨Function.injective_id, rfl, by ext; simp [Nat.mod_eq_of_lt (by omega : 1 < n)],
      fun i hi => ?_, fun u _ _ => ?_, ?_, fun _ _ => rfl⟩
    · left; left; ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hi]
    · by_cases hu : u.val + 1 < n
      · refine ⟨u.val, hu, Or.inl ⟨rfl, ?_⟩⟩
        ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hu]
      · exfalso
        have hu_lt := u.isLt
        have huv : u = ⟨n - 1, by omega⟩ := Fin.ext (by change u.val = n - 1; omega)
        have hu1 : u + 1 = 0 := by
          rw [huv]
          ext
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
          rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
        exact absurd h0I (hu1 ▸ ‹u + 1 ∉ I›)
    · intro hnm1
      have h0_eq : (0 : Fin n) = (⟨n - 1, by omega⟩ : Fin n) + 1 := by
        ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
      have hlast := hI_ind _ hnm1 (h0_eq ▸ h0I)
      have hv := congrArg Fin.val hlast
      simp only [Fin.val_zero] at hv
      omega
  let P0 : LVert := ⟨fun i : Fin n => i, hP0_good⟩
  have hdeg_eq : ∀ P : LVert, L.degree P =
      (Finset.univ.filter fun k : Fin n =>
        1 ≤ k.val ∧ k.val < n - 2 ∧ H.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 k)).card := by
    intro P
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    have hmap :
        (Finset.univ.filter fun k : Fin n =>
          1 ≤ k.val ∧ k.val < n - 2 ∧ H.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 k)).card =
        (L.neighborSet P).toFinset.card := by
      have inj_lt : ∀ (a b : Fin n), 1 ≤ a.val → ∀ (hlt : a.val < b.val) (hb2 : b.val + 2 < n),
          rotFin P.1 a.val (lt_trans (Nat.add_lt_add_right hlt 2) hb2) ≠
            rotFin P.1 b.val hb2 := by
        intro a b _ hlt hb2 heq
        have ha2 : a.val + 2 < n := lt_trans (Nat.add_lt_add_right hlt 2) hb2
        have hv := congrArg (fun f => f ⟨a.val + 1, by omega⟩) heq
        have hidx1 : (⟨rotIdx n a.val (a.val + 1), rotIdx_lt ha2
            (by omega : a.val + 1 < n)⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
          ext; simp only [rotIdx, show ¬ (a.val + 1 ≤ a.val) by omega, ↓reduceIte]; omega
        have hidx2 : (⟨rotIdx n b.val (a.val + 1), rotIdx_lt hb2
            (by omega : a.val + 1 < n)⟩ : Fin n) = ⟨a.val + 1, by omega⟩ := by
          ext; simp only [rotIdx, show a.val + 1 ≤ b.val by omega, ↓reduceIte]
        have h1 : rotFin P.1 a.val ha2 ⟨a.val + 1, by omega⟩ = P.1 ⟨n - 1, by omega⟩ := by
          dsimp only [rotFin]; rw [hidx1]
        have h2 : rotFin P.1 b.val hb2 ⟨a.val + 1, by omega⟩ = P.1 ⟨a.val + 1, by omega⟩ := by
          dsimp only [rotFin]; rw [hidx2]
        rw [h1, h2] at hv
        have hval := congrArg Fin.val (P.2.1 hv)
        simp at hval; omega
      refine Finset.card_bij
        (fun k hk =>
          have hkm := (mem_filter.mp hk).2
          have hk2 : k.val + 2 < n := by omega
          ⟨rotFin P.1 k.val hk2, hrot_good P k.val hk2 hkm.1 hkm.2.2⟩)
        ?_ ?_ ?_
      · intro k hk
        have hkm := (mem_filter.mp hk).2
        rw [Set.mem_toFinset, mem_neighborSet]
        exact ⟨k.val, by omega, hkm.1, hkm.2.2, rfl⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        have hk1_mem := (mem_filter.mp hk₁).2
        have hk2_mem := (mem_filter.mp hk₂).2
        have hfun : rotFin P.1 k₁.val (by omega) = rotFin P.1 k₂.val (by omega) :=
          congrArg Subtype.val heq
        rcases lt_trichotomy k₁.val k₂.val with hlt | heqv | hgt
        · exact absurd hfun (inj_lt k₁ k₂ hk1_mem.1 hlt (by omega))
        · exact Fin.ext heqv
        · exact absurd hfun.symm (inj_lt k₂ k₁ hk2_mem.1 hgt (by omega))
      · rintro ⟨Q, hQ⟩ hmem
        rw [Set.mem_toFinset, mem_neighborSet] at hmem
        rcases hmem with ⟨k, hk, hk1, hadj, hQ_eq⟩
        refine ⟨⟨k, by omega⟩, mem_filter.mpr ⟨mem_univ _, hk1, by simp; omega, hadj⟩, ?_⟩
        exact Subtype.ext hQ_eq.symm
    exact hmap.symm.trans (by simp)
  have hdeg_char : ∀ P : LVert,
      (Odd (L.degree P) ↔ H.Adj (P.1 ⟨n - 1, by omega⟩) 0) := by
    intro P
    rw [hdeg_eq P]
    set z := P.1 ⟨n - 1, by omega⟩
    have hzB : z ∈ B := hgood_end_B P
    have hz_nbrs : H.neighborFinset z = {z - 1, z + 1, g z} := by
      ext w
      rw [mem_neighborFinset, hH_nbr_B z hzB]
      simp
    have hcard_z : (H.neighborFinset z).card = 3 := by
      rw [hz_nbrs]
      have h12 : z - 1 ≠ z + 1 := hprev_ne_next z
      have h13 : z - 1 ≠ g z := by
        intro h
        have hg := (hg_spec z hzB).2.2.2
        apply hg
        calc
          z = z - 1 + 1 := by abel
          _ = g z + 1 := by rw [h]
      have h23 : z + 1 ≠ g z := (hg_spec z hzB).2.2.1.symm
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have hP_bij : Function.Bijective P.1 := (Fintype.bijective_iff_injective_and_card _).mpr ⟨P.2.1, rfl⟩
    let S_idx : Finset (Fin n) := (Finset.univ.filter fun i : Fin n => H.Adj z (P.1 i))
    have hS_card : S_idx.card = 3 := by
      have : S_idx.card = (H.neighborFinset z).card := by
        refine Finset.card_bij (fun i _ => P.1 i) ?_ ?_ ?_
        · intro i hi; rw [mem_neighborFinset]; exact (mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact P.2.1 h
        · intro w hw
          rw [mem_neighborFinset] at hw
          obtain ⟨i, rfl⟩ := hP_bij.2 w
          exact ⟨i, mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩
      rw [this, hcard_z]
    let nm2 : Fin n := ⟨n - 2, by omega⟩
    have hnm2_mem : nm2 ∈ S_idx := by
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hnm1_eq : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
        ext; simp; omega
      have hadj_nm2 := (P.2.2.2.2.1 (n - 2) (by omega)).symm
      rwa [hnm1_eq] at hadj_nm2
    have hS_sub : ∀ i ∈ S_idx, i = nm2 ∨ i = ⟨0, by omega⟩ ∨ (1 ≤ i.val ∧ i.val < n - 2) := by
      intro i hi
      by_cases h1 : i = nm2
      · left; exact h1
      · by_cases h0 : i = ⟨0, by omega⟩
        · right; left; exact h0
        · right; right
          have hne_last : i ≠ ⟨n - 1, by omega⟩ := by
            intro heq
            exact H.loopless.irrefl z (by simpa [z, heq] using (mem_filter.mp hi).2)
          have hiv0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
          have hiv2 : i.val ≠ n - 2 := fun h => h1 (Fin.ext h)
          have hiv1 : i.val ≠ n - 1 := fun h => hne_last (Fin.ext h)
          omega
    let K_idx : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
      1 ≤ i.val ∧ i.val < n - 2 ∧ H.Adj z (P.1 i)
    change Odd K_idx.card ↔ H.Adj z 0
    have hS_part : (S_idx.erase nm2).card = 2 := by
      rw [Finset.card_erase_of_mem hnm2_mem, hS_card]
    by_cases hadj0 : H.Adj z 0
    · have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ S_idx.erase nm2 := by
        rw [mem_erase, mem_filter]
        refine ⟨?_, mem_univ _, by rw [P.2.2.1]; exact hadj0⟩
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only [nm2] at hval
        omega
      have hK_eq_erase : K_idx = (S_idx.erase nm2).erase ⟨0, by omega⟩ := by
        ext i
        simp only [K_idx, S_idx, mem_filter, mem_erase, mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2, hiH⟩
          refine ⟨fun h => by have hv : i.val = 0 := congrArg Fin.val h; omega,
            fun h => by have hv : i.val = n - 2 := congrArg Fin.val h; omega, hiH⟩
        · rintro ⟨h0, h2, hiH⟩
          have hiS : i ∈ S_idx := mem_filter.mpr ⟨mem_univ _, hiH⟩
          rcases hS_sub i hiS with rfl | rfl | hk
          · exact absurd rfl h2
          · exact absurd rfl h0
          · exact ⟨hk.1, hk.2, hiH⟩
      rw [hK_eq_erase, Finset.card_erase_of_mem h0_mem, hS_part]
      simp [hadj0]
    · have hK_eq_erase : K_idx = S_idx.erase nm2 := by
        ext i
        simp only [K_idx, S_idx, mem_filter, mem_erase, mem_univ, true_and]
        constructor
        · rintro ⟨_, h2, hiH⟩
          exact ⟨fun h => by have hv : i.val = n - 2 := congrArg Fin.val h; omega, hiH⟩
        · rintro ⟨h2, hiH⟩
          have hiS : i ∈ S_idx := mem_filter.mpr ⟨mem_univ _, hiH⟩
          rcases hS_sub i hiS with rfl | rfl | hk
          · exact absurd rfl h2
          · exfalso
            apply hadj0
            rwa [P.2.2.1] at hiH
          · exact ⟨hk.1, hk.2, hiH⟩
      rw [hK_eq_erase, hS_part]
      simp [hadj0]
  have hP0_odd : Odd (L.degree P0) := by
    rw [hdeg_char P0]
    refine Or.inl (Or.inl ?_)
    ext
    dsimp [P0]
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
  obtain ⟨P1, hP1_ne, hP1_odd⟩ := L.exists_ne_odd_degree_of_exists_odd_degree P0 hP0_odd
  have hP1_closes : H.Adj (P1.1 ⟨n - 1, by omega⟩) 0 := (hdeg_char P1).mp hP1_odd
  have hP1_ne_fun : P1.1 ≠ fun i : Fin n => i := by
    intro heq
    exact hP1_ne (Subtype.ext heq)
  have hdiff : ∃ i : Fin n, P1.1 i ≠ i := by
    by_contra h
    push Not at h
    exact hP1_ne_fun (funext h)
  rcases hdiff with ⟨i_diff, hi_diff⟩
  refine ⟨P1.1, P1.2.1, P1.2.2.1, P1.2.2.2.1, ?_, ?_, i_diff.val, i_diff.isLt, hi_diff⟩
  · intro i hi
    exact hH_le_G (P1.2.2.2.2.1 i hi)
  · exact hH_le_G hP1_closes

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H3.R1.H1.R1.H1.lean#L484-L658 (via LTS Wiki)
/-- Turn a cyclic ordering that uses one edge outside the original tour into a second spanning
cycle, with distinct undirected edge set. -/
lemma lift_order {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {v : V} (c : G.Walk v v) (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (e : Fin n ≃ V) (p : Fin n → Fin n) (hp_inj : Function.Injective p)
    (hp_adj : ∀ i : Fin n, G.Adj (e (p i)) (e (p (i+1))))
    (hnew : ∃ i : Fin n, s(e (p i), e (p (i+1))) ∉ c.edges) :
    ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset := by
  have succ_idx (i : ℕ) (hi : i + 1 < n) :
      (⟨i, by omega⟩ : Fin n) + 1 = ⟨i+1,hi⟩ := by
    ext
    simp [Fin.val_add,Nat.mod_eq_of_lt (show 1 < n by omega),Nat.mod_eq_of_lt hi]
  have last_idx : (⟨n-1,by omega⟩ : Fin n) + 1 = ⟨0,by omega⟩ := by
    ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < n by omega)]
    rw [Nat.sub_add_cancel (by omega),Nat.mod_self]
  let l : List V := List.ofFn fun i : Fin n => e (p i)
  have hl_ne : l ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [l] at this
    omega
  have hl_len : l.length = n := by simp [l]
  have hl_nodup : l.Nodup := by
    rw [List.nodup_ofFn]
    exact e.injective.comp hp_inj
  have hl_adj : ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj l[i] l[i + 1] := by
    intro i hi
    rw [hl_len] at hi
    simp only [l, List.getElem_ofFn]
    simpa only [succ_idx i hi] using hp_adj ⟨i,by omega⟩
  obtain ⟨q, hq_sup, hq_len, hq_edges⟩ := walkOfChain_exists G l hl_ne hl_adj
  have hhead : l.head hl_ne = e (p ⟨0, by omega⟩) := by
    rw [List.head_eq_getElem_zero]
    simp only [l, List.getElem_ofFn]
  have hlast : l.getLast hl_ne = e (p ⟨n - 1, by omega⟩) := by
    rw [List.getLast_eq_getElem]
    simp only [l, hl_len, List.getElem_ofFn]
  have hadj_close : G.Adj (l.head hl_ne) (l.getLast hl_ne) := by
    rw [hhead, hlast]
    simpa only [last_idx] using (hp_adj ⟨n-1,by omega⟩).symm
  let c' : G.Walk (l.head hl_ne) (l.head hl_ne) := Walk.cons hadj_close q.reverse
  have hc'_edge_not : s(l.head hl_ne, l.getLast hl_ne) ∉ q.reverse.edges := by
    rw [Walk.edges_reverse, List.mem_reverse, hq_edges]
    rintro ⟨i, hi, heq⟩
    rw [hl_len] at hi
    simp only [l, List.getElem_ofFn] at heq
    rw [hhead, hlast] at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hp1' : p ⟨0, by omega⟩ = p ⟨i, by omega⟩ := e.injective h1
      have hv1 := congrArg Fin.val (hp_inj hp1')
      simp only at hv1
      have hv2 := congrArg Fin.val (hp_inj (e.injective h2))
      simp only at hv2
      omega
    · have hp1' : p ⟨0, by omega⟩ = p ⟨i + 1, hi⟩ := e.injective h1
      have hv1 := congrArg Fin.val (hp_inj hp1')
      simp only at hv1
      have hv2 := congrArg Fin.val (hp_inj (e.injective h2))
      simp only at hv2
      omega
  have hc'_cyc : c'.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, hc'_edge_not⟩
    rw [Walk.isPath_def, Walk.support_reverse, hq_sup]
    exact List.nodup_reverse.mpr hl_nodup
  have hc'_ham : ∀ w : V, w ∈ c'.support := by
    intro w
    simp only [c', Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse, hq_sup]
    right
    have hp_bij : Function.Bijective p := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hp_inj, rfl⟩
    obtain ⟨i, hi⟩ := (e.bijective.comp hp_bij).2 w
    rw [← hi]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  refine ⟨l.head hl_ne, c', ⟨hc'_cyc, hc'_ham⟩, ?_⟩
  intro hfin
  obtain ⟨i,hi⟩ := hnew
  apply hi
  rw [← List.mem_toFinset, ← hfin, List.mem_toFinset]
  simp only [c', Walk.edges_cons, List.mem_cons, Walk.edges_reverse, List.mem_reverse, hq_edges]
  by_cases h : i.val+1 < n
  · right
    refine ⟨i.val,by rw [hl_len]; exact h,?_⟩
    simp only [l, List.getElem_ofFn, Fin.eta]
    rw [succ_idx i.val h]
  · left
    have hi' : i = ⟨n-1,by omega⟩ := Fin.ext (by simp only; omega)
    rw [hi',last_idx,hhead,hlast]
    exact Sym2.eq_swap


lemma lift_fixed {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {v : V} (c : G.Walk v v) (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (e : Fin n ≃ V)
    (he_edges : ∀ x y : V, s(x, y) ∈ c.edges ↔ ∃ i : Fin n, s(x, y) = s(e i, e (i+1)))
    (hp : ∃ (p : Fin n → Fin n), Function.Injective p ∧
      p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
      (∀ i : ℕ, (hi : i + 1 < n) → G.Adj (e (p ⟨i, by omega⟩)) (e (p ⟨i + 1, hi⟩))) ∧
      G.Adj (e (p ⟨n - 1, by omega⟩)) (e 0) ∧
      ∃ i : ℕ, ∃ (hi : i < n), p ⟨i, hi⟩ ≠ ⟨i, hi⟩) :
    ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset := by
  obtain ⟨p, hp_inj, hp0, hp1, hp_adj, hp_last, i_diff, hi_diff_lt, hi_diff⟩ := hp
  have succ_idx (i : ℕ) (hi : i + 1 < n) :
      (⟨i, by omega⟩ : Fin n) + 1 = ⟨i+1,hi⟩ := by
    ext
    simp [Fin.val_add,Nat.mod_eq_of_lt (show 1 < n by omega),Nat.mod_eq_of_lt hi]
  refine lift_order G c n hn e p hp_inj ?_ ?_
  · intro i
    by_cases h : i.val+1 < n
    · have hi := succ_idx i.val h
      simp only [Fin.eta] at hi
      rw [hi]
      exact hp_adj _ h
    · have hi' : i = ⟨n-1,by omega⟩ := Fin.ext (by simp only; omega)
      have last_idx : (⟨n-1,by omega⟩ : Fin n) + 1 = ⟨0,by omega⟩ := by
        ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < n by omega)]
        rw [Nat.sub_add_cancel (by omega),Nat.mod_self]
      rw [hi',last_idx,hp0]
      exact hp_last
  by_contra! hfin
  have hedge_sub : ∀ i : ℕ, (hi : i + 1 < n) →
      ∃ j : Fin n, s(e (p ⟨i, by omega⟩), e (p ⟨i + 1, hi⟩)) = s(e j, e (j + 1)) := by
    intro i hi
    apply (he_edges _ _).mp
    simpa only [succ_idx i hi] using hfin ⟨i,by omega⟩
  have hp_eq_id : ∀ k : ℕ, (hk : k < n) → p ⟨k, hk⟩ = ⟨k, hk⟩ := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
      · exact hp0
      · rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hk0)) with rfl | hk1
        · exact hp1.trans (by ext; simp [Nat.mod_eq_of_lt hk])
        · have hk_m1 : k - 1 < k := by omega
          have hk_m2 : k - 2 < k := by omega
          have hpm1 := ih (k - 1) hk_m1 (by omega)
          have hpm2 := ih (k - 2) hk_m2 (by omega)
          obtain ⟨j, hj⟩ := hedge_sub (k - 1) (by omega)
          rw [Sym2.eq_iff] at hj
          have hstep : p ⟨k, hk⟩ = p ⟨k - 1, by omega⟩ + 1 ∨
              p ⟨k - 1, by omega⟩ = p ⟨k, hk⟩ + 1 := by
            rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left
              have ha := e.injective h1
              have hb := e.injective h2
              have hc : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, hk⟩ := by ext; simp; omega
              rw [hc] at hb
              rw [ha, hb]
            · right
              have ha := e.injective h1
              have hb := e.injective h2
              have hc : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, hk⟩ := by ext; simp; omega
              rw [hc] at hb
              rw [ha, hb]
          rw [hpm1] at hstep
          rcases hstep with hplus | hminus
          · have h1val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
            rw [hplus, Fin.ext_iff, Fin.val_add, h1val]
            change (k - 1 + 1) % n = k
            rw [Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_eq_of_lt hk]
          · exfalso
            have hkp : p ⟨k, hk⟩ = ⟨k - 2, by omega⟩ := by
              have h1 := congrArg (· - 1) hminus
              have h2 : p ⟨k, hk⟩ = (⟨k - 1, by omega⟩ : Fin n) - 1 := by
                simpa using h1.symm
              rw [h2]
              ext
              have hv : ((⟨k - 1, by omega⟩ : Fin n) - 1).val = k - 2 := by
                rw [Fin.val_sub_one_of_ne_zero (by intro h; have := congrArg Fin.val h; simp at this; omega)]
                simp; omega
              exact hv
            have heq := hp_inj (hkp.trans hpm2.symm)
            have hval := congrArg Fin.val heq
            simp at hval; omega
  exact hi_diff (hp_eq_id i_diff hi_diff_lt)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/opg-uniquely-hamiltonian-graphs.R1.H4.R1.H1.lean#L269-L314 (via LTS Wiki)
/-- Orient the graph of noncycle edges with equal in- and outdegrees, then use Hall to select a
permutation. Asymmetry rules out directed circuits of length two. -/
lemma chord_permutation {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (hEven : Even r)
    (hr : 2 < r) (hReg : G.IsRegularOfDegree r) {v : V} (c : G.Walk v v)
    (hCycle : c.IsCycle) (hSpan : ∀ w, w ∈ c.support) :
    ∃ f : Equiv.Perm V, ∀ x, G.Adj x (f x) ∧ s(x, f x) ∉ c.edges ∧ f (f x) ≠ x := by
  classical
  let C : SimpleGraph V := c.toSubgraph.spanningCoe
  let _ : DecidableRel C.Adj := Classical.decRel _
  let D : SimpleGraph V := G \ C
  let _ : DecidableRel D.Adj := Classical.decRel _
  have hCG : C ≤ G := c.toSubgraph.spanningCoe_le
  have hDG : D ≤ G := sdiff_le
  have hC2 (w : V) : C.degree w = 2 := by
    rw [SimpleGraph.degree, ← Set.ncard_coe_finset, C.coe_neighborFinset]
    exact hCycle.ncard_neighborSet_toSubgraph_eq_two (hSpan w)
  obtain ⟨j, hj⟩ := hEven
  have hk : 0 < j - 1 := by omega
  have hD : D.IsRegularOfDegree (2*(j-1)) := by
    intro w
    have hsub : C.neighborFinset w ⊆ G.neighborFinset w := by
      intro x hx
      exact (G.mem_neighborFinset w x).mpr (hCG ((C.mem_neighborFinset w x).mp hx))
    change ((G \ C).neighborFinset w).card = 2*(j-1)
    rw [neighborFinset_sdiff, Finset.card_sdiff_of_subset hsub,
      ← SimpleGraph.degree, ← SimpleGraph.degree, hReg.degree_eq w, hC2 w]
    omega
  obtain ⟨R,decR,hsub,hasym,hout,hin⟩ := exists_balanced_orientation D _ hD
  let _ := decR
  obtain ⟨f,hf⟩ := exists_perm_of_biregular R (j-1) hk hout hin
  refine ⟨f, fun x => ?_⟩
  have hmem : D.Adj x (f x) := hsub _ _ (hf x)
  refine ⟨hDG hmem, ?_, ?_⟩
  · intro he
    have hm : s(x, f x) ∈ C.edgeSet := c.mem_edges_toSubgraph.mpr he
    exact hmem.2 hm
  · intro he
    have h := hf (f x)
    rw [he] at h
    exact hasym _ _ (hf x) h

lemma relabelled_chords {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (hEven : Even r)
    (hr : 2 < r) (hReg : G.IsRegularOfDegree r) {v : V} (c : G.Walk v v)
    (hc : IsHamiltonCycle G c) (n : ℕ) [NeZero n] (e : Fin n ≃ V)
    (he : ∀ x y : V, s(x, y) ∈ c.edges ↔ ∃ i : Fin n, s(x, y) = s(e i, e (i+1))) :
    ∃ q : Equiv.Perm (Fin n),
      (∀ x, q (q x) ≠ x ∧ q x ≠ x+1 ∧ x ≠ q x+1) ∧
      ∀ x y : Fin n, q x = y ∨ q y = x →
        G.Adj (e x) (e y) ∧ s(e x,e y) ∉ c.edges := by
  obtain ⟨f,hf⟩ := chord_permutation G r hEven hr hReg c hc.1 hc.2
  let q := e.trans (f.trans e.symm)
  have hq (x : Fin n) : e (q x) = f (e x) := by simp [q]
  have hnot (x : Fin n) : s(e x, e (q x)) ∉ c.edges := by
    rw [hq]
    exact (hf _).2.1
  refine ⟨q, ?_, ?_⟩
  · intro x
    refine ⟨?_,?_,?_⟩
    · intro h
      have hx := congrArg e h
      rw [hq,hq] at hx
      exact (hf _).2.2 hx
    · intro h
      exact hnot x ((he _ _).mpr ⟨x,by rw [h]⟩)
    · intro h
      exact hnot x ((he _ _).mpr ⟨q x,by rw [← h]; exact Sym2.eq_swap⟩)
  · intro x y h
    rcases h with rfl | rfl
    · exact ⟨by rw [hq]; exact (hf _).1,hnot x⟩
    · exact ⟨by rw [hq]; exact (hf _).1.symm,by rw [Sym2.eq_swap]; exact hnot y⟩

lemma odd_degree_case {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (ho : ¬ Even r)
    (hReg : G.IsRegularOfDegree r) {v : V} (c : G.Walk v v)
    (n : ℕ) [NeZero n] (hn : 3 ≤ n) (e : Fin n ≃ V)
    (hadj : ∀ i : Fin n, G.Adj (e i) (e (i+1)))
    (he : ∀ x y : V, s(x,y) ∈ c.edges ↔ ∃ i : Fin n, s(x,y) = s(e i, e (i+1))) :
    ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset := by
  let K := SimpleGraph.comap e G
  let iso : K ≃g G := ⟨e, Iff.rfl⟩
  apply lift_fixed G c n hn e he
  apply second_ordering n hn K hadj
  intro z _ _
  have hz : G.degree (e z) = K.degree z := iso.degree_eq z
  rw [← hz, hReg.degree_eq]
  rw [Nat.even_iff] at ho
  omega

lemma rotated_layout {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {v : V} (c : G.Walk v v)
    (n : ℕ) [NeZero n] (e : Fin n ≃ V)
    (hadj : ∀ i : Fin n, G.Adj (e i) (e (i+1)))
    (he : ∀ x y : V, s(x,y) ∈ c.edges ↔ ∃ i : Fin n, s(x,y) = s(e i, e (i+1)))
    (a : Fin n) :
    ∃ e' : Fin n ≃ V, (∀ i, e' i = e (i+a)) ∧
      (∀ i, G.Adj (e' i) (e' (i+1))) ∧
      (∀ x y : V, s(x,y) ∈ c.edges ↔ ∃ i : Fin n, s(x,y) = s(e' i,e' (i+1))) := by
  let e' : Fin n ≃ V := (Equiv.addRight a).trans e
  have hstep : ∀ i, e' (i+1) = e ((i+a)+1) := by
    intro i
    change e (i+1+a) = _
    rw [add_right_comm]
  have hadj' : ∀ i, G.Adj (e' i) (e' (i+1)) := by
    intro i
    rw [hstep]
    exact hadj _
  have he' : ∀ x y : V, s(x,y) ∈ c.edges ↔ ∃ i : Fin n, s(x,y) = s(e' i,e' (i+1)) := by
    intro x y
    rw [he]
    constructor
    · rintro ⟨i,hi⟩
      refine ⟨i-a, ?_⟩
      rw [hstep]
      change _ = s(e (i-a+a), e ((i-a+a)+1))
      rw [sub_add_cancel,hi]
    · rintro ⟨i,hi⟩
      rw [hstep] at hi
      exact ⟨i+a,hi⟩
  exact ⟨e',fun _ => rfl,hadj',he'⟩

lemma from_gap {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (c : G.Walk v v)
    (n : ℕ) [NeZero n] (hn : 4 ≤ n) (e : Fin n ≃ V)
    (hadj : ∀ i : Fin n, G.Adj (e i) (e (i+1)))
    (he : ∀ x y : V, s(x,y) ∈ c.edges ↔ ∃ i : Fin n, s(x,y) = s(e i, e (i+1)))
    (q : Equiv.Perm (Fin n))
    (hch : ∀ x y, q x = y ∨ q y = x → G.Adj (e x) (e y) ∧ s(e x,e y) ∉ c.edges)
    (a : Fin n) (I : Finset (Fin n)) (h0 : (0 : Fin n) ∈ I)
    (hind : ∀ x ∈ I, x+1 ∈ I → x = 0)
    (cut : ℕ) (hcut : cut < n) (hskip : ∀ i : Fin n, 0 < i.val → i.val < cut → i ∉ I)
    (hcov : ∀ u : Fin n, u ∉ I → cut ≤ u.val → (u - 1 ∈ I ∨ u + 1 ∈ I) →
      ∃ w ∈ I, q (u+a) = w+a ∨ q (w+a) = u+a) :
    ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset := by
  obtain ⟨e',heq,hadj',he'⟩ := rotated_layout G c n e hadj he a
  apply lift_fixed G c n (by omega) e' he'
  apply gap_on_fin n hn (G.comap e') hadj' I h0 hind cut hcut hskip
  intro u hu ht hnb
  obtain ⟨w,hw,hw'⟩ := hcov u hu ht hnb
  obtain ⟨huw,hnot⟩ := hch _ _ hw'
  have hneq : s(e' u,e' w) ∉ c.edges := by rw [heq,heq]; exact hnot
  refine ⟨w,hw,show G.Adj (e' u) (e' w) by rw [heq,heq]; exact huw,?_,?_⟩
  · intro h
    exact hneq ((he' _ _).mpr ⟨u,by rw [h]⟩)
  · intro h
    exact hneq ((he' _ _).mpr ⟨w,by rw [← h]; exact Sym2.eq_swap⟩)

/-- Keep the tour and the edges of a matching. Thomason rotation applies since only the
endpoints of the initial edge may have even degree. -/
lemma from_matching {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {v : V} (c : G.Walk v v)
    (n : ℕ) [NeZero n] (hn : 4 ≤ n) (e : Fin n ≃ V)
    (hadj : ∀ i : Fin n, G.Adj (e i) (e (i+1)))
    (he : ∀ x y : V, s(x,y) ∈ c.edges ↔ ∃ i : Fin n, s(x,y) = s(e i, e (i+1)))
    (q : Equiv.Perm (Fin n))
    (hch : ∀ x y, q x = y ∨ q y = x → G.Adj (e x) (e y) ∧ s(e x,e y) ∉ c.edges)
    (a : Fin n) (m : Fin n → Fin n) (hinv : Function.Involutive m)
    (hcover : ∀ i, i ≠ 0 → i ≠ 1 → m i ≠ i)
    (hedge : ∀ i, m i ≠ i → q (i+a) = m i+a ∨ q (m i+a) = i+a) :
    ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset := by
  classical
  obtain ⟨e',heq,hadj',he'⟩ := rotated_layout G c n e hadj he a
  have hmatch (i : Fin n) (hi : m i ≠ i) :
      G.Adj (e' i) (e' (m i)) ∧ s(e' i,e' (m i)) ∉ c.edges := by
    rw [heq,heq]
    exact hch _ _ (hedge i hi)
  let R := fun i j : Fin n => j = i+1 ∨ i = j+1 ∨ (m i ≠ i ∧ m i = j)
  have hsymm : Std.Symm R := by
    refine ⟨?_⟩
    intro i j h
    rcases h with h | h | ⟨h,rfl⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨by rw [hinv i]; exact Ne.symm h,hinv i⟩)
  have h1ne : (1:Fin n) ≠ 0 := by
    intro h
    have ht := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at ht
  have hirr : Std.Irrefl R := by
    refine ⟨?_⟩
    intro i h
    rcases h with h | h | ⟨hh,h⟩
    · apply h1ne
      exact add_left_cancel (show i + 1 = i + 0 by rw [← h,add_zero])
    · apply h1ne
      exact add_left_cancel (show i + 1 = i + 0 by rw [← h,add_zero])
    · exact hh h
  let K : SimpleGraph (Fin n) := ⟨R,hsymm,hirr⟩
  let _ : DecidableRel K.Adj := Classical.decRel _
  have hK (i j : Fin n) (h : K.Adj i j) : G.Adj (e' i) (e' j) := by
    rcases h with rfl | rfl | ⟨h,rfl⟩
    · exact hadj' _
    · exact (hadj' _).symm
    · exact (hmatch _ h).1
  have hdeg (i : Fin n) (h0 : i ≠ 0) (h1 : i ≠ 1) : K.degree i % 2 = 1 := by
    have hmi := hcover i h0 h1
    have hset : K.neighborFinset i = {i-1,i+1,m i} := by
      ext j
      rw [mem_neighborFinset]
      change R i j ↔ _
      simp only [R, mem_insert, mem_singleton, eq_sub_iff_add_eq]
      tauto
    have hm : s(e' i,e' (m i)) ∉ c.edges := (hmatch _ hmi).2
    have hprev : i-1 ≠ m i := by
      intro h
      apply hm
      apply (he' _ _).mpr
      refine ⟨i-1,?_⟩
      rw [sub_add_cancel,h,Sym2.eq_swap]
    have hnext : i+1 ≠ m i := by
      intro h
      exact hm ((he' _ _).mpr ⟨i,by rw [h]⟩)
    have hdiff : i-1 ≠ i+1 := by
      intro h
      have ht : (1:Fin n) + 1 = 0 := by
        apply add_left_cancel (a := i)
        rw [← add_assoc,← h,sub_add_cancel,add_zero]
      have hv := congrArg Fin.val ht
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.mod_eq_of_lt (by omega : 1+1 < n)] at hv
    change (K.neighborFinset i).card % 2 = 1
    rw [hset, card_insert_of_notMem (by simp [hprev,hdiff]),
      card_insert_of_notMem (by simp [hnext]), card_singleton]
  obtain ⟨p,hp,h0,h1,hp',hl,hne⟩ := second_ordering n (by omega) K
    (fun _ => Or.inl rfl) hdeg
  exact lift_fixed G c n (by omega) e' he'
    ⟨p,hp,h0,h1,fun i hi => hK _ _ (hp' i hi),hK _ _ hl,hne⟩

lemma telescope_prefix {n : ℕ} [NeZero n] (a : Fin n → ZMod 2) (i : Fin n) :
    (∑ j ∈ Iio i, (a (j+1) - a j)) = a i - a 0 := by
  suffices ∀ k : ℕ, ∀ hk : k < n,
      (∑ j ∈ Iio (⟨k,hk⟩ : Fin n), (a (j+1) - a j)) = a ⟨k,hk⟩ - a 0 from
    this i.val i.isLt
  intro k
  induction k with
  | zero =>
    intro hk
    have he : Iio (⟨0,hk⟩ : Fin n) = ∅ := by
      ext j
      simp
    rw [he, sum_empty, show (⟨0,hk⟩:Fin n) = 0 by rfl, sub_self]
  | succ k ih =>
    intro hk
    let x : Fin n := ⟨k,by omega⟩
    have hs : x + 1 = (⟨k+1,hk⟩ : Fin n) := by
      ext
      simp [x, Fin.val_add,Nat.mod_eq_of_lt (by omega : 1 < n),Nat.mod_eq_of_lt hk]
    have hset : Iio (⟨k+1,hk⟩ : Fin n) = Iic x := by
      ext j
      rw [mem_Iio, mem_Iic]
      exact Nat.lt_succ_iff
    rw [hset, Iic_eq_cons_Iio, sum_cons]
    have he := ih (by omega)
    change _ + (∑ j ∈ Iio (⟨k,by omega⟩ : Fin n), (a (j+1)-a j)) = _
    rw [he,hs]
    unfold x
    abel

lemma telescope_closed {n : ℕ} [NeZero n] (a : Fin n → ZMod 2) (i : Fin n) :
    (∑ j ∈ Iic i, (a (j+1) - a j)) = a (i+1) - a 0 := by
  rw [Iic_eq_cons_Iio, sum_cons, telescope_prefix]
  abel

/-- Take the difference vector of the indicator of the orbit of zero. Its row sums telescope to
zero. If the interval matrix is nonsingular, the indicator is constant. -/
lemma switch_connected {n : ℕ} [NeZero n] (τ : Equiv.Perm (Fin n))
    (hM : (Matrix.of fun i j : Fin n =>
        (if j ≤ τ i then (1:ZMod 2) else 0) -
        (if j < i then (1:ZMod 2) else 0)).det ≠ 0)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ i = τ i + 1) :
    ∀ x : Fin n, σ.SameCycle 0 x := by
  classical
  let a := fun i : Fin n => if σ.SameCycle 0 i then (1 : ZMod 2) else 0
  let b := fun i : Fin n => a (i+1) - a i
  have ha (i : Fin n) : a (τ i + 1) = a i := by
    rw [← hσ]
    simp [a, Equiv.Perm.sameCycle_apply_right]
  have hb : b = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero hM
    funext i
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
      Pi.zero_apply]
    rw [← sum_filter, ← sum_filter]
    have hi : univ.filter (fun j : Fin n => j ≤ τ i) = Iic (τ i) := by ext; simp
    have hi' : univ.filter (fun j : Fin n => j < i) = Iio i := by ext; simp
    rw [hi,hi']
    unfold b
    rw [telescope_closed, telescope_prefix, ha,sub_self]
  intro x
  have hz : a x = a 0 := by
    apply sub_eq_zero.mp
    rw [← telescope_prefix a x]
    change (∑ j ∈ Iio x, b j) = 0
    simp [hb]
  by_contra h
  simp [a,h,Equiv.Perm.SameCycle.refl] at hz

/-- An orbit containing every vertex provides the desired ordering by iteration. -/
lemma trace_orbit {n : ℕ} [NeZero n] (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    (h : ∀ x, σ.SameCycle 0 x) :
    ∃ p : Fin n → Fin n, Function.Injective p ∧ ∀ i, p (i+1) = σ (p i) := by
  have hnf (i : Fin n) : σ i ≠ i := by
    intro hi
    have hall (j : Fin n) : i = j := by
      obtain ⟨k,_,hk⟩ := ((h i).symm.trans (h j)).exists_pow_eq'
      have hpow : ∀ t : ℕ, (σ ^ t) i = i := by
        intro t
        induction t with
        | zero => rfl
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hi]
      exact (hpow k).symm.trans hk
    have he := (hall ⟨0,by omega⟩).symm.trans (hall ⟨1,by omega⟩)
    exact zero_ne_one (congrArg Fin.val he)
  have hcy : σ.IsCycle := ⟨0, hnf _, fun y _ => h y⟩
  have hs : σ.support = univ := by
    ext i
    simp [Equiv.Perm.mem_support, hnf i]
  have horder : orderOf σ = n := by
    rw [hcy.orderOf,hs,card_univ,Fintype.card_fin]
  let p := fun i : Fin n => (σ ^ i.val) 0
  refine ⟨p,Finite.injective_iff_surjective.mpr ?_,?_⟩
  · intro x
    obtain ⟨k,hk,hkx⟩ := (h x).exists_pow_eq'
    rw [horder] at hk
    exact ⟨⟨k,hk⟩,hkx⟩
  · intro i
    unfold p
    rw [Fin.val_add, show (1 : Fin n).val = 1 by
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)], ← Equiv.Perm.mul_apply, ← pow_succ']
    by_cases hi : i.val+1 < n
    · rw [Nat.mod_eq_of_lt hi]
    · have he : i.val+1 = orderOf σ := by omega
      rw [he, pow_orderOf_eq_one, horder, Nat.mod_self, pow_zero]

/-- Redirect each selected edge from i to the vertex immediately following its assigned cut.
Every moved edge is a chord. -/
lemma from_switch {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {v : V} (c : G.Walk v v)
    (n : ℕ) [NeZero n] (hn : 3 ≤ n) (e : Fin n ≃ V)
    (hadj : ∀ i : Fin n, G.Adj (e i) (e (i+1)))
    (q : Equiv.Perm (Fin n))
    (hch : ∀ x y, q x = y ∨ q y = x → G.Adj (e x) (e y) ∧ s(e x,e y) ∉ c.edges)
    (τ : Equiv.Perm (Fin n)) (hne : τ ≠ 1)
    (hmove : ∀ i, τ i ≠ i → q i = τ i + 1 ∨ q (τ i + 1) = i)
    (hM : (Matrix.of fun i j : Fin n =>
        (if j ≤ τ i then (1:ZMod 2) else 0) -
        (if j < i then (1:ZMod 2) else 0)).det ≠ 0) :
    ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset := by
  let σ : Equiv.Perm (Fin n) := τ.trans (Equiv.addRight 1)
  have hs (i : Fin n) : σ i = τ i + 1 := rfl
  obtain ⟨p,hp,hstep⟩ := trace_orbit hn σ (switch_connected τ hM σ hs)
  apply lift_order G c n hn e p hp
  · intro i
    rw [hstep,hs]
    by_cases he : τ (p i) = p i
    · rw [he]
      exact hadj _
    · exact (hch _ _ (hmove _ he)).1
  · have hdiff : ∃ i, τ i ≠ i := by
      by_contra! hh
      exact hne (Equiv.Perm.ext hh)
    obtain ⟨x,hx⟩ := hdiff
    obtain ⟨i,hi⟩ := Finite.injective_iff_surjective.mp hp x
    refine ⟨i,?_⟩
    rw [hstep,hi,hs]
    exact (hch _ _ (hmove _ hx)).2

/-- A connected switch is even as a permutation, since the original and new cyclic shifts have
the same sign. -/
lemma sign_switch {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (τ : Equiv.Perm (Fin n))
    (hM : (Matrix.of fun i j : Fin n =>
        (if j ≤ τ i then (1:ZMod 2) else 0) -
        (if j < i then (1:ZMod 2) else 0)).det ≠ 0) :
    Equiv.Perm.sign τ = 1 := by
  let σ := finRotate n * τ
  have hσ (i : Fin n) : σ i = τ i + 1 := finRotate_apply _
  obtain ⟨p,hp,hstep⟩ := trace_orbit hn σ (switch_connected τ hM σ hσ)
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective p
      ⟨hp,Finite.injective_iff_surjective.mp hp⟩
  have he : σ * π = π * finRotate n := by
    apply Equiv.Perm.ext
    intro i
    change σ (π i) = π (finRotate n i)
    rw [finRotate_apply]
    exact (hstep i).symm
  have ha := congrArg Equiv.Perm.sign he
  rw [map_mul _ σ π, map_mul _ π (finRotate n), mul_comm (Equiv.Perm.sign π)] at ha
  have hsig := mul_right_cancel ha
  unfold σ at hsig
  rw [map_mul] at hsig
  exact mul_left_cancel (hsig.trans (mul_one _).symm)

/-- This sign obstruction explains why the all-even case asks for two disjoint jump cycles. -/
lemma single_switch_odd {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (τ : Equiv.Perm (Fin n)) (hc : τ.IsCycle)
    (hM : (Matrix.of fun i j : Fin n =>
        (if j ≤ τ i then (1:ZMod 2) else 0) -
        (if j < i then (1:ZMod 2) else 0)).det ≠ 0) :
    Odd τ.support.card := by
  have h := sign_switch hn τ hM
  rw [hc.sign] at h
  by_contra hnodd
  have he := Nat.not_odd_iff_even.mp hnodd
  rw [he.neg_one_pow] at h
  have hbad := congrArg (fun u : ℤˣ => (u : ℤ)) h
  norm_num at hbad

/-- Conversely, each kernel vector has vanishing prefix sums along the orbit of zero. Thus the
binary test detects precisely one orbit. -/
lemma switch_nonsingular {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (τ σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ i = τ i + 1)
    (hconn : ∀ x, σ.SameCycle 0 x) :
    (Matrix.of fun i j : Fin n =>
        (if j ≤ τ i then (1:ZMod 2) else 0) -
        (if j < i then (1:ZMod 2) else 0)).det ≠ 0 := by
  intro hbad
  obtain ⟨b,hb,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hbad
  have hrow (i : Fin n) : (∑ j ∈ Iic (τ i), b j) = ∑ j ∈ Iio i, b j := by
    have h := congrFun he i
    rw [Matrix.mulVec, dotProduct] at h
    simp only [Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
      Pi.zero_apply] at h
    rw [← sum_filter, ← sum_filter] at h
    have hi : univ.filter (fun j : Fin n => j ≤ τ i) = Iic (τ i) := by ext; simp
    have hi' : univ.filter (fun j : Fin n => j < i) = Iio i := by ext; simp
    rw [hi,hi'] at h
    exact sub_eq_zero.mp h
  have hz : (∑ j ∈ Iio (0:Fin n), b j) = 0 := by
    have ht : Iio (0:Fin n) = ∅ := by ext i; simp
    rw [ht,sum_empty]
  have step (i : Fin n) (hi : (∑ j ∈ Iio i, b j) = 0) :
      (∑ j ∈ Iio (σ i), b j) = 0 := by
    by_cases hk : (τ i).val + 1 < n
    · have hs : Iio (σ i) = Iic (τ i) := by
        ext x
        rw [mem_Iio,mem_Iic,hσ,Fin.lt_def,Fin.le_def,Fin.val_add]
        simp [Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt hk]
      rw [hs,hrow,hi]
    · have hs : σ i = 0 := by
        rw [hσ,Fin.ext_iff,Fin.val_add]
        have hu : (τ i).val + 1 = n := by omega
        simp [Nat.mod_eq_of_lt (show 1 < n by omega),hu]
      rwa [hs]
  have hall (x : Fin n) : (∑ j ∈ Iio x, b j) = 0 := by
    have hp : ∀ k : ℕ, (∑ j ∈ Iio ((σ^k) 0), b j) = 0 := by
      intro k
      induction k with
      | zero => exact hz
      | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact step _ ih
    obtain ⟨k,_,hk⟩ := (hconn x).exists_pow_eq'
    rw [← hk]
    exact hp k
  apply hb
  funext i
  have hh := hrow (τ.symm i)
  rw [Equiv.apply_symm_apply,Iic_eq_cons_Iio,sum_cons,hall,hall,add_zero] at hh
  exact hh

/-- Disjointness ensures the product redirects exactly the cuts in the two cycles without
changing their chosen targets. -/
lemma pair_switch {n : ℕ} [NeZero n] (q α β : Equiv.Perm (Fin n))
    (hα : α.IsCycle) (hdis : Disjoint α.support β.support)
    (ha : ∀ i, α i ≠ i → q i = α i+1 ∨ q (α i+1) = i)
    (hb : ∀ i, β i ≠ i → q i = β i+1 ∨ q (β i+1) = i) :
    α * β ≠ 1 ∧ ∀ i, (α * β) i ≠ i → q i = (α * β) i+1 ∨ q ((α * β) i+1) = i := by
  have hfix (i : Fin n) (h : α i ≠ i) : β i = i := by
    by_contra h'
    exact disjoint_left.mp hdis (Equiv.Perm.mem_support.mpr h)
      (Equiv.Perm.mem_support.mpr h')
  constructor
  · intro he
    obtain ⟨i,hi,_⟩ := hα
    have ht := Equiv.congr_fun he i
    rw [Equiv.Perm.mul_apply,hfix i hi,Equiv.Perm.one_apply] at ht
    exact hi ht
  · intro i hi
    rw [Equiv.Perm.mul_apply] at hi ⊢
    by_cases h : β i = i
    · rw [h] at hi ⊢
      exact ha i hi
    · have he : α (β i) = β i := by
        by_contra h'
        exact h (β.injective (hfix _ h'))
      rw [he]
      exact hb i h

theorem main : H1 → H2 → type_of% @OMA.S_opg_uniquely_hamiltonian_graphs.main := by
  classical
  intro h1 h2 V _ _ G _ r hr hreg v c hc
  have : Nonempty V := ⟨v⟩
  obtain ⟨hn,e,hadj,he⟩ := cycle_indexing G v c hc
  let n := Fintype.card V
  by_cases hEven : Even r
  swap
  · exact odd_degree_case G r hEven hreg c n hn e hadj he
  have hn5 : 5 ≤ n := by
    have hr' : r < n := by
      rw [← hreg.degree_eq v]
      exact G.degree_lt_card_verts v
    obtain ⟨s,hs⟩ := hEven
    omega
  obtain ⟨q,hq,hch⟩ := relabelled_chords G r hEven hr hreg c hc n e he
  by_cases hm : ∃ (a : Fin n) (m : Fin n → Fin n), Function.Involutive m ∧
      (∀ i, i ≠ 0 → i ≠ 1 → m i ≠ i) ∧
      ∀ i, m i ≠ i → q (i+a) = m i+a ∨ q (m i+a) = i+a
  · obtain ⟨a,m,hinv,hcvr,hchord⟩ := hm
    exact from_matching G c n (by omega) e hadj he q hch a m hinv hcvr hchord
  by_cases hg : ∃ (a : Fin n) (I : Finset (Fin n)) (cut : ℕ),
      0 ∈ I ∧ (∀ x ∈ I, x+1 ∈ I → x = 0) ∧ cut < n ∧
      (∀ i : Fin n, 0 < i.val → i.val < cut → i ∉ I) ∧
      ∀ u : Fin n, u ∉ I → cut ≤ u.val → (u-1 ∈ I ∨ u+1 ∈ I) →
        ∃ w ∈ I, q (u+a) = w+a ∨ q (w+a) = u+a
  · obtain ⟨a,I,t,h0,hi,ht,hs,hcvr⟩ := hg
    exact from_gap G c n (by omega) e hadj he q hch a I h0 hi t ht hs hcvr
  let jump := fun τ : Equiv.Perm (Fin n) =>
    ∀ i, τ i ≠ i → q i = τ i+1 ∨ q (τ i+1) = i
  by_cases hj : ∀ τ : Equiv.Perm (Fin n), τ.IsCycle → jump τ → Even τ.support.card
  · obtain ⟨α,β,hα,_,hdis,ha,hb,hM⟩ := h1 n hn5 q hq hm hg hj
    obtain ⟨hne,hmove⟩ := pair_switch q α β hα hdis ha hb
    exact from_switch G c n hn e hadj q hch (α*β) hne hmove hM
  · push Not at hj
    obtain ⟨τ,ht,hj',hodd⟩ := hj
    obtain ⟨σ,hσ,hmove,hM⟩ := h2 n hn5 q hq hm hg
      ⟨τ,ht,hj',Nat.not_even_iff_odd.mp hodd⟩
    exact from_switch G c n hn e hadj q hch σ hσ.ne_one hmove hM

end OMA.R_opg_uniquely_hamiltonian_graphs_R2
