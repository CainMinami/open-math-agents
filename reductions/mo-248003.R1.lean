import OMAStatements.S_mo_248003

/-!
# Reduction of directed outdegree-2 cage order equality to Erdős–Sachs existence and the lower bound

We reduce `mo-248003` (agreement of the minimum order of an oriented `2`-outregular graph of
undirected girth `g ≥ 3` with the minimum order of a `4`-regular simple graph of girth `g`) to
two classical subproblems:

1. `H1`: The `r = 4` Erdős–Sachs existence theorem: for every `g ≥ 3`, there exists a finite
   `4`-regular simple graph of girth `g`.
2. `H2`: The extremal lower-bound comparison: every finite oriented `2`-outregular graph of
   undirected girth `g ≥ 3` has at least as many vertices as some finite `4`-regular simple
   graph of girth `g`.

In the reduction proof itself we establish unconditionally that every finite simple graph with
all degrees even admits an asymmetric orientation whose outdegree at every vertex is half its
undirected degree (by cycle decomposition and strong induction on the number of edges), yielding
`fourRegularCageOrders g ⊆ directedCageOrders g`.
-/

namespace OMA.R_mo_248003_R1

open OMA.S_mo_248003

/-- Existence of finite `4`-regular simple graphs of every girth `g ≥ 3` (Erdős–Sachs for `r = 4`). -/
def H1 : Prop :=
  ∀ g : ℕ, 3 ≤ g → (fourRegularCageOrders g).Nonempty

/-- Every finite oriented `2`-outregular graph of undirected girth `g ≥ 3` has at least as many
vertices as some finite `4`-regular simple graph of girth `g`. -/
def H2 : Prop :=
  ∀ g : ℕ, 3 ≤ g → ∀ n ∈ directedCageOrders g,
    ∃ m ∈ fourRegularCageOrders g, m ≤ n

section

private lemma list_nodup_length_le_card {V : Type*} [Fintype V] {l : List V} (hl : l.Nodup) :
    l.length ≤ Fintype.card V := by
  classical
  have h1 : l.toFinset.card = l.length := List.toFinset_card_of_nodup hl
  have h2 : l.toFinset.card ≤ Fintype.card V := Finset.card_le_univ l.toFinset
  omega

private lemma isChain_get {V : Type*} {R : V → V → Prop} {l : List V}
    (hc : l.IsChain R) {i : ℕ} (hi : i + 1 < l.length) :
    R l[i] l[i + 1] :=
  List.isChain_iff_getElem.mp hc i hi

private lemma exists_cycle_of_even_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : ∀ v : V, Even (G.degree v)) (hne : G.edgeFinset.Nonempty) :
    ∃ cyc : List V, 3 ≤ cyc.length ∧ cyc.Nodup ∧
      ∀ i : Fin cyc.length,
        G.Adj (cyc.get i) (cyc.get ⟨(i.1 + 1) % cyc.length, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩) := by
  classical
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    have huv_ne : u ≠ v := huv.ne
    let P : ℕ → Prop := fun m => ∃ l : List V, l.length = m ∧ l.Nodup ∧ l.IsChain G.Adj
    have hP2 : P 2 := by
      refine ⟨[u, v], rfl, ?_, ?_⟩
      · simp [huv_ne]
      · simp [huv]
    have h2le : 2 ≤ Fintype.card V := by
      have hcard : ({u, v} : Finset V).card = 2 := Finset.card_pair huv_ne
      have hle : ({u, v} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
      omega
    let k := Nat.findGreatest P (Fintype.card V)
    have hk2 : 2 ≤ k := Nat.le_findGreatest h2le hP2
    have hPk : P k := Nat.findGreatest_spec (m := 2) h2le hP2
    obtain ⟨l, hl_len, hl_nodup, hl_chain⟩ := hPk
    rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hl_len; omega
    · simp at hl_len; omega
    · have hab : G.Adj a b := (List.isChain_cons_cons.mp hl_chain).1
      have hdeg_pos : 1 ≤ G.degree a := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset a b).mpr hab⟩
      have hdeg_ge2 : 2 ≤ G.degree a := by
        obtain ⟨t, ht⟩ := heven a
        omega
      have herase_pos : 0 < ((G.neighborFinset a).erase b).card := by
        have hbmem : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
        rw [Finset.card_erase_of_mem hbmem, G.card_neighborFinset_eq_degree]
        omega
      obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp herase_pos
      have hwb : w ≠ b := (Finset.mem_erase.mp hw_mem).1
      have haw : G.Adj a w := (G.mem_neighborFinset a w).mp (Finset.mem_erase.mp hw_mem).2
      have hwa : G.Adj w a := haw.symm
      have hwa_ne : w ≠ a := hwa.ne
      have hw_in : w ∈ a :: b :: rest := by
        by_contra hw_notin
        have hwl_nodup : (w :: a :: b :: rest).Nodup := List.nodup_cons.mpr ⟨hw_notin, hl_nodup⟩
        have hwl_chain : (w :: a :: b :: rest).IsChain G.Adj :=
          List.isChain_cons_cons.mpr ⟨hwa, hl_chain⟩
        have hwl_len : (w :: a :: b :: rest).length = k + 1 := by
          simp [hl_len]
        have hk1_le : k + 1 ≤ Fintype.card V := by
          simpa [hwl_len] using list_nodup_length_le_card hwl_nodup
        have hle_k : k + 1 ≤ k :=
          Nat.le_findGreatest hk1_le ⟨w :: a :: b :: rest, hwl_len, hwl_nodup, hwl_chain⟩
        omega
      let idx := (a :: b :: rest).idxOf w
      have hidx_lt : idx < (a :: b :: rest).length := List.idxOf_lt_length_of_mem hw_in
      have hget_idx : (a :: b :: rest)[idx] = w := List.getElem_idxOf hidx_lt
      have hidx_ne0 : idx ≠ 0 := by
        intro h0
        have : (a :: b :: rest)[0] = w := by simpa [h0] using hget_idx
        simp at this
        exact hwa_ne this.symm
      have hidx_ne1 : idx ≠ 1 := by
        intro h1
        have : (a :: b :: rest)[1] = w := by simpa [h1] using hget_idx
        simp at this
        exact hwb this.symm
      have hidx_ge2 : 2 ≤ idx := by omega
      let cyc := (a :: b :: rest).take (idx + 1)
      have hc_len : cyc.length = idx + 1 := by
        simp only [cyc, List.length_take, List.length_cons] at hidx_lt ⊢
        omega
      have hc_ge3 : 3 ≤ cyc.length := by omega
      have hc_nodup : cyc.Nodup := hl_nodup.take
      have hc_chain : cyc.IsChain G.Adj := hl_chain.take (idx + 1)
      refine ⟨cyc, hc_ge3, hc_nodup, ?_⟩
      intro i
      by_cases hlast : i.1 + 1 < cyc.length
      · have hmod : (i.1 + 1) % cyc.length = i.1 + 1 := Nat.mod_eq_of_lt hlast
        change G.Adj cyc[i.1] cyc[(i.1 + 1) % cyc.length]
        simp only [hmod]
        exact isChain_get hc_chain hlast
      · have hi_eq : i.1 = idx := by omega
        have hmod : (i.1 + 1) % cyc.length = 0 := by
          have : i.1 + 1 = cyc.length := by omega
          rw [this, Nat.mod_self]
        change G.Adj cyc[i.1] cyc[(i.1 + 1) % cyc.length]
        simp only [hmod]
        have hc_i : cyc[i.1] = w := by
          have h1 : cyc[i.1] = (a :: b :: rest)[i.1] := List.getElem_take
          simpa [hi_eq, hget_idx] using h1
        have hc_0 : cyc[0] = a := by
          have h1 : cyc[0] = (a :: b :: rest)[0] := List.getElem_take
          simp [h1]
        rw [hc_i, hc_0]
        exact hwa

private lemma mod_next_eq {n : ℕ} (i : Fin n) :
    (i.1 + 1) % n = if i.1 + 1 < n then i.1 + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.1 + 1 = n := by omega
    rw [this, Nat.mod_self]

private lemma mod_prev_eq {n : ℕ} (i : Fin n) :
    (i.1 + n - 1) % n = if i.1 = 0 then n - 1 else i.1 - 1 := by
  split_ifs with h
  · rw [h, zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · have hrew : i.1 + n - 1 = (i.1 - 1) + n := by omega
    rw [hrew, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

private lemma cycle_next_ne_prev {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (i.1 + 1) % n ≠ (i.1 + n - 1) % n := by
  rw [mod_next_eq i, mod_prev_eq i]
  split_ifs <;> omega

private lemma cycle_next_inv {n : ℕ} (hn : 3 ≤ n) {i j : Fin n}
    (h1 : (i.1 + 1) % n = j.1) (h2 : (j.1 + 1) % n = i.1) : False := by
  rw [mod_next_eq i] at h1
  rw [mod_next_eq j] at h2
  split_ifs at h1 h2 <;> omega

private lemma cycle_prev_next {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ((i.1 + n - 1) % n + 1) % n = i.1 := by
  have h : ((i.1 + n - 1) % n + 1) % n =
      if (i.1 + n - 1) % n + 1 < n then (i.1 + n - 1) % n + 1 else 0 :=
    mod_next_eq ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  rw [h, mod_prev_eq i]
  split_ifs <;> omega

private lemma cycle_next_prev {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ((i.1 + 1) % n + n - 1) % n = i.1 := by
  by_cases h1 : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt h1]
    have hrew : i.1 + 1 + n - 1 = i.1 + n := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  · have hi : i.1 + 1 = n := by omega
    rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma exists_even_orientation_aux {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ m : ℕ, ∀ G : SimpleGraph V, ∀ [DecidableRel G.Adj],
      G.edgeFinset.card = m →
      (∀ v : V, Even (G.degree v)) →
      ∃ D : Digraph V,
        (∀ v w : V, D.Adj v w → ¬ D.Adj w v) ∧
        D.toSimpleGraphInclusive = G ∧
        ∀ v : V, outdegree D v = G.degree v / 2 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G _ hcard heven
    by_cases hzero : G.edgeFinset = ∅
    · refine ⟨⟨fun _ _ => False⟩, ?_, ?_, ?_⟩
      · intro v w h; exact h.elim
      · ext x y
        simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, or_self, and_false,
          false_iff]
        intro hxy
        have : s(x, y) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hxy
        rw [hzero] at this
        exact Finset.notMem_empty _ this
      · intro v
        have hdeg0 : G.degree v = 0 := by
          rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero]
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
          intro hvw
          have : s(v, w) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hvw
          rw [hzero] at this
          exact Finset.notMem_empty _ this
        simp [outdegree, hdeg0]
    · have hne : G.edgeFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hzero
      obtain ⟨cyc, hc_len, hc_nodup, hc_adj⟩ := exists_cycle_of_even_pos G heven hne
      have hc_pos : 0 < cyc.length := by omega
      let nextIdx : Fin cyc.length → Fin cyc.length := fun i =>
        ⟨(i.1 + 1) % cyc.length, Nat.mod_lt _ hc_pos⟩
      let prevIdx : Fin cyc.length → Fin cyc.length := fun i =>
        ⟨(i.1 + cyc.length - 1) % cyc.length, Nat.mod_lt _ hc_pos⟩
      let arc : V → V → Prop := fun x y =>
        ∃ i : Fin cyc.length, cyc.get i = x ∧ cyc.get (nextIdx i) = y
      have harc_G : ∀ x y, arc x y → G.Adj x y := by
        rintro x y ⟨i, rfl, rfl⟩
        exact hc_adj i
      have harc_asym : ∀ x y, arc x y → ¬ arc y x := by
        rintro x y ⟨i, rfl, rfl⟩ ⟨j, hj1, hj2⟩
        have h1 : j = nextIdx i := hc_nodup.get_inj_iff.mp hj1
        have h2 : nextIdx j = i := hc_nodup.get_inj_iff.mp hj2
        exact cycle_next_inv hc_len (congrArg Fin.val h1.symm) (congrArg Fin.val h2)
      let G' : SimpleGraph V :=
        { Adj := fun x y => G.Adj x y ∧ ¬ arc x y ∧ ¬ arc y x
          symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
          loopless := ⟨fun _ h => G.ne_of_adj h.1 rfl⟩ }
      classical
      have hG'_sub : G'.edgeFinset ⊆ G.edgeFinset := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          exact G.mem_edgeFinset.mpr ((G'.mem_edgeFinset.mp he).1)
      have h01_G : s(cyc.get ⟨0, hc_pos⟩, cyc.get (nextIdx ⟨0, hc_pos⟩)) ∈ G.edgeFinset :=
        G.mem_edgeFinset.mpr (hc_adj ⟨0, hc_pos⟩)
      have h01_not_G' : s(cyc.get ⟨0, hc_pos⟩, cyc.get (nextIdx ⟨0, hc_pos⟩)) ∉ G'.edgeFinset := by
        intro hmem
        have h := G'.mem_edgeFinset.mp hmem
        exact h.2.1 ⟨⟨0, hc_pos⟩, rfl, rfl⟩
      have hG'_card_lt : G'.edgeFinset.card < m := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hG'_sub, fun heq => h01_not_G' (heq ▸ h01_G)⟩)
      have hdeg_rel : ∀ v : V,
          (v ∈ cyc → G.degree v = G'.degree v + 2) ∧ (v ∉ cyc → G.degree v = G'.degree v) := by
        intro v
        constructor
        · intro hv_mem
          obtain ⟨i, hi⟩ := List.mem_iff_get.mp hv_mem
          have hv_next : G.Adj v (cyc.get (nextIdx i)) := by
            rw [← hi]
            exact hc_adj i
          have hv_prev : G.Adj v (cyc.get (prevIdx i)) := by
            have h : G.Adj (cyc.get (prevIdx i)) (cyc.get (nextIdx (prevIdx i))) :=
              hc_adj (prevIdx i)
            have hnp : nextIdx (prevIdx i) = i := Fin.ext (cycle_prev_next hc_len i)
            rw [hnp, hi] at h
            exact h.symm
          have hnp_ne : cyc.get (nextIdx i) ≠ cyc.get (prevIdx i) := by
            intro heq
            exact cycle_next_ne_prev hc_len i (congrArg Fin.val (hc_nodup.get_inj_iff.mp heq))
          have hpair : ({cyc.get (nextIdx i), cyc.get (prevIdx i)} : Finset V).card = 2 :=
            Finset.card_pair hnp_ne
          have hunion :
              G.neighborFinset v =
                G'.neighborFinset v ∪ {cyc.get (nextIdx i), cyc.get (prevIdx i)} := by
            ext w
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · intro hvw
              by_cases h1 : arc v w
              · right; left
                obtain ⟨j, hj1, hj2⟩ := h1
                have hji : j = i := hc_nodup.get_inj_iff.mp (hj1.trans hi.symm)
                exact hj2.symm.trans (congrArg (fun k => cyc.get (nextIdx k)) hji)
              · by_cases h2 : arc w v
                · right; right
                  obtain ⟨j, hj1, hj2⟩ := h2
                  have hnj : nextIdx j = i := hc_nodup.get_inj_iff.mp (hj2.trans hi.symm)
                  have hjp : j = prevIdx i :=
                    (Fin.ext (cycle_next_prev hc_len j)).symm.trans (congrArg prevIdx hnj)
                  exact hj1.symm.trans (congrArg cyc.get hjp)
                · left; exact ⟨hvw, h1, h2⟩
            · rintro (h | rfl | rfl)
              · exact h.1
              · exact hv_next
              · exact hv_prev
          have hdisj : Disjoint (G'.neighborFinset v) {cyc.get (nextIdx i), cyc.get (prevIdx i)} := by
            rw [Finset.disjoint_left]
            intro w hw1 hw2
            have hw' := (G'.mem_neighborFinset v w).mp hw1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
            rcases hw2 with rfl | rfl
            · exact hw'.2.1 ⟨i, hi, rfl⟩
            · have hnp : nextIdx (prevIdx i) = i := Fin.ext (cycle_prev_next hc_len i)
              exact hw'.2.2 ⟨prevIdx i, rfl, by rw [hnp, hi]⟩
          rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree,
            hunion, Finset.card_union_of_disjoint hdisj, hpair]
        · intro hv_not
          have hne_eq : G.neighborFinset v = G'.neighborFinset v := by
            ext w
            simp only [SimpleGraph.mem_neighborFinset]
            constructor
            · intro hvw
              refine ⟨hvw, ?_, ?_⟩
              · rintro ⟨i, hi, _⟩; exact hv_not (hi ▸ List.get_mem cyc i)
              · rintro ⟨i, _, hi⟩; exact hv_not (hi ▸ List.get_mem cyc (nextIdx i))
            · exact fun h => h.1
          rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree, hne_eq]
      have heven' : ∀ v : V, Even (G'.degree v) := by
        intro v
        obtain ⟨t, ht⟩ := heven v
        by_cases hv : v ∈ cyc
        · have h := (hdeg_rel v).1 hv
          exact ⟨t - 1, by omega⟩
        · have h := (hdeg_rel v).2 hv
          exact ⟨t, by omega⟩
      obtain ⟨D', hD'_asym, hD'_undir, hD'_out⟩ :=
        ih G'.edgeFinset.card hG'_card_lt G' rfl heven'
      have hD'_imp_G' : ∀ x y, D'.Adj x y → G'.Adj x y := by
        intro x y hxy
        rw [← hD'_undir]
        have hne_xy : x ≠ y := fun h => hD'_asym x y hxy (h ▸ hxy)
        simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        exact ⟨hne_xy, Or.inl hxy⟩
      let D : Digraph V := ⟨fun x y => D'.Adj x y ∨ arc x y⟩
      refine ⟨D, ?_, ?_, ?_⟩
      · intro x y hxy hyx
        rcases hxy with h1 | h1 <;> rcases hyx with h2 | h2
        · exact hD'_asym x y h1 h2
        · exact (hD'_imp_G' x y h1).2.2 h2
        · exact (hD'_imp_G' y x h2).2.2 h1
        · exact harc_asym x y h1 h2
      · ext x y
        simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, D]
        constructor
        · rintro ⟨_, (h | h) | (h | h)⟩
          · exact (hD'_imp_G' x y h).1
          · exact harc_G x y h
          · exact (hD'_imp_G' y x h).1.symm
          · exact (harc_G y x h).symm
        · intro hxy
          refine ⟨hxy.ne, ?_⟩
          by_cases h1 : arc x y
          · exact Or.inl (Or.inr h1)
          · by_cases h2 : arc y x
            · exact Or.inr (Or.inr h2)
            · have hG'xy : G'.Adj x y := ⟨hxy, h1, h2⟩
              rw [← hD'_undir] at hG'xy
              simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hG'xy
              rcases hG'xy.2 with h | h
              · exact Or.inl (Or.inl h)
              · exact Or.inr (Or.inl h)
      · intro v
        have hsplit : {w : V | D.Adj v w} = {w : V | D'.Adj v w} ∪ {w : V | arc v w} := by
          ext w; rfl
        have hdisj : Disjoint {w : V | D'.Adj v w} {w : V | arc v w} := by
          rw [Set.disjoint_left]
          intro w hw1 hw2
          exact (hD'_imp_G' v w hw1).2.1 hw2
        have hnc : outdegree D v = outdegree D' v + Set.ncard {w : V | arc v w} := by
          unfold outdegree
          rw [hsplit]
          exact Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
        rw [hnc, hD'_out v]
        by_cases hv : v ∈ cyc
        · obtain ⟨i, hi⟩ := List.mem_iff_get.mp hv
          have harc_set : {w : V | arc v w} = {cyc.get (nextIdx i)} := by
            ext w
            simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
            constructor
            · rintro ⟨j, hj1, hj2⟩
              have hji : j = i := hc_nodup.get_inj_iff.mp (hj1.trans hi.symm)
              exact hj2.symm.trans (congrArg (fun k => cyc.get (nextIdx k)) hji)
            · rintro rfl
              exact ⟨i, hi, rfl⟩
          rw [harc_set, Set.ncard_singleton, (hdeg_rel v).1 hv]
          omega
        · have harc_set : {w : V | arc v w} = ∅ := by
            ext w
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨i, hi, _⟩
            exact hv (hi ▸ List.get_mem cyc i)
          rw [harc_set, Set.ncard_empty, (hdeg_rel v).2 hv]
          omega

private lemma fourRegularCageOrders_subset_directedCageOrders (g : ℕ) :
    fourRegularCageOrders g ⊆ directedCageOrders g := by
  rintro n ⟨V, hfin, G, hcard, hdeg, hgirth⟩
  have : Finite V := hfin
  have : Fintype V := Fintype.ofFinite V
  classical
  have hdeg_eq : ∀ v : V, G.degree v = 4 := by
    intro v
    have hset : {w : V | G.Adj v w} = (G.neighborFinset v : Set V) := by
      ext w; simp
    have h1 := hdeg v
    rw [hset, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree] at h1
    exact h1
  have heven : ∀ v : V, Even (G.degree v) := fun v => ⟨2, by rw [hdeg_eq v]⟩
  obtain ⟨D, hDasym, hDundir, hDout⟩ :=
    exists_even_orientation_aux G.edgeFinset.card G rfl heven
  refine ⟨V, hfin, D, hcard, ⟨hDasym, ?_⟩, ?_⟩
  · intro v
    rw [hDout v, hdeg_eq v]
  · rw [hDundir, hgirth]

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_248003.main := by
  intro h1 h2 g hg
  classical
  have hne : (fourRegularCageOrders g).Nonempty := h1 g hg
  have hex : ∃ n : ℕ, n ∈ fourRegularCageOrders g := hne
  let n := Nat.find hex
  have hn_mem : n ∈ fourRegularCageOrders g := Nat.find_spec hex
  have hn_min : ∀ m ∈ fourRegularCageOrders g, n ≤ m := fun m hm => Nat.find_min' hex hm
  refine ⟨n, ⟨fourRegularCageOrders_subset_directedCageOrders g hn_mem, ?_⟩, ⟨hn_mem, hn_min⟩⟩
  intro k hk
  obtain ⟨m, hm, hmk⟩ := h2 g hg k hk
  exact (hn_min m hm).trans hmk

end OMA.R_mo_248003_R1
