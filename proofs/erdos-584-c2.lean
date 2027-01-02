import OMAStatements.S_erdos_584_c2

open OMA.S_erdos_584_c2
open Filter Finset

namespace OMA.P_erdos_584_c2

section CycleHelpers

lemma cycle4 {V : Type*} {H : SimpleGraph V} {a b c d : V}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d) (hda : H.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ p : H.Walk a a, p.IsCycle ∧ p.length = 4 ∧
      p.edges = [s(a, b), s(b, c), s(c, d), s(d, a)] := by
  have hab_ne : a ≠ b := hab.ne
  have hbc_ne : b ≠ c := hbc.ne
  have hcd_ne : c ≠ d := hcd.ne
  have hda_ne : d ≠ a := hda.ne
  refine ⟨.cons hab (.cons hbc (.cons hcd (.cons hda .nil))), ?_, rfl, rfl⟩
  rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  refine ⟨?_, by simp, ?_⟩
  · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, Sym2.eq_iff]
    tauto
  · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true]
    tauto

lemma cycle6 {V : Type*} {H : SimpleGraph V} {a b c d e f : V}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d)
    (hde : H.Adj d e) (hef : H.Adj e f) (hfa : H.Adj f a)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hce : c ≠ e) (hcf : c ≠ f) (hdf : d ≠ f) :
    ∃ p : H.Walk a a, p.IsCycle ∧ p.length = 6 ∧
      p.edges = [s(a, b), s(b, c), s(c, d), s(d, e), s(e, f), s(f, a)] := by
  have hab_ne : a ≠ b := hab.ne
  have hbc_ne : b ≠ c := hbc.ne
  have hcd_ne : c ≠ d := hcd.ne
  have hde_ne : d ≠ e := hde.ne
  have hef_ne : e ≠ f := hef.ne
  have hfa_ne : f ≠ a := hfa.ne
  refine ⟨.cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfa .nil))))), ?_, rfl, rfl⟩
  rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  refine ⟨?_, by simp, ?_⟩
  · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, Sym2.eq_iff]
    tauto
  · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true]
    tauto

lemma cycle8 {V : Type*} {H : SimpleGraph V} {a b c d e f g h : V}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d) (hde : H.Adj d e)
    (hef : H.Adj e f) (hfg : H.Adj f g) (hgh : H.Adj g h) (hha : H.Adj h a)
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f) (hag : a ≠ g)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hbg : b ≠ g) (hbh : b ≠ h)
    (hce : c ≠ e) (hcf : c ≠ f) (hcg : c ≠ g) (hch : c ≠ h)
    (hdf : d ≠ f) (hdg : d ≠ g) (hdh : d ≠ h)
    (heg : e ≠ g) (heh : e ≠ h) (hfh : f ≠ h) :
    ∃ p : H.Walk a a, p.IsCycle ∧ p.length = 8 ∧
      p.edges = [s(a, b), s(b, c), s(c, d), s(d, e), s(e, f), s(f, g), s(g, h), s(h, a)] := by
  have hab_ne : a ≠ b := hab.ne
  have hbc_ne : b ≠ c := hbc.ne
  have hcd_ne : c ≠ d := hcd.ne
  have hde_ne : d ≠ e := hde.ne
  have hef_ne : e ≠ f := hef.ne
  have hfg_ne : f ≠ g := hfg.ne
  have hgh_ne : g ≠ h := hgh.ne
  have hha_ne : h ≠ a := hha.ne
  refine ⟨.cons hab (.cons hbc (.cons hcd (.cons hde (.cons hef (.cons hfg (.cons hgh (.cons hha .nil))))))),
    ?_, rfl, rfl⟩
  rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  refine ⟨?_, by simp, ?_⟩
  · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, Sym2.eq_iff]
    tauto
  · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true]
    tauto

end CycleHelpers

section BipartiteGraph

def bipGraph {V : Type*} (G : SimpleGraph V) (U Y : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ((x ∈ U ∧ y ∈ Y) ∨ (x ∈ Y ∧ y ∈ U))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ => Or.inl ⟨hy, hx⟩)⟩⟩
  loopless := ⟨fun _ h => G.ne_of_adj h.1 rfl⟩

lemma bipGraph_adj {V : Type*} (G : SimpleGraph V) (U Y : Finset V) (x y : V) :
    (bipGraph G U Y).Adj x y ↔ G.Adj x y ∧ ((x ∈ U ∧ y ∈ Y) ∨ (x ∈ Y ∧ y ∈ U)) := Iff.rfl

lemma bipGraph_le {V : Type*} (G : SimpleGraph V) (U Y : Finset V) : bipGraph G U Y ≤ G :=
  fun _ _ h => h.1

lemma prod_filter_adj_card_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U Y : Finset V) :
    ((U ×ˢ Y).filter (fun p => G.Adj p.1 p.2)).card =
      ∑ u ∈ U, ((G.neighborFinset u) ∩ Y).card := by
  have h1 : ((U ×ˢ Y).filter (fun p => G.Adj p.1 p.2)).card =
      ∑ p ∈ U ×ˢ Y, (if G.Adj p.1 p.2 then 1 else 0) := by
    rw [Finset.card_filter]
  rw [h1, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h2 : ((G.neighborFinset u) ∩ Y) = Y.filter (fun y => G.Adj u y) := by
    ext y
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    tauto
  rw [h2, Finset.card_filter]

lemma sum_inter_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U Y : Finset V) :
    ∑ u ∈ U, ((G.neighborFinset u) ∩ Y).card =
      ∑ y ∈ Y, ((G.neighborFinset y) ∩ U).card := by
  have h1 := prod_filter_adj_card_eq_sum G U Y
  have h2 := prod_filter_adj_card_eq_sum G Y U
  rw [← h1, ← h2]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩

lemma bipGraph_edgeSet_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U Y : Finset V} (hdisj : Disjoint U Y) :
    (bipGraph G U Y).edgeSet.ncard = ∑ u ∈ U, ((G.neighborFinset u) ∩ Y).card := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, ← prod_filter_adj_card_eq_sum]
  refine (Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, bipGraph_adj]
    exact ⟨hp.2, Or.inl hp.1⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      exact Finset.disjoint_left.mp hdisj hp₁.1.1 (h1 ▸ hp₂.1.2)
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    rcases e with ⟨x, y⟩
    rw [SimpleGraph.mem_edgeSet, bipGraph_adj] at he
    rcases he.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · refine ⟨(x, y), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hx, hy⟩, he.1⟩
    · refine ⟨(y, x), ?_, Sym2.eq_swap⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hy, hx⟩, he.1.symm⟩

end BipartiteGraph

section MinDegAndCut

lemma indEdges_erase {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) {x : V} (hx : x ∈ T) :
    (G.edgeFinset ∩ T.sym2).card =
      (G.edgeFinset ∩ (T.erase x).sym2).card + ((G.neighborFinset x) ∩ T).card := by
  have hsplit : (G.edgeFinset ∩ T.sym2) =
      (G.edgeFinset ∩ T.sym2).filter (fun e => x ∉ e) ∪
      (G.edgeFinset ∩ T.sym2).filter (fun e => x ∈ e) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint
      ((G.edgeFinset ∩ T.sym2).filter (fun e => x ∉ e))
      ((G.edgeFinset ∩ T.sym2).filter (fun e => x ∈ e)) := by
    rw [Finset.disjoint_filter]
    intro e _ h1 h2
    exact h1 h2
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  · congr 1
    ext e
    rcases e with ⟨u, v⟩
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mem_iff,
      Finset.mem_erase, ne_eq]
    tauto
  · refine (Finset.card_bij (fun y _ => s(x, y)) ?_ ?_ ?_).symm
    · intro y hy
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy
      simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, Finset.mk_mem_sym2_iff]
      rw [Sym2.mem_iff]
      exact ⟨⟨hy.1, ⟨hx, hy.2⟩⟩, Or.inl rfl⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy₁ hy₂
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h2⟩
      · exact h
      · exfalso
        exact G.ne_of_adj hy₁.1 h2.symm
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet] at he
      rcases e with ⟨u, v⟩
      simp only [Finset.mk_mem_sym2_iff, Sym2.mem_iff] at he
      rcases he.2 with rfl | rfl
      · refine ⟨v, ?_, rfl⟩
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        exact ⟨he.1.1, he.1.2.2⟩
      · refine ⟨u, ?_, Sym2.eq_swap⟩
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        exact ⟨he.1.1.symm, he.1.2.1⟩

lemma exists_min_deg_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℝ} (hc : 0 < c)
    (hm : (Fintype.card V : ℝ) * c < (G.edgeFinset.card : ℝ)) :
    ∃ T : Finset V, T.Nonempty ∧
      ∀ x ∈ T, c < (((G.neighborFinset x) ∩ T).card : ℝ) := by
  let n := Fintype.card V
  let m := G.edgeFinset.card
  let P : Finset V → Prop := fun T =>
    (m : ℝ) ≤ ((G.edgeFinset ∩ T.sym2).card : ℝ) + ((n - T.card : ℕ) : ℝ) * c
  have hP_univ : P Finset.univ := by
    dsimp only [P, m, n]
    simp only [Finset.card_univ, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    have hsub : G.edgeFinset ⊆ G.edgeFinset ∩ (Finset.univ : Finset V).sym2 := by
      intro e he
      rw [Finset.mem_inter]
      refine ⟨he, ?_⟩
      rcases e with ⟨u, v⟩
      simp only [Finset.mk_mem_sym2_iff, Finset.mem_univ, and_self]
    have hle : G.edgeFinset.card ≤ (G.edgeFinset ∩ (Finset.univ : Finset V).sym2).card :=
      Finset.card_le_card hsub
    exact_mod_cast hle
  let F := Finset.univ.filter P
  have hF_ne : F.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_univ⟩⟩
  obtain ⟨T, hTF, hTmin⟩ := Finset.exists_min_image F Finset.card hF_ne
  have hPT : P T := (Finset.mem_filter.mp hTF).2
  have hT_ne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hTeq
    subst hTeq
    have hempty : G.edgeFinset ∩ (∅ : Finset V).sym2 = ∅ := by
      ext e
      rcases e with ⟨u, v⟩
      simp
    simp only [P, hempty, Finset.card_empty, Nat.sub_zero, Nat.cast_zero, zero_add] at hPT
    linarith
  refine ⟨T, hT_ne, fun x hx => ?_⟩
  by_contra hle
  push_neg at hle
  let T' := T.erase x
  have hcard : T'.card + 1 = T.card := Finset.card_erase_add_one hx
  have hle_n : T.card ≤ n := Finset.card_le_univ T
  have hsub_n : n - T'.card = (n - T.card) + 1 := by omega
  have hind := indEdges_erase G T hx
  have hPT' : P T' := by
    dsimp only [P]
    have hindR : ((G.edgeFinset ∩ T.sym2).card : ℝ) =
        ((G.edgeFinset ∩ T'.sym2).card : ℝ) + (((G.neighborFinset x) ∩ T).card : ℝ) := by
      exact_mod_cast hind
    have hsubR : ((n - T'.card : ℕ) : ℝ) = ((n - T.card : ℕ) : ℝ) + 1 := by
      exact_mod_cast hsub_n
    rw [hsubR]
    linarith
  have hT'F : T' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPT'⟩
  have hmin := hTmin T' hT'F
  omega

lemma exists_bipartite_min_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : Finset V} (hT : T.Nonempty)
    {d : ℝ} (hd : 0 < d) (hdeg : ∀ x ∈ T, d < (((G.neighborFinset x) ∩ T).card : ℝ)) :
    ∃ A B : Finset V, Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
      A.card ≤ B.card ∧ A.card + B.card ≤ Fintype.card V ∧
      (∀ x ∈ A, d / 2 < (((G.neighborFinset x) ∩ B).card : ℝ)) ∧
      (∀ y ∈ B, d / 2 < (((G.neighborFinset y) ∩ A).card : ℝ)) := by
  let score : Finset V → ℕ := fun A => ∑ x ∈ A, ((G.neighborFinset x) ∩ (T \ A)).card
  have hpow : T.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset T⟩
  obtain ⟨A, hApow, hAmax⟩ := Finset.exists_max_image T.powerset score hpow
  have hAT : A ⊆ T := Finset.mem_powerset.mp hApow
  let B := T \ A
  have hdisj : Disjoint A B := disjoint_sdiff_self_right
  have hAB_T : A ∪ B = T := Finset.union_sdiff_of_subset hAT
  have hA_deg : ∀ x ∈ A, ((G.neighborFinset x) ∩ A).card ≤ ((G.neighborFinset x) ∩ B).card := by
    intro x hxA
    let A' := A.erase x
    have hA'pow : A' ∈ T.powerset := Finset.mem_powerset.mpr ((Finset.erase_subset x A).trans hAT)
    have hle := hAmax A' hA'pow
    have hxT : x ∈ T := hAT hxA
    have hxB : x ∉ B := fun h => (Finset.mem_sdiff.mp h).2 hxA
    have hB' : T \ A' = insert x B := by
      ext y
      simp only [B, A', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      by_cases hyx : y = x
      · subst hyx; simp [hxT, hxA]
      · simp [hyx]
    have hscore_A' : score A' =
        (∑ u ∈ A', ((G.neighborFinset u) ∩ B).card) +
        (∑ u ∈ A', if G.Adj u x then 1 else 0) := by
      dsimp only [score]
      rw [hB', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hsplit : (G.neighborFinset u) ∩ insert x B =
          ((G.neighborFinset u) ∩ B) ∪
            (if G.Adj u x then {x} else ∅) := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union,
          SimpleGraph.mem_neighborFinset]
        split_ifs with hadj
        · simp only [Finset.mem_singleton]
          constructor
          · rintro ⟨hu, rfl | hyB⟩
            · exact Or.inr rfl
            · exact Or.inl ⟨hu, hyB⟩
          · rintro (⟨hu, hyB⟩ | rfl)
            · exact ⟨hu, Or.inr hyB⟩
            · exact ⟨hadj, Or.inl rfl⟩
        · simp only [Finset.notMem_empty, or_false]
          constructor
          · rintro ⟨hu, rfl | hyB⟩
            · exact absurd hu hadj
            · exact ⟨hu, hyB⟩
          · rintro ⟨hu, hyB⟩
            exact ⟨hu, Or.inr hyB⟩
      rw [hsplit, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · split_ifs with hadj
        · exact Finset.disjoint_singleton_right.mpr fun h => hxB (Finset.mem_inter.mp h).2
        · exact Finset.disjoint_empty_right _
    have hsum_A : score A =
        ((G.neighborFinset x) ∩ B).card + ∑ u ∈ A', ((G.neighborFinset u) ∩ B).card := by
      dsimp only [score, A']
      exact (Finset.add_sum_erase A (fun u => ((G.neighborFinset u) ∩ B).card) hxA).symm
    have hsum_adj : ∑ u ∈ A', (if G.Adj u x then 1 else 0) = ((G.neighborFinset x) ∩ A).card := by
      have hfilt : (G.neighborFinset x) ∩ A = A'.filter (fun u => G.Adj u x) := by
        ext u
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter, A',
          Finset.mem_erase]
        constructor
        · rintro ⟨hu, huA⟩
          exact ⟨⟨(G.ne_of_adj hu).symm, huA⟩, hu.symm⟩
        · rintro ⟨⟨_, huA⟩, hu⟩
          exact ⟨hu.symm, huA⟩
      rw [hfilt, Finset.card_filter]
    omega
  have hB_deg : ∀ y ∈ B, ((G.neighborFinset y) ∩ B).card ≤ ((G.neighborFinset y) ∩ A).card := by
    intro y hyB
    let A' := insert y A
    have hyT : y ∈ T := (Finset.mem_sdiff.mp hyB).1
    have hyA : y ∉ A := (Finset.mem_sdiff.mp hyB).2
    have hA'pow : A' ∈ T.powerset := Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hyT, hAT⟩)
    have hle := hAmax A' hA'pow
    have hB' : T \ A' = B.erase y := by
      ext z
      simp only [B, A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    have hscore_symm : ∀ X Y : Finset V,
        ∑ x ∈ X, ((G.neighborFinset x) ∩ Y).card = ∑ y ∈ Y, ((G.neighborFinset y) ∩ X).card :=
      fun X Y => sum_inter_comm G X Y
    have hscore_A : score A = ∑ z ∈ B, ((G.neighborFinset z) ∩ A).card :=
      hscore_symm A B
    have hscore_A' : score A' = ∑ z ∈ B.erase y, ((G.neighborFinset z) ∩ insert y A).card := by
      dsimp only [score]
      rw [hB']
      exact hscore_symm A' (B.erase y)
    have hsum_A' : score A' =
        (∑ z ∈ B.erase y, ((G.neighborFinset z) ∩ A).card) +
        (∑ z ∈ B.erase y, if G.Adj z y then 1 else 0) := by
      rw [hscore_A', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hsplit : (G.neighborFinset z) ∩ insert y A =
          ((G.neighborFinset z) ∩ A) ∪ (if G.Adj z y then {y} else ∅) := by
        ext w
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_union,
          SimpleGraph.mem_neighborFinset]
        split_ifs with hadj
        · simp only [Finset.mem_singleton]
          constructor
          · rintro ⟨hw, rfl | hwA⟩
            · exact Or.inr rfl
            · exact Or.inl ⟨hw, hwA⟩
          · rintro (⟨hw, hwA⟩ | rfl)
            · exact ⟨hw, Or.inr hwA⟩
            · exact ⟨hadj, Or.inl rfl⟩
        · simp only [Finset.notMem_empty, or_false]
          constructor
          · rintro ⟨hw, rfl | hwA⟩
            · exact absurd hw hadj
            · exact ⟨hw, hwA⟩
          · rintro ⟨hw, hwA⟩
            exact ⟨hw, Or.inr hwA⟩
      rw [hsplit, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · split_ifs with hadj
        · exact Finset.disjoint_singleton_right.mpr fun h => hyA (Finset.mem_inter.mp h).2
        · exact Finset.disjoint_empty_right _
    have hsum_B : score A =
        ((G.neighborFinset y) ∩ A).card + ∑ z ∈ B.erase y, ((G.neighborFinset z) ∩ A).card := by
      rw [hscore_A]
      exact (Finset.add_sum_erase B (fun z => ((G.neighborFinset z) ∩ A).card) hyB).symm
    have hsum_adj : ∑ z ∈ B.erase y, (if G.Adj z y then 1 else 0) = ((G.neighborFinset y) ∩ B).card := by
      have hfilt : (G.neighborFinset y) ∩ B = (B.erase y).filter (fun z => G.Adj z y) := by
        ext z
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
          Finset.mem_erase]
        constructor
        · rintro ⟨hz, hzB⟩
          exact ⟨⟨(G.ne_of_adj hz).symm, hzB⟩, hz.symm⟩
        · rintro ⟨⟨_, hzB⟩, hz⟩
          exact ⟨hz.symm, hzB⟩
      rw [hfilt, Finset.card_filter]
    omega
  have hA_half : ∀ x ∈ A, d / 2 < (((G.neighborFinset x) ∩ B).card : ℝ) := by
    intro x hx
    have hT_split : (G.neighborFinset x) ∩ T =
        ((G.neighborFinset x) ∩ A) ∪ ((G.neighborFinset x) ∩ B) := by
      rw [← hAB_T, inter_union_distrib_left]
    have hdisj_N : Disjoint ((G.neighborFinset x) ∩ A) ((G.neighborFinset x) ∩ B) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hcard_T : ((G.neighborFinset x) ∩ T).card =
        ((G.neighborFinset x) ∩ A).card + ((G.neighborFinset x) ∩ B).card := by
      rw [hT_split, Finset.card_union_of_disjoint hdisj_N]
    have h1 := hdeg x (hAT hx)
    have h2 : ((G.neighborFinset x) ∩ A).card ≤ ((G.neighborFinset x) ∩ B).card := hA_deg x hx
    have h2R : (((G.neighborFinset x) ∩ A).card : ℝ) ≤ (((G.neighborFinset x) ∩ B).card : ℝ) := by
      exact_mod_cast h2
    have hcardR : (((G.neighborFinset x) ∩ T).card : ℝ) =
        (((G.neighborFinset x) ∩ A).card : ℝ) + (((G.neighborFinset x) ∩ B).card : ℝ) := by
      exact_mod_cast hcard_T
    linarith
  have hB_half : ∀ y ∈ B, d / 2 < (((G.neighborFinset y) ∩ A).card : ℝ) := by
    intro y hy
    have hT_split : (G.neighborFinset y) ∩ T =
        ((G.neighborFinset y) ∩ A) ∪ ((G.neighborFinset y) ∩ B) := by
      rw [← hAB_T, inter_union_distrib_left]
    have hdisj_N : Disjoint ((G.neighborFinset y) ∩ A) ((G.neighborFinset y) ∩ B) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hcard_T : ((G.neighborFinset y) ∩ T).card =
        ((G.neighborFinset y) ∩ A).card + ((G.neighborFinset y) ∩ B).card := by
      rw [hT_split, Finset.card_union_of_disjoint hdisj_N]
    have hyT : y ∈ T := (Finset.mem_sdiff.mp hy).1
    have h1 := hdeg y hyT
    have h2 : ((G.neighborFinset y) ∩ B).card ≤ ((G.neighborFinset y) ∩ A).card := hB_deg y hy
    have h2R : (((G.neighborFinset y) ∩ B).card : ℝ) ≤ (((G.neighborFinset y) ∩ A).card : ℝ) := by
      exact_mod_cast h2
    have hcardR : (((G.neighborFinset y) ∩ T).card : ℝ) =
        (((G.neighborFinset y) ∩ A).card : ℝ) + (((G.neighborFinset y) ∩ B).card : ℝ) := by
      exact_mod_cast hcard_T
    linarith
  have hAB_ne : A.Nonempty ∧ B.Nonempty := by
    obtain ⟨t, ht⟩ := hT
    rw [← hAB_T, Finset.mem_union] at ht
    rcases ht with htA | htB
    · have hpos : 0 < ((G.neighborFinset t) ∩ B).card := by
        have := hA_half t htA
        have : (0 : ℝ) < (((G.neighborFinset t) ∩ B).card : ℝ) := by linarith
        exact_mod_cast this
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      have hyB : y ∈ B := (Finset.mem_inter.mp hy).2
      exact ⟨⟨t, htA⟩, ⟨y, hyB⟩⟩
    · have hpos : 0 < ((G.neighborFinset t) ∩ A).card := by
        have := hB_half t htB
        have : (0 : ℝ) < (((G.neighborFinset t) ∩ A).card : ℝ) := by linarith
        exact_mod_cast this
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      have hxA : x ∈ A := (Finset.mem_inter.mp hx).2
      exact ⟨⟨x, hxA⟩, ⟨t, htB⟩⟩
  have hcard_sum : A.card + B.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  by_cases hle : A.card ≤ B.card
  · exact ⟨A, B, hdisj, hAB_ne.1, hAB_ne.2, hle, hcard_sum, hA_half, hB_half⟩
  · refine ⟨B, A, hdisj.symm, hAB_ne.2, hAB_ne.1, ?_, ?_, hB_half, hA_half⟩
    · omega
    · omega

end MinDegAndCut

section BadPairsBound

lemma double_count_common_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A S : Finset V) :
    ∑ v ∈ S, ∑ b ∈ S, (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card) =
      ∑ a ∈ A, ((G.neighborFinset a ∩ S).card) ^ 2 := by
  have hl : ∀ v b : V,
      ((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card =
        ∑ a ∈ A, if G.Adj a v ∧ G.Adj a b then 1 else 0 := by
    intro v b
    have hfilt : (G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A) =
        A.filter (fun a => G.Adj a v ∧ G.Adj a b) := by
      ext a
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hav, haA⟩, ⟨hab, _⟩⟩
        exact ⟨haA, hav.symm, hab.symm⟩
      · rintro ⟨haA, hav, hab⟩
        exact ⟨⟨hav.symm, haA⟩, ⟨hab.symm, haA⟩⟩
    rw [hfilt, Finset.card_filter]
  simp_rw [hl]
  calc
    ∑ v ∈ S, ∑ b ∈ S, ∑ a ∈ A, (if G.Adj a v ∧ G.Adj a b then 1 else 0)
        = ∑ v ∈ S, ∑ a ∈ A, ∑ b ∈ S, (if G.Adj a v ∧ G.Adj a b then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a ∈ A, ∑ v ∈ S, ∑ b ∈ S, (if G.Adj a v ∧ G.Adj a b then 1 else 0) :=
          Finset.sum_comm
    _ = ∑ a ∈ A, ((G.neighborFinset a ∩ S).card) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hmul : ∑ v ∈ S, ∑ b ∈ S, (if G.Adj a v ∧ G.Adj a b then 1 else 0) =
              (∑ v ∈ S, if G.Adj a v then 1 else 0) * (∑ b ∈ S, if G.Adj a b then 1 else 0) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hv : G.Adj a v <;> by_cases hb : G.Adj a b <;> simp [hv, hb]
          rw [hmul, ← sq]
          have hc : (G.neighborFinset a ∩ S).card = ∑ v ∈ S, if G.Adj a v then 1 else 0 := by
            have hf : G.neighborFinset a ∩ S = S.filter (fun v => G.Adj a v) := by
              ext v
              simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
              tauto
            rw [hf, Finset.card_filter]
          rw [hc]

lemma sbad_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    {δ : ℝ} (hδ : 0 < δ) (hn : 0 < (Fintype.card V : ℝ))
    (hA_le : A.card ≤ Fintype.card V)
    (hB_deg : ∀ y ∈ B, (1 / 4 : ℝ) * δ * (Fintype.card V : ℝ) < (((G.neighborFinset y) ∩ A).card : ℝ))
    (u₁ u₂ : V) :
    let n := (Fintype.card V : ℝ)
    let D := (1 / 32 : ℝ) * δ ^ 2 * n
    let C := (G.neighborFinset u₁ ∩ B) ∩ (G.neighborFinset u₂ ∩ B)
    let S := C.filter (fun v =>
      (C.filter (fun b => D ≤ (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ))).card < 4)
    (S.card : ℝ) ≤ 24 / δ := by
  classical
  intro n D C S
  by_cases hSne : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty, Nat.cast_zero]
    positivity
  have hSB : S ⊆ B := by
    intro v hv
    have hvC : v ∈ C := (Finset.mem_filter.mp hv).1
    exact (Finset.mem_inter.mp (Finset.mem_inter.mp hvC).1).2
  let degB : V → ℕ := fun v => (G.neighborFinset v ∩ A).card
  let sumDeg : ℝ := ∑ v ∈ S, (degB v : ℝ)
  have hmin_deg : ∀ v ∈ S, (1 / 4 : ℝ) * δ * n < (degB v : ℝ) :=
    fun v hv => hB_deg v (hSB hv)
  have hS_lb : (S.card : ℝ) * ((1 / 4 : ℝ) * δ * n) ≤ sumDeg := by
    calc
      (S.card : ℝ) * ((1 / 4 : ℝ) * δ * n)
          = ∑ _ ∈ S, (1 / 4 : ℝ) * δ * n := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ S, (degB v : ℝ) := Finset.sum_le_sum fun v hv => (hmin_deg v hv).le
  have hS_pos : (0 : ℝ) < S.card := by
    exact_mod_cast hSne.card_pos
  have hsum_pos : 0 < sumDeg := by
    have h1 : 0 < (S.card : ℝ) * ((1 / 4 : ℝ) * δ * n) := by positivity
    linarith
  have hsum_eq : ∑ v ∈ S, degB v = ∑ a ∈ A, (G.neighborFinset a ∩ S).card := by
    simpa only [degB] using sum_inter_comm G S A
  have hCS : sumDeg ^ 2 ≤ (A.card : ℝ) *
      ∑ v ∈ S, ∑ b ∈ S, (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ) := by
    have hsum_cast : sumDeg = ∑ a ∈ A, ((G.neighborFinset a ∩ S).card : ℝ) := by
      dsimp only [sumDeg]
      exact_mod_cast hsum_eq
    rw [hsum_cast]
    have hsq := sq_sum_le_card_mul_sum_sq (s := A) (f := fun a => ((G.neighborFinset a ∩ S).card : ℝ))
    have hdc : ∑ a ∈ A, ((G.neighborFinset a ∩ S).card : ℝ) ^ 2 =
        ∑ v ∈ S, ∑ b ∈ S, (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ) := by
      exact_mod_cast (double_count_common_neighbors G A S).symm
    simpa only [hdc] using hsq
  have hCS_n : sumDeg ^ 2 ≤ n *
      ∑ v ∈ S, ∑ b ∈ S, (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ) := by
    have hAn : (A.card : ℝ) ≤ n := by
      dsimp only [n]
      exact_mod_cast hA_le
    have hsum_nn : 0 ≤ ∑ v ∈ S, ∑ b ∈ S,
        (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    nlinarith
  have hub_row : ∀ v ∈ S,
      ∑ b ∈ S, (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ) ≤
        3 * (degB v : ℝ) + (S.card : ℝ) * D := by
    intro v hv
    let Sh := S.filter (fun b => D ≤ (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ))
    let Sl := S.filter (fun b => ¬ D ≤ (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ))
    have hsplit : ∑ b ∈ S, (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ) =
        (∑ b ∈ Sh, (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ)) +
        (∑ b ∈ Sl, (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not S
        (fun b => D ≤ (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ))]
    rw [hsplit]
    have hSh_sub : Sh ⊆ C.filter (fun b =>
        D ≤ (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ)) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ C)
    have hvC_lt : (C.filter (fun b =>
        D ≤ (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ))).card < 4 :=
      (Finset.mem_filter.mp hv).2
    have hSh_card : Sh.card ≤ 3 := by
      have := Finset.card_le_card hSh_sub
      omega
    have hSh_sum : ∑ b ∈ Sh, (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ) ≤
        3 * (degB v : ℝ) := by
      calc
        ∑ b ∈ Sh, (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ)
            ≤ ∑ _ ∈ Sh, (degB v : ℝ) := by
              refine Finset.sum_le_sum fun b _ => ?_
              exact_mod_cast Finset.card_le_card Finset.inter_subset_left
        _ = (Sh.card : ℝ) * (degB v : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3 * (degB v : ℝ) := by
              gcongr
              exact_mod_cast hSh_card
    have hSl_card : Sl.card ≤ S.card := Finset.card_filter_le _ _
    have hSl_sum : ∑ b ∈ Sl, (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ) ≤
        (S.card : ℝ) * D := by
      have hDnn : 0 ≤ D := by positivity
      calc
        ∑ b ∈ Sl, (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ)
            ≤ ∑ _ ∈ Sl, D := by
              refine Finset.sum_le_sum fun b hb => ?_
              have := (Finset.mem_filter.mp hb).2
              linarith
        _ = (Sl.card : ℝ) * D := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (S.card : ℝ) * D := by
              gcongr
    linarith
  have hub_total : ∑ v ∈ S, ∑ b ∈ S,
      (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ) ≤
      3 * sumDeg + (S.card : ℝ) ^ 2 * D := by
    calc
      ∑ v ∈ S, ∑ b ∈ S, (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ)
          ≤ ∑ v ∈ S, (3 * (degB v : ℝ) + (S.card : ℝ) * D) := Finset.sum_le_sum hub_row
      _ = 3 * sumDeg + (S.card : ℝ) ^ 2 * D := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            ring
  have hS_le_sum : (S.card : ℝ) ≤ 4 * sumDeg / (δ * n) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hquad_D : (S.card : ℝ) ^ 2 * D ≤ sumDeg ^ 2 / (2 * n) := by
    have hn_ne : n ≠ 0 := hn.ne'
    have hS_sq : (S.card : ℝ) ^ 2 ≤ (4 * sumDeg / (δ * n)) ^ 2 := by
      gcongr
    have hDnn : 0 ≤ D := by positivity
    calc
      (S.card : ℝ) ^ 2 * D ≤ (4 * sumDeg / (δ * n)) ^ 2 * D := by gcongr
      _ = sumDeg ^ 2 / (2 * n) := by
            dsimp only [D]
            field_simp [hδ.ne', hn_ne]
            norm_num
  have hsum_quad : sumDeg ^ 2 ≤ n * (3 * sumDeg + sumDeg ^ 2 / (2 * n)) := by
    calc
      sumDeg ^ 2 ≤ n * ∑ v ∈ S, ∑ b ∈ S,
          (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ) := hCS_n
      _ ≤ n * (3 * sumDeg + (S.card : ℝ) ^ 2 * D) := by gcongr
      _ ≤ n * (3 * sumDeg + sumDeg ^ 2 / (2 * n)) := by gcongr
  have hsum_ub : sumDeg ≤ 6 * n := by
    have hn_ne : n ≠ 0 := hn.ne'
    have h1 : sumDeg ^ 2 ≤ 3 * n * sumDeg + sumDeg ^ 2 / 2 := by
      calc
        sumDeg ^ 2 ≤ n * (3 * sumDeg + sumDeg ^ 2 / (2 * n)) := hsum_quad
        _ = 3 * n * sumDeg + sumDeg ^ 2 / 2 := by field_simp [hn_ne]
    have h2 : sumDeg ^ 2 ≤ 6 * n * sumDeg := by linarith
    nlinarith
  have hS_ub : (S.card : ℝ) ≤ 24 / δ := by
    have hn_ne : n ≠ 0 := hn.ne'
    calc
      (S.card : ℝ) ≤ 4 * sumDeg / (δ * n) := hS_le_sum
      _ ≤ 4 * (6 * n) / (δ * n) := by gcongr
      _ = 24 / δ := by field_simp [hδ.ne', hn_ne]; norm_num
  exact hS_ub

end BadPairsBound

section ConstructSubgraph

lemma exists_good_bip_params {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {δ : ℝ} (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hG_edges : δ * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ))
    (hδ5n : (196608 : ℝ) ≤ δ ^ 5 * (Fintype.card V : ℝ)) :
    ∃ U' Y : Finset V, Disjoint U' Y ∧
      ((1 / 64 : ℝ) * δ ^ 2 * (Fintype.card V : ℝ) ^ 2 ≤
        ((bipGraph G U' Y).edgeSet.ncard : ℝ)) ∧
      (∀ y ∈ Y, (1 / 64 : ℝ) * δ ^ 2 * (Fintype.card V : ℝ) ≤
        (((G.neighborFinset y) ∩ U').card : ℝ)) ∧
      (∀ u ∈ U', ((U'.filter (fun u' => u' ≠ u ∧
        ((G.neighborFinset u ∩ G.neighborFinset u') ∩ Y).card < 4)).card : ℝ) <
        (1 / 128 : ℝ) * δ ^ 2 * (Fintype.card V : ℝ)) ∧
      (1 / 64 : ℝ) * δ ^ 2 * (Fintype.card V : ℝ) + 2 < (U'.card : ℝ) := by
  classical
  let n : ℝ := Fintype.card V
  have hn_pos : 0 < n := by
    by_contra hle
    have h0 : Fintype.card V = 0 := by
      have : n ≤ 0 := not_lt.mp hle
      have hn0 : (Fintype.card V : ℝ) = 0 := le_antisymm this (Nat.cast_nonneg _)
      exact_mod_cast hn0
    rw [h0, Nat.cast_zero, mul_zero] at hδ5n
    linarith
  have hc_pos : 0 < (1 / 2 : ℝ) * δ * n := by positivity
  have hm_gt : n * ((1 / 2 : ℝ) * δ * n) < (G.edgeFinset.card : ℝ) := by
    have : n * ((1 / 2 : ℝ) * δ * n) = (1 / 2 : ℝ) * (δ * n ^ 2) := by ring
    linarith [show 0 < δ * n ^ 2 from by positivity]
  obtain ⟨T, hT_ne, hT_deg⟩ := exists_min_deg_subset G hc_pos hm_gt
  obtain ⟨A, B, hdisj_AB, _, hB_ne, hA_le_B, hAB_le_n, hA_deg, hB_deg⟩ :=
    exists_bipartite_min_deg G hT_ne hc_pos hT_deg
  have hA_le_card : A.card ≤ Fintype.card V := by omega
  have hB_le_card : B.card ≤ Fintype.card V := by omega
  let D : ℝ := (1 / 32 : ℝ) * δ ^ 2 * n
  let Yfn : V → Finset V := fun v =>
    B.filter (fun b => D ≤ (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ))
  let BadPairs : V → Finset (V × V) := fun v =>
    ((G.neighborFinset v ∩ A) ×ˢ (G.neighborFinset v ∩ A)).filter
      (fun p => p.1 ≠ p.2 ∧ ((G.neighborFinset p.1 ∩ B) ∩ (G.neighborFinset p.2 ∩ B) ∩ Yfn v).card < 4)
  let APairs : Finset (V × V) := (A ×ˢ A).filter (fun p => p.1 ≠ p.2)
  let Sbad : V → V → Finset V := fun u₁ u₂ =>
    let C := (G.neighborFinset u₁ ∩ B) ∩ (G.neighborFinset u₂ ∩ B)
    C.filter (fun v =>
      (C.filter (fun b => D ≤ (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ))).card < 4)
  have hsum_bad : ∑ v ∈ B, (BadPairs v).card = ∑ p ∈ APairs, (Sbad p.1 p.2).card := by
    have hbij : ∀ v ∈ B, (BadPairs v).card =
        ∑ p ∈ APairs, (if v ∈ Sbad p.1 p.2 then 1 else 0) := by
      intro v hvB
      rw [← Finset.card_filter]
      congr 1
      ext p
      simp only [BadPairs, APairs, Sbad, Yfn, Finset.mem_filter, Finset.mem_product,
        SimpleGraph.mem_neighborFinset, Finset.mem_inter]
      constructor
      · rintro ⟨⟨⟨hvu1, hu1A⟩, ⟨hvu2, hu2A⟩⟩, hne, hlt⟩
        refine ⟨⟨⟨hu1A, hu2A⟩, hne⟩, ⟨⟨⟨hvu1.symm, hvB⟩, ⟨hvu2.symm, hvB⟩⟩, ?_⟩⟩
        convert hlt using 2
        ext b
        simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        tauto
      · rintro ⟨⟨⟨hu1A, hu2A⟩, hne⟩, ⟨⟨⟨hu1v, _⟩, ⟨hu2v, _⟩⟩, hlt⟩⟩
        refine ⟨⟨⟨hu1v.symm, hu1A⟩, ⟨hu2v.symm, hu2A⟩⟩, hne, ?_⟩
        convert hlt using 2
        ext b
        simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        tauto
    calc
      ∑ v ∈ B, (BadPairs v).card
          = ∑ v ∈ B, ∑ p ∈ APairs, (if v ∈ Sbad p.1 p.2 then 1 else 0) :=
            Finset.sum_congr rfl hbij
      _ = ∑ p ∈ APairs, ∑ v ∈ B, (if v ∈ Sbad p.1 p.2 then 1 else 0) := Finset.sum_comm
      _ = ∑ p ∈ APairs, (Sbad p.1 p.2).card := by
            refine Finset.sum_congr rfl fun p _ => ?_
            have hsub : Sbad p.1 p.2 ⊆ B := by
              intro v hv
              have hvC := (Finset.mem_filter.mp hv).1
              exact (Finset.mem_inter.mp (Finset.mem_inter.mp hvC).1).2
            rw [← Finset.card_filter]
            congr 1
            ext v
            simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
  obtain ⟨v, hvB, hv_min⟩ := Finset.exists_min_image B (fun w => (BadPairs w).card) hB_ne
  have hbad_v_ub : ((BadPairs v).card : ℝ) ≤ 24 * n / δ := by
    have h1 : (B.card : ℝ) * ((BadPairs v).card : ℝ) ≤ ∑ w ∈ B, ((BadPairs w).card : ℝ) := by
      calc
        (B.card : ℝ) * ((BadPairs v).card : ℝ)
            = ∑ _ ∈ B, ((BadPairs v).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ B, ((BadPairs w).card : ℝ) := by
              refine Finset.sum_le_sum fun w hw => ?_
              exact_mod_cast hv_min w hw
    have h2 : ∑ w ∈ B, ((BadPairs w).card : ℝ) = ∑ p ∈ APairs, ((Sbad p.1 p.2).card : ℝ) := by
      exact_mod_cast hsum_bad
    have hB_deg' : ∀ y ∈ B, (1 / 4 : ℝ) * δ * (Fintype.card V : ℝ) <
        (((G.neighborFinset y) ∩ A).card : ℝ) := by
      intro y hy
      dsimp only [n] at hB_deg
      linarith [hB_deg y hy]
    have h3 : ∑ p ∈ APairs, ((Sbad p.1 p.2).card : ℝ) ≤ (APairs.card : ℝ) * (24 / δ) := by
      calc
        ∑ p ∈ APairs, ((Sbad p.1 p.2).card : ℝ)
            ≤ ∑ _ ∈ APairs, (24 / δ) := by
              refine Finset.sum_le_sum fun p _ => ?_
              exact sbad_card_le G hδ hn_pos hA_le_card hB_deg' p.1 p.2
        _ = (APairs.card : ℝ) * (24 / δ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hAP_le : (APairs.card : ℝ) ≤ (A.card : ℝ) ^ 2 := by
      have : APairs.card ≤ (A ×ˢ A).card := Finset.card_filter_le _ _
      rw [Finset.card_product, ← sq] at this
      exact_mod_cast this
    have hB_pos : (0 : ℝ) < B.card := by exact_mod_cast hB_ne.card_pos
    have hA_le_BR : (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hA_le_B
    have hA_le_nR : (A.card : ℝ) ≤ n := by
      dsimp only [n]
      exact_mod_cast hA_le_card
    have h4 : (B.card : ℝ) * ((BadPairs v).card : ℝ) ≤ (B.card : ℝ) * (24 * n / δ) := by
      calc
        (B.card : ℝ) * ((BadPairs v).card : ℝ)
            ≤ (APairs.card : ℝ) * (24 / δ) := by linarith
        _ ≤ (A.card : ℝ) ^ 2 * (24 / δ) := by gcongr
        _ = (A.card : ℝ) * (A.card : ℝ) * (24 / δ) := by ring
        _ ≤ (B.card : ℝ) * n * (24 / δ) := by gcongr
        _ = (B.card : ℝ) * (24 * n / δ) := by ring
    exact le_of_mul_le_mul_left h4 hB_pos
  let U := G.neighborFinset v ∩ A
  let Y := Yfn v
  let Δ : ℝ := (1 / 128 : ℝ) * δ ^ 2 * n
  let badDeg : V → ℕ := fun u =>
    (U.filter (fun u' => u' ≠ u ∧
      ((G.neighborFinset u ∩ B) ∩ (G.neighborFinset u' ∩ B) ∩ Y).card < 4)).card
  have hsum_badDeg : ∑ u ∈ U, badDeg u = (BadPairs v).card := by
    have h1 : (BadPairs v).card = ∑ u ∈ U,
        (U.filter (fun u' => u ≠ u' ∧
          ((G.neighborFinset u ∩ B) ∩ (G.neighborFinset u' ∩ B) ∩ Y).card < 4)).card := by
      dsimp only [BadPairs, U, Y]
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_filter]
    rw [h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [badDeg]
    congr 1
    ext u'
    simp only [Finset.mem_filter, ne_eq]
    tauto
  let Ubad := U.filter (fun u => Δ ≤ (badDeg u : ℝ))
  let U' := U \ Ubad
  have hUbad_ub : (Ubad.card : ℝ) ≤ 3072 / δ ^ 3 := by
    have hΔ_pos : 0 < Δ := by positivity
    have h1 : (Ubad.card : ℝ) * Δ ≤ ∑ u ∈ Ubad, (badDeg u : ℝ) := by
      calc
        (Ubad.card : ℝ) * Δ = ∑ _ ∈ Ubad, Δ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ Ubad, (badDeg u : ℝ) := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
    have h2 : ∑ u ∈ Ubad, (badDeg u : ℝ) ≤ ∑ u ∈ U, (badDeg u : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ U) fun _ _ _ => ?_
      positivity
    have h3 : ∑ u ∈ U, (badDeg u : ℝ) ≤ 24 * n / δ := by
      have : (∑ u ∈ U, (badDeg u : ℝ)) = ((BadPairs v).card : ℝ) := by exact_mod_cast hsum_badDeg
      linarith
    calc
      (Ubad.card : ℝ) ≤ (24 * n / δ) / Δ := (le_div_iff₀ hΔ_pos).mpr (by linarith)
      _ = 3072 / δ ^ 3 := by
            dsimp only [Δ]
            field_simp [hδ.ne', hn_pos.ne']
            ring
  have hUbad_le_D2 : (Ubad.card : ℝ) ≤ (1 / 64 : ℝ) * δ ^ 2 * n := by
    have h1 : (3072 : ℝ) / δ ^ 3 ≤ (1 / 64 : ℝ) * δ ^ 2 * n := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hUbad_edges_ub : (Ubad.card : ℝ) * n ≤ (1 / 64 : ℝ) * δ ^ 2 * n ^ 2 := by
    calc
      (Ubad.card : ℝ) * n ≤ ((1 / 64 : ℝ) * δ ^ 2 * n) * n := by gcongr
      _ = (1 / 64 : ℝ) * δ ^ 2 * n ^ 2 := by ring
  have hdisj_U'Y : Disjoint U' Y := by
    refine hdisj_AB.mono ?_ (Finset.filter_subset _ B)
    exact Finset.sdiff_subset.trans Finset.inter_subset_right
  have hU_card : (1 / 4 : ℝ) * δ * n < (U.card : ℝ) := by linarith [hB_deg v hvB]
  have hU'_edges : (1 / 64 : ℝ) * δ ^ 2 * n ^ 2 ≤ ((bipGraph G U' Y).edgeSet.ncard : ℝ) := by
    have hdisj_UY : Disjoint U Y := hdisj_AB.mono Finset.inter_subset_right (Finset.filter_subset _ B)
    have heUB : (1 / 16 : ℝ) * δ ^ 2 * n ^ 2 ≤
        (∑ u ∈ U, ((G.neighborFinset u) ∩ B).card : ℝ) := by
      have h1 : ∑ u ∈ U, (((G.neighborFinset u) ∩ B).card : ℝ) ≥
          (U.card : ℝ) * ((1 / 4 : ℝ) * δ * n) := by
        calc
          (U.card : ℝ) * ((1 / 4 : ℝ) * δ * n)
              = ∑ _ ∈ U, (1 / 4 : ℝ) * δ * n := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ U, (((G.neighborFinset u) ∩ B).card : ℝ) := by
                refine Finset.sum_le_sum fun u hu => ?_
                linarith [hA_deg u (Finset.mem_inter.mp hu).2]
      have h2 : (1 / 16 : ℝ) * δ ^ 2 * n ^ 2 ≤ (U.card : ℝ) * ((1 / 4 : ℝ) * δ * n) := by
        have : (1 / 16 : ℝ) * δ ^ 2 * n ^ 2 = ((1 / 4 : ℝ) * δ * n) * ((1 / 4 : ℝ) * δ * n) := by ring
        rw [this]
        gcongr
      push_cast at h1 ⊢
      linarith
    have heUB_split : ∑ u ∈ U, ((G.neighborFinset u) ∩ B).card =
        (∑ b ∈ Y, ((G.neighborFinset b) ∩ U).card) +
        (∑ b ∈ B \ Y, ((G.neighborFinset b) ∩ U).card) := by
      rw [sum_inter_comm G U B]
      have hBY : B = Y ∪ (B \ Y) := (Finset.union_sdiff_of_subset (Finset.filter_subset _ B)).symm
      conv_lhs => rw [hBY]
      rw [Finset.sum_union disjoint_sdiff_self_right]
    have heU_BY_ub : (∑ b ∈ B \ Y, (((G.neighborFinset b) ∩ U).card : ℝ)) ≤
        (1 / 32 : ℝ) * δ ^ 2 * n ^ 2 := by
      have hBdiff_le : ((B \ Y).card : ℝ) ≤ n := by
        have : (B \ Y).card ≤ B.card := Finset.card_le_card Finset.sdiff_subset
        dsimp only [n]
        exact_mod_cast (this.trans hB_le_card)
      calc
        ∑ b ∈ B \ Y, (((G.neighborFinset b) ∩ U).card : ℝ)
            ≤ ∑ _ ∈ B \ Y, D := by
              refine Finset.sum_le_sum fun b hb => ?_
              have hnotY : b ∉ Y := (Finset.mem_sdiff.mp hb).2
              have hbB : b ∈ B := (Finset.mem_sdiff.mp hb).1
              have hnotD : ¬ D ≤ (((G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A)).card : ℝ) := by
                intro hle
                exact hnotY (Finset.mem_filter.mpr ⟨hbB, hle⟩)
              have heq : (G.neighborFinset v ∩ A) ∩ (G.neighborFinset b ∩ A) =
                  (G.neighborFinset b) ∩ U := by
                ext a
                simp only [U, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
                tauto
              rw [heq] at hnotD
              linarith
        _ = ((B \ Y).card : ℝ) * D := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ n * D := by gcongr
        _ = (1 / 32 : ℝ) * δ ^ 2 * n ^ 2 := by dsimp only [D]; ring
    have heUY : (1 / 32 : ℝ) * δ ^ 2 * n ^ 2 ≤
        ∑ b ∈ Y, (((G.neighborFinset b) ∩ U).card : ℝ) := by
      have heqs : (∑ u ∈ U, (((G.neighborFinset u) ∩ B).card : ℝ)) =
          (∑ b ∈ Y, (((G.neighborFinset b) ∩ U).card : ℝ)) +
          (∑ b ∈ B \ Y, (((G.neighborFinset b) ∩ U).card : ℝ)) := by
        exact_mod_cast heUB_split
      linarith
    have heUY_eq : ∑ b ∈ Y, ((G.neighborFinset b) ∩ U).card =
        (∑ u ∈ U', ((G.neighborFinset u) ∩ Y).card) +
        (∑ u ∈ Ubad, ((G.neighborFinset u) ∩ Y).card) := by
      rw [← sum_inter_comm G U Y]
      have hU_split : U = U' ∪ Ubad := (Finset.sdiff_union_of_subset (Finset.filter_subset _ U)).symm
      conv_lhs => rw [hU_split]
      rw [Finset.sum_union disjoint_sdiff_self_left]
    have heUbadY_ub : ∑ u ∈ Ubad, (((G.neighborFinset u) ∩ Y).card : ℝ) ≤
        (1 / 64 : ℝ) * δ ^ 2 * n ^ 2 := by
      calc
        ∑ u ∈ Ubad, (((G.neighborFinset u) ∩ Y).card : ℝ)
            ≤ ∑ _ ∈ Ubad, n := by
              refine Finset.sum_le_sum fun u _ => ?_
              have : ((G.neighborFinset u) ∩ Y).card ≤ B.card :=
                (Finset.card_le_card Finset.inter_subset_right).trans
                  (Finset.card_le_card (Finset.filter_subset _ B))
              dsimp only [n]
              exact_mod_cast (this.trans hB_le_card)
        _ = (Ubad.card : ℝ) * n := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (1 / 64 : ℝ) * δ ^ 2 * n ^ 2 := hUbad_edges_ub
    have hncard := bipGraph_edgeSet_ncard G hdisj_U'Y
    rw [hncard]
    have heqs2 : (∑ b ∈ Y, (((G.neighborFinset b) ∩ U).card : ℝ)) =
        (∑ u ∈ U', (((G.neighborFinset u) ∩ Y).card : ℝ)) +
        (∑ u ∈ Ubad, (((G.neighborFinset u) ∩ Y).card : ℝ)) := by
      exact_mod_cast heUY_eq
    have hgoal : (1 / 64 : ℝ) * δ ^ 2 * n ^ 2 ≤
        ∑ u ∈ U', (((G.neighborFinset u) ∩ Y).card : ℝ) := by linarith
    exact_mod_cast hgoal
  refine ⟨U', Y, hdisj_U'Y, hU'_edges, ?_, ?_, ?_⟩
  · intro y hy
    have hD_le : D ≤ (((G.neighborFinset y) ∩ U).card : ℝ) := by
      have hyD := (Finset.mem_filter.mp hy).2
      have heq : (G.neighborFinset v ∩ A) ∩ (G.neighborFinset y ∩ A) =
          (G.neighborFinset y) ∩ U := by
        ext a
        simp only [U, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        tauto
      rwa [← heq]
    have hsub : (G.neighborFinset y ∩ U) ⊆ (G.neighborFinset y ∩ U') ∪ Ubad := by
      intro u hu
      dsimp only [U']
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hu ⊢
      by_cases hub : u ∈ Ubad
      · exact Or.inr hub
      · exact Or.inl ⟨hu.1, hu.2, hub⟩
    have hcard_le : ((G.neighborFinset y ∩ U).card : ℝ) ≤
        ((G.neighborFinset y ∩ U').card : ℝ) + (Ubad.card : ℝ) := by
      have : (G.neighborFinset y ∩ U).card ≤ (G.neighborFinset y ∩ U').card + Ubad.card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      exact_mod_cast this
    dsimp only [D] at hD_le
    linarith
  · intro u hu
    have huU : u ∈ U := (Finset.mem_sdiff.mp hu).1
    have hu_nbad : u ∉ Ubad := (Finset.mem_sdiff.mp hu).2
    have hlt_badDeg : (badDeg u : ℝ) < Δ := by
      by_contra hge
      push_neg at hge
      exact hu_nbad (Finset.mem_filter.mpr ⟨huU, hge⟩)
    have hsub : U'.filter (fun u' => u' ≠ u ∧
        ((G.neighborFinset u ∩ G.neighborFinset u') ∩ Y).card < 4) ⊆
        U.filter (fun u' => u' ≠ u ∧
          ((G.neighborFinset u ∩ B) ∩ (G.neighborFinset u' ∩ B) ∩ Y).card < 4) := by
      intro u' hu'
      dsimp only [U'] at hu'
      simp only [Finset.mem_filter, Finset.mem_sdiff] at hu' ⊢
      refine ⟨hu'.1.1, hu'.2.1, ?_⟩
      convert hu'.2.2 using 2
      ext y
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      have hYB : Y ⊆ B := Finset.filter_subset _ B
      constructor
      · intro h
        exact ⟨⟨h.1.1.1, h.1.2.1⟩, h.2⟩
      · intro h
        have hyB := hYB h.2
        exact ⟨⟨⟨h.1.1, hyB⟩, ⟨h.1.2, hyB⟩⟩, h.2⟩
    have hcard_le : ((U'.filter (fun u' => u' ≠ u ∧
        ((G.neighborFinset u ∩ G.neighborFinset u') ∩ Y).card < 4)).card : ℝ) ≤ (badDeg u : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    dsimp only [Δ, n] at hlt_badDeg
    linarith
  · have hU_sub : U.card ≤ U'.card + Ubad.card := by
      have : U = U' ∪ Ubad := (Finset.sdiff_union_of_subset (Finset.filter_subset _ U)).symm
      rw [this]
      exact Finset.card_union_le _ _
    have hU_subR : (U.card : ℝ) ≤ (U'.card : ℝ) + (Ubad.card : ℝ) := by exact_mod_cast hU_sub
    have hδ2n : (196608 : ℝ) ≤ δ ^ 2 * n := by
      have h1 : δ ^ 5 * n ≤ δ ^ 2 * n := by
        have hδ3 : δ ^ 3 ≤ 1 := by
          have : δ ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hδ.le hδ_half 3
          linarith
        nlinarith [show 0 ≤ δ ^ 2 * n from by positivity]
      linarith
    have hδn : (196608 : ℝ) ≤ δ * n := by
      have h1 : δ ^ 2 * n ≤ δ * n := by
        nlinarith [show 0 ≤ δ * n from by positivity]
      linarith
    have hδ2_le_δ : δ ^ 2 * n ≤ (1 / 2 : ℝ) * δ * n := by
      have : δ ^ 2 * n = δ * (δ * n) := by ring
      rw [this]
      nlinarith [show 0 ≤ δ * n from by positivity]
    linarith

end ConstructSubgraph

section CycleConnectivity

lemma bipGraph_cycle_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U' Y : Finset V}
    (hdisj : Disjoint U' Y) {T : ℝ} (hT : (6 : ℝ) < T)
    (hY : ∀ y ∈ Y, T ≤ (((G.neighborFinset y) ∩ U').card : ℝ))
    (hU : ∀ u ∈ U', ((U'.filter (fun u' => u' ≠ u ∧
      ((G.neighborFinset u ∩ G.neighborFinset u') ∩ Y).card < 4)).card : ℝ) < T / 2)
    (hU_card : T + 2 < (U'.card : ℝ)) :
    CycleConnected (bipGraph G U' Y) 8 ∧ AdjacentCycleConnected (bipGraph G U' Y) 6 := by
  classical
  let H := bipGraph G U' Y
  have hmem_edge : ∀ e ∈ H.edgeSet, ∃ u ∈ U', ∃ y ∈ Y, G.Adj u y ∧ e = s(u, y) := by
    intro e he
    rcases e with ⟨a, b⟩
    rw [SimpleGraph.mem_edgeSet] at he
    dsimp only [H] at he
    rw [bipGraph_adj] at he
    rcases he.2 with ⟨haU, hbY⟩ | ⟨haY, hbU⟩
    · exact ⟨a, haU, b, hbY, he.1, rfl⟩
    · exact ⟨b, hbU, a, haY, he.1.symm, Sym2.eq_swap⟩
  have hAdj : ∀ {u y}, u ∈ U' → y ∈ Y → G.Adj u y → H.Adj u y := by
    intro u y hu hy hadj
    dsimp only [H]
    rw [bipGraph_adj]
    exact ⟨hadj, Or.inl ⟨hu, hy⟩⟩
  have hAdj' : ∀ {u y}, u ∈ U' → y ∈ Y → G.Adj u y → H.Adj y u :=
    fun hu hy hadj => (hAdj hu hy hadj).symm
  have hne_UY : ∀ {u y}, u ∈ U' → y ∈ Y → u ≠ y :=
    fun hu hy heq => Finset.disjoint_left.mp hdisj hu (heq ▸ hy)
  let badSet : V → Finset V := fun u =>
    U'.filter (fun u' => u' ≠ u ∧ ((G.neighborFinset u ∩ G.neighborFinset u') ∩ Y).card < 4)
  have hchoose_good_neighbor : ∀ (y : V) (hy : y ∈ Y) (u : V) (hu : u ∈ U')
      (F : Finset V) (hF : F.card ≤ 3),
      ∃ u' ∈ (G.neighborFinset y ∩ U') \ F, u' ∉ badSet u := by
    intro y hy u hu F hF
    let S := (G.neighborFinset y ∩ U') \ F
    have hS_not_sub : ¬ S ⊆ badSet u := by
      intro hsub
      have h1 : S.card ≤ (badSet u).card := Finset.card_le_card hsub
      have h2 : (G.neighborFinset y ∩ U').card ≤ S.card + F.card := by
        have : G.neighborFinset y ∩ U' ⊆ S ∪ F := by
          intro w hw
          by_cases hwF : w ∈ F
          · exact Finset.mem_union_right _ hwF
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hwF⟩)
        exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
      have h1R : (S.card : ℝ) ≤ ((badSet u).card : ℝ) := by exact_mod_cast h1
      have h2R : ((G.neighborFinset y ∩ U').card : ℝ) ≤ (S.card : ℝ) + (F.card : ℝ) := by exact_mod_cast h2
      have hFR : (F.card : ℝ) ≤ 3 := by exact_mod_cast hF
      have hY_y := hY y hy
      have hU_u := hU u hu
      linarith
    rw [Finset.not_subset] at hS_not_sub
    exact hS_not_sub
  have hchoose_common_Y : ∀ u₁ u₂ : V, u₁ ∈ U' → u₂ ∈ U' → u₁ ≠ u₂ → u₂ ∉ badSet u₁ →
      ∀ F : Finset V, F.card ≤ 3 → ∃ y ∈ ((G.neighborFinset u₁ ∩ G.neighborFinset u₂) ∩ Y) \ F, True := by
    intro u₁ u₂ _ hu₂ hne hnb F hF
    have hge4 : 4 ≤ ((G.neighborFinset u₁ ∩ G.neighborFinset u₂) ∩ Y).card := by
      by_contra hlt
      push_neg at hlt
      exact hnb (Finset.mem_filter.mpr ⟨hu₂, hne.symm, hlt⟩)
    have hle_sdiff : ((G.neighborFinset u₁ ∩ G.neighborFinset u₂) ∩ Y).card ≤
        (((G.neighborFinset u₁ ∩ G.neighborFinset u₂) ∩ Y) \ F).card + F.card := by
      have : (G.neighborFinset u₁ ∩ G.neighborFinset u₂) ∩ Y ⊆
          (((G.neighborFinset u₁ ∩ G.neighborFinset u₂) ∩ Y) \ F) ∪ F := by
        intro w hw
        by_cases hwF : w ∈ F
        · exact Finset.mem_union_right _ hwF
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hwF⟩)
      exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    have hpos : 0 < (((G.neighborFinset u₁ ∩ G.neighborFinset u₂) ∩ Y) \ F).card := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    exact ⟨y, hy, trivial⟩
  have hcase_y_eq : ∀ {u₁ u₂ y : V}, u₁ ∈ U' → u₂ ∈ U' → y ∈ Y → u₁ ≠ u₂ →
      G.Adj u₁ y → G.Adj u₂ y → OnShortCycle H 6 s(u₁, y) s(u₂, y) := by
    intro u₁ u₂ y hu₁ hu₂ hy hne hadj1 hadj2
    by_cases hgood : u₂ ∉ badSet u₁
    · obtain ⟨y', hy', _⟩ := hchoose_common_Y u₁ u₂ hu₁ hu₂ hne hgood {y} (by simp)
      simp only [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        Finset.mem_singleton] at hy'
      rcases hy' with ⟨⟨⟨hy'1, hy'2⟩, hy'Y⟩, hy'ne⟩
      obtain ⟨p, hcyc, hlen, hedg⟩ := cycle4
        (hAdj hu₁ hy hadj1) (hAdj' hu₂ hy hadj2) (hAdj hu₂ hy'Y hy'2) (hAdj' hu₁ hy'Y hy'1)
        hne (Ne.symm hy'ne)
      refine ⟨u₁, p, hcyc, ?_, ?_, ?_, ?_⟩
      · rw [hlen]; exact ⟨2, rfl⟩
      · omega
      · rw [hedg]; simp
      · rw [hedg]; simp [Sym2.eq_swap]
    · push_neg at hgood
      have hbad_exists : ∃ u' ∈ U', u' ∉ ({u₁, u₂} : Finset V) ∧ u' ∉ badSet u₁ ∧ u' ∉ badSet u₂ := by
        by_contra hnone
        push_neg at hnone
        have hsub : U' ⊆ {u₁, u₂} ∪ badSet u₁ ∪ badSet u₂ := by
          intro u' hu'
          by_cases hF : u' ∈ ({u₁, u₂} : Finset V)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hF)
          · by_cases hb1 : u' ∈ badSet u₁
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb1)
            · exact Finset.mem_union_right _ (hnone u' hu' hF hb1)
        have hcard1 : U'.card ≤ ({u₁, u₂} : Finset V).card + (badSet u₁).card + (badSet u₂).card := by
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_union_le (({u₁, u₂} : Finset V) ∪ badSet u₁) (badSet u₂)
          have h3 := Finset.card_union_le ({u₁, u₂} : Finset V) (badSet u₁)
          omega
        have hcard2 : ({u₁, u₂} : Finset V).card ≤ 2 := Finset.card_le_two
        have h1R : (U'.card : ℝ) ≤ 2 + ((badSet u₁).card : ℝ) + ((badSet u₂).card : ℝ) := by
          have : U'.card ≤ 2 + (badSet u₁).card + (badSet u₂).card := by omega
          exact_mod_cast this
        have hb1 := hU u₁ hu₁
        have hb2 := hU u₂ hu₂
        linarith
      obtain ⟨u', hu', hu'ne, hnb1, hnb2⟩ := hbad_exists
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu'ne
      obtain ⟨y', hy', _⟩ := hchoose_common_Y u₁ u' hu₁ hu' (Ne.symm hu'ne.1) hnb1 {y} (by simp)
      simp only [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        Finset.mem_singleton] at hy'
      rcases hy' with ⟨⟨⟨hy'1, hy'u'⟩, hy'Y⟩, hy'ne⟩
      obtain ⟨y'', hy'', _⟩ := hchoose_common_Y u₂ u' hu₂ hu' (Ne.symm hu'ne.2) hnb2 {y, y'}
        (Finset.card_le_two.trans (by omega))
      simp only [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        Finset.mem_insert, Finset.mem_singleton, not_or] at hy''
      rcases hy'' with ⟨⟨⟨hy''2, hy''u'⟩, hy''Y⟩, hy''ne1, hy''ne2⟩
      obtain ⟨p, hcyc, hlen, hedg⟩ := cycle6
        (hAdj hu₁ hy hadj1) (hAdj' hu₂ hy hadj2) (hAdj hu₂ hy''Y hy''2)
        (hAdj' hu' hy''Y hy''u') (hAdj hu' hy'Y hy'u') (hAdj' hu₁ hy'Y hy'1)
        hne (hne_UY hu₁ hy''Y) (Ne.symm hu'ne.1)
        (Ne.symm hy''ne1) (hne_UY hu' hy).symm (Ne.symm hy'ne)
        (Ne.symm hu'ne.2) (hne_UY hu₂ hy'Y) hy''ne2
      refine ⟨u₁, p, hcyc, ?_, ?_, ?_, ?_⟩
      · rw [hlen]; exact ⟨3, rfl⟩
      · omega
      · rw [hedg]; simp
      · rw [hedg]; simp [Sym2.eq_swap]
  have hcase_u_eq : ∀ {u y₁ y₂ : V}, u ∈ U' → y₁ ∈ Y → y₂ ∈ Y → y₁ ≠ y₂ →
      G.Adj u y₁ → G.Adj u y₂ → OnShortCycle H 6 s(u, y₁) s(u, y₂) := by
    intro u y₁ y₂ hu hy₁ hy₂ hne hadj1 hadj2
    have hS1_pos : 0 < ((G.neighborFinset y₁ ∩ U') \ {u}).card := by
      have hsub : (G.neighborFinset y₁ ∩ U').card ≤ ((G.neighborFinset y₁ ∩ U') \ {u}).card + 1 := by
        have : G.neighborFinset y₁ ∩ U' ⊆ ((G.neighborFinset y₁ ∩ U') \ {u}) ∪ {u} := by
          intro w hw
          by_cases hwu : w ∈ ({u} : Finset V)
          · exact Finset.mem_union_right _ hwu
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hwu⟩)
        simpa using (Finset.card_le_card this).trans (Finset.card_union_le _ _)
      have hY1 : T ≤ ((G.neighborFinset y₁ ∩ U').card : ℝ) := hY y₁ hy₁
      have : (3 : ℝ) < ((G.neighborFinset y₁ ∩ U').card : ℝ) := by linarith
      have : 3 < (G.neighborFinset y₁ ∩ U').card := by exact_mod_cast this
      omega
    obtain ⟨u₁', hu₁'⟩ := Finset.card_pos.mp hS1_pos
    simp only [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
      Finset.mem_singleton] at hu₁'
    rcases hu₁' with ⟨⟨hu₁'y₁, hu₁'U⟩, hu₁'ne⟩
    by_cases hadj_u1'y2 : G.Adj u₁' y₂
    · obtain ⟨p, hcyc, hlen, hedg⟩ := cycle4
        (hAdj hu hy₁ hadj1) (hAdj' hu₁'U hy₁ hu₁'y₁.symm)
        (hAdj hu₁'U hy₂ hadj_u1'y2) (hAdj' hu hy₂ hadj2)
        (Ne.symm hu₁'ne) hne
      refine ⟨u, p, hcyc, ?_, ?_, ?_, ?_⟩
      · rw [hlen]; exact ⟨2, rfl⟩
      · omega
      · rw [hedg]; simp
      · rw [hedg]; simp [Sym2.eq_swap]
    · obtain ⟨u₂', hu₂', hnb⟩ := hchoose_good_neighbor y₂ hy₂ u₁' hu₁'U {u} (by simp)
      simp only [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        Finset.mem_singleton] at hu₂'
      rcases hu₂' with ⟨⟨hu₂'y₂, hu₂'U⟩, hu₂'ne⟩
      have hu12_ne : u₁' ≠ u₂' := fun heq => hadj_u1'y2 (heq ▸ hu₂'y₂.symm)
      obtain ⟨y', hy', _⟩ := hchoose_common_Y u₁' u₂' hu₁'U hu₂'U hu12_ne hnb {y₁, y₂}
        (Finset.card_le_two.trans (by omega))
      simp only [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
      rcases hy' with ⟨⟨⟨hy'1, hy'2⟩, hy'Y⟩, hy'ne1, hy'ne2⟩
      obtain ⟨p, hcyc, hlen, hedg⟩ := cycle6
        (hAdj hu hy₁ hadj1) (hAdj' hu₁'U hy₁ hu₁'y₁.symm) (hAdj hu₁'U hy'Y hy'1)
        (hAdj' hu₂'U hy'Y hy'2) (hAdj hu₂'U hy₂ hu₂'y₂.symm) (hAdj' hu hy₂ hadj2)
        (Ne.symm hu₁'ne) (hne_UY hu hy'Y) (Ne.symm hu₂'ne)
        (Ne.symm hy'ne1) (hne_UY hu₂'U hy₁).symm hne
        hu12_ne (hne_UY hu₁'U hy₂) hy'ne2
      refine ⟨u, p, hcyc, ?_, ?_, ?_, ?_⟩
      · rw [hlen]; exact ⟨3, rfl⟩
      · omega
      · rw [hedg]; simp
      · rw [hedg]; simp [Sym2.eq_swap]
  have hcase_disj : ∀ {u₁ u₂ y₁ y₂ : V}, u₁ ∈ U' → u₂ ∈ U' → y₁ ∈ Y → y₂ ∈ Y →
      u₁ ≠ u₂ → y₁ ≠ y₂ → G.Adj u₁ y₁ → G.Adj u₂ y₂ →
      OnShortCycle H 8 s(u₁, y₁) s(u₂, y₂) := by
    intro u₁ u₂ y₁ y₂ hu₁ hu₂ hy₁ hy₂ hu_ne hy_ne hadj1 hadj2
    obtain ⟨u₁', hu₁', hnb1⟩ := hchoose_good_neighbor y₁ hy₁ u₂ hu₂ {u₁, u₂}
      (Finset.card_le_two.trans (by omega))
    simp only [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
      Finset.mem_insert, Finset.mem_singleton, not_or] at hu₁'
    rcases hu₁' with ⟨⟨hu₁'y₁, hu₁'U⟩, hu₁'ne1, hu₁'ne2⟩
    obtain ⟨u₂', hu₂', hnb2⟩ := hchoose_good_neighbor y₂ hy₂ u₁ hu₁ {u₁, u₂, u₁'}
      (Finset.card_le_three.trans (by omega))
    simp only [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
      Finset.mem_insert, Finset.mem_singleton, not_or] at hu₂'
    rcases hu₂' with ⟨⟨hu₂'y₂, hu₂'U⟩, hu₂'ne1, hu₂'ne2, hu₂'ne1'⟩
    obtain ⟨y', hy', _⟩ := hchoose_common_Y u₂ u₁' hu₂ hu₁'U (Ne.symm hu₁'ne2) hnb1 {y₁, y₂}
      (Finset.card_le_two.trans (by omega))
    simp only [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
      Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
    rcases hy' with ⟨⟨⟨hy'u2, hy'u1'⟩, hy'Y⟩, hy'ne1, hy'ne2⟩
    obtain ⟨y'', hy'', _⟩ := hchoose_common_Y u₁ u₂' hu₁ hu₂'U (Ne.symm hu₂'ne1) hnb2 {y₁, y₂, y'}
      (Finset.card_le_three.trans (by omega))
    simp only [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
      Finset.mem_insert, Finset.mem_singleton, not_or] at hy''
    rcases hy'' with ⟨⟨⟨hy''u1, hy''u2'⟩, hy''Y⟩, hy''ne1, hy''ne2, hy''ne'⟩
    obtain ⟨p, hcyc, hlen, hedg⟩ := cycle8
      (hAdj hu₁ hy₁ hadj1) (hAdj' hu₁'U hy₁ hu₁'y₁.symm)
      (hAdj hu₁'U hy'Y hy'u1') (hAdj' hu₂ hy'Y hy'u2)
      (hAdj hu₂ hy₂ hadj2) (hAdj' hu₂'U hy₂ hu₂'y₂.symm)
      (hAdj hu₂'U hy''Y hy''u2') (hAdj' hu₁ hy''Y hy''u1)
      (Ne.symm hu₁'ne1) (hne_UY hu₁ hy'Y) hu_ne (hne_UY hu₁ hy₂) (Ne.symm hu₂'ne1)
      (Ne.symm hy'ne1) (hne_UY hu₂ hy₁).symm hy_ne (hne_UY hu₂'U hy₁).symm (Ne.symm hy''ne1)
      hu₁'ne2 (hne_UY hu₁'U hy₂) (Ne.symm hu₂'ne1') (hne_UY hu₁'U hy''Y)
      hy'ne2 (hne_UY hu₂'U hy'Y).symm (Ne.symm hy''ne')
      (Ne.symm hu₂'ne2) (hne_UY hu₂ hy''Y) (Ne.symm hy''ne2)
    refine ⟨u₁, p, hcyc, ?_, ?_, ?_, ?_⟩
    · rw [hlen]; exact ⟨4, rfl⟩
    · omega
    · rw [hedg]; simp
    · rw [hedg]; simp
  have hOnShort6_to_8 : ∀ {e f}, OnShortCycle H 6 e f → OnShortCycle H 8 e f := by
    rintro e f ⟨v, p, hcyc, hev, hlen, he, hf⟩
    exact ⟨v, p, hcyc, hev, le_trans hlen (by decide), he, hf⟩
  refine ⟨?_, ?_⟩
  · intro e he f hf hne
    obtain ⟨u₁, hu₁, y₁, hy₁, hadj1, rfl⟩ := hmem_edge e he
    obtain ⟨u₂, hu₂, y₂, hy₂, hadj2, rfl⟩ := hmem_edge f hf
    by_cases hy : y₁ = y₂
    · subst hy
      have hu : u₁ ≠ u₂ := fun h => hne (by rw [h])
      exact hOnShort6_to_8 (hcase_y_eq hu₁ hu₂ hy₁ hu hadj1 hadj2)
    · by_cases hu : u₁ = u₂
      · subst hu
        exact hOnShort6_to_8 (hcase_u_eq hu₁ hy₁ hy₂ hy hadj1 hadj2)
      · exact hcase_disj hu₁ hu₂ hy₁ hy₂ hu hy hadj1 hadj2
  · intro e he f hf hne ⟨w, hwe, hwf⟩
    obtain ⟨u₁, hu₁, y₁, hy₁, hadj1, rfl⟩ := hmem_edge e he
    obtain ⟨u₂, hu₂, y₂, hy₂, hadj2, rfl⟩ := hmem_edge f hf
    simp only [Sym2.mem_iff] at hwe hwf
    rcases hwe with rfl | rfl <;> rcases hwf with h1 | h2
    · subst h1
      have hy : y₁ ≠ y₂ := fun h => hne (by rw [h])
      exact hcase_u_eq hu₁ hy₁ hy₂ hy hadj1 hadj2
    · exfalso; exact hne_UY hu₁ hy₂ h2
    · exfalso; exact hne_UY hu₂ hy₁ h1.symm
    · subst h2
      have hu : u₁ ≠ u₂ := fun h => hne (by rw [h])
      exact hcase_y_eq hu₁ hu₂ hy₁ hu hadj1 hadj2

end CycleConnectivity

end OMA.P_erdos_584_c2

theorem OMA.solution : type_of% @OMA.S_erdos_584_c2.main := by
  intro β hβ
  have hα : 0 < 1 - 5 * β := by linarith
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - 5 * β)) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hev_rpow : ∀ᶠ n : ℕ in atTop, (196608 : ℝ) ≤ (n : ℝ) ^ (1 - 5 * β) :=
    Filter.tendsto_atTop.mp htend 196608
  have hev_one : ∀ᶠ n : ℕ in atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  filter_upwards [hev_rpow, hev_one] with n hn_rpow hn1 G hG
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hcard_n : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hncard_eq : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  let δ : ℝ := density G
  have hG_pos : (0 : ℝ) < (G.edgeSet.ncard : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) ^ (2 - β) := Real.rpow_pos_of_pos hn_pos _
    linarith
  have hδ_pos : 0 < δ := by
    dsimp only [δ, density]
    positivity
  have hδ_half : δ ≤ 1 / 2 := by
    have hch : G.edgeFinset.card ≤ n.choose 2 := by
      simpa only [hcard_n] using G.card_edgeFinset_le_card_choose_two
    have h2 : 2 * G.edgeFinset.card ≤ n * n := by
      have hch2 : 2 * n.choose 2 ≤ n * (n - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_le _ 2
      have hnn : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      omega
    have h2R : 2 * (G.edgeSet.ncard : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [hncard_eq]
      have : (2 * G.edgeFinset.card : ℝ) ≤ (n * n : ℝ) := by exact_mod_cast h2
      linarith [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 from by ring]
    dsimp only [δ, density]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hG_edges : δ * (Fintype.card (Fin n) : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) := by
    rw [hcard_n, ← hncard_eq]
    dsimp only [δ, density]
    rw [div_mul_cancel₀ _ (by positivity)]
  have hδ_lb : (n : ℝ) ^ (-β) ≤ δ := by
    have hpow : (n : ℝ) ^ (2 - β) = (n : ℝ) ^ 2 * (n : ℝ) ^ (-β) := by
      rw [sub_eq_add_neg, Real.rpow_add hn_pos]
      congr 1
      exact Real.rpow_natCast (n : ℝ) 2
    dsimp only [δ, density]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hδ5n : (196608 : ℝ) ≤ δ ^ 5 * (Fintype.card (Fin n) : ℝ) := by
    rw [hcard_n]
    have hpow5 : ((n : ℝ) ^ (-β)) ^ 5 * (n : ℝ) = (n : ℝ) ^ (1 - 5 * β) := by
      calc
        ((n : ℝ) ^ (-β)) ^ 5 * (n : ℝ)
            = ((n : ℝ) ^ (-β)) ^ ((5 : ℕ) : ℝ) * (n : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_natCast, Real.rpow_one]
        _ = (n : ℝ) ^ ((-β) * 5) * (n : ℝ) ^ (1 : ℝ) := by
              rw [← Real.rpow_mul hn_pos.le]
              norm_num
        _ = (n : ℝ) ^ ((-β) * 5 + 1) := by
              rw [← Real.rpow_add hn_pos]
        _ = (n : ℝ) ^ (1 - 5 * β) := by ring_nf
    have hle5 : ((n : ℝ) ^ (-β)) ^ 5 * (n : ℝ) ≤ δ ^ 5 * (n : ℝ) := by
      gcongr
    linarith
  obtain ⟨U', Y, hdisj, hedges, hY, hU, hU_card⟩ :=
    OMA.P_erdos_584_c2.exists_good_bip_params G hδ_pos hδ_half hG_edges hδ5n
  rw [hcard_n] at hedges hY hU hU_card hδ5n
  have hδ2n_ge : (196608 : ℝ) ≤ δ ^ 2 * (n : ℝ) := by
    have hδ3 : δ ^ 3 ≤ 1 := by
      have : δ ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hδ_pos.le hδ_half 3
      linarith
    have : δ ^ 5 * (n : ℝ) ≤ δ ^ 2 * (n : ℝ) := by
      have h5 : δ ^ 5 * (n : ℝ) = δ ^ 3 * (δ ^ 2 * (n : ℝ)) := by ring
      rw [h5]
      nlinarith [show 0 ≤ δ ^ 2 * (n : ℝ) from by positivity]
    linarith
  have hT_gt : (6 : ℝ) < (1 / 64 : ℝ) * δ ^ 2 * (n : ℝ) := by linarith
  have hU' : ∀ u ∈ U', ((U'.filter (fun u' => u' ≠ u ∧
      ((G.neighborFinset u ∩ G.neighborFinset u') ∩ Y).card < 4)).card : ℝ) <
      ((1 / 64 : ℝ) * δ ^ 2 * (n : ℝ)) / 2 := by
    intro u hu
    linarith [hU u hu]
  obtain ⟨hcyc8, hadj6⟩ :=
    OMA.P_erdos_584_c2.bipGraph_cycle_connected G hdisj hT_gt hY hU' hU_card
  exact ⟨OMA.P_erdos_584_c2.bipGraph G U' Y,
    OMA.P_erdos_584_c2.bipGraph_le G U' Y, hedges, hcyc8, hadj6⟩
