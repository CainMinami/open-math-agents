import OMAStatements.S_erdos_149_c2
import Mathlib

namespace E149Pf
open OMA.S_erdos_149_c2 Finset

theorem greedy {α : Type} [Fintype α] [DecidableEq α] (R : α → α → Prop) [DecidableRel R]
    (hs : ∀ a b, R a b → R b a) (D : ℕ)
    (hD : ∀ a, (univ.filter (fun b => b ≠ a ∧ R a b)).card ≤ D) :
    ∃ c : α → Fin (D + 1), ∀ a b, a ≠ b → R a b → c a ≠ c b := by
  have key : ∀ s : Finset α, ∃ c : α → Fin (D + 1),
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → R a b → c a ≠ c b := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | insert a s ha ih =>
      obtain ⟨c, hc⟩ := ih
      have hcard : ((s.filter (fun b => R a b)).image c).card
          < (univ : Finset (Fin (D + 1))).card := by
        calc ((s.filter (fun b => R a b)).image c).card
            ≤ (s.filter (fun b => R a b)).card := card_image_le
          _ ≤ (univ.filter (fun b => b ≠ a ∧ R a b)).card := by
            apply card_le_card
            intro b hb
            simp only [mem_filter] at hb
            simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun h => ha (h ▸ hb.1), hb.2⟩
          _ ≤ D := hD a
          _ < (univ : Finset (Fin (D + 1))).card := by simp
      obtain ⟨col, -, hcol⟩ := exists_mem_notMem_of_card_lt_card hcard
      refine ⟨Function.update c a col, ?_⟩
      have hne : ∀ b ∈ s, b ≠ a := fun b hb h => ha (h ▸ hb)
      have hfree : ∀ b ∈ s, R a b → c b ≠ col := by
        intro b hb hR h
        exact hcol (mem_image.2 ⟨b, mem_filter.2 ⟨hb, hR⟩, h⟩)
      intro x hx y hy hxy hR
      rw [mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · rw [Function.update_self, Function.update_of_ne (hne y hy)]
        exact fun h => hfree y hy hR h.symm
      · rw [Function.update_self, Function.update_of_ne (hne x hx)]
        exact hfree x hx (hs _ _ hR)
      · rw [Function.update_of_ne (hne x hx), Function.update_of_ne (hne y hy)]
        exact hc x hx y hy hxy hR
  obtain ⟨c, hc⟩ := key univ
  exact ⟨c, fun a b hab hR => hc a (mem_univ a) b (mem_univ b) hab hR⟩

/-- Two edges conflict when an endpoint of one equals or is adjacent to an endpoint of the other. -/
def Conf {V : Type} (G : SimpleGraph V) (e f : G.edgeSet) : Prop :=
  ∃ v ∈ (e : Sym2 V), ∃ w ∈ (f : Sym2 V), v = w ∨ G.Adj v w

theorem conf_symm {V : Type} (G : SimpleGraph V) (e f : G.edgeSet) (h : Conf G e f) :
    Conf G f e := by
  obtain ⟨v, hv, w, hw, h⟩ := h
  exact ⟨w, hw, v, hv, h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩

/-- An edge through a neighbour `x` of `p`, other than `s(p, x)`, lies in the local family. -/
theorem mem_local {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p x : V) (hx : G.Adj p x) (f : Sym2 V) (hf : f ∈ G.edgeSet) (hxf : x ∈ f) (hne : f ≠ s(p, x)) :
    f ∈ (G.neighborFinset p).biUnion (fun y => (G.incidenceFinset y).erase s(p, y)) := by
  rw [mem_biUnion]
  refine ⟨x, (G.mem_neighborFinset p x).2 hx, ?_⟩
  rw [mem_erase, G.mem_incidenceFinset]
  exact ⟨hne, hf, hxf⟩

theorem local_card {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) (p : V) :
    ((G.neighborFinset p).biUnion (fun y => (G.incidenceFinset y).erase s(p, y))).card
      ≤ Δ * (Δ - 1) := by
  calc _ ≤ ∑ y ∈ G.neighborFinset p, ((G.incidenceFinset y).erase s(p, y)).card := card_biUnion_le
    _ ≤ ∑ _y ∈ G.neighborFinset p, (Δ - 1) := by
        apply sum_le_sum
        intro y hy
        have hmem : s(p, y) ∈ G.incidenceFinset y := by
          rw [G.mem_incidenceFinset]
          exact ⟨(G.mem_neighborFinset p y).1 hy, Sym2.mem_mk_right p y⟩
        rw [card_erase_of_mem hmem, G.card_incidenceFinset_eq_degree]
        exact Nat.sub_le_sub_right (hdeg y) 1
    _ = (G.neighborFinset p).card * (Δ - 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ Δ * (Δ - 1) := by
        rw [G.card_neighborFinset_eq_degree]
        exact Nat.mul_le_mul_right _ (hdeg p)

theorem conf_card {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) (e : G.edgeSet) [DecidablePred (Conf G e)] :
    (univ.filter (fun f : G.edgeSet => f ≠ e ∧ Conf G e f)).card ≤ 2 * Δ * (Δ - 1) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h u v =>
  have huv : G.Adj u v := (SimpleGraph.mem_edgeSet G).1 he
  set T := (G.neighborFinset u).biUnion (fun y => (G.incidenceFinset y).erase s(u, y)) ∪
    (G.neighborFinset v).biUnion (fun y => (G.incidenceFinset y).erase s(v, y)) with hT
  have hsub : ∀ f : Sym2 V, f ∈ G.edgeSet → f ≠ s(u, v) → u ∈ f ∨ v ∈ f → f ∈ T := by
    intro f hf hne huf
    rw [hT, mem_union]
    rcases huf with hu | hv
    · right
      exact mem_local G v u huv.symm f hf hu (by rw [Sym2.eq_swap]; exact hne)
    · left
      exact mem_local G u v huv f hf hv hne
  have hmaps : Set.MapsTo (fun f : G.edgeSet => (f : Sym2 V))
      (univ.filter (fun f : G.edgeSet => f ≠ ⟨s(u, v), he⟩ ∧ Conf G ⟨s(u, v), he⟩ f) : Set G.edgeSet)
      (T : Set (Sym2 V)) := by
    intro f hf
    simp only [coe_filter, mem_univ, true_and] at hf
    obtain ⟨hne, a, ha, w, hw, haw⟩ := hf
    have hne' : (f : Sym2 V) ≠ s(u, v) := fun h => hne (Subtype.ext h)
    have hfE : (f : Sym2 V) ∈ G.edgeSet := f.2
    simp only [mem_coe]
    rw [Sym2.mem_iff] at ha
    rcases haw with rfl | hadj
    · exact hsub f hfE hne' (ha.elim (fun h => Or.inl (h ▸ hw)) (fun h => Or.inr (h ▸ hw)))
    · rcases ha with rfl | rfl
      · by_cases hfe : (f : Sym2 V) = s(a, w)
        · exact hsub f hfE hne' (Or.inl (hfe ▸ Sym2.mem_mk_left a w))
        · rw [hT, mem_union]
          exact Or.inl (mem_local G a w hadj f hfE hw hfe)
      · by_cases hfe : (f : Sym2 V) = s(a, w)
        · exact hsub f hfE hne' (Or.inr (hfe ▸ Sym2.mem_mk_left a w))
        · rw [hT, mem_union]
          exact Or.inr (mem_local G a w hadj f hfE hw hfe)
  calc _ ≤ T.card := card_le_card_of_injOn _ hmaps (fun x _ y _ h => Subtype.ext h)
    _ ≤ _ := card_union_le _ _
    _ ≤ Δ * (Δ - 1) + Δ * (Δ - 1) := Nat.add_le_add (local_card G Δ hdeg u) (local_card G Δ hdeg v)
    _ = 2 * Δ * (Δ - 1) := by ring

theorem greedy_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (Δ : ℕ)
    (h : ∀ v : V, (G.neighborSet v).ncard ≤ Δ) : HasStrongEdgeColoring G (2 * Δ * (Δ - 1) + 1) := by
  classical
  have hdeg : ∀ v, G.degree v ≤ Δ := by
    intro v
    rw [← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset,
      ← Set.ncard_eq_toFinset_card']
    exact h v
  obtain ⟨c, hc⟩ := greedy (Conf G) (conf_symm G) (2 * Δ * (Δ - 1))
    (fun e => conf_card G Δ hdeg e)
  refine ⟨c, ?_⟩
  intro e f hef hcef v w hv hw
  by_contra hbad
  apply hc e f hef ⟨v, hv, w, hw, ?_⟩ hcef
  by_cases hvw : v = w
  · exact Or.inl hvw
  · exact Or.inr (by tauto)

theorem small {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (Δ : ℕ) (h2 : Δ ≤ 2)
    (h : ∀ v : V, (G.neighborSet v).ncard ≤ Δ) :
    ∃ k : ℕ, HasStrongEdgeColoring G k ∧ (k : ℝ) ≤ (5 / 4 : ℝ) * Δ ^ 2 := by
  interval_cases Δ
  · refine ⟨0, ?_, by norm_num⟩
    have hemp : IsEmpty G.edgeSet := by
      constructor
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | h u v =>
      have hu := h u
      have hv : v ∈ G.neighborSet u := (SimpleGraph.mem_edgeSet G).1 he
      have hpos : 0 < (G.neighborSet u).ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨v, hv⟩
      omega
    exact ⟨fun e => isEmptyElim e, fun e => isEmptyElim e⟩
  · exact ⟨_, greedy_bound G 1 h, by norm_num⟩
  · exact ⟨_, greedy_bound G 2 h, by norm_num⟩

theorem c5_edge (i : Fin 5) : s(i, i + 1) ∈ (SimpleGraph.cycleGraph 5).edgeSet := by
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.cycleGraph_adj]
  right
  simp

theorem c5_wit : ∀ i j : Fin 5, i ≠ j → ∃ v : Fin 5, (v = i ∨ v = i + 1) ∧
    ∃ w : Fin 5, (w = j ∨ w = j + 1) ∧ (v = w ∨ (SimpleGraph.cycleGraph 5).Adj v w) := by
  decide

theorem c5_ne : ∀ i j : Fin 5, i ≠ j → (s(i, i + 1) : Sym2 (Fin 5)) ≠ s(j, j + 1) := by
  decide

theorem c5_lower (k : ℕ) (hk : HasStrongEdgeColoring (SimpleGraph.cycleGraph 5) k) : 5 ≤ k := by
  obtain ⟨c, hc⟩ := hk
  let E : Fin 5 → (SimpleGraph.cycleGraph 5).edgeSet := fun i => ⟨s(i, i + 1), c5_edge i⟩
  have hinj : Function.Injective (fun i => c (E i)) := by
    intro i j hij
    by_contra hne
    have hE : E i ≠ E j := fun h => c5_ne i j hne (congrArg Subtype.val h)
    obtain ⟨v, hv, w, hw, hvw⟩ := c5_wit i j hne
    have hv' : v ∈ ((E i : (SimpleGraph.cycleGraph 5).edgeSet) : Sym2 (Fin 5)) := by
      show v ∈ s(i, i + 1)
      rw [Sym2.mem_iff]; exact hv
    have hw' : w ∈ ((E j : (SimpleGraph.cycleGraph 5).edgeSet) : Sym2 (Fin 5)) := by
      show w ∈ s(j, j + 1)
      rw [Sym2.mem_iff]; exact hw
    obtain ⟨h1, h2⟩ := hc (E i) (E j) hE hij v w hv' hw'
    exact hvw.elim h1 h2
  have := Fintype.card_le_of_injective _ hinj
  simpa using this

end E149Pf

theorem OMA.solution : type_of% @OMA.S_erdos_149_c2.main :=
  ⟨fun G Δ h => E149Pf.greedy_bound G Δ h, fun G Δ h2 h => E149Pf.small G Δ h2 h,
    E149Pf.c5_lower⟩
