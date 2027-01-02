import FormalConjectures.Wikipedia.ReconstructionConjecture
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

-- Reduction ReconstructionConjecture.edge_reconstruction_conjecture.R4 of The edge reconstruction conjecture
-- Concrete Fin n reduction with full Kelly edge-deck degree-sequence reconstructibility in main,
-- Bondy-Hemminger no-consecutive-degrees edge-reconstructibility (H1), Lovasz (1972) dense-half
-- theorem (H2), and sparse consecutive-degree open core (H3).

namespace OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R4

open SimpleGraph Finset ReconstructionConjecture
open scoped Classical

private lemma iso_degree_er {A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph A) (H : SimpleGraph B) (f : G ≃g H) (v : A) :
    G.degree v = H.degree (f v) := by
  simp only [SimpleGraph.degree]
  refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
  · intro x hx
    rw [mem_neighborFinset] at hx ⊢
    exact f.map_rel_iff.mpr hx
  · intro x _ y _ hxy
    exact f.injective hxy
  · intro y hy
    rw [mem_neighborFinset] at hy
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    rw [mem_neighborFinset]
    have h1 : H.Adj (f v) (f (f.symm y)) := by simpa using hy
    exact f.map_rel_iff.mp h1

private lemma iso_degCount_eq {n : ℕ} (G H : SimpleGraph (Fin n)) (f : G ≃g H) (k : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter fun v => G.degree v = k).card =
    ((Finset.univ : Finset (Fin n)).filter fun v => H.degree v = k).card := by
  refine Finset.card_bij (fun v _ => f v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [← iso_degree_er G H f v]
    exact hv
  · intro u _ v _ h
    exact f.injective h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨f.symm w, ?_, f.apply_symm_apply w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [iso_degree_er G H f (f.symm w), f.apply_symm_apply w]
    exact hw

private lemma deleteEdge_degree {n : ℕ} (G : SimpleGraph (Fin n)) (e : G.edgeSet) (v : Fin n) :
    (G.deleteEdges {(e : Sym2 (Fin n))}).degree v + (if v ∈ (e : Sym2 (Fin n)) then 1 else 0) =
      G.degree v := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp he
    have hne : a ≠ b := G.ne_of_adj hab
    by_cases hva : v = a
    · subst hva
      have hmem : v ∈ s(v, b) := Sym2.mem_mk_left v b
      rw [if_pos hmem]
      have hset : (G.deleteEdges {s(v, b)}).neighborFinset v = (G.neighborFinset v).erase b := by
        ext w
        simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Finset.mem_erase]
        constructor
        · rintro ⟨hadj, hneq⟩
          refine ⟨fun hwb => hneq (by subst hwb; rfl), hadj⟩
        · rintro ⟨hwb, hadj⟩
          refine ⟨hadj, fun heq => ?_⟩
          rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hwb rfl
          · exact hne rfl
      change ((G.deleteEdges {s(v, b)}).neighborFinset v).card + 1 = (G.neighborFinset v).card
      rw [hset]
      exact Finset.card_erase_add_one ((mem_neighborFinset G v b).mpr hab)
    · by_cases hvb : v = b
      · subst hvb
        have hmem : v ∈ s(a, v) := Sym2.mem_mk_right a v
        rw [if_pos hmem]
        have hset : (G.deleteEdges {s(a, v)}).neighborFinset v = (G.neighborFinset v).erase a := by
          ext w
          simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Finset.mem_erase]
          constructor
          · rintro ⟨hadj, hneq⟩
            refine ⟨fun hwa => hneq (by subst hwa; exact Sym2.eq_swap), hadj⟩
          · rintro ⟨hwa, hadj⟩
            refine ⟨hadj, fun heq => ?_⟩
            rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact hne rfl
            · exact hwa rfl
        change ((G.deleteEdges {s(a, v)}).neighborFinset v).card + 1 = (G.neighborFinset v).card
        rw [hset]
        exact Finset.card_erase_add_one ((mem_neighborFinset G v a).mpr hab.symm)
      · have hnot : v ∉ s(a, b) := by
          intro hm
          rcases Sym2.mem_iff.mp hm with rfl | rfl <;> contradiction
        rw [if_neg hnot, add_zero]
        have hset : (G.deleteEdges {s(a, b)}).neighborFinset v = G.neighborFinset v := by
          ext w
          simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff]
          constructor
          · exact fun h => h.1
          · intro hadj
            refine ⟨hadj, fun heq => ?_⟩
            rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction
        change ((G.deleteEdges {s(a, b)}).neighborFinset v).card = (G.neighborFinset v).card
        rw [hset]

private lemma card_incident_edges {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    ((Finset.univ : Finset G.edgeSet).filter fun e : G.edgeSet => v ∈ e.1).card = G.degree v := by
  symm
  change (G.neighborFinset v).card = _
  refine Finset.card_bij (fun w hw => ⟨s(v, w), G.mem_edgeSet.mpr ((mem_neighborFinset G v w).mp hw)⟩)
    ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Sym2.mem_mk_left v w
  · intro w₁ hw₁ w₂ _ h
    have heq : s(v, w₁) = s(v, w₂) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, hvw1⟩
    · exact h2
    · exact absurd ((mem_neighborFinset G v w₁).mp hw₁) (fun hadj => G.ne_of_adj hadj hvw1.symm)
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases e with ⟨e, heG⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hab : G.Adj a b := G.mem_edgeSet.mp heG
      rcases Sym2.mem_iff.mp he with rfl | rfl
      · refine ⟨b, (mem_neighborFinset G v b).mpr hab, rfl⟩
      · refine ⟨a, (mem_neighborFinset G v a).mpr hab.symm, Subtype.ext Sym2.eq_swap⟩

private lemma card_edgeSet_eq_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) :
    Fintype.card G.edgeSet = G.edgeFinset.card := by
  rw [← Set.toFinset_card]
  rfl

private lemma degree_le_edgeFinset_card {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    G.degree v ≤ G.edgeFinset.card := by
  rw [← card_incident_edges G v, ← card_edgeSet_eq_edgeFinset G]
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])

private lemma degree_add_degree_le_edgeFinset_add_one {n : ℕ} (G : SimpleGraph (Fin n))
    {u v : Fin n} (huv : u ≠ v) :
    G.degree u + G.degree v ≤ G.edgeFinset.card + 1 := by
  let Eu := (Finset.univ : Finset G.edgeSet).filter fun e : G.edgeSet => u ∈ e.1
  let Ev := (Finset.univ : Finset G.edgeSet).filter fun e : G.edgeSet => v ∈ e.1
  have hEu : Eu.card = G.degree u := card_incident_edges G u
  have hEv : Ev.card = G.degree v := card_incident_edges G v
  have hunion : (Eu ∪ Ev).card ≤ G.edgeFinset.card := by
    rw [← card_edgeSet_eq_edgeFinset G]
    exact Finset.card_le_univ _
  have hinter : (Eu ∩ Ev).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_
    simp only [Eu, Ev, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    have hs1 : e₁.1 = s(u, v) := by
      rcases e₁ with ⟨e₁, _⟩
      induction e₁ using Sym2.inductionOn with
      | _ a b =>
        rcases Sym2.mem_iff.mp he₁.1 with rfl | rfl <;>
        rcases Sym2.mem_iff.mp he₁.2 with rfl | rfl
        · exact absurd rfl huv
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl huv
    have hs2 : e₂.1 = s(u, v) := by
      rcases e₂ with ⟨e₂, _⟩
      induction e₂ using Sym2.inductionOn with
      | _ a b =>
        rcases Sym2.mem_iff.mp he₂.1 with rfl | rfl <;>
        rcases Sym2.mem_iff.mp he₂.2 with rfl | rfl
        · exact absurd rfl huv
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl huv
    exact Subtype.ext (hs1.trans hs2.symm)
  have hinc := Finset.card_union_add_card_inter Eu Ev
  omega

private lemma sum_edge_degCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    (∑ e : G.edgeSet,
      ((Finset.univ : Finset (Fin n)).filter fun v =>
        (G.deleteEdges {e.1}).degree v = k).card) =
    (G.edgeFinset.card - k) * ((Finset.univ : Finset (Fin n)).filter fun v => G.degree v = k).card +
    (k + 1) * ((Finset.univ : Finset (Fin n)).filter fun v => G.degree v = k + 1).card := by
  have h1 :
      (∑ e : G.edgeSet,
        ((Finset.univ : Finset (Fin n)).filter fun v =>
          (G.deleteEdges {e.1}).degree v = k).card) =
      ∑ v : Fin n,
        ((Finset.univ : Finset G.edgeSet).filter fun e : G.edgeSet =>
          (G.deleteEdges {e.1}).degree v = k).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [h1]
  have hterm : ∀ v : Fin n,
      ((Finset.univ : Finset G.edgeSet).filter fun e : G.edgeSet =>
        (G.deleteEdges {e.1}).degree v = k).card =
      (if G.degree v = k then G.edgeFinset.card - k else 0) +
      (if G.degree v = k + 1 then k + 1 else 0) := by
    intro v
    by_cases hdk : G.degree v = k
    · have hne1 : G.degree v ≠ k + 1 := by omega
      rw [if_pos hdk, if_neg hne1, add_zero]
      have hfilt : ((Finset.univ : Finset G.edgeSet).filter fun e : G.edgeSet =>
          (G.deleteEdges {e.1}).degree v = k) =
          (Finset.univ : Finset G.edgeSet).filter fun e : G.edgeSet => v ∉ e.1 := by
        refine Finset.ext fun e => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hd := deleteEdge_degree G e v
        by_cases hm : v ∈ e.1
        · rw [if_pos hm] at hd; constructor <;> intro h <;> [omega; exact absurd hm h]
        · rw [if_neg hm] at hd; constructor <;> intro _ <;> [exact hm; omega]
      rw [hfilt]
      have hinc := card_incident_edges G v
      have hdisj : Disjoint
          ((Finset.univ : Finset G.edgeSet).filter fun e : G.edgeSet => v ∈ e.1)
          ((Finset.univ : Finset G.edgeSet).filter fun e : G.edgeSet => v ∉ e.1) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        exact (Finset.mem_filter.mp he2).2 (Finset.mem_filter.mp he1).2
      have hunion :
          ((Finset.univ : Finset G.edgeSet).filter fun e : G.edgeSet => v ∈ e.1) ∪
          ((Finset.univ : Finset G.edgeSet).filter fun e : G.edgeSet => v ∉ e.1) =
          Finset.univ := by
        refine Finset.ext fun e => ?_
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em _
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, card_edgeSet_eq_edgeFinset G, hinc] at htot
      omega
    · by_cases hdk1 : G.degree v = k + 1
      · rw [if_neg hdk, if_pos hdk1, zero_add]
        have hfilt : ((Finset.univ : Finset G.edgeSet).filter fun e : G.edgeSet =>
            (G.deleteEdges {e.1}).degree v = k) =
            (Finset.univ : Finset G.edgeSet).filter fun e : G.edgeSet => v ∈ e.1 := by
          refine Finset.ext fun e => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hd := deleteEdge_degree G e v
          by_cases hm : v ∈ e.1
          · rw [if_pos hm] at hd; constructor <;> intro _ <;> [exact hm; omega]
          · rw [if_neg hm] at hd; constructor <;> intro h <;> [omega; exact absurd h hm]
        rw [hfilt, card_incident_edges G v, hdk1]
      · rw [if_neg hdk, if_neg hdk1, add_zero]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ heq
        have hd := deleteEdge_degree G e v
        split_ifs at hd <;> omega
  rw [Finset.sum_congr rfl fun v _ => hterm v, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm]
  · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm]

private lemma edge_kelly_degCount_eq {n : ℕ} (G H : SimpleGraph (Fin n))
    (hm : 4 ≤ G.edgeFinset.card) (hhyp : EdgeHypomorphic G H) :
    ∀ k : ℕ,
      ((Finset.univ : Finset (Fin n)).filter fun v => G.degree v = k).card =
      ((Finset.univ : Finset (Fin n)).filter fun v => H.degree v = k).card := by
  obtain ⟨σ, hσ⟩ := hhyp
  have hcard_eq : G.edgeFinset.card = H.edgeFinset.card := by
    rw [← card_edgeSet_eq_edgeFinset G, ← card_edgeSet_eq_edgeFinset H]
    exact Fintype.card_congr σ
  set m := G.edgeFinset.card with hm_def
  have hsum_eq : ∀ k : ℕ,
      (m - k) * ((Finset.univ : Finset (Fin n)).filter fun v => G.degree v = k).card +
      (k + 1) * ((Finset.univ : Finset (Fin n)).filter fun v => G.degree v = k + 1).card =
      (m - k) * ((Finset.univ : Finset (Fin n)).filter fun v => H.degree v = k).card +
      (k + 1) * ((Finset.univ : Finset (Fin n)).filter fun v => H.degree v = k + 1).card := by
    intro k
    have hG := sum_edge_degCount G k
    have hH := sum_edge_degCount H k
    rw [← hm_def] at hG
    rw [← hcard_eq] at hH
    have hdeck_eq :
        (∑ e : G.edgeSet, ((Finset.univ : Finset (Fin n)).filter fun v =>
          (G.deleteEdges {(e : Sym2 (Fin n))}).degree v = k).card) =
        (∑ e : H.edgeSet, ((Finset.univ : Finset (Fin n)).filter fun v =>
          (H.deleteEdges {(e : Sym2 (Fin n))}).degree v = k).card) := by
      refine Fintype.sum_equiv σ _ _ fun e => ?_
      obtain ⟨f⟩ := hσ e
      convert iso_degCount_eq _ _ f k
    rw [← hG, ← hH]
    exact hdeck_eq
  have hNm_le : ∀ K : SimpleGraph (Fin n), K.edgeFinset.card = m →
      ((Finset.univ : Finset (Fin n)).filter fun v => K.degree v = m).card ≤ 1 := by
    intro K hKm
    refine Finset.card_le_one.mpr fun u hu v hv => ?_
    by_contra huv
    have hdu := (Finset.mem_filter.mp hu).2
    have hdv := (Finset.mem_filter.mp hv).2
    have hle := degree_add_degree_le_edgeFinset_add_one K huv
    omega
  have hNm_zero_prev : ∀ K : SimpleGraph (Fin n), K.edgeFinset.card = m →
      ((Finset.univ : Finset (Fin n)).filter fun v => K.degree v = m).card = 1 →
      ((Finset.univ : Finset (Fin n)).filter fun v => K.degree v = m - 1).card = 0 := by
    intro K hKm h1
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ hdv
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ : Finset (Fin n)).filter fun x => K.degree x = m).card)
    have hdu := (Finset.mem_filter.mp hu).2
    have huv : u ≠ v := fun h => by rw [h] at hdu; omega
    have hle := degree_add_degree_le_edgeFinset_add_one K huv
    omega
  have hNm1_le : ∀ K : SimpleGraph (Fin n), K.edgeFinset.card = m →
      ((Finset.univ : Finset (Fin n)).filter fun v => K.degree v = m - 1).card ≤ 1 := by
    intro K hKm
    refine Finset.card_le_one.mpr fun u hu v hv => ?_
    by_contra huv
    have hdu := (Finset.mem_filter.mp hu).2
    have hdv := (Finset.mem_filter.mp hv).2
    have hle := degree_add_degree_le_edgeFinset_add_one K huv
    omega
  have hNm_eq :
      ((Finset.univ : Finset (Fin n)).filter fun v => G.degree v = m).card =
      ((Finset.univ : Finset (Fin n)).filter fun v => H.degree v = m).card := by
    have hs := hsum_eq (m - 1)
    have hm1 : m - 1 + 1 = m := by omega
    have hm2 : m - (m - 1) = 1 := by omega
    rw [hm1, hm2, one_mul, one_mul] at hs
    have hG1 := hNm_le G rfl
    have hH1 := hNm_le H hcard_eq.symm
    have hGm1 := hNm1_le G rfl
    have hHm1 := hNm1_le H hcard_eq.symm
    by_cases hG0 : ((Finset.univ : Finset (Fin n)).filter fun v => G.degree v = m).card = 1
    · have hGz := hNm_zero_prev G rfl hG0
      by_cases hH0 : ((Finset.univ : Finset (Fin n)).filter fun v => H.degree v = m).card = 1
      · omega
      · have hH0' : ((Finset.univ : Finset (Fin n)).filter fun v => H.degree v = m).card = 0 := by omega
        rw [hG0, hGz, hH0', mul_one, mul_zero, zero_add, add_zero] at hs
        omega
    · have hG0' : ((Finset.univ : Finset (Fin n)).filter fun v => G.degree v = m).card = 0 := by omega
      by_cases hH0 : ((Finset.univ : Finset (Fin n)).filter fun v => H.degree v = m).card = 1
      · have hHz := hNm_zero_prev H hcard_eq.symm hH0
        rw [hG0', hH0, hHz, mul_zero, mul_one, add_zero, zero_add] at hs
        omega
      · omega
  have hdown : ∀ d : ℕ, ∀ k : ℕ, m - d ≤ k →
      ((Finset.univ : Finset (Fin n)).filter fun v => G.degree v = k).card =
      ((Finset.univ : Finset (Fin n)).filter fun v => H.degree v = k).card := by
    intro d
    induction d with
    | zero =>
      intro k hk
      by_cases hkeq : k = m
      · rw [hkeq]; exact hNm_eq
      · have hG0 : ((Finset.univ : Finset (Fin n)).filter fun v => G.degree v = k).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _ hdv
          have := degree_le_edgeFinset_card G v
          omega
        have hH0 : ((Finset.univ : Finset (Fin n)).filter fun v => H.degree v = k).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _ hdv
          have := degree_le_edgeFinset_card H v
          omega
        rw [hG0, hH0]
    | succ d ih =>
      intro k hk
      by_cases hkgt : m - d ≤ k
      · exact ih k hkgt
      · have hnext := ih (k + 1) (by omega)
        have hs := hsum_eq k
        rw [hnext] at hs
        have hmul : (m - k) * ((Finset.univ : Finset (Fin n)).filter fun v => G.degree v = k).card =
            (m - k) * ((Finset.univ : Finset (Fin n)).filter fun v => H.degree v = k).card := by
          omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  intro k
  exact hdown m k (by omega)

private lemma four_le_of_four_le_edges {n : ℕ} (G : SimpleGraph (Fin n))
    (hm : 4 ≤ G.edgeFinset.card) : 4 ≤ n := by
  have hle : G.edgeFinset.card ≤ n.choose 2 := by
    have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
      intro e he
      rw [mem_edgeFinset] at he ⊢
      induction e using Sym2.inductionOn with
      | _ a b => exact G.ne_of_adj (G.mem_edgeSet.mp he)
    exact (Finset.card_le_card hsub).trans (by rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin])
  by_contra hlt
  have hch : n.choose 2 ≤ 3 := by interval_cases n <;> decide
  omega

/-- Bondy-Hemminger no-consecutive-degrees edge-reconstructibility: if two edge-hypomorphic
graphs on `Fin n` (`4 <= |E|`) share vertex degree multiplicities and contain no two vertices
with consecutive degrees (covering all regular, Eulerian/all-even, all-odd, and gap >= 2
multiregular graphs), then they are isomorphic. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)),
    4 ≤ G.edgeFinset.card →
    EdgeHypomorphic G H →
    (∀ k : ℕ,
      ((Finset.univ : Finset (Fin n)).filter fun v => G.degree v = k).card =
      ((Finset.univ : Finset (Fin n)).filter fun v => H.degree v = k).card) →
    (∀ u w : Fin n, G.degree u + 1 ≠ G.degree w) →
    Nonempty (G ≃g H)

/-- Lovasz (1972) dense-half edge-reconstructibility theorem: every graph on `Fin n` with
`4 <= |E|` and strictly more than half of all possible edges (`C(n, 2) < 2 * |E|`) is
edge-reconstructible. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)),
    4 ≤ G.edgeFinset.card →
    n.choose 2 < 2 * G.edgeFinset.card →
    EdgeHypomorphic G H →
    Nonempty (G ≃g H)

/-- Open sparse consecutive-degree core of the edge reconstruction conjecture: edge-hypomorphic
graphs on `Fin n` (`4 <= n`, `4 <= |E|`, `2 * |E| <= C(n, 2)`) with identical degree sequences
and at least one pair of vertices with consecutive degrees. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)),
    4 ≤ n →
    4 ≤ G.edgeFinset.card →
    2 * G.edgeFinset.card ≤ n.choose 2 →
    EdgeHypomorphic G H →
    (∀ k : ℕ,
      ((Finset.univ : Finset (Fin n)).filter fun v => G.degree v = k).card =
      ((Finset.univ : Finset (Fin n)).filter fun v => H.degree v = k).card) →
    (∃ u w : Fin n, G.degree u + 1 = G.degree w) →
    Nonempty (G ≃g H)

theorem main : H1 → H2 → H3 → type_of% @ReconstructionConjecture.edge_reconstruction_conjecture := by
  intro h1 h2 h3 V _ G H hE hhyp
  have solve_fin : ∀ (n : ℕ) (G' H' : SimpleGraph (Fin n)),
      4 ≤ G'.edgeFinset.card → EdgeHypomorphic G' H' → Nonempty (G' ≃g H') := by
    intro n G' H' hm4 hhyp'
    have hdeg := edge_kelly_degCount_eq G' H' hm4 hhyp'
    have hn4 : 4 ≤ n := four_le_of_four_le_edges G' hm4
    by_cases hdense : n.choose 2 < 2 * G'.edgeFinset.card
    · exact h2 n G' H' hm4 hdense hhyp'
    · by_cases hgap : ∀ u w : Fin n, G'.degree u + 1 ≠ G'.degree w
      · exact h1 n G' H' hm4 hhyp' hdeg hgap
      · push Not at hgap
        exact h3 n G' H' hn4 hm4 (by omega) hhyp' hdeg hgap
  let n := Fintype.card V
  let eV : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := SimpleGraph.comap eV.symm G
  let H' : SimpleGraph (Fin n) := SimpleGraph.comap eV.symm H
  have hGG' : G ≃g G' := { toEquiv := eV, map_rel_iff' := by intro a b; simp [G'] }
  have hHH' : H ≃g H' := { toEquiv := eV, map_rel_iff' := by intro a b; simp [H'] }
  have hGedge : @Finset.card _ (G'.edgeSet.toFinset) = G.edgeSet.ncard := by
    have hbij : G'.edgeSet ≃ G.edgeSet := {
      toFun := fun e => ⟨Sym2.map eV.symm e.1, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.inductionOn with
        | _ a b => exact G'.mem_edgeSet.mp he⟩
      invFun := fun e => ⟨Sym2.map eV e.1, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.inductionOn with
        | _ a b =>
          change G.Adj (eV.symm (eV a)) (eV.symm (eV b))
          simpa using G.mem_edgeSet.mp he⟩
      left_inv := fun e => by
        rcases e with ⟨e, _⟩
        apply Subtype.ext
        induction e using Sym2.inductionOn with
        | _ a b => simp
      right_inv := fun e => by
        rcases e with ⟨e, _⟩
        apply Subtype.ext
        induction e using Sym2.inductionOn with
        | _ a b => simp
    }
    rw [Set.ncard_eq_toFinset_card' G.edgeSet, Set.toFinset_card, Set.toFinset_card]
    exact Fintype.card_congr hbij
  have hm4 : 4 ≤ G'.edgeFinset.card := by
    have h1 : G'.edgeFinset.card = G'.edgeSet.toFinset.card := rfl
    omega
  have hhyp' : EdgeHypomorphic G' H' := by
    obtain ⟨σ, hσ⟩ := hhyp
    let eG : G'.edgeSet ≃ G.edgeSet := {
      toFun := fun e => ⟨Sym2.map eV.symm e.1, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.inductionOn with
        | _ a b => exact G'.mem_edgeSet.mp he⟩
      invFun := fun e => ⟨Sym2.map eV e.1, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.inductionOn with
        | _ a b =>
          change G.Adj (eV.symm (eV a)) (eV.symm (eV b))
          simpa using G.mem_edgeSet.mp he⟩
      left_inv := fun ⟨e, _⟩ => Subtype.ext (by induction e using Sym2.inductionOn with | _ a b => simp)
      right_inv := fun ⟨e, _⟩ => Subtype.ext (by induction e using Sym2.inductionOn with | _ a b => simp)
    }
    let eH : H.edgeSet ≃ H'.edgeSet := {
      toFun := fun e => ⟨Sym2.map eV e.1, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.inductionOn with
        | _ a b =>
          change H.Adj (eV.symm (eV a)) (eV.symm (eV b))
          simpa using H.mem_edgeSet.mp he⟩
      invFun := fun e => ⟨Sym2.map eV.symm e.1, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.inductionOn with
        | _ a b => exact H'.mem_edgeSet.mp he⟩
      left_inv := fun ⟨e, _⟩ => Subtype.ext (by induction e using Sym2.inductionOn with | _ a b => simp)
      right_inv := fun ⟨e, _⟩ => Subtype.ext (by induction e using Sym2.inductionOn with | _ a b => simp)
    }
    refine ⟨(eG.trans σ).trans eH, fun e => ?_⟩
    obtain ⟨f⟩ := hσ (eG e)
    have h1G : G'.deleteEdges {(e : Sym2 (Fin n))} ≃g G.deleteEdges {((eG e : G.edgeSet) : Sym2 V)} := {
      toEquiv := eV.symm
      map_rel_iff' := by
        intro a b
        simp only [deleteEdges_adj, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hadj, hne⟩
          refine ⟨hadj, fun heq => hne ?_⟩
          change s(eV.symm a, eV.symm b) = Sym2.map eV.symm e.1
          rw [← heq]; rfl
        · rintro ⟨hadj, hne⟩
          refine ⟨hadj, fun heq => hne ?_⟩
          have hmap := congrArg (Sym2.map eV) heq
          have hl : Sym2.map eV (s(eV.symm a, eV.symm b)) = s(a, b) := by simp
          have hr : Sym2.map eV (Sym2.map eV.symm e.1) = e.1 := by
            rcases e with ⟨e, _⟩
            induction e using Sym2.inductionOn with | _ x y => simp
          rw [hl] at hmap
          exact hmap.trans hr
    }
    have h2H : H.deleteEdges {((σ (eG e) : H.edgeSet) : Sym2 V)} ≃g
        H'.deleteEdges {((eH (σ (eG e)) : H'.edgeSet) : Sym2 (Fin n))} := {
      toEquiv := eV
      map_rel_iff' := by
        intro a b
        simp only [deleteEdges_adj, Set.mem_singleton_iff]
        have hadj_iff : H'.Adj (eV a) (eV b) ↔ H.Adj a b := by
          change H.Adj (eV.symm (eV a)) (eV.symm (eV b)) ↔ H.Adj a b
          simp
        constructor
        · rintro ⟨hadj, hne⟩
          refine ⟨hadj_iff.mp hadj, fun heq => hne ?_⟩
          change s(eV a, eV b) = Sym2.map eV (σ (eG e)).1
          rw [← heq]; rfl
        · rintro ⟨hadj, hne⟩
          refine ⟨hadj_iff.mpr hadj, fun heq => hne ?_⟩
          have hmap := congrArg (Sym2.map eV.symm) heq
          have hl : Sym2.map eV.symm (s(eV a, eV b)) = s(a, b) := by simp
          have hr : Sym2.map eV.symm (Sym2.map eV (σ (eG e)).1) = (σ (eG e)).1 := by
            rcases σ (eG e) with ⟨e', _⟩
            induction e' using Sym2.inductionOn with | _ x y => simp
          rw [hl] at hmap
          exact hmap.trans hr
    }
    exact ⟨(h1G.trans f).trans h2H⟩
  obtain ⟨f⟩ := solve_fin n G' H' (by convert hm4) hhyp'
  exact ⟨(hGG'.trans f).trans hHH'.symm⟩

end OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R4
