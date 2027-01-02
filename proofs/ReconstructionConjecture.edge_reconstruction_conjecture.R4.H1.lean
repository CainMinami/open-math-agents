import OMAReductions.R_ReconstructionConjecture_edge_reconstruction_conjecture_R4
import Mathlib.Tactic

-- Proof of ReconstructionConjecture.edge_reconstruction_conjecture.R4.H1:
-- Bondy-Hemminger no-consecutive-degrees edge-reconstructibility theorem.

open SimpleGraph Finset ReconstructionConjecture
open scoped Classical

private lemma iso_degree_eh1 {A B : Type*} [Fintype A] [Fintype B]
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

private lemma deleteEdge_degree_eh1 {n : ℕ} (G : SimpleGraph (Fin n)) (e : G.edgeSet) (v : Fin n) :
    (G.deleteEdges {(e : Sym2 (Fin n))}).degree v + (if v ∈ (e : Sym2 (Fin n)) then 1 else 0) =
      G.degree v := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp he
    have hne : a ≠ b := G.ne_of_adj hab
    by_cases hva : v = a
    · subst hva
      rw [if_pos (Sym2.mem_mk_left v b)]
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
        rw [if_pos (Sym2.mem_mk_right a v)]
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

theorem OMA.solution : OMA.R_ReconstructionConjecture_edge_reconstruction_conjecture_R4.H1 := by
  intro n G H hm hhyp hdeg hgap
  obtain ⟨σ, hσ⟩ := hhyp
  have he_nonempty : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e₀, he₀⟩ := he_nonempty
  let e : G.edgeSet := ⟨e₀, mem_edgeFinset.mp he₀⟩
  obtain ⟨f⟩ := hσ e
  have hdeg_set : ∀ d : ℕ, (∃ v : Fin n, G.degree v = d) ↔ (∃ w : Fin n, H.degree w = d) := by
    intro d
    have hpos_iff : ∀ K : SimpleGraph (Fin n),
        (∃ v : Fin n, K.degree v = d) ↔
        0 < ((Finset.univ : Finset (Fin n)).filter fun v => K.degree v = d).card := by
      intro K
      rw [Finset.card_pos]
      constructor
      · rintro ⟨v, hv⟩; exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
      · rintro ⟨v, hv⟩; exact ⟨v, (Finset.mem_filter.mp hv).2⟩
    rw [hpos_iff G, hpos_iff H, hdeg d]
  have hgapH : ∀ u w : Fin n, H.degree u + 1 ≠ H.degree w := by
    intro u w heq
    obtain ⟨u', hu'⟩ := (hdeg_set (H.degree u)).mpr ⟨u, rfl⟩
    obtain ⟨w', hw'⟩ := (hdeg_set (H.degree w)).mpr ⟨w, rfl⟩
    exact hgap u' w' (by omega)
  have hmem_G : ∀ v : Fin n,
      v ∈ (e : Sym2 (Fin n)) ↔ ∀ u : Fin n, G.degree u ≠ (G.deleteEdges {(e : Sym2 (Fin n))}).degree v := by
    intro v
    have hd := deleteEdge_degree_eh1 G e v
    constructor
    · intro hmv u hu
      rw [if_pos hmv] at hd
      exact hgap u v (by omega)
    · intro hfor
      by_contra hnot
      rw [if_neg hnot, add_zero] at hd
      exact hfor v hd.symm
  have hmem_H : ∀ w : Fin n,
      w ∈ ((σ e : H.edgeSet) : Sym2 (Fin n)) ↔
        ∀ u : Fin n, H.degree u ≠ (H.deleteEdges {((σ e : H.edgeSet) : Sym2 (Fin n))}).degree w := by
    intro w
    have hd := deleteEdge_degree_eh1 H (σ e) w
    constructor
    · intro hmw u hu
      rw [if_pos hmw] at hd
      exact hgapH u w (by omega)
    · intro hfor
      by_contra hnot
      rw [if_neg hnot, add_zero] at hd
      exact hfor w hd.symm
  have hmem_map : ∀ v : Fin n, v ∈ (e : Sym2 (Fin n)) ↔ f v ∈ ((σ e : H.edgeSet) : Sym2 (Fin n)) := by
    intro v
    rw [hmem_G v, hmem_H (f v)]
    have hfd : (G.deleteEdges {(e : Sym2 (Fin n))}).degree v =
        (H.deleteEdges {((σ e : H.edgeSet) : Sym2 (Fin n))}).degree (f v) := by
      convert iso_degree_eh1 _ _ f v
    rw [← hfd]
    constructor
    · intro h u hu
      obtain ⟨u', hu'⟩ := (hdeg_set (H.degree u)).mpr ⟨u, rfl⟩
      exact h u' (hu'.trans hu)
    · intro h u hu
      obtain ⟨u', hu'⟩ := (hdeg_set (G.degree u)).mp ⟨u, rfl⟩
      exact h u' (hu'.trans hu)
  have hedge_map : Sym2.map f.toEquiv (e : Sym2 (Fin n)) = ((σ e : H.edgeSet) : Sym2 (Fin n)) := by
    obtain ⟨a, b, he_eq⟩ : ∃ a b : Fin n, (e : Sym2 (Fin n)) = s(a, b) := by
      rcases e with ⟨x, _⟩
      induction x using Sym2.inductionOn with
      | _ a b => exact ⟨a, b, rfl⟩
    obtain ⟨c, d, hse_eq⟩ : ∃ c d : Fin n, ((σ e : H.edgeSet) : Sym2 (Fin n)) = s(c, d) := by
      rcases σ e with ⟨y, _⟩
      induction y using Sym2.inductionOn with
      | _ c d => exact ⟨c, d, rfl⟩
    have hab : a ≠ b := by
      have hadj : G.Adj a b := G.mem_edgeSet.mp (by rw [← he_eq]; exact e.2)
      exact G.ne_of_adj hadj
    have hfa : f a ∈ s(c, d) := by
      rw [← hse_eq, ← hmem_map a, he_eq]; exact Sym2.mem_mk_left a b
    have hfb : f b ∈ s(c, d) := by
      rw [← hse_eq, ← hmem_map b, he_eq]; exact Sym2.mem_mk_right a b
    have hfab : f a ≠ f b := fun h => hab (f.injective h)
    have hs : s(f a, f b) = s(c, d) := by
      rcases Sym2.mem_iff.mp hfa with h1 | h1 <;> rcases Sym2.mem_iff.mp hfb with h2 | h2
      · exact absurd (h1.trans h2.symm) hfab
      · rw [h1, h2]
      · rw [h1, h2]; exact Sym2.eq_swap
      · exact absurd (h1.trans h2.symm) hfab
    exact (congrArg (Sym2.map f.toEquiv) he_eq).trans (hs.trans hse_eq.symm)
  refine ⟨⟨f.toEquiv, ?_⟩⟩
  intro a b
  have hdel := f.map_rel_iff (a := a) (b := b)
  simp only [deleteEdges_adj, Set.mem_singleton_iff] at hdel
  have heq_iff : s(f a, f b) = ((σ e : H.edgeSet) : Sym2 (Fin n)) ↔ s(a, b) = (e : Sym2 (Fin n)) := by
    constructor
    · intro h
      have h1 : Sym2.map f.toEquiv s(a, b) = Sym2.map f.toEquiv (e : Sym2 (Fin n)) :=
        h.trans hedge_map.symm
      exact Sym2.map.injective f.injective h1
    · intro h
      exact (congrArg (Sym2.map f.toEquiv) h).trans hedge_map
  by_cases hse : s(a, b) = (e : Sym2 (Fin n))
  · have hG : G.Adj a b := G.mem_edgeSet.mp (by rw [hse]; exact e.2)
    have hH : H.Adj (f a) (f b) := H.mem_edgeSet.mp (by rw [heq_iff.mpr hse]; exact (σ e).2)
    exact iff_of_true hH hG
  · have hHne : s(f a, f b) ≠ ((σ e : H.edgeSet) : Sym2 (Fin n)) := fun h => hse (heq_iff.mp h)
    change H.Adj (f a) (f b) ↔ G.Adj a b
    tauto
