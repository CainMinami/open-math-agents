import OMAStatements.S_mo_308344_c2
import Mathlib

open SimpleGraph

namespace W2_308344

theorem acyc {W : Type} (H : SimpleGraph W) (h3 : ∀ x y z : W, x = y ∨ y = z ∨ x = z) :
    H.IsAcyclic := by
  intro v c hc
  have hl := hc.three_le_length
  have hn := hc.support_nodup
  have hlen : 3 ≤ c.support.tail.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have ne : ∀ i j (hi : i < c.support.tail.length) (hj : j < c.support.tail.length), i ≠ j →
      c.support.tail[i] ≠ c.support.tail[j] := by
    intro i j hi hj hij h
    exact hij ((List.Nodup.getElem_inj_iff hn).1 h)
  rcases h3 (c.support.tail[0]) (c.support.tail[1]) (c.support.tail[2]) with h | h | h
  · exact ne 0 1 (by omega) (by omega) (by omega) h
  · exact ne 1 2 (by omega) (by omega) (by omega) h
  · exact ne 0 2 (by omega) (by omega) (by omega) h

theorem topTree {n : ℕ} (s : Set (Fin n)) (hne : s.Nonempty)
    (h3 : ∀ x y z : s, x = y ∨ y = z ∨ x = z) : ((⊤ : SimpleGraph (Fin n)).induce s).IsTree := by
  have : Nonempty s := hne.to_subtype
  refine ⟨⟨fun u v => ?_⟩, acyc _ h3⟩
  by_cases h : u = v
  · subst h; exact Reachable.refl _
  · exact Adj.reachable (by simpa [induce_adj] using h)

theorem cardle {n : ℕ} (s : Set (Fin n)) (h : ((⊤ : SimpleGraph (Fin n)).induce s).IsTree) :
    Nat.card s ≤ 2 := by
  refine h.colorable_two.card_le_of_pairwise_adj id fun x y hxy => ?_
  simpa [induce_adj] using hxy

theorem cardpos {n : ℕ} (s : Set (Fin n)) (h : ((⊤ : SimpleGraph (Fin n)).induce s).IsTree) :
    0 < Nat.card s := by
  have := h.connected.nonempty
  exact Nat.card_pos

end W2_308344

theorem OMA.solution : type_of% @OMA.S_mo_308344_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V G A hA hB
    classical
    obtain ⟨c1⟩ := hA.colorable_two
    obtain ⟨c2⟩ := hB.colorable_two
    let col : V → Fin 2 ⊕ Fin 2 := fun v =>
      if h : v ∈ A then Sum.inl (c1 ⟨v, h⟩) else Sum.inr (c2 ⟨v, h⟩)
    have hv : ∀ {u v : V}, G.Adj u v → col u ≠ col v := by
      intro u v huv
      simp only [col]
      split_ifs with hu hw hw
      · simpa using c1.valid (show (G.induce A).Adj ⟨u, hu⟩ ⟨v, hw⟩ from huv)
      · simp
      · simp
      · simpa using c2.valid (show (G.induce Aᶜ).Adj ⟨u, hu⟩ ⟨v, hw⟩ from huv)
    have := (Coloring.mk col hv).colorable
    simpa using this
  · intro n
    constructor
    · rintro ⟨A, hA, hB⟩
      have h1 := W2_308344.cardle A hA
      have h2 := W2_308344.cardle Aᶜ hB
      have h3 := W2_308344.cardpos A hA
      have h4 := W2_308344.cardpos Aᶜ hB
      have hs := Set.ncard_add_ncard_compl A
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_fin] at hs
      omega
    · rintro ⟨h2, h4⟩
      refine ⟨{v | v.val < n / 2}, W2_308344.topTree _ ⟨⟨0, by omega⟩, by simp; omega⟩ ?_,
        W2_308344.topTree _ ⟨⟨n - 1, by omega⟩, by simp; omega⟩ ?_⟩
      · rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
        simp only [Set.mem_ofPred_eq, Subtype.mk.injEq, Fin.ext_iff] at hx hy hz ⊢
        omega
      · rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Subtype.mk.injEq,
          Fin.ext_iff] at hx hy hz ⊢
        have := x.isLt; have := y.isLt; have := z.isLt
        omega
  · intro h
    have := h.card_le_of_pairwise_adj (id : Fin 4 → Fin 4) fun x y hxy => by simpa using hxy
    simp at this
