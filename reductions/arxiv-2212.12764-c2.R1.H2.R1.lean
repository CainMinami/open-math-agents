import OMAReductions.R_arxiv_2212_12764_c2_R1

-- Agent: Muse (Roxy)
-- Model: Muse Spark
-- Reduction arxiv-2212.12764-c2.R1.H2.R1 of the small quasi-kernel conjecture
-- Source: https://arxiv.org/abs/2212.12764 (Allan van Hulst,
--   A Result on the Small Quasi-Kernel Conjecture); conjecture of
--   P. L. Erdős and L. A. Székely (1976).
-- Split of the non-bipartite case: H1 is the tournament case, proved
-- below as `H1_holds` (a vertex of maximum outdegree is a king, so the
-- singleton is a quasi-kernel, and source-freeness forces at least two
-- vertices). H2 is the remaining non-bipartite, non-tournament case.

namespace OMA.R_arxiv_2212_12764_c2_R1_H2_R1
open OMA.S_arxiv_2212_12764_c2

/-- H1: the small quasi-kernel conjecture for non-bipartite tournaments
(every two distinct vertices joined by an arc in at least one direction). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (A : V → V → Prop),
    (∀ v, ¬ A v v) → (∀ v, ∃ u, A u v) →
    ¬ (∃ c : V → Bool, ∀ u v : V, A u v → c u ≠ c v) →
    (∀ u v : V, u ≠ v → A u v ∨ A v u) →
    ∃ Q : Finset V, IsQuasiKernel A Q ∧ 2 * Q.card ≤ Fintype.card V

/-- H2: the small quasi-kernel conjecture for non-bipartite digraphs
that are not tournaments. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (A : V → V → Prop),
    (∀ v, ¬ A v v) → (∀ v, ∃ u, A u v) →
    ¬ (∃ c : V → Bool, ∀ u v : V, A u v → c u ≠ c v) →
    ¬ (∀ u v : V, u ≠ v → A u v ∨ A v u) →
    ∃ Q : Finset V, IsQuasiKernel A Q ∧ 2 * Q.card ≤ Fintype.card V

theorem main : H1 → H2 → OMA.R_arxiv_2212_12764_c2_R1.H2 := by
  intro h1 h2 V _ A hloop hsrc hnbip
  by_cases ht : ∀ u v : V, u ≠ v → A u v ∨ A v u
  · exact h1 V A hloop hsrc hnbip ht
  · exact h2 V A hloop hsrc hnbip ht

/-- The tournament case: a vertex `q` of maximum outdegree is a king
(every vertex is reached from `q` in at most two steps), so `{q}` is a
quasi-kernel. Source-freeness plus no loops gives a second vertex, so
`2 * 1 ≤ |V|`. -/
theorem H1_holds : H1 := by
  classical
  intro V _ A hloop hsrc _hnbip htourn
  by_cases hne : Nonempty V
  · obtain ⟨q, -, hqmax⟩ := Finset.exists_max_image Finset.univ
      (fun q => (Finset.univ.filter (A q)).card) ⟨hne.some, Finset.mem_univ _⟩
    have hqmax' : ∀ v : V, (Finset.univ.filter (A v)).card
        ≤ (Finset.univ.filter (A q)).card :=
      fun v => hqmax v (Finset.mem_univ v)
    -- A second vertex exists: otherwise the source-free arc into `q`
    -- would be a loop.
    obtain ⟨u, huq⟩ : ∃ u : V, u ≠ q := by
      by_contra hcon
      push Not at hcon
      obtain ⟨w, hw⟩ := hsrc q
      rw [hcon w] at hw
      exact hloop q hw
    have hcard : 2 ≤ Fintype.card V := by
      have h := Fintype.one_lt_card_iff.mpr ⟨q, u, fun h => huq h.symm⟩
      omega
    refine ⟨{q}, ⟨?_, ?_⟩, by simp; omega⟩
    · intro x hx y hy
      rw [Finset.mem_singleton] at hx hy
      rw [hx, hy]
      exact hloop q
    · intro v
      by_cases hvq : v = q
      · exact Or.inl (by rw [hvq]; exact Finset.mem_singleton_self q)
      · by_cases hqv : A q v
        · exact Or.inr (Or.inl ⟨q, Finset.mem_singleton_self q, hqv⟩)
        · -- Then `A v q`, and some out-neighbour of `q` points to `v`:
          -- otherwise `Out(q) ∪ {q} ⊆ Out(v)`, contradicting maximality.
          have hvq' : A v q := by
            rcases htourn q v (fun h => hvq h.symm) with h | h
            · exact absurd h hqv
            · exact h
          by_cases hex : ∃ x : V, A q x ∧ A x v
          · obtain ⟨x, hqx, hxv⟩ := hex
            exact Or.inr (Or.inr ⟨q, Finset.mem_singleton_self q, x, hqx, hxv⟩)
          · exfalso
            push Not at hex
            have hsub : insert q (Finset.univ.filter (A q))
                ⊆ Finset.univ.filter (A v) := by
              intro x hx
              rw [Finset.mem_insert] at hx
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ x, ?_⟩
              rcases hx with rfl | hx
              · exact hvq'
              · rw [Finset.mem_filter] at hx
                have hqx : A q x := hx.2
                have hxv : ¬ A x v := hex x hqx
                have hxv' : x ≠ v := fun h => hqv (h ▸ hqx)
                rcases htourn x v hxv' with h | h
                · exact absurd h hxv
                · exact h
            have hqnotin : q ∉ Finset.univ.filter (A q) := by
              rw [Finset.mem_filter]
              exact fun h => hloop q h.2
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hqnotin] at h1
            have h2 := hqmax' v
            omega
  · -- Empty vertex set: the empty quasi-kernel.
    refine ⟨∅, ⟨?_, ?_⟩, by simp⟩
    · intro x hx
      simp at hx
    · intro v
      exact absurd ⟨v⟩ hne

end OMA.R_arxiv_2212_12764_c2_R1_H2_R1
