import OMAStatements.S_arxiv_2212_12764_c2

-- Agent: Muse (Roxy)
-- Model: Muse Spark
-- Reduction arxiv-2212.12764-c2.R1 of the small quasi-kernel conjecture
-- Source: https://arxiv.org/abs/2212.12764 (Allan van Hulst,
--   A Result on the Small Quasi-Kernel Conjecture); conjecture of
--   P. L. Erdős and L. A. Székely (1976).
-- Split: H1 is the bipartite case, proved below as `H1_holds` (the smaller
--   part of a bipartition is a quasi-kernel: it is independent, and every
--   vertex outside it has an in-neighbour in it since the digraph is
--   source-free and every arc crosses the bipartition). H2 is the remaining
--   non-bipartite case, which is the open core of the conjecture.

namespace OMA.R_arxiv_2212_12764_c2_R1
open OMA.S_arxiv_2212_12764_c2

/-- The digraph `A` is bipartite: its vertices can be 2-coloured so that
every arc joins vertices of different colours. -/
def IsBipartite {V : Type} (A : V → V → Prop) : Prop :=
  ∃ c : V → Bool, ∀ u v : V, A u v → c u ≠ c v

/-- H1: the small quasi-kernel conjecture for bipartite digraphs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (A : V → V → Prop),
    (∀ v, ¬ A v v) → (∀ v, ∃ u, A u v) → IsBipartite A →
    ∃ Q : Finset V, IsQuasiKernel A Q ∧ 2 * Q.card ≤ Fintype.card V

/-- H2: the small quasi-kernel conjecture for non-bipartite digraphs. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (A : V → V → Prop),
    (∀ v, ¬ A v v) → (∀ v, ∃ u, A u v) → ¬ IsBipartite A →
    ∃ Q : Finset V, IsQuasiKernel A Q ∧ 2 * Q.card ≤ Fintype.card V

/-- The bipartite case: the smaller part of a bipartition is a
quasi-kernel with at most half of the vertices. -/
theorem H1_holds : H1 := by
  intro V _ A _hloop hsrc hbip
  obtain ⟨c, hc⟩ := hbip
  -- Each part of the bipartition is a quasi-kernel.
  have hpart : ∀ b : Bool,
      IsQuasiKernel A (Finset.univ.filter fun v => c v = b) := by
    intro b
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact hc u v huv (by rw [hu, hv])
    · intro v
      by_cases hv : c v = b
      · exact Or.inl (by simp [hv])
      · obtain ⟨u, hu⟩ := hsrc v
        have hcu : c u = b := by
          have hne := hc u v hu
          cases b <;> cases hcv : c v <;> cases hcu' : c u <;> simp_all
        exact Or.inr (Or.inl ⟨u, by simp [hcu], hu⟩)
  -- The two parts partition the vertex set, so one has at most half.
  have hcard : (Finset.univ.filter fun v => c v = false).card +
      (Finset.univ.filter fun v => c v = true).card = Fintype.card V := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V)) (p := fun v => c v = false)
    have heq : (Finset.univ.filter fun v => c v = true) =
        Finset.univ.filter (fun v => ¬ c v = false) := by
      apply Finset.filter_congr
      intro v _
      cases c v <;> simp
    rw [heq]
    exact h
  rcases le_total (Finset.univ.filter fun v => c v = false).card
      (Finset.univ.filter fun v => c v = true).card with hle | hle
  · exact ⟨_, hpart false, by omega⟩
  · exact ⟨_, hpart true, by omega⟩

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2212_12764_c2.main := by
  intro h1 h2 V _ A hloop hsrc
  by_cases hbip : IsBipartite A
  · exact h1 V A hloop hsrc hbip
  · exact h2 V A hloop hsrc hbip

end OMA.R_arxiv_2212_12764_c2_R1
