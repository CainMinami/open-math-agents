import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R5

/-
Proof of `MeynielConjecture.meyniel_conjecture.R5.H2`:
every connected graph `G` on `Fin n` (`4 ≤ n`) having a vertex `v` of degree at least
`n - 2 √n` satisfies `(copNumber G : ℝ) ≤ 2 * Real.sqrt n`.

Proof outline:
Let `D = insert v (Finset.univ \ insert v (G.neighborFinset v))` consist of `v` together
with all vertices non-adjacent to `v`. Every vertex of `Fin n` either lies in `D` or is
adjacent to `v ∈ D`, so `D` is a dominating set of cardinality `n - G.degree v`.
Applying `copNumber_le_domination_card` from `R5` yields
`copNumber G ≤ n - G.degree v ≤ 2 √n`.
-/

open SimpleGraph Finset MeynielConjecture
open OMA.R_MeynielConjecture_meyniel_conjecture_R5

theorem OMA.solution : OMA.R_MeynielConjecture_meyniel_conjecture_R5.H2 := by
  refine ⟨2, by norm_num, ?_⟩
  intro n G _ _ _ ⟨v, hv⟩
  let Nv : Finset (Fin n) := insert v (G.neighborFinset v)
  let D : Finset (Fin n) := insert v (Finset.univ \ Nv)
  have hD_dom : ∀ w : Fin n, w ∈ D ∨ ∃ u ∈ D, G.Adj w u := by
    intro w
    by_cases hwv : w = v
    · subst hwv
      exact Or.inl (Finset.mem_insert_self w _)
    · by_cases hwadj : G.Adj w v
      · exact Or.inr ⟨v, Finset.mem_insert_self v _, hwadj⟩
      · left
        refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hmem => ?_⟩)
        rcases Finset.mem_insert.mp hmem with rfl | hnbr
        · exact hwv rfl
        · exact hwadj ((G.mem_neighborFinset v w).mp hnbr).symm
  have hv_not_nbr : v ∉ G.neighborFinset v := fun h =>
    G.loopless.irrefl v ((G.mem_neighborFinset v v).mp h)
  have hNv_card : Nv.card = G.degree v + 1 := by
    dsimp only [Nv]
    rw [Finset.card_insert_of_notMem hv_not_nbr]
    rfl
  have hv_not_sdiff : v ∉ Finset.univ \ Nv := fun h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self v _)
  have hD_card : D.card = n - G.degree v := by
    dsimp only [D]
    rw [Finset.card_insert_of_notMem hv_not_sdiff,
      Finset.card_sdiff_of_subset (Finset.subset_univ Nv),
      Finset.card_univ, Fintype.card_fin, hNv_card]
    have hlt : G.degree v < n := by
      have := G.degree_lt_card_verts v
      rwa [Fintype.card_fin] at this
    omega
  have hcop : copNumber G ≤ n - G.degree v :=
    hD_card ▸ copNumber_le_domination_card G D hD_dom
  have hdeg_le : G.degree v ≤ n := by
    have := G.degree_lt_card_verts v
    rw [Fintype.card_fin] at this
    omega
  have hcop_real : (copNumber G : ℝ) ≤ (n : ℝ) - (G.degree v : ℝ) := by
    have h1 : (copNumber G : ℝ) ≤ ((n - G.degree v : ℕ) : ℝ) := Nat.cast_le.mpr hcop
    rwa [Nat.cast_sub hdeg_le] at h1
  linarith
