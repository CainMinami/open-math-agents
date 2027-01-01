import OMAStatements.S_oeis_a232248_c2

open OMA.S_oeis_a232248_c2 Finset

private def flipTwo : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private theorem twoPerms :
    (univ : Finset (Equiv.Perm (Fin 2))) = {1, flipTwo} := by
  ext σ
  simp only [mem_univ, mem_insert, mem_singleton, true_iff]
  have h : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have casesTwo : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases casesTwo (σ 0) with a | a <;> rcases casesTwo (σ 1) with b | b
  · exact (h (a.trans b.symm)).elim
  · left
    apply Equiv.ext
    intro x
    fin_cases x
    · exact a
    · exact b
  · right
    apply Equiv.ext
    intro x
    fin_cases x
    · exact a
    · exact b
  · exact (h (a.trans b.symm)).elim

private theorem meanTwo : expected 2 = 3/2 := by
  have hn : (1 : Equiv.Perm (Fin 2)) ≠ flipTwo := by
    intro e
    have h := DFunLike.congr_fun e 0
    simp [flipTwo] at h
  unfold expected
  rw [twoPerms, sum_insert (by simpa using hn), sum_singleton,
    Fintype.card_perm, Fintype.card_fin]
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a232248_c2.main) := by
  intro h
  have e := h 2 (by decide)
  rw [meanTwo, show proposed 2 = 23/12 by decide +kernel] at e
  exact (by decide +kernel : (3/2 : ℚ).den ≠ (23/12 : ℚ).den) e
