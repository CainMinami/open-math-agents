import OMAStatements.S_arxiv_1805_03186_c2

open OMA.S_arxiv_1805_03186_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1805_03186_c2.main) := by
  intro h
  have forest : Hidden 2 224 230 := by
    refine ⟨by decide, by decide, ?_⟩
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨q, _, hx, hy⟩ := h 2 (by decide) 224 230 forest
  have rows : Solves (fun i => ∏ j, q (i, j)) 223 := hx.1
  have cols : Solves (fun j => ∏ i, q (i, j)) 229 := hy.1
  have cell (i j : Fin 2) : q (i, j) ∣ Nat.gcd (224 + i.val) (230 + j.val) := by
    apply Nat.dvd_gcd
    · exact dvd_trans (Finset.dvd_prod_of_mem (fun k => q (i, k)) (Finset.mem_univ j)) (rows i)
    · exact dvd_trans (Finset.dvd_prod_of_mem (fun k => q (k, j)) (Finset.mem_univ i)) (cols j)
  have smaller : Solves (fun i => ∏ j, q (i, j)) 13 := by
    intro i
    change (∏ j : Fin 2, q (i, j)) ∣ 13 + 1 + i.val
    rw [Fin.prod_univ_two]
    apply dvd_trans (Nat.mul_dvd_mul (cell i 0) (cell i 1))
    fin_cases i <;> decide
  have impossible : 223 ≤ 13 := hx.2 smaller
  exact (by decide : ¬ 223 ≤ 13) impossible
