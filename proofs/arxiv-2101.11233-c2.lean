import OMAStatements.S_arxiv_2101_11233_c2

namespace CutExample

def bit (i : Fin 16) : ℤ := if i.val < 6 then 1 else 0

def label (i j : Fin 16) : ℤ := if bit i = bit j then -1 else 1

def forest : List (Fin 16 × Fin 16) :=
  [(0,1),(0,2),(0,3),(4,5),(4,6),(4,7),(8,9),(10,11),(12,13),(14,15)]

lemma edgeEq (i j : Fin 16) :
    label i j = -1 + 2 * (bit i + bit j) - 4 * (bit i * bit j) := by
  unfold label bit
  split_ifs <;> simp_all

end CutExample

open CutExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2101_11233_c2.main) := by
  intro h
  have bal : (∑ i : Fin 16, ∑ j : Fin 16, if i < j then label i j else 0) = 0 := by
    decide +kernel
  obtain ⟨p, hp⟩ := h 16 (by decide) label
    (by intro i j; simp [label, eq_comm])
    (by intro i j _; unfold label; split <;> simp)
    bal forest (by decide) (by exact ⟨5, rfl⟩)
    (by simp [forest] <;> decide +kernel) (by decide +kernel) 3 (by decide +kernel)
  have total : (∑ i, bit (p i)) = 6 := by
    rw [Equiv.sum_comp p bit]
    decide +kernel
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at total
  change bit (p 0) + (bit (p 1) + (bit (p 2) + (bit (p 3) + (bit (p 4) + (bit (p 5) + (bit (p 6) + (bit (p 7) + (bit (p 8) + (bit (p 9) + (bit (p 10) + (bit (p 11) + (bit (p 12) + (bit (p 13) + (bit (p 14) + (bit (p 15)))))))))))))))) = 6 at total
  let k := bit (p 0) + bit (p 4) -
      bit (p 0) * bit (p 1) -
      bit (p 0) * bit (p 2) -
      bit (p 0) * bit (p 3) -
      bit (p 4) * bit (p 5) -
      bit (p 4) * bit (p 6) -
      bit (p 4) * bit (p 7) -
      bit (p 8) * bit (p 9) -
      bit (p 10) * bit (p 11) -
      bit (p 12) * bit (p 13) -
      bit (p 14) * bit (p 15)
  have score : (forest.map fun e => label (p e.1) (p e.2)).sum = 2 + 4 * k := by
    simp only [forest, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, edgeEq]
    dsimp [k]
    linear_combination 2 * total
  rw [score] at hp
  have bound : |2 + 4 * k| ≤ 1 := by omega
  rw [abs_le] at bound
  omega
