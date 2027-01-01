import OMAStatements.S_arxiv_2012_02617_c2
import Mathlib

namespace WE02c

open OMA.S_arxiv_2012_02617_c2

lemma conj_eq {m n : ℕ} (r : Fin m → ℕ) (j : Fin n) :
    conjugate r j = ∑ i, if j.val < r i then 1 else 0 := by
  unfold conjugate
  rw [Finset.card_filter]

lemma row_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (hA : ∀ i j, A i j ≤ 1) (i : Fin m)
    (J : Finset (Fin n)) : ∑ j ∈ J, A i j ≤ min J.card (rowSum A i) := by
  apply le_min
  · calc ∑ j ∈ J, A i j ≤ ∑ _j ∈ J, 1 := Finset.sum_le_sum (fun j _ => hA i j)
      _ = J.card := by simp
  · unfold rowSum
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ J)

lemma count_eq {n k : ℕ} (hk : k ≤ n) (a : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), (if j.val < a then 1 else 0)
      = min k a := by
  rw [← Finset.card_filter, Finset.filter_filter]
  have : (Finset.univ.filter (fun j : Fin n => j.val < k ∧ j.val < a)) =
      Finset.univ.filter (fun j : Fin n => j.val < min k a) := by
    ext j
    simp
  rw [this, Fin.card_filter_val_lt]
  omega

end WE02c

open OMA.S_arxiv_2012_02617_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02617_c2.main := by
  intro m n
  refine ⟨?_, ?_⟩
  · intro A hA k hk J hJ
    have lhs : ∑ j ∈ J, colSum A j = ∑ i, ∑ j ∈ J, A i j := by
      unfold colSum
      exact Finset.sum_comm
    have rhs : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), conjugate (rowSum A) j =
        ∑ i, min k (rowSum A i) := by
      simp_rw [WE02c.conj_eq]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => WE02c.count_eq hk _)
    rw [lhs, rhs]
    apply Finset.sum_le_sum
    intro i _
    have := WE02c.row_le A hA i J
    rw [hJ] at this
    exact this
  · intro r hr
    refine ⟨fun i j => if j.val < r i then 1 else 0, ?_, ?_, ?_⟩
    · intro i j
      show (if j.val < r i then 1 else 0) ≤ 1
      split_ifs <;> omega
    · funext i
      unfold rowSum
      rw [← Finset.card_filter, Fin.card_filter_val_lt]
      have := hr i
      omega
    · funext j
      unfold colSum
      rw [WE02c.conj_eq]
