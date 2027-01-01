import OMAReductions.R_oeis_a003075_R2_H1_R2
import Mathlib

open OMA.S_oeis_a003075 Finset

private def weight {n : ℕ} (v : Fin n → ℕ) : ℕ :=
  ∑ i, (n-i.val) * v i

private theorem weight_step {n : ℕ} (v : Fin n → ℕ) (i j : Fin n) (h : i < j) :
    weight (comparator (i,j) v) ≤ weight v ∧
    (v j < v i → weight (comparator (i,j) v) < weight v) := by
  let w := comparator (i,j) v
  have hj : j ∈ (univ : Finset (Fin n)).erase i := by simp [h.ne']
  have splitW (u : Fin n → ℕ) : weight u =
      (∑ k ∈ (univ.erase i).erase j, (n-k.val) * u k) +
        (n-j.val) * u j + (n-i.val) * u i := by
    unfold weight
    rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ hj]
  have he : (∑ k ∈ (univ.erase i).erase j, (n-k.val) * w k) =
      ∑ k ∈ (univ.erase i).erase j, (n-k.val) * v k := by
    refine sum_congr rfl ?_
    intro k hk
    simp only [mem_erase] at hk
    simp [w, comparator, hk.1, hk.2.1]
  have hi : w i = min (v i) (v j) := by simp [w,comparator]
  have hj' : w j = max (v i) (v j) := by simp [w,comparator,h.ne']
  change weight w ≤ weight v ∧ (v j < v i → weight w < weight v)
  rw [splitW w, splitW v, he, hi, hj']
  rcases le_or_gt (v i) (v j) with hv|hv
  · simp [min_eq_left hv, max_eq_right hv, hv.not_gt]
  · rw [min_eq_right hv.le, max_eq_left hv.le]
    have p := Nat.mul_lt_mul_of_pos_left hv (show 0 < n-i.val-(n-j.val) by omega)
    rw [Nat.sub_mul (n-i.val) (n-j.val) (v j), Nat.sub_mul (n-i.val) (n-j.val) (v i)] at p
    have h₁ := Nat.mul_le_mul_right (v i) (show n-j.val ≤ n-i.val by omega)
    have h₂ := Nat.mul_le_mul_right (v j) (show n-j.val ≤ n-i.val by omega)
    omega

theorem OMA.solution : OMA.R_oeis_a003075_R2_H1_R2.H2 := by
  classical
  intro n
  let cost (L : List (Fin n × Fin n)) :=
    ∑ x : Fin n → Fin 2, weight (run L (fun i => (x i).val))
  let costs := {s : ℕ | ∃ L, (∀ c ∈ L, c.1 < c.2) ∧ cost L = s}
  have hn : costs.Nonempty := ⟨_, [], by simp, rfl⟩
  obtain ⟨L,hl,hc⟩ := Nat.sInf_mem hn
  refine ⟨L,hl,?_⟩
  intro x i j hij
  by_contra! h
  have lt : i < j := lt_of_le_of_ne hij (by rintro rfl; omega)
  let K := L ++ [(i,j)]
  have hk : cost K ∈ costs := by
    refine ⟨K,?_,rfl⟩
    intro c hc'
    rcases List.mem_append.mp hc' with ha | ha
    · exact hl c ha
    · obtain rfl := List.mem_singleton.mp ha
      exact lt
  have drop : cost K < cost L := by
    have eq (v : Fin n → ℕ) : run K v = comparator (i,j) (run L v) := by
      simp [run,K]
    unfold cost
    apply sum_lt_sum
    · intro y _
      rw [eq]
      exact (weight_step _ i j lt).1
    · refine ⟨x,mem_univ _,?_⟩
      rw [eq]
      exact (weight_step _ i j lt).2 h
  exact (Nat.sInf_le hk).not_gt (by rwa [← hc])

