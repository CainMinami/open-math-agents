import OMAReductions.R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H1_R1

-- Credit: @Qwert-ly

/-!
# Counting closed walks of length four

Count two-step walks by their middle vertex and by their ordered endpoints.
Triangle-freeness restricts the endpoints to nonedges, including the diagonal.
Apply Cauchy–Schwarz first to degrees and then to codegrees on these pairs.
-/

section

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1 (edge_sum)

theorem OMA.solution : OMA.R_Erdos23_erdos_23_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro V _ G ht N e
  let c (x v : V) : ℕ := ∑ u, if G.Adj x u ∧ G.Adj u v then 1 else 0
  let S := (univ : Finset (V × V)).filter fun p => ¬ G.Adj p.1 p.2
  refine ⟨S.card, ?_, ?_⟩
  · have he : (∑ p : V × V, if G.Adj p.1 p.2 then 1 else 0) = e := by
      rw [Fintype.sum_prod_type]
      exact edge_sum G
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one] at he
    unfold S
    rw [← he, card_filter_add_card_filter_not, card_univ, Fintype.card_prod, sq]
  have row (u : V) : (∑ v, if G.Adj u v then 1 else 0) = G.degree u := by
    simp [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.sum_boole]
  have count : (∑ p ∈ S, c p.1 p.2) = ∑ u, G.degree u ^ 2 := by
    calc
      _ = ∑ p : V × V, c p.1 p.2 := by
        apply sum_subset (filter_subset _ _)
        intro p hp hout
        have hx : G.Adj p.1 p.2 := by
          by_contra hn
          exact hout (mem_filter.mpr ⟨hp, hn⟩)
        unfold c
        refine sum_eq_zero fun u _ => if_neg ?_
        intro h
        exact ht {p.1, u, p.2} (is3Clique_triple_iff.mpr ⟨h.1, hx, h.2⟩)
      _ = ∑ u, G.degree u ^ 2 := by
        unfold c
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [Fintype.sum_prod_type, sq, ← row u, sum_mul]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun v _ => ?_
        by_cases h : G.Adj x u
        · simp [h, h.symm]
        · have hn : ¬ G.Adj u x := fun ha => h ha.symm
          simp [h, hn]
  have h₁ := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun u => G.degree u)
  rw [card_univ, G.sum_degrees_eq_twice_card_edges] at h₁
  have h₂ := sq_sum_le_card_mul_sum_sq (s := S) (f := fun p => c p.1 p.2)
  have hsub : (∑ p ∈ S, c p.1 p.2 ^ 2) ≤ ∑ p : V × V, c p.1 p.2 ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
  rw [Fintype.sum_prod_type] at hsub
  calc
    e ^ 4 = (e ^ 2) ^ 2 := by rw [← pow_mul]
    _ ≤ (N * ∑ u, G.degree u ^ 2) ^ 2 := Nat.pow_le_pow_left h₁ 2
    _ = N ^ 2 * (∑ p ∈ S, c p.1 p.2) ^ 2 := by rw [mul_pow, count]
    _ ≤ N ^ 2 * (S.card * ∑ p ∈ S, c p.1 p.2 ^ 2) := Nat.mul_le_mul_left _ h₂
    _ ≤ N ^ 2 * S.card * (∑ x, ∑ v, c x v ^ 2) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_left _ hsub

end
