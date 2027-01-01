import OMAStatements.S_arxiv_2101_08249_c2
import Mathlib

open Finset
namespace W2101_08249
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem T_eq : #{p : V × V × V | G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.1 p.2.2} =
    ∑ u, ∑ v, if G.Adj u v then #(G.neighborFinset u ∩ G.neighborFinset v) else 0 := by
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with h
  · simp only [h, true_and]
    rw [← card_filter]
    congr 1
    ext w; simp [SimpleGraph.mem_neighborFinset, and_comm]
  · simp [h]

theorem inter_ge (u v : V) :
    (G.degree u : ℤ) + G.degree v - Fintype.card V ≤ #(G.neighborFinset u ∩ G.neighborFinset v) := by
  have h1 := card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  have h2 : #(G.neighborFinset u ∪ G.neighborFinset v) ≤ Fintype.card V := card_le_univ _
  rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  omega

omit [DecidableEq V] in
theorem sum_adj (u : V) (f : V → ℤ) :
    ∑ v, (if G.Adj u v then f v else 0) = ∑ v ∈ G.neighborFinset u, f v := by
  rw [← sum_filter]; congr 1; ext v; simp

theorem deg_eq (u : V) : ∑ v, (if G.Adj u v then (1 : ℤ) else 0) = G.degree u := by
  rw [sum_adj]; simp

theorem main_aux :
    2 * (#G.edgeFinset : ℤ) * (4 * #G.edgeFinset - (Fintype.card V : ℤ) ^ 2) ≤
      (Fintype.card V : ℤ) *
        #{p : V × V × V | G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.1 p.2.2} := by
  set n : ℤ := (Fintype.card V : ℤ) with hn
  set m : ℤ := (#G.edgeFinset : ℤ) with hm
  set S : ℤ := ∑ u, (G.degree u : ℤ) * G.degree u with hS
  have hsum : ∑ u, (G.degree u : ℤ) = 2 * m := by
    have := G.sum_degrees_eq_twice_card_edges
    rw [hm]; exact_mod_cast this
  have hT : (#{p : V × V × V | G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.1 p.2.2} : ℤ) ≥
      ∑ u, ∑ v, (if G.Adj u v then ((G.degree u : ℤ) + G.degree v - n) else 0) := by
    rw [T_eq]; push_cast
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    split_ifs
    · exact inter_ge G u v
    · exact le_rfl
  have hsplit : ∑ u, ∑ v, (if G.Adj u v then ((G.degree u : ℤ) + G.degree v - n) else 0) =
      ∑ u, ∑ v, (if G.Adj u v then (G.degree u : ℤ) else 0) +
      ∑ u, ∑ v, (if G.Adj u v then (G.degree v : ℤ) else 0) -
      n * ∑ u, ∑ v, (if G.Adj u v then (1 : ℤ) else 0) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have h1 : ∑ u, ∑ v, (if G.Adj u v then (G.degree u : ℤ) else 0) = S := by
    refine sum_congr rfl fun u _ => ?_
    rw [show (fun v => if G.Adj u v then (G.degree u : ℤ) else 0) =
      fun v => (G.degree u : ℤ) * (if G.Adj u v then (1 : ℤ) else 0) by
        funext v; split_ifs <;> simp]
    rw [← mul_sum, deg_eq]
  have h2 : ∑ u, ∑ v, (if G.Adj u v then (G.degree v : ℤ) else 0) = S := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [show (fun u => if G.Adj u v then (G.degree v : ℤ) else 0) =
      fun u => (G.degree v : ℤ) * (if G.Adj v u then (1 : ℤ) else 0) by
        funext u
        by_cases h : G.Adj u v
        · simp [h, h.symm]
        · have h' : ¬ G.Adj v u := fun h2 => h h2.symm
          simp [h, h']]
    rw [← mul_sum, deg_eq]
  have h3 : ∑ u, ∑ v, (if G.Adj u v then (1 : ℤ) else 0) = 2 * m := by
    simp_rw [deg_eq]; exact hsum
  have hCS : (∑ u, (G.degree u : ℤ)) ^ 2 ≤ S * n := by
    have := sum_mul_sq_le_sq_mul_sq univ (fun u => (G.degree u : ℤ)) (fun _ => (1 : ℤ))
    simp only [mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul] at this
    have e : S = ∑ i, (G.degree i : ℤ) ^ 2 := by
      rw [hS]; exact sum_congr rfl fun u _ => (sq _).symm
    rw [e, hn]; exact this
  rw [hsplit, h1, h2, h3] at hT
  rw [hsum] at hCS
  have hn0 : 0 ≤ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hT hn0]

end W2101_08249

open OMA.S_arxiv_2101_08249_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08249_c2.main := by
  intro V _ _ G _
  exact W2101_08249.main_aux G
