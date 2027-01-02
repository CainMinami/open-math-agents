import OMAStatements.S_arxiv_1906_06192_c2
import Mathlib

namespace Deg1906

open OMA.S_arxiv_1906_06192_c2 Finset

lemma deg_complete (n μ : ℕ) (v : Fin n) : degree (complete n μ) v = μ * (n - 1) := by
  unfold degree complete
  rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul]
  have : (univ.filter fun w : Fin n => ¬ w = v) = univ.erase v := by
    ext w; simp
  rw [this, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, mul_comm]

lemma deg_copies {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : ℕ) (v : Fin n) :
    degree (copies G a) v = a * G.degree v := by
  classical
  unfold degree copies
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_eq_sum_ones, mul_sum,
    sum_filter]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : G.Adj v w <;> simp [h]

lemma deg_add {n : ℕ} (μ a : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    degree (fun v w => complete n μ v w + copies G a v w) v = μ * (n - 1) + a * G.degree v := by
  rw [← deg_complete n μ v, ← deg_copies G a v]
  unfold degree
  rw [sum_add_distrib]

lemma deg_sub {n : ℕ} (μ a : ℕ) (h : a ≤ μ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) :
    degree (fun v w => complete n μ v w - copies G a v w) v = μ * (n - 1) - a * G.degree v := by
  have hle : ∀ w, copies G a v w ≤ complete n μ v w := by
    intro w
    classical
    unfold copies complete
    by_cases hw : w = v
    · subst hw; simp
    · split_ifs <;> omega
  rw [← deg_complete n μ v, ← deg_copies G a v]
  unfold degree
  have e := sum_tsub_distrib (s := univ) (f := fun w => complete n μ v w)
    (g := fun w => copies G a v w) (fun w _ => hle w)
  exact e

end Deg1906

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_06192_c2.main := by
  intro n μ a G _
  refine ⟨Deg1906.deg_add μ a G, fun h v => Deg1906.deg_sub μ a h G v, fun h => ?_⟩
  simp only [Deg1906.deg_sub μ a h G]
  have hd : ∀ v, a * G.degree v ≤ μ * (n - 1) := by
    intro v
    have := G.degree_lt_card_verts v
    rw [Fintype.card_fin] at this
    have h2 : G.degree v ≤ n - 1 := by omega
    exact Nat.mul_le_mul h h2
  rw [Finset.sum_tsub_distrib _ (fun v _ => hd v), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges]
  ring_nf
