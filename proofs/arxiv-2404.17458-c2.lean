import OMAStatements.S_arxiv_2404_17458_c2
import Mathlib

namespace KC2_2404_17458

open OMA.S_arxiv_2404_17458_c2

lemma pair_eq {F E : Type} [Fintype F] [Fintype E] (edge : F × Fin 3 ≃ E × Bool) (a b : E → ℝ) :
    ∑ e : E, b e * shear edge a e =
      ∑ f : F, ∑ j : Fin 3, b (edge (f, j)).1 *
        (a (edge (f, j + 2)).1 - a (edge (f, j + 1)).1) := by
  unfold shear
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  rw [← Equiv.sum_comp edge]
  refine Fintype.sum_congr _ _ fun q => ?_
  obtain ⟨f, j⟩ := q
  have h : edge.symm (edge (f, j)) = (f, j) := edge.symm_apply_apply _
  simp only [h]

lemma face_id {F E : Type} [Fintype F] [Fintype E] (edge : F × Fin 3 ≃ E × Bool) (a b : E → ℝ) :
    faceForm edge a b = -2 * ∑ e : E, b e * shear edge a e := by
  rw [pair_eq]
  unfold faceForm
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Fin.sum_univ_three]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  ring

lemma anti {F E : Type} [Fintype F] (edge : F × Fin 3 ≃ E × Bool) (a b : E → ℝ) :
    faceForm edge a b = -faceForm edge b a := by
  unfold faceForm
  rw [neg_mul_eq_mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Fin.sum_univ_three]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  ring

end KC2_2404_17458

open KC2_2404_17458 OMA.S_arxiv_2404_17458_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_17458_c2.main := by
  intro F E _ _ edge
  refine ⟨fun a b => anti edge a b, fun a a' b h => ?_, fun a ha => ?_⟩
  · rw [face_id, face_id, h]
  · refine ⟨shear edge a, ?_⟩
    rw [face_id]
    obtain ⟨e, he⟩ : ∃ e, shear edge a e ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact ha (funext hc)
    have hpos : 0 < ∑ e' : E, shear edge a e' * shear edge a e' := by
      apply Finset.sum_pos' (fun i _ => mul_self_nonneg _)
      exact ⟨e, Finset.mem_univ _, mul_self_pos.mpr he⟩
    linarith
