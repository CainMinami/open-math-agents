import OMAStatements.S_arxiv_2003_01415_c2
import Mathlib

namespace OMA.P_arxiv_2003_01415_c2

open OMA.S_arxiv_2003_01415_c2

/-- The bilinear part of the cost. -/
def bil {n : ℕ} (x y : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, P i j * (x i * y j)

theorem bil_linear {n : ℕ} (x y : Fin n → ℝ) : IsLinearMap ℝ (bil x y) := by
  constructor
  · intro P Q
    simp only [bil, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  · intro c P
    simp only [bil, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem bil_perm {n : ℕ} (x y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    bil x y (σ.permMatrix ℝ) = ∑ i, x i * y (σ i) := by
  unfold bil
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

theorem monovary_of {n : ℕ} (x y : Fin n → ℝ) (hx : Monotone x) (hy : Monotone y) :
    Monovary x y := by
  intro i j hij
  apply hx
  by_contra h
  push_neg at h
  exact absurd (hy h.le) (not_le.mpr hij)

theorem bil_le {n : ℕ} (x y : Fin n → ℝ) (hx : Monotone x) (hy : Monotone y)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P ∈ doublyStochastic ℝ (Fin n)) :
    bil x y P ≤ ∑ i, x i * y i := by
  have hP' : P ∈ (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := hP
  rw [doublyStochastic_eq_convexHull_permMatrix] at hP'
  have hsub : {M | ∃ σ : Equiv.Perm (Fin n), σ.permMatrix ℝ = M} ⊆
      {M | bil x y M ≤ ∑ i, x i * y i} := by
    rintro M ⟨σ, rfl⟩
    simp only [Set.mem_setOf_eq]
    rw [bil_perm]
    exact (monovary_of x y hx hy).sum_mul_comp_perm_le_sum_mul
  exact convexHull_min hsub (convex_halfSpace_le (bil_linear x y) _) hP'

theorem cost_eq {n : ℕ} (x y : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (hP : IsDS P) :
    cost x y P = ∑ i, x i ^ 2 + ∑ j, y j ^ 2 - 2 * bil x y P := by
  obtain ⟨_, hrow, hcol⟩ := hP
  have e1 : ∑ i, ∑ j, P i j * x i ^ 2 = ∑ i, x i ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_mul, hrow i, one_mul]
  have e2 : ∑ i, ∑ j, P i j * y j ^ 2 = ∑ j, y j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_mul, hcol j, one_mul]
  have e3 : cost x y P = ∑ i, ∑ j, P i j * x i ^ 2 + ∑ i, ∑ j, P i j * y j ^ 2
      - 2 * bil x y P := by
    unfold cost bil
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [e3, e1, e2]

end OMA.P_arxiv_2003_01415_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_01415_c2.main := by
  intro n x y hx hy
  have hid : OMA.S_arxiv_2003_01415_c2.IsDS (fun i j : Fin n => if i = j then (1 : ℝ) else 0) := by
    refine ⟨fun i j => by dsimp only; split_ifs <;> norm_num, fun i => by simp, fun j => by simp⟩
  constructor
  · refine ⟨_, hid, ?_⟩
    unfold OMA.S_arxiv_2003_01415_c2.cost
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp
  · rintro c ⟨P, hP, rfl⟩
    have hmem : (Matrix.of P) ∈ doublyStochastic ℝ (Fin n) := by
      rw [mem_doublyStochastic_iff_sum]
      exact hP
    have hb := OMA.P_arxiv_2003_01415_c2.bil_le x y hx hy _ hmem
    rw [OMA.P_arxiv_2003_01415_c2.cost_eq x y P hP]
    have hsq : ∑ i, (x i - y i) ^ 2 = ∑ i, x i ^ 2 + ∑ i, y i ^ 2 - 2 * ∑ i, x i * y i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [hsq]
    have : OMA.P_arxiv_2003_01415_c2.bil x y (Matrix.of P) =
        OMA.P_arxiv_2003_01415_c2.bil x y P := rfl
    linarith
