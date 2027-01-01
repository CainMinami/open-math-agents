import OMAStatements.S_arxiv_1910_09751_c2
import Mathlib

namespace W_wd00_a

open OMA.S_arxiv_1910_09751_c2

theorem inv_of_iso {A B : Type} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    (P : Pique ℤ A) (Q : Pique ℤ B) (m : ℤ) (h : Isomorphic P Q) :
    RightDivBy P m → RightDivBy Q m := by
  obtain ⟨e, hr, -⟩ := h
  intro hP x
  obtain ⟨y, hy⟩ := hP (e.symm x)
  refine ⟨e y, ?_⟩
  have h1 : e (P.right (e.symm x)) = Q.right x := by rw [hr]; simp
  have h2 : e (P.right (e.symm x) - e.symm x) = e (m • y) := by rw [hy]
  rw [map_sub, h1, LinearEquiv.apply_symm_apply, map_zsmul] at h2
  exact h2

theorem iso_symm {A B : Type} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    (P : Pique ℤ A) (Q : Pique ℤ B) (h : Isomorphic P Q) : Isomorphic Q P := by
  obtain ⟨e, hr, hl⟩ := h
  refine ⟨e.symm, fun a => ?_, fun a => ?_⟩
  · apply e.injective
    rw [LinearEquiv.apply_symm_apply, hr, LinearEquiv.apply_symm_apply]
  · apply e.injective
    rw [LinearEquiv.apply_symm_apply, hl, LinearEquiv.apply_symm_apply]

theorem div2 : RightDivBy (unip ℤ 2) 2 := by
  intro x
  refine ⟨![x 1, 0], ?_⟩
  ext i
  fin_cases i <;> simp [unip, shear]

theorem not_div1 : ¬ RightDivBy (unip ℤ 1) 2 := by
  intro h
  obtain ⟨y, hy⟩ := h ![0, 1]
  have := congrFun hy 0
  simp [unip, shear] at this
  omega

/-- The rational conjugacy `diag(1, 2)`. -/
def dg : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun v := ![v 0, 2 * v 1]
  invFun v := ![v 0, v 1 / 2]
  map_add' v w := by ext i; fin_cases i <;> simp; ring
  map_smul' r v := by ext i; fin_cases i <;> simp; ring
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp; ring

theorem qiso : Isomorphic (unip ℚ 2) (unip ℚ 1) := by
  refine ⟨dg, fun a => ?_, fun a => ?_⟩
  · ext i
    fin_cases i <;> simp [unip, shear, dg]
  · rfl

end W_wd00_a

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_09751_c2.main := by
  refine ⟨fun A B _ _ _ _ P Q m h => ⟨W_wd00_a.inv_of_iso P Q m h,
    W_wd00_a.inv_of_iso Q P m (W_wd00_a.iso_symm P Q h)⟩, W_wd00_a.div2, W_wd00_a.not_div1,
    fun h => W_wd00_a.not_div1 ((W_wd00_a.inv_of_iso _ _ 2 h) W_wd00_a.div2), W_wd00_a.qiso⟩
