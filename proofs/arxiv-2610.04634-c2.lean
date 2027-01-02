import OMAStatements.S_arxiv_2610_04634_c2
import Mathlib

namespace L3KB04634

open OMA.S_arxiv_2610_04634_c2

abbrev P := PresentedGroup rels

/-- Images of the generators in `ℤ × ℤ`. -/
def img : Fin 4 → Multiplicative (ℤ × ℤ)
  | 0 => Multiplicative.ofAdd (-1, 0)
  | 1 => Multiplicative.ofAdd (0, -1)
  | 2 => Multiplicative.ofAdd (1, 0)
  | 3 => Multiplicative.ofAdd (0, 1)

lemma img_rels : ∀ r ∈ rels, FreeGroup.lift img r = 1 := by
  intro r hr
  simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
  · apply Multiplicative.toAdd.injective
    simp [img]

noncomputable def φ : P →* Multiplicative (ℤ × ℤ) := PresentedGroup.toGroup img_rels

lemma comm : Commute (PresentedGroup.of 2 : P) (PresentedGroup.of 3) := by
  have h : (PresentedGroup.mk rels (a₂ * b₂ * a₂⁻¹ * b₂⁻¹)) = 1 :=
    PresentedGroup.one_of_mem (by simp [rels])
  simp only [map_mul, map_inv] at h
  have h1 := mul_inv_eq_one.mp h
  exact (mul_inv_eq_iff_eq_mul.mp h1)

lemma rel_a : (PresentedGroup.of 0 : P) = (PresentedGroup.of 2)⁻¹ := by
  have h : (PresentedGroup.mk rels (a₁ * a₂)) = 1 := PresentedGroup.one_of_mem (by simp [rels])
  rw [map_mul] at h
  exact eq_inv_of_mul_eq_one_left h

lemma rel_b : (PresentedGroup.of 1 : P) = (PresentedGroup.of 3)⁻¹ := by
  have h : (PresentedGroup.mk rels (b₁ * b₂)) = 1 := PresentedGroup.one_of_mem (by simp [rels])
  rw [map_mul] at h
  exact eq_inv_of_mul_eq_one_left h

noncomputable def ψ : Multiplicative (ℤ × ℤ) →* P where
  toFun x := (PresentedGroup.of 2 : P) ^ (Multiplicative.toAdd x).1 *
    (PresentedGroup.of 3 : P) ^ (Multiplicative.toAdd x).2
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
    have hc := comm.zpow_zpow (Multiplicative.toAdd y).1 (Multiplicative.toAdd x).2
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc, hc.eq, mul_assoc]

lemma φ_of (i : Fin 4) : φ (PresentedGroup.of i) = img i := PresentedGroup.toGroup.of img_rels

noncomputable def e : P ≃* Multiplicative (ℤ × ℤ) :=
  { φ with
    invFun := ψ
    left_inv := fun g => by
      have : ψ.comp φ = MonoidHom.id P := PresentedGroup.ext (fun i => by
        fin_cases i <;> simp [φ_of, ψ, img, rel_a, rel_b])
      exact DFunLike.congr_fun this g
    right_inv := fun x => by
      show φ (ψ x) = x
      simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_zpow, φ_of, img]
      rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
      apply Multiplicative.toAdd.injective
      simp only [toAdd_ofAdd]
      ext <;> simp }

lemma e_of (i : Fin 4) : e (PresentedGroup.of i) = img i := φ_of i

end L3KB04634

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04634_c2.main := by
  refine ⟨L3KB04634.e, L3KB04634.e_of 2, L3KB04634.e_of 3, L3KB04634.e_of 0, L3KB04634.e_of 1, ?_⟩
  simp only [L3KB04634.e_of, L3KB04634.img, toAdd_ofAdd]
  norm_num
