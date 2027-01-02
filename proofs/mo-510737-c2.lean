import OMAStatements.S_mo_510737_c2
import Mathlib

namespace Twist510737

open OMA.S_mo_510737_c2

variable {n : ℕ} [NeZero n]

theorem F_eq_dft (u : ZMod n → ℂ) (r : ZMod n) : F u r = ZMod.dft u (-r) := by
  rw [ZMod.dft_apply, F]
  apply Finset.sum_congr rfl; intro j _
  rw [smul_eq_mul, mul_neg, neg_neg]

/-- An inverse of `F`. -/
noncomputable def G (v : ZMod n → ℂ) : ZMod n → ℂ := ZMod.dft.symm (fun r => v (-r))

theorem F_G (v : ZMod n → ℂ) : F (G v) = v := by
  funext r; rw [F_eq_dft, G, LinearEquiv.apply_symm_apply, neg_neg]

theorem G_F (u : ZMod n → ℂ) : G (F u) = u := by
  have : (fun r => F u (-r)) = ZMod.dft u := by
    funext r; rw [F_eq_dft, neg_neg]
  rw [G, this, LinearEquiv.symm_apply_apply]

theorem F_shift (u : ZMod n → ℂ) (j r : ZMod n) :
    ∑ b, (ZMod.stdAddChar ((b - j) * r) : ℂ) * u (b - j) = F u r := by
  rw [F]
  exact Fintype.sum_equiv (Equiv.subRight j) _ _ (fun b => rfl)

theorem inner (x y : ZMod n → ℂ) (α β : ZMod n) :
    ∑ b, ∑ j, (ZMod.stdAddChar (b * β) : ℂ) * ((ZMod.stdAddChar (j * (α - β)) : ℂ) * x j * y (b - j)) =
      ∑ b', (∑ j, (ZMod.stdAddChar (j * α) : ℂ) * x j) * ((ZMod.stdAddChar (b' * β) : ℂ) * y b') := by
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  have h := F_shift y j β
  rw [F] at h
  rw [← h, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  have he : (ZMod.stdAddChar (b * β) : ℂ) * (ZMod.stdAddChar (j * (α - β)) : ℂ) =
      (ZMod.stdAddChar (j * α) : ℂ) * (ZMod.stdAddChar ((b - j) * β) : ℂ) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
  linear_combination (x j * y (b - j)) * he

end Twist510737

open Twist510737 OMA.S_mo_510737_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_510737_c2.main := by
  intro n _ c d hcd
  have hdc : d * c = 1 := by rw [mul_comm]; exact hcd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y
    funext α β
    rw [Matrix.mul_apply]
    simp only [O, L, R, F, twisted]
    have hca : c * (d * (α - β)) = α - β := by rw [← mul_assoc, hcd, one_mul]
    rw [hca]
    -- expand the left side
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    -- reindex the right side by i = d * α - t
    rw [← Fintype.sum_equiv (Equiv.subLeft (d * α)) (fun i => _) _ (fun _ => rfl)]
    apply Finset.sum_congr rfl; intro i _
    simp only [Equiv.subLeft_apply]
    have hY : d * (α - β) - (d * α - i) = i - d * β := by ring
    rw [hY]
    exact inner _ _ α β
  · rw [Function.bijective_iff_has_inverse]
    refine ⟨fun M a => G (fun β => M (c * a + β) β), ?_, ?_⟩
    · intro T; funext a
      simp only [O]
      have : ∀ β, d * (c * a + β - β) = a := by
        intro β; rw [add_sub_cancel_right, ← mul_assoc, hdc, one_mul]
      simp only [this]; rw [G_F]
    · intro M; funext α β
      simp only [O, F_G]
      congr 1; rw [← mul_assoc, hcd, one_mul]; ring
  · rw [Function.bijective_iff_has_inverse]
    refine ⟨fun M k => G (fun r => M r (d * r - k)), ?_, ?_⟩
    · intro X; funext k
      simp only [L]
      have : ∀ r, d * r - (d * r - k) = k := by intro r; ring
      simp only [this]; rw [G_F]
    · intro M; funext α t
      simp only [L, F_G]
      congr 1; ring
  · rw [Function.bijective_iff_has_inverse]
    refine ⟨fun M k => G (fun β => M (k + d * β) β), ?_, ?_⟩
    · intro Y; funext k
      simp only [R]
      have : ∀ β, k + d * β - d * β = k := by intro β; ring
      simp only [this]; rw [G_F]
    · intro M; funext t β
      simp only [R, F_G]
      congr 1; ring
