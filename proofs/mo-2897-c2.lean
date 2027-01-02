import OMAStatements.S_mo_2897_c2
import Mathlib

namespace SicC2

open OMA.S_mo_2897_c2 ComplexConjugate

variable {d : ℕ} [NeZero d]


lemma star_e (y : ZMod d) : star (ZMod.stdAddChar y : ℂ) = ZMod.stdAddChar (-y) := by
  rw [AddChar.map_neg_eq_inv]
  have h : ‖(ZMod.stdAddChar y : ℂ)‖ = 1 := by rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
  have h2 : (ZMod.stdAddChar y : ℂ) * conj (ZMod.stdAddChar y) = 1 := by rw [Complex.mul_conj', h]; simp
  exact (eq_inv_of_mul_eq_one_right h2)

lemma ov_eq (a b : ZMod d) (v : ZMod d → ℂ) :
    overlap d a b v = ∑ j, (star (v (j + a)) * v j) * ZMod.stdAddChar (b * j) := by
  unfold overlap weyl
  refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun k => ?_
  simp only [Equiv.subRight_apply, sub_add_cancel]
  ring

lemma parseval (f : ZMod d → ℂ) :
    ∑ b, ‖∑ j, f j * ZMod.stdAddChar (b * j)‖ ^ 2 = (d : ℝ) * ∑ j, ‖f j‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, Finset.sum_mul_sum]
  have key : ∀ j l : ZMod d, ∑ b : ZMod d, f j * ZMod.stdAddChar (b * j) * (conj (f l) * conj (ZMod.stdAddChar (b * l)))
      = f j * conj (f l) * (if j - l = 0 then (d : ℂ) else 0) := by
    intro j l
    have : ∀ b : ZMod d, f j * ZMod.stdAddChar (b * j) * (conj (f l) * conj (ZMod.stdAddChar (b * l)))
        = f j * conj (f l) * ZMod.stdAddChar (b * (j - l)) := by
      intro b
      have hs : conj (ZMod.stdAddChar (b * l)) = ZMod.stdAddChar (-(b * l)) := star_e _
      rw [hs, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    simp_rw [this, ← Finset.mul_sum]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar d), ZMod.card]
    split_ifs <;> simp
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm]
  simp_rw [key, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

end SicC2

open OMA.S_mo_2897_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_2897_c2.main := by
  intro d _ v hv
  have total : ∑ a, ∑ b, ‖overlap d a b v‖ ^ 2 = (d : ℝ) := by
    simp_rw [SicC2.ov_eq, SicC2.parseval, ← Finset.mul_sum]
    have h1 : ∑ a : ZMod d, ∑ j, ‖star (v (j + a)) * v j‖ ^ 2 = 1 := by
      simp_rw [norm_mul, norm_star, mul_pow]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      have h2 : ∀ j : ZMod d, ∑ a, ‖v (j + a)‖ ^ 2 = 1 := fun j => by
        rw [← hv]; exact Fintype.sum_equiv (Equiv.addLeft j) _ _ fun a => rfl
      simp_rw [h2, one_mul, hv]
    rw [h1, mul_one]
  refine ⟨total, fun hd c hc => ?_⟩
  have h00 : ‖overlap d 0 0 v‖ ^ 2 = 1 := by
    have : overlap d 0 0 v = ∑ k, ((‖v k‖ ^ 2 : ℝ) : ℂ) := by
      unfold overlap weyl
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [zero_mul, AddChar.map_zero_eq_one, sub_zero, one_mul]
      push_cast; exact Complex.conj_mul' _
    rw [this, ← Complex.ofReal_sum, hv]; simp
  rw [← Fintype.sum_prod_type' (f := fun a b => ‖overlap d a b v‖ ^ 2),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ ((0 : ZMod d), (0 : ZMod d)))] at total
  have hrest : ∑ x ∈ Finset.univ.erase ((0 : ZMod d), (0 : ZMod d)), ‖overlap d x.1 x.2 v‖ ^ 2
      = ((d : ℝ) * d - 1) * c ^ 2 := by
    rw [Finset.sum_congr rfl fun x hx => by
      rw [hc x.1 x.2 (by simpa using (Finset.mem_erase.1 hx).1)]]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    have : 1 ≤ d * d := Nat.one_le_iff_ne_zero.2 (by positivity)
    push_cast [this]; ring
  simp only at total
  rw [h00, hrest] at total
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < d - 1 := by linarith
  rw [eq_div_iff (by linarith)]
  have : ((d : ℝ) - 1) * (c ^ 2 * (d + 1) - 1) = 0 := by linear_combination total
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith
