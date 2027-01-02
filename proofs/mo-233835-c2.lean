import OMAStatements.S_mo_233835_c2
import Mathlib

open Polynomial

namespace W2_233835

theorem split_C (F : ℂ[X]) : ∃ p q : ℂ[X], F = p * q ∧
    p.natDegree = F.natDegree / 2 ∧ q.natDegree = F.natDegree - F.natDegree / 2 := by
  by_cases hF : F = 0
  · exact ⟨0, 0, by simp [hF], by simp [hF], by simp [hF]⟩
  have hc : Multiset.card F.roots = F.natDegree := IsAlgClosed.card_roots_eq_natDegree
  obtain ⟨l, hl⟩ := Quot.exists_rep F.roots
  have hs : F.roots = (↑(l.take (F.natDegree / 2)) : Multiset ℂ) + ↑(l.drop (F.natDegree / 2)) := by
    rw [Multiset.coe_add, List.take_append_drop]; exact hl.symm
  have hlen : l.length = F.natDegree := by
    rw [← hc, ← hl]; rfl
  have hlc : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hF
  refine ⟨C F.leadingCoeff * ((↑(l.take (F.natDegree / 2)) : Multiset ℂ).map (fun a => X - C a)).prod,
    ((↑(l.drop (F.natDegree / 2)) : Multiset ℂ).map (fun a => X - C a)).prod, ?_, ?_, ?_⟩
  · conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hc, hs]
    rw [Multiset.map_add, Multiset.prod_add, mul_assoc]
  · rw [natDegree_C_mul hlc, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.coe_card,
      List.length_take, hlen]
    omega
  · rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.coe_card, List.length_drop, hlen]

theorem quad (f : ℤ[X]) (hf : f.natDegree = 2) :
    f.comp (f + X) = f * (C (1 + f.coeff 1) + C (2 * f.coeff 2) * X + C (f.coeff 2) * f) ∧
    (C (1 + f.coeff 1) + C (2 * f.coeff 2) * X + C (f.coeff 2) * f).natDegree = 2 ∧
    (f.comp (f + X)).natDegree = 4 := by
  have hf2 : f = C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
    conv_lhs => rw [f.as_sum_range' 3 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← C_mul_X_pow_eq_monomial]; ring
  have ha : f.coeff 2 ≠ 0 := by
    have := f.leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hf)
    rwa [leadingCoeff, hf] at this
  set a := f.coeff 2; set b := f.coeff 1; set c := f.coeff 0
  have h1 : f.comp (f + X) = f * (C (1 + b) + C (2 * a) * X + C a * f) := by
    conv_lhs => rw [hf2]
    simp only [add_comp, mul_comp, C_comp, X_comp, pow_comp]
    rw [hf2]; simp only [C_add, C_mul, C_1, C_ofNat]; ring
  have hq : (C (1 + b) + C (2 * a) * X + C a * f).natDegree = 2 := by
    have : C (1 + b) + C (2 * a) * X + C a * f = C (a * a) * X ^ 2 + C (2 * a + a * b) * X + C (1 + b + a * c) := by
      rw [hf2]; simp only [C_add, C_mul, C_1, C_ofNat]; ring
    rw [this, natDegree_quadratic (mul_ne_zero ha ha)]
  refine ⟨h1, hq, ?_⟩
  rw [h1, natDegree_mul (by rintro rfl; simp at hf) (by rintro h; rw [h] at hq; simp at hq), hf, hq]

end W2_233835

theorem OMA.solution : type_of% @OMA.S_mo_233835_c2.main := by
  refine ⟨fun f hf => W2_233835.quad f hf, fun f g => ?_⟩
  obtain ⟨p, q, h1, h2, h3⟩ := W2_233835.split_C ((f.comp g).map (Int.castRingHom ℂ))
  have hd : ((f.comp g).map (Int.castRingHom ℂ)).natDegree = (f.comp g).natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) _
  exact ⟨p, q, h1, hd ▸ h2, hd ▸ h3⟩
