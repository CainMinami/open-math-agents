import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R2
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R2.H3: hypothesis H3 of reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R2
-- Credit: @Zauberio

/-!
# Algebraic & Combinatorial Invariance of Disjoint-Support Normalization (`R4.H1.R4.H2.R3.H3.R2.H3`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R2.H3`:
replacing `(u, v)` with disjoint-support `(u', v')` where `u'_i = u_i && !v_i` and
`v'_i = v_i && !u_i` cancels the common sum `c = ∑ (u_i && v_i).toNat * val_i` from both
`score d a u` and `score d a v`, thereby preserving `score d a u ≡ score d a v (mod 2^d)`,
distinctness `u ≠ v`, and the signed difference vector `sign`.
-/

namespace OMA.Proof_R4_H1_R4_H2_R3_H3_R2_H3

open Finset

private lemma two_mul_sqrt_div_two_le (n : ℕ) : 2 * (n.sqrt / 2) ≤ n := by
  have h1 : 2 * (n.sqrt / 2) ≤ n.sqrt := Nat.mul_div_le n.sqrt 2
  have h2 : n.sqrt ≤ n := Nat.sqrt_le_self n
  omega

private lemma nat_mod_cancel_add {A B C M : ℕ} (h : (A + C) % M = (B + C) % M) :
    A % M = B % M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [Nat.mod_zero] at h ⊢
    omega
  · have h1 : ((A + C : ℕ) : ZMod M) = ((B + C : ℕ) : ZMod M) :=
      (ZMod.natCast_eq_natCast_iff' (A + C) (B + C) M).mpr h
    push_cast at h1
    have h2 : (A : ZMod M) = (B : ZMod M) := add_right_cancel h1
    exact (ZMod.natCast_eq_natCast_iff' A B M).mp h2

theorem h3_main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R2.H3 := by
  intro n a out hlen
  let d := n.sqrt / 2
  have h2d_le : 2 * d ≤ n := two_mul_sqrt_div_two_le n
  let uFull := out.take n
  let vFull := out.drop n
  have huFull_len : uFull.length = n := by simp [uFull, List.length_take, hlen]; omega
  have hvFull_len : vFull.length = n := by simp [vFull, List.length_drop, hlen]; omega
  let zu := List.zipWith (fun x y => x && !y) uFull vFull
  let zv := List.zipWith (fun x y => y && !x) uFull vFull
  have hzu_len : zu.length = n := by simp [zu, List.length_zipWith, huFull_len, hvFull_len]
  have hzv_len : zv.length = n := by simp [zv, List.length_zipWith, huFull_len, hvFull_len]
  let out' := zu ++ zv
  have hout'_len : out'.length = 2 * n := by simp [out', List.length_append, hzu_len, hzv_len]; omega
  have hu'_eq : out'.take (2 * d) = zu.take (2 * d) := by
    dsimp only [out']
    rw [List.take_append_of_le_length (by omega)]
  have hv'_eq : (out'.drop n).take (2 * d) = zv.take (2 * d) := by
    dsimp only [out']
    rw [List.drop_left' hzu_len]
  have hbit_u : ∀ i : ℕ, i < 2 * d →
      (out'.take (2 * d))[i]?.getD false =
        ((out.take (2 * d))[i]?.getD false && !(((out.drop n).take (2 * d))[i]?.getD false)) := by
    intro i hi
    have hin : i < n := by omega
    rw [hu'_eq]
    have h1 : (zu.take (2 * d))[i]? = some (uFull[i]'(by omega) && !(vFull[i]'(by omega))) := by
      rw [List.getElem?_take_of_lt hi, List.getElem?_eq_getElem (by omega : i < zu.length)]
      simp [zu, List.getElem_zipWith]
    have h2 : (out.take (2 * d))[i]? = some (uFull[i]'(by omega)) := by
      rw [List.getElem?_take_of_lt hi, List.getElem?_eq_getElem (by omega : i < out.length)]
      simp [uFull, List.getElem_take]
    have h3 : ((out.drop n).take (2 * d))[i]? = some (vFull[i]'(by omega)) := by
      rw [List.getElem?_take_of_lt hi, List.getElem?_eq_getElem (by omega : i < vFull.length)]
    rw [h1, h2, h3]
    rfl
  have hbit_v : ∀ i : ℕ, i < 2 * d →
      ((out'.drop n).take (2 * d))[i]?.getD false =
        ((((out.drop n).take (2 * d))[i]?.getD false) && !((out.take (2 * d))[i]?.getD false)) := by
    intro i hi
    have hin : i < n := by omega
    rw [hv'_eq]
    have h1 : (zv.take (2 * d))[i]? = some (vFull[i]'(by omega) && !(uFull[i]'(by omega))) := by
      rw [List.getElem?_take_of_lt hi, List.getElem?_eq_getElem (by omega : i < zv.length)]
      simp [zv, List.getElem_zipWith]
    have h2 : (out.take (2 * d))[i]? = some (uFull[i]'(by omega)) := by
      rw [List.getElem?_take_of_lt hi, List.getElem?_eq_getElem (by omega : i < out.length)]
      simp [uFull, List.getElem_take]
    have h3 : ((out.drop n).take (2 * d))[i]? = some (vFull[i]'(by omega)) := by
      rw [List.getElem?_take_of_lt hi, List.getElem?_eq_getElem (by omega : i < vFull.length)]
    rw [h1, h2, h3]
    rfl
  refine ⟨hout'_len, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hbit_u i.val i.isLt, hbit_v i.val i.isLt]
    cases (out.take (2 * d))[i.val]?.getD false <;>
      cases ((out.drop n).take (2 * d))[i.val]?.getD false <;> rfl
  · intro hne heq'
    apply hne
    have hlen_u : (out.take (2 * d)).length = 2 * d := by simp [List.length_take, hlen]; omega
    have hlen_v : ((out.drop n).take (2 * d)).length = 2 * d := by
      simp [List.length_take, List.length_drop, hlen]; omega
    apply List.ext_getElem (hlen_u.trans hlen_v.symm)
    intro i hi1 hi2
    have hi : i < 2 * d := by omega
    have hbu := hbit_u i hi
    have hbv := hbit_v i hi
    rw [heq'] at hbu
    have heq_bit : ((out.take (2 * d))[i]?.getD false && !(((out.drop n).take (2 * d))[i]?.getD false)) =
        (((out.drop n).take (2 * d))[i]?.getD false && !((out.take (2 * d))[i]?.getD false)) :=
      hbu.symm.trans hbv
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at heq_bit
    simp only [Option.getD_some] at heq_bit
    cases hx : (out.take (2 * d))[i] <;> cases hy : ((out.drop n).take (2 * d))[i] <;>
      simp_all
  · intro hmod
    let w : ℕ → ℕ := fun i => ∑ j ∈ range d, (a[i * d + j]?.getD false).toNat * 2 ^ j
    let C : ℕ := ∑ i ∈ range (2 * d),
      ((out.take (2 * d))[i]?.getD false && ((out.drop n).take (2 * d))[i]?.getD false).toNat * w i
    have hU : (∑ i ∈ range (2 * d), ((out.take (2 * d))[i]?.getD false).toNat * w i) =
        (∑ i ∈ range (2 * d), ((out'.take (2 * d))[i]?.getD false).toNat * w i) + C := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hlt : i < 2 * d := Finset.mem_range.mp hi
      rw [hbit_u i hlt]
      cases (out.take (2 * d))[i]?.getD false <;>
        cases ((out.drop n).take (2 * d))[i]?.getD false <;> simp
    have hV : (∑ i ∈ range (2 * d), (((out.drop n).take (2 * d))[i]?.getD false).toNat * w i) =
        (∑ i ∈ range (2 * d), (((out'.drop n).take (2 * d))[i]?.getD false).toNat * w i) + C := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hlt : i < 2 * d := Finset.mem_range.mp hi
      rw [hbit_v i hlt]
      cases (out.take (2 * d))[i]?.getD false <;>
        cases ((out.drop n).take (2 * d))[i]?.getD false <;> simp
    dsimp only at hmod ⊢
    change (∑ i ∈ range (2 * d), ((out.take (2 * d))[i]?.getD false).toNat * w i) % 2 ^ d =
        (∑ i ∈ range (2 * d), (((out.drop n).take (2 * d))[i]?.getD false).toNat * w i) % 2 ^ d at hmod
    rw [hU, hV] at hmod
    exact nat_mod_cancel_add hmod
  · intro i
    rw [hbit_u i.val i.isLt, hbit_v i.val i.isLt]
    cases (out.take (2 * d))[i.val]?.getD false <;>
      cases ((out.drop n).take (2 * d))[i.val]?.getD false <;> simp

end OMA.Proof_R4_H1_R4_H2_R3_H3_R2_H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R2.H3 :=
  OMA.Proof_R4_H1_R4_H2_R3_H3_R2_H3.h3_main
