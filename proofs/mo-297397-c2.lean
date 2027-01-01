import OMAStatements.S_mo_297397_c2
import Mathlib

namespace MertensC2

open ArithmeticFunction Finset

lemma ident (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Ioc 0 N, OMA.S_mo_297397_c2.M (N / n) = 1 := by
  have h := sum_Ioc_mul_eq_sum_sum (R := ℤ) (ArithmeticFunction.zeta : ArithmeticFunction ℤ) ArithmeticFunction.moebius N
  rw [coe_zeta_mul_moebius] at h
  have lhs : ∑ n ∈ Ioc 0 N, (1 : ArithmeticFunction ℤ) n = 1 := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb; exact one_apply_ne hb
    · intro h1; exact absurd (Finset.mem_Ioc.mpr ⟨by omega, hN⟩) h1
  rw [lhs] at h
  rw [h]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := by rw [Finset.mem_Ioc] at hn; omega
  rw [natCoe_apply, zeta_apply_ne hn0]
  simp [OMA.S_mo_297397_c2.M]

lemma card_vals (N : ℕ) :
    ((Finset.Icc 1 N).image (fun n => N / n)).card ≤ 2 * Nat.sqrt N := by
  set s := Nat.sqrt N
  have hsub : (Finset.Icc 1 N).image (fun n => N / n) ⊆
      (Finset.Icc 1 s).image (fun n => N / n) ∪ Finset.Icc 1 s := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨n, hn, rfl⟩ := hv
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_union]
    by_cases hns : n ≤ s
    · left; exact Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn.1, hns⟩, rfl⟩
    · right
      rw [Finset.mem_Icc]
      constructor
      · exact (Nat.one_le_div_iff (by omega)).mpr hn.2
      · have h1 : N < (s + 1) * (s + 1) := by
          have := Nat.lt_succ_sqrt' N; rw [pow_two] at this; exact this
        have h2 : (s + 1) * (s + 1) ≤ (s + 1) * n := Nat.mul_le_mul_left _ (by omega)
        have h3 : N / n < s + 1 := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          have := h1.trans_le h2
          linarith [Nat.mul_comm n (s + 1)]
        omega
  calc _ ≤ ((Finset.Icc 1 s).image (fun n => N / n) ∪ Finset.Icc 1 s).card := Finset.card_le_card hsub
    _ ≤ ((Finset.Icc 1 s).image (fun n => N / n)).card + (Finset.Icc 1 s).card := Finset.card_union_le _ _
    _ ≤ (Finset.Icc 1 s).card + (Finset.Icc 1 s).card := Nat.add_le_add_right Finset.card_image_le _
    _ = 2 * s := by simp; ring

end MertensC2

theorem OMA.solution : type_of% @OMA.S_mo_297397_c2.main :=
  ⟨MertensC2.ident, MertensC2.card_vals⟩
