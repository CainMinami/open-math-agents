import OMAStatements.S_mo_298910_c2
import Mathlib

open Polynomial

namespace W3aMo298910

theorem root_iff (f g : (ZMod 2)[X]) :
    (∃ α : AlgebraicClosure (ZMod 2), aeval α f = 0 ∧ aeval α g = 0) ↔
      (∃ α : AlgebraicClosure (ZMod 2), aeval α (f %ₘ g) = 0 ∧ aeval α g = 0) := by
  have key : ∀ α : AlgebraicClosure (ZMod 2), aeval α g = 0 →
      aeval α f = aeval α (f %ₘ g) := by
    intro α hg
    conv_lhs => rw [← modByMonic_add_div f g]
    rw [map_add, map_mul, hg, zero_mul, add_zero]
  constructor
  · rintro ⟨α, hf, hg⟩
    exact ⟨α, by rw [← key α hg]; exact hf, hg⟩
  · rintro ⟨α, hf, hg⟩
    exact ⟨α, by rw [key α hg]; exact hf, hg⟩

theorem coprime_iff (p q : (ZMod 2)[X]) :
    (∃ α : AlgebraicClosure (ZMod 2), aeval α p = 0 ∧ aeval α q = 0) ↔ ¬ IsCoprime p q := by
  have h := Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ZMod 2)
    (AlgebraicClosure (ZMod 2)) p q
  rw [h]
  push Not
  rfl

theorem zmod2_eq_one (a : ZMod 2) (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

theorem eval_one_eq (f : (ZMod 2)[X]) : f.eval 1 = (f.support.card : ZMod 2) := by
  rw [eval_eq_sum, Polynomial.sum_def, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro n hn
  rw [one_pow, mul_one, Nat.cast_one]
  exact zmod2_eq_one _ (mem_support_iff.mp hn)

end W3aMo298910

open OMA.S_mo_298910_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_298910_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g _
    rw [W3aMo298910.root_iff, W3aMo298910.coprime_iff]
  · intro g k
    induction k with
    | zero => simp [sqMod]
    | succ k ih =>
      rw [sqMod, ih, show 2 ^ (k + 1) = 2 ^ k * 2 from pow_succ 2 k, pow_mul, sq, sq,
        mul_modByMonic (X ^ 2 ^ k)]
  · intro f
    rw [W3aMo298910.eval_one_eq, ZMod.natCast_eq_zero_iff_even]
