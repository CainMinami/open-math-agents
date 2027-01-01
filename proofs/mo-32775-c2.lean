import OMAStatements.S_mo_32775_c2

open Polynomial
noncomputable section
namespace ProductExample

def shift (q : ℂ) : Module.End ℂ (Polynomial ℂ) :=
  (LinearMap.mul ℂ (Polynomial ℂ) (1 + X : Polynomial ℂ)).comp
    (aeval (R := ℂ) (C q * X : Polynomial ℂ)).toLinearMap

def op (q : ℂ) : Module.End ℂ (Polynomial ℂ) := shift q - 1

lemma action (q : ℂ) (n : ℕ) :
    aeval (op q) ((1 + X : Polynomial ℂ) ^ n) (1 : Polynomial ℂ) =
      ∏ i ∈ Finset.range n, (1 + C (q ^ i) * X) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_add, map_one, aeval_X,
      show 1 + op q = shift q by unfold op; abel, Finset.prod_range_succ']
    change (1 + X) * aeval (R := ℂ) (C q * X : Polynomial ℂ) _ = _
    rw [map_prod, mul_comm]
    simp only [pow_zero, map_one, one_mul, map_add, map_mul, aeval_C, aeval_X,
      pow_succ, mul_assoc]
    rfl

end ProductExample
open ProductExample

theorem OMA.solution : type_of% @OMA.S_mo_32775_c2.main := by
  refine ⟨fun n => (1 + X) ^ n, op, fun _ => rfl, ?_, action, ?_, ?_⟩
  · intro f
    change (1 + X) * aeval (C (1 : ℂ) * X : Polynomial ℂ) f - f = _
    simp [add_mul]
  · intro q s a
    rw [map_sum, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro n _
    rw [map_mul, Module.End.mul_apply, action, aeval_C, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, Polynomial.smul_eq_C_mul]
  · intro q h
    rw [action, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
    intro e
    have he := congrArg (fun f : Polynomial ℂ => f.coeff 2) e
    simp [add_mul, mul_add, coeff_mul_X] at he
    exact h he
