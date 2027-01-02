import OMAReductions.R_bpp_versus_bqp_for_languages_no_promise_no_oracle_are_they_e_p_0001_R1
import Mathlib

/-! Uniform superpositions and classical output statistics. -/

open OMA.S_bpp_versus_bqp_for_languages_no_promise_no_oracle_are_they_e_p_0001

namespace Coins

def padded (m : ℕ) (x : List Bool) := fun j : Fin m => x.getD j.val false

noncomputable def ket (m : ℕ) (x : List Bool) : (Fin m → Bool) → ℂ :=
  Pi.single (padded m x) 1

lemma append_bit (m : ℕ) (x : List Bool) (b : Bool) (i : Fin m) :
    padded m (x ++ [b]) i = if i.val = x.length then b else padded m x i := by
  unfold padded
  rcases lt_trichotomy i.val x.length with h | h | h
  · rw [List.getD_append _ _ _ _ h, if_neg h.ne]
  · rw [h, if_pos rfl, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    rfl
  · rw [if_neg h.ne', List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ h.le]

lemma append_eq (m : ℕ) (x : List Bool) (h : x.length < m)
    (b : Bool) (y : Fin m → Bool) :
    y = padded m (x ++ [b]) ↔
      (∀ j : Fin m, j.val ≠ x.length → y j = padded m x j) ∧ y ⟨x.length,h⟩ = b := by
  constructor
  · rintro rfl
    exact ⟨fun j hj => by rw [append_bit,if_neg hj],by rw [append_bit,if_pos rfl]⟩
  · rintro ⟨hy,hb⟩
    funext j
    rw [append_bit]
    split
    next he =>
      have hj : j = ⟨x.length,h⟩ := Fin.ext he
      rw [hj,hb]
    next he => exact hy j he

lemma one_bit (m : ℕ) (x : List Bool) (h : x.length < m) :
    ((Gate.hadamard x.length).matrix m).mulVec (ket m x) =
      (Real.sqrt 2 : ℂ)⁻¹ • (ket m (x ++ [true]) + ket m (x ++ [false])) := by
  have hw : wire (padded m x) x.length = false := by
    rw [wire, dif_pos h]
    exact List.getD_eq_default _ _ le_rfl
  unfold ket
  rw [Matrix.mulVec_single_one]
  funext y
  simp only [Matrix.col_apply, Gate.matrix, Matrix.of_apply, hw, Bool.and_false,
    Bool.false_eq_true, if_false, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
    Pi.single_apply, append_eq m x h]
  by_cases hn : ∀ j : Fin m, j.val ≠ x.length → y j = padded m x j
  · cases he : y ⟨x.length,h⟩ <;> simp_all
  · simp [hn]

lemma sum_bits (k m : ℕ) (x : List Bool) :
    (∑ r : Fin (k+1) → Bool, ket m (x ++ List.ofFn r)) =
      ∑ r : Fin k → Bool, (ket m ((x ++ List.ofFn r) ++ [true]) +
        ket m ((x ++ List.ofFn r) ++ [false])) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k+1) => Bool))
    (fun r => ket m (x ++ List.ofFn r)), Fintype.sum_prod_type, Fintype.sum_bool,
    Finset.sum_add_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro r _
  all_goals
    rw [List.ofFn_succ']
    simp [List.concat_eq_append]

end Coins

open Coins

set_option maxHeartbeats 650000 in
theorem OMA.solution : OMA.R_bpp_versus_bqp_for_languages_no_promise_no_oracle_are_they_e_p_0001_R1.H1 := by
  intro m k x h
  change (List.ofFn fun i : Fin k => Gate.hadamard (x.length + i.val)).foldl
      (fun ψ g => (g.matrix m).mulVec ψ) (ket m x) =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ k • ∑ r : Fin k → Bool, ket m (x ++ List.ofFn r)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
    simp only [Fin.val_castSucc, Fin.val_last, List.foldl_cons, List.foldl_nil]
    rw [ih (by omega), Matrix.mulVec_smul, Matrix.mulVec_sum, sum_bits, pow_succ, mul_smul]
    congr 1
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r _
    have hx := one_bit m (x ++ List.ofFn r) (by simp; omega)
    simpa only [List.length_append, List.length_ofFn] using hx
