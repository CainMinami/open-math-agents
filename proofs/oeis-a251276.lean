import OMAStatements.S_oeis_a251276
import Mathlib.Tactic

namespace OMA.P_oeis_a251276

open OMA.S_oeis_a251276
open OMA.S_oeis_a251276 renaming A251276 → aR
open Nat renaming lt_succ_self → lS


def aj (r1 r2 : Fin 4 × Fin 4) : Bool :=
  decide (validBlock r1.1 r1.2 r2.1 r2.2)

def sv (v : Fin 4 × Fin 4 → ℤ) (r2 : Fin 4 × Fin 4) : ℤ :=
  ∑ r1 : Fin 4 × Fin 4, if aj r1 r2 then v r1 else 0

lemma lin (u v : Fin 4 × Fin 4 → ℤ) (r : Fin 4 × Fin 4) :
    sv (λ x ↦ 16 * u x - 26 * v x) r = 16 * sv u r - 26 * sv v r := by
  simp only [sv, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl λ i _ ↦ ?_
  by_cases h : aj i r <;> simp [h]

def va (n : ℕ) (A : Fin (n + 1) × Fin 2 → Fin 4) : Prop :=
  ∀ i : Fin n, validBlock (A (⟨i.1, by omega⟩, 0)) (A (⟨i.1, by omega⟩, 1))
    (A (⟨i.1 + 1, by omega⟩, 0)) (A (⟨i.1 + 1, by omega⟩, 1))

private instance (n : ℕ) (A : Fin (n + 1) × Fin 2 → Fin 4) : Decidable (va n A) := by
  unfold va; infer_instance

def rc (n : ℕ) (r : Fin 4 × Fin 4) : ℤ :=
  ∑ A : Fin (n + 1) × Fin 2 → Fin 4,
    if va n A ∧ (A (⟨n, lS n⟩, 0), A (⟨n, lS n⟩, 1)) = r
    then 1 else 0

lemma eqS (n : ℕ) :
    (aR n : ℤ) = ∑ r : Fin 4 × Fin 4, rc n r := by
  unfold aR rc
  rw [Finset.sum_comm]
  have hcard : ∀ S : Finset (Fin (n + 1) × Fin 2 → Fin 4),
      (S.card : ℤ) = ∑ A : Fin (n + 1) × Fin 2 → Fin 4, if A ∈ S then (1 : ℤ) else 0 := by
    intro S; simp
  rw [hcard]
  refine Finset.sum_congr rfl λ A _ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, va]
  by_cases h : va n A <;> unfold va at h <;> simp [h]

lemma rZ : rc 0 = λ _ ↦ 1 := by
  funext r; revert r; decide +kernel

lemma rS (n : ℕ) (r : Fin 4 × Fin 4) :
    rc (n + 1) r = sv (rc n) r := by
  let e : (Fin (n + 2) × Fin 2 → Fin 4) ≃ ((Fin (n + 1) × Fin 2 → Fin 4) × (Fin 4 × Fin 4)) :=
    { toFun := λ A ↦
        (λ p ↦ A (⟨p.1.1, by omega⟩, p.2),
         (A (⟨n + 1, lS _⟩, 0), A (⟨n + 1, lS _⟩, 1)))
      invFun := λ ⟨A', r'⟩ p =>
        if h : p.1.1 < n + 1 then A' (⟨p.1.1, h⟩, p.2)
        else if p.2 = 0 then r'.1 else r'.2
      left_inv := λ A ↦ by
        funext ⟨i, j⟩
        by_cases h : i.1 < n + 1
        · simp [h]
        · have hi : i = ⟨n + 1, lS _⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          subst hi; fin_cases j <;> simp
      right_inv := λ ⟨A', r'⟩ => by
        apply Prod.ext
        · funext ⟨i, j⟩; simp [i.isLt]
        · simp }
  have hiff : ∀ A : Fin (n + 2) × Fin 2 → Fin 4,
      (va (n + 1) A ∧
       (A (⟨n + 1, lS _⟩, 0), A (⟨n + 1, lS _⟩, 1)) = r) ↔
      (va n (e A).1 ∧
       aj ((e A).1 (⟨n, lS n⟩, 0), (e A).1 (⟨n, lS n⟩, 1)) (e A).2 = true ∧
       (e A).2 = r) := by
    intro A
    simp only [e, Equiv.coe_fn_mk, va, aj, decide_eq_true_eq]
    constructor
    · rintro ⟨hA, hr⟩
      refine ⟨λ i ↦ hA ⟨i.1, by omega⟩, hA ⟨n, lS n⟩, hr⟩
    · rintro ⟨hA', hlast, hr⟩
      refine ⟨λ i ↦ ?_, hr⟩
      by_cases hi : i.1 < n
      · exact hA' ⟨i.1, hi⟩
      · have hieq : i = ⟨n, lS n⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        subst hieq; exact hlast
  unfold rc sv
  rw [Fintype.sum_equiv e _ (λ p ↦
      if va n p.1 ∧
         aj (p.1 (⟨n, lS n⟩, 0), p.1 (⟨n, lS n⟩, 1)) p.2 = true ∧
         p.2 = r then (1 : ℤ) else 0)
      (λ A ↦ by simp only [hiff A])]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.ite_sum_zero]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl λ A _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem (A (⟨n, lS n⟩, 0), A (⟨n, lS n⟩, 1)) (Finset.mem_univ _)]
  · by_cases h : va n A <;> simp [h]
  · intro a _ ha; simp [ha.symm]
  · intro a _ ha; simp [ha]

lemma rF (n : ℕ) : rc (n + 1) = sv (rc n) :=
  funext (rS n)

lemma rR (m : ℕ) :
    rc (m + 2) = λ r ↦ 16 * rc (m + 1) r - 26 * rc m r := by
  induction m with
  | zero =>
    funext r
    rw [rF 1, rF 0, rZ]
    revert r; decide +kernel
  | succ m ih =>
    funext r
    conv_lhs =>
      rw [rS (m + 2) r, ih, lin,
        ← rS (m + 1) r, ← rS m r]

lemma aRr (m : ℕ) :
    (aR (m + 3) : ℤ) = 16 * aR (m + 2) - 26 * aR (m + 1) := by
  simp only [eqS]
  rw [show m + 3 = (m + 1) + 2 by omega, show m + 2 = (m + 1) + 1 by omega,
    rR (m + 1), Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

lemma aS : aR 1 = 230 ∧ aR 2 = 3264 := by
  zify
  simp only [eqS, rF, rZ]
  decide +kernel

open PowerSeries in
set_option maxHeartbeats 1200000 in
lemma A251276_gf :
    (1 - 16 * X + 26 * X ^ 2) *
      mk (λ n ↦ if n = 0 then (0 : ℤ) else (aR n : ℤ)) =
      2 * X * (115 - 208 * X) := by
  have ⟨h1, h2⟩ := aS
  ext (_|_|_|m) <;>
    simp [h1,h2,pow_succ,mul_sub,add_mul,sub_mul,mul_assoc,coeff_succ_X_mul,
      coeff_X,coeff_C_mul,coeff_mul_C,-eq_intCast,← map_ofNat (C : ℤ →+* _)]
  linear_combination aRr m

lemma A251276_binet (n : ℕ) (hn : 1 ≤ n) :
    (aR n : ℝ) =
      ((8 - Real.sqrt 38) ^ n * (-51 + 8 * Real.sqrt 38) +
       (8 + Real.sqrt 38) ^ n * (51 + 8 * Real.sqrt 38)) / Real.sqrt 38 := by
  have hs_pos : (0 : ℝ) < Real.sqrt 38 := Real.sqrt_pos.mpr (by norm_num)
  have hs : Real.sqrt 38 ^ 2 = 38 := Real.sq_sqrt (by norm_num)
  set s := Real.sqrt 38
  rw [eq_div_iff hs_pos.ne']
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k using Nat.twoStepInduction with
  | zero => rw [aS.1]; push_cast; ring
  | one =>
    rw [aS.2]
    push_cast
    linear_combination -16*s*hs
  | more m h1 h2 =>
    have e : (aR (m + 3) : ℝ) = 16 * aR (m + 2) - 26 * aR (m + 1) := by
      exact_mod_cast aRr m
    rw [show m+2+1=m+3 by rfl,e]
    linear_combination 16*h2 - 26*h1 -
      ((8-s)^(m+1)*(-51+8*s) + (8+s)^(m+1)*(51+8*s))*hs

end OMA.P_oeis_a251276

theorem OMA.solution : type_of% @OMA.S_oeis_a251276.main :=
  ⟨OMA.P_oeis_a251276.A251276_gf, OMA.P_oeis_a251276.A251276_binet⟩
