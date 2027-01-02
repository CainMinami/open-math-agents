import OMAStatements.S_oeis_a203521_c2
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

open OMA.S_oeis_a203521_c2

private theorem pair_even {x y : Nat} (hx : ¬ 2 ∣ x) (hy : ¬ 2 ∣ y) :
    2 ∣ x + y := by
  rw [Nat.dvd_iff_mod_eq_zero] at hx hy ⊢
  omega

private theorem prime_not_even {p : Nat} (hp : prime p = true) (hlt : 2 < p) :
    ¬ 2 ∣ p := by
  unfold prime at hp
  have hall := (Bool.and_eq_true_iff.mp hp).2
  have h := List.all_eq_true.mp hall 2 (List.mem_range.mpr hlt)
  intro hd
  have heq := of_decide_eq_true h hd
  omega

private theorem row_two_pow {x : Nat} (hx : ¬ 2 ∣ x) (xs : List Nat)
    (hxs : ∀ y ∈ xs, ¬ 2 ∣ y) : 2 ^ xs.length ∣ row x xs := by
  induction xs with
  | nil => simp [row]
  | cons y ys ih =>
      have hy := hxs y (by simp)
      have hys : ∀ z ∈ ys, ¬ 2 ∣ z := fun z hz => hxs z (by simp [hz])
      simpa only [List.length_cons, row, Nat.pow_succ, Nat.mul_comm (2 ^ ys.length) 2] using
        Nat.mul_dvd_mul (pair_even hx hy) (ih hys)

private theorem product_two_pow (xs : List Nat) (hxs : ∀ x ∈ xs, ¬ 2 ∣ x) :
    2 ^ edges xs.length ∣ product xs := by
  induction xs with
  | nil => simp [product, edges]
  | cons x xs ih =>
      have hx := hxs x (by simp)
      have htail : ∀ y ∈ xs, ¬ 2 ∣ y := fun y hy => hxs y (by simp [hy])
      simpa only [List.length_cons, edges, product, Nat.pow_add] using
        Nat.mul_dvd_mul (row_two_pow hx xs htail) (ih htail)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a203521_c2.main := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro ps hps
    have hodd : ∀ p ∈ ps, ¬ 2 ∣ p := fun p hp =>
      prime_not_even (hps p hp).1 (hps p hp).2
    simpa only [product, Nat.one_mul] using
      Nat.mul_dvd_mul (Nat.one_dvd (row 2 ps)) (product_two_pow ps hodd)
