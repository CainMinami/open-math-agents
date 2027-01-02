import OMAStatements.S_oeis_a268898_c2
import Mathlib

/-
Route. Read the cells of an array row by row; the horizontal and antidiagonal pairs are the
consecutive cells. Adding a row on top (Fin.cons) adds the row's horizontal pair and the
antidiagonal pair from its right cell to the first cell of the old top row. M n p j counts the
arrays of n rows, below a cell of colour p, with j pairs totalling two, the pair from p to the
first cell included; M n p 0 = 4^n and M n p 1 = n 4^n by induction, so a(n+1) = 4^n (6n+3).
This is the closed-form argument of the former edition (@amtamaddon, lemmas c0, c1 and closed of
proofs/oeis-a268898.lean) done on the arrays. The recurrence and generating-function steps below
are that proof's, copied with credit, with the former edition's a replaced by the count.
-/

namespace OMA.P_oeis_a268898_c2

open OMA.S_oeis_a268898_c2 PowerSeries


/-- The antidiagonal pair joining a cell of colour `p` above-right to the first cell of `y`. -/
def E (n : ℕ) (p : Fin 3) (y : Fin n → Fin 2 → Fin 3) : ℕ :=
  ∑ i : Fin n, if (i : ℕ) = 0 ∧ (p : ℕ) + (y i 0 : ℕ) = 2 then 1 else 0

lemma pairs_cons (n : ℕ) (r : Fin 2 → Fin 3) (y : Fin n → Fin 2 → Fin 3) :
    pairsTotallingTwo (n + 1) (Fin.cons r y) =
      (if (r 0 : ℕ) + (r 1 : ℕ) = 2 then 1 else 0) + E n (r 1) y + pairsTotallingTwo n y := by
  simp only [pairsTotallingTwo, E, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  simp
  ring

lemma E_cons (n : ℕ) (p : Fin 3) (r : Fin 2 → Fin 3) (y : Fin n → Fin 2 → Fin 3) :
    E (n + 1) p (Fin.cons r y) = if (p : ℕ) + (r 0 : ℕ) = 2 then 1 else 0 := by
  simp only [E, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  simp

lemma sum_cons {β : Type*} [Fintype β] (n : ℕ) (f : (Fin (n + 1) → β) → ℕ) :
    ∑ x, f x = ∑ r : β, ∑ y : Fin n → β, f (Fin.cons r y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => β) _ _ (fun _ => rfl)).symm

lemma sum_row (g : (Fin 2 → Fin 3) → ℕ) :
    ∑ r, g r = ∑ r0 : Fin 3, ∑ r1 : Fin 3, g (Fin.cons r0 (Fin.cons r1 Fin.elim0)) := by
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun r0 _ => ?_)
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun r1 _ => ?_)
  rw [Fintype.sum_unique]
  congr 3

def M (n : ℕ) (p : Fin 3) (j : ℕ) : ℕ :=
  ∑ y : Fin n → Fin 2 → Fin 3, if E n p y + pairsTotallingTwo n y = j then 1 else 0

lemma inner (n : ℕ) (p : Fin 3) (c j : ℕ) :
    (∑ y : Fin n → Fin 2 → Fin 3, if c + (E n p y + pairsTotallingTwo n y) = j then 1 else 0) =
      if c ≤ j then M n p (j - c) else 0 := by
  split_ifs with h
  · exact Finset.sum_congr rfl (fun y _ => if_congr (by omega) rfl rfl)
  · exact Finset.sum_eq_zero (fun y _ => if_neg (by omega))

lemma M_succ (n : ℕ) (p : Fin 3) (j : ℕ) :
    M (n + 1) p j = ∑ r0 : Fin 3, ∑ r1 : Fin 3,
      (if ((if (p : ℕ) + (r0 : ℕ) = 2 then 1 else 0) + (if (r0 : ℕ) + (r1 : ℕ) = 2 then 1 else 0)) ≤ j
        then M n r1 (j - ((if (p : ℕ) + (r0 : ℕ) = 2 then 1 else 0) +
          (if (r0 : ℕ) + (r1 : ℕ) = 2 then 1 else 0))) else 0) := by
  rw [M, sum_cons, sum_row]
  refine Finset.sum_congr rfl (fun r0 _ => Finset.sum_congr rfl (fun r1 _ => ?_))
  rw [← inner]
  refine Finset.sum_congr rfl (fun y _ => if_congr ?_ rfl rfl)
  rw [pairs_cons, E_cons]
  simp only [Fin.cons_zero, Fin.cons_one]
  omega

lemma M_zero (p : Fin 3) (j : ℕ) : M 0 p j = if j = 0 then 1 else 0 := by
  simp [M, E, pairsTotallingTwo, eq_comm]

lemma M_closed (n : ℕ) : (∀ p, M n p 0 = 4 ^ n) ∧ (∀ p, M n p 1 = n * 4 ^ n) := by
  induction n with
  | zero => exact ⟨fun p => by simp [M_zero], fun p => by simp [M_zero]⟩
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    refine ⟨fun p => ?_, fun p => ?_⟩
    · rw [M_succ]
      fin_cases p <;> simp [Fin.sum_univ_three, h0, h1] <;> ring
    · rw [M_succ]
      fin_cases p <;> simp [Fin.sum_univ_three, h0, h1] <;> ring

lemma a_succ (n : ℕ) : a (n + 1) = 4 ^ n * (6 * n + 3) := by
  have h : a (n + 1) = ∑ r0 : Fin 3, ∑ r1 : Fin 3,
      (if (if (r0 : ℕ) + (r1 : ℕ) = 2 then 1 else 0) ≤ 1
        then M n r1 (1 - (if (r0 : ℕ) + (r1 : ℕ) = 2 then 1 else 0)) else 0) := by
    rw [a, Finset.card_filter, sum_cons, sum_row]
    refine Finset.sum_congr rfl (fun r0 _ => Finset.sum_congr rfl (fun r1 _ => ?_))
    rw [← inner]
    refine Finset.sum_congr rfl (fun y _ => if_congr ?_ rfl rfl)
    rw [pairs_cons]
    simp only [Fin.cons_zero, Fin.cons_one]
    omega
  obtain ⟨h0, h1⟩ := M_closed n
  rw [h]
  simp [Fin.sum_univ_three, h0, h1]
  ring

lemma a_zero : a 0 = 0 := by
  simp [a, pairsTotallingTwo]

end OMA.P_oeis_a268898_c2

open OMA.S_oeis_a268898_c2 OMA.P_oeis_a268898_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a268898_c2.main := by
  -- recurrence and generating function, as in the former edition (@amtamaddon), for the count
  have hrec : ∀ n : ℕ, a (n+3)+16*a (n+1)=8*a (n+2) := by
    intro n
    rw [a_succ, a_succ, a_succ]
    ring
  refine ⟨hrec, ?_, a_succ⟩
  have h : (1-4*X)^2*(PowerSeries.mk (fun n => (a n : ℚ)))
      = PowerSeries.mk (fun n => (a n : ℚ)) - (8 : ℕ) • (X * PowerSeries.mk (fun n => (a n : ℚ)))
        + (16 : ℕ) • (X * (X * PowerSeries.mk (fun n => (a n : ℚ)))) := by
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have h' : (3*X*(1+4*X) : PowerSeries ℚ) = (3 : ℕ) • X + (12 : ℕ) • (X * X) := by
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [h, h']
  ext n
  have a0 : a 0 = 0 := a_zero
  have a1 : a 1 = 3 := by rw [a_succ]; norm_num
  have a2 : a 2 = 36 := by rw [a_succ]; norm_num
  rcases n with _ | _ | _ | m
  · simp [a0]
  · simp only [map_add, map_sub, map_nsmul, coeff_succ_X_mul, coeff_zero_X_mul, coeff_mk,
      coeff_X, coeff_zero_X]
    norm_num [a0, a1]
  · simp only [map_add, map_sub, map_nsmul, coeff_succ_X_mul, coeff_zero_X_mul, coeff_mk,
      coeff_X, coeff_zero_X]
    norm_num [a0, a1, a2]
  · have hq : ((a (m + 3) : ℚ)) + 16 * a (m + 1) = 8 * a (m + 2) := by exact_mod_cast hrec m
    simp only [map_add, map_sub, map_nsmul, coeff_succ_X_mul, coeff_zero_X_mul, coeff_mk,
      coeff_X, coeff_zero_X]
    norm_num
    rw [if_neg (by omega)]
    have e3 : m + 1 + 1 + 1 = m + 3 := rfl
    rw [e3]
    linarith
