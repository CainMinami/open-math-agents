import OMAStatements.S_oeis_a269467
import Mathlib

/-!
Proof of the empirical column recurrences of OEIS A269467 for k = 1..7 (in fact for every k).

Method: build the arrays from the right, prepending one value at a time. For a valid array, the number of
valid extensions by n values depends only on whether there is no repeated value yet (state 1), the first value
equals the first repeated value (state 2), or it differs from it (state 3). These numbers `h k n c` satisfy
a linear recursion (with k + 1 values), which gives T(n+1, k) = (k+1) * h k n 1 and hence the recurrence
T(n) = (2k-1)T(n-1) - k(k-3)T(n-2) - 2k^2 T(n-3).
-/

namespace OMA.Helpers_a269467

open Finset OMA.S_oeis_a269467

/-- Number of ways to prepend `n` values to a valid array in state `c`. -/
def h (k : ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n + 1, 1 => k * h k n 1 + h k n 2
  | n + 1, 2 => k * h k n 3
  | n + 1, _ => 2 * h k n 2 + (k - 1) * h k n 3

/-- The same, as a function of the array (zero if it is not valid). -/
def W (k n : ℕ) (l : List (Fin (k + 1))) : ℤ :=
  if (reps l).IsChain (· ≠ ·) then
    h k n (if (reps l).head? = none then 1 else if (reps l).head? = l.head? then 2 else 3)
  else 0

theorem step (k n : ℕ) (l : List (Fin (k + 1))) (hl : l ≠ []) : ∑ v, W k n (v :: l) = W k (n + 1) l := by
  obtain ⟨u, t, rfl⟩ := List.exists_cons_of_ne_nil hl
  have e : ∀ v, reps (v :: u :: t) = if v = u then v :: reps (u :: t) else reps (u :: t) := fun v => by
    by_cases e : v = u <;> simp [reps, e]
  simp only [W, e]
  generalize reps (u :: t) = R
  cases R with
  | nil =>
    rw [sum_congr rfl fun v _ => show _ = h k n 1 + if v = u then h k n 2 - h k n 1 else 0 by split_ifs <;> simp_all]
    simp [sum_add_distrib, h]
    ring
  | cons s R =>
    rw [sum_congr rfl fun v _ => show _ = if (s :: R).IsChain (· ≠ ·) then h k n 3 +
        (if v = u then (if s = u then -h k n 3 else h k n 2 - h k n 3) else 0) +
        (if v = s then (if s = u then 0 else h k n 2 - h k n 3) else 0) else 0 by
          split_ifs <;> simp_all [List.isChain_cons_cons, eq_comm]]
    simp [sum_add_distrib]
    split_ifs <;> simp [h, *] <;> ring

theorem key (k n m : ℕ) : ∑ p : Fin (n + 1) → Fin (k + 1), W k m (List.ofFn p) = (k + 1) * h k (n + m) 1 := by
  induction n generalizing m with
  | zero => simp [W, reps]
  | succ n ih =>
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type, sum_comm]
    exact (sum_congr rfl fun p _ => by simp [Fin.consEquiv, step]).trans ((ih (m + 1)).trans (by ring_nf))

theorem T_eq (n k : ℕ) : (T (n + 1) k : ℤ) = (k + 1) * h k n 1 := by
  rw [show h k n 1 = h k (n + 0) 1 from rfl, ← key]
  simp only [W, h, sum_boole]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact_mod_cast Nat.card_congr (((Equiv.vectorEquivFin _ _).symm.subtypeEquiv fun f => by
    rw [← List.Vector.toList_ofFn f]; rfl).trans (Equiv.subtypeSubtypeEquivSubtypeInter _ _)).symm

end OMA.Helpers_a269467

open OMA.Helpers_a269467 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269467.main := by
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e (k) : (OMA.S_oeis_a269467.T (j + 4) k : ℤ) = (2 * k - 1) * OMA.S_oeis_a269467.T (j + 3) k
      - k * (k - 3) * OMA.S_oeis_a269467.T (j + 2) k - 2 * k ^ 2 * OMA.S_oeis_a269467.T (j + 1) k := by
    simp only [T_eq, h]
    ring
  simp only [Nat.reduceSubDiff]
  norm_num [e]
