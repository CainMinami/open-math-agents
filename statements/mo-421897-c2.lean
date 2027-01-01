-- corrects: mo-421897
import Mathlib

/-!
MathOverflow 421897. A tuple maps positions to values. The recurrence uses
only sets of outstanding pairs and single permutations. Its terminal cost
charges one tuple per outstanding pair. Peter Taylor's rotation in the
comments gives the explicit value in the large-gap range.
-/

namespace OMA.S_mo_421897_c2

open Finset

def gap {n : ℕ} (p : Equiv.Perm (Fin n)) (a b : Fin n) : ℕ :=
  max (p.symm a).val (p.symm b).val - min (p.symm a).val (p.symm b).val - 1

def covers {n : ℕ} (k : ℕ) (S : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ a b : Fin n, a ≠ b → ∃ p ∈ S, gap p a b ≤ k

def remaining {n : ℕ} (k : ℕ) (R : Finset (Fin n × Fin n))
    (p : Equiv.Perm (Fin n)) := R.filter fun e => k < gap p e.1 e.2

def cost {n : ℕ} (k : ℕ) : ℕ → Finset (Fin n × Fin n) → ℕ
  | 0, R => R.card
  | t + 1, R => if R = ∅ then 0 else
      1 + (univ : Finset (Equiv.Perm (Fin n))).inf' univ_nonempty
        (fun p => cost k t (remaining k R p))

def M (n k : ℕ) : ℕ :=
  let R := (univ : Finset (Fin n × Fin n)).filter fun e => e.1 < e.2
  cost k R.card R

theorem main : ∀ n k : ℕ, 2 < n → k ≤ n - 3 →
    IsLeast {r : ℕ | ∃ S : Finset (Equiv.Perm (Fin n)), S.card = r ∧ covers k S} (M n k) ∧
    2 ≤ M n k ∧ (n - 2 ≤ 2 * k → M n k = 2) := by sorry

end OMA.S_mo_421897_c2
