-- corrects: mo-169218
import Mathlib

/-!
The summand in both of the author's posts is |S(n)|, independent of k.
We ask whether adding nonnegative terms, with a strict improvement at
some length, can give a valid bound for all n ≥ 3. The polynomial is
written as (n - 2)(n - 3)/2 + 1 to avoid truncated subtraction.
-/
namespace OMA.S_mo_169218_c2

def S (n : ℕ) : Set (Fin n → ℕ) :=
  {a | (∀ i, 0 < a i) ∧ Monotone a ∧ ∑ i, (1 : ℚ) / a i = 1}

def Sstar (n : ℕ) : Set (Fin n → ℕ) :=
  {a | a ∈ S n ∧ StrictMono a}

theorem main :
    ∃ extra : ℕ → ℕ, (∃ m ≥ 3, 0 < extra m) ∧
      ∀ n ≥ 3, (∑ _k ∈ Finset.Ico 3 n, (S n).ncard) +
        (n - 2) * (n - 3) / 2 + 1 + extra n ≤ (Sstar n).ncard := by sorry

end OMA.S_mo_169218_c2
