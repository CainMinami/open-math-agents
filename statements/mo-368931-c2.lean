-- corrects: mo-368931
import Mathlib

/-!
For https://mathoverflow.net/questions/368931, a transfer formula for fixed labelled parts.
Each column remembers only whether its degree is zero, one or larger.
The coefficient of X^r in the product of m linear factors counts transitions
adding r edges. Iterate with memoization on (remaining rows, state, edge and
leaf totals). There are 3^m column profiles, independent of the number of rows.

In generating function notation, let P_uv(x) be transfer u v. For a feasible
transition with a forced edges and b columns staying saturated, it is simply
x^a (1+x)^b. Thus each coefficient is a shifted binomial coefficient.
Set T_uv = P_uv(x) + (y-1) x [x^1]P_uv(x), and h_v = y^(number of ones in v).
The bivariate enumerator is (T^n h)_0. Below, count computes its (k,d)
coefficient by expanding one matrix step at a time, carrying the exponents
e and l of the prefix monomial. The terminal vector marks right leaves.
-/
namespace OMA.S_mo_368931_c2
open Polynomial

abbrev State (m : ℕ) := Fin m → Fin 3

def cap (a : ℕ) : Fin 3 := ⟨min a 2, by omega⟩

noncomputable def transfer {m : ℕ} (u v : State m) : ℕ[X] :=
  ∏ j, ((if v j = cap ((u j).val + 1) then X else 0) +
    (if v j = u j then 1 else 0))

def ones {α : Type} [Fintype α] (f : α → ℕ) :=
  (Finset.univ.filter fun i => f i = 1).card

noncomputable def count {m : ℕ} (k d : ℕ) : ℕ → State m → ℕ → ℕ → ℕ
  | 0, u, e, l => if e = k ∧ l + ones (fun j => (u j).val) = d then 1 else 0
  | n+1, u, e, l => ∑ v : State m, ∑ r ∈ Finset.range (m+1),
      (transfer u v).coeff r * count k d n v (e+r) (l + if r = 1 then 1 else 0)

def degree {n m : ℕ} (G : Fin n → Finset (Fin m)) (j : Fin m) :=
  (Finset.univ.filter fun i => j ∈ G i).card

theorem main : ∀ n m k d : ℕ,
    (Finset.univ.filter (fun G : Fin n → Finset (Fin m) =>
      (∑ i, (G i).card) = k ∧
      ones (fun i => (G i).card) + ones (degree G) = d)).card =
    count k d n (fun _ : Fin m => cap 0) 0 0 := by sorry

end OMA.S_mo_368931_c2
