-- corrects: mo-242940
import Mathlib

namespace OMA.S_mo_242940_c2

def cutoff (m : ℕ) := (m.choose 2 + 1) / 2

def count : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | m+1, n =>
    (if n ≤ cutoff (m+1) then count m n else 0) +
    (if m+1 ≤ n then count m (n-(m+1)) else 0)

/-! A rational column generating function. The coefficient of x^n in the
bivariate series is P_n(y)/(1-y). Each transfer matrix has only a diagonal
and a shifted diagonal. Its size depends only on n. -/

def transfer (n k : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  fun i j => (if i.val ≤ cutoff k ∧ j = i then 1 else 0) +
    (if k ≤ i.val ∧ j.val = i.val - k then 1 else 0)

def entry (n m : ℕ) : ℤ :=
  (((List.range m).reverse.map (fun r => transfer n (r+1))).prod)
    (Fin.last n) 0

noncomputable def numerator (n : ℕ) : Polynomial ℤ :=
  Polynomial.C (entry n 0) +
    ∑ r ∈ Finset.range n, Polynomial.monomial (r+1) (entry n (r+1) - entry n r)

theorem main : ∀ n : ℕ,
    (PowerSeries.mk (fun m => (count m n : ℤ))) * (1 - PowerSeries.X) =
      (numerator n : PowerSeries ℤ) := by sorry

end OMA.S_mo_242940_c2
