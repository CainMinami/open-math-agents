-- corrects: mo-200678
import Mathlib

/-!
An exact enumeration for every positive order (MathOverflow 200678).
For each rectangular array of lower rows, compute its signed maximal minors.
The subset sum recursion counts first rows by their contribution to the
determinant. All determinants on the right have strictly smaller order.
-/
namespace OMA.S_mo_200678_c2

def bit (b : Bool) : ℤ := if b then 1 else 0

def ways : (k : ℕ) → (Fin k → ℤ) → ℤ → ℕ
  | 0, _, t => if t = 0 then 1 else 0
  | k+1, w, t => ways k (fun i => w i.succ) t +
      ways k (fun i => w i.succ) (t - w 0)

def weights {n : ℕ} (B : Fin n → Fin (n+1) → Bool) (j : Fin (n+1)) : ℤ :=
  (-1 : ℤ) ^ (j : ℕ) *
    (Matrix.of fun i k : Fin n => bit (B i (j.succAbove k))).det

theorem main : ∀ n : ℕ,
    (Finset.univ.filter (fun M : Matrix (Fin (n+1)) (Fin (n+1)) Bool =>
      (M.map bit).det = 1)).card =
    ∑ B : Fin n → Fin (n+1) → Bool, ways (n+1) (weights B) 1 := by
  sorry

end OMA.S_mo_200678_c2
