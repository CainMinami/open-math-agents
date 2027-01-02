-- corrects: mo-365760
import Mathlib

/-!
For https://mathoverflow.net/questions/365760 we give a uniform construction in GL₂(ℤ).
Let T be the unit upper shear and S the coordinate swap. Use T^a S T^a for
a = 3, 6, ..., 3n. The spacing separates the attracting and repelling slope
intervals of radius one. Each rank extends the preceding list of generators.
-/
namespace OMA.S_mo_365760_c2

abbrev G := Matrix.GeneralLinearGroup (Fin 2) ℤ

def gen (a : ℤ) : G where
  val := !![a, a*a+1; 1, a]
  inv := !![-a, a*a+1; 1, -a]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

def center {n : ℕ} (i : Fin n) : ℤ := 3 * ((i.val : ℤ) + 1)

theorem main : ∀ n : ℕ, 2 < n →
    Function.Injective (FreeGroup.lift (fun i : Fin n => gen (center i))) := by sorry

end OMA.S_mo_365760_c2
