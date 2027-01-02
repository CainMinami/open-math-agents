-- corrects: mo-427458
import Mathlib.Init

/-!
Kernels in a change-of-base completion tower, https://mathoverflow.net/questions/427458
Credit: @pankajarm
Partial answer for Hari Rau-Murthy using the parent edition's binary tower
model for the diagonal inclusion of F₂ into F₂ × F₂. All levels are stored
as coefficients on words, in reverse order. Compatibility removes a leading
zero and the action tests the all-zero coefficient. We classify this kernel
limit by arbitrary bits on words and rule out an injection into the large-base
kernel limit. The identification with homotopy groups is outside the proof.
-/

namespace OMA.S_mo_427458_c2

abbrev Coeff := List Bool → Bool

def Small := {v : Coeff //
  (∀ n : Nat, v (List.replicate n false) = false) ∧
  (∀ w : List Bool, v (false :: w) = v w)}

def Large := {u : Nat → Bool //
  (∀ n, u n = false) ∧ (∀ n, u (n+1) = u n)}

def read (v : Small) : Coeff := fun w => v.val (true :: w)

theorem main : (∃ write : Coeff → Small,
    (∀ f, read (write f) = f) ∧ (∀ v, write (read v) = v)) ∧
    ¬ ∃ F : Small → Large, ∀ x y, F x = F y → x = y := by sorry

end OMA.S_mo_427458_c2
