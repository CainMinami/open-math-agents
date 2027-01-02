-- corrects: mo-155958
import Mathlib.Init

/-!
Translation step in the Eisenstein ideal question, https://mathoverflow.net/questions/155958
Credit: @pankajarm
Partial answer on the matrix step in S. Carnahan's argument. For a determinant
one integer matrix, right or left translation can clear the upper-right entry
modulo N precisely when the corresponding diagonal entry admits a Bézout
identity with N. For [[5,2],[12,5]] in Γ₀(2), neither side alone works
modulo 5 but two translations do. This does not decide modular-form descent.
-/

namespace OMA.S_mo_155958_c2

def unitMod (x N : Int) : Prop := ∃ u v : Int, x * u + N * v = 1

theorem main :
    (∀ a b c d N : Int, a * d - b * c = 1 →
      ((∃ m : Int, N ∣ b + a * m) ↔ unitMod a N) ∧
      ((∃ m : Int, N ∣ b + d * m) ↔ unitMod d N)) ∧
    ((5 : Int) * 5 - 2 * 12 = 1 ∧ (2 : Int) ∣ 12 ∧
      (∀ m : Int, ¬ (5 : Int) ∣ 2 + 5 * m) ∧
      (∃ u v : Int, (5 : Int) ∣ 2 + u * 5 + (5 + u * 12) * v)) := by sorry

end OMA.S_mo_155958_c2
