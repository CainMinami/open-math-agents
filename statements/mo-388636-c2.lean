-- corrects: mo-388636
import Mathlib

/-!
For https://mathoverflow.net/questions/388636 we quantify difficulty by
reduction in both directions. The family includes every positive triple
at every positive multiple of three. Its universal assertion implies the
entire cubic case, and cubic descent alone suffices for the family.
Computability on positive inputs is witnessed by total extensions to ℕ.
-/

namespace OMA.S_mo_388636_c2

def Avoids (p q r s : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → p n ^ s n + q n ^ s n ≠ r n ^ s n

theorem main : ∃ p q r s : ℕ → ℕ,
    Computable p ∧ Computable q ∧ Computable r ∧ Computable s ∧
    (∀ n : ℕ, 0 < n → 0 < p n ∧ 0 < q n ∧ 0 < r n ∧ 3 ≤ s n) ∧
    (∀ B : ℕ, ∃ n : ℕ, 0 < n ∧ B < s n) ∧
    (∀ a b c k : ℕ, 0 < a → 0 < b → 0 < c → 0 < k →
      ∃ n : ℕ, 0 < n ∧ p n = a ∧ q n = b ∧ r n = c ∧ s n = k * 3) ∧
    (Avoids p q r s ↔ FermatLastTheoremFor 3) ∧
    Avoids p q r s := by sorry

end OMA.S_mo_388636_c2
