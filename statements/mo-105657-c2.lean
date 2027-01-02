-- corrects: mo-105657
import Mathlib

namespace OMA.S_mo_105657_c2

/-! An existential version of MO 105657. The parameter q indexes successive
classes. At size n there are n bad events. Imposing any subset of them
leaves the lower-size class, and avoiding all gives the preceding class.
Strict growth ensures infinitely many distinct, nonconstant counting sequences. -/
theorem main :
    ∃ (F : ℕ → ℕ → Type) (_ : ∀ q n, Fintype (F q n))
      (bad : ∀ q n, F (q+1) n → Fin n → Prop),
      (∀ q n, Nat.card (F q n) < Nat.card (F q (n+1))) ∧
      (∀ q, Nat.card (F q 1) < Nat.card (F (q+1) 1)) ∧
      (∀ q n (s : Finset (Fin n)),
        Nonempty ({x : F (q+1) n // ∀ i ∈ s, bad q n x i} ≃ F (q+1) (n-s.card))) ∧
      (∀ q n, Nonempty ({x : F (q+1) n // ∀ i, ¬ bad q n x i} ≃ F q n)) ∧
      ∀ q n, (Nat.card (F q n) : ℤ) =
        ∑ k ∈ Finset.range (n+1), (n.choose k : ℤ) * (-1 : ℤ)^(n-k) *
          (Nat.card (F (q+1) k) : ℤ) := by sorry

end OMA.S_mo_105657_c2
