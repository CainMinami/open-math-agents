-- corrects: mo-506274
import Mathlib

/-!
# 不可约多项式的幂所定义的商环

原题 https://mathoverflow.net/questions/506274 询问逆命题有无反例。
这里断言对任意域和两个不可约多项式，若剩余域作为环同构，
则相同次数的幂所定义的商环也作为环同构。两处同构均无需保持底域，
也不假设多项式可分。
-/

namespace OMA.S_mo_506274_c2

open Polynomial

theorem main : ∀ (k : Type) [Field k] (P₁ P₂ : k[X]) (n : ℕ),
    Irreducible P₁ → Irreducible P₂ → 1 < n →
    Nonempty ((k[X] ⧸ Ideal.span {P₁}) ≃+* (k[X] ⧸ Ideal.span {P₂})) →
    Nonempty ((k[X] ⧸ Ideal.span {P₁ ^ n}) ≃+* (k[X] ⧸ Ideal.span {P₂ ^ n})) := by
  sorry

end OMA.S_mo_506274_c2
