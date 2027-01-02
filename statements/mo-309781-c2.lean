-- corrects: mo-309781
import Mathlib

/-!
Non-Abelian fundamental group? --- a bizarre example, https://mathoverflow.net/questions/309781
Credit: @pankajarm
Background result on YCor's comment that `ℤ ⋊ ℤ/N` needs a specified action: for every even `N`
there is a nontrivial action `φ : ℤ/N → Aut ℤ` (the generator acts by `n ↦ -n`), and the
semidirect product `ℤ ⋊[φ] ℤ/N` is non-abelian. (For odd `N` only the trivial action exists.)
Groups are multiplicative: `Multiplicative (ZMod N)`, `MulAut (Multiplicative ℤ)`.
The fundamental group asked for is not covered.
-/

namespace OMA.S_mo_309781_c2

theorem main :
    ∀ N : ℕ, Even N →
      ∃ φ : Multiplicative (ZMod N) →* MulAut (Multiplicative ℤ), φ ≠ 1 ∧
        ∃ x y : Multiplicative ℤ ⋊[φ] Multiplicative (ZMod N), x * y ≠ y * x := by sorry

end OMA.S_mo_309781_c2
