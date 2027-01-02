-- corrects: mo-130313
import Mathlib

/-!
# Relating the cardinalities of rings and their spectra (arbitrary infinite ring cardinality)

Source: https://mathoverflow.net/questions/130313
Credit: @marcusbuffett, @yhay81

Question (MathOverflow 130313): "Does there exist an uncountable (possibly commutative, unital)
ring with a countably infinite spectrum?" The asker then asks, more generally, which pairs of
cardinalities `(|R|, |Spec R|)` occur.

This corrected edition extends `mo-130313` (which only stated the single existence of some
uncountable ring with countably infinite spectrum) to arbitrary infinite ring cardinalities:
for every infinite type `α : Type`,
1. there exists a commutative unital ring `R : Type` with `#R = #α` and countably infinite
   `PrimeSpectrum R` (in particular, taking `α = ℝ` recovers the parent's uncountable ring); and
2. for every positive natural number `n ≥ 1`, there exists a commutative unital ring `R : Type`
   with `#R = #α` and `Nat.card (PrimeSpectrum R) = n`.

Not covered:
- Uncountable spectrum cardinalities `|Spec R| > ℵ₀` (e.g. `|Spec R| ≤ 2^|R|` and which
  uncountable pairs `(|R|, |Spec R|)` occur).
-/

namespace OMA.S_mo_130313_c2

theorem main :
    ∀ (α : Type) [Infinite α],
      (∃ (R : Type) (_ : CommRing R),
        Cardinal.mk R = Cardinal.mk α ∧
        Countable (PrimeSpectrum R) ∧ Infinite (PrimeSpectrum R)) ∧
      (∀ n : ℕ, 1 ≤ n →
        ∃ (R : Type) (_ : CommRing R),
          Cardinal.mk R = Cardinal.mk α ∧
          Nat.card (PrimeSpectrum R) = n) := by
  sorry

end OMA.S_mo_130313_c2
