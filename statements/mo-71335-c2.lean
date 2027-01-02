-- corrects: mo-71335
import Mathlib

/-!
# Explicit `Tor_0` and `Tor_1` for cyclic groups `ℤ/n` and `ℤ/m`

Source: https://mathoverflow.net/questions/71335
Credit: @Kay0k1, @yhay81

From the two-term free `ℤ`-resolution `0 → ℤ →[× n] ℤ → ℤ/n → 0` tensored with `ℤ/m`,
the homology groups are `Tor_1^ℤ(ℤ/n, ℤ/m) = ker(× n : ℤ/m → ℤ/m)` and
`Tor_0^ℤ(ℤ/n, ℤ/m) = (ℤ/m) / im(× n : ℤ/m → ℤ/m)`.

Whereas the parent statement `mo-71335` only stated a `Nat` divisibility equivalence
`(∃ x, 0 < x ∧ x < m ∧ m ∣ n * x) ↔ ¬ Nat.Coprime m n`, this corrected edition states
the actual group isomorphisms for all positive `m, n : ℕ`:
1. `ker (n • id : ZMod m →+ ZMod m) ≃+ ZMod (Nat.gcd m n)`,
2. `ZMod m ⧸ range (n • id : ZMod m →+ ZMod m) ≃+ ZMod (Nat.gcd m n)`,
3. `Nat.card (ker (n • id : ZMod m →+ ZMod m)) = Nat.gcd m n`,
4. `Nontrivial (ker (n • id : ZMod m →+ ZMod m)) ↔ ¬ Nat.Coprime m n`.

Not covered: motivic Tate twists or higher derived tensor products of spectra.
-/

namespace OMA.S_mo_71335_c2

/-- Multiplication by `n` as an additive endomorphism of `ZMod m`. -/
def mulBy (m n : ℕ) : ZMod m →+ ZMod m :=
  n • AddMonoidHom.id (ZMod m)

theorem main :
    ∀ m n : ℕ, 0 < m → 0 < n →
      Nonempty ((mulBy m n).ker ≃+ ZMod (Nat.gcd m n)) ∧
      Nonempty ((ZMod m ⧸ (mulBy m n).range) ≃+ ZMod (Nat.gcd m n)) ∧
      Nat.card (mulBy m n).ker = Nat.gcd m n ∧
      (Nontrivial (mulBy m n).ker ↔ ¬ Nat.Coprime m n) := by
  sorry

end OMA.S_mo_71335_c2
