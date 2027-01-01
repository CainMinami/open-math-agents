-- corrects: mo-169226
import Mathlib

/-!
https://mathoverflow.net/questions/169226

Write Gaussian integers in real and imaginary coordinates. Scan t = N(β)
in increasing order. The prime tests decide exactly which layers occur.
Within each such layer take the Cartesian product of the two finite lists
and give each coordinate either sign independently.
-/

namespace OMA.S_mo_169226_c2

def normSq (x y : ℤ) : ℕ := x.natAbs ^ 2 + y.natAbs ^ 2

def admissible (n : ℕ) : Prop :=
  ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n)

def layer (a b t : ℕ) : Prop :=
  a ∣ 1 + b * t ∧ admissible t ∧ admissible ((1 + b * t) / a)

def coords (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n.sqrt + 1)).filter fun u =>
    (n - u ^ 2).sqrt ^ 2 = n - u ^ 2).image fun u => (u, (n - u ^ 2).sqrt)

theorem main :
    (∀ a b t : ℕ, (∃ x y z w : ℤ, normSq z w = t ∧
      a * normSq x y = 1 + b * t) ↔ layer a b t) ∧
    (∀ (a b : ℕ) (x y z w : ℤ), a * normSq x y = 1 + b * normSq z w ↔
      ∃ t : ℕ, layer a b t ∧
        (x.natAbs, y.natAbs) ∈ coords ((1 + b * t) / a) ∧
        (z.natAbs, w.natAbs) ∈ coords t) ∧
    (∀ (p : ℕ), p.Prime → p % 4 = 3 → ∀ x y z w : ℤ,
      normSq x y = 1 + p * normSq z w → normSq x y ≠ 1 →
      Odd (padicValNat p (normSq x y - 1))) := by sorry

end OMA.S_mo_169226_c2
