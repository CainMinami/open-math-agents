-- corrects: mo-343590
import Mathlib

/-!
MathOverflow 343590. We use the Frobenius coefficient definition of the
irreducible symmetric group character (see Encyclopedia of Mathematics,
Frobenius formula). For shape (u,v), u ≥ v, set the first variable to 1
by homogeneity. The character is [X^v] (1-X) ∏ (1+X^d), one factor per
cycle of length d. Here we expand the two blocks of equal cycles by the
binomial theorem. The signed subtraction takes place in ℤ.

Write n = r+s+1, k = r+1, covering every 1 ≤ k ≤ n. Take n-1 cycles
of each length n and n+1. The two rows have lengths (2n+1) times
max(r,s) and min(r,s), dropping zero parts (including S₀ for n=1).
-/

namespace OMA.S_mo_343590_c2

def cycleCoeff (a b p q t : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (p+1), ∑ j ∈ Finset.range (q+1),
    if a*i + b*j = t then (p.choose i : ℤ) * q.choose j else 0

def twoRowCharacter (u v a b p q : ℕ) (_order : v ≤ u)
    (_size : u+v = a*p + b*q) (_ha : 0 < a) (_hb : 0 < b) : ℤ :=
  cycleCoeff a b p q v - (if v = 0 then 0 else cycleCoeff a b p q (v-1))

theorem main : ∀ r s : ℕ,
    let n := r+s+1
    let u := (n+(n+1)) * max r s
    let v := (n+(n+1)) * min r s
    ∃ (h : v ≤ u) (e : u+v = n*(r+s) + (n+1)*(r+s)),
      (n : ℤ) * twoRowCharacter u v n (n+1) (r+s) (r+s) h e
        (by dsimp [n]; omega) (by dsimp [n]; omega) =
      (n.choose (r+1) : ℤ) * n.choose r := by sorry

end OMA.S_mo_343590_c2
