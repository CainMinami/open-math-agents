import OMAReductions.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Sieve by distance to the nearest multiple of 255255

The period for odd integers sieved through 17 is 255255. Reflection
reduces the sieve to half a period. Each case bounds every prime count
in its strip, independently of the primality of either endpoint.
-/

namespace OMA.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ x y : ℕ, 450 < x → x ≤ 600 → x % 2 = 0 → x ^ 2 < y → y % 2 = 1 →
    ¬ Nat.Prime (x + 1) →
    let t := ((y+1)/2)%255255
    0 ≤ min t (255255-t) → min t (255255-t) < 30200 →
    Nat.primeCounting (x+y) ≤ Nat.primeCounting x + Nat.primeCounting y

def H2 : Prop :=
  ∀ x y : ℕ, 450 < x → x ≤ 600 → x % 2 = 0 → x ^ 2 < y → y % 2 = 1 →
    ¬ Nat.Prime (x + 1) →
    let t := ((y+1)/2)%255255
    30200 ≤ min t (255255-t) → min t (255255-t) < 63700 →
    Nat.primeCounting (x+y) ≤ Nat.primeCounting x + Nat.primeCounting y

def H3 : Prop :=
  ∀ x y : ℕ, 450 < x → x ≤ 600 → x % 2 = 0 → x ^ 2 < y → y % 2 = 1 →
    ¬ Nat.Prime (x + 1) →
    let t := ((y+1)/2)%255255
    63700 ≤ min t (255255-t) → min t (255255-t) < 97400 →
    Nat.primeCounting (x+y) ≤ Nat.primeCounting x + Nat.primeCounting y

def H4 : Prop :=
  ∀ x y : ℕ, 450 < x → x ≤ 600 → x % 2 = 0 → x ^ 2 < y → y % 2 = 1 →
    ¬ Nat.Prime (x + 1) →
    let t := ((y+1)/2)%255255
    97400 ≤ min t (255255-t) → min t (255255-t) < 127628 →
    Nat.primeCounting (x+y) ≤ Nat.primeCounting x + Nat.primeCounting y

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 x y hx _ hx' _ _ hev hy ho _ hcomp _
  let t := ((y+1)/2)%255255
  by_cases hlt0 : min t (255255-t) < 30200
  · exact h1 x y hx hx' hev hy ho hcomp (by change 0 ≤ min t (255255-t); omega) (by change min t (255255-t) < 30200; omega)
  by_cases hlt1 : min t (255255-t) < 63700
  · exact h2 x y hx hx' hev hy ho hcomp (by change 30200 ≤ min t (255255-t); omega) (by change min t (255255-t) < 63700; omega)
  by_cases hlt2 : min t (255255-t) < 97400
  · exact h3 x y hx hx' hev hy ho hcomp (by change 63700 ≤ min t (255255-t); omega) (by change min t (255255-t) < 97400; omega)
  exact h4 x y hx hx' hev hy ho hcomp (by change 97400 ≤ min t (255255-t); omega) (by change min t (255255-t) < 127628; omega)

end OMA.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

