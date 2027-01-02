-- corrects: mo-461362
import Mathlib

/-!
Restrict the integral cubic to u + t v. The coefficients in ascending
order are d, c, b, a. The tangent at t = 0 on the associated Weierstrass
curve gives the doubled abscissa (c² - 4bd)/(4ad). Clearing denominators
and twisting by a gives integral polynomial formulas even for singular
restrictions. The last clause witnesses a change of projective direction.
-/
namespace OMA.S_mo_461362_c2

variable {K : Type} [CommRing K]

abbrev Vec (K : Type) := Fin 3 → K

def F (k : Fin 10 → K) (u : Vec K) : K :=
    k 0 * (u 0 * u 0 * u 0) +
    k 1 * (u 0 * u 0 * u 1) +
    k 2 * (u 0 * u 0 * u 2) +
    k 3 * (u 0 * u 1 * u 1) +
    k 4 * (u 0 * u 1 * u 2) +
    k 5 * (u 0 * u 2 * u 2) +
    k 6 * (u 1 * u 1 * u 1) +
    k 7 * (u 1 * u 1 * u 2) +
    k 8 * (u 1 * u 2 * u 2) +
    k 9 * (u 2 * u 2 * u 2)

def C (k : Fin 10 → K) (u v : Vec K) : K :=
    k 0 * (u 0 * u 0 * v 0 + u 0 * v 0 * u 0 + v 0 * u 0 * u 0) +
    k 1 * (u 0 * u 0 * v 1 + u 0 * v 0 * u 1 + v 0 * u 0 * u 1) +
    k 2 * (u 0 * u 0 * v 2 + u 0 * v 0 * u 2 + v 0 * u 0 * u 2) +
    k 3 * (u 0 * u 1 * v 1 + u 0 * v 1 * u 1 + v 0 * u 1 * u 1) +
    k 4 * (u 0 * u 1 * v 2 + u 0 * v 1 * u 2 + v 0 * u 1 * u 2) +
    k 5 * (u 0 * u 2 * v 2 + u 0 * v 2 * u 2 + v 0 * u 2 * u 2) +
    k 6 * (u 1 * u 1 * v 1 + u 1 * v 1 * u 1 + v 1 * u 1 * u 1) +
    k 7 * (u 1 * u 1 * v 2 + u 1 * v 1 * u 2 + v 1 * u 1 * u 2) +
    k 8 * (u 1 * u 2 * v 2 + u 1 * v 2 * u 2 + v 1 * u 2 * u 2) +
    k 9 * (u 2 * u 2 * v 2 + u 2 * v 2 * u 2 + v 2 * u 2 * u 2)

def Q (k : Fin 10 → K) (u v : Vec K) : Vec K :=
  let a := F k v
  let n := C k u v ^ 2 - 4 * C k v u * F k u
  fun i => a * (4 * a * F k u) * u i + a * n * v i

def R (k : Fin 10 → K) (u v : Vec K) : K :=
  let a := F k v
  let n := C k u v ^ 2 - 4 * C k v u * F k u
  Neg.neg (a ^ 2 * (8 * a * F k u ^ 2 + C k u v * n))

theorem main :
    (∀ (K : Type) [CommRing K] (k : Fin 10 → K) (u v : Vec K),
      R k u v ^ 2 = F k (Q k u v)) ∧
    (∀ (k : Fin 10 → ℚ) (x : Vec ℚ) (y : ℚ), y ≠ 0 → y ^ 2 = F k x →
      ∃ u v, Q k u v = x ∧ R k u v = y) ∧
    (∃ (k : Fin 10 → ℤ) (u v : Vec ℤ),
      Q k u v 0 * u 1 ≠ Q k u v 1 * u 0 ∧ R k u v ≠ 0) := by
  sorry

end OMA.S_mo_461362_c2
