-- corrects: mo-118634
import Mathlib

/-!
MathOverflow 118634, Hauke Reddmann. A constructive pseudo-symmetry model for MCp₃.

Use D₃h coordinates (k,r,h) with k a third-turn count, r a vertical reflection
and h the horizontal reflection. Each radial ring has coordinates z = x + iy
in its tangential and vertical directions. Free rotation allows evaluation at
any phase. Choose the band-limited interpolation of the five sites separately
for C and H, with frequencies -2 through 2. This specifies a continuation,
not a claim about which force constants describe a particular experiment.
The sampling result applies in particular to any rotated regular pentagon.
-/
namespace OMA.S_mo_118634_c2

def vertex (k : Fin 3) (r : Bool) (i : Fin 3) : Fin 3 :=
  k + if r then -i else i

def fixedRings (k : Fin 3) (r : Bool) : ℤ :=
  ∑ i : Fin 3, if vertex k r i = i then (1 : ℤ) else 0

def sgn (b : Bool) : ℤ := if b then -1 else 1

/-- On the unit circle inversion is conjugation. -/
noncomputable def phase (r h : Bool) (z : ℂ) : ℂ :=
  (sgn r : ℂ) * (if r == h then z else z⁻¹)

noncomputable def wave (a : Fin 5 → ℂ) (z : ℂ) : ℂ :=
  (∑ j : Fin 5, z ^ j.val * a j) / z ^ 2

/-- Pullback on Fourier coefficients. The half-turn reverses the odd harmonics' signs. -/
def transport (r h : Bool) (a : Fin 5 → ℂ) (j : Fin 5) : ℂ :=
  (sgn r : ℂ) ^ j.val * a (if r == h then j else Fin.rev j)

def ringTrace (r h : Bool) : ℤ :=
  ∑ j : Fin 5, if (if r == h then j else Fin.rev j) = j then sgn r ^ j.val else 0

/-- Ordinary atom count for the frozen pentagon with site zero in the centroid plane. -/
def fixedSites (h : Bool) : ℤ :=
  ∑ j : Fin 5, if (if h then -j else j) = j then (1 : ℤ) else 0

/-- The planar character is the triangle permutation trace minus its constant line.
Add the central metal and two species per ring. Remove translations (polar)
and rotations (axial, twisted by the determinant). -/
def vibrations (k : Fin 3) (r h : Bool) (siteTrace : ℤ) : ℤ :=
  let polar := fixedRings k r - 1 + sgn h
  (1 + 2 * fixedRings k r * siteTrace) * polar - polar - sgn r * sgn h * polar

/-- Conventional order A₁', A₂', A₁'', A₂'', E', E''.
The C₂' generator has both reflection bits set. -/
def irreps (k : Fin 3) (r h : Bool) (a b c d e f : ℕ) : ℤ :=
  a + b * sgn r + (c * sgn r + d) * sgn h + (e + f * sgn h) * (fixedRings k r - 1)

theorem main :
    (∀ k r l s i, vertex k r (vertex l s i) = vertex (vertex k r l) (r ^^ s) i) ∧
    (∀ z : Fin 5 → ℂ, Function.Injective z → (∀ i, z i ≠ 0) →
      Function.Bijective (fun a i => wave a (z i))) ∧
    (∀ r h : Bool, ∀ a z, z ≠ 0 → wave (transport r h a) z = wave a (phase r h z)) ∧
    (∀ r h s t : Bool, ∀ a, transport r h (transport s t a) =
      transport (r ^^ s) (h ^^ t) a) ∧
    (∀ r h : Bool, (ringTrace r h : ℂ) =
      ∑ j : Fin 5, transport r h (Pi.single j 1) j) ∧
    (∀ k h, vibrations k false h (fixedSites h) =
      vibrations k false h (ringTrace false h)) ∧
    (∀ k r h, vibrations k r h (ringTrace r h) = irreps k r h 8 7 6 8 16 13) := by sorry

end OMA.S_mo_118634_c2
