-- corrects: mo-434028-c2
import Mathlib

/-!
Colouring Gaussian integers according to a numeral system based on powers of -1+i,
https://mathoverflow.net/questions/434028

The definitions `b`, `units`, `digit`, `step`, and `Reaches`, as well as the first four
conjuncts of `main` (well-definedness of the colouring and exact invariance under
multiplication by `b = -1+i`), are reused from `mo-434028-c2`.

What was missing in `mo-434028-c2`:
`mo-434028-c2` only addressed Feature 1 (fractal invariance under multiplication by `-1+i`)
and did not address Feature 2 (boundedness and count of connected components of the colour
classes) or Feature 3 (the apparent order-3 symmetry up to a dilation).

How `mo-434028-c3` resolves all three features in full:
1. Feature 1: Every nonzero Gaussian integer reaches a unique unit, and multiplication by
   `b = -1+i` preserves every colour identically (with no permutation of colours).
2. Feature 2: For both 4-neighbour (`Adj4`) and 8-neighbour (`Adj8`) lattice adjacency
   (note that a subset of the discrete lattice `GaussianInt` is bounded iff it is finite):
   - every connected component of the colour classes of `1`, `i`, and `-i` is finite;
   - under `Adj4`, the colour class of `-1` has exactly three infinite connected components
     (represented by `-(b^3)`, `-b`, `-(b^2)`) together with the isolated singleton `{-1}`;
   - under `Adj8`, the colour class of `-1` has exactly three connected components in total
     (represented by `-1`, `-b`, `-(b^2)`), and all three are infinite.
3. Feature 3: The apparent order-3 symmetry up to a dilation is explained precisely by three
   facts:
   (a) Under both `Adj4` and `Adj8`, multiplication by `b` cyclically permutes the three
       infinite components of colour `-1` with exact order 3 (so `b^3 = 2+2i` preserves each).
   (b) Each infinite component of colour `-1` contains the sequence `-(b^(3k+r))` (`k >= 1`)
       lying on the logarithmic spiral `spiral r` in `ℂ`, and multiplication by the primitive
       cube root of unity `ω = exp(2πi/3)` cyclically permutes `spiral 0`, `spiral 1`, and
       `spiral 2` with exact order 3 (without dilation).
   (c) As a complex similarity of the plane, the exact symmetry generator `b = -1+i` actually
       has rotational order 8 (not 3) modulo positive real dilations: `b^n ∈ ℝ_{>0} ↔ 8 ∣ n`
       (in particular `b^8 = 16`, while `b^3 = 2+2i` is not a positive real dilation).
-/

namespace OMA.S_mo_434028_c3

/-- The base `-1+i`. -/
def b : GaussianInt := ⟨-1, 1⟩

/-- The four units `1, -1, i, -i`. -/
def units : Set GaussianInt := {1, -1, ⟨0, 1⟩, ⟨0, -1⟩}

/-- The digit `t = Re z + Im z mod 2`. -/
def digit (z : GaussianInt) : ℤ := (z.re + z.im) % 2

/-- `(z - t)/(-1+i)` in coordinates. -/
def step (z : GaussianInt) : GaussianInt :=
  ⟨(-(z.re - digit z) + z.im) / 2, (-(z.re - digit z) - z.im) / 2⟩

/-- The algorithm started at `z` stops at the unit `u`. -/
inductive Reaches : GaussianInt → GaussianInt → Prop
  | stop (u : GaussianInt) : u ∈ units → Reaches u u
  | next (z u : GaussianInt) : z ∉ units → z ≠ 0 → Reaches (step z) u → Reaches z u

/-- 4-neighbour (von Neumann) adjacency on the Gaussian integer lattice. -/
def Adj4 (z w : GaussianInt) : Prop :=
  (w.re - z.re) ^ 2 + (w.im - z.im) ^ 2 = 1

/-- 8-neighbour (Moore) adjacency on the Gaussian integer lattice. -/
def Adj8 (z w : GaussianInt) : Prop :=
  z ≠ w ∧ |w.re - z.re| ≤ 1 ∧ |w.im - z.im| ≤ 1

/-- Two Gaussian integers lie in the same connected component of colour `u` under `Adj`. -/
def SameComp (Adj : GaussianInt → GaussianInt → Prop) (u z w : GaussianInt) : Prop :=
  Relation.ReflTransGen (fun x y => Reaches x u ∧ Reaches y u ∧ Adj x y) z w

/-- The connected component of `z` inside the colour class of `u` under `Adj`. -/
def CompOf (Adj : GaussianInt → GaussianInt → Prop) (u z : GaussianInt) : Set GaussianInt :=
  {w | SameComp Adj u z w}

/-- Standard embedding of `GaussianInt` into `ℂ`. -/
noncomputable def toComplex (z : GaussianInt) : ℂ :=
  (z.re : ℂ) + (z.im : ℂ) * Complex.I

/-- The three logarithmic spiral backbones of the infinite components of colour `-1`. -/
noncomputable def spiral (r : Fin 3) : Set ℂ :=
  {c : ℂ | ∃ t : ℝ,
    c = -(toComplex b) ^ (r : ℕ) *
        ((Real.rpow 2 (3 * t / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi * t / 4))}

theorem main :
    (∀ z : GaussianInt, z = b * step z + (digit z : GaussianInt)) ∧
    (∀ z u : GaussianInt, Reaches z u → u ∈ units) ∧
    (∀ z : GaussianInt, z ≠ 0 → ∃! u : GaussianInt, Reaches z u) ∧
    (∀ z u : GaussianInt, Reaches (b * z) u ↔ Reaches z u) ∧
    (∀ u ∈ ({(1 : GaussianInt), ⟨0, 1⟩, ⟨0, -1⟩} : Set GaussianInt),
      ∀ z : GaussianInt, Reaches z u →
        (CompOf Adj4 u z).Finite ∧ (CompOf Adj8 u z).Finite) ∧
    (let z0 : GaussianInt := -(b ^ 3)
     let z1 : GaussianInt := -b
     let z2 : GaussianInt := -(b ^ 2)
     Reaches z0 (-1) ∧ Reaches z1 (-1) ∧ Reaches z2 (-1) ∧
     (CompOf Adj4 (-1) z0).Infinite ∧
     (CompOf Adj4 (-1) z1).Infinite ∧
     (CompOf Adj4 (-1) z2).Infinite ∧
     ¬ SameComp Adj4 (-1) z0 z1 ∧
     ¬ SameComp Adj4 (-1) z1 z2 ∧
     ¬ SameComp Adj4 (-1) z2 z0 ∧
     CompOf Adj4 (-1) (-1) = {-1} ∧
     (∀ z : GaussianInt, Reaches z (-1) → z ≠ -1 →
       SameComp Adj4 (-1) z z0 ∨ SameComp Adj4 (-1) z z1 ∨ SameComp Adj4 (-1) z z2) ∧
     (∀ z : GaussianInt, SameComp Adj4 (-1) z z0 → SameComp Adj4 (-1) (b * z) z1) ∧
     (∀ z : GaussianInt, SameComp Adj4 (-1) z z1 → SameComp Adj4 (-1) (b * z) z2) ∧
     (∀ z : GaussianInt, SameComp Adj4 (-1) z z2 → SameComp Adj4 (-1) (b * z) z0)) ∧
    (let w0 : GaussianInt := -1
     let w1 : GaussianInt := -b
     let w2 : GaussianInt := -(b ^ 2)
     Reaches w0 (-1) ∧ Reaches w1 (-1) ∧ Reaches w2 (-1) ∧
     (CompOf Adj8 (-1) w0).Infinite ∧
     (CompOf Adj8 (-1) w1).Infinite ∧
     (CompOf Adj8 (-1) w2).Infinite ∧
     ¬ SameComp Adj8 (-1) w0 w1 ∧
     ¬ SameComp Adj8 (-1) w1 w2 ∧
     ¬ SameComp Adj8 (-1) w2 w0 ∧
     (∀ z : GaussianInt, Reaches z (-1) →
       SameComp Adj8 (-1) z w0 ∨ SameComp Adj8 (-1) z w1 ∨ SameComp Adj8 (-1) z w2) ∧
     (∀ z : GaussianInt, SameComp Adj8 (-1) z w0 → SameComp Adj8 (-1) (b * z) w1) ∧
     (∀ z : GaussianInt, SameComp Adj8 (-1) z w1 → SameComp Adj8 (-1) (b * z) w2) ∧
     (∀ z : GaussianInt, SameComp Adj8 (-1) z w2 → SameComp Adj8 (-1) (b * z) w0)) ∧
    ((∀ k : ℕ, 1 ≤ k →
        SameComp Adj4 (-1) (-(b ^ (3 * k))) (-(b ^ 3)) ∧
        SameComp Adj4 (-1) (-(b ^ (3 * k + 1))) (-b) ∧
        SameComp Adj4 (-1) (-(b ^ (3 * k + 2))) (-(b ^ 2)) ∧
        toComplex (-(b ^ (3 * k))) ∈ spiral 0 ∧
        toComplex (-(b ^ (3 * k + 1))) ∈ spiral 1 ∧
        toComplex (-(b ^ (3 * k + 2))) ∈ spiral 2) ∧
     let ω : ℂ := Complex.exp (Complex.I * (2 * Real.pi / 3))
     ω ^ 3 = 1 ∧ ω ≠ 1 ∧
     (fun c => ω * c) '' spiral 0 = spiral 1 ∧
     (fun c => ω * c) '' spiral 1 = spiral 2 ∧
     (fun c => ω * c) '' spiral 2 = spiral 0) ∧
    (∀ n : ℕ, (∃ r : ℝ, 0 < r ∧ (toComplex b) ^ n = (r : ℂ)) ↔ 8 ∣ n) := by sorry

end OMA.S_mo_434028_c3
