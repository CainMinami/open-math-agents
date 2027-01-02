-- corrects: mo-441973
import Mathlib

/-!
Tangential basepoint of a log singular local system, https://mathoverflow.net/questions/441973
Credit: @pankajarm
Background result: it describes the singular fibre y² = x²(x - 1) of the Legendre family at t = 0 that the question asks
to relate to the local system. Let K be a field, 2 ≠ 0 in K, i ∈ K with i² = -1.
(1) u ↦ (-4u/(1-u)², -4iu(1+u)/(1-u)³) is a bijection from K minus {0, 1} onto the affine points of the cubic other than
the node (0, 0); so with the point at infinity (u = 1) the smooth locus is the multiplicative group K*.
(2) It matches the group laws: for distinct u, v, w the three points are collinear if and only if uvw = 1.
(3) It is twisted: an automorphism σ of K with σ(i) = -i sends the point of u to the point of σ(u)⁻¹. By Galois
descent (not formalised here) this says that over a field k without a square root of -1 the smooth locus is not the split
torus, but its twist by the character of k(i).
(4) At infinity: for t = 1/s the map (x, y) ↦ (sx, sy) takes E_t to s Y² = X (X - 1) (X - s), the quadratic twist by s of
the curve E_s near 0.
Étale cohomology, the monodromy and the fibre at a tangential basepoint itself are not covered.
-/

namespace OMA.S_mo_441973_c2

/-- The fibre at `t` of the Legendre family, as a set of affine points. -/
def legendre {K : Type} [Field K] (t : K) : Set (K × K) :=
  {p | p.2 ^ 2 = p.1 * (p.1 - 1) * (p.1 - t)}

/-- The parametrisation of the smooth locus of the fibre at `0`; `i` is a square root of `-1`. -/
def param {K : Type} [Field K] (i u : K) : K × K :=
  (-4 * u / (1 - u) ^ 2, -4 * i * u * (1 + u) / (1 - u) ^ 3)

/-- Three points of the affine plane lie on a line `α x + β y = γ`. -/
def OnLine {K : Type} [Field K] (p q r : K × K) : Prop :=
  ∃ α β γ : K, (α ≠ 0 ∨ β ≠ 0) ∧
    α * p.1 + β * p.2 = γ ∧ α * q.1 + β * q.2 = γ ∧ α * r.1 + β * r.2 = γ

theorem main : ∀ (K : Type) [Field K] (i : K), (2 : K) ≠ 0 → i ^ 2 = -1 →
    Set.BijOn (param i) {u | u ≠ 0 ∧ u ≠ 1} (legendre (0 : K) \ {(0, 0)}) ∧
    (∀ u v w : K, u ≠ 0 → v ≠ 0 → w ≠ 0 → u ≠ 1 → v ≠ 1 → w ≠ 1 → u ≠ v → v ≠ w → u ≠ w →
      (OnLine (param i u) (param i v) (param i w) ↔ u * v * w = 1)) ∧
    (∀ σ : K ≃+* K, σ i = -i → ∀ u : K, u ≠ 0 → u ≠ 1 →
      (σ (param i u).1, σ (param i u).2) = param i (σ u)⁻¹) ∧
    (∀ s : K, s ≠ 0 → ∀ x y : K, (x, y) ∈ legendre s⁻¹ ↔
      s * (s * y) ^ 2 = (s * x) * (s * x - 1) * (s * x - s)) := by sorry

end OMA.S_mo_441973_c2
