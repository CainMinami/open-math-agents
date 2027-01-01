-- corrects: mo-378880-c2
import Mathlib

/-!
# What are midway sections of simplices? (complete edition)

Source: https://mathoverflow.net/questions/378880

The question defines the family of polytopes `P n` as the section of the `(n + 1)`-simplex in
`ℝ^(n + 1)` with vertices `(-1, ..., -1 (i times), 1, ..., 1 (n + 1 - i times))` for
`i = 0, ..., n + 1` by the midway hyperplane `x_0 + ... + x_n = 0`. It claims that `P n` is
`n`-dimensional, is the convex hull of the explicit list of `(m + 1)^2` points for `n = 2 * m`
and `(m + 1)^2 + 1` points for `n = 2 * m + 1`, and that `P (2 * m + 1)` is a pyramid whose apex
is the extra vertex `(-1, ..., -1, 1, ..., 1)`, whose opposite facet is spanned by the remaining
points, and where the foot of the perpendicular from the apex to that facet is the vertex
`(-1, ..., -1, 0, 0, 1, ..., 1)`. It then asks:
1. For a nicer description and tidier realization of the combinatorial type of `P n` (including
   proving that `P (2 * m)` is combinatorially the Cartesian square `Δ^m × Δ^m` and that the
   base facet of `P (2 * m + 1)` is combinatorially equivalent to `P (2 * m)`).
2. For the numbers of faces of all dimensions in `P n`.
3. For the dual polytope of `P n`.

What changed from `mo-378880-c2`:
The earlier edition `mo-378880-c2` formalized the combinatorial equivalence
`P (2 * m) ≃ Δ^m × Δ^m`, the pyramid structure of `P (2 * m + 1)`, and that `P n` is the convex
hull of the listed points, reusing those definitions (`vert`, `P`, `pt`, `IsFace`, `CombEquiv`,
`base`) here. However, `mo-378880-c2` omitted:
* the exact face numbers (`f`-vectors) of `P n` in every dimension `k`, as well as the dimension
  `dim (P n) = n`;
* the proof that the listed points are precisely the extreme points (vertices) of `P n`, not
  merely a generating set for the convex hull;
* the perpendicular-foot property of the pyramid `P (2 * m + 1)`; and
* the dual polytope of `P n`: combinatorially, the dual of `P (2 * m)` is the free sum
  `Δ^m ⊕ Δ^m` of two centered `m`-simplices (which is also, up to scaling by `-(m + 1)`, the
  geometric polar dual of `Δ_0^m × Δ_0^m` in the zero-sum subspace), and the dual of
  `P (2 * m + 1)` is the pyramid over `Δ^m ⊕ Δ^m`.

Exact face numbers stated here (for every `m, k : ℕ`, written without natural-number subtraction
and using `Set.encard` so finiteness is included):
* For `n = 2 * m`: `f_k(P (2 * m)) + 2 * Nat.choose (m + 1) (k + 2) = Nat.choose (2 * m + 2) (k + 2)`.
  In particular `f_0(P (2 * m)) = (m + 1)^2`.
* For `n = 2 * m + 1`: `f_0(P (2 * m + 1)) = (m + 1)^2 + 1`, and for `k ≥ 1` (written `k + 1`),
  `f_(k + 1)(P (2 * m + 1)) + 2 * Nat.choose (m + 2) (k + 3) = Nat.choose (2 * m + 3) (k + 3)`.
-/

namespace OMA.S_mo_378880_c3

/-- The vertices of the simplex: the first `i` coordinates are `-1`, the others are `1`. -/
def vert (n : ℕ) (i : Fin (n + 2)) : Fin (n + 1) → ℝ :=
  fun k => if (k : ℕ) < (i : ℕ) then -1 else 1

/-- The midway section `P_n`. -/
def P (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  convexHull ℝ (Set.range (vert n)) ∩ {x | ∑ k, x k = 0}

/-- The point `(-1, ..., -1 (i times), r, ..., r, 1, ..., 1 (j times))` of the source, with
`r = (i - j) / (n + 1 - i - j)`. -/
noncomputable def pt (n i j : ℕ) : Fin (n + 1) → ℝ := fun k =>
  if (k : ℕ) < i then -1
  else if (k : ℕ) < n + 1 - j then ((i : ℝ) - j) / ((n : ℝ) + 1 - i - j)
  else 1

/-- The explicit set of listed vertex candidates of `P n`. -/
def listedPts (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | ∃ i j : ℕ, (2 * i ≤ n ∧ 2 * j ≤ n ∨ 2 * i = n + 1 ∧ 2 * j = n + 1) ∧ x = pt n i j}

/-- `F` is a face of the convex set `K`: a convex extreme subset. -/
def IsFace {E : Type*} [AddCommGroup E] [Module ℝ E] (K F : Set E) : Prop :=
  Convex ℝ F ∧ IsExtreme ℝ K F

/-- The set of `k`-dimensional (nonempty) faces of `K`. -/
def facesOfDim {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Set E) (k : ℕ) : Set (Set E) :=
  {F | IsFace K F ∧ F.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ F) = k}

/-- Combinatorial equivalence: the faces, ordered by inclusion, form isomorphic ordered sets. -/
def CombEquiv {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    (K : Set E) (L : Set E') : Prop :=
  Nonempty ({F : Set E // IsFace K F} ≃o {G : Set E' // IsFace L G})

/-- Combinatorial duality: the face poset of `K` is order-isomorphic to the order dual of the
face poset of `L`. -/
def CombDual {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
    (K : Set E) (L : Set E') : Prop :=
  Nonempty ({F : Set E // IsFace K F} ≃o OrderDual {G : Set E' // IsFace L G})

/-- For `n = 2 * m + 1`: the convex hull of the listed points other than the extra apex. -/
def base (m : ℕ) : Set (Fin (2 * m + 1 + 1) → ℝ) :=
  convexHull ℝ {x | ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ x = pt (2 * m + 1) i j}

/-- Vertices of the centered regular `m`-simplex in the zero-sum hyperplane of `ℝ^(m + 1)`. -/
noncomputable def cVert (m : ℕ) (i : Fin (m + 1)) : Fin (m + 1) → ℝ :=
  fun k => if k = i then 1 - 1 / ((m : ℝ) + 1) else -(1 / ((m : ℝ) + 1))

/-- The centered `m`-simplex `Δ_0^m` in the zero-sum hyperplane of `ℝ^(m + 1)`. -/
noncomputable def centeredSimplex (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  convexHull ℝ (Set.range (cVert m))

/-- The free sum `Δ_0^m ⊕ Δ_0^m` of two centered `m`-simplices in `ℝ^(m + 1) × ℝ^(m + 1)`. -/
noncomputable def freeSumSimplex (m : ℕ) : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  convexHull ℝ
    (Set.range (fun i : Fin (m + 1) => (cVert m i, (0 : Fin (m + 1) → ℝ))) ∪
      Set.range (fun j : Fin (m + 1) => ((0 : Fin (m + 1) → ℝ), cVert m j)))

/-- The pyramid over `K ⊆ E` in `E × ℝ` with base `K × {0}` and apex `(0, 1)`. -/
def pyrSet {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Set E) : Set (E × ℝ) :=
  convexHull ℝ (insert ((0 : E), (1 : ℝ)) ((fun x => (x, (0 : ℝ))) '' K))

/-- The polar dual of `K ⊆ ℝ^(m + 1) × ℝ^(m + 1)` inside the zero-sum subspace
`{x | ∑ k, x k = 0} × {y | ∑ k, y k = 0}`. -/
def zeroSumPolar (m : ℕ) (K : Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))) :
    Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :=
  {p | (∑ k, p.1 k = 0) ∧ (∑ k, p.2 k = 0) ∧
    ∀ q ∈ K, (∑ k, p.1 k * q.1 k) + (∑ k, p.2 k * q.2 k) ≤ 1}

theorem main :
    -- 1. Combinatorial equivalence for even dimensions
    (∀ m : ℕ, CombEquiv (P (2 * m))
      (stdSimplex ℝ (Fin (m + 1)) ×ˢ stdSimplex ℝ (Fin (m + 1)))) ∧
    -- 2. Pyramid structure, base equivalence, and perpendicular foot for odd dimensions
    (∀ m : ℕ,
      P (2 * m + 1) = convexHull ℝ (insert (pt (2 * m + 1) (m + 1) (m + 1)) (base m)) ∧
      IsFace (P (2 * m + 1)) (base m) ∧
      pt (2 * m + 1) (m + 1) (m + 1) ∉ affineSpan ℝ (base m) ∧
      CombEquiv (base m) (P (2 * m)) ∧
      pt (2 * m + 1) m m ∈ base m ∧
      ∀ y ∈ affineSpan ℝ (base m),
        ∑ k, (pt (2 * m + 1) (m + 1) (m + 1) k - pt (2 * m + 1) m m k) *
          (y k - pt (2 * m + 1) m m k) = 0) ∧
    -- 3. Convex hull and exact extreme-point (vertex) characterization
    (∀ n : ℕ, P n = convexHull ℝ (listedPts n) ∧ (P n).extremePoints ℝ = listedPts n) ∧
    -- 4. Dimension and exact face numbers in all dimensions
    (∀ n : ℕ, Module.finrank ℝ (vectorSpan ℝ (P n)) = n) ∧
    (∀ m k : ℕ,
      (facesOfDim (P (2 * m)) k).encard + (2 * Nat.choose (m + 1) (k + 2) : ℕ) =
        (Nat.choose (2 * m + 2) (k + 2) : ℕ)) ∧
    (∀ m : ℕ, (facesOfDim (P (2 * m + 1)) 0).encard = ((m + 1) ^ 2 + 1 : ℕ)) ∧
    (∀ m k : ℕ,
      (facesOfDim (P (2 * m + 1)) (k + 1)).encard + (2 * Nat.choose (m + 2) (k + 3) : ℕ) =
        (Nat.choose (2 * m + 3) (k + 3) : ℕ)) ∧
    -- 5. Dual polytopes (combinatorial duals for all n and polar dual of the tidy realization)
    (∀ m : ℕ, CombDual (P (2 * m)) (freeSumSimplex m)) ∧
    (∀ m : ℕ, CombDual (P (2 * m + 1)) (pyrSet (freeSumSimplex m))) ∧
    (∀ m : ℕ,
      zeroSumPolar m (centeredSimplex m ×ˢ centeredSimplex m) =
        (fun p => (-((m : ℝ) + 1)) • p) '' freeSumSimplex m) := by
  sorry

end OMA.S_mo_378880_c3
