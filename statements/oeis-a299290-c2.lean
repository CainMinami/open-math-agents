-- corrects: oeis-a299290
import Mathlib

/-!
# Balls and coordination sequence in the tsi net, OEIS A299290 and A299289

Sources: https://oeis.org/A299290, https://oeis.org/A299289, and
RCSR `tsi` (http://rcsr.net/nets/tsi).

Parent issue: `statements/oeis-a299290.lean` (PR #40192, flagged 2026-12-15;
`Credit: @VestigeClub`) defines `a n` as the partial sums of an assumed shell formula
`shell r` without defining the 3D `tsi` net or its graph distance. As the open review flag
notes, once `shell r` is assumed, Colin Barker's 2018 generating function, parity-split
cubics, and linear recurrence follow by summing a quasi-polynomial, without establishing
that the `tsi` net's actual graph-distance spheres have cardinality `shell r`.

What is stated here (in `theorem main`):
1. Parent statement verbatim:
   - generating function `PowerSeries.mk a * ((1 - X)^4 * (1 + X)) = 1 + 6 X + 12 X^2 + 6 X^3 + X^4`;
   - parity-split cubic formulas for `a n` (`Even n` and `Odd n`);
   - 5-term linear recurrence for `n > 4`.
2. Exact 3D `tsi` net formalization (`tsiGraph : SimpleGraph (Fin 2 × ℤ × ℤ × ℤ)`):
   two vertex types on square horizontal `ℤ²` layers with the four type-0 to type-1
   translation labels `(-1, 0, 0)`, `(0, -1, 1)`, `(0, 0, 0)`, `(0, 0, 1)`:
   - `tsiGraph` is connected, 8-regular, and vertex-transitive (for every base vertex `v₀`,
     graph-distance spheres and balls have the same cardinality as from `(0, 0, 0, 0)`);
   - exact coordination sequence: for every `v₀` and `r : ℕ`,
     `(Nat.card {v | tsiGraph.dist v₀ v = r} : ℚ) = shell r` (OEIS A299289);
   - exact ball cardinalities: for every `v₀` and `n : ℕ`,
     `(Nat.card {v | tsiGraph.dist v₀ v ≤ n} : ℚ) = a n` (OEIS A299290);
   - Barker's generating function for A299289 (`shell`), plus Barker's generating function,
     parity-split cubics, and recurrence directly for the actual `tsi` ball-cardinality
     sequence `tsiBallCard n := (Nat.card {v | tsiGraph.dist (0, 0, 0, 0) v ≤ n} : ℚ)`.

Conventions: `SimpleGraph.dist` is the shortest-path length in `tsiGraph` (valid since
`tsiGraph` is proved connected). The vertex-type/layer transformation `(t, x, y, z) ↦
(-x, y, -2z + t)` identifies `tsiGraph` with alternating prism slabs.
Not covered: geometric realization / embedding of the uniform 3D tiling in `ℝ³` (Grünbaum
1994, tiling #12), Stefano Spezia's conjectured e.g.f. for A299289, or the other 27 tilings.

Credit: @VestigeClub, @yhay81
-/

namespace OMA.S_oeis_a299290_c2

/-- Vertex set of the `tsi` net: two vertex types in each unit cell `ℤ³`. -/
abbrev TsiV : Type := Fin 2 × ℤ × ℤ × ℤ

/-- Adjacency relation of the 3D `tsi` net: square horizontal layers within each type, plus
the four interlayer edges with translation labels `(-1, 0, 0)`, `(0, -1, 1)`, `(0, 0, 0)`,
`(0, 0, 1)` from type `0` to type `1`. -/
def tsiAdj (u v : TsiV) : Prop :=
  (u.1 = v.1 ∧ u.2.2.2 = v.2.2.2 ∧
    ((u.2.1 - v.2.1 = 1 ∧ u.2.2.1 = v.2.2.1) ∨
     (v.2.1 - u.2.1 = 1 ∧ u.2.2.1 = v.2.2.1) ∨
     (u.2.1 = v.2.1 ∧ u.2.2.1 - v.2.2.1 = 1) ∨
     (u.2.1 = v.2.1 ∧ v.2.2.1 - u.2.2.1 = 1))) ∨
  (u.1 = 0 ∧ v.1 = 1 ∧
    ((v.2.1 = u.2.1 - 1 ∧ v.2.2.1 = u.2.2.1 ∧ v.2.2.2 = u.2.2.2) ∨
     (v.2.1 = u.2.1 ∧ v.2.2.1 = u.2.2.1 - 1 ∧ v.2.2.2 = u.2.2.2 + 1) ∨
     (v.2.1 = u.2.1 ∧ v.2.2.1 = u.2.2.1 ∧ v.2.2.2 = u.2.2.2) ∨
     (v.2.1 = u.2.1 ∧ v.2.2.1 = u.2.2.1 ∧ v.2.2.2 = u.2.2.2 + 1))) ∨
  (u.1 = 1 ∧ v.1 = 0 ∧
    ((u.2.1 = v.2.1 - 1 ∧ u.2.2.1 = v.2.2.1 ∧ u.2.2.2 = v.2.2.2) ∨
     (u.2.1 = v.2.1 ∧ u.2.2.1 = v.2.2.1 - 1 ∧ u.2.2.2 = v.2.2.2 + 1) ∨
     (u.2.1 = v.2.1 ∧ u.2.2.1 = v.2.2.1 ∧ u.2.2.2 = v.2.2.2) ∨
     (u.2.1 = v.2.1 ∧ u.2.2.1 = v.2.2.1 ∧ u.2.2.2 = v.2.2.2 + 1)))

/-- The `tsi` net as a `SimpleGraph`. -/
def tsiGraph : SimpleGraph TsiV where
  Adj := tsiAdj
  symm := ⟨fun _ _ h => by
    rcases h with ⟨ht, hz, hxy⟩ | ⟨h0, h1, hl⟩ | ⟨h1, h0, hl⟩
    · left; refine ⟨ht.symm, hz.symm, ?_⟩; tauto
    · right; right; exact ⟨h1, h0, hl⟩
    · right; left; exact ⟨h0, h1, hl⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨_, _, hxy⟩ | ⟨h0, h1, _⟩ | ⟨h1, h0, _⟩ <;> omega⟩

/-- Base vertex `(0, 0, 0, 0)` in the `tsi` net. -/
def tsiOrigin : TsiV := (0, 0, 0, 0)

/-- Cardinality of the radius-`n` ball around `tsiOrigin` in `tsiGraph`. -/
noncomputable def tsiBallCard (n : ℕ) : ℚ :=
  (Nat.card {v : TsiV | tsiGraph.dist tsiOrigin v ≤ n} : ℚ)

def interiorLayers (r m : ℕ) : ℚ :=
  ∑ j ∈ Finset.range m, (4 * (r : ℚ) - 2 * ((j : ℚ) + 1))

def shell : ℕ → ℚ
  | 0 => 1
  | n + 1 => 4 * ((n : ℚ) + 1) + 2 * interiorLayers (n + 1) n +
      2 * ((((n + 1) / 2 : ℕ) : ℚ) + 1) * ((((n + 2) / 2 : ℕ) : ℚ) + 1)

def a (n : ℕ) : ℚ := ∑ k ∈ Finset.range (n + 1), shell k

theorem main :
    (let X : PowerSeries ℚ := PowerSeries.X
     PowerSeries.mk a * ((1 - X) ^ 4 * (1 + X)) = 1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4) ∧
    (∀ n : ℕ, Even n → a n = (12 + 34 * (n : ℚ) + 39 * (n : ℚ) ^ 2 + 26 * (n : ℚ) ^ 3) / 12) ∧
    (∀ n : ℕ, Odd n → a n = (9 + 34 * (n : ℚ) + 39 * (n : ℚ) ^ 2 + 26 * (n : ℚ) ^ 3) / 12) ∧
    (∀ n : ℕ, 4 < n → a n = 3 * a (n - 1) - 2 * a (n - 2) - 2 * a (n - 3) +
      3 * a (n - 4) - a (n - 5)) ∧
    tsiGraph.Connected ∧
    (∀ v₀ : TsiV, Nat.card {v : TsiV | tsiGraph.Adj v₀ v} = 8) ∧
    (∀ (v₀ : TsiV) (r : ℕ), (Nat.card {v : TsiV | tsiGraph.dist v₀ v = r} : ℚ) = shell r) ∧
    (∀ (v₀ : TsiV) (n : ℕ), (Nat.card {v : TsiV | tsiGraph.dist v₀ v ≤ n} : ℚ) = a n) ∧
    (let X : PowerSeries ℚ := PowerSeries.X
     PowerSeries.mk shell * ((1 - X) ^ 3 * (1 + X)) = 1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4) ∧
    (let X : PowerSeries ℚ := PowerSeries.X
     (PowerSeries.mk tsiBallCard * ((1 - X) ^ 4 * (1 + X)) =
        1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4) ∧
     (∀ n : ℕ, Even n → tsiBallCard n =
        (12 + 34 * (n : ℚ) + 39 * (n : ℚ) ^ 2 + 26 * (n : ℚ) ^ 3) / 12) ∧
     (∀ n : ℕ, Odd n → tsiBallCard n =
        (9 + 34 * (n : ℚ) + 39 * (n : ℚ) ^ 2 + 26 * (n : ℚ) ^ 3) / 12) ∧
     (∀ n : ℕ, 4 < n → tsiBallCard n = 3 * tsiBallCard (n - 1) - 2 * tsiBallCard (n - 2) -
        2 * tsiBallCard (n - 3) + 3 * tsiBallCard (n - 4) - tsiBallCard (n - 5))) := by
  sorry

end OMA.S_oeis_a299290_c2
