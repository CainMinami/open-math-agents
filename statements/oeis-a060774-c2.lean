-- corrects: oeis-a060774
import Mathlib

/-!
# A060774: Surface lattice paths on the n × n × n cube and Mathar's recurrences

Source: https://oeis.org/A060774
Credit: @ivillar, @yhay81

OEIS A060774(n) counts monotone lattice paths from `(0, 0, 0)` to `(n, n, n)` along the
surface of the `n × n × n` cube `[0, n]^3` (every visited lattice point has at least one
coordinate equal to `0` or `n`). The parent statement (`oeis-a060774`) defined `a(n)` directly
by the closed form `6 * C(3n, n) - 6 * C(2n, n)`, bypassing the lattice-path definition so
that Mathar's recurrences reduced to a 2-line algebraic check.

This corrected edition defines `surfacePathCount n` directly from the monotone lattice paths
on the surface of `[0, n]^3`, and states that for every `n ≥ 1`,
`surfacePathCount n = 6 * Nat.choose (3 * n) n - 6 * Nat.choose (2 * n) n`,
together with R. J. Mathar's two recurrences (Oct 31 2015) for `n ≥ 5` and `n ≥ 3`.

Not covered: the `n = 0` term (`a(0) = 1`, where Mathar's recurrences do not apply).
-/

namespace OMA.S_oeis_a060774_c2

/-- A monotone lattice path from `(0, 0, 0)` to `(n, n, n)` is a word `w : Fin (3 * n) → Fin 3`
taking each direction `0, 1, 2` exactly `n` times. -/
def IsCubePath (n : ℕ) (w : Fin (3 * n) → Fin 3) : Prop :=
  ∀ d : Fin 3, (Finset.univ.filter (fun t : Fin (3 * n) => w t = d)).card = n

/-- The `d`-th coordinate of the path `w` after `k` steps. -/
def coord {n : ℕ} (w : Fin (3 * n) → Fin 3) (k : ℕ) (d : Fin 3) : ℕ :=
  (Finset.univ.filter (fun t : Fin (3 * n) => t.1 < k ∧ w t = d)).card

/-- A path stays on the surface of `[0, n]^3` if at every step `0 ≤ k ≤ 3n` at least one
coordinate is `0` or `n`. -/
def OnSurface (n : ℕ) (w : Fin (3 * n) → Fin 3) : Prop :=
  ∀ k ≤ 3 * n, ∃ d : Fin 3, coord w k d = 0 ∨ coord w k d = n

/-- A060774(n): the number of monotone lattice paths from `(0, 0, 0)` to `(n, n, n)` staying
on the surface of `[0, n]^3`. -/
noncomputable def surfacePathCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin (3 * n) → Fin 3)).filter
    (fun w => IsCubePath n w ∧ OnSurface n w)).card

/-- Closed form and R. J. Mathar's two recurrences for `surfacePathCount`. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n →
      surfacePathCount n = 6 * Nat.choose (3 * n) n - 6 * Nat.choose (2 * n) n) ∧
    (∀ n : ℕ, 5 ≤ n →
      (2 * n * (2 * n - 1) * (n - 1) : ℤ) * surfacePathCount n +
      ((n - 1) * (13 * n ^ 2 - 209 * n + 258) : ℤ) * surfacePathCount (n - 1) +
      (2 * (-259 * n ^ 3 + 1785 * n ^ 2 - 3728 * n + 2460) : ℤ) * surfacePathCount (n - 2) +
      (6 * (295 * n ^ 3 - 2068 * n ^ 2 + 4833 * n - 3780) : ℤ) * surfacePathCount (n - 3) -
      (36 * (3 * n - 10) * (2 * n - 7) * (3 * n - 11) : ℤ) * surfacePathCount (n - 4) = 0) ∧
    (∀ n : ℕ, 3 ≤ n →
      (2 * n * (n - 1) * (2 * n - 1) * (11 * n ^ 2 - 33 * n + 24) : ℤ) * surfacePathCount n -
      ((n - 1) * (473 * n ^ 4 - 1892 * n ^ 3 + 2561 * n ^ 2 - 1338 * n + 216) : ℤ) *
        surfacePathCount (n - 1) +
      (6 * (3 * n - 5) * (3 * n - 4) * (2 * n - 3) * (11 * n ^ 2 - 11 * n + 2) : ℤ) *
        surfacePathCount (n - 2) = 0) := by
  sorry

end OMA.S_oeis_a060774_c2
