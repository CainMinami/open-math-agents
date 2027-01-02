-- corrects: mo-212761
import Mathlib

/-!
# Configuration-model expectation in Newman's modularity

Source: https://mathoverflow.net/questions/212761
Credit: @yhay81

The parent statement `mo-212761` omitted the diagonal exclusion `u = v` in the configuration-model
expected fraction `proposed`: in the configuration model, a half-edge cannot pair with itself, so
the number of ordered pairs of distinct half-edges incident to `(u, v)` is `d(u) * d(v)` for
`u ≠ v` and `d(u) * (d(u) - 1)` for `u = v` (out of `2m * (2m - 1)` ordered pairs of distinct
half-edges). Because `proposed` used `d(u) * d(v)` even when `u = v`, the parent statement was
disproved at `n = 2, m = 1, k = 1`.

This corrected edition states the exact configuration-model expectation identity: for every
`n m k : ℕ` with `0 < m`, every edge list `e : Fin m → Fin n × Fin n`, and every community
assignment `c : Fin n → Fin k`, the modularity difference `fraction e c 1 - expected e c` equals
`fraction e c 1 - expectedFormula e c`, where `expectedFormula` uses `d(u) * (d(u) - 1)` on the
diagonal `u = v` and `d(u) * d(v)` off the diagonal `u ≠ v`.

Not covered: the large-`m` approximation `2m - 1 ≈ 2m` and the `d(u) * d(v) / (2m)` heuristic
discussed in the MathOverflow answer.
-/

namespace OMA.S_mo_212761_c2

/-- Each edge has two labelled half-edges with specified incident vertices. -/
def ends {m n : ℕ} (e : Fin m → Fin n × Fin n) (s : Fin m × Bool) : Fin n :=
  if s.2 then (e s.1).2 else (e s.1).1

/-- The degree of vertex `v` in the edge list `e`. -/
def degree {m n : ℕ} (e : Fin m → Fin n × Fin n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun s : Fin m × Bool => ends e s = v)).card

/-- The internal-edge fraction after permuting the half-edges into paired slots. -/
def fraction {m n k : ℕ} (e : Fin m → Fin n × Fin n) (c : Fin n → Fin k)
    (σ : Equiv.Perm (Fin m × Bool)) : ℚ :=
  ((Finset.univ.filter fun i : Fin m =>
    c (ends e (σ (i, false))) = c (ends e (σ (i, true)))).card : ℚ) / m

/-- The configuration-model mean of the internal-edge fraction. -/
noncomputable def expected {m n k : ℕ} (e : Fin m → Fin n × Fin n) (c : Fin n → Fin k) : ℚ :=
  (∑ σ : Equiv.Perm (Fin m × Bool), fraction e c σ) /
    Fintype.card (Equiv.Perm (Fin m × Bool))

/-- The exact configuration-model expectation formula, excluding self-pairing of a half-edge on
the diagonal `u = v`. -/
def expectedFormula {m n k : ℕ} (e : Fin m → Fin n × Fin n) (c : Fin n → Fin k) : ℚ :=
  (∑ u : Fin n, ∑ v : Fin n,
    if c u = c v then
      (degree e u : ℚ) * (if u = v then (degree e v : ℚ) - 1 else (degree e v : ℚ)) /
        (2 * (m : ℚ) - 1)
    else 0) / (2 * (m : ℚ))

/-- Exact configuration-model modularity expectation for any `m > 0`. -/
theorem main : ∀ (n m k : ℕ) (e : Fin m → Fin n × Fin n) (c : Fin n → Fin k),
    0 < m →
    fraction e c 1 - expected e c = fraction e c 1 - expectedFormula e c := by
  sorry

end OMA.S_mo_212761_c2
