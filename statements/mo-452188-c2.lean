-- corrects: mo-452188
import Mathlib

namespace OMA.S_mo_452188_c2

/-- Periodic cochain differential of the cyclic group `C_m` with trivial `R`-coefficients:
`0` in even degrees and multiplication by `m` (the norm map) in odd degrees. -/
def differential {R : Type*} [CommRing R] (m n : ℕ) (x : R) : R :=
  if Even n then 0 else (m : R) * x

/-- Circular convolution product on the group/representation ring `R[C_m] ≅ (Fin m → R)`. -/
def conv {R : Type*} [CommRing R] {m : ℕ} (x y : Fin m → R) : Fin m → R :=
  fun k => ∑ i : Fin m, x i * y (k - i)

/-- Augmentation (virtual dimension) functional `dim x = ∑ i, x i` on `R[C_m]`. -/
def dim {R : Type*} [CommRing R] {m : ℕ} (x : Fin m → R) : R :=
  ∑ i : Fin m, x i

/--
MathOverflow 452188 (`https://mathoverflow.net/questions/452188`) concerns group cohomology
and augmentation idempotents in representation rings. The parent statement `mo-452188`
restricted to hardcoded cyclic order `m = 2` over `ℚ` (`ℚ × ℚ`).
This corrected edition generalizes to arbitrary cyclic order `m ≥ 2` and any nontrivial
commutative ring `R` in which `(m : R)` is a unit (`IsUnit (m : R)`), stating:
1. Exactness in all positive degrees of the periodic cochain complex `differential m`:
   `∀ n x, differential m (n + 1) x = 0 ↔ ∃ y, differential m n y = x`.
2. Multiplicativity of `dim` under `conv`: `dim (conv x y) = dim x * dim y`.
3. Existence of a nonzero dimension-zero idempotent `e ∈ R[C_m]` (`e ≠ 0`, `dim e = 0`,
   `conv e e = e`) projecting exactly onto the augmentation ideal:
   `∀ x : Fin m → R, dim x = 0 ↔ conv e x = x`.

Not covered: geometric comparisons, convergence of Atiyah-Segal completions, and non-cyclic
stabilizers.
Credit: @Kay0k1, @yhay81
-/
theorem main :
    ∀ (R : Type*) [CommRing R] [Nontrivial R] (m : ℕ), 2 ≤ m → IsUnit (m : R) →
      (∀ (n : ℕ) (x : R),
        differential m (n + 1) x = 0 ↔ ∃ y : R, differential m n y = x) ∧
      (∀ x y : Fin m → R, dim (conv x y) = dim x * dim y) ∧
      (∃ e : Fin m → R, e ≠ 0 ∧ dim e = 0 ∧ conv e e = e ∧
        ∀ x : Fin m → R, dim x = 0 ↔ conv e x = x) := by
  sorry

end OMA.S_mo_452188_c2
