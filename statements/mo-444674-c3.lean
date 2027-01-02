-- corrects: mo-444674-c2
import Mathlib

/-!
# When is the complex orbit of a diagonalizable linear ODE an algebraic variety?

Source: https://mathoverflow.net/questions/444674

The source asks when the complex-time orbit `V = {exp (t A) x₀ : t ∈ ℂ} ⊆ ℂⁿ` of a
diagonalizable linear system `x' = A x` (`A = V Λ V⁻¹`, `Λ = diag(λ₁, ..., λₙ)`,
`uᵢᵀ` the rows of `V⁻¹`) is an algebraic variety, notes that any integer relation
`∑ᵢ aᵢ λᵢ = 0` places `V` inside the invariant hypersurface
`∏ᵢ (uᵢᵀ x)^{aᵢ} = ∏ᵢ (uᵢᵀ x₀)^{aᵢ}`, and asks whether the orbit fills the hypersurface.

What was missing from `mo-444674-c2`:
The previous edition `mo-444674-c2` treated only the sub-question of whether the orbit
fills the single invariant hypersurface of one nonzero integer relation for `n ≥ 2` and
initial conditions `x₀` off all coordinate hyperplanes `uᵢᵀ x = 0`. It did not answer:
1. the main title question (when the complex orbit `V` is an algebraic variety in `ℂⁿ`,
   both as a quasi-affine algebraic variety / Zariski locally closed set and as an affine
   algebraic set / Zariski-closed set, and when every orbit of `x' = A x` has this
   property), for all `n : ℕ` and all `x₀ ∈ ℂⁿ` (including `x₀` on coordinate hyperplanes);
2. the intersection of all invariant hypersurfaces arising from multiple integer relations
   (identifying the exact Zariski closure of the orbit and characterizing when the orbit
   fills the full torus or polynomial intersection);
3. the `n = 1` case of filling a single invariant hypersurface.

The single-relation definitions (`orbit`, `mono`, `torusLevel`, `posPart`, `negPart`,
`polyLevel`) and the `n = 2` and `n ≥ 3` single-relation clauses in `main` are reused
from `mo-444674-c2`.

What `main` establishes for every diagonalizable `A = V diag(ev) V⁻¹` (`V` invertible):
1. For every `n : ℕ` and every `x₀ : Fin n → ℂ` (with `y₀ = V⁻¹ *ᵥ x₀`):
   - `zariskiClosure (orbit A x₀) = allPolyLevel V⁻¹ ev x₀`: the Zariski closure of the
     orbit is the exact intersection of the coordinate hyperplanes containing `x₀` and all
     cleared-denominator invariant hypersurfaces `polyLevel V⁻¹ a x₀` over active integer
     relations `a`.
   - `IsQuasiAffine (orbit A x₀) ↔ orbit A x₀ = allTorusLevel V⁻¹ ev x₀ ↔
     ActiveCommensurable ev y₀`: the orbit is a quasi-affine algebraic variety (equivalently,
     fills the full torus intersection) if and only if all active eigenvalues (`y₀ i ≠ 0`)
     are integer multiples of a single complex number `ω`.
   - `IsAlgebraicSet (orbit A x₀) ↔ orbit A x₀ = allPolyLevel V⁻¹ ev x₀ ↔
     ActiveClosedSpec ev y₀`: the orbit is a Zariski-closed affine algebraic set
     (equivalently, fills the full polynomial intersection) if and only if either all active
     eigenvalues are `0`, or they are integer multiples of some `ω ≠ 0` with both a strictly
     positive and a strictly negative multiple.
2. Global criteria over all initial conditions `x₀`:
   - Every orbit of `x' = A x` is quasi-affine if and only if all eigenvalues of `A` are
     integer multiples of one complex number.
   - Every orbit of `x' = A x` is Zariski-closed if and only if all eigenvalues are `0`.
3. Single-relation hypersurface filling for every `n ≥ 1`, `x₀` off all coordinate
   hyperplanes, and nonzero integer relation `a` with `∑ᵢ aᵢ λᵢ = 0`:
   - for `n = 1`, the orbit equals `torusLevel` (and `polyLevel`) iff `|a 0| = 1`;
   - for `n = 2`, the orbit equals `torusLevel` iff `ev ≠ 0 ∧ gcd(a 0, a 1) = 1`, and equals
     `polyLevel` iff moreover `0 < a 0 * a 1` (from `mo-444674-c2`);
   - for `n ≥ 3`, the orbit equals neither set (from `mo-444674-c2`).

Scope note: the source's meta-questions about whether these observations are well known and
in what literature framework they live are not mathematical propositions and are outside the
formal statement. The statement stays in the diagonalizable setting of the source.
-/

namespace OMA.S_mo_444674_c3

open Matrix

/-- The complex-time orbit `{exp (t A) x₀ : t ∈ ℂ}` of `x' = A x` through `x₀`. -/
def orbit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x₀ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  Set.range fun t : ℂ => NormedSpace.exp (t • A) *ᵥ x₀

/-- The Laurent monomial `∏ᵢ (uᵢᵀ x)^{aᵢ}`, where the `uᵢᵀ` are the rows of `W`. -/
noncomputable def mono {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℤ)
    (x : Fin n → ℂ) : ℂ :=
  ∏ i, ((W *ᵥ x) i) ^ (a i)

/-- The level set `∏ᵢ (uᵢᵀ x)^{aᵢ} = ∏ᵢ (uᵢᵀ x₀)^{aᵢ}` taken where every `uᵢᵀ x ≠ 0`,
so that negative exponents make sense. -/
def torusLevel {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℤ)
    (x₀ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {x | (∀ i, (W *ᵥ x) i ≠ 0) ∧ mono W a x = mono W a x₀}

/-- The product of `(uᵢᵀ x)^{aᵢ}` over the indices with `aᵢ > 0`. -/
def posPart {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℤ) (x : Fin n → ℂ) : ℂ :=
  ∏ i, ((W *ᵥ x) i) ^ (a i).toNat

/-- The product of `(uᵢᵀ x)^{-aᵢ}` over the indices with `aᵢ < 0`. -/
def negPart {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℤ) (x : Fin n → ℂ) : ℂ :=
  ∏ i, ((W *ᵥ x) i) ^ (-a i).toNat

/-- The algebraic hypersurface of `ℂⁿ` obtained by clearing denominators:
`posPart x · negPart x₀ = posPart x₀ · negPart x`. -/
def polyLevel {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℤ)
    (x₀ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {x | posPart W a x * negPart W a x₀ = posPart W a x₀ * negPart W a x}

/-- A subset of `ℂⁿ` is an affine algebraic set (Zariski-closed) if it is the common zero
locus of a family of complex polynomials in `n` variables. -/
def IsAlgebraicSet {n : ℕ} (S : Set (Fin n → ℂ)) : Prop :=
  ∃ F : Set (MvPolynomial (Fin n) ℂ), S = {x | ∀ p ∈ F, MvPolynomial.eval x p = 0}

/-- A subset of `ℂⁿ` is a quasi-affine algebraic variety (Zariski locally closed) if it is
the set difference of two affine algebraic sets. -/
def IsQuasiAffine {n : ℕ} (S : Set (Fin n → ℂ)) : Prop :=
  ∃ F G : Set (MvPolynomial (Fin n) ℂ),
    S = {x | ∀ p ∈ F, MvPolynomial.eval x p = 0} \ {x | ∀ q ∈ G, MvPolynomial.eval x q = 0}

/-- The Zariski closure of `S ⊆ ℂⁿ`: the common zero locus of all polynomials vanishing on `S`. -/
def zariskiClosure {n : ℕ} (S : Set (Fin n → ℂ)) : Set (Fin n → ℂ) :=
  {x | ∀ p : MvPolynomial (Fin n) ℂ, (∀ y ∈ S, MvPolynomial.eval y p = 0) → MvPolynomial.eval x p = 0}

/-- The intersection of the coordinate hyperplanes containing `x₀` (preserving nonzero
coordinates) and all torus level sets for integer relations supported on the active
coordinates of `W *ᵥ x₀`. -/
def allTorusLevel {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ev : Fin n → ℂ)
    (x₀ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {x | (∀ i, (W *ᵥ x) i = 0 ↔ (W *ᵥ x₀) i = 0) ∧
    ∀ a : Fin n → ℤ, (∀ i, (W *ᵥ x₀) i = 0 → a i = 0) →
      ∑ i, (a i : ℂ) * ev i = 0 → mono W a x = mono W a x₀}

/-- The intersection of the coordinate hyperplanes containing `x₀` and all cleared-denominator
invariant hypersurfaces `polyLevel W a x₀` for integer relations supported on the active
coordinates of `W *ᵥ x₀`. -/
def allPolyLevel {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ev : Fin n → ℂ)
    (x₀ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {x | (∀ i, (W *ᵥ x₀) i = 0 → (W *ᵥ x) i = 0) ∧
    ∀ a : Fin n → ℤ, (∀ i, (W *ᵥ x₀) i = 0 → a i = 0) →
      ∑ i, (a i : ℂ) * ev i = 0 →
        posPart W a x * negPart W a x₀ = posPart W a x₀ * negPart W a x}

/-- All active eigenvalues (those with `y₀ i ≠ 0`) are integer multiples of one complex number. -/
def ActiveCommensurable {n : ℕ} (ev y₀ : Fin n → ℂ) : Prop :=
  ∃ (ω : ℂ) (k : Fin n → ℤ), ∀ i, y₀ i ≠ 0 → ev i = (k i : ℂ) * ω

/-- Either every active eigenvalue is `0`, or all active eigenvalues are integer multiples of
some nonzero `ω ∈ ℂ` with both a strictly positive and a strictly negative multiple. -/
def ActiveClosedSpec {n : ℕ} (ev y₀ : Fin n → ℂ) : Prop :=
  (∀ i, y₀ i ≠ 0 → ev i = 0) ∨
  ∃ (ω : ℂ) (k : Fin n → ℤ), ω ≠ 0 ∧
    (∀ i, y₀ i ≠ 0 → ev i = (k i : ℂ) * ω) ∧
    (∃ i, y₀ i ≠ 0 ∧ 0 < k i) ∧
    (∃ j, y₀ j ≠ 0 ∧ k j < 0)

theorem main :
    (∀ (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ) (ev : Fin n → ℂ) (x₀ : Fin n → ℂ),
        IsUnit V →
        let A := V * diagonal ev * V⁻¹
        let y₀ := V⁻¹ *ᵥ x₀
        zariskiClosure (orbit A x₀) = allPolyLevel V⁻¹ ev x₀ ∧
        (IsQuasiAffine (orbit A x₀) ↔ ActiveCommensurable ev y₀) ∧
        (orbit A x₀ = allTorusLevel V⁻¹ ev x₀ ↔ ActiveCommensurable ev y₀) ∧
        (IsAlgebraicSet (orbit A x₀) ↔ ActiveClosedSpec ev y₀) ∧
        (orbit A x₀ = allPolyLevel V⁻¹ ev x₀ ↔ ActiveClosedSpec ev y₀)) ∧
    (∀ (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ) (ev : Fin n → ℂ),
        IsUnit V →
        let A := V * diagonal ev * V⁻¹
        ((∀ x₀ : Fin n → ℂ, IsQuasiAffine (orbit A x₀)) ↔
          ∃ (ω : ℂ) (k : Fin n → ℤ), ∀ i, ev i = (k i : ℂ) * ω) ∧
        ((∀ x₀ : Fin n → ℂ, IsAlgebraicSet (orbit A x₀)) ↔ ev = 0)) ∧
    (∀ (V : Matrix (Fin 1) (Fin 1) ℂ) (ev : Fin 1 → ℂ) (a : Fin 1 → ℤ) (x₀ : Fin 1 → ℂ),
        IsUnit V → (∀ i, (V⁻¹ *ᵥ x₀) i ≠ 0) → a ≠ 0 → ∑ i, (a i : ℂ) * ev i = 0 →
        (orbit (V * diagonal ev * V⁻¹) x₀ = torusLevel V⁻¹ a x₀ ↔ (a 0).natAbs = 1) ∧
        (orbit (V * diagonal ev * V⁻¹) x₀ = polyLevel V⁻¹ a x₀ ↔ (a 0).natAbs = 1)) ∧
    (∀ (V : Matrix (Fin 2) (Fin 2) ℂ) (ev : Fin 2 → ℂ) (a : Fin 2 → ℤ) (x₀ : Fin 2 → ℂ),
        IsUnit V → (∀ i, (V⁻¹ *ᵥ x₀) i ≠ 0) → a ≠ 0 → ∑ i, (a i : ℂ) * ev i = 0 →
        (orbit (V * diagonal ev * V⁻¹) x₀ = torusLevel V⁻¹ a x₀ ↔
          ev ≠ 0 ∧ Int.gcd (a 0) (a 1) = 1) ∧
        (orbit (V * diagonal ev * V⁻¹) x₀ = polyLevel V⁻¹ a x₀ ↔
          ev ≠ 0 ∧ Int.gcd (a 0) (a 1) = 1 ∧ 0 < a 0 * a 1)) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ (V : Matrix (Fin n) (Fin n) ℂ) (ev : Fin n → ℂ) (a : Fin n → ℤ)
        (x₀ : Fin n → ℂ), IsUnit V → (∀ i, (V⁻¹ *ᵥ x₀) i ≠ 0) → a ≠ 0 →
        ∑ i, (a i : ℂ) * ev i = 0 →
        orbit (V * diagonal ev * V⁻¹) x₀ ≠ torusLevel V⁻¹ a x₀ ∧
        orbit (V * diagonal ev * V⁻¹) x₀ ≠ polyLevel V⁻¹ a x₀) := by
  sorry

end OMA.S_mo_444674_c3
