-- corrects: mo-322561-c2
import Mathlib

/-!
Explicit Enriques involutions on the Fermat quartic surface
Source: https://mathoverflow.net/questions/322561

The source asks for an explicit formula for an Enriques (fixed-point-free)
involution of the complex Fermat quartic surface
`X = { (x : y : z : w) ∈ ℙ³(ℂ) | x⁴ + y⁴ + z⁴ + w⁴ = 0 }`,
together with a proof that it is a fixed-point-free involution.

What was missing in `mo-322561-c2`: the earlier statement only exhibited a
projective linear automorphism of order 4 with no fixed points on `X`, not
an involution of order 2. Because every projective linear involution of
`ℙ³(ℂ)` has fixed points on `X`, an Enriques involution must be non-linear.

Here we construct an explicit biregular Enriques involution `τ : X → X` as
the Horikawa-type composition `τ = M ∘ ι` associated to the two disjoint lines
`L₁ = { x = e₈ y, z = e₈ w }` and `L₂ = { x = i e₈ y, z = i e₈ w }` on `X`
(where `e₈ = (1 + i) / √2` satisfies `e₈² = i` and `e₈⁴ = -1`), where `ι` is
the deck involution of the degree-2 morphism `X → ℙ¹ × ℙ¹` defined by the
pencils of planes through `L₁` and `L₂`, and `M(x : y : z : w) = (z : w : x : y)`
is a symplectic linear involution preserving `L₁` and `L₂`.

In the homogeneous coordinates `(x, y, z, w)` of `ℙ³(ℂ)`, `τ` is given by an
explicit compatible base-point-free atlas of four 4-tuples of homogeneous
polynomials `chart 0, chart 1, chart 2, chart 3` of degrees `3, 5, 5, 5`:
1. Every coordinate `chart k i` is homogeneous of degree `chartDeg k`.
2. At every point `v ∈ X \ {0}`, at least one chart `evalChart k v` is nonzero.
3. On every overlap on `X`, nonzero charts agree up to a nonzero scalar, so
   the atlas defines a regular algebraic morphism `τ : X → ℙ³(ℂ)`.
4. Every chart maps `X` into `X`.
5. For every `v ∈ X \ {0}` and any compatible charts, `τ(τ([v])) = [v]`, so
   `τ` is a biregular involution (order-2 algebraic automorphism) of `X`.
6. For every `v ∈ X \ {0}` and every nonzero chart `evalChart k v`,
   `evalChart k v` is not a scalar multiple of `v`, so `τ` has no fixed
   points on `X`.
-/

namespace OMA.S_mo_322561_c3

open MvPolynomial

/-- Explicit primitive 8th root of unity `e₈ = (1 + i) / √2` (`e₈² = i`, `e₈⁴ = -1`). -/
noncomputable def e8 : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)

/-- Linear change of coordinates from `(x, y, z, w)` to `(u₀, u₁, v₀, v₁)`
putting `L₁ = {u₀ = u₁ = 0}` and `L₂ = {v₀ = v₁ = 0}`. -/
noncomputable def Tmat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, -e8, 0, 0;
     0, 0, 1, -e8;
     1, -(Complex.I * e8), 0, 0;
     0, 0, 1, -(Complex.I * e8)]

/-- Inverse linear change of coordinates from `(u₀, u₁, v₀, v₁)` back to `(x, y, z, w)`. -/
noncomputable def TinvMat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(1 - Complex.I) / 2, 0, (1 + Complex.I) / 2, 0;
     ((Complex.I - 1) / 2) * e8, 0, ((1 - Complex.I) / 2) * e8, 0;
     0, (1 - Complex.I) / 2, 0, (1 + Complex.I) / 2;
     0, ((Complex.I - 1) / 2) * e8, 0, ((1 - Complex.I) / 2) * e8]

/-- Linear forms `u₀, u₁, v₀, v₁` in the homogeneous coordinates `X 0, X 1, X 2, X 3`. -/
noncomputable def linU (j : Fin 4) : MvPolynomial (Fin 4) ℂ :=
  ∑ l : Fin 4, C (Tmat j l) * X l

/-- Auxiliary homogeneous polynomials in `(u₀, u₁, v₀, v₁)` defining the four charts. -/
noncomputable def polyA : MvPolynomial (Fin 4) ℂ :=
  C (1 + Complex.I) * (X 0 ^ 3 * X 2 + X 1 ^ 3 * X 3)

noncomputable def polyC : MvPolynomial (Fin 4) ℂ :=
  C (1 - Complex.I) * (X 0 * X 2 ^ 3 + X 1 * X 3 ^ 3)

noncomputable def polyCtilde : MvPolynomial (Fin 4) ℂ :=
  C 3 * X 2 * X 3 - C (1 + Complex.I) * (X 0 * X 3 + X 1 * X 2)

noncomputable def polyAtilde : MvPolynomial (Fin 4) ℂ :=
  C (1 + Complex.I) * (X 0 * X 3 + X 1 * X 2) - C (3 * Complex.I) * X 0 * X 1

noncomputable def polyR1 : MvPolynomial (Fin 4) ℂ :=
  C 4 * (X 2 ^ 4 - X 3 ^ 4)
  - C (9 + 9 * Complex.I) * (X 0 * X 2 ^ 3 - X 1 * X 3 ^ 3)
  + C (9 * Complex.I) * (X 0 ^ 2 * X 2 ^ 2 - X 1 ^ 2 * X 3 ^ 2)

noncomputable def polyQL1_0 : MvPolynomial (Fin 4) ℂ :=
  C (3 + 3 * Complex.I) * X 0 ^ 2 * X 2 ^ 3
  - C (3 + 3 * Complex.I) * X 0 * X 1 * X 3 ^ 3
  - C 4 * X 0 * X 2 ^ 4
  + C 4 * X 0 * X 3 ^ 4
  - C (6 + 6 * Complex.I) * X 1 ^ 2 * X 2 * X 3 ^ 2
  + C 18 * X 1 * X 2 * X 3 ^ 3
  - C (6 - 6 * Complex.I) * X 2 * X 3 ^ 4

noncomputable def polyQL1_1 : MvPolynomial (Fin 4) ℂ :=
  C (6 + 6 * Complex.I) * X 0 ^ 2 * X 2 ^ 2 * X 3
  + C (3 + 3 * Complex.I) * X 0 * X 1 * X 2 ^ 3
  - C 18 * X 0 * X 2 ^ 3 * X 3
  - C (3 + 3 * Complex.I) * X 1 ^ 2 * X 3 ^ 3
  - C 4 * X 1 * X 2 ^ 4
  + C 4 * X 1 * X 3 ^ 4
  + C (6 - 6 * Complex.I) * X 2 ^ 4 * X 3

noncomputable def polyR2 : MvPolynomial (Fin 4) ℂ :=
  C 4 * (X 0 ^ 4 - X 1 ^ 4)
  - C (9 - 9 * Complex.I) * (X 0 ^ 3 * X 2 - X 1 ^ 3 * X 3)
  - C (9 * Complex.I) * (X 0 ^ 2 * X 2 ^ 2 - X 1 ^ 2 * X 3 ^ 2)

noncomputable def polyQL2_2 : MvPolynomial (Fin 4) ℂ :=
  -C 4 * X 0 ^ 4 * X 2
  + C (3 - 3 * Complex.I) * X 0 ^ 3 * X 2 ^ 2
  - C (6 + 6 * Complex.I) * X 0 * X 1 ^ 4
  + C 18 * X 0 * X 1 ^ 3 * X 3
  - C (6 - 6 * Complex.I) * X 0 * X 1 ^ 2 * X 3 ^ 2
  + C 4 * X 1 ^ 4 * X 2
  - C (3 - 3 * Complex.I) * X 1 ^ 3 * X 2 * X 3

noncomputable def polyQL2_3 : MvPolynomial (Fin 4) ℂ :=
  C (6 + 6 * Complex.I) * X 0 ^ 4 * X 1
  - C 4 * X 0 ^ 4 * X 3
  - C 18 * X 0 ^ 3 * X 1 * X 2
  + C (3 - 3 * Complex.I) * X 0 ^ 3 * X 2 * X 3
  + C (6 - 6 * Complex.I) * X 0 ^ 2 * X 1 * X 2 ^ 2
  + C 4 * X 1 ^ 4 * X 3
  - C (3 - 3 * Complex.I) * X 1 ^ 3 * X 3 ^ 2

/-- The four explicit homogeneous polynomial charts of `τ = M ∘ ι` in `(u₀, u₁, v₀, v₁)`. -/
noncomputable def chartUV : Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℂ
  | 0 => ![polyCtilde * X 1, polyCtilde * X 0, polyAtilde * X 3, polyAtilde * X 2]
  | 1 => ![polyC * X 1, polyC * X 0, polyA * X 3, polyA * X 2]
  | 2 => ![polyQL1_1, polyQL1_0, X 3 * polyR1, X 2 * polyR1]
  | 3 => ![X 1 * polyR2, X 0 * polyR2, polyQL2_3, polyQL2_2]

/-- Degrees of the four homogeneous polynomial charts. -/
def chartDeg : Fin 4 → ℕ := ![3, 5, 5, 5]

/-- The four explicit homogeneous polynomial charts of `τ` in the original
homogeneous coordinates `(x, y, z, w)` of `ℙ³(ℂ)`. -/
noncomputable def chart (k i : Fin 4) : MvPolynomial (Fin 4) ℂ :=
  ∑ j : Fin 4, C (TinvMat i j) * aeval linU (chartUV k j)

/-- Evaluation of the `k`-th chart on homogeneous coordinates `v : Fin 4 → ℂ`. -/
noncomputable def evalChart (k : Fin 4) (v : Fin 4 → ℂ) : Fin 4 → ℂ :=
  fun i => eval v (chart k i)

theorem main :
    (∀ k i, (chart k i).IsHomogeneous (chartDeg k)) ∧
    (∀ v : Fin 4 → ℂ, v ≠ 0 → ∑ i, v i ^ 4 = 0 → ∃ k, evalChart k v ≠ 0) ∧
    (∀ v : Fin 4 → ℂ, ∑ i, v i ^ 4 = 0 → ∀ j k, evalChart j v ≠ 0 → evalChart k v ≠ 0 →
      ∃ c : ℂ, c ≠ 0 ∧ evalChart j v = c • evalChart k v) ∧
    (∀ k, ∀ v : Fin 4 → ℂ, ∑ i, v i ^ 4 = 0 → ∑ i, (evalChart k v i) ^ 4 = 0) ∧
    (∀ v : Fin 4 → ℂ, v ≠ 0 → ∑ i, v i ^ 4 = 0 → ∀ j k,
      evalChart j v ≠ 0 → evalChart k (evalChart j v) ≠ 0 →
      ∃ c : ℂ, c ≠ 0 ∧ evalChart k (evalChart j v) = c • v) ∧
    (∀ v : Fin 4 → ℂ, v ≠ 0 → ∑ i, v i ^ 4 = 0 → ∀ k, evalChart k v ≠ 0 →
      ∀ μ : ℂ, evalChart k v ≠ μ • v) := by sorry

end OMA.S_mo_322561_c3
