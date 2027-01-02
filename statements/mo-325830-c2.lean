-- corrects: mo-325830
import Mathlib

/-!
# Gram matrix determinant in dimension 4, E₈ root sums, D₆ symmetry, and Regge symmetry

Source: https://mathoverflow.net/questions/325830
(MathOverflow question 325830, score 11, 0 answers, 2 comments.)

Parent issue: The parent statement `statements/mo-325830.lean` (Credit: @yhay81; disproof
merged via https://lefttosolve.com/r/38755, flagged 2026-12-13) isolates only the typo
`cos α = (e^α + e^{-α}) / 2` in the question body and refutes it at `α = π`, leaving the
actual `4 × 4` Gram determinant, its `E₈` root-sum formula, its Lie-algebraic symmetry,
and Regge invariance unstated.

What is stated here (in `theorem main`):
Represent the `E₈` root system in doubled coordinates `v = 2r ∈ ℤ⁸` (so roots have
`∑ vᵢ² = 8` and the scaled inner product is `dot u v = (∑ uᵢ vᵢ) / 4`, giving `dot r r = 2`),
with the explicit orthogonal frame `e₀, …, e₇ ∈ E₈` pairing opposite edges of the
tetrahedron as `(e₀, e₁) ↔ (α₀, α₃)`, `(e₂, e₃) ↔ (α₁, α₄)`, `(e₄, e₅) ↔ (α₂, α₅)`
(corresponding to 1-based `(α₁, α₄), (α₂, α₅), (α₃, α₆)` in the post), and `e₆, e₇`
corresponding to `e₇, e₈`. Put `u = ((α₀+α₃)/2, (α₀-α₃)/2, (α₁+α₄)/2, (α₁-α₄)/2,
(α₂+α₅)/2, (α₂-α₅)/2)` and `χ(α, r) = exp (I * ∑_{j<6} (dot r (e j)) * α_E j)`.
Note four exact discrepancies/conventions in the printed post:
- `cos α = (e^α + e^{-α}) / 2` is missing the imaginary unit `i`;
- the sign `(-1)^(dot r e₇)` gives the Gram determinant with `+cos αᵢ` off-diagonal
  entries, whereas `-cos αᵢ` has no `(-1)^(dot r e₇)` factor;
- the second sum `+ (1/16) ∑ χ(2r)` matches `(1/64) ∑_{r·e₆≠0, r·e₇≠0} χ(2r)`
  (equivalently `(1/16) ∑_{r·e₆=1, r·e₇=1} χ(2r)` over `12` roots, since the four sign
  choices `(±1, ±1)` give identical `χ(2r)`), not `1/16` over all `48` roots;
- `χ(eⱼ) = exp(2i α_E j)` is used so that the formula yields `G_T(α)` (the post's
  `χ(2eⱼ) = exp(2i αⱼ)` rescales `α ↦ α / 2`).

1. Parent typo disproof verbatim plus the corrected Euler cosine identity.
2. Exact `E₈` root-system counts and decomposition: `|E₈| = 240`, `dot r r = 2`,
   orthogonality of `e₀..e₇`, the `E₇` slice `{r ∈ E₈ : r·e₆ = 0}` has `126` roots
   splitting as `D₆` (`60`), `{±e₇}` (`2`), and two half-spinor sets (`32 + 32`), and
   `{r ∈ E₈ : r·e₆ ≠ 0 ∧ r·e₇ ≠ 0}` has `48` roots (`12` with `r·e₆ = 1 ∧ r·e₇ = 1`).
3. Exact `E₈` root-sum identities for both `G_T(-cos)` and `G_T(+cos)` for all
   `α : Fin 6 → ℝ`, plus an explicit counterexample at `α = 0` refuting the literal
   `1/16` coefficient over all `48` roots (with or without the `(-1)^(r·e₇)` sign).
4. Exact Lie-algebraic `D₆` + half-spinor + `C₆` decomposition yielding the closed-form
   master identity
   `G_T(±cos α) = -(1/4)(∑ cos(2uₐ))² + (1/2)∑ cos²(2uₐ) ± 8(∏ cos uₐ + ∏ sin uₐ) - 2`.
5. Full `W(D₆)` invariance (every permutation of `u₀..u₅` and every even sign flip on `u`,
   and in particular the Weyl reflection across every one of the `60` roots in `D₆` plus
   `±e₇`, i.e., `62` reflections in `E₇`), immediately implying all three Regge
   symmetries of `G_T(-cos)` and `G_T(+cos)` (each Regge involution simply swaps two
   coordinates `u₀ ↔ u₂`, `u₀ ↔ u₄`, or `u₂ ↔ u₄`).
6. The analogous `3 × 3` spherical-triangle (`D₄` half-angle product) Gram determinant
   identity `G₃(α₀, α₁, α₂) = -4 cos((α₀+α₁+α₂)/2) cos((α₀+α₁-α₂)/2) cos((α₀-α₁+α₂)/2)
   cos((-α₀+α₁+α₂)/2)`.

Not covered: an exhaustive survey or classification of analogous Gram-determinant
identities across all other root systems (the post's open-ended second question), and a
representation-theoretic derivation via highest-weight characters of `E₈`.

Parent statement credit: @yhay81.
Credit: @yhay81
-/

namespace OMA.S_mo_325830_c2

/-- Doubled-coordinate integer vectors `v = 2r ∈ ℤ⁸` for the `E₈` root lattice. -/
abbrev Vec8 := Fin 8 → ℤ

/-- Scaled inner product `dot u v = (∑ uᵢ vᵢ) / 4` (so `E₈` roots have `dot r r = 2`). -/
def dot (u v : Vec8) : ℤ := (∑ k : Fin 8, u k * v k) / 4

/-- The `E₈` root predicate in doubled coordinates: either two entries `±2` (rest `0`)
or eight entries `±1` with an even number of `-1`. -/
def IsE8Root (v : Vec8) : Prop :=
  ((∀ k : Fin 8, v k = 2 ∨ v k = -2 ∨ v k = 0) ∧ (∑ k : Fin 8, v k ^ 2) = 8) ∨
  ((∀ k : Fin 8, v k = 1 ∨ v k = -1) ∧ Even (Finset.univ.filter fun k : Fin 8 => v k = -1).card)

/-- The `112` integer roots of `E₈` (in doubled coordinates). -/
def intRoots : Finset Vec8 :=
  (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2).biUnion fun p =>
    ({-2, 2} : Finset ℤ).biUnion fun s₁ =>
      ({-2, 2} : Finset ℤ).biUnion fun s₂ =>
        {fun k => if k = p.1 then s₁ else if k = p.2 then s₂ else 0}

/-- The `128` half-integer roots of `E₈` (in doubled coordinates). -/
def halfRoots : Finset Vec8 :=
  ((Finset.univ : Finset (Fin 8 → Bool)).filter fun b =>
    Even (Finset.univ.filter fun k : Fin 8 => b k = true).card).image
    (fun b k => if b k then -1 else 1)

/-- All `240` roots of `E₈` (in doubled coordinates). -/
def E8 : Finset Vec8 := intRoots ∪ halfRoots

/-- The orthogonal frame `e₀, …, e₇ ∈ E₈` pairing opposite edges of the tetrahedron:
`(e₀, e₁) ↔ (α₀, α₃)`, `(e₂, e₃) ↔ (α₁, α₄)`, `(e₄, e₅) ↔ (α₂, α₅)`, and `e₆, e₇`. -/
def frame (j : Fin 8) : Vec8 :=
  fun k =>
    if k.1 = 2 * (j.1 / 2) then 2
    else if k.1 = 2 * (j.1 / 2) + 1 then (if j.1 % 2 = 0 then 2 else -2)
    else 0

/-- Angle coordinates attached to `frame 0..5`: `[α₀, α₃, α₁, α₄, α₂, α₅]`. -/
def alphaFrame (α : Fin 6 → ℝ) (j : Fin 6) : ℝ :=
  match j with
  | ⟨0, _⟩ => α 0
  | ⟨1, _⟩ => α 3
  | ⟨2, _⟩ => α 1
  | ⟨3, _⟩ => α 4
  | ⟨4, _⟩ => α 2
  | ⟨5, _⟩ => α 5

/-- The `D₆` Cartan coordinates
`u = ((α₀+α₃)/2, (α₀-α₃)/2, (α₁+α₄)/2, (α₁-α₄)/2, (α₂+α₅)/2, (α₂-α₅)/2)`. -/
noncomputable def uCoord (α : Fin 6 → ℝ) (k : Fin 6) : ℝ :=
  match k with
  | ⟨0, _⟩ => (α 0 + α 3) / 2
  | ⟨1, _⟩ => (α 0 - α 3) / 2
  | ⟨2, _⟩ => (α 1 + α 4) / 2
  | ⟨3, _⟩ => (α 1 - α 4) / 2
  | ⟨4, _⟩ => (α 2 + α 5) / 2
  | ⟨5, _⟩ => (α 2 - α 5) / 2

/-- Multiplicative character `χ(α, r) = exp (I * ∑_{j<6} (dot r (frame j)) * alphaFrame α j)`. -/
noncomputable def chi (α : Fin 6 → ℝ) (r : Vec8) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin 6, ((dot r (frame j.castSucc.castSucc) : ℤ) : ℂ) *
    (alphaFrame α j : ℂ))

/-- The `4 × 4` Gram matrix with `1` on the diagonal and `s * cos αᵢ` off-diagonal,
matching MO 325830's indexing (`s = -1` for the post's `-cos`, `s = 1` for `+cos`). -/
noncomputable def gramMat (s : ℝ) (α : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, s * Real.cos (α 0), s * Real.cos (α 1), s * Real.cos (α 2)],
    ![s * Real.cos (α 0), 1, s * Real.cos (α 5), s * Real.cos (α 4)],
    ![s * Real.cos (α 1), s * Real.cos (α 5), 1, s * Real.cos (α 3)],
    ![s * Real.cos (α 2), s * Real.cos (α 4), s * Real.cos (α 3), 1]]

/-- Weyl reflection `s_w(v) = v - (dot w v) • w` across an `E₈` root `w` (`dot w w = 2`). -/
def weylRefl (w v : Vec8) : Vec8 :=
  fun k => v k - dot w v * w k

/-- The `3 × 3` Gram matrix for a spherical triangle. -/
noncomputable def gramMat3 (α : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, -Real.cos (α 0), -Real.cos (α 1)],
    ![-Real.cos (α 0), 1, -Real.cos (α 2)],
    ![-Real.cos (α 1), -Real.cos (α 2), 1]]

theorem main :
    ((¬ ∀ α : ℝ, Real.cos α = (Real.exp α + Real.exp (-α)) / 2) ∧
     (∀ α : ℝ, (Real.cos α : ℂ) =
       (Complex.exp (Complex.I * α) + Complex.exp (-Complex.I * α)) / 2)) ∧
    ((∀ v : Vec8, v ∈ E8 ↔ IsE8Root v) ∧
     E8.card = 240 ∧
     (∀ r ∈ E8, (∑ k : Fin 8, r k ^ 2) = 8 ∧ dot r r = 2) ∧
     (∀ j : Fin 8, frame j ∈ E8) ∧
     (∀ i j : Fin 8, dot (frame i) (frame j) = if i = j then 2 else 0) ∧
     (E8.filter fun r => dot r (frame 6) = 0).card = 126 ∧
     (E8.filter fun r => dot r (frame 6) = 0 ∧ dot r (frame 7) = 0).card = 60 ∧
     (E8.filter fun r => dot r (frame 6) = 0 ∧ (dot r (frame 7) = 2 ∨ dot r (frame 7) = -2)).card = 2 ∧
     (E8.filter fun r => dot r (frame 6) = 0 ∧ dot r (frame 7) = 1).card = 32 ∧
     (E8.filter fun r => dot r (frame 6) = 0 ∧ dot r (frame 7) = -1).card = 32 ∧
     (E8.filter fun r => dot r (frame 6) ≠ 0 ∧ dot r (frame 7) ≠ 0).card = 48 ∧
     (E8.filter fun r => dot r (frame 6) = 1 ∧ dot r (frame 7) = 1).card = 12) ∧
    ((∀ α : Fin 6 → ℝ,
        ((gramMat (-1) α).det : ℂ) =
          -(1 / 8 : ℂ) * (∑ r ∈ E8.filter (fun r => dot r (frame 6) = 0), chi α r) +
          (1 / 16 : ℂ) * (∑ r ∈ E8.filter (fun r => dot r (frame 6) = 1 ∧ dot r (frame 7) = 1),
            chi α (2 • r)) - 1) ∧
     (∀ α : Fin 6 → ℝ,
        ((gramMat (-1) α).det : ℂ) =
          -(1 / 8 : ℂ) * (∑ r ∈ E8.filter (fun r => dot r (frame 6) = 0), chi α r) +
          (1 / 64 : ℂ) * (∑ r ∈ E8.filter (fun r => dot r (frame 6) ≠ 0 ∧ dot r (frame 7) ≠ 0),
            chi α (2 • r)) - 1) ∧
     (∀ α : Fin 6 → ℝ,
        ((gramMat 1 α).det : ℂ) =
          -(1 / 8 : ℂ) * (∑ r ∈ E8.filter (fun r => dot r (frame 6) = 0),
            (-1 : ℂ) ^ (dot r (frame 7)) * chi α r) +
          (1 / 64 : ℂ) * (∑ r ∈ E8.filter (fun r => dot r (frame 6) ≠ 0 ∧ dot r (frame 7) ≠ 0),
            chi α (2 • r)) - 1) ∧
     (let α0 : Fin 6 → ℝ := fun _ => 0
      ((gramMat (-1) α0).det : ℂ) ≠
        -(1 / 8 : ℂ) * (∑ r ∈ E8.filter (fun r => dot r (frame 6) = 0), chi α0 r) +
        (1 / 16 : ℂ) * (∑ r ∈ E8.filter (fun r => dot r (frame 6) ≠ 0 ∧ dot r (frame 7) ≠ 0),
          chi α0 (2 • r)) - 1 ∧
      ((gramMat 1 α0).det : ℂ) ≠
        -(1 / 8 : ℂ) * (∑ r ∈ E8.filter (fun r => dot r (frame 6) = 0),
          (-1 : ℂ) ^ (dot r (frame 7)) * chi α0 r) +
        (1 / 16 : ℂ) * (∑ r ∈ E8.filter (fun r => dot r (frame 6) ≠ 0 ∧ dot r (frame 7) ≠ 0),
          chi α0 (2 • r)) - 1)) ∧
    (∀ α : Fin 6 → ℝ,
      let u := uCoord α
      (∑ r ∈ E8.filter (fun r => dot r (frame 6) = 0 ∧ dot r (frame 7) = 0), chi α r) =
        ((4 * ∑ p ∈ Finset.univ.filter (fun p : Fin 6 × Fin 6 => p.1 < p.2),
            Real.cos (2 * u p.1) * Real.cos (2 * u p.2) : ℝ) : ℂ) ∧
      (∑ r ∈ E8.filter (fun r => dot r (frame 6) = 0 ∧ (dot r (frame 7) = 1 ∨ dot r (frame 7) = -1)),
          chi α r) =
        ((64 * (∏ k : Fin 6, Real.cos (u k) + ∏ k : Fin 6, Real.sin (u k)) : ℝ) : ℂ) ∧
      (∑ r ∈ E8.filter (fun r => dot r (frame 6) = 1 ∧ dot r (frame 7) = 1), chi α (2 • r)) =
        ((2 * ∑ k : Fin 6, Real.cos (4 * u k) : ℝ) : ℂ) ∧
      (gramMat (-1) α).det =
        -(1 / 4 : ℝ) * (∑ k : Fin 6, Real.cos (2 * u k)) ^ 2 +
        (1 / 2 : ℝ) * (∑ k : Fin 6, Real.cos (2 * u k) ^ 2) -
        8 * (∏ k : Fin 6, Real.cos (u k) + ∏ k : Fin 6, Real.sin (u k)) - 2 ∧
      (gramMat 1 α).det =
        -(1 / 4 : ℝ) * (∑ k : Fin 6, Real.cos (2 * u k)) ^ 2 +
        (1 / 2 : ℝ) * (∑ k : Fin 6, Real.cos (2 * u k) ^ 2) +
        8 * (∏ k : Fin 6, Real.cos (u k) + ∏ k : Fin 6, Real.sin (u k)) - 2) ∧
    (let master (s : ℝ) (u : Fin 6 → ℝ) : ℝ :=
       -(1 / 4 : ℝ) * (∑ k : Fin 6, Real.cos (2 * u k)) ^ 2 +
       (1 / 2 : ℝ) * (∑ k : Fin 6, Real.cos (2 * u k) ^ 2) +
       s * 8 * (∏ k : Fin 6, Real.cos (u k) + ∏ k : Fin 6, Real.sin (u k)) - 2
     (∀ s : ℝ, ∀ σ : Equiv.Perm (Fin 6), ∀ u : Fin 6 → ℝ,
       master s (u ∘ σ) = master s u) ∧
     (∀ s : ℝ, ∀ ε : Fin 6 → Bool,
       Even (Finset.univ.filter fun k : Fin 6 => ε k = true).card →
       ∀ u : Fin 6 → ℝ,
       master s (fun k => if ε k then -u k else u k) = master s u) ∧
     (∀ w ∈ E8.filter (fun w => dot w (frame 6) = 0 ∧
         (dot w (frame 7) = 0 ∨ dot w (frame 7) = 2 ∨ dot w (frame 7) = -2)),
       (∀ r ∈ E8, weylRefl w r ∈ E8) ∧
       (∀ α : Fin 6 → ℝ, ∀ s : ℝ,
         master s (fun k : Fin 6 =>
           ∑ j : Fin 6, ((dot (weylRefl w (fun m => if m.1 = k.1 then 2 else 0))
             (fun m => if m.1 = j.1 then 2 else 0) : ℤ) : ℝ) * uCoord α j) =
         master s (uCoord α))) ∧
     (∀ α : Fin 6 → ℝ, ∀ s : ℝ, (s = -1 ∨ s = 1) →
       let s12 := (α 0 + α 1 + α 3 + α 4) / 2
       let s13 := (α 0 + α 2 + α 3 + α 5) / 2
       let s23 := (α 1 + α 2 + α 4 + α 5) / 2
       (gramMat s ![s12 - α 3, s12 - α 4, α 2, s12 - α 0, s12 - α 1, α 5]).det = (gramMat s α).det ∧
       (gramMat s ![s13 - α 3, α 1, s13 - α 5, s13 - α 0, α 4, s13 - α 2]).det = (gramMat s α).det ∧
       (gramMat s ![α 0, s23 - α 4, s23 - α 5, α 3, s23 - α 1, s23 - α 2]).det = (gramMat s α).det)) ∧
    (∀ α : Fin 3 → ℝ,
      (gramMat3 α).det =
        -4 * Real.cos ((α 0 + α 1 + α 2) / 2) *
          Real.cos ((α 0 + α 1 - α 2) / 2) *
          Real.cos ((α 0 - α 1 + α 2) / 2) *
          Real.cos ((-α 0 + α 1 + α 2) / 2)) := by
  sorry

end OMA.S_mo_325830_c2
