-- corrects: arxiv-1809.01262
import Mathlib

/-!
Atomic decomposition of characters and crystals, https://arxiv.org/abs/1809.01262
Credit: @Harry-Jing

The source (C. Lecouvey, C. Lenart) asks when the dominant part of an irreducible character, or its t-analogue
built from the Kostka-Foulkes polynomials `K_{λ,μ}(t)`, expands with NONNEGATIVE coefficients in the layer sums
`w_μ^+` (the atomic decomposition, and the t-atomic decomposition; Definition 2.3), and conjectures this beyond the
cases it proves, up to mild assumptions on the rank.

This edition is a PARTIAL ANSWER: a definite part that the source itself settles, namely Remark 2.5 (3) and Example 2.6
of the paper. The positivity is not true in arbitrary type, contrary to an earlier published claim (W. Schützer, A new
character formula for Lie algebras and Lie groups, J. Lie Theory 22 (2012), Theorem 2.2). In type `D_4`, for
`λ = 2ω₁ + 2ω₂`, the character has the expansion displayed in Example 2.6, and its coefficient at `ω₂` is `-3`, so
neither the atomic decomposition nor the t-atomic decomposition exists; while for the same `λ = 2ω₁ + 2ω₂` in type `D_5`
the atomic decomposition does exist (the paper says so without displaying the coefficients). So some restriction on the
rank or on the weight is really needed in the conjecture. The result is due to Lecouvey and Lenart.

The earlier statement was only the change of basis formula of Proposition 2.2 in a free module and said nothing about
positivity.

NOT covered: the theorem of the paper in type `A`, its theorem for `t = 1` in the stable range of types `B, C, D`, and
the open conjecture (the t-atomic decomposition in the stable range of types `B, C, D` and in other types).

Conventions. A type is given by its Cartan matrix `C`, with Mathlib's convention `C i j = ⟨α_i, α_j^∨⟩`; `D_4` and `D_5`
are Mathlib's `CartanMatrix.D 4` and `CartanMatrix.D 5`. A weight is the vector of its coordinates in the fundamental
weights, so the simple root `α_i` is the row `C i`, the weight `ω₂` of `D_4` is `![0, 1, 0, 0]`, and `ρ`, the sum of
the fundamental weights, is the constant vector `1`.
-/

namespace OMA.S_arxiv_1809_01262_c2

open Matrix Polynomial

/-- The simple reflection `s_i : v ↦ v - ⟨v, α_i^∨⟩ α_i`, as a matrix acting on coordinates in the fundamental
weights. -/
def simpleReflection {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  1 - vecMulVec (C i) (Pi.single i 1)

/-- The Weyl group: all products of simple reflections (these are involutions, so the products form a group). -/
def weylGroup {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) : Submonoid (Matrix (Fin n) (Fin n) ℤ) :=
  Submonoid.closure (Set.range (simpleReflection C))

/-- The dominance order `ν ≤ μ`: the difference `μ - ν` is a sum of simple roots with coefficients in `ℕ`. -/
def RootLE {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (ν μ : Fin n → ℤ) : Prop :=
  ∃ c : Fin n → ℕ, μ = ν + ∑ i, (c i : ℤ) • C i

/-- The positive roots: the images of the simple roots under the Weyl group that are `≥ 0`. -/
def positiveRoots {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) : Set (Fin n → ℤ) :=
  {β | (∃ w ∈ weylGroup C, ∃ i, β = w *ᵥ C i) ∧ RootLE C 0 β}

/-- The t-analogue `P_t(β)` of the Kostant partition function, the coefficient of `e^β` in
`∏_{α > 0} 1 / (1 - t e^α)`: the sum of `t ^ (number of parts)` over all ways to write `β` as a sum of positive
roots. -/
noncomputable def kostantPartition {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (β : Fin n → ℤ) : ℤ[X] :=
  ∑ᶠ m ∈ {m : positiveRoots C →₀ ℕ | (m.sum fun α k => (k : ℤ) • (α : Fin n → ℤ)) = β},
    X ^ (m.sum fun _ k => k)

/-- The Kostka-Foulkes polynomial (Lusztig's t-analogue of a weight multiplicity)
`K_{λ,μ}(t) = ∑_{w ∈ W} (-1)^{ℓ(w)} P_t(w(λ + ρ) - (μ + ρ))`; the sign `(-1)^{ℓ(w)}` is `det w`. -/
noncomputable def kostkaFoulkes {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (lam μ : Fin n → ℤ) : ℤ[X] :=
  ∑ᶠ w ∈ (weylGroup C : Set (Matrix (Fin n) (Fin n) ℤ)),
    w.det • kostantPartition C (w *ᵥ (lam + 1) - (μ + 1))

/-- The multiplicity `K_{λ,μ} = K_{λ,μ}(1)` of the weight `μ` in the irreducible representation of highest weight
`λ` (Weyl character formula). -/
noncomputable def weightMultiplicity {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (lam μ : Fin n → ℤ) : ℤ :=
  (kostkaFoulkes C lam μ).eval 1

/-- The set `P^+(λ)` of the dominant weights `μ ≤ λ`. -/
def dominantBelow {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (lam : Fin n → ℤ) : Set (Fin n → ℤ) :=
  {μ | (∀ i, 0 ≤ μ i) ∧ RootLE C μ lam}

open Classical in
/-- The height `⟨β, ρ^∨⟩` of `β ≥ 0`: the number of simple roots in `β`, counted with multiplicity. -/
noncomputable def height {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (β : Fin n → ℤ) : ℕ :=
  if h : RootLE C 0 β then ∑ i, h.choose i else 0

open Classical in
/-- The coefficient of `e^ν` in the layer sum polynomial `w_μ^+(t) = ∑_{ν ≤ μ} t^{⟨μ - ν, ρ^∨⟩} e^ν`. -/
noncomputable def layerCoeff {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (μ ν : Fin n → ℤ) : ℤ[X] :=
  if RootLE C ν μ then X ^ height C (μ - ν) else 0

/-- The family `A_{λ,μ}` satisfies `χ_λ^+ = ∑_{μ ∈ P^+(λ)} A_{λ,μ} w_μ^+` (compare the coefficients of each `e^ν`). -/
def IsAtomicExpansion {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (lam : Fin n → ℤ) (A : (Fin n → ℤ) → ℤ) : Prop :=
  ∀ ν ∈ dominantBelow C lam,
    weightMultiplicity C lam ν = ∑ᶠ μ ∈ dominantBelow C lam, A μ * (layerCoeff C μ ν).eval 1

/-- The family `A_{λ,μ}(t)` satisfies `χ_λ^+(t) = ∑_{μ ∈ P^+(λ)} A_{λ,μ}(t) w_μ^+(t)`. -/
def IsTAtomicExpansion {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (lam : Fin n → ℤ) (A : (Fin n → ℤ) → ℤ[X]) : Prop :=
  ∀ ν ∈ dominantBelow C lam,
    kostkaFoulkes C lam ν = ∑ᶠ μ ∈ dominantBelow C lam, A μ * layerCoeff C μ ν

/-- The character `χ_λ` admits an atomic decomposition: all the coefficients `A_{λ,μ}` are nonnegative. -/
def HasAtomicDecomposition {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (lam : Fin n → ℤ) : Prop :=
  ∃ A : (Fin n → ℤ) → ℤ, IsAtomicExpansion C lam A ∧ ∀ μ ∈ dominantBelow C lam, 0 ≤ A μ

/-- `χ_λ^+(t)` admits a t-atomic decomposition: all the `A_{λ,μ}(t)` have nonnegative coefficients. -/
def HasTAtomicDecomposition {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (lam : Fin n → ℤ) : Prop :=
  ∃ A : (Fin n → ℤ) → ℤ[X], IsTAtomicExpansion C lam A ∧
    ∀ μ ∈ dominantBelow C lam, ∀ k, 0 ≤ (A μ).coeff k

/-- The coefficients displayed in Example 2.6 of the paper, for `λ = 2ω₁ + 2ω₂` in type `D_4`. -/
def exampleCoeff (μ : Fin 4 → ℤ) : ℤ :=
  if μ = ![2, 2, 0, 0] then 1 else if μ = ![4, 0, 0, 0] then 1 else if μ = ![1, 1, 1, 1] then 1
  else if μ = ![2, 0, 0, 2] then 1 else if μ = ![0, 0, 2, 2] then 1 else if μ = ![2, 0, 2, 0] then 1
  else if μ = ![2, 1, 0, 0] then 2 else if μ = ![0, 2, 0, 0] then 1 else if μ = ![1, 0, 1, 1] then 4
  else if μ = ![0, 0, 0, 2] then 5 else if μ = ![0, 0, 2, 0] then 5 else if μ = ![2, 0, 0, 0] then 11
  else if μ = ![0, 1, 0, 0] then -3 else if μ = ![0, 0, 0, 0] then 17 else 0

/-- Example 2.6: in type `D_4` the character of highest weight `2ω₁ + 2ω₂` has the displayed expansion in layer sums,
the coefficient at `ω₂` is `-3` in every such expansion, so there is no atomic and no t-atomic decomposition; in type
`D_5` the character of highest weight `2ω₁ + 2ω₂` has an atomic decomposition. -/
theorem main :
    IsAtomicExpansion (CartanMatrix.D 4) ![2, 2, 0, 0] exampleCoeff ∧
    (∀ A, IsAtomicExpansion (CartanMatrix.D 4) ![2, 2, 0, 0] A → A ![0, 1, 0, 0] = -3) ∧
    ¬ HasAtomicDecomposition (CartanMatrix.D 4) ![2, 2, 0, 0] ∧
    ¬ HasTAtomicDecomposition (CartanMatrix.D 4) ![2, 2, 0, 0] ∧
    HasAtomicDecomposition (CartanMatrix.D 5) ![2, 2, 0, 0, 0] := by sorry

end OMA.S_arxiv_1809_01262_c2
