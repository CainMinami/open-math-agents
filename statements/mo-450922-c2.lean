-- corrects: mo-450922
import Mathlib

/-!
# Representations of sl(3, ℂ), Kostka numbers, and Catalan-like colored walks

Source: https://mathoverflow.net/questions/450922
(MathOverflow question 450922, score 4, 0 answers, 3 comments.)

Parent issue: The parent statement `statements/mo-450922.lean` (commit `9b8db416eb`,
@vince-gonzalez, 2026-11-30; proof merged via PR #198033, @Interne52105110,
2026-12-06; flagged 2026-12-13) states only the closed form
`catalan n = n.centralBinom / (n + 1)` and omits the `sl(3, ℂ)` representation,
its weight-space multiplicities, the Kostka/SSYT interpretation noted in the
comments by Abdelmalek Abdesselam and Sam Hopkins, the Weyl `S₃` symmetry, the
total dimension `(m₁ + 1)(m₂ + 1)(m₁ + m₂ + 2) / 2`, and the colored up/down
walk decomposition.

What is stated here (in `theorem main`):
Realize the irreducible `sl(3, ℂ)` representation `V(m₁, m₂)` of highest weight
`(m₁, m₂)` in `MvPolynomial (Fin 3 ⊕ Fin 3) ℂ` (variables `x₀, x₁, x₂` for the
standard basis `e₁, e₂, e₃` and `y₀, y₁, y₂` for the dual basis
`f₁ = e₃*, f₂ = -e₂*, f₃ = e₁*`, so `Y₁ x₀ = x₁, Y₂ x₁ = x₂, Y₂ y₀ = y₁, Y₁ y₁ = y₂`
and the invariant pairing is `I = x₀ y₂ - x₁ y₁ + x₂ y₀`) as the bidegree-`(m₁, m₂)`
homogeneous component modulo the invariant submodule `I · Bideg(m₁ - 1, m₂ - 1)`.
With weight coordinates `c = (c₁, c₂, c₃)` (`c₁ + c₂ + c₃ = m₁ + 2 m₂`), the post's
weight `(m₁, m₂) - r₁(2, -1) - r₂(-1, 2)` corresponds to
`(c₁, c₂, c₃) = (m₁ + m₂ - r₁, m₂ + r₁ - r₂, r₂)`.

1. Parent statement verbatim: `∀ n : ℕ, catalan n = n.centralBinom / (n + 1)`.
2. Exact `sl(3, ℂ)` invariance and weight shifts: the four Chevalley derivations
   `derivY1, derivY2, derivX1, derivX2` all annihilate `invPair`, the highest-weight
   vector `hwv m₁ m₂ = x₀^{m₁} y₀^{m₂}` lies in `WeightPoly m₁ m₂ (m₁ + m₂) m₂ 0` and
   is annihilated by `derivX1, derivX2`, and `derivY1, derivY2` map weight spaces
   according to `(c₁, c₂, c₃) ↦ (c₁ - 1, c₂ + 1, c₃)` and `(c₁, c₂ - 1, c₃ + 1)`.
3. Exact weight-space dimension, SSYT/Kostka formula, and Weyl `S₃` symmetry:
   for all `m₁, m₂, c₁, c₂, c₃ : ℕ` with `c₁ + c₂ + c₃ = m₁ + 2 * m₂`,
   `Module.finrank ℂ (Vwt m₁ m₂ c₁ c₂ c₃) = (ssytSet m₁ m₂ c₁ c₂ c₃).card =
   kostkaFormula m₁ m₂ c₁ c₂ c₃`, and `kostkaFormula` is invariant under every
   permutation `σ : Equiv.Perm (Fin 3)` of `(c₁, c₂, c₃)`.
4. Total Weyl dimension formula: summing `Module.finrank ℂ (Vwt m₁ m₂ c₁ c₂ c₃)`
   over all weights with `c₁ + c₂ + c₃ = m₁ + 2 * m₂` equals
   `(m₁ + 1) * (m₂ + 1) * (m₁ + m₂ + 2) / 2`.
5. Exact MO 450922 colored-walk expansion: writing words in application order
   (index `0` applied first, i.e. rightmost in `Y_{i₁} ⋯ Y_{i_N}`), every word
   `w : List Bool` (`true = Y₁`, `false = Y₂`) expands on `hwv m₁ m₂` as the sum
   over all red/blue colorings `A ⊆ Fin w.length` of products of the red walk on
   `x₀^{m₁}` and the blue walk on `y₀^{m₂}`; each red (resp. blue) factor vanishes
   unless every prefix has `#Y₁ ≥ #Y₂` and total `#Y₁ ≤ m₁` (resp. `#Y₂ ≥ #Y₁` and
   total `#Y₂ ≤ m₂`).
6. Exact ballot/Catalan counts and colored-walk upper bound:
   `ballotCount n n = catalan n`, the valid red (resp. blue) walks of type `(r₁, r₂)`
   have exact cardinality `if r₁ ≤ m₁ then ballotCount r₁ r₂ else 0` (resp.
   `if r₂ ≤ m₂ then ballotCount r₂ r₁ else 0`), the valid red/blue colored walks
   have the exact double-sum formula in terms of `choose` and `ballotCount`, and
   `Module.finrank ℂ (Vwt m₁ m₂ (m₁ + m₂ - r₁) (m₂ + r₁ - r₂) r₂) ≤
   (validColoredWalks r₁ r₂ m₁ m₂).card` whenever `r₁ ≤ m₁ + m₂` and `r₂ ≤ m₂ + r₁`.

Not covered: literature survey, generalization to `sl(n, ℂ)` or arbitrary Lie
algebras, and Brownian scaling limits as `m₁, m₂ → ∞`.

Parent statement credit: @vince-gonzalez (commit `9b8db416eb`);
prior proof PR #198033 (@Interne52105110).
Credit: @yhay81
-/

namespace OMA.S_mo_450922_c2

open MvPolynomial

/-- Polynomial variables: `Sum.inl 0,1,2` for `e₁,e₂,e₃` and `Sum.inr 0,1,2` for `f₁,f₂,f₃`. -/
abbrev Var3 := Fin 3 ⊕ Fin 3

/-- The `sl(3, ℂ)`-invariant pairing `I = x₀ y₂ - x₁ y₁ + x₂ y₀`. -/
noncomputable def invPair : MvPolynomial Var3 ℂ :=
  X (Sum.inl 0) * X (Sum.inr 2) - X (Sum.inl 1) * X (Sum.inr 1) +
    X (Sum.inl 2) * X (Sum.inr 0)

/-- The highest-weight vector `x₀^{m₁} y₀^{m₂}` of weight `(m₁, m₂)`. -/
noncomputable def hwv (m₁ m₂ : ℕ) : MvPolynomial Var3 ℂ :=
  X (Sum.inl 0) ^ m₁ * X (Sum.inr 0) ^ m₂

/-- The Chevalley lowering derivation `Y₁ = x₁ ∂_{x₀} + y₂ ∂_{y₁}`. -/
noncomputable def derivY1 : Derivation ℂ (MvPolynomial Var3 ℂ) (MvPolynomial Var3 ℂ) :=
  (X (Sum.inl 1) : MvPolynomial Var3 ℂ) • pderiv (Sum.inl 0) +
  (X (Sum.inr 2) : MvPolynomial Var3 ℂ) • pderiv (Sum.inr 1)

/-- The Chevalley lowering derivation `Y₂ = x₂ ∂_{x₁} + y₁ ∂_{y₀}`. -/
noncomputable def derivY2 : Derivation ℂ (MvPolynomial Var3 ℂ) (MvPolynomial Var3 ℂ) :=
  (X (Sum.inl 2) : MvPolynomial Var3 ℂ) • pderiv (Sum.inl 1) +
  (X (Sum.inr 1) : MvPolynomial Var3 ℂ) • pderiv (Sum.inr 0)

/-- The Chevalley raising derivation `X₁ = x₀ ∂_{x₁} + y₁ ∂_{y₂}`. -/
noncomputable def derivX1 : Derivation ℂ (MvPolynomial Var3 ℂ) (MvPolynomial Var3 ℂ) :=
  (X (Sum.inl 0) : MvPolynomial Var3 ℂ) • pderiv (Sum.inl 1) +
  (X (Sum.inr 1) : MvPolynomial Var3 ℂ) • pderiv (Sum.inr 2)

/-- The Chevalley raising derivation `X₂ = x₁ ∂_{x₂} + y₀ ∂_{y₁}`. -/
noncomputable def derivX2 : Derivation ℂ (MvPolynomial Var3 ℂ) (MvPolynomial Var3 ℂ) :=
  (X (Sum.inl 1) : MvPolynomial Var3 ℂ) • pderiv (Sum.inl 2) +
  (X (Sum.inr 0) : MvPolynomial Var3 ℂ) • pderiv (Sum.inr 1)

/-- Predicate that an exponent vector has bidegree `(m₁, m₂)` and weight `(c₁, c₂, c₃)`. -/
def isWeightExp (m₁ m₂ c₁ c₂ c₃ : ℕ) (d : Var3 →₀ ℕ) : Prop :=
  d (Sum.inl 0) + d (Sum.inl 1) + d (Sum.inl 2) = m₁ ∧
  d (Sum.inr 0) + d (Sum.inr 1) + d (Sum.inr 2) = m₂ ∧
  d (Sum.inl 0) + d (Sum.inr 0) + d (Sum.inr 1) = c₁ ∧
  d (Sum.inl 1) + d (Sum.inr 0) + d (Sum.inr 2) = c₂ ∧
  d (Sum.inl 2) + d (Sum.inr 1) + d (Sum.inr 2) = c₃

/-- The weight-`(c₁, c₂, c₃)` subspace of bidegree-`(m₁, m₂)` polynomials. -/
noncomputable def weightPoly (m₁ m₂ c₁ c₂ c₃ : ℕ) : Submodule ℂ (MvPolynomial Var3 ℂ) where
  carrier := { p | ∀ d ∈ p.support, isWeightExp m₁ m₂ c₁ c₂ c₃ d }
  zero_mem' d hd := by simp at hd
  add_mem' {p q} hp hq d hd := by
    rcases Finset.mem_union.mp (support_add hd) with h | h
    · exact hp d h
    · exact hq d h
  smul_mem' a p hp d hd := hp d (support_smul hd)

/-- The submodule of `weightPoly m₁ m₂ c₁ c₂ c₃` divisible by `invPair`. -/
noncomputable def invSub (m₁ m₂ c₁ c₂ c₃ : ℕ) : Submodule ℂ (weightPoly m₁ m₂ c₁ c₂ c₃) :=
  ((Ideal.span ({invPair} : Set (MvPolynomial Var3 ℂ))).restrictScalars ℂ).comap
    (weightPoly m₁ m₂ c₁ c₂ c₃).subtype

/-- Quotient realization of the weight space `V(m₁, m₂)_{(c₁, c₂, c₃)}`. -/
abbrev Vwt (m₁ m₂ c₁ c₂ c₃ : ℕ) :=
  weightPoly m₁ m₂ c₁ c₂ c₃ ⧸ invSub m₁ m₂ c₁ c₂ c₃

/-- Semistandard Young tableaux of shape `(m₁ + m₂, m₂, 0)` with alphabet `{1, 2, 3}`
and content `(c₁, c₂, c₃)`, encoded by `(a₁, a₂, a₃, b₂, b₃)` where row 1 has `aᵢ` copies
of `i` and row 2 has `b₂` copies of `2` and `b₃` copies of `3`. -/
def ssytSet (m₁ m₂ c₁ c₂ c₃ : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  ((Finset.range (m₁ + m₂ + 1)).product
    ((Finset.range (m₁ + m₂ + 1)).product
      ((Finset.range (m₁ + m₂ + 1)).product
        ((Finset.range (m₂ + 1)).product (Finset.range (m₂ + 1)))))).filter
    fun t =>
      let a₁ := t.1; let a₂ := t.2.1; let a₃ := t.2.2.1
      let b₂ := t.2.2.2.1; let b₃ := t.2.2.2.2
      a₁ + a₂ + a₃ = m₁ + m₂ ∧ b₂ + b₃ = m₂ ∧
      b₂ ≤ a₁ ∧ m₂ ≤ a₁ + a₂ ∧
      a₁ = c₁ ∧ a₂ + b₂ = c₂ ∧ a₃ + b₃ = c₃

/-- Closed-form Kostka number `K_{(m₁ + m₂, m₂, 0), (c₁, c₂, c₃)}`. -/
def kostkaFormula (m₁ m₂ c₁ c₂ c₃ : ℕ) : ℕ :=
  if c₁ + c₂ + c₃ = m₁ + 2 * m₂ then
    ((min ((m₁ + m₂ : ℤ) - c₁) c₂ + 1) -
      max 0 (max ((c₂ : ℤ) - c₁) (max ((c₂ : ℤ) - m₂) ((m₂ : ℤ) - c₁)))).toNat
  else 0

/-- Apply a word of lowering operators `Y₁` (`true`) and `Y₂` (`false`) in application order. -/
noncomputable def applyWord (w : List Bool) (p : MvPolynomial Var3 ℂ) : MvPolynomial Var3 ℂ :=
  w.foldl (fun q b => if b then derivY1 q else derivY2 q) p

/-- Extract the subsequence of `w` selected by `mask`. -/
def subword (w mask : List Bool) : List Bool :=
  (w.zip mask).filterMap fun p => if p.2 then some p.1 else none

/-- Ballot prefix condition for the red walk on `x₀^{m₁}`: every prefix has `#Y₁ ≥ #Y₂`
and total `#Y₁ ≤ m₁`. -/
def isValidRed (m₁ : ℕ) (l : List Bool) : Prop :=
  (∀ k : ℕ, (l.take k).count false ≤ (l.take k).count true) ∧ l.count true ≤ m₁

/-- Ballot prefix condition for the blue walk on `y₀^{m₂}`: every prefix has `#Y₂ ≥ #Y₁`
and total `#Y₂ ≤ m₂`. -/
def isValidBlue (m₂ : ℕ) (l : List Bool) : Prop :=
  (∀ k : ℕ, (l.take k).count true ≤ (l.take k).count false) ∧ l.count false ≤ m₂

/-- The ballot number counting walks with `a` up-steps and `b` down-steps staying `≥ 0`. -/
def ballotCount (a b : ℕ) : ℕ :=
  if b ≤ a then (a + b).choose b - (if 1 ≤ b then (a + b).choose (b - 1) else 0) else 0

/-- Valid red walks of type `(r₁, r₂)` on `Fin (r₁ + r₂) → Bool`. -/
noncomputable def validRedWalks (r₁ r₂ m₁ : ℕ) : Finset (Fin (r₁ + r₂) → Bool) :=
  letI := Classical.decPred (isValidRed m₁)
  Finset.univ.filter fun w => (List.ofFn w).count true = r₁ ∧ isValidRed m₁ (List.ofFn w)

/-- Valid blue walks of type `(r₁, r₂)` on `Fin (r₁ + r₂) → Bool`. -/
noncomputable def validBlueWalks (r₁ r₂ m₂ : ℕ) : Finset (Fin (r₁ + r₂) → Bool) :=
  letI := Classical.decPred (isValidBlue m₂)
  Finset.univ.filter fun w => (List.ofFn w).count true = r₁ ∧ isValidBlue m₂ (List.ofFn w)

/-- Valid red/blue colored walks `(w, mask)` of type `(r₁, r₂)` for `(m₁, m₂)`. -/
noncomputable def validColoredWalks (r₁ r₂ m₁ m₂ : ℕ) :
    Finset ((Fin (r₁ + r₂) → Bool) × (Fin (r₁ + r₂) → Bool)) :=
  letI := Classical.decPred (isValidRed m₁)
  letI := Classical.decPred (isValidBlue m₂)
  Finset.univ.filter fun p =>
    (List.ofFn p.1).count true = r₁ ∧
    isValidRed m₁ (subword (List.ofFn p.1) (List.ofFn p.2)) ∧
    isValidBlue m₂ (subword (List.ofFn p.1) (List.ofFn (fun i => !p.2 i)))

theorem main :
    (∀ n : ℕ, catalan n = n.centralBinom / (n + 1)) ∧
    (derivY1 invPair = 0 ∧ derivY2 invPair = 0 ∧
     derivX1 invPair = 0 ∧ derivX2 invPair = 0 ∧
     (∀ m₁ m₂ : ℕ, hwv m₁ m₂ ∈ weightPoly m₁ m₂ (m₁ + m₂) m₂ 0 ∧
       derivX1 (hwv m₁ m₂) = 0 ∧ derivX2 (hwv m₁ m₂) = 0) ∧
     (∀ m₁ m₂ c₁ c₂ c₃ : ℕ, ∀ p ∈ weightPoly m₁ m₂ c₁ c₂ c₃,
       (1 ≤ c₁ → derivY1 p ∈ weightPoly m₁ m₂ (c₁ - 1) (c₂ + 1) c₃) ∧
       (c₁ = 0 → derivY1 p = 0) ∧
       (1 ≤ c₂ → derivY2 p ∈ weightPoly m₁ m₂ c₁ (c₂ - 1) (c₃ + 1)) ∧
       (c₂ = 0 → derivY2 p = 0))) ∧
    (∀ m₁ m₂ c₁ c₂ c₃ : ℕ, c₁ + c₂ + c₃ = m₁ + 2 * m₂ →
      Module.finrank ℂ (Vwt m₁ m₂ c₁ c₂ c₃) = (ssytSet m₁ m₂ c₁ c₂ c₃).card ∧
      (ssytSet m₁ m₂ c₁ c₂ c₃).card = kostkaFormula m₁ m₂ c₁ c₂ c₃ ∧
      (∀ σ : Equiv.Perm (Fin 3),
        let c : Fin 3 → ℕ := ![c₁, c₂, c₃]
        kostkaFormula m₁ m₂ (c (σ 0)) (c (σ 1)) (c (σ 2)) =
          kostkaFormula m₁ m₂ c₁ c₂ c₃)) ∧
    (∀ m₁ m₂ : ℕ,
      (∑ c₁ ∈ Finset.range (m₁ + 2 * m₂ + 1),
        ∑ c₂ ∈ Finset.range (m₁ + 2 * m₂ + 1 - c₁),
          Module.finrank ℂ (Vwt m₁ m₂ c₁ c₂ (m₁ + 2 * m₂ - c₁ - c₂))) =
        (m₁ + 1) * (m₂ + 1) * (m₁ + m₂ + 2) / 2) ∧
    (∀ m₁ m₂ : ℕ, ∀ w : List Bool,
      applyWord w (hwv m₁ m₂) =
        ∑ mask : Fin w.length → Bool,
          applyWord (subword w (List.ofFn mask)) (X (Sum.inl 0) ^ m₁) *
          applyWord (subword w (List.ofFn (fun i => !mask i))) (X (Sum.inr 0) ^ m₂) ∧
      (∀ l : List Bool, ¬ isValidRed m₁ l → applyWord l (X (Sum.inl 0) ^ m₁) = 0) ∧
      (∀ l : List Bool, ¬ isValidBlue m₂ l → applyWord l (X (Sum.inr 0) ^ m₂) = 0)) ∧
    ((∀ n : ℕ, ballotCount n n = catalan n) ∧
     (∀ r₁ r₂ m₁ : ℕ, (validRedWalks r₁ r₂ m₁).card = if r₁ ≤ m₁ then ballotCount r₁ r₂ else 0) ∧
     (∀ r₁ r₂ m₂ : ℕ, (validBlueWalks r₁ r₂ m₂).card = if r₂ ≤ m₂ then ballotCount r₂ r₁ else 0) ∧
     (∀ r₁ r₂ m₁ m₂ : ℕ,
       (validColoredWalks r₁ r₂ m₁ m₂).card =
         ∑ r₁' ∈ Finset.range (min r₁ m₁ + 1),
           ∑ r₂' ∈ Finset.range (min r₂ r₁' + 1),
             if r₁ - r₁' ≤ r₂ - r₂' ∧ r₂ - r₂' ≤ m₂ then
               (r₁ + r₂).choose (r₁' + r₂') * ballotCount r₁' r₂' *
                 ballotCount (r₂ - r₂') (r₁ - r₁')
             else 0) ∧
     (∀ m₁ m₂ r₁ r₂ : ℕ, r₁ ≤ m₁ + m₂ → r₂ ≤ m₂ + r₁ →
       Module.finrank ℂ (Vwt m₁ m₂ (m₁ + m₂ - r₁) (m₂ + r₁ - r₂) r₂) ≤
         (validColoredWalks r₁ r₂ m₁ m₂).card)) := by
  sorry

end OMA.S_mo_450922_c2
