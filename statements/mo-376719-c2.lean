-- corrects: mo-376719
import Mathlib

/-!
# Tri-grading and twisted tricomplex structure on the de Rham / Chevalley-Eilenberg complex

For a connected Lie group `G` with Lie algebra `𝔤`, the complexified de Rham complex
`(Ω•(G; ℂ), d)` is canonically identified via left-invariant vector fields with the
Chevalley-Eilenberg complex `(Alt•(𝔤, A), d)` with coefficients in the `𝔤`-module
`A = C∞(G, ℂ)` (and the left-invariant de Rham complex corresponds to `A = ℂ`).

Given a triangular (root-space) decomposition `𝔤 = 𝔤₋ ⊕ 𝔤₀ ⊕ 𝔤₊` where `𝔤₋, 𝔤₀, 𝔤₊` are
Lie subalgebras and `[𝔤₀, 𝔤±] ⊆ 𝔤±`, the exterior forms `Ωⁿ = Altⁿ(𝔤, A)` inherit an
`ℕ³`-grading `Ωⁿ = ⨁_{p+q+r=n} Ω^{p,q,r}` via orthogonal projections `triProjFun`.

This theorem resolves the general question of MathOverflow 376719:
1. The exterior / Chevalley-Eilenberg differential `ceDiffFun` preserves alternating
   multilinear forms and satisfies `d² = 0`, and the tri-degree projections `triProjFun`
   form a complete system of mutually orthogonal idempotents on `Altⁿ(𝔤, A)`.
2. For every form `ω ∈ Ω^{p,q,r}`, `dω` splits into exactly four homogeneous components:
   `dω = d₋ω + d₀ω + d₊ω + δω` of tri-degrees `(p+1,q,r)`, `(p,q+1,r)`, `(p,q,r+1)`,
   and `(p+1,q-1,r+1)` (zero when `q = 0`); all other tri-degree components vanish.
3. The identity `d² = 0` yields the exact twisted-tricomplex relations:
   `d₋² = d₀² = d₊² = δ² = 0`, pairwise anticommutation of `(d₋, d₀)`, `(d₀, d₊)`,
   `(d₋, δ)`, `(d₊, δ)`, and the mixed obstruction equation
   `d₋ d₊ + d₊ d₋ + d₀ δ + δ d₀ = 0`.
4. Over a nontrivial coefficient module `A`, the differential forms a strict tricomplex
   (`δ = 0` in all tri-degrees) if and only if `π₀([𝔤₋, 𝔤₊]) = 0`.
5. Whenever `𝔤` admits an invariant bilinear form `B` orthogonal between `𝔤₀` and `𝔤±`
   and a nonzero root (as for every non-abelian complex semisimple or compact Lie group),
   `π₀([𝔤₋, 𝔤₊]) ≠ 0`, so the root decomposition never yields a strict tricomplex.
-/

namespace OMA.S_mo_376719_c2

/-- A triangular decomposition `𝔤 = 𝔤₋ ⊕ 𝔤₀ ⊕ 𝔤₊` of a Lie algebra `𝔤` over `k`,
encoded by three complementary `k`-linear projections `proj 0 = π₋`, `proj 1 = π₀`,
`proj 2 = π₊` such that `𝔤₋, 𝔤₀, 𝔤₊` are Lie subalgebras and `[𝔤₀, 𝔤±] ⊆ 𝔤±`. -/
structure TriangularDecomposition (k 𝔤 : Type) [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤] where
  proj : Fin 3 → (𝔤 →ₗ[k] 𝔤)
  sum_proj : ∀ x : 𝔤, proj 0 x + proj 1 x + proj 2 x = x
  proj_idem : ∀ c : Fin 3, ∀ x : 𝔤, proj c (proj c x) = proj c x
  proj_orth : ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ → ∀ x : 𝔤, proj c₁ (proj c₂ x) = 0
  bracket_neg_neg : ∀ x y : 𝔤, proj 0 ⁅proj 0 x, proj 0 y⁆ = ⁅proj 0 x, proj 0 y⁆
  bracket_zero_zero : ∀ x y : 𝔤, proj 1 ⁅proj 1 x, proj 1 y⁆ = ⁅proj 1 x, proj 1 y⁆
  bracket_pos_pos : ∀ x y : 𝔤, proj 2 ⁅proj 2 x, proj 2 y⁆ = ⁅proj 2 x, proj 2 y⁆
  bracket_zero_neg : ∀ x y : 𝔤, proj 0 ⁅proj 1 x, proj 0 y⁆ = ⁅proj 1 x, proj 0 y⁆
  bracket_zero_pos : ∀ x y : 𝔤, proj 2 ⁅proj 1 x, proj 2 y⁆ = ⁅proj 1 x, proj 2 y⁆

/-- Projection of an `n`-form onto tri-degree `(p, q, r)` induced by a triangular
decomposition `T`. -/
def triProjFun {k 𝔤 A : Type} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤]
    [AddCommGroup A] [Module k A]
    (T : TriangularDecomposition k 𝔤) (p q r : ℕ) {n : ℕ}
    (ω : (Fin n → 𝔤) → A) (v : Fin n → 𝔤) : A :=
  ∑ s : Fin n → Fin 3,
    if (Finset.univ.filter (fun i => s i = 0)).card = p ∧
       (Finset.univ.filter (fun i => s i = 1)).card = q ∧
       (Finset.univ.filter (fun i => s i = 2)).card = r
    then ω (fun i => T.proj (s i) (v i))
    else 0

/-- The Koszul / Chevalley-Eilenberg (exterior) differential on `A`-valued `n`-forms
on a Lie algebra `𝔤` acting on `A`. For `A = C∞(G, ℂ)` with left-invariant vector fields,
this is the de Rham exterior derivative `d : Ωⁿ(G; ℂ) → Ωⁿ⁺¹(G; ℂ)`. -/
def ceDiffFun {𝔤 A : Type} [LieRing 𝔤] [AddCommGroup A] [LieRingModule 𝔤 A] :
    ∀ {n : ℕ}, ((Fin n → 𝔤) → A) → ((Fin (n + 1) → 𝔤) → A)
  | 0, ω, v => ⁅v 0, ω Fin.elim0⁆
  | m + 1, ω, v =>
    (∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ)) • ⁅v i, ω (i.removeNth v)⁆) +
    (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
      if h : i < j then
        ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) •
          ω (Fin.cons ⁅v i, v j⁆
            ((⟨i.val, lt_of_lt_of_le h (Nat.le_of_lt_succ j.isLt)⟩ : Fin (m + 1)).removeNth
              (j.removeNth v)))
      else 0)

/-- The `(1, 0, 0)`-component of `d` on forms of tri-degree `(p, q, r)`. -/
def dMinus {k 𝔤 A : Type} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤]
    [AddCommGroup A] [Module k A] [LieRingModule 𝔤 A]
    (T : TriangularDecomposition k 𝔤) (p q r : ℕ) {n : ℕ}
    (ω : (Fin n → 𝔤) → A) : (Fin (n + 1) → 𝔤) → A :=
  triProjFun T (p + 1) q r (ceDiffFun ω)

/-- The `(0, 1, 0)`-component of `d` on forms of tri-degree `(p, q, r)`. -/
def dZero {k 𝔤 A : Type} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤]
    [AddCommGroup A] [Module k A] [LieRingModule 𝔤 A]
    (T : TriangularDecomposition k 𝔤) (p q r : ℕ) {n : ℕ}
    (ω : (Fin n → 𝔤) → A) : (Fin (n + 1) → 𝔤) → A :=
  triProjFun T p (q + 1) r (ceDiffFun ω)

/-- The `(0, 0, 1)`-component of `d` on forms of tri-degree `(p, q, r)`. -/
def dPlus {k 𝔤 A : Type} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤]
    [AddCommGroup A] [Module k A] [LieRingModule 𝔤 A]
    (T : TriangularDecomposition k 𝔤) (p q r : ℕ) {n : ℕ}
    (ω : (Fin n → 𝔤) → A) : (Fin (n + 1) → 𝔤) → A :=
  triProjFun T p q (r + 1) (ceDiffFun ω)

/-- The mixed `(1, -1, 1)`-component `δ` of `d` on forms of tri-degree `(p, q, r)`
(defined to be `0` when `q = 0`). -/
def dMixed {k 𝔤 A : Type} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤]
    [AddCommGroup A] [Module k A] [LieRingModule 𝔤 A]
    (T : TriangularDecomposition k 𝔤) (p q r : ℕ) {n : ℕ}
    (ω : (Fin n → 𝔤) → A) : (Fin (n + 1) → 𝔤) → A :=
  if 1 ≤ q then triProjFun T (p + 1) (q - 1) (r + 1) (ceDiffFun ω) else 0

theorem main :
    ∀ (k 𝔤 A : Type) [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤]
      [AddCommGroup A] [Module k A] [LieRingModule 𝔤 A] [LieModule k 𝔤 A]
      (T : TriangularDecomposition k 𝔤),
      -- (1) Well-definedness of `d`, `d² = 0`, and orthogonal tri-grading projections
      (∀ (n : ℕ) (ω : AlternatingMap k 𝔤 A (Fin n)),
        (∃ η : AlternatingMap k 𝔤 A (Fin (n + 1)), ⇑η = ceDiffFun ⇑ω) ∧
        ceDiffFun (ceDiffFun ⇑ω) = 0 ∧
        (∀ p q r : ℕ, ∃ η : AlternatingMap k 𝔤 A (Fin n), ⇑η = triProjFun T p q r ⇑ω) ∧
        (∀ v : Fin n → 𝔤,
          ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
            triProjFun T p q r ⇑ω v = ω v) ∧
        (∀ p q r p' q' r' : ℕ,
          triProjFun T p' q' r' (triProjFun T p q r ⇑ω) =
            if p' = p ∧ q' = q ∧ r' = r then triProjFun T p q r ⇑ω else 0)) ∧
      -- (2) Exact 4-term decomposition of `d` on pure `(p, q, r)`-forms
      (∀ (n p q r : ℕ), p + q + r = n →
        ∀ (ω : AlternatingMap k 𝔤 A (Fin n)), triProjFun T p q r ⇑ω = ⇑ω →
        (∀ p' q' r' : ℕ,
          ¬ ((p' = p + 1 ∧ q' = q ∧ r' = r) ∨
             (p' = p ∧ q' = q + 1 ∧ r' = r) ∨
             (p' = p ∧ q' = q ∧ r' = r + 1) ∨
             (1 ≤ q ∧ p' = p + 1 ∧ q' = q - 1 ∧ r' = r + 1)) →
          triProjFun T p' q' r' (ceDiffFun ⇑ω) = 0) ∧
        (∀ v : Fin (n + 1) → 𝔤,
          ceDiffFun ⇑ω v =
            dMinus T p q r ⇑ω v + dZero T p q r ⇑ω v +
            dPlus T p q r ⇑ω v + dMixed T p q r ⇑ω v)) ∧
      -- (3) Exact twisted-tricomplex identities from `d² = 0`
      (∀ (n p q r : ℕ), p + q + r = n →
        ∀ (ω : AlternatingMap k 𝔤 A (Fin n)), triProjFun T p q r ⇑ω = ⇑ω →
        dMinus T (p + 1) q r (dMinus T p q r ⇑ω) = 0 ∧
        dZero T p (q + 1) r (dZero T p q r ⇑ω) = 0 ∧
        dPlus T p q (r + 1) (dPlus T p q r ⇑ω) = 0 ∧
        dMixed T (p + 1) (q - 1) (r + 1) (dMixed T p q r ⇑ω) = 0 ∧
        dMinus T p (q + 1) r (dZero T p q r ⇑ω) +
          dZero T (p + 1) q r (dMinus T p q r ⇑ω) = 0 ∧
        dZero T p q (r + 1) (dPlus T p q r ⇑ω) +
          dPlus T p (q + 1) r (dZero T p q r ⇑ω) = 0 ∧
        dMinus T (p + 1) (q - 1) (r + 1) (dMixed T p q r ⇑ω) +
          dMixed T (p + 1) q r (dMinus T p q r ⇑ω) = 0 ∧
        dPlus T (p + 1) (q - 1) (r + 1) (dMixed T p q r ⇑ω) +
          dMixed T p q (r + 1) (dPlus T p q r ⇑ω) = 0 ∧
        dMinus T p q (r + 1) (dPlus T p q r ⇑ω) +
          dPlus T (p + 1) q r (dMinus T p q r ⇑ω) +
          dZero T (p + 1) (q - 1) (r + 1) (dMixed T p q r ⇑ω) +
          dMixed T p (q + 1) r (dZero T p q r ⇑ω) = 0) ∧
      -- (4) Exact iff characterization of when `(Ω•, d)` is a strict tricomplex
      (Nontrivial A →
        ((∀ (n p q r : ℕ), p + q + r = n →
            ∀ (ω : AlternatingMap k 𝔤 A (Fin n)), triProjFun T p q r ⇑ω = ⇑ω →
              dMixed T p q r ⇑ω = 0) ↔
          (∀ x y : 𝔤, T.proj 1 ⁅T.proj 0 x, T.proj 2 y⁆ = 0))) ∧
      -- (5) Obstruction for any root decomposition with an invariant orthogonal pairing
      (∀ (B : 𝔤 →ₗ[k] 𝔤 →ₗ[k] k),
        (∀ x y z : 𝔤, B ⁅x, y⁆ z = B x ⁅y, z⁆) →
        (∀ x y : 𝔤, B (T.proj 1 x) (T.proj 0 y) = 0) →
        (∀ x y : 𝔤, B (T.proj 1 x) (T.proj 2 y) = 0) →
        (∃ (h x y : 𝔤) (α : k), α ≠ 0 ∧
          T.proj 1 h = h ∧ T.proj 0 x = x ∧ T.proj 2 y = y ∧
          ⁅h, x⁆ = α • x ∧ B x y ≠ 0) →
        ¬ (∀ u v : 𝔤, T.proj 1 ⁅T.proj 0 u, T.proj 2 v⁆ = 0)) := by
  sorry

end OMA.S_mo_376719_c2
