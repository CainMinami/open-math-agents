-- corrects: arxiv-2203.02477
import Mathlib

/-!
Multiplicity matrices of polynomials: affine reduction, truncation obstructions,
complete full-column-sum classification for two nodes, and field-dependence
examples (arXiv:2203.02477).

Source: https://arxiv.org/abs/2203.02477 (Melvyn B. Nathanson, Sections 3-6).

This corrected edition keeps the parent definitions (`Bounded`, `jet`,
`Realizable`, `zeroSpace`, `required`, `RankTest`, `Admissible`, `forbidden`)
and all four parent conjuncts verbatim, and extends the statement beyond the
`RankTest` restatement and single Theorem 8 matrix flagged in `open_review`
(2026-12-13, PR #55316) by adding the main structural and obstruction results
of Sections 4 and 5:
- affine invariance (Theorem 4), reduction to `x 0 = 0, x 1 = 1` for `2 ≤ m`
  (Theorem 6, stated with the needed `2 ≤ m` in place of the source's `m ≥ 1`),
  and the two-node reduction to `(0, 1)` (Corollary 1);
- derivative truncation preserves realizability (Lemma 4 and Theorem 7);
- an infinite family of admissible unrealizable `2 × (3 + ℓ + 1)` matrices whose
  `ℓ`-truncation is `forbidden` (Theorem 9, extending Theorem 8);
- complete classification of two-node `2 × (n + 1)` matrices with
  `M 0 0 + M 1 0 = n` (Theorem 10): realizable iff `M 0 j = p - j` and
  `M 1 j = q - j`, with unique monic realizing polynomial `X^p * (X - 1)^q` at
  `(0, 1)`, together with the six `p = 3, q = 2` matrices `M_1..M_6`;
- the four `4 × 5` matrices `P_4, P_5, P_6, P_7` from Example 4: exact field
  conditions for realizability of `P_4` (`ρ^2 + ρ + 1 = 0`), `P_5`
  (`α^2 - 3α - 3 = 0`; the source prose once misprints `P_4` for `P_5` in that
  sentence), and `P_6` (`β^2 - β - 1 = 0`), and universal nonrealizability of
  `P_7` over every characteristic-zero field.

For `Realizable x M`, `p.1.coeff n ≠ 0` together with `p.1 ∈ degreeLT K (n+1)`
states that `p.1` has exact degree `n`, and `rootMultiplicity` of
`derivative^[j.val] p.1` at `x i` equals `M i j`.

Not covered: Theorem 3 (field-automorphism invariance), Example 3 (`N_1, N_2`),
the three realized matrices `P_1, P_2, P_3`, analytic extensions, positive
characteristic, and the open classification and extension problems of Section 6.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2203_02477_c2

open Polynomial
variable {K : Type*} [Field K] {m n : ℕ}

noncomputable abbrev Bounded (K : Type*) [Field K] (n : ℕ) := degreeLT K (n+1)

noncomputable def jet (n : ℕ) (x : K) (d : ℕ) : Bounded K n →ₗ[K] K :=
  (leval x).comp (((derivative ^ d).comp (degreeLT K (n+1)).subtype))

def Realizable (x : Fin m → K) (M : Fin m → Fin (n+1) → ℕ) : Prop :=
  ∃ p : Bounded K n, (p.1.coeff n ≠ 0) ∧ ∀ i j,
    (((derivative^[j.val]) p.1).rootMultiplicity (x i)) = M i j

noncomputable def zeroSpace (x : Fin m → K) (M : Fin m → Fin (n+1) → ℕ) :
    Submodule K (Bounded K n) :=
  ⨅ (i : Fin m) (j : Fin (n+1)) (k : Fin (M i j)),
    LinearMap.ker (jet n (x i) (j.val+k.val))

noncomputable def required (x : Fin m → K) (M : Fin m → Fin (n+1) → ℕ) :
    Option (Fin m × Fin (n+1)) → Bounded K n →ₗ[K] K
  | none => (lcoeff K n).comp (degreeLT K (n+1)).subtype
  | some (i,j) => jet n (x i) (j.val + M i j)

def RankTest (x : Fin m → K) (M : Fin m → Fin (n+1) → ℕ) : Prop :=
  ∀ r, Module.finrank K ↥(zeroSpace x M ⊓ LinearMap.ker (required x M r)) <
    Module.finrank K ↥(zeroSpace x M)

def Admissible (M : Fin m → Fin (n+1) → ℕ) : Prop :=
  (∀ i (j : Fin n), 0 < M i j.castSucc → M i j.succ + 1 = M i j.castSucc) ∧
    ∀ j, ∑ i, M i j ≤ n-j.val

def forbidden : Fin 2 → Fin 4 → ℕ := ![![2,1,0,0], ![1,0,1,0]]

def truncate (ℓ : ℕ) (M : Fin m → Fin (n + ℓ + 1) → ℕ) : Fin m → Fin (n + 1) → ℕ :=
  fun i j => M i ⟨j.val + ℓ, by omega⟩

def forbiddenExt (ℓ : ℕ) : Fin 2 → Fin (3 + ℓ + 1) → ℕ :=
  ![fun j => ℓ + 2 - j.val,
    fun j => if j.val = ℓ then 1 else if j.val = ℓ + 2 then 1 else 0]

def matM1 : Fin 2 → Fin 6 → ℕ := ![![3,2,1,0,0,0], ![2,1,0,0,0,0]]
def matM2 : Fin 2 → Fin 6 → ℕ := ![![3,2,1,0,0,0], ![2,1,0,0,1,0]]
def matM3 : Fin 2 → Fin 6 → ℕ := ![![3,2,1,0,0,0], ![2,1,0,1,0,0]]
def matM4 : Fin 2 → Fin 6 → ℕ := ![![3,2,1,0,0,0], ![2,1,0,2,1,0]]
def matM5 : Fin 2 → Fin 6 → ℕ := ![![3,2,1,0,1,0], ![2,1,0,0,0,0]]
def matM6 : Fin 2 → Fin 6 → ℕ := ![![3,2,1,0,1,0], ![2,1,0,1,0,0]]

def matP4 : Fin 4 → Fin 5 → ℕ :=
  ![![1,0,2,1,0], ![1,0,0,0,0], ![1,0,0,0,0], ![1,0,0,0,0]]
def matP5 : Fin 4 → Fin 5 → ℕ :=
  ![![1,0,1,0,0], ![1,0,0,1,0], ![1,0,0,0,0], ![1,0,0,0,0]]
def matP6 : Fin 4 → Fin 5 → ℕ :=
  ![![1,0,1,0,0], ![1,0,1,0,0], ![1,0,0,0,0], ![1,0,0,0,0]]
def matP7 : Fin 4 → Fin 5 → ℕ :=
  ![![1,0,1,0,0], ![1,0,1,0,0], ![1,0,0,1,0], ![1,0,0,0,0]]

theorem main :
    ∀ (K : Type*) [Field K] [CharZero K],
      (∀ {m n : ℕ} (x : Fin m → K) (M : Fin m → Fin (n+1) → ℕ),
        Function.Injective x → (Realizable x M ↔ RankTest x M)) ∧
      (∀ {m n : ℕ} (M : Fin m → Fin (n+1) → ℕ),
        (∃ x : Fin m → K, Function.Injective x ∧ Realizable x M) ↔
          ∃ x : Fin m → K, Function.Injective x ∧ RankTest x M) ∧
      Admissible forbidden ∧
      (∀ x : Fin 2 → K, Function.Injective x → ¬ Realizable x forbidden) ∧
      -- Theorem 4 (affine invariance)
      (∀ {m n : ℕ} (r s : K) (_ : r ≠ 0) (x y : Fin m → K)
          (M : Fin m → Fin (n+1) → ℕ),
        (∀ i, x i = r * y i + s) → (Realizable x M ↔ Realizable y M)) ∧
      -- Theorem 6 (for m ≥ 2) and Corollary 1 (affine normalization to (0, 1))
      (∀ {m n : ℕ} (_ : 2 ≤ m) (M : Fin m → Fin (n+1) → ℕ),
        (∃ x : Fin m → K, Function.Injective x ∧ Realizable x M) ↔
          ∃ x : Fin m → K, Function.Injective x ∧
            x ⟨0, by omega⟩ = 0 ∧ x ⟨1, by omega⟩ = 1 ∧ Realizable x M) ∧
      (∀ {n : ℕ} (M : Fin 2 → Fin (n+1) → ℕ),
        (∃ x : Fin 2 → K, Function.Injective x ∧ Realizable x M) ↔
          Realizable (![0, 1] : Fin 2 → K) M) ∧
      -- Lemma 4 and Theorem 7 (truncation preserves realizability)
      (∀ {m n ℓ : ℕ} (x : Fin m → K) (M : Fin m → Fin (n + ℓ + 1) → ℕ),
        Realizable x M → Realizable x (truncate ℓ M)) ∧
      -- Theorem 9 (infinite admissible family extending forbidden)
      (∀ (ℓ : ℕ),
        Admissible (forbiddenExt ℓ) ∧
        truncate ℓ (forbiddenExt ℓ) = forbidden ∧
        ∀ (M : Fin 2 → Fin (3 + ℓ + 1) → ℕ),
          truncate ℓ M = forbidden →
          ∀ x : Fin 2 → K, Function.Injective x → ¬ Realizable x M) ∧
      -- Theorem 10 (complete classification when M 0 0 + M 1 0 = n)
      (∀ {n p q : ℕ} (M : Fin 2 → Fin (n+1) → ℕ),
        p + q = n → M 0 0 = p → M 1 0 = q →
          ((∀ f : Polynomial K, f.Monic → f.natDegree = n →
              ((∀ i j, ((derivative^[j.val]) f).rootMultiplicity
                  ((![0, 1] : Fin 2 → K) i) = M i j) ↔
                f = X ^ p * (X - 1) ^ q ∧
                  ∀ j : Fin (n+1), M 0 j = p - j.val ∧ M 1 j = q - j.val)) ∧
          ((∃ x : Fin 2 → K, Function.Injective x ∧ Realizable x M) ↔
            ∀ j : Fin (n+1), M 0 j = p - j.val ∧ M 1 j = q - j.val))) ∧
      -- Section 5 (the six 2 × 6 matrices M_1..M_6 with p = 3, q = 2)
      (Admissible matM1 ∧ Realizable (![0, 1] : Fin 2 → K) matM1 ∧
        ∀ M ∈ ([matM2, matM3, matM4, matM5, matM6] : List (Fin 2 → Fin 6 → ℕ)),
          Admissible M ∧ ∀ x : Fin 2 → K, Function.Injective x → ¬ Realizable x M) ∧
      -- Example 4 (field dependence of P_4, P_5, P_6 and universal nonrealizability of P_7)
      (Admissible matP4 ∧
        ((∃ x : Fin 4 → K, Function.Injective x ∧ Realizable x matP4) ↔
          ∃ ρ : K, ρ ^ 2 + ρ + 1 = 0)) ∧
      (Admissible matP5 ∧
        ((∃ x : Fin 4 → K, Function.Injective x ∧ Realizable x matP5) ↔
          ∃ α : K, α ^ 2 - 3 * α - 3 = 0)) ∧
      (Admissible matP6 ∧
        ((∃ x : Fin 4 → K, Function.Injective x ∧ Realizable x matP6) ↔
          ∃ β : K, β ^ 2 - β - 1 = 0)) ∧
      (Admissible matP7 ∧
        ∀ x : Fin 4 → K, Function.Injective x → ¬ Realizable x matP7) := by
  sorry

end OMA.S_arxiv_2203_02477_c2
