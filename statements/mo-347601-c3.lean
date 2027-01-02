-- corrects: mo-347601-c2
import Mathlib

/-!
MathOverflow 347601 (https://mathoverflow.net/questions/347601):
Given `x > 0` and vectors `α, β ∈ ℝ_+^n` with positive entries, find the roots as functions of
`α, β, x` of the polynomial
  `P(t) = ∑ i, (β i - α i / x - t) * ∏ j ≠ i, (β j - t)`.

The previous edition `mo-347601-c2` correctly fixed the `n * x` constant and characterized all
roots with multiplicity as eigenvalues of a real symmetric rank-one perturbation of `diagonal β`,
but did not address whether a general explicit formula by radicals exists, nor did it establish
explicit root locations, interlacing bounds, or a convergent root-finding method.

This edition `mo-347601-c3` gives the complete answer:
1. For all `n ≥ 1`, positive `α, β : Fin n → ℝ`, and `x > 0`:
   - Away from the poles `β i`, `P(t) = 0` holds if and only if the secular equation
     `∑ i, α i / (β i - t) = n * x` holds.
   - Grouping equal entries of `β` into strictly increasing distinct values
     `b 0 < b 1 < ... < b (m - 1)` with multiplicities `m_k` and combined weights `A_k`,
     `P(t)` factors completely over `ℝ` as
       `n * (∏ k, (b k - t) ^ (m_k - 1)) * (∏ k, (r k - t))`,
     so each repeated pole `b k` is a root of multiplicity `m_k - 1`, and the remaining `m`
     simple roots `r k` strictly interlace the distinct poles with explicit bounds
       `b 0 - (∑ i, α i) / (n * x) ≤ r 0 ≤ b 0 - A_0 / (n * x) < b 0`,
       `b (k - 1) < r k < b k` for `k ≥ 1`.
   - Explicit bisection `rootBisect` on the reduced polynomial `reducedQ` encloses every simple
     root `r k` in an interval of width `(U_k - L_k) / 2 ^ N` after `N` steps.
2. No general radical formula exists for `n ≥ 5`:
   - For `n = 5`, there exist positive rational parameters `α, β, x` with pairwise distinct `β`
     such that `P` has real roots and no real root lies in `solvableByRad ℚ ℂ`.
   - For every `n ≥ 5`, there exist positive rational parameters `α, β, x` such that `P` has a
     real root outside `solvableByRad ℚ ℂ`.
-/

namespace OMA.S_mo_347601_c3

open Finset

/-- The polynomial `P(t)` from MathOverflow 347601. -/
noncomputable def polyP {n : ℕ} (α β : Fin n → ℝ) (x : ℝ) (t : ℝ) : ℝ :=
  ∑ i, (β i - α i / x - t) * ∏ j ∈ univ.erase i, (β j - t)

/-- The finite set of distinct values occurring in `β`. -/
noncomputable def distinctBeta {n : ℕ} (β : Fin n → ℝ) : Finset ℝ :=
  univ.image β

/-- Strictly increasing enumeration of the distinct values of `β`. -/
noncomputable def sortedBeta {n : ℕ} (β : Fin n → ℝ) :
    Fin (distinctBeta β).card ↪o ℝ :=
  (distinctBeta β).orderEmbOfFin rfl

/-- Multiplicity of the `k`-th distinct value of `β`. -/
noncomputable def multBeta {n : ℕ} (β : Fin n → ℝ)
    (k : Fin (distinctBeta β).card) : ℕ :=
  (univ.filter fun i => β i = sortedBeta β k).card

/-- Sum of `α i` over indices with `β i` equal to the `k`-th distinct value of `β`. -/
noncomputable def weightBeta {n : ℕ} (α β : Fin n → ℝ)
    (k : Fin (distinctBeta β).card) : ℝ :=
  ∑ i ∈ univ.filter (fun i => β i = sortedBeta β k), α i

/-- Reduced polynomial `Q(t)` obtained from `P(t)` by dividing out repeated pole factors. -/
noncomputable def reducedQ {n : ℕ} (α β : Fin n → ℝ) (x : ℝ) (t : ℝ) : ℝ :=
  let b := sortedBeta β
  let A := weightBeta α β
  (n : ℝ) * ∏ k, (b k - t) -
    (1 / x) * ∑ k, A k * ∏ l ∈ univ.erase k, (b l - t)

/-- Lower endpoint of the bracketing interval for the `k`-th simple root `r k`. -/
noncomputable def bracketL {n : ℕ} (α β : Fin n → ℝ) (x : ℝ)
    (k : Fin (distinctBeta β).card) : ℝ :=
  if h : k.val = 0 then
    sortedBeta β k - (∑ i, α i) / ((n : ℝ) * x)
  else
    sortedBeta β ⟨k.val - 1, by omega⟩

/-- Upper endpoint of the bracketing interval for the `k`-th simple root `r k`. -/
noncomputable def bracketU {n : ℕ} (α β : Fin n → ℝ) (x : ℝ)
    (k : Fin (distinctBeta β).card) : ℝ :=
  if k.val = 0 then
    sortedBeta β k - weightBeta α β k / ((n : ℝ) * x)
  else
    sortedBeta β k

/-- `N` steps of bisection on `[a, b]` maintaining `f a ≥ 0 ≥ f b`. -/
noncomputable def bisect (f : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ × ℝ
  | 0, a, b => (a, b)
  | N + 1, a, b =>
    let mid := (a + b) / 2
    if 0 ≤ f mid then bisect f N mid b else bisect f N a mid

/-- Explicit bisection interval after `N` steps for the `k`-th simple root of `P`. -/
noncomputable def rootBisect {n : ℕ} (α β : Fin n → ℝ) (x : ℝ)
    (k : Fin (distinctBeta β).card) (N : ℕ) : ℝ × ℝ :=
  bisect (fun t => (-1 : ℝ) ^ k.val * reducedQ α β x t) N
    (bracketL α β x k) (bracketU α β x k)

theorem main :
    (∀ (n : ℕ), 0 < n → ∀ (α β : Fin n → ℝ) (x : ℝ),
      (∀ i, 0 < α i) → (∀ i, 0 < β i) → 0 < x →
      (∀ t : ℝ, (∀ i, t ≠ β i) →
        (polyP α β x t = 0 ↔ ∑ i, α i / (β i - t) = (n : ℝ) * x)) ∧
      ∃ r : Fin (distinctBeta β).card → ℝ,
        (∀ t : ℝ, polyP α β x t =
          (n : ℝ) * (∏ k, (sortedBeta β k - t) ^ (multBeta β k - 1)) *
            ∏ k, (r k - t)) ∧
        (∀ k : Fin (distinctBeta β).card,
          bracketL α β x k ≤ r k ∧ r k ≤ bracketU α β x k ∧ r k < sortedBeta β k ∧
          (∀ h : 0 < k.val, sortedBeta β ⟨k.val - 1, by omega⟩ < r k)) ∧
        (∀ k : Fin (distinctBeta β).card, ∀ N : ℕ,
          let iv := rootBisect α β x k N
          iv.1 ≤ r k ∧ r k ≤ iv.2 ∧
          iv.2 - iv.1 = (bracketU α β x k - bracketL α β x k) / 2 ^ N)) ∧
    (∃ (α β : Fin 5 → ℚ) (x : ℚ),
      (∀ i, 0 < α i) ∧ (∀ i, 0 < β i) ∧ Function.Injective β ∧ 0 < x ∧
      (∃ t : ℝ, polyP (fun i => (α i : ℝ)) (fun i => (β i : ℝ)) (x : ℝ) t = 0) ∧
      (∀ t : ℝ, polyP (fun i => (α i : ℝ)) (fun i => (β i : ℝ)) (x : ℝ) t = 0 →
        (t : ℂ) ∉ solvableByRad ℚ ℂ)) ∧
    (∀ n : ℕ, 5 ≤ n →
      ∃ (α β : Fin n → ℚ) (x : ℚ),
        (∀ i, 0 < α i) ∧ (∀ i, 0 < β i) ∧ 0 < x ∧
        ∃ t : ℝ, polyP (fun i => (α i : ℝ)) (fun i => (β i : ℝ)) (x : ℝ) t = 0 ∧
          (t : ℂ) ∉ solvableByRad ℚ ℂ) := by
  sorry

end OMA.S_mo_347601_c3
