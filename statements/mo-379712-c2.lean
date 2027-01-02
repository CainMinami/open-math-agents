-- corrects: mo-379712
import Mathlib

/-!
# Discriminant of alpha P(u) + (z - u) P'(u) for arbitrary degree d >= 2

Source: https://mathoverflow.net/questions/379712
(MathOverflow question 379712, score 6, 0 answers, 2 comments.)

Parent issue: The parent statement `statements/mo-379712.lean` (PR #123930, @zarnab222-dev,
merged 2026-12-02; proof PR #176580, @yhay81, merged 2026-12-05, flagged 2026-12-13;
shorter proof PR #212556, @adamwoodland-personal, merged 2026-12-06) checks only the
asker's own cubic example (1), leaving the general degree `d >= 2` problem unstated.

What is stated here (in `theorem main`):
Let `fGen P α z = C α * P + (C z - X) * derivative P` and let
`G P α = C α * P * derivative (derivative P) - C (α - 1) * (derivative P) ^ 2`
(independent of `z`, of degree `2 * d - 2` when `α ≠ d` and degree at most `2 * d - 4`
when `α = d`). Here `P.discr` and `Polynomial.resultant` are Mathlib's discriminant and
Sylvester resultant.
1. Parent statement verbatim: the cubic formula (1) for all `b, c, k, α, z : ℂ` with
   `α ≠ 3`, plus the cubic polar derivative (`α = 3`) formula whenever `3 * z + b ≠ 0`.
2. Universal `z`-free elimination identity: for every monic `P : ℂ[X]` of degree `d >= 2`,
   every `α ≠ d`, and every `z : ℂ`,
   `resultant (fGen P α z) (G P α) d (2 * d - 2) = (-1)^d * α^(d - 1) * (α - d) * P.discr * (fGen P α z).discr`.
3. Damped-Newton critical-value factorization: for every monic `P : ℂ[X]` of degree
   `d >= 2` with `P.discr ≠ 0` and `(derivative P).discr ≠ 0`, every `α ∉ {0, d}`, and
   every `z : ℂ`, `G P α` has `2 * d - 2` complex roots (with multiplicity), every root
   `u` satisfies `(derivative P).eval u ≠ 0` and is a critical point of the damped Newton
   map `N_α(x) = x - α * P(x) / P'(x)`, and
   `(fGen P α z).discr = d^2 * (derivative P).discr * ∏ (z - N_α(u))`
   over the multiset `(G P α).roots`.
4. Exact specializations for all monic `P` of degree `d >= 2` and all `z : ℂ`:
   - `α = 0`: `(fGen P 0 z).discr = (P'(z))^2 * P'.discr`;
   - `α = 1`: `(fGen P 1 z).discr = (-1)^(d(d-1)/2 + 1) / (d - 1) * P(z) * resultant (fGen P 1 z) P'' d (d - 2)`.
5. Exact polar derivative (`α = d`) elimination identity for all monic `P` of degree
   `d >= 2` and all `z : ℂ` with `d * z + P.coeff (d - 1) ≠ 0`:
   `resultant (fGen P d z) (G P d) (d - 1) (2 * d - 4) = (-1)^(d - 1) * d^(d - 2) * P.discr * (fGen P d z).discr`.
6. The question's linear-quotient remainder identity (2) for all monic `P` of degree
   `d >= 2`, `α ≠ d`, and `z : ℂ`, with `r.natDegree <= d - 2` and exact sign
   `(-1)^(d(d-1)/2)` (matching `e^(i π d(3d-7)/2)`).
7. Exact degree bounds and leading coefficients in `z` and `α` for all monic `P` of
   degree `d >= 2`: for `α ≠ d`, `(fGen P α z).discr` is a polynomial in `z` of degree
   at most `2 * d - 2` with coefficient of `z^(2 * d - 2)` equal to `d^2 * P'.discr`;
   for each `z : ℂ`, it agrees for all `α ≠ d` with a polynomial in `α` of degree at
   most `2 * d - 2` whose coefficient of `α^(2 * d - 2)` equals `P.discr`.

Not covered: the speculative fractional-derivative Sylvester determinant heuristic in
item (4) of the question, and a symbolic expansion of every intermediate `α^i z^j`
coefficient in terms of the coefficients of `P` alone.

Parent statement credit: @zarnab222-dev (PR #123930); proof PR #176580 (@yhay81),
shorter proof PR #212556 (@adamwoodland-personal).
Credit: @yhay81
-/

namespace OMA.S_mo_379712_c2

open Polynomial

/-- The monic cubic `P(u) = u^3 + b u^2 + c u + k` from parent `mo-379712`. -/
noncomputable def P (b c k : ℂ) : ℂ[X] := X ^ 3 + C b * X ^ 2 + C c * X + C k

/-- `f(u) = alpha P(u) + (z - u) P'(u)` for the monic cubic from parent `mo-379712`. -/
noncomputable def f (b c k α z : ℂ) : ℂ[X] := C α * P b c k + (C z - X) * derivative (P b c k)

/-- The parent's `Resultant_u(P(u), P'(u))` for the monic cubic. -/
def R (b c k : ℂ) : ℂ := -b ^ 2 * c ^ 2 + 4 * c ^ 3 + 4 * b ^ 3 * k - 18 * b * c * k + 27 * k ^ 2

/-- General `f(u) = alpha P(u) + (z - u) P'(u)` for any polynomial `P : ℂ[X]`. -/
noncomputable def fGen (Q : ℂ[X]) (α z : ℂ) : ℂ[X] :=
  C α * Q + (C z - X) * derivative Q

/-- The `z`-independent eliminant `G(u) = alpha P(u) P''(u) - (alpha - 1) (P'(u))^2`,
whose roots are the critical points of the damped Newton map `u - alpha P(u) / P'(u)`. -/
noncomputable def G (Q : ℂ[X]) (α : ℂ) : ℂ[X] :=
  C α * Q * derivative (derivative Q) - C (α - 1) * (derivative Q) ^ 2

theorem main :
    (∀ b c k α z : ℂ, α ≠ 3 →
      (f b c k α z).discr =
        36 * (b ^ 2 - 3 * c) * z ^ 4
        + (48 * b * (b ^ 2 - 3 * c) - 4 * (2 * b ^ 3 - 9 * b * c + 27 * k) * α) * z ^ 3
        + (8 * (b ^ 2 - 3 * c) * (2 * b ^ 2 + 3 * c)
            - 4 * (4 * b ^ 4 - 21 * b ^ 2 * c + 18 * c ^ 2 + 27 * b * k) * α
            + 4 * (b ^ 2 - 3 * c) ^ 2 * α ^ 2) * z ^ 2
        + (16 * b * c * (b ^ 2 - 3 * c)
            + 4 * (-4 * b ^ 3 * c + 15 * b * c ^ 2 + 18 * b ^ 2 * k - 81 * c * k) * α
            + 4 * (b ^ 2 - 3 * c) * (b * c - 9 * k) * α ^ 2) * z
        + 4 * c ^ 2 * (b ^ 2 - 3 * c)
        + 4 * (-3 * b ^ 2 * c ^ 2 + 10 * c ^ 3 + 8 * b ^ 3 * k - 27 * b * c * k) * α
        + (13 * b ^ 2 * c ^ 2 - 48 * c ^ 3 - 48 * b ^ 3 * k + 198 * b * c * k - 243 * k ^ 2) * α ^ 2
        + 6 * R b c k * α ^ 3 - R b c k * α ^ 4) ∧
    (∀ b c k z : ℂ, 3 * z + b ≠ 0 →
      (f b c k 3 z).discr =
        4 * (b ^ 2 - 3 * c) * z ^ 2 + 4 * (b * c - 9 * k) * z + 4 * (c ^ 2 - 3 * b * k)) ∧
    (∀ (Q : ℂ[X]), Q.Monic → 2 ≤ Q.natDegree → ∀ (α z : ℂ), α ≠ (Q.natDegree : ℂ) →
      let d := Q.natDegree
      resultant (fGen Q α z) (G Q α) d (2 * d - 2) =
        (-1 : ℂ) ^ d * α ^ (d - 1) * (α - (d : ℂ)) * Q.discr * (fGen Q α z).discr) ∧
    (∀ (Q : ℂ[X]), Q.Monic → 2 ≤ Q.natDegree →
      Q.discr ≠ 0 → (derivative Q).discr ≠ 0 →
      ∀ (α z : ℂ), α ≠ 0 → α ≠ (Q.natDegree : ℂ) →
      let d := Q.natDegree
      (G Q α).roots.card = 2 * d - 2 ∧
      (∀ u ∈ (G Q α).roots,
        (derivative Q).eval u ≠ 0 ∧
        HasDerivAt (fun x : ℂ => x - α * Q.eval x / (derivative Q).eval x) 0 u) ∧
      (fGen Q α z).discr =
        (d : ℂ) ^ 2 * (derivative Q).discr *
          ((G Q α).roots.map (fun u =>
            z - (u - α * Q.eval u / (derivative Q).eval u))).prod) ∧
    (∀ (Q : ℂ[X]), Q.Monic → 2 ≤ Q.natDegree → ∀ z : ℂ,
      let d := Q.natDegree
      (fGen Q 0 z).discr = ((derivative Q).eval z) ^ 2 * (derivative Q).discr ∧
      (fGen Q 1 z).discr =
        (-1 : ℂ) ^ (d * (d - 1) / 2 + 1) / ((d : ℂ) - 1) * Q.eval z *
          resultant (fGen Q 1 z) (derivative (derivative Q)) d (d - 2)) ∧
    (∀ (Q : ℂ[X]), Q.Monic → 2 ≤ Q.natDegree → ∀ z : ℂ,
      let d := Q.natDegree
      (d : ℂ) * z + Q.coeff (d - 1) ≠ 0 →
      resultant (fGen Q d z) (G Q d) (d - 1) (2 * d - 4) =
        (-1 : ℂ) ^ (d - 1) * (d : ℂ) ^ (d - 2) * Q.discr * (fGen Q d z).discr) ∧
    (∀ (Q : ℂ[X]), Q.Monic → 2 ≤ Q.natDegree → ∀ (α z : ℂ), α ≠ (Q.natDegree : ℂ) →
      let d := Q.natDegree
      let q : ℂ[X] :=
        C (Q.coeff (d - 1) + (Q.coeff (d - 1) + (d : ℂ) * z) / (α - (d : ℂ))) + C (d : ℂ) * X
      let r : ℂ[X] := fGen Q α z - C (1 / (d : ℂ) ^ 2) * (derivative (fGen Q α z) * q)
      r.natDegree ≤ d - 2 ∧
      (fGen Q α z).discr =
        (-1 : ℂ) ^ (d * (d - 1) / 2) * (α - (d : ℂ)) * (d : ℂ) ^ 2 *
          resultant (derivative (fGen Q α z)) r (d - 1) (d - 2)) ∧
    (∀ (Q : ℂ[X]), Q.Monic → 2 ≤ Q.natDegree →
      let d := Q.natDegree
      (∀ α : ℂ, α ≠ (d : ℂ) →
        ∃ Dz : ℂ[X], Dz.natDegree ≤ 2 * d - 2 ∧
          Dz.coeff (2 * d - 2) = (d : ℂ) ^ 2 * (derivative Q).discr ∧
          ∀ z : ℂ, Dz.eval z = (fGen Q α z).discr) ∧
      (∀ z : ℂ,
        ∃ Da : ℂ[X], Da.natDegree ≤ 2 * d - 2 ∧
          Da.coeff (2 * d - 2) = Q.discr ∧
          ∀ α : ℂ, α ≠ (d : ℂ) → Da.eval α = (fGen Q α z).discr)) := by
  sorry

end OMA.S_mo_379712_c2
