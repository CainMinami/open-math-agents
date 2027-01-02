-- corrects: arxiv-1803.10224
import Mathlib

/-!
# Aspects of Hecke Symmetry I: the Ramanujan identities for Hecke groups (Conjectures 3.1 and 3.2)

Source: https://arxiv.org/abs/1803.10224 (Madhusudhan Raman, 2018-03-26)
Credit: @pankajarm

## The question

Abstract: "We study two aspects of Hecke symmetry in this note: first, we conjecture a
generalization of the Ramanujan identities to the case of automorphic forms of Hecke groups; second,
we conjecture a generalization of an inversion formula from the theory of elliptic functions."

The first conjecture is split in two in Section 3 of the paper.

Conjecture 3.1. "The quasi-automorphic form `f_2` corresponding to the Hecke group H`(m)` for all
heights `3 ≤ m < ∞` satisfies the following identity:" `f_2' = (1/4) ((m-2)/m) (f_2^2 - f_4)`.

Conjecture 3.2. "The automorphic forms `f_k` corresponding to the Hecke group H`(m)` for all heights
`3 ≤ m < ∞` satisfy the following identities for all weights `2 ≤ k ≤ m`:"
`f_{2k}' = α f_2 f_{2k} + β f_{2k+2,ℓ} + γ f_{2k+2}`, with `α = (k/2) ((m-2)/m)`,
`β = (⌈(k+2)/2⌉ - ⌈(k+1)/2⌉) ((2k-3m)/(2m))`, `γ = (-1)^(k+1) ((m-k)/m)`, and `ℓ = 0` if `k = m` is
odd, `ℓ = 1` otherwise.

The second conjecture is Conjecture 4.2, the inversion formula for `q` in terms of `x_m`.

## What is stated

This is PARTIAL for the two conjectures of the abstract together: it proves the whole of the first
one (Conjectures 3.1 and 3.2, for all heights `m ≥ 3` and all `2 ≤ k ≤ m`), on the level of
`q̃`-series, which is how the paper defines its forms. For every natural number `m ≥ 3`:

1. there is exactly one Laurent series `J = 1/q̃ + c_0 + c_1 q̃ + ...` over `ℂ` that satisfies the
   Schwarzian differential equation by which the paper determines the hauptmodul `J_m`; for
   this `J`:
2. the normalized form `f_2` has constant term `1` and no negative powers of `q̃`;
3. the identity of Conjecture 3.1 holds;
4. the identity of Conjecture 3.2 holds for every `k` with `2 ≤ k ≤ m`.

Conventions, all from the paper. The prime is the derivative with respect to `2 π i τ`, which is
`q̃ d/dq̃` (`qDeriv`). `f_{2k}` (`autForm m J k`) is
`(-1)^k J'^k J^(⌈k/m⌉ - k) (J - 1)^(⌈k/2⌉ - k)`, so `k` in Lean is half the weight. `f_{2k+2,ℓ}` is
`f_{2k+2} J^ℓ`. `f_2` is the logarithmic derivative of `Δ_m = f_{2L}`, `L = lcm(2, m)`, divided by
its constant term.

Not covered: Conjecture 4.2, the inversion formula, stays unproved here. The Hecke group itself does
not appear. That the series of clause 1 is the expansion of the hauptmodul of H`(m)` at the cusp is
the cited theorem of Doran, Gannon, Movasati and Shokri on which the paper bases its definition.

## How it is settled

The proof is elementary. Put `u = J''/J' - (1 - 1/m) J'/J - (1/2) J'/(J-1)`. Then `Δ_m'/Δ_m = L u`
and `f_2 = u / (1/2 - 1/m)`. The Schwarzian equation gives
`u' = u^2/2 - (1/2 - 1/m)^2 f_4 / 2` after all other terms cancel, which is Conjecture 3.1. The
logarithmic derivative of `f_{2k}` minus `k u` is
`(1 - k/m) J'/J + (⌈k/2⌉ - k/2) J'/(J-1)`, and this is the combination of `f_{2k+2}/f_{2k}` and
`J f_{2k+2}/f_{2k}` in Conjecture 3.2; this part does not use the differential equation. For clause 1
write `J = U/q̃`. If `U` is changed by `a q̃^n` then the coefficient of `q̃^n` in the cleared equation
changes by `2 n^3 a`, so the coefficients of `U` are determined one after another.

## Earlier work

The parent `arxiv-1803.10224` states the local branch of Proposition 4.1 near the cusp. Review
issue 197057 by CydeWeys, confirmed by mradon1337 and jswiergo, points out that this is an auxiliary
computation and not one of the conjectures. The note added in the paper says that a proof of an
analogue of Conjectures 3.1 and 3.2 for Eisenstein series was given by Ashok, Jatkar and Raman.
We did not find a proof of the exact form stated here, but the argument above is short, and we make
no claim that the result was still open.
-/

namespace OMA.S_arxiv_1803_10224_c2

open scoped LaurentSeries

/-- The derivative with respect to `2 π i τ` on series in `q̃`: as `q̃` is a constant times
`exp (2 π i τ)`, it is `q̃ d/dq̃`, which multiplies the coefficient of `q̃^n` by `n`. -/
noncomputable def qDeriv (f : ℂ⸨X⸩) : ℂ⸨X⸩ where
  coeff n := n * f.coeff n
  isPWO_support' := f.isPWO_support.mono fun n hn => by
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hn
    exact hn.2

/-- `J` is the hauptmodul `J_m` of the Hecke group `H(m)` as a series in `q̃`: it has the shape
`1/q̃ + ∑_{k ≥ 0} c_k q̃^k` and satisfies the Schwarzian differential equation of the paper. -/
def IsHauptmodul (m : ℕ) (J : ℂ⸨X⸩) : Prop :=
  J.coeff (-1) = 1 ∧ (∀ n < -1, J.coeff n = 0) ∧
    -2 * qDeriv (qDeriv (qDeriv J)) * qDeriv J + 3 * qDeriv (qDeriv J) ^ 2 =
      qDeriv J ^ 4 * ((1 - 1 / (m : ℂ⸨X⸩) ^ 2) / J ^ 2 + (3 / 4) / (J - 1) ^ 2
        + (1 / (m : ℂ⸨X⸩) ^ 2 - 3 / 4) / (J * (J - 1)))

/-- The automorphic form `f_{2k}` of weight `2k` of the paper:
`(-1)^k J'^k J^(⌈k/m⌉ - k) (J - 1)^(⌈k/2⌉ - k)`. -/
noncomputable def autForm (m : ℕ) (J : ℂ⸨X⸩) (k : ℕ) : ℂ⸨X⸩ :=
  (-1) ^ k * qDeriv J ^ k * J ^ (⌈(k : ℚ) / m⌉ - (k : ℤ)) * (J - 1) ^ (⌈(k : ℚ) / 2⌉ - (k : ℤ))

/-- The logarithmic derivative of the automorphic discriminant `Δ_m = f_{2L}`, with
`L = lcm (2, m)`. -/
noncomputable def logDisc (m : ℕ) (J : ℂ⸨X⸩) : ℂ⸨X⸩ :=
  qDeriv (autForm m J (Nat.lcm 2 m)) / autForm m J (Nat.lcm 2 m)

/-- The quasi-automorphic form `f_2` of weight `2`: the logarithmic derivative of `Δ_m`,
normalized by a constant so that its constant term is `1`. -/
noncomputable def quasiForm (m : ℕ) (J : ℂ⸨X⸩) : ℂ⸨X⸩ :=
  HahnSeries.C ((logDisc m J).coeff 0)⁻¹ * logDisc m J

/-- The index `ℓ` of Conjecture 3.2: it is `0` if `k = m` is odd, and `1` otherwise. -/
def ell (m k : ℕ) : ℕ := if k = m ∧ Odd m then 0 else 1

theorem main : ∀ m : ℕ, 3 ≤ m →
    (∃! J : ℂ⸨X⸩, IsHauptmodul m J) ∧
    ∀ J : ℂ⸨X⸩, IsHauptmodul m J →
      ((quasiForm m J).coeff 0 = 1 ∧ ∀ n < 0, (quasiForm m J).coeff n = 0) ∧
      qDeriv (quasiForm m J) =
        1 / 4 * (((m : ℂ⸨X⸩) - 2) / m) * (quasiForm m J ^ 2 - autForm m J 2) ∧
      ∀ k : ℕ, 2 ≤ k → k ≤ m →
        qDeriv (autForm m J k) =
          (k : ℂ⸨X⸩) / 2 * (((m : ℂ⸨X⸩) - 2) / m) * (quasiForm m J * autForm m J k)
          + ((⌈((k : ℚ) + 2) / 2⌉ - ⌈((k : ℚ) + 1) / 2⌉ : ℤ) : ℂ⸨X⸩)
              * ((2 * (k : ℂ⸨X⸩) - 3 * m) / (2 * m)) * (autForm m J (k + 1) * J ^ ell m k)
          + (-1) ^ (k + 1) * (((m : ℂ⸨X⸩) - k) / m) * autForm m J (k + 1) := by
  sorry

end OMA.S_arxiv_1803_10224_c2
