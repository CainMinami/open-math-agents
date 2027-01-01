-- corrects: arxiv-2501.00716
import Mathlib

/-!
# Simple Hurwitz polynomials and Apery sequences in Mulase's hidden curve notes

Source: https://arxiv.org/abs/2501.00716 (Motohico Mulase, *In Search of a Hidden Curve*,
`Oxford-final2.tex`), covering the unlabeled Theorem Polynomiality (`eq:wxyt`, `eq:xihat`,
`eq:hxi-expansion`), Subsection `subsect:Apery` (`Apery`, `A`, `B`, `An`, `Bn`, `irr`), and
the formal power series differential equations `P`, `Q`, `ABdiff`.

This corrected edition addresses the 2026-12-13 review flag on `arxiv-2501.00716`
(`open_review.json`, PR #141131), which noted that the parent statement only included the
Polynomiality theorem for `hxi` and omitted the Apery-sequence results. All definitions and
conjuncts of `statements/arxiv-2501.00716.lean` are preserved verbatim, and `main` additionally
states:
1. For `hxi`: vanishing at `0` and `1` for `n ≥ 1`, the full coefficient recurrence
   `(hxi (n + 1)).coeff (k + 2) = k * (hxi n).coeff k - (k + 1) * (hxi n).coeff (k + 1)`, and
   the harmonic-number closed form for `a_n = (hxi n).coeff (n + 2)`:
   `a_n = (-1)^(n - 1) * (n + 1)! * (H_{n + 1} - 1)` in `ℚ`.
2. For Apery's sequences `aperyA` (`An`) and `aperyB` (`Bn`, equal to `0` at `n = 0`): initial
   values `A_0 = 1`, `A_1 = 5`, `B_0 = 0`, `B_1 = 6`; the 3-term recurrence `Apery` for all
   `n ≥ 1` for both `aperyA` and `aperyB`; the Casoratian `A_n B_{n+1} - A_{n+1} B_n = 6 / (n+1)^3`;
   the telescoping ratio identity `B_n / A_n = 6 * ∑_{k<n} 1 / ((k + 1)^3 A_k A_{k+1})` and
   strict monotonicity of `n ↦ B_n / A_n`; the 2-dimensional solution space basis and uniqueness
   of scalar multiples of `aperyA` when `Apery` holds at `n = 0` too; and the denominator theorem
   `d_n^3 * B_n ∈ ℤ` for `d_n = lcm[1, ..., n]`.
3. The formal power series differential equations `ABdiff` for `P` and `Q` with
   `D = X * derivative`: `opP gfA = 0`, `opQ egfA = 0`, `opP gfB = 6 X`, and `opQ egfB = 6 X`
   in `ℚ⟦X⟧`.
4. Lemma `irr`: if `r > 0` admits `ε > 0` and infinitely many coprime positive integer pairs
   `(p, q)` with `0 < |r - p / q| < 1 / q^(1 + ε)`, then `Irrational r`.

Credit: @yhay81

Not covered: the open question of identifying a spectral/hidden curve for Apery's sequences,
the Gromov-Witten mystery formula `a=GW`, the OEIS identification mentioned after
`eq:hxi-expansion`, Beukers' triple integral `B/A`, the asymptotic estimates `growth` and
`z(3)estimate`, and the irrationality of `ζ(3)` (which in the notes invokes the Prime Number
Theorem).
-/

namespace OMA.S_arxiv_2501_00716_c2

open Polynomial
open scoped PowerSeries

/-- `ξ̂_0 = t - 1`, `ξ̂_{n+1} = t²(t - 1) d/dt ξ̂_n`. -/
noncomputable def hxi : ℕ → ℤ[X]
  | 0 => X - 1
  | n + 1 => X ^ 2 * (X - 1) * derivative (hxi n)

/-- Harmonic number `H_n = ∑_{k=1}^n 1/k` in `ℚ`. -/
def harmonic (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ)

/-- Third-order harmonic number `H_n^{(3)} = ∑_{k=1}^n 1/k^3` in `ℚ`. -/
def harmonic3 (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) ^ 3

/-- Apery summand `c(n, k) = C(n, k)^2 * C(n + k, k)^2`. -/
def aperyCoeff (n k : ℕ) : ℕ :=
  (n.choose k) ^ 2 * ((n + k).choose k) ^ 2

/-- Apery sequence `A_n = ∑_{k=0}^n C(n, k)^2 C(n + k, k)^2`. -/
def aperyA (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), (aperyCoeff n k : ℚ)

/-- Inner alternating sum in `B_n`, `-∑_{m=1}^k (-1)^m / (2 m^3 C(n, m) C(n + m, m))`. -/
def aperyS (n k : ℕ) : ℚ :=
  -∑ m ∈ Finset.Icc 1 k,
    (-1 : ℚ) ^ m / (2 * (m : ℚ) ^ 3 * (n.choose m : ℚ) * ((n + m).choose m : ℚ))

/-- Apery sequence `B_n` (`0` at `n = 0`, matching `Bn` for all `n ≥ 1`). -/
def aperyB (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), (aperyCoeff n k : ℚ) * (harmonic3 n + aperyS n k)

/-- Apery's 3-term recurrence at index `n` (with `n^3 * u(n - 1) = 0` at `n = 0`). -/
def aperyRecAt (u : ℕ → ℚ) (n : ℕ) : Prop :=
  ((n : ℚ) + 1) ^ 3 * u (n + 1) -
      (34 * (n : ℚ) ^ 3 + 51 * (n : ℚ) ^ 2 + 27 * (n : ℚ) + 5) * u n +
      (n : ℚ) ^ 3 * u (n - 1) = 0

/-- `d_n = lcm[1, ..., n]` (`1` at `n = 0`). -/
def lcmUpTo (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm id

/-- Euler operator `D = X d/dX` on `ℚ⟦X⟧`. -/
noncomputable def eulerD (f : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.X * PowerSeries.derivative ℚ f

/-- Shifted Euler operator `D + 1` on `ℚ⟦X⟧`. -/
noncomputable def eulerD1 (f : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  eulerD f + f

/-- Differential operator `P = D^3 - X(34 D^3 + 51 D^2 + 27 D + 5) + X^2 (D + 1)^3`. -/
noncomputable def opP (f : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  eulerD (eulerD (eulerD f)) -
    PowerSeries.X * (34 • eulerD (eulerD (eulerD f)) + 51 • eulerD (eulerD f) +
      27 • eulerD f + 5 • f) +
    PowerSeries.X ^ 2 * eulerD1 (eulerD1 (eulerD1 f))

/-- Differential operator `Q = D^4 - X(34 D^3 + 51 D^2 + 27 D + 5) + X^2 (D + 1)^2`. -/
noncomputable def opQ (f : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  eulerD (eulerD (eulerD (eulerD f))) -
    PowerSeries.X * (34 • eulerD (eulerD (eulerD f)) + 51 • eulerD (eulerD f) +
      27 • eulerD f + 5 • f) +
    PowerSeries.X ^ 2 * eulerD1 (eulerD1 f)

/-- Ordinary generating function `A(X) = ∑ A_n X^n`. -/
noncomputable def gfA : ℚ⟦X⟧ := PowerSeries.mk aperyA

/-- Ordinary generating function `B(X) = ∑ B_n X^n`. -/
noncomputable def gfB : ℚ⟦X⟧ := PowerSeries.mk aperyB

/-- Exponential generating function `α(X) = ∑ (A_n / n!) X^n`. -/
noncomputable def egfA : ℚ⟦X⟧ := PowerSeries.mk fun n => aperyA n / (n.factorial : ℚ)

/-- Exponential generating function `β(X) = ∑ (B_n / n!) X^n`. -/
noncomputable def egfB : ℚ⟦X⟧ := PowerSeries.mk fun n => aperyB n / (n.factorial : ℚ)

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      (hxi n).natDegree = 2 * n + 1 ∧
      (hxi n).coeff (2 * n + 1) = ((2 * n - 1).doubleFactorial : ℤ) ∧
      3 * (hxi n).coeff (2 * n) = -((2 * n + 1).doubleFactorial : ℤ) ∧
      (hxi n).coeff (n + 1) = (-1) ^ n * (n.factorial : ℤ) ∧
      (∀ k ≤ n, (hxi n).coeff k = 0) ∧
      (2 ≤ n → (hxi n).coeff (n + 2) =
        -((n + 1) * (hxi (n - 1)).coeff (n + 1) + (-1) ^ n * (n.factorial : ℤ)))) ∧
    (∀ n : ℕ, 1 ≤ n → (hxi n).eval 0 = 0 ∧ (hxi n).eval 1 = 0) ∧
    (∀ n k : ℕ, (hxi (n + 1)).coeff (k + 2) =
      (k : ℤ) * (hxi n).coeff k - ((k : ℤ) + 1) * (hxi n).coeff (k + 1)) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((hxi n).coeff (n + 2) : ℚ) =
        (-1 : ℚ) ^ (n - 1) * ((n + 1).factorial : ℚ) * (harmonic (n + 1) - 1)) ∧
    (aperyA 0 = 1 ∧ aperyA 1 = 5 ∧ aperyB 0 = 0 ∧ aperyB 1 = 6) ∧
    (∀ n : ℕ, 1 ≤ n → aperyRecAt aperyA n ∧ aperyRecAt aperyB n) ∧
    (∀ n : ℕ, aperyA n * aperyB (n + 1) - aperyA (n + 1) * aperyB n = 6 / ((n : ℚ) + 1) ^ 3) ∧
    (∀ n : ℕ, aperyB n / aperyA n =
      6 * ∑ k ∈ Finset.range n, 1 / (((k : ℚ) + 1) ^ 3 * aperyA k * aperyA (k + 1))) ∧
    StrictMono (fun n => aperyB n / aperyA n) ∧
    (∀ u : ℕ → ℚ, (∀ n : ℕ, 1 ≤ n → aperyRecAt u n) →
      ∀ n : ℕ, u n = u 0 * aperyA n + ((u 1 - 5 * u 0) / 6) * aperyB n) ∧
    (∀ u : ℕ → ℚ, (∀ n : ℕ, aperyRecAt u n) → ∀ n : ℕ, u n = u 0 * aperyA n) ∧
    (∀ n : ℕ, ∃ z : ℤ, (lcmUpTo n : ℚ) ^ 3 * aperyB n = (z : ℚ)) ∧
    (opP gfA = 0 ∧ opQ egfA = 0 ∧ opP gfB = 6 • PowerSeries.X ∧ opQ egfB = 6 • PowerSeries.X) ∧
    (∀ r : ℝ, 0 < r →
      (∃ ε : ℝ, 0 < ε ∧
        {pq : ℕ × ℕ | 0 < pq.1 ∧ 0 < pq.2 ∧ Nat.Coprime pq.1 pq.2 ∧
          0 < |r - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
          |r - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / (pq.2 : ℝ) ^ (1 + ε)}.Infinite) →
      Irrational r) := by
  sorry

end OMA.S_arxiv_2501_00716_c2
