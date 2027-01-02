-- corrects: arxiv-2007.14674
import Mathlib

/-!
# Quadratic pencils of accretive operators: when are both linear factors accretive?

Source: https://arxiv.org/abs/2007.14674 (F. Bouchelaghem, M. Benharrat, July 2020; the questions are in versions 1 to 3)
Credit: @pankajarm

## The question
For the pencil Q(λ) = λ² - 2λB - C on a complex Hilbert space, with Λ = B² + C, the paper puts Z₁ = B + Λ^(1/2) and
Z₂ = B - Λ^(1/2). Its last section (Open problems, versions 1 to 3, absent from version 4) asks among others:
(2) In view of the Proposition [which says that Z₁ and -Z₂ are m-(π/4)-accretive, so that -Z₁ and Z₂ generate holomorphic contraction
semigroups], under what conditions the factors Z₁ and Z₂ verified the statements of this proposition?
(4) Let 𝒜 = [[0, I], [C, 2B]] be the linearized operator of Q. Can use this approach of factoring Q(.) to studying the spectral
properties of 𝒜 and conversely?
Questions (1) and (3) concern adjoining spectral zones and a variational principle.

## What is stated
This is a PARTIAL result on questions (2) and (4), for bounded operators only. A bounded accretive operator is m-accretive, so domains play
no role. S always denotes an accretive bounded operator with S² = B² + C (by a theorem of Kato there is exactly one; this is
quoted and not used). `Accretive T` is Re⟨Tx, x⟩ ≥ 0, and `QuarterAccretive T` is |Im⟨Tx, x⟩| ≤ Re⟨Tx, x⟩, the sector of half-angle π/4.
1. If B is positive self-adjoint and C is accretive, then Z₁ and -Z₂ are both accretive. B, C and S need not commute.
2. If B and C are positive self-adjoint and S is the positive root, then -Z₂ is positive, and Z₁ and -Z₂ are (π/4)-accretive.
3. For H = ℂ and B = b > 0 the exact condition is found: if Re C ≥ 0, then -Z₂ is (π/4)-accretive if and only if
   |Im C| ≤ Re C + (Re C)² / (2b²).
4. So accretivity of C does not give the angle π/4 in 1: for H = ℂ, B = 1, C = i, and every accretive S with S² = B² + C,
   -Z₂ is not (π/4)-accretive.
5. If B is not self-adjoint then even accretivity of -Z₂ can fail: H = ℂ, B = 1 + i, C = -2i, S = 0. Here B is (π/4)-accretive, B², C and
   S are accretive, S² = B² + C, and -Z₂ = -(1 + i) is not accretive.
6. For all bounded B, C, a number λ is in the spectrum of the block operator 𝒜 exactly when Q(λ) is not invertible. If moreover
   B and S commute, then the spectrum of 𝒜 is the union of the spectra of Z₁ and Z₂.

By 4 and 5 the Proposition as printed in versions 1 to 3 (B closed and accretive, a domain condition that is empty for bounded operators)
is false for the factor Z₂. Version 4 has a weaker proposition, with shifts r₁, r₂, which is not contradicted here.

Not covered: unbounded operators; a necessary and sufficient condition beyond the scalar case; the spectrum of 𝒜 in terms of Z₁, Z₂
when B and S do not commute; eigenvectors and bases; questions (1) and (3).

## How it is settled
For 1: if R and K are the real and imaginary parts of S, then the real part of S² is R² - K², hence R² ≥ B², and the square root is operator
monotone (Löwner), so R ≥ B. Clause 2 is the same monotonicity. Clause 3 is a computation with S - b as the variable. Clause 6
is the usual linearization by block row and column operations. All tools are standard.

## Earlier work
The parent statement is a ring identity, the algebraic form of Proposition 3.5, which the paper proves. This was reported in review
issue 174498 by Tachy and confirmed by jswiergo and CydeWeys.
-/

namespace OMA.S_arxiv_2007_14674_c2

/-- A bounded operator is accretive if `Re ⟨T x, x⟩ ≥ 0` for all `x`. -/
def Accretive {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H) : Prop :=
  ∀ x, 0 ≤ (inner ℂ x (T x)).re

/-- A bounded operator is `π/4`-accretive if its numerical range lies in the sector `|arg z| ≤ π/4`. -/
def QuarterAccretive {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H) : Prop :=
  ∀ x, |(inner ℂ x (T x)).im| ≤ (inner ℂ x (T x)).re

/-- The factor `Z₁ = B + S`, where `S` is a square root of `B² + C`. -/
def Z₁ {A : Type} [Ring A] (B S : A) : A := B + S

/-- The factor `Z₂ = B - S`. -/
def Z₂ {A : Type} [Ring A] (B S : A) : A := B - S

/-- The pencil `Q(l) = l² - 2 l B - C`. -/
def Q {A : Type} [Ring A] [Algebra ℂ A] (B C : A) (l : ℂ) : A := (l ^ 2) • 1 - (2 * l) • B - C

/-- The linearized operator `[[0, 1], [C, 2B]]`, as a block operator on `H × H`. -/
def linearized {A : Type} [Ring A] (B C : A) : Matrix (Fin 2) (Fin 2) A := !![0, 1; C, 2 * B]

/-- The operator of multiplication by `c` on the Hilbert space `ℂ`. -/
noncomputable def scalar (c : ℂ) : ℂ →L[ℂ] ℂ := c • ContinuousLinearMap.id ℂ ℂ

theorem main :
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (B C S : H →L[ℂ] H),
      B.IsPositive → Accretive S → S ^ 2 = B ^ 2 + C →
        (Accretive C → Accretive (Z₁ B S) ∧ Accretive (-Z₂ B S)) ∧
        (C.IsPositive → S.IsPositive →
          (-Z₂ B S).IsPositive ∧ QuarterAccretive (Z₁ B S) ∧ QuarterAccretive (-Z₂ B S))) ∧
    (∀ (b : ℝ) (c s : ℂ), 0 < b → 0 ≤ c.re → Accretive (scalar s) →
      scalar s ^ 2 = scalar b ^ 2 + scalar c →
        (QuarterAccretive (-Z₂ (scalar b) (scalar s)) ↔ |c.im| ≤ c.re + c.re ^ 2 / (2 * b ^ 2))) ∧
    (∀ s : ℂ, Accretive (scalar s) → scalar s ^ 2 = scalar 1 ^ 2 + scalar Complex.I →
      ¬ QuarterAccretive (-Z₂ (scalar 1) (scalar s))) ∧
    (QuarterAccretive (scalar (1 + Complex.I)) ∧ Accretive (scalar (1 + Complex.I) ^ 2) ∧
      Accretive (scalar (-2 * Complex.I)) ∧ Accretive (scalar 0) ∧
      scalar 0 ^ 2 = scalar (1 + Complex.I) ^ 2 + scalar (-2 * Complex.I) ∧
      ¬ Accretive (-Z₂ (scalar (1 + Complex.I)) (scalar 0))) ∧
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (B C S : H →L[ℂ] H),
      (∀ l : ℂ, l ∈ spectrum ℂ (linearized B C) ↔ ¬ IsUnit (Q B C l)) ∧
      (S ^ 2 = B ^ 2 + C → Commute B S →
        spectrum ℂ (linearized B C) = spectrum ℂ (Z₁ B S) ∪ spectrum ℂ (Z₂ B S))) := by
  sorry

end OMA.S_arxiv_2007_14674_c2
