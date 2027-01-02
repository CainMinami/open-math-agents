-- corrects: mo-472503
import Mathlib

/-!
Hartle-Hawking state as a universal maximum entropy weight on the observer algebra,
https://mathoverflow.net/questions/472503
Credit: @pankajarm
This is a partial answer: `main` gives counterexamples to the implication "faithful normal reference state ⇒ type II" of
the third question, namely the type `I_n` factors `Mₙ(ℂ)`, `n ≥ 1` (noncommutative for `n ≥ 2`). The first question,
infinite-dimensional algebras, non-normalizable weights and the `II₁`/`II_∞` distinction are not covered.
It extends the earlier edition of this problem, which treats the commutative diagonal algebra; the idea (maximum entropy
trace plus a minimal projection) is taken from there. Proved for `Mₙ(ℂ)`: the centre is `ℂ·1`; `τ(A) = tr(A)/n` is a
faithful normalized tracial state, with density matrix `1/n`; for every density matrix `ρ`, with von Neumann entropy
`S(ρ) = -tr(ρ log ρ)` and relative entropy `D(ρ|σ) = tr(ρ (log ρ - log σ))`, one has `S(1/n) = log n`,
`S(ρ) - log n = -D(ρ|1/n)` (the formula of the question, up to the constant `log n`), `S(ρ) ≤ log n`, and equality only
for `ρ = 1/n`; and `Mₙ(ℂ)` has a nonzero minimal projection, which no type II algebra has. So a faithful normal state
that is the unique maximum entropy state does not force type II. That type II algebras have no minimal projection is
standard and is not formalised.
-/

open scoped ComplexOrder Matrix

namespace OMA.S_mo_472503_c2

/-- The normalized trace on `n × n` complex matrices. -/
noncomputable def τ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : ℂ := A.trace / n

/-- `P` is an (orthogonal) projection. -/
def IsProj {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) : Prop := Pᴴ = P ∧ P * P = P

/-- Density matrices: positive semidefinite with trace one. -/
def IsDensity {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- The maximally mixed density matrix `1/n`. -/
noncomputable def mixed (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := (n : ℂ)⁻¹ • 1

/-- Von Neumann entropy `S(ρ) = -tr(ρ log ρ)`; `log` is the continuous functional calculus, with `log 0 = 0`. -/
noncomputable def S {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) : ℝ := -(ρ * cfc Real.log ρ).trace.re

/-- Relative entropy `D(ρ|σ) = tr(ρ (log ρ - log σ))`, used here only for invertible `σ`. -/
noncomputable def D {n : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace.re

theorem main :
    ∀ n : ℕ, 0 < n →
      (∀ A : Matrix (Fin n) (Fin n) ℂ, (∀ B, A * B = B * A) → ∃ c : ℂ, A = c • 1) ∧
      (τ n 1 = 1 ∧ (∀ A B : Matrix (Fin n) (Fin n) ℂ, τ n (A * B) = τ n (B * A)) ∧
        (∀ A : Matrix (Fin n) (Fin n) ℂ, 0 ≤ τ n (Aᴴ * A)) ∧
        (∀ A : Matrix (Fin n) (Fin n) ℂ, τ n (Aᴴ * A) = 0 → A = 0)) ∧
      (IsDensity (mixed n) ∧ (∀ A, τ n A = (mixed n * A).trace) ∧ S (mixed n) = Real.log n) ∧
      (∀ ρ : Matrix (Fin n) (Fin n) ℂ, IsDensity ρ →
        S ρ - Real.log n = -D ρ (mixed n) ∧ S ρ ≤ Real.log n ∧ (S ρ = Real.log n → ρ = mixed n)) ∧
      ∃ E : Matrix (Fin n) (Fin n) ℂ, IsProj E ∧ E ≠ 0 ∧
        ∀ P, IsProj P → P * E = P → P = 0 ∨ P = E := by sorry

end OMA.S_mo_472503_c2
