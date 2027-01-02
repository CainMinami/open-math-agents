import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2
import Mathlib.Algebra.Order.BigOperators.Expect

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1
-- HILL-style Rényi-2 (collision-entropy) pseudoentropy to 1-bit-stretch PRG via
-- the L₂-to-total-variation Cauchy-Schwarz bound.

/-!
# From Rényi-2 pseudoentropy to a 1-bit-stretch PRG

Suppose a polynomial-time length-expanding generator `G` (`|G s| = |s| + 1`) is
computationally indistinguishable (within advantage `< 1 / (4 * (n + 1))` against
deterministic tests with linear advice `|r| ≤ n + 1`) from a family of probability
distributions `p_n` on `{0,1}^{n+1}` whose collision probability satisfies
`∑_y p_n(y)^2 ≤ (1 + 1 / (4 * (n + 1)^2)) / 2^(n + 1)` (high Rényi-2 entropy).
By `H2` (the Cauchy-Schwarz L₂-to-total-variation inequality), every boolean test
distinguishes `p_n` from the uniform distribution `U_{n+1}` by at most
`1 / (4 * (n + 1))`. Combining the computational and statistical bounds by the
triangle inequality gives PRG distinguishing advantage `< 1 / (2 * (n + 1))`.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R3
open ComplexityTheory Finset
open scoped BigOperators

/-- Computational indistinguishability from a high-Rényi-2-entropy distribution. -/
def H1 : Prop :=
  ∃ (G : List Bool → List Bool) (p : ∀ n : ℕ, (Fin (n + 1) → Bool) → ℚ),
    IsPolyTime G ∧ (∀ s, (G s).length = s.length + 1) ∧
    (∀ n y, 0 ≤ p n y) ∧
    (∀ n, (∑ y : Fin (n + 1) → Bool, p n y) = 1) ∧
    (∀ n, (∑ y : Fin (n + 1) → Bool, (p n y) ^ 2) ≤
      (1 + (1 / (2 * ((n : ℚ) + 1))) ^ 2) / 2 ^ (n + 1)) ∧
    ∀ D : List Bool × List Bool → Bool, IsPolyTime D → ∃ n : ℕ,
      ∀ r : List Bool, r.length ≤ n + 1 →
        (𝔼 s : Fin n → Bool, if D (G (List.ofFn s), r) then (1 : ℚ) else 0) -
        (∑ y : Fin (n + 1) → Bool, if D (List.ofFn y, r) then p n y else 0) <
          1 / (4 * ((n : ℚ) + 1))

/-- Cauchy-Schwarz L₂-to-total-variation bound: excess collision probability `ε^2 / 2^m`
bounds the distinguishing advantage of any boolean test from uniform by `ε / 2`. -/
def H2 : Prop :=
  ∀ (m : ℕ) (p : (Fin m → Bool) → ℚ) (ε : ℚ) (T : (Fin m → Bool) → Bool),
    0 ≤ ε → (∀ y, 0 ≤ p y) → (∑ y : Fin m → Bool, p y) = 1 →
    (∑ y : Fin m → Bool, (p y) ^ 2) ≤ (1 + ε ^ 2) / 2 ^ m →
    |(∑ y : Fin m → Bool, if T y then p y else 0) -
      (𝔼 x : Fin m → Bool, if T x then (1 : ℚ) else 0)| ≤ ε / 2

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2.H1 := by
  rintro ⟨G, p, hG, hlen, hp_nonneg, hp_sum, hp_coll, hind⟩ hL2TV
  refine ⟨G, hG, hlen, ?_⟩
  intro D hD
  obtain ⟨n, hn⟩ := hind D hD
  refine ⟨n, ?_⟩
  intro r hr
  have hcomp := hn r hr
  have hε_nonneg : (0 : ℚ) ≤ 1 / (2 * ((n : ℚ) + 1)) := by positivity
  have hstat := hL2TV (n + 1) (p n) (1 / (2 * ((n : ℚ) + 1)))
    (fun y => D (List.ofFn y, r)) hε_nonneg (hp_nonneg n) (hp_sum n) (hp_coll n)
  have hstat_le :
      (∑ y : Fin (n + 1) → Bool, if D (List.ofFn y, r) then p n y else 0) -
      (𝔼 x : Fin (n + 1) → Bool, if D (List.ofFn x, r) then (1 : ℚ) else 0) ≤
        1 / (4 * ((n : ℚ) + 1)) := by
    have h1 := (abs_le.mp hstat).2
    have h2 : (1 / (2 * ((n : ℚ) + 1))) / 2 = 1 / (4 * ((n : ℚ) + 1)) := by
      have hpos : (n : ℚ) + 1 ≠ 0 := by positivity
      field_simp
      norm_num
    linarith
  have hsum_eps : 1 / (4 * ((n : ℚ) + 1)) + 1 / (4 * ((n : ℚ) + 1)) = 1 / (2 * ((n : ℚ) + 1)) := by
    have hpos : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  linarith

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R3
