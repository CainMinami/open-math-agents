import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R2.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R2.H1
-- Credit: @Zauberio

/-!
# Super-Linear IND-CPA Security + Bit-Reversed Ciphertext (`R1.H2.R3.H1.R2.H1.R2.H1.R1`)

Reduces `1 / (n + 1)` bijective 1-bit IND-CPA security (`R1.H2.R3.H1.R2.H1.R2.H1`) to quadratic
`1 / (n + 1)^2` bijective 1-bit IND-CPA security (`H1`) under ciphertext bit-reversal
`E'(b, s) := (E (b, s)).reverse`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R2_H1_R1

open ComplexityTheory
open scoped BigOperators

/-- Quadratic-advantage (`< 1 / (n + 1)^2`) bijective 1-bit IND-CPA encryption. -/
def H1 : Prop :=
  ∃ E : Bool × List Bool → List Bool,
    IsPolyTime E ∧ Function.Injective E ∧ (∀ b s, (E (b, s)).length = s.length + 1) ∧
    ∀ D : List Bool × List Bool → Bool, IsPolyTime D → ∃ n : ℕ,
      ∀ r : List Bool, r.length ≤ n + 1 →
        (𝔼 s : Fin n → Bool, if D (E (false, List.ofFn s), r) then (1 : ℚ) else 0) -
        (𝔼 s : Fin n → Bool, if D (E (true, List.ofFn s), r) then (1 : ℚ) else 0) <
          1 / ((n : ℚ) + 1) ^ 2

/-- Polynomial-time closure of reversing ciphertexts in `E` and `D`. -/
def H2 : Prop :=
  (∀ E : Bool × List Bool → List Bool, IsPolyTime E →
    IsPolyTime (fun p : Bool × List Bool => (E p).reverse)) ∧
  (∀ D : List Bool × List Bool → Bool, IsPolyTime D →
    IsPolyTime (fun p : List Bool × List Bool => D (p.1.reverse, p.2)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R2.H1 := by
  rintro ⟨E, hE, hEinj, hElen, hEsec⟩ ⟨hRevE, hRevD⟩
  refine ⟨fun p => (E p).reverse, hRevE E hE, ?_, fun b s => by simp [hElen], fun D hD => ?_⟩
  · intro p₁ p₂ h; exact hEinj (List.reverse_injective h)
  · obtain ⟨n, hn⟩ := hEsec (fun p => D (p.1.reverse, p.2)) (hRevD D hD)
    refine ⟨n, fun r hr => ?_⟩
    have h1 := hn r hr
    have hle : (1 : ℚ) / ((n : ℚ) + 1) ^ 2 ≤ 1 / ((n : ℚ) + 1) := by
      have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
      have hge1 : (1 : ℚ) ≤ (n : ℚ) + 1 := by linarith [Nat.cast_nonneg (α := ℚ) n]
      rw [div_le_div_iff₀ (by positivity) hpos]
      nlinarith
    linarith

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R2_H1_R1
