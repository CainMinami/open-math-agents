import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R2.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R2.H1
-- Credit: @Zauberio

/-!
# Complement-Ciphertext Tighter-Advantage IND-CPA Reduction (`R1.H2.R3.H1.R2.H1.R2.H1.R2`)

Reduces `1 / (n + 1)` bijective 1-bit IND-CPA security to `1 / (2 * (n + 1))` bijective 1-bit
IND-CPA security (`H1`) under entrywise ciphertext complementation `E'(b, s) := (E (b, s)).map (!·)`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R2_H1_R2

open ComplexityTheory
open scoped BigOperators

/-- Half-advantage (`< 1 / (2 * (n + 1))`) bijective 1-bit IND-CPA encryption. -/
def H1 : Prop :=
  ∃ E : Bool × List Bool → List Bool,
    IsPolyTime E ∧ Function.Injective E ∧ (∀ b s, (E (b, s)).length = s.length + 1) ∧
    ∀ D : List Bool × List Bool → Bool, IsPolyTime D → ∃ n : ℕ,
      ∀ r : List Bool, r.length ≤ n + 1 →
        (𝔼 s : Fin n → Bool, if D (E (false, List.ofFn s), r) then (1 : ℚ) else 0) -
        (𝔼 s : Fin n → Bool, if D (E (true, List.ofFn s), r) then (1 : ℚ) else 0) <
          1 / (2 * ((n : ℚ) + 1))

/-- Polynomial-time closure of bitwise complementation on `E` and `D`. -/
def H2 : Prop :=
  (∀ E : Bool × List Bool → List Bool, IsPolyTime E →
    IsPolyTime (fun p : Bool × List Bool => (E p).map (!·))) ∧
  (∀ D : List Bool × List Bool → Bool, IsPolyTime D →
    IsPolyTime (fun p : List Bool × List Bool => D (p.1.map (!·), p.2)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R2.H1 := by
  rintro ⟨E, hE, hEinj, hElen, hEsec⟩ ⟨hNegE, hNegD⟩
  have hinv : ∀ l : List Bool, (l.map (!·)).map (!·) = l := by
    intro l; induction l with | nil => rfl | cons b t ih => cases b <;> simp [ih]
  refine ⟨fun p => (E p).map (!·), hNegE E hE, ?_, fun b s => by simp [hElen], fun D hD => ?_⟩
  · intro p₁ p₂ h
    apply hEinj
    have h1 := congrArg (List.map (!·)) h
    simpa only [hinv] using h1
  · obtain ⟨n, hn⟩ := hEsec (fun p => D (p.1.map (!·), p.2)) (hNegD D hD)
    refine ⟨n, fun r hr => ?_⟩
    have h1 := hn r hr
    have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    have hle : (1 : ℚ) / (2 * ((n : ℚ) + 1)) ≤ 1 / ((n : ℚ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) hpos]; linarith
    linarith

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R2_H1_R2
