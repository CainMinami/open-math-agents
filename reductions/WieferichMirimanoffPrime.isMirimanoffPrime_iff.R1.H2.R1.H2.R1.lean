import OMAReductions.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H2_R1

/-!
# Half-Order Parity Split (`Even e` with Forced `p ≡ 1 (mod 4)` vs. `Odd e`, `33 ≤ e`) for `WieferichMirimanoffPrime.isMirimanoffPrime_iff.R1.H2.R1.H2`

Splits the even-order Mirimanoff branch `OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H2_R1.H2`
by the parity of the half-order `e`:
- `H1`: `Even e` (`32 ≤ e`), where `4 ∣ 2 * e ∣ p - 1` unconditionally forces `p % 4 = 1`;
- `H2`: `Odd e` (`33 ≤ e`).
-/

namespace OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H2_R1_H2_R1

/-- Even half-order branch (`Even e`, `32 ≤ e`, forcing `p ≡ 1 (mod 4)`). -/
def H1 : Prop :=
  ∀ p e : ℕ, 970000000000000 ≤ p → p.Prime → p % 4 = 1 →
    orderOf (3 : ZMod p) = 2 * e → 32 ≤ e → Even e → 2 * e ∣ p - 1 →
    p ^ 2 ∣ 3 ^ e + 1 → False

/-- Odd half-order branch (`Odd e`, `33 ≤ e`). -/
def H2 : Prop :=
  ∀ p e : ℕ, 970000000000000 ≤ p → p.Prime →
    orderOf (3 : ZMod p) = 2 * e → 33 ≤ e → Odd e → 2 * e ∣ p - 1 →
    p ^ 2 ∣ 3 ^ e + 1 → False

theorem main : H1 → H2 → OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H2_R1.H2 := by
  intro hev hodd p e hp hprime hord he32 hdvd hmir
  rcases Nat.even_or_odd e with he | ho
  · obtain ⟨m, hm⟩ := he
    have h4 : 4 ∣ p - 1 := dvd_trans ⟨m, by omega⟩ hdvd
    obtain ⟨q, hq⟩ := h4
    have hp4 : p % 4 = 1 := by omega
    exact hev p e hp hprime hp4 hord he32 ⟨m, hm⟩ hdvd hmir
  · have he33 : 33 ≤ e := by
      rcases ho with ⟨m, rfl⟩
      omega
    exact hodd p e hp hprime hord he33 ho hdvd hmir

end OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H2_R1_H2_R1
