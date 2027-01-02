import OMAReductions.R_mo_183111_R1
import Mathlib

/-!
# Splitting step `mo-183111.R1.H2` at `k = 2000`

Source: https://mathoverflow.net/q/183111

Step `mo-183111.R1.H2` asks that `3^k` has a decimal digit `0` for every `k ≥ 69` in the listed residue
classes mod `500`. The range `69 ≤ k < 2000` is a finite kernel computation over all exponents: the
kernel finds a zero among the lowest 90 positions below the leading digit (position 81 is the
deepest needed). It is proved in this file as `H1_holds`. The tail `k ≥ 2000` is the open part `H2`.
-/

namespace OMA.R_mo_183111_R1_H2_R1

/-- A zero digit at a position below the leading digit. -/
lemma digit {n i : ℕ} (lo : 10 ^ i ≤ n) (zero : n / 10 ^ i % 10 = 0) :
    0 ∈ Nat.digits 10 n := by
  have h : i < (Nat.digits 10 n).length := by
    by_contra! small
    exact not_lt.mpr lo ((Nat.digits_length_le_iff (by decide : 1 < 10) n).mp small)
  have e := Nat.getD_digits n i (by decide : 2 ≤ 10)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, zero] at e
  change (Nat.digits 10 n)[i] = 0 at e
  rw [← e]
  exact List.getElem_mem h

set_option maxHeartbeats 1000000 in
/-- The kernel table of zero digits. -/
lemma table : ∀ k < 1931, ∃ i < 90, 10 ^ i ≤ 3 ^ (k + 69) ∧ 3 ^ (k + 69) / 10 ^ i % 10 = 0 := by
  set_option maxRecDepth 100000 in decide +kernel

/-- The finite range `69 ≤ k < 2000`. -/
def H1 : Prop := ∀ k : ℕ, 69 ≤ k → k < 2000 → k % 500 ∈ ([133, 134, 136, 137, 143, 144, 145, 146, 147, 148, 150, 151, 152, 153, 154, 156, 158, 164, 165,
    166, 167, 168, 169, 170, 171, 172, 173, 174, 176, 177, 178, 179, 183, 184, 186, 187, 188, 189,
    190, 191, 193, 194, 196, 197, 198, 199, 205, 206, 209, 211, 212, 213, 214, 217, 218, 219, 223,
    225, 226, 227, 228, 229, 231, 232, 233, 234, 236, 237, 239, 243, 244, 246, 247, 248, 250, 251,
    252, 253, 254, 256, 257] : List ℕ) →
  0 ∈ Nat.digits 10 (3 ^ k)

/-- The tail `k ≥ 2000`. -/
def H2 : Prop := ∀ k : ℕ, 2000 ≤ k → k % 500 ∈ ([133, 134, 136, 137, 143, 144, 145, 146, 147, 148, 150, 151, 152, 153, 154, 156, 158, 164, 165,
    166, 167, 168, 169, 170, 171, 172, 173, 174, 176, 177, 178, 179, 183, 184, 186, 187, 188, 189,
    190, 191, 193, 194, 196, 197, 198, 199, 205, 206, 209, 211, 212, 213, 214, 217, 218, 219, 223,
    225, 226, 227, 228, 229, 231, 232, 233, 234, 236, 237, 239, 243, 244, 246, 247, 248, 250, 251,
    252, 253, 254, 256, 257] : List ℕ) →
  0 ∈ Nat.digits 10 (3 ^ k)

theorem H1_holds : H1 := by
  intro k h1 h2 _
  obtain ⟨i, -, lo, zero⟩ := table (k - 69) (by omega)
  rw [show k - 69 + 69 = k by omega] at lo zero
  exact digit lo zero

theorem main : H1 → H2 → OMA.R_mo_183111_R1.H2 := by
  intro h1 h2 k hk hc
  by_cases hlt : k < 2000
  · exact h1 k hk hlt hc
  · exact h2 k (by omega) hc

end OMA.R_mo_183111_R1_H2_R1
