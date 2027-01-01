import OMAReductions.R_mo_301662_R2_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (600, 1200] at d = 900.
-/

namespace OMA.R_mo_301662_R2_H2_R1_H2_R1_H2_R1_H1_R1

open Real

def H1 : Prop :=
  ∀ d u v k : ℕ, 600 < d → d ≤ 900 → 3 ≤ d → 2 ≤ u → u < v → v < 2 * u → u.Coprime v →
    0 < k → 4 * k < d ^ 2 → 11 ≤ d * u → d * v ≤ 4 ^ ((d ^ 2 + k-1)/k) + 3 * ((d ^ 2 + k-1)/k) ^ 2 →
    2 * log (d * u : ℕ) * (log ((v : ℝ)/u)) ^ 2 ≤ 1 →
    2 * log (d * u : ℕ) ≤ ((u : ℝ) + 1) ^ 2 →
    Nat.primeCounting ((d * u) ^ 2) = k * u ^ 2 →
    Nat.primeCounting ((d * v) ^ 2) = k * v ^ 2 → False

def H2 : Prop :=
  ∀ d u v k : ℕ, 900 < d → d ≤ 1200 → 3 ≤ d → 2 ≤ u → u < v → v < 2 * u → u.Coprime v →
    0 < k → 4 * k < d ^ 2 → 11 ≤ d * u → d * v ≤ 4 ^ ((d ^ 2 + k-1)/k) + 3 * ((d ^ 2 + k-1)/k) ^ 2 →
    2 * log (d * u : ℕ) * (log ((v : ℝ)/u)) ^ 2 ≤ 1 →
    2 * log (d * u : ℕ) ≤ ((u : ℝ) + 1) ^ 2 →
    Nat.primeCounting ((d * u) ^ 2) = k * u ^ 2 →
    Nat.primeCounting ((d * v) ^ 2) = k * v ^ 2 → False

theorem main : H1 → H2 → OMA.R_mo_301662_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d u v k hlo hhi
  by_cases h : d ≤ 900
  · exact h1 d u v k hlo h
  · exact h2 d u v k (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_301662_R2_H2_R1_H2_R1_H2_R1_H1_R1
