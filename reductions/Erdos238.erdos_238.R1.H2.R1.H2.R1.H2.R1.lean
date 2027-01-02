import OMAReductions.R_Erdos238_erdos_238_R1_H2_R1_H2_R1

-- Reduction Erdos238.erdos_238.R1.H2.R1.H2.R1.H2.R1 of step Erdos238.erdos_238.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh

open Filter Finset
open scoped Classical

namespace OMA.R_Erdos238_erdos_238_R1_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos238_erdos_238_R1_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (a c b : ℕ), a % 2 = 0 → 0 < a → 0 < c → 0 < b →
  ∀ k : ℕ, ∀ᶠ N : ℕ in atTop,
    let W := (Nat.log 2 (N + 1) + 1)^2
    let U := Ico (N / 2) (N - min (N / 4) (a * W))
    let L := W / b + 1
    let hit (i u : ℕ) := ∃ p : ℕ, p ∈ Ico (u + i * L) (u + (i + 1) * L) ∧
      p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ q - p ≤ c
    letI : DecidablePred (hit k) := fun _ => Classical.propDecidable _
    let S := @Finset.filter ℕ (fun u => ∀ i < k, ¬ hit i u) (fun _ => Classical.propDecidable _) U
    4 * (S.filter (hit k)).card * U.card ≤
      S.card * (4 * (U.filter (hit k)).card + U.card)

/-- Second half. -/
def H2 : Prop :=
  ∀ (a c b : ℕ), a % 2 ≠ 0 → 0 < a → 0 < c → 0 < b →
  ∀ k : ℕ, ∀ᶠ N : ℕ in atTop,
    let W := (Nat.log 2 (N + 1) + 1)^2
    let U := Ico (N / 2) (N - min (N / 4) (a * W))
    let L := W / b + 1
    let hit (i u : ℕ) := ∃ p : ℕ, p ∈ Ico (u + i * L) (u + (i + 1) * L) ∧
      p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ q - p ≤ c
    letI : DecidablePred (hit k) := fun _ => Classical.propDecidable _
    let S := @Finset.filter ℕ (fun u => ∀ i < k, ¬ hit i u) (fun _ => Classical.propDecidable _) U
    4 * (S.filter (hit k)).card * U.card ≤
      S.card * (4 * (U.filter (hit k)).card + U.card)

theorem main : H1 → H2 →
    OMA.R_Erdos238_erdos_238_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a c b
  by_cases hc : a % 2 = 0
  · exact @h1 a c b hc
  · exact @h2 a c b hc

end OMA.R_Erdos238_erdos_238_R1_H2_R1_H2_R1_H2_R1
