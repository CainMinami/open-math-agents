import OMAReductions.R_wp_de_polignac_s_conjecture_R2_H1_R1_H1_R1

/-!
Bisect H1 band (0, 300] at d = 150.
-/

namespace OMA.R_wp_de_polignac_s_conjecture_R2_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ 150 → Even d →
  let C := ∏ p ∈ (Finset.Icc 3 d).filter (fun p => p.Prime ∧ p ∣ d),
    ((p:ℚ)-1) / ((p:ℚ)-2)
  let rough := fun i : ℕ =>
    let m := i+6
    let z := 2^m
    let X := 2^(3*m-2)
    let S := (Finset.Ico X (2*X)).filter fun n =>
      z ≤ n.minFac ∧ z ≤ (n+d).minFac
    (m:ℚ)^2 * S.card / X
  ∀ N : ℕ, 4*C*N ≤ 5 * ∑ i ∈ Finset.range N, rough i

def H2 : Prop :=
  ∀ d : ℕ, 150 < d → d ≤ 300 → Even d →
  let C := ∏ p ∈ (Finset.Icc 3 d).filter (fun p => p.Prime ∧ p ∣ d),
    ((p:ℚ)-1) / ((p:ℚ)-2)
  let rough := fun i : ℕ =>
    let m := i+6
    let z := 2^m
    let X := 2^(3*m-2)
    let S := (Finset.Ico X (2*X)).filter fun n =>
      z ≤ n.minFac ∧ z ≤ (n+d).minFac
    (m:ℚ)^2 * S.card / X
  ∀ N : ℕ, 4*C*N ≤ 5 * ∑ i ∈ Finset.range N, rough i

theorem main : H1 → H2 → OMA.R_wp_de_polignac_s_conjecture_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 150
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_de_polignac_s_conjecture_R2_H1_R1_H1_R1_H1_R1
