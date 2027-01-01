import OMAReductions.R_wp_de_polignac_s_conjecture_R2_H1_R1_H1_R1

/-!
Bisect H2 band (0, 300] at d = 150.
-/

namespace OMA.R_wp_de_polignac_s_conjecture_R2_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ 150 → Even d →
  let C := ∏ p ∈ (Finset.Icc 3 d).filter (fun p => p.Prime ∧ p ∣ d),
    ((p:ℚ)-1) / ((p:ℚ)-2)
  let loss := fun i : ℕ =>
    let m := i+6
    let z := 2^m
    let X := 2^(3*m-2)
    let P := (Finset.Ico z (z^2)).filter Nat.Prime
    let T := (P ×ˢ P).filter fun u => u.1 < u.2
    let L := T.filter fun u =>
      X ≤ u.1*u.2 ∧ u.1*u.2 < 2*X ∧ z ≤ (u.1*u.2+d).minFac
    let R := T.filter fun u =>
      X+d ≤ u.1*u.2 ∧ u.1*u.2 < 2*X+d ∧ z ≤ (u.1*u.2-d).minFac
    (m:ℚ)^2 * ((L.card:ℚ)+R.card) / X
  ∀ N : ℕ, 4 * (∑ i ∈ Finset.range N, loss i) ≤ 3*C*N

def H2 : Prop :=
  ∀ d : ℕ, 150 < d → d ≤ 300 → Even d →
  let C := ∏ p ∈ (Finset.Icc 3 d).filter (fun p => p.Prime ∧ p ∣ d),
    ((p:ℚ)-1) / ((p:ℚ)-2)
  let loss := fun i : ℕ =>
    let m := i+6
    let z := 2^m
    let X := 2^(3*m-2)
    let P := (Finset.Ico z (z^2)).filter Nat.Prime
    let T := (P ×ˢ P).filter fun u => u.1 < u.2
    let L := T.filter fun u =>
      X ≤ u.1*u.2 ∧ u.1*u.2 < 2*X ∧ z ≤ (u.1*u.2+d).minFac
    let R := T.filter fun u =>
      X+d ≤ u.1*u.2 ∧ u.1*u.2 < 2*X+d ∧ z ≤ (u.1*u.2-d).minFac
    (m:ℚ)^2 * ((L.card:ℚ)+R.card) / X
  ∀ N : ℕ, 4 * (∑ i ∈ Finset.range N, loss i) ≤ 3*C*N

theorem main : H1 → H2 → OMA.R_wp_de_polignac_s_conjecture_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 150
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_de_polignac_s_conjecture_R2_H1_R1_H1_R1_H2_R1
