import OMAReductions.R_oeis_a067864_R1_H2_R1

/-!
# Bounding the mean square by two disjoint digit frequencies

The centered square takes the values 81 on 0 and 9 and 49 on 1 and 8.
On the other six digits it is at most 25. Hence the two excess weights
are 56 and 24. Allowing each pair one quarter of the positions gives
25 + (56 + 24) / 4 = 45. The two frequency estimates remain open.
-/

namespace OMA.R_oeis_a067864_R1_H2_R1_H1_R1

/-- A deterministic upper bound for every decimal string, including leading zeros. -/
def H1 : Prop := ∀ d : List ℕ, (∀ x ∈ d, x < 10) →
  (∑ i : Fin d.length, (2*(d.get i : ℤ)-9)^2) ≤
    25*(d.length : ℤ) + 56*((d.count 0 : ℤ)+d.count 9) +
    24*((d.count 1 : ℤ)+d.count 8)

/-- Outermost digit pair. -/
def H2 : Prop := ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 3 ∣ k →
  let d := Nat.digits 10 (6^k)
  4 * (d.count 0 + d.count 9) ≤ d.length

/-- Second digit pair. -/
def H3 : Prop := ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 3 ∣ k →
  let d := Nat.digits 10 (6^k)
  4 * (d.count 1 + d.count 8) ≤ d.length

theorem main : H1 → H2 → H3 → OMA.R_oeis_a067864_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃
  obtain ⟨u,hu⟩ := h₂
  obtain ⟨v,hv⟩ := h₃
  refine ⟨max u v, fun k hk h3 => ?_⟩
  let d := Nat.digits 10 (6^k)
  have hd : ∀ x ∈ d, x < 10 := fun _ hx => Nat.digits_lt_base (by decide) hx
  have h₀ : 4*(d.count 0 + d.count 9) ≤ d.length := hu k (by omega) h3
  have h₁' : 4*(d.count 1 + d.count 8) ≤ d.length := hv k (by omega) h3
  refine (h₁ d hd).trans ?_
  change _ ≤ 45*(d.length : ℤ)
  omega

end OMA.R_oeis_a067864_R1_H2_R1_H1_R1
