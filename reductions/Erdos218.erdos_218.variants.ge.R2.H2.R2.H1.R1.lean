import OMAReductions.R_Erdos218_erdos_218_variants_ge_R2_H2_R2

/-!
Refine H1 at m = 10.
-/

namespace OMA.R_Erdos218_erdos_218_variants_ge_R2_H2_R2_H1_R1

open Filter Finset
open scoped Topology
open scoped Classical

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 10 → ∀ a b : ℕ, m ≤ b → b ≤ a → ∀ r : ℕ, 2 ≤ r →
    Tendsto (fun N : ℕ =>
      let P := (N+1).nth Nat.Prime
      let T := P/N+1
      let x := a*T/m
      let y := b*T/m
      let S := fun n : ℕ =>
        (((Icc n (n+x+y)).filter Nat.Prime).erase (n+x)).erase (n+y)
      (∑ n ∈ range P, (((if Nat.Prime (n+x) then (1:ℝ) else 0) -
        (if Nat.Prime (n+y) then (1:ℝ) else 0)) * ((S n).card.choose r : ℝ))) / N)
        atTop (𝓝 0)

def H2 : Prop :=
  ∀ m : ℕ, 10 < m → ∀ a b : ℕ, m ≤ b → b ≤ a → ∀ r : ℕ, 2 ≤ r →
    Tendsto (fun N : ℕ =>
      let P := (N+1).nth Nat.Prime
      let T := P/N+1
      let x := a*T/m
      let y := b*T/m
      let S := fun n : ℕ =>
        (((Icc n (n+x+y)).filter Nat.Prime).erase (n+x)).erase (n+y)
      (∑ n ∈ range P, (((if Nat.Prime (n+x) then (1:ℝ) else 0) -
        (if Nat.Prime (n+y) then (1:ℝ) else 0)) * ((S n).card.choose r : ℝ))) / N)
        atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_Erdos218_erdos_218_variants_ge_R2_H2_R2.H1 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 10
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_Erdos218_erdos_218_variants_ge_R2_H2_R2_H1_R1
