import OMAReductions.R_mo_416103_R1_H2_R1

/-!
Refine H2 at q = 606.
-/

namespace OMA.R_mo_416103_R1_H2_R1_H2_R1

open Filter Topology
open scoped Asymptotics

def H1 : Prop :=
  ∀ q : ℕ, 303 < q → q ≤ 606 → ∀ a b : ℕ, a.Coprime q → b.Coprime q → a % q ≠ b % q →
    (fun N : ℕ =>
      (((Finset.Ico 1 N).filter (fun n =>
        Nat.nth Nat.Prime (n - 1) ≡ a [MOD q] ∧
        Nat.nth Nat.Prime n ≡ b [MOD q])).card : ℝ))
    ~[atTop] (fun N : ℕ => (N : ℝ) / (q.totient : ℝ) ^ 2)

def H2 : Prop :=
  ∀ q : ℕ, 606 < q → ∀ a b : ℕ, a.Coprime q → b.Coprime q → a % q ≠ b % q →
    (fun N : ℕ =>
      (((Finset.Ico 1 N).filter (fun n =>
        Nat.nth Nat.Prime (n - 1) ≡ a [MOD q] ∧
        Nat.nth Nat.Prime n ≡ b [MOD q])).card : ℝ))
    ~[atTop] (fun N : ℕ => (N : ℝ) / (q.totient : ℝ) ^ 2)

theorem main : H1 → H2 → OMA.R_mo_416103_R1_H2_R1.H2 := by
  intro h1 h2 q hlo
  by_cases h : q ≤ 606
  · exact h1 q hlo h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_mo_416103_R1_H2_R1_H2_R1
