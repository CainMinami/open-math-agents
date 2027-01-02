import OMAReductions.R_Erdos20_erdos_20_R1_H2_R2_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at r = 606.
-/

namespace OMA.R_Erdos20_erdos_20_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 303 < r → r ≤ 606 → ∃ D : ℕ, 1 ≤ D ∧ ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    ∀ μ : Fin N → ℕ, Antitone μ → (∑ a : Fin N, μ a = N) →
      ∀ V : Finset (Fin N → Fin N),
        (∀ v ∈ V, ∀ a : Fin N,
          (Finset.univ.filter (fun j : Fin N => v j = a)).card = μ a) →
        (∀ w : Fin r → Fin N → Fin N, (∀ i, w i ∈ V) →
          (∀ j, (∀ a b, w a j = w b j) ∨ Function.Injective (fun i => w i j)) →
          ∀ a b, w a = w b) → V.card ≤ D ^ N

def H2 : Prop :=
  ∀ r : ℕ, 606 < r → ∃ D : ℕ, 1 ≤ D ∧ ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    ∀ μ : Fin N → ℕ, Antitone μ → (∑ a : Fin N, μ a = N) →
      ∀ V : Finset (Fin N → Fin N),
        (∀ v ∈ V, ∀ a : Fin N,
          (Finset.univ.filter (fun j : Fin N => v j = a)).card = μ a) →
        (∀ w : Fin r → Fin N → Fin N, (∀ i, w i ∈ V) →
          (∀ j, (∀ a b, w a j = w b j) ∨ Function.Injective (fun i => w i j)) →
          ∀ a b, w a = w b) → V.card ≤ D ^ N

theorem main : H1 → H2 → OMA.R_Erdos20_erdos_20_R1_H2_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 606
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_Erdos20_erdos_20_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1
