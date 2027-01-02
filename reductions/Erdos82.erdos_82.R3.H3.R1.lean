import OMAReductions.R_Erdos82_erdos_82_R3

-- Reduction Erdos82.erdos_82.R3.H3.R1 of step Erdos82.erdos_82.R3.H3
-- Credit: @adavidzh


namespace OMA.R_Erdos82_erdos_82_R3_H3_R1

open SimpleGraph Filter
open scoped Classical
open OMA.R_Erdos82_erdos_82_R3

/-- First half. -/
def H1 : Prop :=
  ∃ (q : ℕ), q % 2 = 0 ∧ 1 ≤ q ∧
    ∀ M : ℕ, 1 ≤ M → ∀ K : ℕ, 2 ≤ K →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        ∀ H : SimpleGraph (Fin m),
          (∀ u : Fin m, ∀ v : Fin m,
            q * (Finset.univ.filter (fun w => H.Adj u w)).card ≤
              (q + 1) * (Finset.univ.filter (fun w => H.Adj v w)).card) →
          m * m < K * (∑ u : Fin m, (Finset.univ.filter (fun v => H.Adj u v)).card) →
          m * m < K * (∑ u : Fin m, (Finset.univ.filter (fun v => Hᶜ.Adj u v)).card) →
          (∀ C : Finset (Fin m), (∀ u ∈ C, ∀ v ∈ C, u ≠ v → H.Adj u v) →
            C.card < M * (Nat.log 2 m + 1)) →
          (∀ I : Finset (Fin m), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
            I.card < M * (Nat.log 2 m + 1)) →
          ∃ S : Finset (Fin m),
            M * (Nat.log 2 m + 1) ≤ S.card ∧
            ∃ d : ℕ, ∀ u ∈ S, (S.filter (fun v => H.Adj u v)).card = d

/-- Second half. -/
def H2 : Prop :=
  ∃ (q : ℕ), q % 2 ≠ 0 ∧ 1 ≤ q ∧
    ∀ M : ℕ, 1 ≤ M → ∀ K : ℕ, 2 ≤ K →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        ∀ H : SimpleGraph (Fin m),
          (∀ u : Fin m, ∀ v : Fin m,
            q * (Finset.univ.filter (fun w => H.Adj u w)).card ≤
              (q + 1) * (Finset.univ.filter (fun w => H.Adj v w)).card) →
          m * m < K * (∑ u : Fin m, (Finset.univ.filter (fun v => H.Adj u v)).card) →
          m * m < K * (∑ u : Fin m, (Finset.univ.filter (fun v => Hᶜ.Adj u v)).card) →
          (∀ C : Finset (Fin m), (∀ u ∈ C, ∀ v ∈ C, u ≠ v → H.Adj u v) →
            C.card < M * (Nat.log 2 m + 1)) →
          (∀ I : Finset (Fin m), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
            I.card < M * (Nat.log 2 m + 1)) →
          ∃ S : Finset (Fin m),
            M * (Nat.log 2 m + 1) ≤ S.card ∧
            ∃ d : ℕ, ∀ u ∈ S, (S.filter (fun v => H.Adj u v)).card = d

theorem main : H1 → H2 →
    OMA.R_Erdos82_erdos_82_R3.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨q, _hc, hrest⟩
  exact ⟨q, hrest⟩

end OMA.R_Erdos82_erdos_82_R3_H3_R1
