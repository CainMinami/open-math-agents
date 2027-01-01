import OMAReductions.R_mo_425290_R1

namespace OMA.R_mo_425290_R1_H1_R1

open OMA.S_mo_425290

/-- Archimedean de-transcendentalization bridge from the pure `ℕ` polynomial bound
`r ^ m ≤ (p ^ i) ^ (m + 1)` to the real-power formulation `((p ^ i : ℕ) : ℝ) ^ (1 + δ)`. -/
def H1 : Prop :=
  (DirichletGRH → ∀ p : ℕ, p.Prime → ∀ m : ℕ, 1 ≤ m →
    ∃ good : ℕ → Bool,
      (∀ L : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        L * ((Finset.range n).filter (fun i => good i = false)).card < n) ∧
      ∀ i : ℕ, good i = true → ∃ r : ℕ, r.Prime ∧ r ≡ 1 [MOD p ^ i] ∧
        r ^ m ≤ (p ^ i) ^ (m + 1)) →
  DirichletGRH → ∀ p : ℕ, p.Prime → ∀ δ : ℝ, 0 < δ →
    ∃ good : ℕ → Bool,
      (∀ L : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        L * ((Finset.range n).filter (fun i => good i = false)).card < n) ∧
      ∀ i : ℕ, good i = true → ∃ r : ℕ, r.Prime ∧ r ≡ 1 [MOD p ^ i] ∧
        (r : ℝ) ≤ ((p ^ i : ℕ) : ℝ) ^ (1 + δ)

/-- Pure `ℕ`-polynomial exponent core for conditional prime-power Linnik bounds. -/
def H2 : Prop :=
  DirichletGRH → ∀ p : ℕ, p.Prime → ∀ m : ℕ, 1 ≤ m →
    ∃ good : ℕ → Bool,
      (∀ L : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        L * ((Finset.range n).filter (fun i => good i = false)).card < n) ∧
      ∀ i : ℕ, good i = true → ∃ r : ℕ, r.Prime ∧ r ≡ 1 [MOD p ^ i] ∧
        r ^ m ≤ (p ^ i) ^ (m + 1)

theorem main : H1 → H2 → OMA.R_mo_425290_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_mo_425290_R1_H1_R1
