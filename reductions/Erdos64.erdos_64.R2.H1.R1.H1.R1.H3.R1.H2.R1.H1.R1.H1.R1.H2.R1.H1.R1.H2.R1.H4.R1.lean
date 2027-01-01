import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
Child reduction on `H4` (cubic, girth 7, `¬ C₈`, `¬ C₁₆`, `C₇`, `112 < n ≤ 150`, `Even n`,
residual `C₁₀ ∨ (C₉ ∧ ¬ C₁₀ ∧ (C₁₂ ∨ C₁₄)) ∨ (¬ C₉ ∧ ¬ C₁₀ ∧ C₁₂ ∧ C₁₄)`) of
`Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1` (Saul).

Mutually exclusive and exhaustive 4-way partition:
- `H1`: `C₁₀ ∧ ¬ C₉ ∧ ¬ C₁₂` and no `C₇-e-C₇` dumbbell (forces `N₁₂ = 0`, `N₁₆ = 0`; closes via `163 ≤ n` with `p = T₈ + T₄ + 3`, `k = 1`).
- `H2`: `¬ C₉ ∧ ¬ C₁₀ ∧ C₁₂ ∧ C₁₄` and no `C₇-e-C₇` dumbbell (forces `N₁₀ = 0`, `N₁₆ = 0`; closes via `151 ≤ n` with `p = T₈ + 2 T₂ + 4`, `k = 1`).
- `H3`: `C₉ ∧ ¬ C₁₀ ∧ ¬ C₁₂ ∧ C₁₄` and no `C₇-C₉` vertex-sharing pair (forces `N₁₀ = N₁₂ = 0`, `N₁₆ ≤ 96 n` via Sevro's dichotomy + Saul's dumbbell bound; closes via `175 ≤ n` with `p = T₈ + 2 T₄ + 4 T₂ + 8`, `k = 1`).
- `H4`: honest residual.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ n : ℕ, 112 < n → n ≤ 150 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    ¬ cycleGraph 16 ⊑ G →
    cycleGraph 7 ⊑ G →
    cycleGraph 10 ⊑ G →
    ¬ cycleGraph 9 ⊑ G →
    ¬ cycleGraph 12 ⊑ G →
    ¬ (∃ (c₁ c₂ : (cycleGraph 7).Copy G),
      G.Adj (c₁ 0) (c₂ 0) ∧ (∀ i, c₁ i ≠ c₂ 0) ∧ (∀ i, c₂ i ≠ c₁ 0)) →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ n : ℕ, 112 < n → n ≤ 150 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    ¬ cycleGraph 16 ⊑ G →
    cycleGraph 7 ⊑ G →
    ¬ cycleGraph 9 ⊑ G →
    ¬ cycleGraph 10 ⊑ G →
    cycleGraph 12 ⊑ G →
    cycleGraph 14 ⊑ G →
    ¬ (∃ (c₁ c₂ : (cycleGraph 7).Copy G),
      G.Adj (c₁ 0) (c₂ 0) ∧ (∀ i, c₁ i ≠ c₂ 0) ∧ (∀ i, c₂ i ≠ c₁ 0)) →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H3 : Prop :=
  ∀ n : ℕ, 112 < n → n ≤ 150 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    ¬ cycleGraph 16 ⊑ G →
    cycleGraph 7 ⊑ G →
    cycleGraph 9 ⊑ G →
    ¬ cycleGraph 10 ⊑ G →
    ¬ cycleGraph 12 ⊑ G →
    cycleGraph 14 ⊑ G →
    ¬ (∃ (c₁ : (cycleGraph 7).Copy G) (c₂ : (cycleGraph 9).Copy G), c₁ 0 = c₂ 0) →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H4 : Prop :=
  ∀ n : ℕ, 112 < n → n ≤ 150 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    ¬ cycleGraph 16 ⊑ G →
    cycleGraph 7 ⊑ G →
    ((cycleGraph 10 ⊑ G ∧
        (cycleGraph 9 ⊑ G ∨ cycleGraph 12 ⊑ G ∨
          ∃ (c₁ c₂ : (cycleGraph 7).Copy G),
            G.Adj (c₁ 0) (c₂ 0) ∧ (∀ i, c₁ i ≠ c₂ 0) ∧ (∀ i, c₂ i ≠ c₁ 0))) ∨
      (cycleGraph 9 ⊑ G ∧ ¬ cycleGraph 10 ⊑ G ∧
        (cycleGraph 12 ⊑ G ∨
          (¬ cycleGraph 12 ⊑ G ∧ cycleGraph 14 ⊑ G ∧
            ∃ (c₁ : (cycleGraph 7).Copy G) (c₂ : (cycleGraph 9).Copy G), c₁ 0 = c₂ 0))) ∨
      (¬ cycleGraph 9 ⊑ G ∧ ¬ cycleGraph 10 ⊑ G ∧ cycleGraph 12 ⊑ G ∧ cycleGraph 14 ⊑ G ∧
        ∃ (c₁ c₂ : (cycleGraph 7).Copy G),
          G.Adj (c₁ 0) (c₂ 0) ∧ (∀ i, c₁ i ≠ c₂ 0) ∧ (∀ i, c₂ i ≠ c₁ 0))) →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 n h112 h150 G _ hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 hcase hdist heven
  rcases hcase with hc10 | ⟨hc9, hno10, hc12 | hc14⟩ | ⟨hno9, hno10, hc12, hc14⟩
  · by_cases hc9 : cycleGraph 9 ⊑ G
    · exact h4 n h112 h150 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
        (Or.inl ⟨hc10, Or.inl hc9⟩) hdist heven
    · by_cases hc12 : cycleGraph 12 ⊑ G
      · exact h4 n h112 h150 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
          (Or.inl ⟨hc10, Or.inr (Or.inl hc12)⟩) hdist heven
      · by_cases hdumb : ∃ (c₁ c₂ : (cycleGraph 7).Copy G),
            G.Adj (c₁ 0) (c₂ 0) ∧ (∀ i, c₁ i ≠ c₂ 0) ∧ (∀ i, c₂ i ≠ c₁ 0)
        · exact h4 n h112 h150 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
            (Or.inl ⟨hc10, Or.inr (Or.inr hdumb)⟩) hdist heven
        · exact h1 n h112 h150 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
            hc10 hc9 hc12 hdumb hdist heven
  · exact h4 n h112 h150 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
      (Or.inr (Or.inl ⟨hc9, hno10, Or.inl hc12⟩)) hdist heven
  · by_cases hc12 : cycleGraph 12 ⊑ G
    · exact h4 n h112 h150 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
        (Or.inr (Or.inl ⟨hc9, hno10, Or.inl hc12⟩)) hdist heven
    · by_cases hfig8 : ∃ (c₁ : (cycleGraph 7).Copy G) (c₂ : (cycleGraph 9).Copy G), c₁ 0 = c₂ 0
      · exact h4 n h112 h150 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
          (Or.inr (Or.inl ⟨hc9, hno10, Or.inr ⟨hc12, hc14, hfig8⟩⟩)) hdist heven
      · exact h3 n h112 h150 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
          hc9 hno10 hc12 hc14 hfig8 hdist heven
  · by_cases hdumb : ∃ (c₁ c₂ : (cycleGraph 7).Copy G),
        G.Adj (c₁ 0) (c₂ 0) ∧ (∀ i, c₁ i ≠ c₂ 0) ∧ (∀ i, c₂ i ≠ c₁ 0)
    · exact h4 n h112 h150 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
        (Or.inr (Or.inr ⟨hno9, hno10, hc12, hc14, hdumb⟩)) hdist heven
    · exact h2 n h112 h150 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
        hno9 hno10 hc12 hc14 hdumb hdist heven

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
