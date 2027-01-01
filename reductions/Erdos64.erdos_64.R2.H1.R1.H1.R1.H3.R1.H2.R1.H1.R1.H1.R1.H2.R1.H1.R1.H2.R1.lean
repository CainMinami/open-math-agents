import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
Child reduction on `H2` (cubic, girth 7, `¬ C₈`, `¬ C₁₆`, `C₇`, `112 < n ≤ 150`, `Even n`) of
`Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1`.

Mutually exclusive and exhaustive 4-way partition:
- `H1`: `¬ C₁₀ ∧ ¬ C₁₂ ∧ ¬ C₁₄` (closed via `252 ≤ n` using odd `p = T₇ + 2 T₅ + 4 T₃ + 8 T₁`, `k = 1`, `N₁₄ ≤ 6 n`; no `¬ C₉` or `N₁₆` needed).
- `H2`: `¬ C₉ ∧ ¬ C₁₀ ∧ ¬ C₁₂ ∧ C₁₄` (closed via `175 ≤ n` using `p = T₈ + 2 T₄ + 4 T₂ + 8`, `k = 1`, `N₁₂ = 0`, `N₁₆ ≤ 96 n`).
- `H3`: `¬ C₉ ∧ ¬ C₁₀ ∧ C₁₂ ∧ ¬ C₁₄` (closed via `154 ≤ n` using `p = 2 T₈ + 2 T₆ - T₄ + 7 T₂ + 14`, `k = 4`, `N₁₄ ≤ 48 n`, `N₁₆ ≤ 96 n`).
- `H4`: residual `C₁₀ ∨ (C₉ ∧ ¬ C₁₀ ∧ (C₁₂ ∨ C₁₄)) ∨ (¬ C₉ ∧ ¬ C₁₀ ∧ C₁₂ ∧ C₁₄)`.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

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
    ¬ cycleGraph 10 ⊑ G →
    ¬ cycleGraph 12 ⊑ G →
    ¬ cycleGraph 14 ⊑ G →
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
    ¬ cycleGraph 12 ⊑ G →
    cycleGraph 14 ⊑ G →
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
    ¬ cycleGraph 9 ⊑ G →
    ¬ cycleGraph 10 ⊑ G →
    cycleGraph 12 ⊑ G →
    ¬ cycleGraph 14 ⊑ G →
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
    (cycleGraph 10 ⊑ G ∨
      (cycleGraph 9 ⊑ G ∧ ¬ cycleGraph 10 ⊑ G ∧ (cycleGraph 12 ⊑ G ∨ cycleGraph 14 ⊑ G)) ∨
      (¬ cycleGraph 9 ⊑ G ∧ ¬ cycleGraph 10 ⊑ G ∧ cycleGraph 12 ⊑ G ∧ cycleGraph 14 ⊑ G)) →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 n h112 h150 G _ hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 hdist heven
  by_cases hc10 : cycleGraph 10 ⊑ G
  · exact h4 n h112 h150 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 (Or.inl hc10) hdist heven
  · by_cases hc12 : cycleGraph 12 ⊑ G
    · by_cases hc14 : cycleGraph 14 ⊑ G
      · by_cases hc9 : cycleGraph 9 ⊑ G
        · exact h4 n h112 h150 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
            (Or.inr (Or.inl ⟨hc9, hc10, Or.inl hc12⟩)) hdist heven
        · exact h4 n h112 h150 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
            (Or.inr (Or.inr ⟨hc9, hc10, hc12, hc14⟩)) hdist heven
      · by_cases hc9 : cycleGraph 9 ⊑ G
        · exact h4 n h112 h150 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
            (Or.inr (Or.inl ⟨hc9, hc10, Or.inl hc12⟩)) hdist heven
        · exact h3 n h112 h150 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 hc9 hc10 hc12 hc14 hdist heven
    · by_cases hc14 : cycleGraph 14 ⊑ G
      · by_cases hc9 : cycleGraph 9 ⊑ G
        · exact h4 n h112 h150 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
            (Or.inr (Or.inl ⟨hc9, hc10, Or.inr hc14⟩)) hdist heven
        · exact h2 n h112 h150 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 hc9 hc10 hc12 hc14 hdist heven
      · exact h1 n h112 h150 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 hc10 hc12 hc14 hdist heven

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
