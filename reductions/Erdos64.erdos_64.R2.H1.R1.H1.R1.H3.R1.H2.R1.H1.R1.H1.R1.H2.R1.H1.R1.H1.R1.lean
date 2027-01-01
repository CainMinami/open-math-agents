import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
Child reduction on `H1` (cubic, girth 7, `¬ C₈`, `¬ C₁₆`, `C₇`, `75 < n ≤ 112`, `Even n`) of
`Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1` (credit: Saul & Grace).

Mutually exclusive and exhaustive 4-way partition:
- `H1`: `¬ C₉` and no `C₇-e-C₇` dumbbell (forces `N₁₆ = 0`, closes via `T₈` rounding: `130 ≤ n`).
- `H2`: `¬ C₉`, has a `C₇-e-C₇` dumbbell, and `¬ C₁₀` (forces `N₁₆ ≤ 96 n`, closes via Saul's
  dumbbell bound + `T₈ + 3 T₂ + 6` rounding: `127 ≤ n`).
- `H3`: `C₉ ∧ ¬ C₁₀ ∧ ¬ C₁₂` (closes via degree-6 `T₆ + 2 T₄ + 4 T₂ + 8` rounding: `127 ≤ n`).
- `H4`: honest residual `(¬ C₉ ∧ dumbbell ∧ C₁₀) ∨ (C₉ ∧ (C₁₀ ∨ C₁₂))`.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ n : ℕ, 75 < n → n ≤ 112 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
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
    ¬ (∃ (c₁ c₂ : (cycleGraph 7).Copy G),
      G.Adj (c₁ 0) (c₂ 0) ∧ (∀ i, c₁ i ≠ c₂ 0) ∧ (∀ i, c₂ i ≠ c₁ 0)) →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ n : ℕ, 75 < n → n ≤ 112 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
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
    (∃ (c₁ c₂ : (cycleGraph 7).Copy G),
      G.Adj (c₁ 0) (c₂ 0) ∧ (∀ i, c₁ i ≠ c₂ 0) ∧ (∀ i, c₂ i ≠ c₁ 0)) →
    ¬ cycleGraph 10 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H3 : Prop :=
  ∀ n : ℕ, 75 < n → n ≤ 112 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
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
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H4 : Prop :=
  ∀ n : ℕ, 75 < n → n ≤ 112 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    ¬ cycleGraph 16 ⊑ G →
    cycleGraph 7 ⊑ G →
    ((¬ cycleGraph 9 ⊑ G ∧
      (∃ (c₁ c₂ : (cycleGraph 7).Copy G),
        G.Adj (c₁ 0) (c₂ 0) ∧ (∀ i, c₁ i ≠ c₂ 0) ∧ (∀ i, c₂ i ≠ c₁ 0)) ∧
      cycleGraph 10 ⊑ G) ∨
     (cycleGraph 9 ⊑ G ∧ (cycleGraph 10 ⊑ G ∨ cycleGraph 12 ⊑ G))) →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 n h75 h112 G _ hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 hdist heven
  by_cases hc9 : cycleGraph 9 ⊑ G
  · by_cases hc10 : cycleGraph 10 ⊑ G
    · exact h4 n h75 h112 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 (Or.inr ⟨hc9, Or.inl hc10⟩) hdist heven
    · by_cases hc12 : cycleGraph 12 ⊑ G
      · exact h4 n h75 h112 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 (Or.inr ⟨hc9, Or.inr hc12⟩) hdist heven
      · exact h3 n h75 h112 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 hc9 hc10 hc12 hdist heven
  · by_cases hdumb : ∃ (c₁ c₂ : (cycleGraph 7).Copy G),
        G.Adj (c₁ 0) (c₂ 0) ∧ (∀ i, c₁ i ≠ c₂ 0) ∧ (∀ i, c₂ i ≠ c₁ 0)
    · by_cases hc10 : cycleGraph 10 ⊑ G
      · exact h4 n h75 h112 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 (Or.inl ⟨hc9, hdumb, hc10⟩) hdist heven
      · exact h2 n h75 h112 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 hc9 hdumb hc10 hdist heven
    · exact h1 n h75 h112 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 hc9 hdumb hdist heven

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
