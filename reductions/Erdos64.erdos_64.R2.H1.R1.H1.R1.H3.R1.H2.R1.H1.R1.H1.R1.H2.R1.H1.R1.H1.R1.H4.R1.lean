import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
Child reduction on `H4` (residual on Jay's girth-7 `H1` band: `75 < n ≤ 112`, cubic, girth 7,
`¬ C₈`, `¬ C₁₆`, `C₇`, `(¬ C₉ ∧ dumbbell ∧ C₁₀) ∨ (C₉ ∧ (C₁₀ ∨ C₁₂))`, `Even n`) of
`Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1`.

Mutually exclusive and exhaustive 4-way partition closing 3 of 4 children via Sevro's
`N₁₆ ≤ 384 n` bounds + exact `N₁₅ = 0` (under girth 7, `¬ C₈`, `¬ C₁₅`) + exact 2-square
integer SOS trace certificates `Q(x) = A(x)² + B(x)²`:
- `H1`: `C₉ ∧ ¬ C₁₀ ∧ C₁₂ ∧ ¬ C₁₅` (closes: `112.63 ≤ n`).
- `H2`: `C₉ ∧ ¬ C₁₀ ∧ C₁₂ ∧ C₁₅ ∧ ¬ C₁₁ ∧ ¬ C₁₃` (closes: `112.45 ≤ n`).
- `H3`: `¬ C₉ ∧ dumbbell ∧ C₁₀ ∧ ¬ C₁₅ ∧ (¬ C₁₂ ∨ ¬ C₁₃)` (closes: `116.99 ≤ n` if `¬ C₁₂`, `112.98 ≤ n` otherwise).
- `H4`: honest residual.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1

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
    cycleGraph 9 ⊑ G →
    ¬ cycleGraph 10 ⊑ G →
    cycleGraph 12 ⊑ G →
    ¬ cycleGraph 15 ⊑ G →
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
    cycleGraph 9 ⊑ G →
    ¬ cycleGraph 10 ⊑ G →
    cycleGraph 12 ⊑ G →
    cycleGraph 15 ⊑ G →
    ¬ cycleGraph 11 ⊑ G →
    ¬ cycleGraph 13 ⊑ G →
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
    ¬ cycleGraph 9 ⊑ G →
    (∃ (c₁ c₂ : (cycleGraph 7).Copy G),
      G.Adj (c₁ 0) (c₂ 0) ∧ (∀ i, c₁ i ≠ c₂ 0) ∧ (∀ i, c₂ i ≠ c₁ 0)) →
    cycleGraph 10 ⊑ G →
    ¬ cycleGraph 15 ⊑ G →
    (¬ cycleGraph 12 ⊑ G ∨ ¬ cycleGraph 13 ⊑ G) →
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
      cycleGraph 10 ⊑ G ∧
      (cycleGraph 15 ⊑ G ∨ (cycleGraph 12 ⊑ G ∧ cycleGraph 13 ⊑ G))) ∨
     (cycleGraph 9 ⊑ G ∧
      (cycleGraph 10 ⊑ G ∨
       (¬ cycleGraph 10 ⊑ G ∧ cycleGraph 12 ⊑ G ∧ cycleGraph 15 ⊑ G ∧
        (cycleGraph 11 ⊑ G ∨ cycleGraph 13 ⊑ G))))) →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 n h75 h112 G _ hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 hbranch hdist heven
  rcases hbranch with ⟨hno9, hdumb, hc10⟩ | ⟨hc9, hc10_or_12⟩
  · by_cases hc15 : cycleGraph 15 ⊑ G
    · exact h4 n h75 h112 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
        (Or.inl ⟨hno9, hdumb, hc10, Or.inl hc15⟩) hdist heven
    · by_cases hc12 : cycleGraph 12 ⊑ G
      · by_cases hc13 : cycleGraph 13 ⊑ G
        · exact h4 n h75 h112 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
            (Or.inl ⟨hno9, hdumb, hc10, Or.inr ⟨hc12, hc13⟩⟩) hdist heven
        · exact h3 n h75 h112 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
            hno9 hdumb hc10 hc15 (Or.inr hc13) hdist heven
      · exact h3 n h75 h112 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
          hno9 hdumb hc10 hc15 (Or.inl hc12) hdist heven
  · by_cases hc10 : cycleGraph 10 ⊑ G
    · exact h4 n h75 h112 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
        (Or.inr ⟨hc9, Or.inl hc10⟩) hdist heven
    · have hc12 : cycleGraph 12 ⊑ G := hc10_or_12.resolve_left hc10
      by_cases hc15 : cycleGraph 15 ⊑ G
      · by_cases hc11 : cycleGraph 11 ⊑ G
        · exact h4 n h75 h112 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
            (Or.inr ⟨hc9, Or.inr ⟨hc10, hc12, hc15, Or.inl hc11⟩⟩) hdist heven
        · by_cases hc13 : cycleGraph 13 ⊑ G
          · exact h4 n h75 h112 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
              (Or.inr ⟨hc9, Or.inr ⟨hc10, hc12, hc15, Or.inr hc13⟩⟩) hdist heven
          · exact h2 n h75 h112 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
              hc9 hc10 hc12 hc15 hc11 hc13 hdist heven
      · exact h1 n h75 h112 G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7
          hc9 hc10 hc12 hc15 hdist heven

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
