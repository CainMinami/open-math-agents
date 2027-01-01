import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1_H2_R1_H1_R1

/-!
3-way partition on `Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H2.R1.H1.R1.H2`
(induced cubic `G[S]`, `36 ≤ |S| ≤ n ≤ 300`, girth ≥ 7 and `¬C8` inside `S`, 3-edge-connected):

Mutually exclusive and exhaustive partition by short cycles inside `S`:
- `H1`: `¬C7 ∧ ¬C10 ∧ ¬C12 ∧ ¬C14` inside `S` (closed via `511 ≤ |S|` using `p = T_8 + 2T_6 + 4T_4 + 8T_2 + 8T_0`, girth ≥ 9 ⇒ `N_{≤16} = 0`).
- `H2`: `C7 ∧ ¬C9 ∧ ¬C10 ∧ ¬C12 ∧ ¬C14` inside `S` (closed via `367 ≤ |S|` using `p = T_8 + 2T_6 + 4T_4 + 8T_2 + 8T_0`, `k = 1` rounding, `N_14 ≤ 48|S|`, `N_16 ≤ 96|S|`).
- `H3`: residual `C10 ∨ C12 ∨ C14 ∨ (C7 ∧ C9 ∧ ¬C10 ∧ ¬C12 ∧ ¬C14)` inside `S`.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)),
    36 ≤ S.card →
    S.Nonempty →
    (∀ v ∈ S, ((G.neighborFinset v) ∩ S).card = 3) →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      (((G.neighborFinset a) ∩ G.neighborFinset b) ∩ S).card ≤ 1) →
    (∀ m ∈ ({5, 6, 8} : Finset ℕ), ∀ c : (cycleGraph m).Copy G, ∃ i, c i ∉ S) →
    (∀ T ⊆ S, T.Nonempty → T.card < S.card →
      3 ≤ ((T.product (S \ T)).filter (fun p => G.Adj p.1 p.2)).card) →
    (∀ c : (cycleGraph 7).Copy G, ∃ i, c i ∉ S) →
    (∀ c : (cycleGraph 10).Copy G, ∃ i, c i ∉ S) →
    (∀ c : (cycleGraph 12).Copy G, ∃ i, c i ∉ S) →
    (∀ c : (cycleGraph 14).Copy G, ∃ i, c i ∉ S) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k ∧ ∀ x ∈ c.support, x ∈ S

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)),
    36 ≤ S.card →
    S.Nonempty →
    (∀ v ∈ S, ((G.neighborFinset v) ∩ S).card = 3) →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      (((G.neighborFinset a) ∩ G.neighborFinset b) ∩ S).card ≤ 1) →
    (∀ m ∈ ({5, 6, 8} : Finset ℕ), ∀ c : (cycleGraph m).Copy G, ∃ i, c i ∉ S) →
    (∀ T ⊆ S, T.Nonempty → T.card < S.card →
      3 ≤ ((T.product (S \ T)).filter (fun p => G.Adj p.1 p.2)).card) →
    (∃ c : (cycleGraph 7).Copy G, ∀ i, c i ∈ S) →
    (∀ c : (cycleGraph 9).Copy G, ∃ i, c i ∉ S) →
    (∀ c : (cycleGraph 10).Copy G, ∃ i, c i ∉ S) →
    (∀ c : (cycleGraph 12).Copy G, ∃ i, c i ∉ S) →
    (∀ c : (cycleGraph 14).Copy G, ∃ i, c i ∉ S) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k ∧ ∀ x ∈ c.support, x ∈ S

def H3 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)),
    36 ≤ S.card →
    S.Nonempty →
    (∀ v ∈ S, ((G.neighborFinset v) ∩ S).card = 3) →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      (((G.neighborFinset a) ∩ G.neighborFinset b) ∩ S).card ≤ 1) →
    (∀ m ∈ ({5, 6, 8} : Finset ℕ), ∀ c : (cycleGraph m).Copy G, ∃ i, c i ∉ S) →
    (∀ T ⊆ S, T.Nonempty → T.card < S.card →
      3 ≤ ((T.product (S \ T)).filter (fun p => G.Adj p.1 p.2)).card) →
    ((∃ c : (cycleGraph 10).Copy G, ∀ i, c i ∈ S) ∨
      (∃ c : (cycleGraph 12).Copy G, ∀ i, c i ∈ S) ∨
      (∃ c : (cycleGraph 14).Copy G, ∀ i, c i ∈ S) ∨
      ((∃ c : (cycleGraph 7).Copy G, ∀ i, c i ∈ S) ∧
       (∃ c : (cycleGraph 9).Copy G, ∀ i, c i ∈ S) ∧
       (∀ c : (cycleGraph 10).Copy G, ∃ i, c i ∉ S) ∧
       (∀ c : (cycleGraph 12).Copy G, ∃ i, c i ∉ S) ∧
       (∀ c : (cycleGraph 14).Copy G, ∃ i, c i ∉ S))) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k ∧ ∀ x ∈ c.support, x ∈ S

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 n hlo hhi hhi2 G _ S h36 hne hdeg htri hno4 hno568 h3ec
  by_cases hc10 : ∃ c : (cycleGraph 10).Copy G, ∀ i, c i ∈ S
  · exact h3 n hlo hhi hhi2 G S h36 hne hdeg htri hno4 hno568 h3ec (Or.inl hc10)
  have hno10 : ∀ c : (cycleGraph 10).Copy G, ∃ i, c i ∉ S := fun c => by
    by_contra hall; push_neg at hall; exact hc10 ⟨c, hall⟩
  by_cases hc12 : ∃ c : (cycleGraph 12).Copy G, ∀ i, c i ∈ S
  · exact h3 n hlo hhi hhi2 G S h36 hne hdeg htri hno4 hno568 h3ec (Or.inr (Or.inl hc12))
  have hno12 : ∀ c : (cycleGraph 12).Copy G, ∃ i, c i ∉ S := fun c => by
    by_contra hall; push_neg at hall; exact hc12 ⟨c, hall⟩
  by_cases hc14 : ∃ c : (cycleGraph 14).Copy G, ∀ i, c i ∈ S
  · exact h3 n hlo hhi hhi2 G S h36 hne hdeg htri hno4 hno568 h3ec (Or.inr (Or.inr (Or.inl hc14)))
  have hno14 : ∀ c : (cycleGraph 14).Copy G, ∃ i, c i ∉ S := fun c => by
    by_contra hall; push_neg at hall; exact hc14 ⟨c, hall⟩
  by_cases hc7 : ∃ c : (cycleGraph 7).Copy G, ∀ i, c i ∈ S
  · by_cases hc9 : ∃ c : (cycleGraph 9).Copy G, ∀ i, c i ∈ S
    · exact h3 n hlo hhi hhi2 G S h36 hne hdeg htri hno4 hno568 h3ec
        (Or.inr (Or.inr (Or.inr ⟨hc7, hc9, hno10, hno12, hno14⟩)))
    · have hno9 : ∀ c : (cycleGraph 9).Copy G, ∃ i, c i ∉ S := fun c => by
        by_contra hall; push_neg at hall; exact hc9 ⟨c, hall⟩
      exact h2 n hlo hhi hhi2 G S h36 hne hdeg htri hno4 hno568 h3ec hc7 hno9 hno10 hno12 hno14
  · have hno7 : ∀ c : (cycleGraph 7).Copy G, ∃ i, c i ∉ S := fun c => by
      by_contra hall; push_neg at hall; exact hc7 ⟨c, hall⟩
    exact h1 n hlo hhi hhi2 G S h36 hne hdeg htri hno4 hno568 h3ec hno7 hno10 hno12 hno14

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
