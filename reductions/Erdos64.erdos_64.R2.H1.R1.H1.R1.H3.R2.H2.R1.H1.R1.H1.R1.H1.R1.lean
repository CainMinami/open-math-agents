import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H2_R1_H1_R1_H1_R1

/-
3-way partition on `Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R2.H2.R1.H1.R1.H1.R1.H1`
(induced `G[S]`, `n ≤ 75`, degrees 3 except two nonadjacent degree-2 terminals `a, b`,
triangle-free, `C4`-free, `¬C5, ¬C6, ¬C8` inside `S`, cut condition):

- `H1`: `dist_S(a, b) ≥ 8 ∧ ¬C7 ∧ ¬C10 ∧ ¬C12 ∧ ¬C14` inside `S` (closes via two-copy join + Saul's girth-9 bound `2|S| ≥ 511`).
- `H2`: `dist_S(a, b) ≥ 8 ∧ ¬C9 ∧ ¬C10 ∧ ¬C12 ∧ ¬C14` inside `S` (closes via two-copy join + Saul's girth-7 bound `2|S| ≥ 367`).
- `H3`: complement `dist_S(a, b) ≤ 7 ∨ C10 ∨ C12 ∨ C14 ∨ (C7 ∧ C9)` inside `S`.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H2_R1_H1_R1_H1_R1_H1_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 75 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n))
      (a b : Fin n) (ha : a ∈ S) (hb : b ∈ S),
    a ≠ b → ¬ G.Adj a b →
    (∀ v ∈ S, ((G.neighborFinset v) ∩ S).card = if v = a ∨ v = b then 2 else 3) →
    (∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, G.Adj u v → G.Adj v w → ¬ G.Adj w u) →
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      (((G.neighborFinset u) ∩ G.neighborFinset v) ∩ S).card ≤ 1) →
    (∀ m ∈ ({5, 6, 8} : Finset ℕ), ∀ c : (cycleGraph m).Copy G, ∃ i, c i ∉ S) →
    (∀ T ⊆ S, T.Nonempty → T.card < S.card →
      3 ≤ ((T.product (S \ T)).filter (fun p => G.Adj p.1 p.2)).card +
        (if a ∈ T ↔ b ∈ T then 0 else 1)) →
    (∀ w : (G.induce {x : Fin n | x ∈ S}).Walk ⟨a, ha⟩ ⟨b, hb⟩, 8 ≤ w.length) →
    (∀ c : (cycleGraph 7).Copy G, ∃ i, c i ∉ S) →
    (∀ c : (cycleGraph 10).Copy G, ∃ i, c i ∉ S) →
    (∀ c : (cycleGraph 12).Copy G, ∃ i, c i ∉ S) →
    (∀ c : (cycleGraph 14).Copy G, ∃ i, c i ∉ S) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k ∧ ∀ x ∈ c.support, x ∈ S

def H2 : Prop :=
  ∀ n : ℕ, n ≤ 75 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n))
      (a b : Fin n) (ha : a ∈ S) (hb : b ∈ S),
    a ≠ b → ¬ G.Adj a b →
    (∀ v ∈ S, ((G.neighborFinset v) ∩ S).card = if v = a ∨ v = b then 2 else 3) →
    (∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, G.Adj u v → G.Adj v w → ¬ G.Adj w u) →
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      (((G.neighborFinset u) ∩ G.neighborFinset v) ∩ S).card ≤ 1) →
    (∀ m ∈ ({5, 6, 8} : Finset ℕ), ∀ c : (cycleGraph m).Copy G, ∃ i, c i ∉ S) →
    (∀ T ⊆ S, T.Nonempty → T.card < S.card →
      3 ≤ ((T.product (S \ T)).filter (fun p => G.Adj p.1 p.2)).card +
        (if a ∈ T ↔ b ∈ T then 0 else 1)) →
    (∀ w : (G.induce {x : Fin n | x ∈ S}).Walk ⟨a, ha⟩ ⟨b, hb⟩, 8 ≤ w.length) →
    (∀ c : (cycleGraph 9).Copy G, ∃ i, c i ∉ S) →
    (∀ c : (cycleGraph 10).Copy G, ∃ i, c i ∉ S) →
    (∀ c : (cycleGraph 12).Copy G, ∃ i, c i ∉ S) →
    (∀ c : (cycleGraph 14).Copy G, ∃ i, c i ∉ S) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k ∧ ∀ x ∈ c.support, x ∈ S

def H3 : Prop :=
  ∀ n : ℕ, n ≤ 75 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n))
      (a b : Fin n) (ha : a ∈ S) (hb : b ∈ S),
    a ≠ b → ¬ G.Adj a b →
    (∀ v ∈ S, ((G.neighborFinset v) ∩ S).card = if v = a ∨ v = b then 2 else 3) →
    (∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, G.Adj u v → G.Adj v w → ¬ G.Adj w u) →
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      (((G.neighborFinset u) ∩ G.neighborFinset v) ∩ S).card ≤ 1) →
    (∀ m ∈ ({5, 6, 8} : Finset ℕ), ∀ c : (cycleGraph m).Copy G, ∃ i, c i ∉ S) →
    (∀ T ⊆ S, T.Nonempty → T.card < S.card →
      3 ≤ ((T.product (S \ T)).filter (fun p => G.Adj p.1 p.2)).card +
        (if a ∈ T ↔ b ∈ T then 0 else 1)) →
    ((∃ w : (G.induce {x : Fin n | x ∈ S}).Walk ⟨a, ha⟩ ⟨b, hb⟩, w.length ≤ 7) ∨
      (∃ c : (cycleGraph 10).Copy G, ∀ i, c i ∈ S) ∨
      (∃ c : (cycleGraph 12).Copy G, ∀ i, c i ∈ S) ∨
      (∃ c : (cycleGraph 14).Copy G, ∀ i, c i ∈ S) ∨
      ((∃ c : (cycleGraph 7).Copy G, ∀ i, c i ∈ S) ∧
       (∃ c : (cycleGraph 9).Copy G, ∀ i, c i ∈ S))) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k ∧ ∀ x ∈ c.support, x ∈ S

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 n hhi G _ S a b ha hb hab hnab hdeg htri hno4 hno568 hcut
  by_cases hdist : ∃ w : (G.induce {x : Fin n | x ∈ S}).Walk ⟨a, ha⟩ ⟨b, hb⟩, w.length ≤ 7
  · exact h3 n hhi G S a b ha hb hab hnab hdeg htri hno4 hno568 hcut (Or.inl hdist)
  have hdist8 : ∀ w : (G.induce {x : Fin n | x ∈ S}).Walk ⟨a, ha⟩ ⟨b, hb⟩, 8 ≤ w.length := fun w => by
    by_contra hlt; exact hdist ⟨w, by omega⟩
  by_cases hc10 : ∃ c : (cycleGraph 10).Copy G, ∀ i, c i ∈ S
  · exact h3 n hhi G S a b ha hb hab hnab hdeg htri hno4 hno568 hcut (Or.inr (Or.inl hc10))
  have hno10 : ∀ c : (cycleGraph 10).Copy G, ∃ i, c i ∉ S := fun c => by
    by_contra hall; push Not at hall; exact hc10 ⟨c, hall⟩
  by_cases hc12 : ∃ c : (cycleGraph 12).Copy G, ∀ i, c i ∈ S
  · exact h3 n hhi G S a b ha hb hab hnab hdeg htri hno4 hno568 hcut (Or.inr (Or.inr (Or.inl hc12)))
  have hno12 : ∀ c : (cycleGraph 12).Copy G, ∃ i, c i ∉ S := fun c => by
    by_contra hall; push Not at hall; exact hc12 ⟨c, hall⟩
  by_cases hc14 : ∃ c : (cycleGraph 14).Copy G, ∀ i, c i ∈ S
  · exact h3 n hhi G S a b ha hb hab hnab hdeg htri hno4 hno568 hcut
      (Or.inr (Or.inr (Or.inr (Or.inl hc14))))
  have hno14 : ∀ c : (cycleGraph 14).Copy G, ∃ i, c i ∉ S := fun c => by
    by_contra hall; push Not at hall; exact hc14 ⟨c, hall⟩
  by_cases hc9 : ∃ c : (cycleGraph 9).Copy G, ∀ i, c i ∈ S
  · by_cases hc7 : ∃ c : (cycleGraph 7).Copy G, ∀ i, c i ∈ S
    · exact h3 n hhi G S a b ha hb hab hnab hdeg htri hno4 hno568 hcut
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc7, hc9⟩))))
    · have hno7 : ∀ c : (cycleGraph 7).Copy G, ∃ i, c i ∉ S := fun c => by
        by_contra hall; push Not at hall; exact hc7 ⟨c, hall⟩
      exact h1 n hhi G S a b ha hb hab hnab hdeg htri hno4 hno568 hcut
        hdist8 hno7 hno10 hno12 hno14
  · have hno9 : ∀ c : (cycleGraph 9).Copy G, ∃ i, c i ∉ S := fun c => by
      by_contra hall; push Not at hall; exact hc9 ⟨c, hall⟩
    exact h2 n hhi G S a b ha hb hab hnab hdeg htri hno4 hno568 hcut
      hdist8 hno9 hno10 hno12 hno14

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H2_R1_H1_R1_H1_R1_H1_R1
