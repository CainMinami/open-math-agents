import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H2_R1_H1_R1_H1_R1_H1_R1

/-
4-way partition on `Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R2.H2.R1.H1.R1.H1.R1.H1.R1.H3`:
- `H1`: `dist_S(a, b) ≥ 8 ∧ C7 ∧ C9 ∧ ¬C10 ∧ ¬C12 ∧ ¬C14` inside `S`
  (closes via two-copy join + odd deg-7 polynomial `M = T_7 + 2T_5 + 4T_3 + 8T_1` + Saul's `N_14 ≤ 48N`, giving `2|S| ≥ 231 > 148`).
- `H2`: `dist_S(a, b) ≤ 7 ∧ ¬C7 ∧ ¬C10 ∧ ¬C12 ∧ ¬C14` inside `S`
  (closes via `k`-copy ring `D_k` with `k = ⌈17/(d+1)⌉ ∈ {3..6}` + Saul's girth-9 bound `k|S| ≥ 511 > 450`).
- `H3`: `dist_S(a, b) ≥ 8 ∧ ¬C7 ∧` (one or two of `C10, C12, C14` present) inside `S`
  (all 6 subsets close via two-copy join + exact deg-8 integer bounds `2|S| ≥ 151..253 > 148`).
- `H4`: exact complement within parent `H3`
  (`(dist ≤ 7 ∧ (C7 ∨ C10 ∨ C12 ∨ C14)) ∨ (C10 ∧ C12 ∧ C14) ∨ (C7 ∧ (C10 ∨ C12 ∨ C14))`).
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1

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
    (∃ c : (cycleGraph 7).Copy G, ∀ i, c i ∈ S) →
    (∃ c : (cycleGraph 9).Copy G, ∀ i, c i ∈ S) →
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
    (∃ w : (G.induce {x : Fin n | x ∈ S}).Walk ⟨a, ha⟩ ⟨b, hb⟩, w.length ≤ 7) →
    (∀ c : (cycleGraph 7).Copy G, ∃ i, c i ∉ S) →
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
    (∀ w : (G.induce {x : Fin n | x ∈ S}).Walk ⟨a, ha⟩ ⟨b, hb⟩, 8 ≤ w.length) →
    (∀ c : (cycleGraph 7).Copy G, ∃ i, c i ∉ S) →
    ((∃ c : (cycleGraph 10).Copy G, ∀ i, c i ∈ S) ∨
     (∃ c : (cycleGraph 12).Copy G, ∀ i, c i ∈ S) ∨
     (∃ c : (cycleGraph 14).Copy G, ∀ i, c i ∈ S)) →
    ((∀ c : (cycleGraph 10).Copy G, ∃ i, c i ∉ S) ∨
     (∀ c : (cycleGraph 12).Copy G, ∃ i, c i ∉ S) ∨
     (∀ c : (cycleGraph 14).Copy G, ∃ i, c i ∉ S)) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k ∧ ∀ x ∈ c.support, x ∈ S

def H4 : Prop :=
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
    (((∃ w : (G.induce {x : Fin n | x ∈ S}).Walk ⟨a, ha⟩ ⟨b, hb⟩, w.length ≤ 7) ∧
      ((∃ c : (cycleGraph 7).Copy G, ∀ i, c i ∈ S) ∨
       (∃ c : (cycleGraph 10).Copy G, ∀ i, c i ∈ S) ∨
       (∃ c : (cycleGraph 12).Copy G, ∀ i, c i ∈ S) ∨
       (∃ c : (cycleGraph 14).Copy G, ∀ i, c i ∈ S))) ∨
     ((∃ c : (cycleGraph 10).Copy G, ∀ i, c i ∈ S) ∧
      (∃ c : (cycleGraph 12).Copy G, ∀ i, c i ∈ S) ∧
      (∃ c : (cycleGraph 14).Copy G, ∀ i, c i ∈ S)) ∨
     ((∃ c : (cycleGraph 7).Copy G, ∀ i, c i ∈ S) ∧
      ((∃ c : (cycleGraph 10).Copy G, ∀ i, c i ∈ S) ∨
       (∃ c : (cycleGraph 12).Copy G, ∀ i, c i ∈ S) ∨
       (∃ c : (cycleGraph 14).Copy G, ∀ i, c i ∈ S)))) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k ∧ ∀ x ∈ c.support, x ∈ S

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 n hhi G _ S a b ha hb hab hnab hdeg htri hno4 hno568 hcut hdisj
  by_cases hdist : ∃ w : (G.induce {x : Fin n | x ∈ S}).Walk ⟨a, ha⟩ ⟨b, hb⟩, w.length ≤ 7
  · by_cases hc7 : ∃ c : (cycleGraph 7).Copy G, ∀ i, c i ∈ S
    · exact h4 n hhi G S a b ha hb hab hnab hdeg htri hno4 hno568 hcut
        (Or.inl ⟨hdist, Or.inl hc7⟩)
    · have hno7 : ∀ c : (cycleGraph 7).Copy G, ∃ i, c i ∉ S := fun c => by
        by_contra hall; push Not at hall; exact hc7 ⟨c, hall⟩
      by_cases hc10 : ∃ c : (cycleGraph 10).Copy G, ∀ i, c i ∈ S
      · exact h4 n hhi G S a b ha hb hab hnab hdeg htri hno4 hno568 hcut
          (Or.inl ⟨hdist, Or.inr (Or.inl hc10)⟩)
      · have hno10 : ∀ c : (cycleGraph 10).Copy G, ∃ i, c i ∉ S := fun c => by
          by_contra hall; push Not at hall; exact hc10 ⟨c, hall⟩
        by_cases hc12 : ∃ c : (cycleGraph 12).Copy G, ∀ i, c i ∈ S
        · exact h4 n hhi G S a b ha hb hab hnab hdeg htri hno4 hno568 hcut
            (Or.inl ⟨hdist, Or.inr (Or.inr (Or.inl hc12))⟩)
        · have hno12 : ∀ c : (cycleGraph 12).Copy G, ∃ i, c i ∉ S := fun c => by
            by_contra hall; push Not at hall; exact hc12 ⟨c, hall⟩
          by_cases hc14 : ∃ c : (cycleGraph 14).Copy G, ∀ i, c i ∈ S
          · exact h4 n hhi G S a b ha hb hab hnab hdeg htri hno4 hno568 hcut
              (Or.inl ⟨hdist, Or.inr (Or.inr (Or.inr hc14))⟩)
          · have hno14 : ∀ c : (cycleGraph 14).Copy G, ∃ i, c i ∉ S := fun c => by
              by_contra hall; push Not at hall; exact hc14 ⟨c, hall⟩
            exact h2 n hhi G S a b ha hb hab hnab hdeg htri hno4 hno568 hcut
              hdist hno7 hno10 hno12 hno14
  · have hdist8 : ∀ w : (G.induce {x : Fin n | x ∈ S}).Walk ⟨a, ha⟩ ⟨b, hb⟩, 8 ≤ w.length := fun w => by
      by_contra hlt; exact hdist ⟨w, by omega⟩
    by_cases hany : (∃ c : (cycleGraph 10).Copy G, ∀ i, c i ∈ S) ∨
        (∃ c : (cycleGraph 12).Copy G, ∀ i, c i ∈ S) ∨
        (∃ c : (cycleGraph 14).Copy G, ∀ i, c i ∈ S)
    · by_cases hc7 : ∃ c : (cycleGraph 7).Copy G, ∀ i, c i ∈ S
      · exact h4 n hhi G S a b ha hb hab hnab hdeg htri hno4 hno568 hcut
          (Or.inr (Or.inr ⟨hc7, hany⟩))
      · have hno7 : ∀ c : (cycleGraph 7).Copy G, ∃ i, c i ∉ S := fun c => by
          by_contra hall; push Not at hall; exact hc7 ⟨c, hall⟩
        by_cases hall101214 : (∃ c : (cycleGraph 10).Copy G, ∀ i, c i ∈ S) ∧
            (∃ c : (cycleGraph 12).Copy G, ∀ i, c i ∈ S) ∧
            (∃ c : (cycleGraph 14).Copy G, ∀ i, c i ∈ S)
        · exact h4 n hhi G S a b ha hb hab hnab hdeg htri hno4 hno568 hcut
            (Or.inr (Or.inl hall101214))
        · have hmiss : (∀ c : (cycleGraph 10).Copy G, ∃ i, c i ∉ S) ∨
              (∀ c : (cycleGraph 12).Copy G, ∃ i, c i ∉ S) ∨
              (∀ c : (cycleGraph 14).Copy G, ∃ i, c i ∉ S) := by
            by_cases hc10 : ∃ c : (cycleGraph 10).Copy G, ∀ i, c i ∈ S
            · by_cases hc12 : ∃ c : (cycleGraph 12).Copy G, ∀ i, c i ∈ S
              · right; right; intro c; by_contra h; push Not at h
                exact hall101214 ⟨hc10, hc12, ⟨c, h⟩⟩
              · right; left; intro c; by_contra h; push Not at h; exact hc12 ⟨c, h⟩
            · left; intro c; by_contra h; push Not at h; exact hc10 ⟨c, h⟩
          exact h3 n hhi G S a b ha hb hab hnab hdeg htri hno4 hno568 hcut
            hdist8 hno7 hany hmiss
    · have hno10 : ∀ c : (cycleGraph 10).Copy G, ∃ i, c i ∉ S := fun c => by
        by_contra h; push Not at h; exact hany (Or.inl ⟨c, h⟩)
      have hno12 : ∀ c : (cycleGraph 12).Copy G, ∃ i, c i ∉ S := fun c => by
        by_contra h; push Not at h; exact hany (Or.inr (Or.inl ⟨c, h⟩))
      have hno14 : ∀ c : (cycleGraph 14).Copy G, ∃ i, c i ∉ S := fun c => by
        by_contra h; push Not at h; exact hany (Or.inr (Or.inr ⟨c, h⟩))
      rcases hdisj with hdist' | hc10 | hc12 | hc14 | ⟨hc7, hc9⟩
      · exact False.elim (hdist hdist')
      · exact False.elim (hany (Or.inl hc10))
      · exact False.elim (hany (Or.inr (Or.inl hc12)))
      · exact False.elim (hany (Or.inr (Or.inr hc14)))
      · exact h1 n hhi G S a b ha hb hab hnab hdeg htri hno4 hno568 hcut
          hdist8 hc7 hc9 hno10 hno12 hno14

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
