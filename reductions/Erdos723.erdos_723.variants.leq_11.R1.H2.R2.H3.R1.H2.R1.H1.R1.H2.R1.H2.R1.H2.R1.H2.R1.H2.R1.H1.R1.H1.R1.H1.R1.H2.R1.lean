import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @thatoneguy006

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e4f1c8b3476e41e018ae0b4aca06028d5703ed65/reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean
-- The grid and row-matching notation are adapted from the parent reduction.
-- The local problem is transposed. Stars 4 and 5 occupy columns 0 and 1.
-- All remaining chords must pair cells of column 2 with cells of column 3.
-- Their partners give a derangement d on rows. The three values of d 0
-- give separate branches, each pinning a fourth star meeting up to at
-- most three matchings. The first hypothesis is local to a single block.

open Finset Sum

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  let Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
  let P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
  let S := ((univ : Finset Q).filter (fun e =>
    (0xfc02187 : ℕ).testBit (e.1.1.val * (15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = false)).image
    (fun e => (inl (inl e) : P))
  let A (a : Fin 8) := S.filter fun p => Sum.elim (Sum.elim
    (fun e : Q => decide (a=e.1.1 ∨ a=e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a=t.1))) (fun _ => false) p = true
  let C := S.powersetCard 2 \ univ.biUnion fun a => (A a).powersetCard 2
  let L := Fin 8 ⊕ ↥C
  let R : L → Finset P := Sum.elim A Subtype.val
  let G (i j : Fin 4) : P :=
    inl (inl ⟨(⟨i.val, by omega⟩, ⟨j.val+4, by omega⟩), by simp [Fin.lt_def]; omega⟩)
  ∀ t : Finset L, 6 ≤ t.card →
    (∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ R l) → inl 4 ∈ t → inl 5 ∈ t →
    ∃ d : Fin 4 → Fin 4, Function.Bijective d ∧ (∀ i, d i ≠ i) ∧
      ∀ i, ∃ c : ↥C, inr c ∈ t ∧ c.val = {G i 2, G (d i) 3}

def H2 : Prop :=
  let Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
  let P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
  let S := ((univ : Finset Q).filter (fun e =>
    (0xfc02187 : ℕ).testBit (e.1.1.val * (15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = false)).image
    (fun e => (inl (inl e) : P))
  let A (a : Fin 8) := S.filter fun p => Sum.elim (Sum.elim
    (fun e : Q => decide (a=e.1.1 ∨ a=e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a=t.1))) (fun _ => false) p = true
  let C := S.powersetCard 2 \ univ.biUnion fun a => (A a).powersetCard 2
  let L := Fin 8 ⊕ ↥C
  let R : L → Finset P := Sum.elim A Subtype.val
  let G (i j : Fin 4) : P :=
    inl (inl ⟨(⟨i.val, by omega⟩, ⟨j.val+4, by omega⟩), by simp [Fin.lt_def]; omega⟩)
  ∀ (b : ↥C) (F : Finset (Finset L)), b.val = {G 0 0, G 1 1} →
    (F.filter fun t => t.card = 6).card = 12 →
    (F.filter fun t => t.card = 7).card = 32 →
    (F.filter fun t => t.card = 8).card = 5 →
    (∀ t ∈ F, t.card = 6 ∨ t.card = 7 ∨ (t.card = 8 ∧ inr b ∈ t)) →
    (∀ t ∈ F, ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ R l) →
    (∀ t ∈ F, ∀ u ∈ F, t ≠ u → ∀ l ∈ t, ∀ m ∈ t, l ∈ u → m ∈ u → l = m) →
    (∀ a l, inl a ≠ l → Disjoint (A a) (R l) → ∃! t, t ∈ F ∧ inl a ∈ t ∧ l ∈ t) →
    let mark (a z : Fin 8) (w : P) :=
      ∃ t ∈ F, t.card = 6 ∧ inr b ∈ t ∧ inl a ∈ t ∧ inl z ∈ t ∧
        ∃ c : ↥C, inr c ∈ t ∧ c.val = {G 0 1, w}
    mark 2 3 (G 1 0) → mark 6 7 (G 2 0) →
    (∃ t ∈ F, inl 0 ∈ t ∧ inl 1 ∈ t ∧
      ∀ i, ∃ c : ↥C, inr c ∈ t ∧ c.val = {G 2 i, G 3 (![1,2,3,0] i)}) →
    ∀ d : Fin 4 → Fin 4, Function.Bijective d → (∀ i, d i ≠ i) → d 0 = 1 →
      ¬ ∃ t ∈ F, inl 4 ∈ t ∧ inl 5 ∈ t ∧
        ∀ i, ∃ c : ↥C, inr c ∈ t ∧ c.val = {G i 2, G (d i) 3}

def H3 : Prop :=
  let Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
  let P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
  let S := ((univ : Finset Q).filter (fun e =>
    (0xfc02187 : ℕ).testBit (e.1.1.val * (15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = false)).image
    (fun e => (inl (inl e) : P))
  let A (a : Fin 8) := S.filter fun p => Sum.elim (Sum.elim
    (fun e : Q => decide (a=e.1.1 ∨ a=e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a=t.1))) (fun _ => false) p = true
  let C := S.powersetCard 2 \ univ.biUnion fun a => (A a).powersetCard 2
  let L := Fin 8 ⊕ ↥C
  let R : L → Finset P := Sum.elim A Subtype.val
  let G (i j : Fin 4) : P :=
    inl (inl ⟨(⟨i.val, by omega⟩, ⟨j.val+4, by omega⟩), by simp [Fin.lt_def]; omega⟩)
  ∀ (b : ↥C) (F : Finset (Finset L)), b.val = {G 0 0, G 1 1} →
    (F.filter fun t => t.card = 6).card = 12 →
    (F.filter fun t => t.card = 7).card = 32 →
    (F.filter fun t => t.card = 8).card = 5 →
    (∀ t ∈ F, t.card = 6 ∨ t.card = 7 ∨ (t.card = 8 ∧ inr b ∈ t)) →
    (∀ t ∈ F, ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ R l) →
    (∀ t ∈ F, ∀ u ∈ F, t ≠ u → ∀ l ∈ t, ∀ m ∈ t, l ∈ u → m ∈ u → l = m) →
    (∀ a l, inl a ≠ l → Disjoint (A a) (R l) → ∃! t, t ∈ F ∧ inl a ∈ t ∧ l ∈ t) →
    let mark (a z : Fin 8) (w : P) :=
      ∃ t ∈ F, t.card = 6 ∧ inr b ∈ t ∧ inl a ∈ t ∧ inl z ∈ t ∧
        ∃ c : ↥C, inr c ∈ t ∧ c.val = {G 0 1, w}
    mark 2 3 (G 1 0) → mark 6 7 (G 2 0) →
    (∃ t ∈ F, inl 0 ∈ t ∧ inl 1 ∈ t ∧
      ∀ i, ∃ c : ↥C, inr c ∈ t ∧ c.val = {G 2 i, G 3 (![1,2,3,0] i)}) →
    ∀ d : Fin 4 → Fin 4, Function.Bijective d → (∀ i, d i ≠ i) → d 0 = 2 →
      ¬ ∃ t ∈ F, inl 4 ∈ t ∧ inl 5 ∈ t ∧
        ∀ i, ∃ c : ↥C, inr c ∈ t ∧ c.val = {G i 2, G (d i) 3}

def H4 : Prop :=
  let Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
  let P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
  let S := ((univ : Finset Q).filter (fun e =>
    (0xfc02187 : ℕ).testBit (e.1.1.val * (15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = false)).image
    (fun e => (inl (inl e) : P))
  let A (a : Fin 8) := S.filter fun p => Sum.elim (Sum.elim
    (fun e : Q => decide (a=e.1.1 ∨ a=e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a=t.1))) (fun _ => false) p = true
  let C := S.powersetCard 2 \ univ.biUnion fun a => (A a).powersetCard 2
  let L := Fin 8 ⊕ ↥C
  let R : L → Finset P := Sum.elim A Subtype.val
  let G (i j : Fin 4) : P :=
    inl (inl ⟨(⟨i.val, by omega⟩, ⟨j.val+4, by omega⟩), by simp [Fin.lt_def]; omega⟩)
  ∀ (b : ↥C) (F : Finset (Finset L)), b.val = {G 0 0, G 1 1} →
    (F.filter fun t => t.card = 6).card = 12 →
    (F.filter fun t => t.card = 7).card = 32 →
    (F.filter fun t => t.card = 8).card = 5 →
    (∀ t ∈ F, t.card = 6 ∨ t.card = 7 ∨ (t.card = 8 ∧ inr b ∈ t)) →
    (∀ t ∈ F, ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ R l) →
    (∀ t ∈ F, ∀ u ∈ F, t ≠ u → ∀ l ∈ t, ∀ m ∈ t, l ∈ u → m ∈ u → l = m) →
    (∀ a l, inl a ≠ l → Disjoint (A a) (R l) → ∃! t, t ∈ F ∧ inl a ∈ t ∧ l ∈ t) →
    let mark (a z : Fin 8) (w : P) :=
      ∃ t ∈ F, t.card = 6 ∧ inr b ∈ t ∧ inl a ∈ t ∧ inl z ∈ t ∧
        ∃ c : ↥C, inr c ∈ t ∧ c.val = {G 0 1, w}
    mark 2 3 (G 1 0) → mark 6 7 (G 2 0) →
    (∃ t ∈ F, inl 0 ∈ t ∧ inl 1 ∈ t ∧
      ∀ i, ∃ c : ↥C, inr c ∈ t ∧ c.val = {G 2 i, G 3 (![1,2,3,0] i)}) →
    ∀ d : Fin 4 → Fin 4, Function.Bijective d → (∀ i, d i ≠ i) → d 0 = 3 →
      ¬ ∃ t ∈ F, inl 4 ∈ t ∧ inl 5 ∈ t ∧
        ∀ i, ∃ c : ↥C, inr c ∈ t ∧ c.val = {G i 2, G (d i) 3}

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro localMatch forbid1 forbid2 forbid3
  let Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
  let P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
  let S := ((univ : Finset Q).filter (fun e =>
    (0xfc02187 : ℕ).testBit (e.1.1.val * (15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = false)).image
    (fun e => (inl (inl e) : P))
  let A (a : Fin 8) := S.filter fun p => Sum.elim (Sum.elim
    (fun e : Q => decide (a=e.1.1 ∨ a=e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a=t.1))) (fun _ => false) p = true
  let C := S.powersetCard 2 \ univ.biUnion fun a => (A a).powersetCard 2
  let L := Fin 8 ⊕ ↥C
  let R : L → Finset P := Sum.elim A Subtype.val
  let G (i j : Fin 4) : P :=
    inl (inl ⟨(⟨i.val, by omega⟩, ⟨j.val+4, by omega⟩), by simp [Fin.lt_def]; omega⟩)
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2
  rintro ⟨b, hb, F, ⟨h6, h7, h8, sizes, cov, unique, meet⟩, m23, m67, m01⟩
  have hd : Disjoint (A 4) (A 5) := by decide +revert
  obtain ⟨t, ⟨ht, h4, h5⟩, _⟩ := meet 4 (.inl 5) (by simp) hd
  have hsize : 6 ≤ t.card := by
    rcases sizes t ht with h | h | ⟨h, _⟩ <;> omega
  obtain ⟨d, bij, der, pairs⟩ := localMatch t hsize (cov t ht) h4 h5
  have cases0 : d 0 = 1 ∨ d 0 = 2 ∨ d 0 = 3 := by
    have hx := der 0
    generalize d 0 = v at hx ⊢
    fin_cases v
    · exact (hx rfl).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases cases0 with e | e | e
  · exact forbid1 b F hb h6 h7 h8 sizes cov unique meet m23 m67 m01 d bij der e
      ⟨t, ht, h4, h5, pairs⟩
  · exact forbid2 b F hb h6 h7 h8 sizes cov unique meet m23 m67 m01 d bij der e
      ⟨t, ht, h4, h5, pairs⟩
  · exact forbid3 b F hb h6 h7 h8 sizes cov unique meet m23 m67 m01 d bij der e
      ⟨t, ht, h4, h5, pairs⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
