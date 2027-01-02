import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1_H2_R1_H4_R1_H2_R1

/- Partition by support counts or by disjoint intervals of the maximum score. -/
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1
open Finset SimpleGraph
open scoped Classical

private theorem pick {α : Type} [Fintype α] (P : α → Prop) (f : α → Nat)
    (a : α) (ha : P a) : ∃ b, P b ∧ ∀ c, P c → f c ≤ f b := by
  obtain ⟨b,hb,mb⟩ := exists_max_image (univ.filter P) f ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  exact ⟨b,(mem_filter.mp hb).2,fun c hc => mb _ (mem_filter.mpr ⟨mem_univ _,hc⟩)⟩

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (s k : Nat),
    G.CliqueFree 3 → Gᶜ.CliqueFree 7 →
    (let P := fun B : Fin 20 → Finset (Fin 7) =>
      (∀ i j, G.Adj i j → Disjoint (B i) (B j)) ∧
      (∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion B).card) ∧
      (∀ i, 1 ≤ (B i).card) ∧
      (univ.filter fun i => (B i).card ≤ 1).card = s ∧
      (univ.filter fun i => (B i).card ≤ 2).card = k ∧
      (∀ y, (univ.filter fun i => y ∈ B i).card ≤ 6) ∧
      (∑ i, (B i).card ≤ 42)
     let v := fun B : Fin 20 → Finset (Fin 7) => ∑ i, (2 : Nat) ^ (5 * ((8 - (B i).card)*128 - (∑ z ∈ B i, 2 ^ z.val)))
     P A → (∀ B, P B → v B ≤ v A) →
     ((s = 3 ∧ k = 15) ∨ (s = 3 ∧ k = 16) ∨ (s = 4 ∧ k = 14) ∨ (s = 4 ∧ k = 15) ∨ (s = 4 ∧ k = 16) ∨ (s = 5 ∧ k = 13)) →
     0 ≤ v A → False)

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (s k : Nat),
    G.CliqueFree 3 → Gᶜ.CliqueFree 7 →
    (let P := fun B : Fin 20 → Finset (Fin 7) =>
      (∀ i j, G.Adj i j → Disjoint (B i) (B j)) ∧
      (∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion B).card) ∧
      (∀ i, 1 ≤ (B i).card) ∧
      (univ.filter fun i => (B i).card ≤ 1).card = s ∧
      (univ.filter fun i => (B i).card ≤ 2).card = k ∧
      (∀ y, (univ.filter fun i => y ∈ B i).card ≤ 6) ∧
      (∑ i, (B i).card ≤ 42)
     let v := fun B : Fin 20 → Finset (Fin 7) => ∑ i, (2 : Nat) ^ (5 * ((8 - (B i).card)*128 - (∑ z ∈ B i, 2 ^ z.val)))
     P A → (∀ B, P B → v B ≤ v A) →
     ((s = 5 ∧ k = 14) ∨ (s = 5 ∧ k = 15) ∨ (s = 5 ∧ k = 16) ∨ (s = 6 ∧ k = 12)) →
     0 ≤ v A → False)

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (s k : Nat),
    G.CliqueFree 3 → Gᶜ.CliqueFree 7 →
    (let P := fun B : Fin 20 → Finset (Fin 7) =>
      (∀ i j, G.Adj i j → Disjoint (B i) (B j)) ∧
      (∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion B).card) ∧
      (∀ i, 1 ≤ (B i).card) ∧
      (univ.filter fun i => (B i).card ≤ 1).card = s ∧
      (univ.filter fun i => (B i).card ≤ 2).card = k ∧
      (∀ y, (univ.filter fun i => y ∈ B i).card ≤ 6) ∧
      (∑ i, (B i).card ≤ 42)
     let v := fun B : Fin 20 → Finset (Fin 7) => ∑ i, (2 : Nat) ^ (5 * ((8 - (B i).card)*128 - (∑ z ∈ B i, 2 ^ z.val)))
     P A → (∀ B, P B → v B ≤ v A) →
     ((s = 6 ∧ k = 13) ∨ (s = 6 ∧ k = 14) ∨ (s = 6 ∧ k = 15) ∨ (s = 7 ∧ k = 11)) →
     0 ≤ v A → False)

def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (s k : Nat),
    G.CliqueFree 3 → Gᶜ.CliqueFree 7 →
    (let P := fun B : Fin 20 → Finset (Fin 7) =>
      (∀ i j, G.Adj i j → Disjoint (B i) (B j)) ∧
      (∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion B).card) ∧
      (∀ i, 1 ≤ (B i).card) ∧
      (univ.filter fun i => (B i).card ≤ 1).card = s ∧
      (univ.filter fun i => (B i).card ≤ 2).card = k ∧
      (∀ y, (univ.filter fun i => y ∈ B i).card ≤ 6) ∧
      (∑ i, (B i).card ≤ 42)
     let v := fun B : Fin 20 → Finset (Fin 7) => ∑ i, (2 : Nat) ^ (5 * ((8 - (B i).card)*128 - (∑ z ∈ B i, 2 ^ z.val)))
     P A → (∀ B, P B → v B ≤ v A) →
     ((s = 7 ∧ k = 12) ∨ (s = 7 ∧ k = 13) ∨ (s = 7 ∧ k = 14) ∨ (s = 7 ∧ k = 15)) →
     0 ≤ v A → False)

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1_H2_R1_H4_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 G A tri free pos _ apart cap _ _ hall total _ first last low bd _ sev six
  let P := univ.filter fun i => (A i).card = 1
  let Q := univ.filter fun i => (A i).card = 2
  let U := univ.filter fun i => (A i).card ≤ 2
  have eq : P ∪ Q = U := by
    ext i
    have := pos i
    simp only [P,Q,U,mem_union,mem_filter,mem_univ,true_and]
    omega
  have dis : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have e := (mem_filter.mp hi).2
    have f := (mem_filter.mp hj).2
    omega
  let sCount := P.card
  let pCount := Q.card
  let kCount := U.card
  have hc : kCount = sCount + pCount := by
    unfold kCount sCount pCount
    rw [← eq,card_union_of_disjoint dis]
  have lo : 18 ≤ 2*sCount + pCount := low
  have same : (univ.filter fun i => (A i).card ≤ 1) = P := by
    ext i
    have := pos i
    simp only [P,mem_filter,mem_univ,true_and]
    omega
  have b1 : 3 ≤ sCount := first
  have b2 : sCount ≤ 7 := last
  have b3 : kCount ≤ 16 := bd
  have b4 : sCount = 7 → kCount ≤ 15 := sev
  have b5 : sCount = 6 → kCount ≤ 15 := six
  let valid := fun B : Fin 20 → Finset (Fin 7) =>
      (∀ i j, G.Adj i j → Disjoint (B i) (B j)) ∧
      (∀ I : Finset (Fin 20), Gᶜ.IsClique I → I.card ≤ (I.biUnion B).card) ∧
      (∀ i, 1 ≤ (B i).card) ∧
      (univ.filter fun i => (B i).card ≤ 1).card = sCount ∧
      (univ.filter fun i => (B i).card ≤ 2).card = kCount ∧
      (∀ y, (univ.filter fun i => y ∈ B i).card ≤ 6) ∧
      (∑ i, (B i).card ≤ 42)
  let v := fun B : Fin 20 → Finset (Fin 7) => ∑ i, (2 : Nat) ^ (5 * ((8 - (B i).card)*128 - (∑ z ∈ B i, 2 ^ z.val)))
  have ok : valid A := ⟨apart,hall,pos,by rw [same],rfl,cap,total⟩
  obtain ⟨B,hB,maxB⟩ := pick valid v A ok
  rcases (show sCount = 3 ∨ sCount = 4 ∨ sCount = 5 ∨ sCount = 6 ∨ sCount = 7 by omega) with hs|hs|hs|hs|hs
  · rcases (show kCount = 15 ∨ kCount = 16 by omega) with hk|hk
    · exact h1 G B sCount kCount tri free hB maxB (Or.inl ⟨hs,hk⟩) (Nat.zero_le _)
    · exact h1 G B sCount kCount tri free hB maxB (Or.inr (Or.inl ⟨hs,hk⟩)) (Nat.zero_le _)
  · rcases (show kCount = 14 ∨ kCount = 15 ∨ kCount = 16 by omega) with hk|hk|hk
    · exact h1 G B sCount kCount tri free hB maxB (Or.inr (Or.inr (Or.inl ⟨hs,hk⟩))) (Nat.zero_le _)
    · exact h1 G B sCount kCount tri free hB maxB (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs,hk⟩)))) (Nat.zero_le _)
    · exact h1 G B sCount kCount tri free hB maxB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs,hk⟩))))) (Nat.zero_le _)
  · rcases (show kCount = 13 ∨ kCount = 14 ∨ kCount = 15 ∨ kCount = 16 by omega) with hk|hk|hk|hk
    · exact h1 G B sCount kCount tri free hB maxB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hs,hk⟩))))) (Nat.zero_le _)
    · exact h2 G B sCount kCount tri free hB maxB (Or.inl ⟨hs,hk⟩) (Nat.zero_le _)
    · exact h2 G B sCount kCount tri free hB maxB (Or.inr (Or.inl ⟨hs,hk⟩)) (Nat.zero_le _)
    · exact h2 G B sCount kCount tri free hB maxB (Or.inr (Or.inr (Or.inl ⟨hs,hk⟩))) (Nat.zero_le _)
  · rcases (show kCount = 12 ∨ kCount = 13 ∨ kCount = 14 ∨ kCount = 15 by omega) with hk|hk|hk|hk
    · exact h2 G B sCount kCount tri free hB maxB (Or.inr (Or.inr (Or.inr ⟨hs,hk⟩))) (Nat.zero_le _)
    · exact h3 G B sCount kCount tri free hB maxB (Or.inl ⟨hs,hk⟩) (Nat.zero_le _)
    · exact h3 G B sCount kCount tri free hB maxB (Or.inr (Or.inl ⟨hs,hk⟩)) (Nat.zero_le _)
    · exact h3 G B sCount kCount tri free hB maxB (Or.inr (Or.inr (Or.inl ⟨hs,hk⟩))) (Nat.zero_le _)
  · rcases (show kCount = 11 ∨ kCount = 12 ∨ kCount = 13 ∨ kCount = 14 ∨ kCount = 15 by omega) with hk|hk|hk|hk|hk
    · exact h3 G B sCount kCount tri free hB maxB (Or.inr (Or.inr (Or.inr ⟨hs,hk⟩))) (Nat.zero_le _)
    · exact h4 G B sCount kCount tri free hB maxB (Or.inl ⟨hs,hk⟩) (Nat.zero_le _)
    · exact h4 G B sCount kCount tri free hB maxB (Or.inr (Or.inl ⟨hs,hk⟩)) (Nat.zero_le _)
    · exact h4 G B sCount kCount tri free hB maxB (Or.inr (Or.inr (Or.inl ⟨hs,hk⟩))) (Nat.zero_le _)
    · exact h4 G B sCount kCount tri free hB maxB (Or.inr (Or.inr (Or.inr ⟨hs,hk⟩))) (Nat.zero_le _)

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1
