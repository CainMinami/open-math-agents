import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R4
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-
Partition the singleton branch by the number of pair supports.
The incidence budget forces 2s + p ≥ 18, where s counts singletons and
p counts pairs. In particular the first problem covers every configuration
with exactly one singleton. Singleton labels are all distinct.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    (F.CliqueFree 3) →
    (Fᶜ.CliqueFree 7) →
    (∀ i, 1 ≤ (A i).card) →
    (∃ i, (A i).card = 1) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter fun i => y ∈ A i).card ≤ 6) →
    (∀ i, F.degree i + (A i).card ≤ 7) →
    (F.edgeFinset.card ≤ 49) →
    (∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion A).card) →
    (∑ i, (A i).card ≤ 42) → 16 ≤ (univ.filter fun i => (A i).card = 2).card → False

def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    (F.CliqueFree 3) →
    (Fᶜ.CliqueFree 7) →
    (∀ i, 1 ≤ (A i).card) →
    (∃ i, (A i).card = 1) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter fun i => y ∈ A i).card ≤ 6) →
    (∀ i, F.degree i + (A i).card ≤ 7) →
    (F.edgeFinset.card ≤ 49) →
    (∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion A).card) →
    (∑ i, (A i).card ≤ 42) → (univ.filter fun i => (A i).card = 2).card = 15 → 2 ≤ (univ.filter fun i => (A i).card = 1).card → False

def H3 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    (F.CliqueFree 3) →
    (Fᶜ.CliqueFree 7) →
    (∀ i, 1 ≤ (A i).card) →
    (∃ i, (A i).card = 1) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter fun i => y ∈ A i).card ≤ 6) →
    (∀ i, F.degree i + (A i).card ≤ 7) →
    (F.edgeFinset.card ≤ 49) →
    (∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion A).card) →
    (∑ i, (A i).card ≤ 42) → (univ.filter fun i => (A i).card = 2).card = 14 → (univ.filter fun i => (A i).card = 1).card = 2 → False

def H4 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    (F.CliqueFree 3) →
    (Fᶜ.CliqueFree 7) →
    (∀ i, 1 ≤ (A i).card) →
    (∃ i, (A i).card = 1) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter fun i => y ∈ A i).card ≤ 6) →
    (∀ i, F.degree i + (A i).card ≤ 7) →
    (F.edgeFinset.card ≤ 49) →
    (∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion A).card) →
    (∑ i, (A i).card ≤ 42) → (univ.filter fun i => (A i).card = 2).card ≤ 14 → 3 ≤ (univ.filter fun i => (A i).card = 1).card → (univ.filter fun i => (A i).card = 1).card ≤ 7 →
    18 ≤ 2 * (univ.filter fun i => (A i).card = 1).card + (univ.filter fun i => (A i).card = 2).card → False

-- The double count also appears in R4.H2.
private theorem sum_supports (A : Fin 20 → Finset (Fin 7))
    (capacity : ∀ y, (Finset.univ.filter (fun i => y ∈ A i)).card ≤ 6) :
    (∑ i, (A i).card) ≤ 42 := by
  classical
  let r := fun (i : Fin 20) (y : Fin 7) => y ∈ A i
  have top (i : Fin 20) : (Finset.univ.bipartiteAbove r i) = A i := by
    ext y
    simp [r, Finset.bipartiteAbove]
  have counts := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (Finset.univ : Finset (Fin 20))) (t := (Finset.univ : Finset (Fin 7))) r
  simp_rw [top] at counts
  rw [counts]
  calc
    _ ≤ ∑ _ : Fin 7, (6 : Nat) := Finset.sum_le_sum (fun y _ => capacity y)
    _ = 42 := by simp

theorem distribution {A : Fin 20 → Finset (Fin 7)}
    (pos : ∀ i, 1 ≤ (A i).card) (total : ∑ i, (A i).card ≤ 42) : 18 ≤ 2 * (univ.filter fun i => (A i).card = 1).card + (univ.filter fun i => (A i).card = 2).card := by
  have term (i : Fin 20) : 3 ≤ (A i).card + (if (A i).card = 1 then 2 else 0) +
      (if (A i).card = 2 then 1 else 0) := by
    have := pos i
    split_ifs <;> omega
  have hs := sum_le_sum (s := univ) (fun i _ => term i)
  simp only [sum_add_distrib, ← sum_filter, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id, mul_one] at hs
  have := total
  omega

theorem singleton_bound {F : SimpleGraph (Fin 20)} {A : Fin 20 → Finset (Fin 7)}
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion A).card) : (univ.filter fun i => (A i).card = 1).card ≤ 7 := by
  let S := univ.filter fun i => (A i).card = 1
  obtain ⟨y,hy⟩ : ∃ y : Fin 20 → Fin 7, ∀ i ∈ S, A i = {y i} := by
    have ex (i : Fin 20) : ∃ z, i ∉ S ∨ A i = {z} := by
      by_cases hi : i ∈ S
      · obtain ⟨z,hz⟩ := card_eq_one.mp (mem_filter.mp hi).2
        exact ⟨z,Or.inr hz⟩
      · exact ⟨0,Or.inl hi⟩
    choose y hy using ex
    exact ⟨y,fun i hi => (hy i).resolve_left (not_not.mpr hi)⟩
  have inj : Set.InjOn y S := by
    intro i hi j hj e
    have ai := hy i hi
    have aj := hy j hj
    rw [← e] at aj
    by_contra ne
    have non : ¬ F.Adj i j := by
      intro edge
      have bad := apart i j edge
      simp [ai,aj] at bad
    have cl : Fᶜ.IsClique ({i,j} : Finset (Fin 20)) := by
      intro a ha b hb ne'
      simp only [mem_coe,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact (ne' rfl).elim
      · exact ⟨ne',non⟩
      · exact ⟨ne',fun e => non e.symm⟩
      · exact (ne' rfl).elim
    have bad := hall _ cl
    simp [ai,aj,ne] at bad
  change S.card ≤ 7
  rw [← card_image_iff.mpr inj]
  simpa using card_le_univ (S.image y)

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R4.H3 := by
  intro high fifteen two many F A tri free pos one apart cap degree edges
  by_contra bad
  have hall : ∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion A).card :=
    fun I hi => le_of_not_gt fun e => bad ⟨I,hi,e⟩
  have total := sum_supports A cap
  have low := distribution pos total
  by_cases p : 16 ≤ (univ.filter fun i => (A i).card = 2).card
  · exact high F A tri free pos one apart cap degree edges hall total p
  by_cases q : (univ.filter fun i => (A i).card = 2).card = 15
  · exact fifteen F A tri free pos one apart cap degree edges hall total q (by omega)
  by_cases r : (univ.filter fun i => (A i).card = 1).card = 2
  · exact two F A tri free pos one apart cap degree edges hall total (by omega) r
  exact many F A tri free pos one apart cap degree edges hall total (by omega) (by omega) (singleton_bound apart hall) low

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2
