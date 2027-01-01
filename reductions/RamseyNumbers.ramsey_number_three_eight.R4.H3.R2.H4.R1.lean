import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2

/-
Separate profiles with at most two supports of size three or more.
On the remaining profiles, a singleton and sufficiently many pairs
through its label force edges by Hall's inequality.
-/
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1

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
    (∑ i, (A i).card ≤ 42) →
    4 ≤ (univ.filter fun i => (A i).card = 1).card → 18 ≤ (univ.filter fun i => (A i).card ≤ 2).card → False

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
    (∑ i, (A i).card ≤ 42) → (univ.filter fun i => (A i).card = 2).card ≤ 14 → 3 ≤ (univ.filter fun i => (A i).card = 1).card → (univ.filter fun i => (A i).card = 1).card ≤ 7 →
    18 ≤ 2 * (univ.filter fun i => (A i).card = 1).card + (univ.filter fun i => (A i).card = 2).card →
    (univ.filter fun i => (A i).card ≤ 2).card ≤ 17 →
    (∀ (i : Fin 20) (y : Fin 7), A i = {y} → ∀ j, i ≠ j →
      (∀ z ∈ A j, z ≠ y → ∃ k, k ≠ j ∧ A k = {y,z}) → F.Adj i j) → False

theorem forced {F : SimpleGraph (Fin 20)} {A : Fin 20 → Finset (Fin 7)}
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion A).card)
    (i : Fin 20) (y : Fin 7) (hi : A i = {y}) (j : Fin 20) (ne : i ≠ j)
    (pairs : ∀ z ∈ A j, z ≠ y → ∃ k, k ≠ j ∧ A k = {y,z}) : F.Adj i j := by
  by_contra no
  let T := (A j).erase y
  obtain ⟨g, hg⟩ : ∃ g : Fin 7 → Fin 20, ∀ z ∈ T, g z ≠ j ∧ A (g z) = {y,z} := by
    have ex (z : Fin 7) : ∃ k, z ∉ T ∨ k ≠ j ∧ A k = {y,z} := by
      by_cases t : z ∈ T
      · obtain ⟨a,b⟩ := mem_erase.mp t
        obtain ⟨k,e⟩ := pairs z b a
        exact ⟨k,Or.inr e⟩
      exact ⟨i,Or.inl t⟩
    choose w hw using ex
    exact ⟨w,fun z hz => (hw z).resolve_left (not_not.mpr hz)⟩
  have inj : Set.InjOn g T := by
    intro a ha b hb eq
    have t : a ∈ A (g b) := by rw [← eq,(hg a ha).2]; simp
    rw [(hg b hb).2] at t
    exact (mem_singleton.mp ((mem_insert.mp t).resolve_left (mem_erase.mp ha).1))
  let I := insert j (insert i (T.image g))
  have mi : i ∉ T.image g := by
    intro h
    obtain ⟨z,hz,e⟩ := mem_image.mp h
    have t : z ∈ A i := by rw [← e,(hg z hz).2]; simp
    exact (mem_erase.mp hz).1 (mem_singleton.mp (hi ▸ t : z ∈ ({y} : Finset (Fin 7))))
  have mj : j ∉ insert i (T.image g) := by
    intro h
    obtain ⟨z,hz,e⟩ := mem_image.mp ((mem_insert.mp h).resolve_left ne.symm)
    exact (hg z hz).1 e
  have leaf (k : Fin 20) (hk : k ∈ T.image g) : y ∈ A k ∧ ¬ F.Adj j k := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    rw [(hg z hz).2]
    refine ⟨by simp, fun edge => ?_⟩
    apply Finset.disjoint_left.mp (apart j _ edge) (mem_erase.mp hz).2
    rw [(hg z hz).2]
    simp
  have arm (k : Fin 20) (hk : k ∈ insert i (T.image g)) : y ∈ A k ∧ ¬ F.Adj j k := by
    rcases mem_insert.mp hk with rfl | m
    · exact ⟨by simp [hi],fun e => no e.symm⟩
    exact leaf _ m
  have cl : Fᶜ.IsClique I := by
    intro a ha b hb ab
    refine ⟨ab,?_⟩
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
    · exact (ab rfl).elim
    · exact (arm _ hb).2
    · exact fun e => (arm _ ha).2 e.symm
    · exact fun e => Finset.disjoint_left.mp (apart _ _ e) (arm _ ha).1 (arm _ hb).1
  have sub : I.biUnion A ⊆ insert y T := by
    intro z hz
    obtain ⟨k,hk,mem⟩ := mem_biUnion.mp hz
    rcases mem_insert.mp hk with rfl | hk
    · by_cases e : z = y
      · exact mem_insert.mpr (Or.inl e)
      exact mem_insert_of_mem (mem_erase.mpr ⟨e,mem⟩)
    rcases mem_insert.mp hk with rfl | hk
    · exact mem_insert.mpr (Or.inl (mem_singleton.mp (hi ▸ mem : z ∈ ({y} : Finset (Fin 7)))))
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
    rw [(hg a ha).2] at mem
    exact insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem ha)) mem
  have bound := (hall _ cl).trans ((card_le_card sub).trans (card_insert_le y T))
  unfold I at bound
  rw [card_insert_of_notMem mj,card_insert_of_notMem mi,card_image_iff.mpr inj] at bound
  omega

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2.H4 := by
  intro many few F A tri free pos one apart cap deg edges hall total p s b low
  by_cases h : 18 ≤ (univ.filter fun i => (A i).card ≤ 2).card
  · have sub : (univ.filter fun i => (A i).card ≤ 2) ⊆
        (univ.filter fun i => (A i).card = 1) ∪ (univ.filter fun i => (A i).card = 2) := by
      intro i hi
      simp only [mem_filter,mem_univ,true_and,mem_union] at hi ⊢
      have := pos i
      omega
    have bound := (card_le_card sub).trans (card_union_le _ _)
    exact many F A tri free pos one apart cap deg edges hall total (by omega) h
  exact few F A tri free pos one apart cap deg edges hall total p s b low (by omega) (forced apart hall)

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H4_R1
