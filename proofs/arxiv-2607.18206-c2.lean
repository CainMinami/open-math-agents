import OMAStatements.S_arxiv_2607_18206_c2
import Mathlib

namespace ErdosKleitmanBg

open OMA.S_arxiv_2607_18206_c2 Finset

variable {n : ℕ}

lemma upset {k : ℕ} {F : Finset (Finset (Fin n))} (hF : MaxKInter k F) :
    ∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F := by
  intro A hA B hAB
  by_contra hB
  apply hF.2 B hB
  intro S hS hne hk
  by_cases hBS : B ∈ S
  · set S' := insert A (S.erase B) with hS'
    have hsub : S' ⊆ F := by
      intro X hX
      rcases mem_insert.mp hX with rfl | hX
      · exact hA
      · have hXS := mem_of_mem_erase hX
        rcases mem_insert.mp (hS hXS) with rfl | h
        · exact absurd hX (notMem_erase _ _)
        · exact h
    have hcard : S'.card ≤ k := by
      calc S'.card ≤ (S.erase B).card + 1 := card_insert_le _ _
        _ = S.card := card_erase_add_one hBS
        _ ≤ k := hk
    obtain ⟨x, hx⟩ := hF.1 S' hsub ⟨A, mem_insert_self _ _⟩ hcard
    refine ⟨x, ?_⟩
    rw [hS', inf_insert] at hx
    rw [← insert_erase hBS, inf_insert]
    simp only [id, Finset.inf_eq_inter, Finset.mem_inter] at hx ⊢
    exact ⟨hAB hx.1, hx.2⟩
  · refine hF.1 S ?_ hne hk
    intro X hX
    rcases mem_insert.mp (hS hX) with rfl | h
    · exact absurd hX hBS
    · exact h

lemma no_compl {k : ℕ} (hk : 2 ≤ k) {F : Finset (Finset (Fin n))} (hF : KInter k F) :
    ∀ A ∈ F, Aᶜ ∉ F := by
  intro A hA hAc
  have hsub : ({A, Aᶜ} : Finset (Finset (Fin n))) ⊆ F := by
    intro X hX; simp only [mem_insert, mem_singleton] at hX
    rcases hX with rfl | rfl <;> assumption
  obtain ⟨x, hx⟩ := hF _ hsub ⟨A, by simp⟩ ((card_insert_le _ _).trans (by simpa using hk))
  simp [inf_insert] at hx

lemma card_bound {k : ℕ} (hk : 2 ≤ k) {F : Finset (Finset (Fin n))} (hF : KInter k F) :
    2 * F.card ≤ 2 ^ n := by
  have hdisj : Disjoint F (F.image compl) := by
    rw [disjoint_left]
    intro A hA hA'
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hA'
    exact no_compl hk hF B hB hA
  have h := card_le_univ (F ∪ F.image compl)
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ compl_injective] at h
  simpa [two_mul, Fintype.card_finset] using h

lemma star_card (h : 0 < n) :
    (univ.filter fun A : Finset (Fin n) => (⟨0, h⟩ : Fin n) ∈ A).card = 2 ^ (n - 1) := by
  set a : Fin n := ⟨0, h⟩
  have e : (univ.filter fun A : Finset (Fin n) => a ∈ A) =
      ((univ : Finset (Fin n)).erase a).powerset.image (insert a) := by
    ext A
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · intro ha
      refine ⟨A.erase a, ?_, insert_erase ha⟩
      intro x hx; simp only [mem_erase] at hx ⊢; exact ⟨hx.1, mem_univ _⟩
    · rintro ⟨B, -, rfl⟩; exact mem_insert_self _ _
  rw [e, card_image_of_injOn, card_powerset, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin]
  intro B hB C hC hBC
  simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hB hC
  have hBa : a ∉ B := fun h => by simpa using hB h
  have hCa : a ∉ C := fun h => by simpa using hC h
  rw [← erase_insert hBa, ← erase_insert hCa]
  exact congrArg (fun X => X.erase a) hBC

lemma star_max {k : ℕ} (hk : 2 ≤ k) (h : 0 < n) :
    MaxKInter k (univ.filter fun A : Finset (Fin n) => (⟨0, h⟩ : Fin n) ∈ A) := by
  set a : Fin n := ⟨0, h⟩
  refine ⟨?_, ?_⟩
  · intro S hS hne _
    refine ⟨a, ?_⟩
    rw [mem_inf]
    intro X hX
    have := hS hX
    simp only [mem_filter, mem_univ, true_and] at this
    exact this
  · intro B hB hK
    have haB : a ∉ B := by simpa using hB
    have hsub : ({B, {a}} : Finset (Finset (Fin n))) ⊆
        insert B (univ.filter fun A : Finset (Fin n) => a ∈ A) := by
      intro X hX
      simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (by simp)
    obtain ⟨x, hx⟩ := hK _ hsub ⟨B, by simp⟩ ((card_insert_le _ _).trans (by simpa using hk))
    simp only [inf_insert, inf_singleton, id, Finset.inf_eq_inter, mem_inter, mem_singleton] at hx
    exact haB (hx.2 ▸ hx.1)

end ErdosKleitmanBg

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_18206_c2.main := by
  intro k hk n
  exact ⟨fun F hF => ⟨ErdosKleitmanBg.upset hF, ErdosKleitmanBg.card_bound hk hF.1⟩,
    fun h => ⟨ErdosKleitmanBg.star_max hk h, ErdosKleitmanBg.star_card h⟩⟩
