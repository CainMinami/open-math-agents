import OMAStatements.S_mo_405305_c2

open OMA.S_mo_405305_c2

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

private theorem scan_sound (D : Set (Finset Ω)) (hd : dynkin D)
    (n : ℕ) (P K : Finset (Finset Ω)) (hk : ∀ A ∈ K, A ∈ D) :
    ∀ A ∈ scan n P K, A ∈ D := by
  induction n generalizing P K with
  | zero => exact hk
  | succ n ih =>
    rw [scan]
    split
    · exact hk
    apply ih
    intro A ha
    unfold expand at ha
    rcases Finset.mem_union.mp ha with h | h
    · exact hk A h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp h
      exact hd.2.1 B (hk B (Finset.mem_sdiff.mp hb).1)
    obtain ⟨B, hb, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨C, hc, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hc, dis⟩ := Finset.mem_filter.mp hc
    exact hd.2.2 B (hk B (Finset.mem_sdiff.mp hb).1) C (hk C hc) dis

private theorem new_union {P K : Finset (Finset Ω)} {A B : Finset Ω}
    (ha : A ∈ K) (hp : A ∉ P) (hb : B ∈ K) (h : Disjoint A B) :
    A ∪ B ∈ expand K (K \ P) := by
  exact Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨A, Finset.mem_sdiff.mpr ⟨ha, hp⟩,
      Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hb, h⟩, rfl⟩⟩))

private theorem scan_complete (E : Finset (Finset Ω)) (n : ℕ)
    (P K : Finset (Finset Ω)) (sub : P ⊆ K)
    (fuel : Fintype.card (Finset Ω) ≤ P.card + n)
    (topK : Finset.univ ∈ K) (seed : E ⊆ K)
    (comp : ∀ A ∈ P, Aᶜ ∈ K)
    (join : ∀ A ∈ P, ∀ B ∈ P, Disjoint A B → A ∪ B ∈ K)
    (S : Finset Ω) (hs : generated E S) : S ∈ scan n P K := by
  induction n generalizing P K with
  | zero =>
    have eq : P = K := by
      apply Finset.eq_of_subset_of_card_le sub
      simpa using (Finset.card_le_univ K).trans fuel
    subst P
    exact hs (↑K) ⟨topK, comp, join⟩ (fun _ h => seed h)
  | succ n ih =>
    rw [scan]
    split
    · rename_i eq
      subst P
      exact hs (↑K) ⟨topK, comp, join⟩ (fun _ h => seed h)
    rename_i ne
    have grow : P.card < K.card :=
      Finset.card_lt_card ⟨sub, fun h => ne (Finset.Subset.antisymm sub h)⟩
    have keep : K ⊆ expand K (K \ P) := fun _ h => Finset.mem_union_left _ h
    apply ih K _ keep (by omega) (keep topK) (fun _ h => keep (seed h))
    · intro A ha
      by_cases hp : A ∈ P
      · exact keep (comp A hp)
      exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨A, Finset.mem_sdiff.mpr ⟨ha, hp⟩, rfl⟩))
    · intro A ha B hb dis
      by_cases hA : A ∈ P
      · by_cases hB : B ∈ P
        · exact keep (join A hA B hB dis)
        rw [Finset.union_comm]
        exact new_union hb hB ha dis.symm
      exact new_union ha hA hb dis

theorem OMA.solution : type_of% @OMA.S_mo_405305_c2.main := by
  intro Ω _ _ E A
  have spec (S : Finset Ω) :
      S ∈ scan (2 ^ Fintype.card Ω) ∅ (insert Finset.univ E) ↔ generated E S := by
    constructor
    · intro h D hd he
      apply scan_sound D hd _ _ _ _ S h
      intro B hb
      rcases Finset.mem_insert.mp hb with rfl | hB
      · exact hd.1
      exact he B hB
    · intro h
      exact scan_complete E _ _ _ (Finset.empty_subset _) (by simp [Fintype.card_finset])
        (Finset.mem_insert_self _ _) (Finset.subset_insert _ _) (by simp) (by simp) S h
  simp only [minima, Finset.mem_filter, spec]
