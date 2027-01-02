import OMAStatements.S_mo_317062_c2
import Mathlib

/-!
Proof. Write `S = F ∪ {v}`; `S` is a non-face and `F` is a maximal face inside `S`. If the
minimal non-face `G ⊆ S` is unique, a maximal face `M ⊆ S` misses at most one point of `S`: for
`u ∉ M` the non-face `M ∪ {u}` contains `G`, and `G ⊄ M`, so `u` is the one point of `G \ M`.
If `S` is pure and `G₁ ≠ G₂` are minimal non-faces in `S`, pick `w ∈ G₁ \ G₂`, extend `G₁ \ {w}`
to a maximal face `M = S \ {u}`; then `u ∈ G₁ ∩ G₂` and `u ∉ G₁ \ {w}`, so `u = w ∉ G₂`.
-/

namespace W8MO317062

open OMA.S_mo_317062_c2

variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
lemma exists_min (Δ : Set (Finset α)) (T : Finset α) (hT : T ∉ Δ) :
    ∃ G, IsMinNonface Δ G ∧ G ⊆ T := by
  classical
  obtain ⟨G, hG, hmin⟩ := Finset.exists_min_image (T.powerset.filter (fun K => K ∉ Δ))
    Finset.card ⟨T, by simp [hT]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hG hmin
  refine ⟨G, ⟨hG.2, fun H hH => ?_⟩, hG.1⟩
  by_contra hH'
  have := hmin H ⟨hH.subset.trans hG.1, hH'⟩
  exact absurd (Finset.card_lt_card hH) (not_lt.2 this)

omit [DecidableEq α] in
lemma exists_max (Δ : Set (Finset α)) (S A : Finset α) (hA : A ∈ Δ) (hAS : A ⊆ S) :
    ∃ M, IsMaxIn Δ S M ∧ A ⊆ M := by
  classical
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image (S.powerset.filter (fun K => K ∈ Δ ∧ A ⊆ K))
    Finset.card ⟨A, by simp [hA, hAS]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hM hmax
  refine ⟨M, ⟨hM.2.1, hM.1, fun K hK hMK hKS => ?_⟩, hM.2.2⟩
  exact (Finset.eq_of_subset_of_card_le hMK (hmax K ⟨hKS, hK, hM.2.2.trans hMK⟩)).symm

end W8MO317062

open OMA.S_mo_317062_c2 W8MO317062 in
theorem OMA.solution : type_of% @OMA.S_mo_317062_c2.main := by
  intro α _ Δ hd F hF v hv
  set S := insert v F with hSdef
  have hSn : S ∉ Δ := by
    intro h
    have := hF.2 S h (Finset.subset_insert v F)
    exact hv (this ▸ Finset.mem_insert_self v F)
  have hFmax : IsMaxIn Δ S F := ⟨hF.1, Finset.subset_insert v F, fun K hK hFK _ => hF.2 K hK hFK⟩
  have hcardS : S.card = F.card + 1 := Finset.card_insert_of_notMem hv
  -- every non-face inside `S` is not inside a face
  have notsub : ∀ G M : Finset α, G ∉ Δ → M ∈ Δ → ¬ G ⊆ M := fun G M hG hM h => hG (hd M G hM h)
  constructor
  · rintro ⟨G0, ⟨hG0, hG0S⟩, huniq⟩
    have key : ∀ M, IsMaxIn Δ S M → M.card = F.card := by
      intro M hM
      obtain ⟨g, hgG, hgM⟩ := Finset.not_subset.1 (notsub G0 M hG0.1 hM.1)
      have hsub : S \ M ⊆ {g} := by
        intro u hu
        rw [Finset.mem_sdiff] at hu
        have hins : insert u M ∉ Δ := by
          intro h
          have := hM.2.2 _ h (Finset.subset_insert u M) (Finset.insert_subset hu.1 hM.2.1)
          exact hu.2 (this ▸ Finset.mem_insert_self u M)
        obtain ⟨G, hG, hGsub⟩ := exists_min Δ _ hins
        have hGS : G ⊆ S := hGsub.trans (Finset.insert_subset hu.1 hM.2.1)
        have := huniq G ⟨hG, hGS⟩
        subst this
        have := hGsub hgG
        rw [Finset.mem_insert] at this
        rcases this with h | h
        · exact Finset.mem_singleton.2 h.symm
        · exact absurd h hgM
      have hne : (S \ M).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro h
        exact hSn (hd M S hM.1 h)
      have h1 : (S \ M).card = 1 := by
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_singleton] at h2
        have := hne.card_pos
        omega
      rw [Finset.card_sdiff_of_subset hM.2.1, hcardS] at h1
      have := Finset.card_le_card hM.2.1
      omega
    intro M N hM hN
    rw [key M hM, key N hN]
  · intro hpure
    obtain ⟨G0, hG0, hG0S⟩ := exists_min Δ S hSn
    refine ⟨G0, ⟨hG0, hG0S⟩, ?_⟩
    rintro G1 ⟨hG1, hG1S⟩
    have hvin : ∀ G, IsMinNonface Δ G → G ⊆ S → v ∈ G := by
      intro G hG hGS
      by_contra hvG
      have : G ⊆ F := by
        intro x hx
        have := hGS hx
        rw [Finset.mem_insert] at this
        rcases this with h | h
        · exact absurd (h ▸ hx) hvG
        · exact h
      exact notsub G F hG.1 hF.1 this
    by_contra hne
    -- symmetric argument: for distinct minimal non-faces `A, B` in `S`, contradiction
    have main_arg : ∀ A B, IsMinNonface Δ A → A ⊆ S → IsMinNonface Δ B → B ⊆ S → ¬ A ⊆ B →
        False := by
      intro A B hA hAS hB hBS hAB
      obtain ⟨w, hwA, hwB⟩ := Finset.not_subset.1 hAB
      have hEr : A.erase w ∈ Δ := hA.2 _ (Finset.erase_ssubset hwA)
      obtain ⟨M, hM, hEM⟩ := exists_max Δ S (A.erase w) hEr ((Finset.erase_subset w A).trans hAS)
      have hcM : M.card = F.card := hpure M F hM hFmax
      have h1 : (S \ M).card = 1 := by
        rw [Finset.card_sdiff_of_subset hM.2.1, hcardS, hcM]; omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.1 h1
      have inG : ∀ G, G ∉ Δ → G ⊆ S → u ∈ G := by
        intro G hG hGS
        obtain ⟨g, hgG, hgM⟩ := Finset.not_subset.1 (notsub G M hG hM.1)
        have : g ∈ S \ M := Finset.mem_sdiff.2 ⟨hGS hgG, hgM⟩
        rw [hu, Finset.mem_singleton] at this
        exact this ▸ hgG
      have huA := inG A hA.1 hAS
      have huB := inG B hB.1 hBS
      have huM : u ∉ M := by
        have : u ∈ S \ M := by rw [hu]; exact Finset.mem_singleton_self u
        exact (Finset.mem_sdiff.1 this).2
      have : u = w := by
        by_contra h
        exact huM (hEM (Finset.mem_erase.2 ⟨h, huA⟩))
      exact hwB (this ▸ huB)
    rcases em (G1 ⊆ G0) with h | h
    · rcases em (G0 ⊆ G1) with h' | h'
      · exact hne (Finset.Subset.antisymm h h')
      · exact main_arg G0 G1 hG0 hG0S hG1 hG1S h'
    · exact main_arg G1 G0 hG1 hG1S hG0 hG0S h
