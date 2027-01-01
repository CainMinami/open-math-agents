import OMAStatements.S_mo_351608_c2

open Finset OMA.S_mo_351608_c2

private theorem cancelMissing {α : Type} [DecidableEq α] (s : Finset α) :
    (∑ t ∈ s.powerset, (-1 : ℤ)^t.card) = if s = ∅ then 1 else 0 := by
  have h := prod_add (fun _ : α => (-1 : ℤ)) (fun _ => 1) s
  by_cases hs : s = ∅
  · simp [hs]
  · simpa [hs, card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hs)] using h.symm

private theorem countCovers {α : Type} [DecidableEq α] (W : Finset α)
    (F : Finset (Finset α)) (k : ℕ) :
    (↑(((F.powersetCard k).filter fun P => W ⊆ P.biUnion id).card) : ℤ) =
      ∑ S ∈ W.powerset, (-1 : ℤ)^S.card *
        ↑(Nat.choose (F.filter (fun B => Disjoint B S)).card k) := by
  classical
  have avoid (S : Finset α) :
      (F.filter (fun B => Disjoint B S)).powersetCard k =
        (F.powersetCard k).filter (fun P => Disjoint (P.biUnion id) S) := by
    ext P
    simp only [mem_filter, mem_powersetCard, disjoint_biUnion_left, id_eq,
      Finset.subset_iff, mem_filter]
    grind
  simp_rw [← card_powersetCard, avoid, ← sum_boole, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun P _ => ?_
  have missing : W.powerset.filter (fun S => Disjoint (P.biUnion id) S) =
      (W \ P.biUnion id).powerset := by
    ext S
    simp only [mem_filter, mem_powerset, subset_sdiff, disjoint_comm]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, missing, cancelMissing]
  simp only [sdiff_eq_empty_iff_subset]

private theorem exactCover {α : Type} [DecidableEq α] (P : Finset (Finset α))
    (h : (P.biUnion id).card = ∑ B ∈ P, B.card) :
    (P : Set (Finset α)).PairwiseDisjoint id := by
  let f : (Σ _ : Finset α, α) → α := fun x => x.2
  have he : (P.sigma id).image f = P.biUnion id := by
    ext x
    simp [f]
  have hi : Set.InjOn f ↑(P.sigma id) := by
    rw [← card_image_iff, he, card_sigma]
    exact h
  intro A hA B hB hab
  apply Finset.disjoint_left.mpr
  intro x ha hb
  have eq : (⟨A,x⟩ : Σ _ : Finset α, α) = ⟨B,x⟩ :=
    hi (mem_sigma.mpr ⟨hA, ha⟩) (mem_sigma.mpr ⟨hB, hb⟩) rfl
  exact hab (congrArg Sigma.fst eq)

theorem OMA.solution : type_of% @OMA.S_mo_351608_c2.main := by
  classical
  intro n
  rw [← countCovers]
  suffices partitions n = ((blocks n).powersetCard (2^n + 1)).filter
      (fun P => words n ⊆ P.biUnion id) by rw [this]
  unfold partitions
  apply filter_congr
  intro P hp
  obtain ⟨hP, hc⟩ := mem_powersetCard.mp hp
  have block (B) (hb : B ∈ P) : B ⊆ words n ∧ B.card = 2^n - 1 :=
    mem_powersetCard.mp (mem_filter.mp (hP hb)).1
  constructor
  · exact fun h => h.1.ge
  intro h
  have eq : P.biUnion id = words n := by
    refine Subset.antisymm ?_ h
    intro x hx
    obtain ⟨B, hb, hx⟩ := mem_biUnion.mp hx
    exact (block B hb).1 hx
  refine ⟨eq, exactCover P ?_⟩
  rw [eq, sum_congr rfl (fun B hb => (block B hb).2), sum_const, smul_eq_mul, hc]
  simp only [words, card_erase_of_mem (mem_univ _), card_univ, Word,
    Fintype.card_fun, Fintype.card_fin]
  rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, Nat.mul_comm 2 n, pow_mul]
  have hp : 0 < 2^n := by positivity
  have he : 2^n = (2^n - 1) + 1 := by omega
  generalize 2^n - 1 = a at he ⊢
  rw [he]
  exact Nat.sub_eq_of_eq_add (by ring)
