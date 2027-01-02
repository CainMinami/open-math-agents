import OMAStatements.S_mo_361197_c2

open OMA.S_mo_361197_c2 Finset
namespace Sparse
variable {n m : ℕ}

theorem inj : Function.Injective (@arc n m) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp [arc]

theorem mem (D : Fin n → Finset (Fin m)) (i : Fin n) (j : Fin m) :
    (i,j) ∈ edges D ↔ j ∈ D i := by simp [edges]

theorem safe {D : Fin n → Finset (Fin m)} {M : Finset (Edge n m)}
    (h : perfect D M) : M ⊆ prune D := by
  rintro ⟨k,j⟩ hk
  refine mem_filter.mpr ⟨h.1 hk, ?_⟩
  intro i hi
  obtain ⟨l,hl,_⟩ := h.2.1 i
  have t := (mem D i l).mp (h.1 hl)
  rw [hi, mem_singleton] at t
  subst l
  exact (h.2.2 j).unique hl hk

theorem row (M : Finset (Edge n m)) (i : Fin n) :
    (M.filter fun e => e.1 = i).card = 1 ↔ ∃! j, (i,j) ∈ M := by
  rw [card_eq_one]
  constructor
  · rintro ⟨⟨k,j⟩,h⟩
    have a := mem_filter.mp (h.symm ▸ mem_singleton_self (k,j) :
      (k,j) ∈ M.filter fun e => e.1 = i)
    have b : k = i := a.2
    subst k
    refine ⟨j,a.1,?_⟩
    intro l hl
    have t : (i,l) ∈ M.filter fun e => e.1 = i := mem_filter.mpr ⟨hl,rfl⟩
    simpa [h] using t
  · rintro ⟨j,hj,u⟩
    refine ⟨(i,j), ?_⟩
    ext ⟨k,l⟩
    simp only [mem_filter, mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨h,e⟩ => ⟨e,u l (e ▸ h)⟩, by rintro ⟨rfl,rfl⟩; exact ⟨hj,rfl⟩⟩
theorem col (M : Finset (Edge n m)) (i : Fin m) :
    (M.filter fun e => e.2 = i).card = 1 ↔ ∃! j, (j,i) ∈ M := by
  rw [card_eq_one]
  constructor
  · rintro ⟨⟨j,k⟩,h⟩
    have a := mem_filter.mp (h.symm ▸ mem_singleton_self (j,k) :
      (j,k) ∈ M.filter fun e => e.2 = i)
    have b : k = i := a.2
    subst k
    refine ⟨j,a.1,?_⟩
    intro l hl
    have t : (l,i) ∈ M.filter fun e => e.2 = i := mem_filter.mpr ⟨hl,rfl⟩
    simpa [h] using t
  · rintro ⟨j,hj,u⟩
    refine ⟨(j,i), ?_⟩
    ext ⟨l,k⟩
    simp only [mem_filter, mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨h,e⟩ => ⟨u l (e ▸ h),e⟩, by rintro ⟨rfl,rfl⟩; exact ⟨hj,rfl⟩⟩

theorem equivFlow (D : Fin n → Finset (Fin m)) (M : Finset (Edge n m)) :
    perfect D M ↔ flow ((prune D).image arc) supply (M.image arc) := by
  unfold flow
  rw [image_subset_image_iff inj, Sum.forall]
  simp only [filter_image, card_image_of_injective _ inj]
  simp [arc, supply, row, col]
  constructor
  · exact fun h => ⟨safe h,h.2⟩
  · exact fun h => ⟨Subset.trans h.1 (filter_subset _ _),h.2⟩

theorem cost (M : Finset (Edge n m)) (w : Edge n m → ℝ) :
    ∑ a ∈ M.image arc, price w a = ∑ e ∈ M, w e := by
  rw [sum_image inj.injOn]
  rfl

theorem recover (D : Fin n → Finset (Fin m)) (F : Finset (Vertex n m × Vertex n m))
    (h : F ⊆ (prune D).image arc) : (decode D F).image arc = F := by
  ext a
  constructor
  · intro ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp he).2
  · intro ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp (h ha)
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,ha⟩,rfl⟩

end Sparse
open Sparse

theorem OMA.solution : type_of% @OMA.S_mo_361197_c2.main := by
  intro n m d D w hd _hw
  refine ⟨?_,fun _ h => safe h,?_,equivFlow D,?_⟩
  · refine card_image_le.trans ((card_le_card (filter_subset _ _)).trans ?_)
    unfold edges
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i : Fin n, d := sum_le_sum fun i _ => card_image_le.trans (hd i)
      _ = n * d := by simp
  · intro i k j hi hik hj
    apply card_lt_card
    refine ⟨filter_subset _ _,fun h => hik ?_⟩
    exact (mem_filter.mp (h ((Sparse.mem D k j).mpr hj))).2 i hi
  · intro s hs
    have h := hs ((prune D).image arc) (price w) supply
    unfold solve
    cases ht : s ((prune D).image arc) (price w) supply with
    | none =>
      rw [ht] at h
      rintro ⟨M,hM⟩
      exact h ⟨_,(equivFlow D M).mp hM⟩
    | some F =>
      rw [ht] at h
      change flow _ _ F ∧ _ at h
      have he := recover D F h.1.1
      refine ⟨(equivFlow D (decode D F)).mpr (he.symm ▸ h.1),?_⟩
      intro N hN
      have a := h.2 _ ((equivFlow D N).mp hN)
      rw [← he, Sparse.cost, Sparse.cost] at a
      exact a
