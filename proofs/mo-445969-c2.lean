import OMAStatements.S_mo_445969_c2

namespace OMA.S_mo_445969_c2
variable {A B : Type} [DecidableEq A]

def Good (D : (A → F) →ₗ[F] (B → F)) (bs : List B) (P : E A) : Prop :=
  (∀ x, ∀ b ∈ bs, D (P x) b = 0) ∧
  (∀ x, (∀ b ∈ bs, D x b = 0) → P x = x) ∧
  (∀ i, P (unitVec i) ≠ 0 → ∀ x, P x i = x i)

lemma clear_apply (r : (A → F) →ₗ[F] F) (P : E A) (i : A) (x : A → F) :
    clearRow r P i x = P x - (r (P (unitVec i)))⁻¹ • r (P x) • P (unitVec i) := by
  rfl

lemma pivot (D : (A → F) →ₗ[F] (B → F)) (bs : List B) (P : E A)
    (h : Good D bs P) (b : B) (i : A) (hi : D (P (unitVec i)) b ≠ 0) :
    Good D (b :: bs) (clearRow ((LinearMap.proj b).comp D) P i) := by
  obtain ⟨hs, hf, hc⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro x c hmem
    rw [clear_apply, map_sub, map_smul, map_smul]
    simp only [Pi.sub_apply, Pi.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul]
    rcases List.mem_cons.mp hmem with rfl | hm
    · field_simp; simp
    · simp [hs x c hm, hs (unitVec i) c hm]

  · intro x hx
    rw [clear_apply, hf x (fun c hc => hx c (List.mem_cons_of_mem _ hc))]
    simp [hx b (by simp)]
  · intro j hj x
    have hj' : P (unitVec j) ≠ 0 := by
      intro hz
      apply hj
      simp [clear_apply, hz]
    have hji : j ≠ i := by
      rintro rfl
      apply hj
      simp [clear_apply, smul_smul, hi]
    rw [clear_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hc j hj', hc j hj']
    simp [unitVec, hji]
variable [Fintype A]

lemma expandVec (x : A → F) : (∑ i, x i • unitVec i) = x := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [unitVec]
  · intro i _ hij
    simp [unitVec, Ne.symm hij]
  · simp

lemma reduce_good (D : (A → F) →ₗ[F] (B → F)) (cols : List A)
    (all : ∀ i, i ∈ cols) (bs : List B) : Good D bs (reduceRows D cols bs) := by
  induction bs with
  | nil => simp [Good, reduceRows]
  | cons b bs ih =>
    rw [reduceRows]
    split
    · rename_i hn
      have hz : ∀ i, D (reduceRows D cols bs (unitVec i)) b = 0 := by
        intro i
        by_contra hne
        exact List.find?_eq_none.mp hn i (all i) (decide_eq_true hne)
      refine ⟨?_, fun x hx => ih.2.1 x (fun c hc => hx c (List.mem_cons_of_mem _ hc)), ih.2.2⟩
      intro x c hc
      rcases List.mem_cons.mp hc with rfl | hm
      · rw [← expandVec x, map_sum, map_sum, Finset.sum_apply]
        simp [hz]
      · exact ih.1 x c hm
    · rename_i i hi
      apply pivot D bs _ ih b i
      have hp := List.find?_some hi
      exact of_decide_eq_true hp

lemma mem_indices {k n : ℕ} (a : C k n) : a ∈ indices k n := by
  simp [indices, ordered]

end OMA.S_mo_445969_c2
open OMA.S_mo_445969_c2

theorem OMA.solution : type_of% @OMA.S_mo_445969_c2.main := by
  intro k n
  have h : Good (differential k n) (indices (k+1) n) (columns k n) :=
    reduce_good _ _ mem_indices _
  have ind : LinearIndependent F (cocycle k n) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hc := h.2.2 i.val (Finset.mem_filter.mp i.property).2
    have he := congrFun hg i.val
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i hi] at he
    · simpa [cocycle, hc, unitVec] using he
    · intro j _ hji
      have hne : i.val ≠ j.val := fun e => hji (Subtype.ext e.symm)
      simp [cocycle, hc, unitVec, hne]
  have sp : Submodule.span F (Set.range (cocycle k n)) = LinearMap.ker (differential k n) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      apply LinearMap.mem_ker.mpr
      exact funext (fun b => h.1 _ b (mem_indices b))
    · intro x hx
      have hz := LinearMap.mem_ker.mp hx
      have fix := h.2.1 x (fun b _ => by rw [hz]; rfl)
      rw [← fix, ← expandVec x, map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul]
      apply Submodule.smul_mem
      by_cases hi : columns k n (unitVec i) = 0
      · rw [hi]
        exact Submodule.zero_mem _
      · apply Submodule.subset_span
        exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, rfl⟩
  refine ⟨ind, sp, ?_⟩
  rw [← sp, finrank_span_eq_card ind, Fintype.card_coe]
