import OMAStatements.S_mo_481906_c2
open OMA.S_mo_481906_c2
open Finset Submodule Module

namespace CliqueReduction
variable {n : ℕ}
noncomputable def axes (t : Finset (Fin n)) :=
  span ℚ (Set.range fun i : ↥t => unitVec (some i.val))

lemma axis {t : Finset (Fin n)} {i : Fin n} (hi : i ∈ t) :
    unitVec (some i) ∈ axes t :=
  subset_span ⟨⟨i, hi⟩, rfl⟩

lemma dim (t : Finset (Fin n)) : finrank ℚ (axes t) = t.card := by
  have h := (Pi.basisFun ℚ (Cols n)).linearIndependent.comp
    (fun i : ↥t => some i.val) (by intro a b e; exact Subtype.ext (Option.some.inj e))
  simp only [Function.comp_def, Pi.basisFun_apply] at h
  unfold axes unitVec
  simpa using finrank_eq_card_basis (Basis.span h)

lemma outside {t : Finset (Fin n)} {v : Cols n → ℚ} (hv : v ∈ axes t)
    (x : Cols n) (hx : ∀ i ∈ t, x ≠ some i) : v x = 0 := by
  unfold axes at hv
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact Pi.single_eq_of_ne (hx _ i.property) _
  | zero => rfl
  | add a b _ _ ha hb => simp [ha, hb]
  | smul a b _ hb => simp [hb]

lemma pairRow {G : Fin n → Fin n → Bool} {i j : Fin n} {t : Finset (Fin n)}
    (h : encode G (.inr (i,j)) ∈ axes t) :
    i ∈ t ∧ j ∈ t ∧ (i ≠ j → G i j = true) := by
  by_cases e : i = j
  · subst j
    simp [encode] at h
    have hi : i ∈ t := by
      by_contra hn
      have z := outside h (some i) (by simp [hn])
      simp [unitVec] at z
    exact ⟨hi, hi, by simp⟩
  by_cases g : G i j = true
  · simp [encode, e, g] at h
    refine ⟨?_, ?_, fun _ => g⟩
    · by_contra hn
      have z := outside h (some i) (by simp [hn])
      simp [unitVec, e] at z
    · by_contra hn
      have z := outside h (some j) (by simp [hn])
      simp [unitVec, Ne.symm e] at z
  · simp [encode, e, g] at h
    have z := outside h none (by simp)
    simp [unitVec] at z

lemma reduction (G : Fin n → Fin n → Bool) (k : ℕ) :
    clique G k ↔ feasible (encode G) (k * copies n + k * k) k := by
  classical
  constructor
  · rintro ⟨t, ht, adj⟩
    refine ⟨(t ×ˢ (univ : Finset (Fin (copies n)))).disjSum (t ×ˢ t),
      by simp [ht], ?_⟩
    rw [← ht, ← dim t]
    apply Submodule.finrank_mono
    apply span_le.mpr
    rintro _ ⟨r, hr, rfl⟩
    rcases r with ⟨i,b⟩ | ⟨i,j⟩
    · simp at hr
      exact axis hr
    · simp at hr
      by_cases e : i = j
      · simpa [encode, e] using axis hr.2
      · simpa [encode, e, adj i hr.1 j hr.2 e] using
          (axes t).add_mem (axis hr.1) (axis hr.2)
  · rintro ⟨s, hs, hr⟩
    let W := span ℚ (encode G '' (s : Set (Rows n)))
    let t := univ.filter fun i : Fin n => unitVec (some i) ∈ W
    have incl : axes t ≤ W := by
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact (mem_filter.mp i.property).2
    have small : t.card ≤ k := by
      rw [← dim]
      exact (Submodule.finrank_mono incl).trans hr
    have left : s.toLeft ⊆ t ×ˢ univ := by
      rintro ⟨i,b⟩ h
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩
      exact subset_span ⟨.inl (i,b), mem_toLeft.mp h, rfl⟩
    have hl := card_le_card left
    rw [card_product, card_univ, Fintype.card_fin] at hl
    have total := card_toLeft_add_card_toRight (u := s)
    have ht : t.card = k := by
      apply le_antisymm small
      by_contra! lt
      have bound := Nat.mul_le_mul_right (copies n) lt
      rw [Nat.succ_mul] at bound
      have hmax := card_le_univ s.toRight
      rw [Fintype.card_prod, Fintype.card_fin] at hmax
      have big : copies n = n * n + 1 := rfl
      omega
    have eq : axes t = W :=
      Submodule.eq_of_le_of_finrank_le incl (by rw [dim, ht]; exact hr)
    have edge : ∀ i j, (i,j) ∈ s.toRight →
        i ∈ t ∧ j ∈ t ∧ (i ≠ j → G i j = true) := by
      intro i j hij
      apply pairRow
      rw [eq]
      exact subset_span ⟨.inr (i,j), mem_toRight.mp hij, rfl⟩
    have right : s.toRight = t ×ˢ t := by
      apply eq_of_subset_of_card_le
      · rintro ⟨i,j⟩ hij
        exact mem_product.mpr ⟨(edge i j hij).1, (edge i j hij).2.1⟩
      · rw [card_product, ht]
        rw [ht] at hl
        omega
    refine ⟨t, ht, fun i hi j hj => (edge i j ?_).2.2⟩
    rw [right]
    exact mem_product.mpr ⟨hi,hj⟩

lemma binary (G : Fin n → Fin n → Bool) (r : Rows n) (c : Cols n) :
    encode G r c = 0 ∨ encode G r c = 1 := by
  rcases r with ⟨i,b⟩ | ⟨i,j⟩
  · simp [encode, unitVec, Pi.single_apply]
    exact or_iff_not_imp_left.mpr not_not.mp
  · simp only [encode, Sum.elim_inr, unitVec]
    split_ifs <;> simp [Pi.single_apply] <;> first | exact or_iff_not_imp_left.mpr not_not.mp | (split_ifs <;> simp_all)

end CliqueReduction

theorem OMA.solution : type_of% @OMA.S_mo_481906_c2.main := by
  intro n k hk
  have rows : Fintype.card (Rows n) = n * (n * n + 1) + n * n := by
    unfold Rows
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rfl
  refine ⟨rows, by simp [Cols], ?_, ?_, fun G => CliqueReduction.reduction G k⟩
  · rw [rows]
    exact Nat.add_le_add (Nat.mul_le_mul_right (copies n) hk) (Nat.mul_le_mul hk hk)
  · intro r c
    rcases r with ⟨i,b⟩ | ⟨i,j⟩
    · exact ⟨i, i, fun _ => encode (fun _ _ => false) (.inl (i,b)) c,
        fun _ => CliqueReduction.binary _ _ _, fun _ => rfl⟩
    · exact ⟨i, j, fun bit => encode (fun _ _ => bit) (.inr (i,j)) c,
        fun _ => CliqueReduction.binary _ _ _, fun _ => rfl⟩
