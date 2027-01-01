import OMAStatements.S_mo_228710_c2
open Equiv Finset OMA.S_mo_228710_c2
open scoped Classical

namespace FactorCount
variable {α : Type} [Fintype α] [DecidableEq α]

private lemma prod_test (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (∏ i ∈ s, if P i then (1 : ℤ) else 0) =
      if ∀ i ∈ s, P i then 1 else 0 := by
  split
  · rename_i h
    exact prod_eq_one fun i hi => if_pos (h i hi)
  · rename_i h
    push Not at h
    obtain ⟨i, hi, hn⟩ := h
    exact prod_eq_zero hi (if_neg hn)

private lemma exact_family (F A : Finset α) :
    (∑ T ∈ (univ \ F).powerset, (-1 : ℤ) ^ T.card *
      (if F ∪ T ⊆ A then 1 else 0)) = if F = A then 1 else 0 := by
  by_cases h : F ⊆ A
  · have aux (T : Finset α) : F ∪ T ⊆ A ↔ ∀ i ∈ T, i ∈ A :=
      union_subset_iff.trans (and_iff_right h)
    simp_rw [aux, ← prod_test]
    have e := prod_sub (fun _ : α => (1 : ℤ)) (fun i => if i ∈ A then 1 else 0) (univ \ F)
    simp only [prod_const_one, mul_one] at e
    rw [← e]
    by_cases he : F = A
    · subst A
      rw [if_pos rfl]
      exact prod_eq_one fun i hi => by simp [(mem_sdiff.mp hi).2]
    · rw [if_neg he]
      have hn : ¬ A ⊆ F := fun h' => he (Subset.antisymm h h')
      obtain ⟨i, hi, hn'⟩ := not_subset.mp hn
      exact prod_eq_zero (mem_sdiff.mpr ⟨mem_univ i, hn'⟩) (by simp [hi])
  · have ne : F ≠ A := fun e => h e.subset
    simp [union_subset_iff, h, ne]

private lemma profile (q : Perm α) (x y : α) :
    (∀ S : Finset α, (∀ z, z ∈ S ↔ q z ∈ S) → (x ∈ S ↔ y ∈ S)) ↔
      q.SameCycle x y := by
  constructor
  · intro h
    specialize h (univ.filter (q.SameCycle x)) (by simp [Perm.sameCycle_apply_right])
    exact (mem_filter.mp (h.mp (mem_filter.mpr ⟨mem_univ _, Perm.SameCycle.rfl⟩))).2
  · intro h S hs
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (hs _)

variable {n m : ℕ}
private noncomputable def family (p q : Perm (Points n m)) : Finset (Cut n m) :=
  univ.filter fun c => ∀ z, z ∈ c.2 ↔ (if c.1 then p * q⁻¹ else q) z ∈ c.2

private lemma good (p q : Perm (Points n m)) :
    Valid (family p q) ↔ Placed (p * q⁻¹) ∧ Placed q := by
  simp only [Valid, family, mem_filter, mem_univ, true_and, profile, Bool.forall_bool,
    Bool.false_eq_true, ↓reduceIte, Placed]
  exact and_comm

private lemma edge_test (p q : Perm (Points n m)) (c : Cut n m) :
    (∀ x, Edge p c x (q x)) ↔ c ∈ family p q := by
  rcases c with ⟨b,S⟩
  cases b
  · simp [family, Edge]
  · simp only [family, Edge, mem_filter, mem_univ, true_and, ↓reduceIte]
    constructor
    · intro h z
      simpa using h (q⁻¹ z)
    · intro h x
      simpa using h (q x)

private lemma permanent_count (p : Perm (Points n m)) (F : Finset (Cut n m)) :
    (matching p F).permanent =
      ∑ q : Perm (Points n m), if F ⊆ family p q then (1 : ℤ) else 0 := by
  unfold Matrix.permanent
  refine sum_congr rfl fun q _ => ?_
  simp only [matching, Matrix.of_apply]
  rw [prod_test]
  have he : (∀ x, ∀ c ∈ F, Edge p c x (q x)) ↔ F ⊆ family p q :=
    ⟨fun h c hc => (edge_test p q c).mp fun x => h x c hc,
     fun h x c hc => (edge_test p q c).mpr (h hc) x⟩
  simp only [mem_univ, forall_const, he]

private lemma reduce_pairs (p : Perm (Points n m)) :
    (univ.filter fun t : Perm (Points n m) × Perm (Points n m) =>
      t.1 * t.2 = p ∧ Placed t.1 ∧ Placed t.2).card =
    (univ.filter fun q => Valid (family p q)).card := by
  refine card_bij (fun t _ => t.2) ?_ ?_ ?_
  · rintro ⟨r,q⟩ h
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    rw [good, ← h.1, mul_inv_cancel_right]
    exact h.2
  · rintro ⟨r,q⟩ h ⟨s,u⟩ k e
    change q = u at e
    subst u
    simp only [mem_filter, mem_univ, true_and] at h k
    exact Prod.ext (mul_right_cancel (h.1.trans k.1.symm)) rfl
  · intro q h
    refine ⟨(p * q⁻¹,q), ?_, rfl⟩
    simpa only [mem_filter, mem_univ, true_and, inv_mul_cancel_right, good] using h

end FactorCount

open FactorCount in
theorem OMA.solution : type_of% @OMA.S_mo_228710_c2.main := by
  intro n m a b
  dsimp only
  rw [reduce_pairs, ← sum_boole]
  symm
  simp_rw [permanent_count, mul_sum]
  conv_lhs =>
    arg 2
    ext F
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  simp_rw [exact_family]
  rw [sum_ite_eq']
  simp
