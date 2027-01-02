import OMAStatements.S_mo_334431_c2
import Mathlib

namespace W0_334431

open OMA.S_mo_334431_c2 Polynomial

lemma tree_eq {F : Type} [Field F] (d : ℕ) : ∀ l : List F, tree d l = (l.map fun r => X - C r).prod := by
  induction d with
  | zero => intro l; rfl
  | succ d ih =>
    intro l
    rw [tree, ih, ih, ← List.prod_append, ← List.map_append, List.take_append_drop]

lemma leaves_flatten {F : Type} (d : ℕ) : ∀ l : List F, (leaves d l).flatten = l := by
  induction d with
  | zero => intro l; simp [leaves]
  | succ d ih =>
    intro l
    rw [leaves, List.flatten_append, ih, ih, List.take_append_drop]

lemma leaves_small {F : Type} (d : ℕ) : ∀ l : List F, l.length ≤ 2 ^ d →
    ∀ s ∈ leaves d l, s.length ≤ 1 := by
  induction d with
  | zero =>
    intro l hl s hs
    simp only [leaves, List.mem_singleton] at hs
    subst hs; simpa using hl
  | succ d ih =>
    intro l hl s hs
    rw [leaves, List.mem_append] at hs
    rw [pow_succ] at hl
    rcases hs with hs | hs
    · refine ih _ ?_ s hs
      rw [List.length_take]; omega
    · refine ih _ ?_ s hs
      rw [List.length_drop]; omega

lemma coe_map_prod {F : Type} [Field F] (l : List F) :
    (l.map fun r => X - C r).prod = ((l : Multiset F).map fun r => X - C r).prod := by
  rw [Multiset.map_coe, Multiset.prod_coe]

end W0_334431

open W0_334431 OMA.S_mo_334431_c2 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_334431_c2.main := by
  intro F _ l d
  have h := tree_eq d l
  have hm : (tree d l) = ((l : Multiset F).map fun r => X - C r).prod := by rw [h, coe_map_prod]
  refine ⟨h, ?_, ?_, ?_, ?_, leaves_flatten d l, leaves_small d l⟩
  · rw [hm]
    exact monic_multiset_prod_of_monic _ _ (fun r _ => monic_X_sub_C r)
  · rw [hm, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.coe_card]
  · rw [hm, roots_multiset_prod_X_sub_C]
  · intro k hk
    rw [hm, Multiset.prod_X_sub_C_coeff _ (by rwa [Multiset.coe_card]), Multiset.coe_card]
