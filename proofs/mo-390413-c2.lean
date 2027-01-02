import OMAStatements.S_mo_390413_c2
import Mathlib
open OMA.S_mo_390413_c2 Finset
theorem OMA.solution : type_of% @OMA.S_mo_390413_c2.main := by
  intro m
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro S _
  unfold pairings
  let good (D : Finset (V m)) (i : ↥S) (a : (V m)) := valid i.val a ∧ ∀ v ∈ D, ¬ touches i.val a v
  have expand (D : Finset (V m)) :
      (∏ i, ((univ.filter (good D i)).card : ℤ)) =
      ∑ f : ↥S → (V m), if ∀ i, good D i (f i) then (1 : ℤ) else 0 := by
    simp only [←sum_boole]
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro f _
    rw [prod_boole]
    simp
  change _ = ∑ D ∈ (univ : Finset (V m)).powerset, (-1 : ℤ)^D.card *
    ∏ i, ((univ.filter (good D i)).card : ℤ)
  simp only [expand, mul_sum]
  rw [sum_comm, ←sum_boole]
  apply sum_congr rfl
  intro f _
  by_cases h : ∀ i, valid i.val (f i)
  · let M := univ.filter fun v => ∀ i, ¬ touches i.val (f i) v
    have eq (D : Finset (V m)) : (∀ i, good D i (f i)) ↔ D ⊆ M := by
      simp only [good, h, true_and, subset_iff, M, mem_filter, mem_univ]
      constructor
      · intro a v hv i
        exact a i v hv
      · intro a i v hv
        exact a hv i
    have filt : univ.powerset.filter (fun D => D ⊆ M) = M.powerset := by
      ext D
      simp
    have empty : M = ∅ ↔ ∀ v, ∃ i, touches i.val (f i) v := by
      simp [M, eq_empty_iff_forall_notMem]
    simp only [eq, mul_ite, mul_one, mul_zero, ←sum_filter, filt, sum_powerset_neg_one_pow_card,
      empty, h]
    simp
  · have no (D : Finset (V m)) : ¬ ∀ i, good D i (f i) := fun g => h fun i => (g i).1
    rw [if_neg (fun h1 => h h1.1)]
    symm
    apply sum_eq_zero
    intro D _
    rw [if_neg (no D), mul_zero]
