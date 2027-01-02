import OMAStatements.S_mo_262194_c2
import Mathlib
open OMA.S_mo_262194_c2 Finset
lemma cover {I A V : Type} [Fintype I] [DecidableEq I] [Fintype A]
    [DecidableEq V] [Fintype V] (ok : I → A → Prop) [∀ i, DecidablePred (ok i)]
    (hit : I → A → V → Prop) [∀ i a, DecidablePred (hit i a)] :
    ((univ.filter fun f : I → A =>
      (∀ i, ok i (f i)) ∧ ∀ v, ∃ i, hit i (f i) v).card : ℤ) =
      ∑ D ∈ (univ : Finset V).powerset, (-1 : ℤ)^D.card *
        ∏ i, ((univ.filter fun a => ok i a ∧ ∀ v ∈ D, ¬ hit i a v).card : ℤ) := by
  let good (D : Finset V) (i : I) (a : A) := ok i a ∧ ∀ v ∈ D, ¬ hit i a v
  have expand (D : Finset V) :
      (∏ i, ((univ.filter (good D i)).card : ℤ)) =
      ∑ f : I → A, if ∀ i, good D i (f i) then (1 : ℤ) else 0 := by
    simp only [←sum_boole]
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro f _
    rw [prod_boole]
    simp
  change _ = ∑ D ∈ (univ : Finset V).powerset, (-1 : ℤ)^D.card *
    ∏ i, ((univ.filter (good D i)).card : ℤ)
  simp only [expand, mul_sum]
  rw [sum_comm, ←sum_boole]
  apply sum_congr rfl
  intro f _
  by_cases h : ∀ i, ok i (f i)
  · let M := univ.filter fun v => ∀ i, ¬ hit i (f i) v
    have eq (D : Finset V) : (∀ i, good D i (f i)) ↔ D ⊆ M := by
      simp only [good, h, true_and, subset_iff, M, mem_filter, mem_univ]
      constructor
      · intro a v hv i
        exact a i v hv
      · intro a i v hv
        exact a hv i
    have filt : univ.powerset.filter (fun D => D ⊆ M) = M.powerset := by
      ext D
      simp
    have empty : M = ∅ ↔ ∀ v, ∃ i, hit i (f i) v := by
      simp [M, eq_empty_iff_forall_notMem]
    simp only [eq, mul_ite, mul_one, mul_zero, ←sum_filter, filt, sum_powerset_neg_one_pow_card,
      empty, h]
    simp
  · have no (D : Finset V) : ¬ ∀ i, good D i (f i) := fun g => h fun i => (g i).1
    simp [no,h]
theorem OMA.solution : type_of% @OMA.S_mo_262194_c2.main := by
  intro n k _
  have h := cover (fun x y : Level n k => Disjoint x.val y.val)
    (fun _ y v => y = v)
  simp only [count, Fintype.bijective_iff_surjective_and_card,
    Function.Surjective, and_comm]
  simpa using h
