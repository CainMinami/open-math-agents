import OMAStatements.S_mo_350107_c2

open OMA.S_mo_350107_c2 Finset AddMonoidAlgebra

private theorem expandWeights {I J D : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [AddCommMonoid D] (w : I → J → D) :
    (∏ i, ∑ j, single (w i j) (1 : ℕ)) =
      ∑ z : I → J, single (∑ i, w i (z i)) (1 : ℕ) := by
  rw [Fintype.prod_sum (κ := fun _ => J) (fun i j => single (w i j) (1 : ℕ))]
  refine sum_congr rfl fun z _ => ?_
  generalize (univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp [one_def]
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, single_mul_single, one_mul]

private theorem localE {k : ℕ} (x y : Word k) :
    localPoly x y = ∑ z : Word k, term (dist x z) (dist y z) := by
  let w := fun j (v : Bool) => (bit (x j) v, bit (y j) v)
  calc
    _ = ∏ j, ∑ v : Bool, single (w j v) (1 : ℕ) := by
      refine prod_congr rfl fun j _ => ?_
      simp only [Fintype.sum_bool, w]
      cases x j <;> cases y j <;> simp [bit, term, add_comm]
    _ = _ := by
      rw [expandWeights w]
      refine sum_congr rfl fun z _ => ?_
      unfold term
      congr 1
      exact Prod.ext Prod.fst_sum Prod.snd_sum

theorem OMA.solution : type_of% @OMA.S_mo_350107_c2.main := by
  intro m k x y a b c
  let w := fun i (z : Word k) =>
    (dist (x i) z, dist (y i) z, used (dist (x i) z), used (dist (y i) z))
  have ht : table x y = ∑ z : Blocks m k, single (∑ i, w i (z i)) (1 : ℕ) := by
    rw [← expandWeights w]
    refine prod_congr rfl fun i _ => ?_
    rw [localE, coeff_sum, map_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [term, coeff_single, mark, Finsupp.liftAddHom_apply_single]
    rfl
  rw [ht, coeff_sum, map_sum]
  unfold count
  symm
  apply Eq.trans _ (by simpa only [Nat.cast_id] using
    (sum_boole (R := ℕ) (fun z : Blocks m k =>
      (∑ i, dist (x i) (z i)) = a ∧ (∑ i, dist (y i) (z i)) = b ∧
      (∑ i, used (dist (x i) (z i))) ≤ c ∧
      (∑ i, used (dist (y i) (z i))) ≤ c) univ))
  refine sum_congr rfl fun z _ => ?_
  rw [coeff_single, query, Finsupp.liftAddHom_apply_single]
  simp only [Prod.fst_sum, Prod.snd_sum, w]
  split <;> simp_all
