import OMAStatements.S_mo_257555_c2

open Finset OMA.S_mo_257555_c2

private abbrev Letter (k m : ℕ) (j : Fin (m+1)) :=
  { p : Fin k × Fin k // j.val = m → p.1 = p.2 }

private theorem localCount (k m : ℕ) :
    ∑ j : Fin (m+1), Fintype.card (Letter k m j) = k * (1+k*m) := by
  have root : Fintype.card (Letter k m (Fin.last m)) = k := by
    let e : Letter k m (Fin.last m) ≃ Fin k :=
      { toFun := fun p => p.val.1
        invFun := fun a => ⟨(a,a), fun _ => rfl⟩
        left_inv := fun p => Subtype.ext (Prod.ext rfl (p.property rfl))
        right_inv := fun _ => rfl }
    exact (Fintype.card_congr e).trans (Fintype.card_fin k)
  have edge (j : Fin m) : Fintype.card (Letter k m j.castSucc) = k*k := by
    let e : Letter k m j.castSucc ≃ Fin k × Fin k :=
      { toFun := Subtype.val
        invFun := fun p => ⟨p, fun h => (j.isLt.ne h).elim⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
  rw [Fin.sum_univ_castSucc, root]
  simp only [edge, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

private theorem countWords (k n : ℕ) (f : Forest n) :
    Nat.card (WordPairs k f) = ∏ i, Fintype.card (Letter k i.val (f i)) := by
  let e : WordPairs k f ≃ ((i : Fin n) → Letter k i.val (f i)) :=
    { toFun := fun w i => ⟨w.val i, w.property i⟩
      invFun := fun g => ⟨fun i => (g i).val, fun i => (g i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi]

theorem OMA.solution : type_of% @OMA.S_mo_257555_c2.main := by
  intro k n _
  have forests : Fintype.card (Forest n) = n.factorial := by
    unfold Forest
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [Fin.prod_univ_eq_prod_range (fun i => i+1), prod_range_add_one_eq_factorial]
  rw [forests, mul_comm n.factorial]
  congr 1
  simp only [countWords]
  rw [← Fintype.prod_sum (fun (i : Fin n) (j : Fin (i.val+1)) =>
    Fintype.card (Letter k i.val j))]
  simp only [localCount, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i => 1+k*i)]
