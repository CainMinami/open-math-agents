import OMAStatements.S_mo_484782_c2
open OMA.S_mo_484782_c2 Equiv

/- Counterexample and group-ring argument after Peter Graham,
A counterexample to Stanley's conjecture on Smith forms of Jucys–Murphy elements. -/
private def row : Fin 5 → Fin 5 := ![0,0,0,1,2]
private def col : Fin 5 → Fin 5 := ![0,1,2,0,0]
private def trp : Perm (Fin 5) := swap 1 3 * swap 2 4

private theorem hook : Shape row col := by
  unfold Shape
  decide

private theorem firstTab : (1 : Perm (Fin 5)) ∈ tableaux row col := by
  rw [tableaux, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by decide⟩

private theorem otherTab : trp ∈ tableaux row col := by
  rw [tableaux, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by decide⟩

private theorem four : 4 ∣ factor row col 2 0 := by
  let S := Finset.univ.filter (fun i : Fin 5 =>
    0 < ((tableaux row col).filter fun t => t i = 2).card)
  let f := fun i : Fin 5 => (col i : ℤ) - row i
  have h : ({2,4} : Finset (Fin 5)) ⊆ S := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Finset.card_pos.mpr ?_⟩
    rcases hi with rfl | rfl
    · exact ⟨1, Finset.mem_filter.mpr ⟨firstTab, rfl⟩⟩
    · exact ⟨trp, Finset.mem_filter.mpr ⟨otherTab, by decide⟩⟩
  have hd : 4 ∣ ∏ i ∈ ({2,4} : Finset (Fin 5)), f i := by
    rw [Finset.prod_pair (by decide : (2 : Fin 5) ≠ 4)]
    change (4 : ℤ) ∣ (2 - 0) * (0 - 2)
    norm_num
  change 4 ∣ ∏ i ∈ S, f i
  rw [← Finset.prod_sdiff h]
  exact dvd_mul_of_dvd_right hd _

private theorem stable (g : Perm (Fin 5)) (v : specht row col) :
    act g v.val ∈ specht row col := by
  apply Submodule.mem_sInf.mpr
  intro U hU
  exact hU.2 g _ (Submodule.mem_sInf.mp v.property U hU)

private def a : Perm (Fin 5) := swap 0 2
private def b : Perm (Fin 5) := swap 1 2
private def d : Perm (Fin 5) := swap 0 1

private theorem compAct (g h : Perm (Fin 5)) (v : Ambient 5) :
    act g (act h v) = act (g * h) v := rfl

private theorem twice (v : specht row col) :
    ∃ w : specht row col, jm 2 w.val = (v + v).val := by
  refine ⟨⟨act a v.val + act b v.val - act d v.val,
    (specht row col).sub_mem ((specht row col).add_mem (stable a v) (stable b v))
      (stable d v)⟩, ?_⟩
  rw [jm, show Finset.Iio (2 : Fin 5) = {0,1} by decide,
    Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1)]
  let x := v.val
  change act a (act a x + act b x - act d x) +
    act b (act a x + act b x - act d x) = x + x
  have dist (g : Perm (Fin 5)) (u w z : Ambient 5) :
      act g (u + w - z) = act g u + act g w - act g z := rfl
  have aa : a * a = 1 := by ext i; fin_cases i <;> decide
  have bb : b * b = 1 := by ext i; fin_cases i <;> decide
  have ad : a * d = b * a := by ext i; fin_cases i <;> decide
  have bd : b * d = a * b := by ext i; fin_cases i <;> decide
  simp only [dist, compAct, aa, bb, ad, bd, show act 1 x = x from rfl]
  abel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484782_c2.main) := by
  intro H
  obtain ⟨A,B,h⟩ := H 5 row col hook 2
  let e : Coordinates row col := fun _ => 1
  obtain ⟨w, hw⟩ := twice (B e)
  obtain ⟨x, rfl⟩ := A.surjective w
  rw [h, ← map_add] at hw
  have he := B.injective (Subtype.ext hw)
  let i : Fin (tableaux row col).card := ⟨0, Finset.card_pos.mpr ⟨1, firstTab⟩⟩
  have hi := congrFun he i
  change factor row col 2 0 * x i = 1 + 1 at hi
  have bad := dvd_mul_of_dvd_left four (x i)
  rw [hi] at bad
  norm_num at bad
