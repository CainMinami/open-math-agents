import OMAStatements.S_mo_368931_c2

open Finset Polynomial OMA.S_mo_368931_c2
namespace BipCount
variable {m : ℕ}

def advance (u : State m) (S : Finset (Fin m)) : State m :=
  fun j => if j ∈ S then cap ((u j).val + 1) else u j

lemma expand (u v : State m) :
    transfer u v = ∑ S : Finset (Fin m),
      if v = advance u S then X ^ S.card else 0 := by
  unfold transfer
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_ite_zero, prod_ite_zero, prod_const, prod_const, one_pow]
  by_cases h : v = advance u S
  · subst v
    have a : ∀ j ∈ S, advance u S j = cap ((u j).val + 1) :=
      fun j hj => if_pos hj
    have b : ∀ j ∈ univ \ S, advance u S j = u j :=
      fun j hj => if_neg (mem_sdiff.mp hj).2
    rw [if_pos a, if_pos b, if_pos rfl, mul_one]
  rw [if_neg h]
  split_ifs with a b
  · exfalso
    apply h
    funext j
    unfold advance
    split
    · exact a j (by assumption)
    · exact b j (mem_sdiff.mpr ⟨mem_univ _, by assumption⟩)
  all_goals simp

lemma step (u : State m) (f : State m → ℕ → ℕ) :
    (∑ v : State m, ∑ r ∈ range (m+1), (transfer u v).coeff r * f v r) =
      ∑ S : Finset (Fin m), f (advance u S) S.card := by
  simp only [expand, finsetSum_coeff, sum_mul]
  conv_lhs =>
    arg 2
    ext v
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have hs : S.card < m+1 := Nat.lt_succ_of_le (by simpa using card_le_univ S)
  rw [sum_eq_single (advance u S)]
  · simp [coeff_X_pow, hs]
  · intro v _ hv
    simp [hv]
  · simp

lemma indicators {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (univ.filter p).card = ∑ i, if p i then 1 else 0 := by
  rw [sum_boole, Nat.cast_id]

lemma aux (k d n : ℕ) (a : Fin m → ℕ) (e l : ℕ) :
    count k d n (fun j => cap (a j)) e l =
    ∑ G : Fin n → Finset (Fin m),
      if e + (∑ i, (G i).card) = k ∧
        l + ones (fun i => (G i).card) + ones (fun j => a j + degree G j) = d
      then 1 else 0 := by
  induction n generalizing a e l with
  | zero =>
    have hc : ones (fun j => (cap (a j)).val) = ones a := by
      unfold ones cap
      congr 1
      ext j
      simp only [mem_filter, mem_univ, true_and]
      omega
    rw [Fintype.sum_unique]
    simp [count, hc, OMA.S_mo_368931_c2.degree,
      show ∀ G : Fin 0 → Finset (Fin m), ones (fun i => (G i).card) = 0 by
        intro G; simp [ones]]
  | succ n ih =>
    rw [count, step _ (fun v r => count k d n v (e+r) (l + if r = 1 then 1 else 0))]
    rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => Finset (Fin m))),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun S _ => ?_
    let b := fun j => a j + if j ∈ S then 1 else 0
    have hb : advance (fun j => cap (a j)) S = fun j => cap (b j) := by
      funext j
      apply Fin.ext
      by_cases h : j ∈ S <;> simp [advance, b, cap, h]; omega
    rw [hb, ih]
    refine sum_congr rfl fun G _ => ?_
    let H : Fin (n+1) → Finset (Fin m) := Fin.cons S G
    have hd : ∀ j, OMA.S_mo_368931_c2.degree H j =
        (if j ∈ S then 1 else 0) + OMA.S_mo_368931_c2.degree G j := by
      intro j
      unfold OMA.S_mo_368931_c2.degree
      rw [indicators, Fin.sum_univ_succ, indicators]
      simp [H, sum_boole]
    have hl : ones (fun i => (H i).card) =
        (if S.card = 1 then 1 else 0) + ones (fun i => (G i).card) := by
      unfold ones
      rw [indicators, Fin.sum_univ_succ, indicators]
      simp [H, sum_boole]
    have he : (∑ i, (H i).card) = S.card + ∑ i, (G i).card := by
      rw [Fin.sum_univ_succ]
      simp [H]
    change _ = if e + (∑ i, (H i).card) = k ∧
        l + ones (fun i => (H i).card) + ones (fun j => a j + OMA.S_mo_368931_c2.degree H j) = d
      then 1 else 0
    simp only [he, hl, hd, b, add_assoc]

end BipCount

theorem OMA.solution : type_of% @OMA.S_mo_368931_c2.main := by
  intro n m k d
  simpa [sum_boole] using (BipCount.aux (m := m) k d n (fun _ => 0) 0 0).symm
