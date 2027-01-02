import OMAStatements.S_mo_269430_c2

open OMA.S_mo_269430_c2 Finset

private theorem split_factorial (k : ℕ) :
    (2 * k).factorial =
      (∏ i ∈ range k, (2 * i + 1)) * (2 ^ k * k.factorial) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
        Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k), ih,
        prod_range_succ, pow_succ, Nat.factorial_succ k]
    ring

private theorem labels_card (n k : ℕ) :
    (univ.filter (fun s : OddLabels n => s.val.card / 2 = k)).card =
      n.choose (2 * k + 1) := by
  let e : {s : OddLabels n // s.val.card / 2 = k} ≃
      {s : Finset (Fin n) // s.card = 2 * k + 1} :=
    { toFun := fun ⟨⟨s, hs⟩, h⟩ => ⟨s, by
        change s.card / 2 = k at h
        obtain ⟨j, hj⟩ := hs
        omega⟩
      invFun := fun ⟨s, hs⟩ => ⟨⟨s, ⟨k, hs⟩⟩, by
        change s.card / 2 = k
        omega⟩
      left_inv := by intro s; rfl
      right_inv := by intro s; rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_finset_len,
      Fintype.card_fin]

theorem OMA.solution : type_of% @OMA.S_mo_269430_c2.main := by
  intro n
  unfold SiblingTree
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have bound : ∀ s : OddLabels n, s ∈ univ → s.val.card / 2 ∈ range (n + 1) := by
    intro s _
    have h := s.val.card_le_univ
    rw [Fintype.card_fin] at h
    rw [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to (g := fun s : OddLabels n => s.val.card / 2) bound]
  refine sum_congr rfl fun k _ => ?_
  rw [split_factorial, Nat.mul_div_cancel _ (by positivity), ← labels_card n k,
      ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun s hs => ?_
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact (Fin.prod_univ_eq_prod_range (fun i => 2 * i + 1) _).trans
    (by rw [(mem_filter.mp hs).2])
