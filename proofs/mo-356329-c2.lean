import OMAStatements.S_mo_356329_c2

open Finset OMA.S_mo_356329_c2

theorem OMA.solution : type_of% @OMA.S_mo_356329_c2.main := by
  constructor
  · intro m n _ _ a v
    let s := fun (p : Fin (m*n) → Fin n) (j : ℕ) =>
      ∑ i ∈ univ.filter (fun i => (p i).val = j), a i
    have step (p : Fin (m*n) → Fin n) (j : ℕ) (r : ℝ) :
        r * s p j = ∑ i, a i * (if (p i).val = j then r else 0) := by
      rw [mul_comm]
      simp [s, sum_mul, sum_filter, mul_ite]
    constructor
    · rintro ⟨p, hp, rfl⟩
      let y := fun k => ∏ j ∈ range k, s p j
      refine ⟨p, y, fun j i => if (p i).val = j then y j else 0, hp,
        by simp [y], rfl, ?_⟩
      intro j _
      exact ⟨fun _ => rfl, (prod_range_succ (s p) j).trans (step p j (y j))⟩
    · rintro ⟨p, y, z, hp, h0, hv, h⟩
      have aux (k : ℕ) (hk : k ≤ n) : (∏ j ∈ range k, s p j) = y k := by
        induction k with
        | zero => simp [h0]
        | succ k ih =>
          obtain ⟨hz, hy⟩ := h k hk
          rw [prod_range_succ, ih (by omega), step, hy]
          simp_rw [hz]
      exact ⟨p, hp, (aux n le_rfl).trans hv⟩
  · rintro c _ hc ⟨A, hA⟩
    obtain ⟨hp, h⟩ := hA 2 3 (by decide) (by decide) (fun _ => -1)
    specialize h _ hp
    have neg : score 2 3 (fun _ => -1) (A 2 3 (fun _ => -1)) < 0 := by
      unfold OMA.S_mo_356329_c2.Balanced at hp
      unfold score
      simp only [prod_range_succ, sum_const, hp 0 (by decide), hp 1 (by decide), hp 2 (by decide)]
      norm_num
    have bad := mul_lt_mul_of_neg_right hc neg
    rw [one_mul] at bad
    exact bad.not_ge h
