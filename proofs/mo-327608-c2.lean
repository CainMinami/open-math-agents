import OMAStatements.S_mo_327608_c2

open OMA.S_mo_327608_c2
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_327608_c2.main := by
  intro X U _ _ _ _ A B l N x u hex
  let S := {a | certifies A B l N x u a}
  let α := ⨆ a : S, a.val
  obtain ⟨b, hb⟩ := hex
  let _ : Nonempty S := ⟨⟨b, hb⟩⟩
  have hα : certifies A B l N x u α := by
    refine ⟨iSup_le fun a : S => a.property.1, ?_⟩
    intro n
    unfold α
    rw [ENNReal.iSup_mul, ENNReal.add_iSup]
    exact iSup_le fun a : S => a.property.2 n
  refine ⟨α, ⟨hα, fun a ha => le_iSup (fun c : S => c.val) ⟨a, ha⟩⟩, ?_⟩
  intro n
  let y := state A B x u n
  let v := fun k => u (n + k)
  have shift (k : ℕ) : state A B y v k = state A B x u (n + k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change A (state A B y v k) + B (v k) = A (state A B x u (n + k)) + B (v k)
      rw [ih]
  have bound (k : ℕ) : value A B l N (state A B x u (n + k)) +
      α * cost A B l y v k ≤ value A B l N y := by
    induction k with
    | zero => simp [cost, y]
    | succ k ih =>
      rw [Nat.add_succ, cost, Finset.sum_range_succ, shift, mul_add, ← add_assoc, add_right_comm]
      exact le_trans (add_le_add (hα.2 (n + k)) le_rfl) ih
  have upper : α * total A B l y v ≤ value A B l N y := by
    rw [total, ENNReal.mul_iSup]
    exact iSup_le fun k => le_trans (le_add_self) (bound k)
  refine ⟨iInf_le (total A B l y) v, upper, ?_, ?_⟩
  · exact le_iInf fun w => le_trans (iInf_le (fun z => cost A B l y z N) w)
      (le_iSup (cost A B l y w) N)
  · intro hp
    have hf : value A B l N y < ⊤ := by
      refine lt_of_le_of_lt (iInf_le (fun z => cost A B l y z N) v) ?_
      exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.coe_lt_top
    by_contra! h
    have ht : total A B l y v = ⊤ := top_unique h
    rw [ht, ENNReal.mul_top hp.ne'] at upper
    exact hf.not_ge upper
