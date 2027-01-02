import OMAStatements.S_mo_366210_c2
import Mathlib

open OMA.S_mo_366210_c2 Nat.Partrec

theorem OMA.solution : type_of% @OMA.S_mo_366210_c2.main := by
  refine ⟨?_, ?_⟩
  · intro c f hf
    induction hf with
    | zero => exact Nat.RecursiveIn.zero
    | succ => exact Nat.RecursiveIn.succ
    | left => exact Nat.RecursiveIn.left
    | right => exact Nat.RecursiveIn.right
    | oracle => exact Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
    | pair _ _ pf pg =>
      refine (Nat.RecursiveIn.pair pf pg).of_eq_tot fun n => ?_
      simp [Seq.seq]
    | comp _ _ pf pg =>
      refine (Nat.RecursiveIn.comp pf pg).of_eq_tot fun n =>
        Part.mem_bind (Part.mem_some _) (Part.mem_some _)
    | prec _ _ pf pg =>
      refine (Nat.RecursiveIn.prec pf pg).of_eq_tot fun n => ?_
      simp only [Nat.unpaired, PFun.coe_val, Part.bind_eq_bind]
      induction n.unpair.2 with
      | zero => simp
      | succ m IH =>
        simp only [Part.mem_bind_iff, Part.mem_some_iff]
        exact ⟨_, IH, rfl⟩
  · classical
    let S : ℕ → Prop := fun m => (Code.eval (Denumerable.ofNat Code m) 0).Dom
    let c : ℕ → ℕ := fun m => if S m then 1 else 0
    refine ⟨S, c, ?_, ?_, c, PRS.oracle, ?_⟩
    · exact (ComputablePred.halting_problem_re 0).comp (Computable.ofNat Code)
    · intro n
      by_cases h : S n <;> simp [c, h]
    · intro hc
      apply ComputablePred.halting_problem 0
      refine ⟨Classical.decPred _, ?_⟩
      obtain ⟨_, hp⟩ := PrimrecRel.comp (Primrec.eq (α := ℕ)) (Primrec.id (α := ℕ)) (Primrec.const (α := ℕ) 1)
      have hd := hp.to_comp.comp (hc.comp (Computable.encode (α := Code)))
      refine hd.of_eq fun code => ?_
      apply decide_eq_decide.mpr
      by_cases h : S (Encodable.encode code)
      · simp only [c, if_pos h]
        simpa [S] using h
      · simp only [c, if_neg h]
        simp only [S, Denumerable.ofNat_encode] at h
        simp [h]
