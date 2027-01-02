import OMAStatements.S_mo_515596_c2
-- Problem: mo-515596-c2
-- Upstream: open-math-agents statements/mo-515596-c2.lean (declaration OMA.S_mo_515596_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
If a computable `f` bounded the halting time of every halting code, halting on input 0 would be decidable: `c` halts iff `evaln (f c) c 0` is some (`Code.evaln_mono` one way, `Code.evaln_sound` the other), and `c ↦ (evaln (f c) c 0).isSome` is computable (`Code.primrec_evaln`, `Primrec.option_isSome`). That contradicts `ComputablePred.halting_problem 0`.
-/

namespace OMA.P5156
open Nat.Partrec

theorem sol_aux : ¬ ∃ f : Code → ℕ, Computable f ∧
    ∀ c : Code, (c.eval 0).Dom → ∃ k ≤ f c, (Code.evaln k c 0).isSome := by
  rintro ⟨f, hf, hb⟩
  apply ComputablePred.halting_problem 0
  have key : ∀ c : Code, (c.eval 0).Dom ↔ (Code.evaln (f c) c 0).isSome = true := by
    intro c
    constructor
    · intro h
      obtain ⟨k, hk, hs⟩ := hb c h
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
      exact Option.isSome_iff_exists.2 ⟨x, Code.evaln_mono hk hx⟩
    · intro h
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
      exact Part.dom_iff_mem.2 ⟨x, Code.evaln_sound hx⟩
  have h1 : Computable fun c : Code => Code.evaln (f c) c 0 :=
    Code.primrec_evaln.to_comp.comp ((hf.pair Computable.id).pair (Computable.const 0))
  have hc : Computable fun c : Code => (Code.evaln (f c) c 0).isSome :=
    Primrec.option_isSome.to_comp.comp h1
  classical
  refine ⟨Classical.decPred _, hc.of_eq fun c => ?_⟩
  cases h : (Code.evaln (f c) c 0).isSome
  · symm
    rw [decide_eq_false_iff_not]
    intro hd; have := (key c).1 hd; rw [h] at this; exact Bool.false_ne_true this
  · symm
    rw [decide_eq_true_iff]
    exact (key c).2 h

end OMA.P5156

theorem OMA.solution : type_of% @OMA.S_mo_515596_c2.main := OMA.P5156.sol_aux
