import OMAStatements.S_mo_388726_c2

open Nat.Partrec.Code

theorem OMA.solution : type_of% @OMA.S_mo_388726_c2.main := by
  classical
  constructor
  · intro ι inst F G hf hg
    constructor
    · intro h
      let P := fun i n => F i = G i ∨ F i n ≠ G i n
      have hp : ComputablePred (fun x : ι × ℕ => P x.1 x.2) := by
        apply Computable.computablePred
        have he : Computable (fun x : ι × ℕ => decide (F x.1 x.2 = G x.1 x.2)) :=
          Primrec.eq.decide.to_comp.comp (hf.comp Computable.fst Computable.snd)
            (hg.comp Computable.fst Computable.snd)
        exact (Primrec.or.to_comp.comp (h.decide.comp Computable.fst)
          (Primrec.not.to_comp.comp he)).of_eq (by intro x; simp [P])
      have ex : ∀ i, ∃ n, P i n := by
        intro i
        by_cases e : F i = G i
        · exact ⟨0, Or.inl e⟩
        · obtain ⟨n, hn⟩ := Function.ne_iff.mp e
          exact ⟨n, Or.inr hn⟩
      refine ⟨_, Computable.find (P := P) hp ex, fun i hi => ?_⟩
      exact (Nat.find_spec (ex i)).resolve_right (fun hn => hn hi)
    · rintro ⟨t, ht, test⟩
      have hc : Computable (fun i => decide (F i (t i) = G i (t i))) :=
        Primrec.eq.decide.to_comp.comp (hf.comp Computable.id ht) (hg.comp Computable.id ht)
      exact hc.computablePred.of_eq fun i => ⟨test i, fun e => congrFun e _⟩
  · let F := fun c n => cond (evaln n c 0).isSome 1 0
    have hf : Primrec₂ F :=
      (Primrec.option_isSome.comp (primrec_evaln.comp
        ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0)))).cond
          (Primrec.const 1) (Primrec.const 0)
    refine ⟨F, hf, fun h => ComputablePred.halting_problem 0 (h.not.of_eq ?_)⟩
    intro c
    constructor
    · intro hn
      by_contra hd
      apply hn
      funext n
      unfold F
      cases e : evaln n c 0 with
      | none => rfl
      | some x => exact (hd (evaln_sound (show x ∈ evaln n c 0 from e)).1).elim
    · intro hd he
      obtain ⟨n, hn⟩ := evaln_complete.mp (Part.get_mem hd)
      change evaln n c 0 = some _ at hn
      have bad := congrFun he n
      simp [F, hn] at bad
