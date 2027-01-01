import OMAStatements.S_mo_252265_c2

open OMA.S_mo_252265_c2

namespace ParabolicHomotopy

variable {d : ℕ} {G B : OMA.S_mo_252265_c2.Sub d} {n : SimplexCategory}

noncomputable def splice (h : ConnectedAlg G) (b : B ≤ G) (t : V n →o Fin 2)
    (c : V n →o Parabolic G B) : V n →o Parabolic G B where
  toFun i := if t i = 0 then c i else whole h b
  monotone' := by
    intro i j hij
    dsimp only
    by_cases hj : t j = 0
    · have hi : t i = 0 := le_antisymm (hj ▸ t.monotone hij : t i ≤ 0) (Fin.zero_le _)
      rw [if_pos hi, if_pos hj]
      exact c.monotone hij
    · rw [if_neg hj]
      split
      · exact (c i).property.2.1
      · exact le_rfl

noncomputable def slide (h : ConnectedAlg G) (b : B ≤ G) (n : SimplexCategory)
    (t : V n →o Fin 2) (x : Hocolim G B n) : Hocolim G B n :=
  ⟨splice h b t x.chain, x.point.incl (by
    change (x.chain 0).val ≤ (if t 0 = 0 then x.chain 0 else whole h b).val
    split
    · exact le_rfl
    · exact (x.chain 0).property.2.1)⟩

end ParabolicHomotopy

theorem OMA.solution : type_of% @OMA.S_mo_252265_c2.main := by
  intro d G B T h _ p
  refine ⟨?_, ?_, ?_, ParabolicHomotopy.slide h p.1, ?_, ?_, ?_⟩
  all_goals intros; rfl
