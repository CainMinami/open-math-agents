import OMAStatements.S_mo_86316_c2

open OMA.S_mo_86316_c2

private theorem substitution {V Op : Type} [DecidableEq V] (J : Op → V → V → V)
    (s : State V) (x : ℕ) (r e : Expr V Op) :
    eval J s (substVar x r e) = eval J (Function.update s x (eval J s r)) e := by
  induction e with
  | var y =>
    by_cases h : y = x <;> simp [substVar, eval, h]
  | lit => rfl
  | app o a b ha hb => simp only [substVar, eval, ha, hb]
  | cond a b p q ha hb hp hq => simp only [substVar, eval, ha, hb, hp, hq]

theorem OMA.solution : type_of% @OMA.S_mo_86316_c2.main := by
  intro V Op inst J c s t
  have sound : ∀ (u : State V) (e : Expr V Op),
      eval J u (pull c e) = eval J (run J c u) e := by
    induction c with
    | assign x r => exact fun u e => substitution J u x r e
    | seq a b ha hb =>
      intro u e
      exact (ha u (pull b e)).trans (hb (run J a u) e)
    | branch a b p q hp hq =>
      intro u e
      by_cases h : eval J u a = eval J u b <;> simp [pull, eval, run, h, hp, hq]
  constructor
  · constructor
    · rintro rfl
      exact sound s
    · intro h
      funext x
      exact (sound s (.var x)).symm.trans (h (.var x))
  · intro e e'
    rw [sound s e']
