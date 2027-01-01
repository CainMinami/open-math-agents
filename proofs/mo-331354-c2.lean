import OMAStatements.S_mo_331354_c2

open MvPolynomial OMA.S_mo_331354_c2

theorem OMA.solution : type_of% @OMA.S_mo_331354_c2.main := by
  constructor
  · intro h n A B C F _ _ _ ε hε
    exact (h ε hε).subset fun _ hu => hu.1
  intro h ε hε
  let F : MvPolynomial (Fin 3) ℤ := X 2 ^ 2 - X 0 * X 1
  let C : MvPolynomial (Fin 3) ℤ := X 0 + X 2 - F
  have hn : F ≠ 0 := by
    intro he
    have ht := congrArg (eval (![0, 0, 1] : Fin 3 → ℤ)) he
    simp [F] at ht
  have hi : {x | eval x F = 0}.Infinite := by
    let g : ℤ → Fin 3 → ℤ := fun t => ![1, t ^ 2, t]
    have inj : Function.Injective g := by
      intro a b hab
      exact congrFun hab 2
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨t, rfl⟩
    change eval (g t) F = 0
    simp [g, F]
  apply (h 3 (X 0) (X 2) C F hn (by simp [C]) hi ε hε).subset
  intro u hu
  refine ⟨hu, ?_⟩
  have ha := hu.1
  have hc := hu.2.2.1
  let p : Fin 3 → ℤ := ![(u 0 : ℤ) ^ 2, (u 1 : ℤ) ^ 2, (u 0 : ℤ) * (u 1 : ℤ)]
  have hp : eval p F = 0 := by
    simp [p, F, mul_pow]
  refine ⟨p, u 0, ha, hp, ?_, ?_, ?_⟩
  · simp [p, pow_two]
  · simp [p]
  · rw [← hc]
    unfold C
    rw [map_sub, hp, sub_zero]
    simp [p, mul_add, pow_two]
