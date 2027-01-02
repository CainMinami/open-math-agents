import OMAStatements.S_mo_76941_c2

open OMA.S_mo_76941_c2

theorem OMA.solution : type_of% @OMA.S_mo_76941_c2.main := by
  intro n hn
  constructor
  · rintro ⟨c, close, reads⟩
    have alternating (i : ℕ) (hi : i ≤ n) :
        c ⟨i, by omega⟩ = c ⟨0, by omega⟩ ↔ i % 2 = 0 := by
      induction i with
      | zero => simp
      | succ i ih =>
        have prev := ih (by omega)
        have diff := (reads i hi).2
        have flip : ∀ a b d : Bool, a ≠ b → (b = d ↔ ¬ a = d) := by decide
        rw [flip _ _ _ diff, prev]
        omega
    have := (alternating n le_rfl).mp close
    omega
  · intro h
    refine ⟨fun i => decide (i.val % 2 = 0), ?_, ?_⟩
    · have evenN : n % 2 = 0 := by omega
      simp [evenN]
    · intro i hi
      simp only [ne_eq, decide_eq_decide]
      split <;> constructor <;> omega
