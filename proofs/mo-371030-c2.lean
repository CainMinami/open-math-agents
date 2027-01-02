import OMAStatements.S_mo_371030_c2

open OMA.S_mo_371030_c2

private def modelQ : Arithmetic ℕ∞ :=
  ⟨0, (· + 1), (· + ·), (· * ·)⟩

private theorem validQ : IsQ modelQ := by
  unfold IsQ modelQ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp
  · intro x y h
    change x + 1 = y + 1 at h
    cases x using ENat.recTopCoe <;> cases y using ENat.recTopCoe <;> simp_all
    rename_i a
    have hf : ((↑(a + 1) : ℕ∞)) ≠ ⊤ := by simp
    exact False.elim (hf (by simpa using h.symm))
  · intro x
    cases x using ENat.recTopCoe with
    | top => exact Or.inr ⟨⊤, by simp⟩
    | coe n =>
      cases n with
      | zero => left; simp
      | succ n => exact Or.inr ⟨n, by simp⟩
  · exact fun x => add_zero x
  · exact fun x y => (add_assoc x y 1).symm
  · exact fun x => mul_zero x
  · intro x y
    change x * (y + 1) = x * y + x
    rw [mul_add, mul_one]

/-- Emil Jeřábek's argument on MathOverflow 371030. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371030_c2.main) := by
  rintro ⟨n, φ, total, different⟩
  let x : Fin n → ℕ∞ := fun _ => ⊤
  obtain ⟨y, hy, _⟩ := total ℕ∞ modelQ validQ x
  obtain ⟨a, ha⟩ := different 1 (.var (.inr 0)) ℕ∞ modelQ validQ (fun _ => y)
  apply ha x _ hy
  intro i
  exact ⟨⊤, show (⊤ : ℕ∞) + 1 + a = ⊤ by simp⟩
