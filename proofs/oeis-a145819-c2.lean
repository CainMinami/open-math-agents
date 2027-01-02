import OMAStatements.S_oeis_a145819_c2

open OMA.S_oeis_a145819_c2

private theorem appendDigit {a b : ℕ} (ha : Digits a) (hb : b ≤ 1) :
    Digits (4*a+b) := by
  intro k
  cases k with
  | zero => simp only [pow_zero, Nat.div_one]; omega
  | succ k =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, show (4*a+b)/4 = a by omega]
    exact ha k

private theorem splitDigits (n : ℕ) :
    ∃ a b : ℕ, Digits a ∧ Digits b ∧ n = a + 2*b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨0, 0, by simp [Digits], by simp [Digits], rfl⟩
    obtain ⟨a,b,ha,hb,he⟩ := ih (n/4) (by omega)
    exact ⟨4*a+n%2, 4*b+n%4/2, appendDigit ha (by omega),
      appendDigit hb (by omega), by omega⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a145819_c2.main) := by
  intro h
  have hpos : ∀ s ∈ terms, 0 < s := by
    rintro s ⟨d, _, hd⟩
    omega
  have hlt : ∀ x : ℕ, 1 ≤ x → (terms ∩ Set.Iic x).ncard < countA145819 x := by
    intro x hx
    simp [countA145819, hx]
  obtain ⟨N, hp, ⟨m, hm⟩, miss⟩ :=
    h terms hpos (fun x hx => (hlt x hx).le) ⟨1, hlt⟩
  obtain ⟨a,b,ha,hb,he⟩ := splitDigits (m-1)
  exact miss ⟨2*a+1, ⟨a,ha,Or.inl rfl⟩, 4*b+1, ⟨b,hb,Or.inr rfl⟩, by omega⟩
