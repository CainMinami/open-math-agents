import OMAStatements.S_oeis_a356730_c2

open OMA.S_oeis_a356730_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a356730_c2.main) := by
  intro h
  have h16 : a 16 = 27 := by
    have hf : Nat.primeFactorsList 16 = [2, 2, 2, 2] :=
      Nat.prime_two.primeFactorsList_pow 4
    have h₂ : conductorExponent 16 2 = 0 := by
      simp [conductorExponent, hf, components]
    have h₃ : conductorExponent 16 3 = 3 := by
      simp [conductorExponent, hf, components]
    have hs : insert 2 (insert 3 (Nat.primeFactorsList 16).toFinset) = ({2, 3} : Finset ℕ) := by
      rw [hf]
      decide
    change (∏ p ∈ insert 2 (insert 3 (Nat.primeFactorsList 16).toFinset),
      p ^ conductorExponent 16 p) = 27
    rw [hs, Finset.prod_insert (by decide), Finset.prod_singleton, h₂, h₃]
    rfl
  have hd := (h 16 (by decide)).2.1
  rw [h16] at hd
  exact (by decide : ¬ (36 : ℕ) ∣ 27) hd
