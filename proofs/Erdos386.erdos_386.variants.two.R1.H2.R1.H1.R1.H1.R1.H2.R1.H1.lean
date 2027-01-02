import OMAReductions.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.NormNum

private theorem factors_255255 (p : ℕ) (hp : p.Prime)
    (hdiv : p ∣ 3 * (5 * (7 * (11 * (13 * 17))))) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 := by
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have h7 : Nat.Prime 7 := by decide
  have h11 : Nat.Prime 11 := by decide
  have h13 : Nat.Prime 13 := by decide
  have h17 : Nat.Prime 17 := by decide
  rcases hp.dvd_mul.mp hdiv with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp h3).1 h)
  · rcases hp.dvd_mul.mp h with h | h
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp h5).1 h))
    · rcases hp.dvd_mul.mp h with h | h
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp h7).1 h)))
      · rcases hp.dvd_mul.mp h with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp h11).1 h))))
        · rcases hp.dvd_mul.mp h with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp h13).1 h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ((Nat.prime_dvd_prime_iff_eq hp h17).1 h)))))

private theorem sqfree_255255 :
    Squarefree (3 * (5 * (7 * (11 * (13 * 17))))) := by
  have prime_sq (n : ℕ) (hn : n.Prime) : Squarefree n := hn.prime.squarefree
  have h17 : Squarefree 17 := prime_sq 17 (by decide)
  have h13 : Squarefree 13 := prime_sq 13 (by decide)
  have h11 : Squarefree 11 := prime_sq 11 (by decide)
  have h7 : Squarefree 7 := prime_sq 7 (by decide)
  have h5 : Squarefree 5 := prime_sq 5 (by decide)
  have h3 : Squarefree 3 := prime_sq 3 (by decide)
  have s13 : Squarefree (13 * 17) :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 13 17)).2 ⟨h13, h17⟩
  have s11 : Squarefree (11 * (13 * 17)) :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 11 (13 * 17))).2 ⟨h11, s13⟩
  have s7 : Squarefree (7 * (11 * (13 * 17))) :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 7 (11 * (13 * 17)))).2 ⟨h7, s11⟩
  have s5 : Squarefree (5 * (7 * (11 * (13 * 17)))) :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 5 (7 * (11 * (13 * 17))))).2 ⟨h5, s7⟩
  exact (Nat.squarefree_mul (by decide : Nat.Coprime 3 (5 * (7 * (11 * (13 * 17)))))).2 ⟨h3, s5⟩

theorem OMA.solution :
    OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro B hB hB'
  have hc : Nat.choose 715 2 = 255255 := by
    rw [Nat.choose_two_right]
  have hfac : 255255 = 3 * (5 * (7 * (11 * (13 * 17)))) := by rfl
  refine ⟨715, 3, 17, ?_, ?_, ?_, ?_⟩
  · omega
  · rw [hc, hfac]
    exact sqfree_255255
  · intro p hp hdiv
    rw [hc, hfac] at hdiv
    rcases factors_255255 p hp hdiv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rw [hc]
    decide
