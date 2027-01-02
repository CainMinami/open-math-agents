import OMAReductions.R_oeis_a351458_R1_H2_R1_H1_R1_H2_R1
import Mathlib

open ArithmeticFunction Finset

theorem OMA.solution : OMA.R_oeis_a351458_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro A B h t c a b hr ht eq
  have ha : A ≠ 0 := by intro e; exact a (e.symm ▸ dvd_zero _)
  have hb : B ≠ 0 := by intro e; exact b (e.symm ▸ dvd_zero _)
  have hh : h ≠ 0 := by omega
  have tt := ht.ne_zero
  have hz := Nat.factorization_eq_zero_of_not_dvd (show ¬3 ∣ h by omega)
  have six : (6:ℕ).factorization 3 = 1 := by
    rw [show 6=2*3 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2),
      Nat.prime_three.factorization,Finsupp.single_eq_same]
  have v := congrArg (fun m : ℕ => m.factorization 3) eq
  change (A*(3^c*B)).factorization 3 = (6*h*t^2).factorization 3 at v
  rw [Nat.factorization_mul ha (by positivity), Nat.factorization_mul (by positivity) hb,
    Nat.factorization_mul (by positivity) (pow_ne_zero 2 tt), Nat.factorization_mul (by decide) hh,
    Nat.factorization_pow,Nat.factorization_pow] at v
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    Nat.prime_three.factorization,Finsupp.single_eq_same,six,hz,
    Nat.factorization_eq_zero_of_not_dvd a,Nat.factorization_eq_zero_of_not_dvd b] at v
  have cap := (Nat.squarefree_iff_factorization_le_one tt).mp ht 3
  by_cases d : 3 ∣ t
  · have e := (Nat.prime_three.dvd_iff_one_le_factorization tt).mp d
    have cc : c=3 := by omega
    refine Or.inr ⟨cc,d,?_⟩
    rw [cc] at eq
    have id : 3*(t/3)=t := Nat.mul_div_cancel' d
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 27)
    calc
      _ = A*(3^3*B) := by ring
      _ = 6*h*t^2 := eq
      _ = 6*h*(3*(t/3))^2 := by rw [id]
      _ = _ := by ring
  · have z := Nat.factorization_eq_zero_of_not_dvd d
    have cc : c=1 := by omega
    rw [cc] at eq
    exact Or.inl ⟨cc,d,by linarith only [eq]⟩
