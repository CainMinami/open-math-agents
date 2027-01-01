import OMAReductions.R_oeis_a172287_R2

/-!
A negative balance on every sufficiently late block forces all prefix
sums to tend to minus infinity. The odd endpoint contributes nothing
because the missing input is even. Summing prefixes gives a single
triangular weight in place of moving intervals.
-/

namespace OMA.R_oeis_a172287_R2_H4_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ F : ℕ → ℤ, ∀ B : ℕ, (∀ n : ℕ, B < n → F n < F (n/2)) →
    ∀ M : ℤ, ∃ A : ℕ, ∀ n : ℕ, A ≤ n → F n ≤ M

def H2 : Prop :=
  ∀ (g : ℕ → ℤ) (M : ℤ) (A : ℕ), (∀ n : ℕ, A ≤ n → (∑ p ∈ range n, g p) ≤ M) →
    ∃ T : ℕ, ∀ n : ℕ, T ≤ n → (∑ p ∈ range n, ((n:ℤ)-p)*g p) < (M+1)*n

def H3 : Prop :=
  ∃ C : ℤ, ∀ T : ℕ, ∃ N : ℕ, T ≤ N ∧
    let S := (range N).filter (fun p : ℕ =>
      p%7 = 3 ∧ (2*p-3)^2 < (p*(2*p-3)).minFac^9)
    C*N ≤ ∑ p ∈ S, ((N:ℤ)-p)*(1+20*liouville (p*(2*p-3)))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a172287_R2.H4 := by
  rintro drift average ⟨C,lower⟩ B
  let P := fun p : ℕ => p%7 = 3 ∧ (2*p-3)^2 < (p*(2*p-3)).minFac^9
  let g := fun p : ℕ => if P p then 1+20*liouville (p*(2*p-3)) else (0:ℤ)
  let F := fun n => ∑ p ∈ range n, g p
  by_contra no
  have down (X : ℕ) (hX : B < X) : F (2*X) < F X := by
    let R := (Ico X (2*X)).filter P
    have bad : 20*(∑ p ∈ R, liouville (p*(2*p-3))) < -(R.card:ℤ) := by
      by_contra! good
      exact no ⟨X,hX,good⟩
    have hsum : (∑ p ∈ Ico X (2*X), g p) =
        (R.card:ℤ)+20*(∑ p ∈ R, liouville (p*(2*p-3))) := by
      unfold R g
      rw [← sum_filter, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    unfold F
    rw [← sum_range_add_sum_Ico g (by omega : X ≤ 2*X)]
    omega
  have evenZero (X : ℕ) (hx : 10 ≤ X) : g (2*X) = 0 := by
    have hd : 2 ∣ 2*X*(2*(2*X)-3) := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hmin := Nat.pow_le_pow_left (Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) hd) 9
    have hh := Nat.pow_le_pow_left (show 30 ≤ 2*(2*X)-3 by omega) 2
    have hn : ¬ P (2*X) := by unfold P; omega
    exact if_neg hn
  have allDown : ∀ n : ℕ, 2*B+20 < n → F n < F (n/2) := by
    intro n hn
    have h := down (n/2) (by omega)
    rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with he|he
    · exact (congrArg F he).trans_lt h
    · have hstep : F n = F (2*(n/2)) := by
        conv_lhs => rw [he]
        unfold F
        rw [sum_range_succ,evenZero (n/2) (by omega),add_zero]
      exact hstep.trans_lt h
  obtain ⟨A,hA⟩ := drift F (2*B+20) allDown (C-1)
  obtain ⟨T,hT⟩ := average g (C-1) A hA
  obtain ⟨N,hN,hlo⟩ := lower T
  have hi := hT N hN
  dsimp only at hlo
  rw [sum_filter] at hlo
  rw [sub_add_cancel] at hi
  unfold g P at hi
  simp only [mul_ite,mul_zero] at hi
  exact hi.not_ge hlo

end OMA.R_oeis_a172287_R2_H4_R1
