import OMAReductions.R_oeis_a124648_R1_H2_R1_H1_R1

open Finset

private theorem discrepancy (I : Finset ℕ) (A : Finset ℕ) (sub : A ⊆ I)
    (small : 2*A.card ≤ I.card) (f : ℕ → ℕ) :
    (2 * ∑ x ∈ A, f x - ∑ x ∈ I, f x)^2 ≤
      I.card * ∑ x ∈ I, (f x)^2 - (∑ x ∈ I, f x)^2 := by
  classical
  let c := ∑ x ∈ I, f x
  let M := I.card
  let g (x : ℕ) := (M:ℤ) * f x - c
  have tot : ∑ x ∈ I, g x = 0 := by
    unfold g
    rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    simp [M,c]
  let h (x : ℕ) := if x ∈ A then g x else -g x
  have sig : ∑ x ∈ I, h x = 2*∑ x ∈ A, g x := by
    have t := sum_sdiff sub (f := g)
    rw [tot] at t
    rw [← sum_sdiff sub (f := h)]
    have hs : ∑ x ∈ I \ A, h x = -∑ x ∈ I \ A, g x := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl (fun x hx => if_neg (mem_sdiff.mp hx).2)
    have hp : ∑ x ∈ A, h x = ∑ x ∈ A, g x :=
      sum_congr rfl (fun x hx => if_pos hx)
    rw [hs,hp]
    linarith
  have sq : ∑ x ∈ I, (h x)^2 = (M:ℤ)^2 * ∑ x ∈ I, (f x:ℤ)^2 - M*c^2 := by
    calc
      _ = ∑ x ∈ I, ((M:ℤ)^2*(f x:ℤ)^2 - 2*M*c*f x + c^2) := by
        apply sum_congr rfl
        intro x _
        unfold h g
        split <;> ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul]
        unfold M c
        push_cast
        ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := I) (f := h)
  rw [sig,sq] at hcs
  unfold g at hcs
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hcs
  by_cases pos : c < 2*∑ x ∈ A, f x
  · have mp : 0 < M := by
      by_contra! e
      have e' : I = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero e)
      have ea : A = ∅ := by simpa [e'] using sub
      simp [c,e',ea] at pos
    have hlt : (c:ℤ) < 2*∑ x ∈ A, (f x:ℤ) := by exact_mod_cast pos
    have hs : 2*(A.card:ℤ) ≤ M := by exact_mod_cast small
    have non : 0 ≤ (M:ℤ) * (2*∑ x ∈ A, (f x:ℤ) - c) := by
      exact mul_nonneg (by positivity) (by linarith)
    have le : (M:ℤ) * (2*∑ x ∈ A, (f x:ℤ) - c) ≤
        2*(M*∑ x ∈ A, (f x:ℤ) - A.card*c) := by
      linarith [mul_le_mul_of_nonneg_right hs (Int.natCast_nonneg c)]
    have fin := (pow_le_pow_left₀ non le 2).trans hcs
    have final : (2*∑ x ∈ A, (f x:ℤ) - c)^2 + c^2 ≤
        M*∑ x ∈ I, (f x:ℤ)^2 := by
      apply le_of_mul_le_mul_left _ (by positivity : (0:ℤ) < (M:ℤ)^2)
      linear_combination fin
    apply Nat.le_sub_of_add_le
    change (2 * ∑ x ∈ A, f x - c)^2 + c^2 ≤ M * ∑ x ∈ I, (f x)^2
    zify [pos.le]
    exact final
  · rw [Nat.sub_eq_zero_of_le (not_lt.mp pos),zero_pow (by decide : 2 ≠ 0)]
    exact Nat.zero_le _

theorem OMA.solution : OMA.R_oeis_a124648_R1_H2_R1_H1_R1.H1 := by
  intro k I A sub small B b inside step f
  let V := fun j => I.card * ∑ x ∈ I, (f j x)^2 - (B j).card^2
  let E := fun j => 2*(B (j+1)).card-(B j).card
  have lim (j : ℕ) : (E j)^2 ≤ V j := by
    have tot : ∑ x ∈ I, f j x = (B j).card := by
      unfold f
      rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun n _ => inside j n)]
    have keep : ∑ x ∈ A, f j x = (B (j+1)).card := by
      unfold f
      rw [sum_card_fiberwise_eq_card_filter,step]
    have h := discrepancy I A sub small (f j)
    rw [tot,keep] at h
    exact h
  have w : ∑ j ∈ range k, (2:ℕ)^j ≤ 2^k := by
    suffices ∑ j ∈ range k, (2:ℕ)^j + 1 = 2^k by omega
    clear lim
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,pow_succ]; omega
  have aux := sum_sq_le_sum_mul_sum_of_sq_le_mul (range k)
    (r := fun j => 2^j*E j) (f := fun j => 2^j) (g := fun j => 2^j*V j)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) (fun j _ => by
      rw [mul_pow,sq (2^j),mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (lim j)))
  exact aux.trans (Nat.mul_le_mul_right _ w)

