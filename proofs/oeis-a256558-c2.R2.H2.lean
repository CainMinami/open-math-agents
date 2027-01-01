import OMAReductions.R_oeis_a256558_c2_R2
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a256558_c2_R2.H2 := by
  classical
  intro A P B inst
  let ok := fun x => ∀ q ∈ P, ¬ B x q
  have val (x : ℕ) :
      (∑ s ∈ P.powerset, (-1:ℤ)^s.card * (if ∀ q ∈ s, B x q then 1 else 0)) =
        if ok x then 1 else 0 := by
    let f := fun q : ℕ => if B x q then (-1:ℤ) else 0
    calc
      _ = ∑ s ∈ P.powerset, ∏ q ∈ s, f q := by
        apply sum_congr rfl
        intro s _
        split
        next all =>
          rw [mul_one]
          rw [← prod_const]
          exact prod_congr rfl fun q hq => (show f q = -1 from if_pos (all q hq)).symm
        next fail =>
          push Not at fail
          obtain ⟨q,hq,absent⟩ := fail
          rw [mul_zero]
          exact (prod_eq_zero hq (show f q = 0 from if_neg absent)).symm
      _ = ∏ q ∈ P, (1+f q) := (prod_one_add (f:=f) P).symm
      _ = _ := by
        split
        next yes =>
          apply prod_eq_one
          intro q hq
          simp [f,yes q hq]
        next no =>
          dsimp [ok] at no
          push Not at no
          obtain ⟨q,hq,bad⟩ := no
          exact prod_eq_zero hq (by simp [f,bad])
  have exact_count : (∑ s ∈ P.powerset, (-1:ℤ)^s.card *
      (((A.filter fun x => ∀ q ∈ s, B x q).card):ℤ)) = ((A.filter ok).card:ℤ) := by
    calc
      _ = ∑ s ∈ P.powerset, ∑ x ∈ A,
            (-1:ℤ)^s.card * (if ∀ q ∈ s, B x q then 1 else 0) := by
        apply sum_congr rfl
        intro s _
        rw [← mul_sum,← sum_filter]
        simp
      _ = _ := by
        rw [sum_comm]
        simp_rw [val]
        rw [← sum_filter]
        simp
  rw [exact_count,Int.natCast_pos,card_pos]
  simp [Finset.Nonempty,ok]
