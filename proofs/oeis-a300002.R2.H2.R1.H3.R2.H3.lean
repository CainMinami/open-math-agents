import OMAReductions.R_oeis_a300002_R2_H2_R1_H3_R2
import Mathlib

open Finset OMA.R_oeis_a300002_R2_H2_R1_H3_R2

namespace InterpB3

private def delta (S : Finset ℕ) (i : ℕ) : ℤ := ∏ j ∈ S.erase i, ((i:ℤ)-j)
private def scale (S : Finset ℕ) : ℤ := S.lcm (delta S)
private def weight (S : Finset ℕ) (i : ℕ) : ℤ := scale S / delta S i
private def value (a : ℕ → ℕ) (y : ℕ) (S : Finset ℕ) (i : ℕ) : ℤ :=
  scale S * ((a i:ℤ) - y)
private def balanced (a : ℕ → ℕ) (y n : ℕ) (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, ((n:ℤ)-i) ∣ value a y S i) ∧
  ∑ i ∈ S, weight S i * (value a y S i / ((n:ℤ)-i)) = 0

private theorem delta_ne (S : Finset ℕ) (i : ℕ) : delta S i ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j hj
  have h := (mem_erase.mp hj).1
  omega

private theorem scale_ne (S : Finset ℕ) : scale S ≠ 0 :=
  lcm_ne_zero_iff.mpr fun i _ => delta_ne S i

private theorem cancel_weight {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) :
    weight S i * delta S i = scale S :=
  Int.ediv_mul_cancel (dvd_lcm hi)

private theorem congruent_sum (S : Finset ℕ) (u : ℕ → ℤ) (n i : ℕ) (hi : i ∈ S) :
    (∑ k ∈ S, u k * ∏ j ∈ S.erase k, ((n:ℤ)-j)) ≡ u i * delta S i [ZMOD (n:ℤ)-i] := by
  calc
    _ ≡ ∑ k ∈ S, u k * ∏ j ∈ S.erase k, ((i:ℤ)-j) [ZMOD (n:ℤ)-i] := by
      apply Int.ModEq.sum
      intro k _
      apply Int.ModEq.mul (Int.ModEq.refl _)
      apply Int.ModEq.prod
      intro j _
      apply Int.modEq_iff_dvd.mpr
      rw [show (i:ℤ)-j-(n-j) = -((n:ℤ)-i) by ring]
      exact dvd_neg.mpr (dvd_refl _)
    _ = u i * delta S i := by
      rw [sum_eq_single_of_mem i hi]
      · rfl
      intro k _ h
      rw [prod_eq_zero (mem_erase.mpr ⟨h.symm,hi⟩) (sub_self (i:ℤ)),mul_zero]

end InterpB3

open InterpB3

theorem OMA.solution : OMA.R_oeis_a300002_R2_H2_R1_H3_R2.H3 := by
  intro a y n S hn
  change ∑ i ∈ S, weight S i * ((a i:ℤ)-y) * ∏ j ∈ S.erase i, ((n:ℤ)-j) = 0 → balanced a y n S
  intro zero
  have div (i : ℕ) (hi : i ∈ S) : ((n:ℤ)-i) ∣ value a y S i := by
    have h := congruent_sum S (fun k => weight S k * ((a k:ℤ)-y)) n i hi
    rw [zero,Int.modEq_iff_dvd,sub_zero,mul_right_comm,cancel_weight hi] at h
    exact h
  refine ⟨div,?_⟩
  have nz : (∏ j ∈ S, ((n:ℤ)-j)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj
    have h : n ≠ j := fun e => hn (e ▸ hj)
    omega
  apply mul_right_cancel₀ nz
  rw [zero_mul, sum_mul]
  calc
    _ = scale S * (∑ i ∈ S, weight S i * ((a i:ℤ)-y) * ∏ j ∈ S.erase i, ((n:ℤ)-j)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [← mul_prod_erase S (fun j => ((n:ℤ)-j)) hi,← mul_assoc, mul_assoc (weight S i),
          Int.ediv_mul_cancel (div i hi)]
      unfold value
      ring
    _ = 0 := by rw [zero,mul_zero]
