import OMAReductions.R_OeisA71524_conjecture2_R1_H2_R1_H3_R1
import Mathlib

open Finset

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_OeisA71524_conjecture2_R1_H2_R1_H3_R1.H2 := by
  intro d N hd large R w zero
  have np : (0:ℤ) < N := by omega
  let z (t : ℕ) (i : Fin d) := -(∑ j ∈ R i, (t*w j)/(N:ℤ))
  have bounds (t : ℕ) (i : Fin d) : 0 ≤ z t i ∧ z t i < d := by
    let r (j : Fin d) := (t*w j)%(N:ℤ)
    have eq : (N:ℤ) * z t i = ∑ j ∈ R i, r j := by
      have h := sum_congr (s₁ := R i) rfl (fun j _ => Int.emod_add_mul_ediv ((t:ℤ)*w j) (N:ℤ))
      rw [sum_add_distrib,← mul_sum,← mul_sum,zero,mul_zero] at h
      unfold z r
      linarith only [h]
    have lo : 0 ≤ ∑ j ∈ R i, r j := sum_nonneg (fun _ _ => Int.emod_nonneg _ np.ne')
    have hi := sum_le_card_nsmul (R i) r ((N:ℤ)-1)
      (fun j _ => by unfold r; have := Int.emod_lt_of_pos ((t:ℤ)*w j) np; omega)
    rw [nsmul_eq_mul] at hi
    have size : (R i).card ≤ d := by simpa only [Fintype.card_fin] using card_le_univ (R i)
    have up := hi.trans (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr size) (by omega))
    constructor
    · exact Int.le_of_mul_le_mul_left (by rw [mul_zero,eq]; exact lo) np
    · by_contra! bad
      have h := mul_le_mul_of_nonneg_left bad np.le
      have pos : (0:ℤ) < d := by omega
      linarith only [h,eq,up,pos]
  let f (t : Fin N) (i : Fin d) : Fin d := ⟨(z t i).toNat,by have := bounds t i; omega⟩
  obtain ⟨t,u,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [Fintype.card_fun,Fintype.card_fin] using large)
  have out (a b : Fin N) (lt : a < b) (he : f a = f b) :
      ∃ t u : ℕ, t < u ∧ u < N ∧ ∀ i,
        ∑ j ∈ R i, ((u*w j)/(N:ℤ) - (t*w j)/(N:ℤ)) = 0 := by
    refine ⟨a,b,lt,b.isLt,fun i => ?_⟩
    have hz : z a i = z b i := by
      rw [← Int.toNat_of_nonneg (bounds a i).1,← Int.toNat_of_nonneg (bounds b i).1]
      exact congrArg (fun v : Fin d => (v.val:ℤ)) (congrFun he i)
    rw [sum_sub_distrib]
    unfold z at hz
    linarith only [hz]
  exact (lt_or_gt_of_ne ne).elim (fun h => out t u h eq) (fun h => out u t h eq.symm)
