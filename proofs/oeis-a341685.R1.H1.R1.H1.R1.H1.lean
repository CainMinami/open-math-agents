import OMAReductions.R_oeis_a341685_R1_H1_R1_H1_R1
import Mathlib

open Finset Polynomial

private def partialD (m : ℕ) : ℤ := ∑ k ∈ range (3*m), (k.factorial : ℤ)

private theorem jumpD (m : ℕ) :
    partialD (m+1) = partialD m + ((3*m).factorial:ℤ) * (1+3*(3*(m:ℤ)^2+4*m+1)) := by
  unfold partialD
  rw [show 3*(m+1) = 3*m+2+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ,
    Nat.factorial_succ (3*m+1),Nat.factorial_succ (3*m)]
  push_cast
  ring

private theorem facD (m : ℕ) :
    ((3*(m+1)).factorial : ℤ) =
      ((3*m).factorial:ℤ) * 3 * (((m:ℤ)+1)*(3*m+2)*(3*m+1)) := by
  rw [show 3*(m+1) = 3*m+2+1 by omega,Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  ring

private theorem dvdD (m : ℕ) : (3:ℤ)^m ∣ ((3*m).factorial:ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [facD,pow_succ]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_right ih _) _

private theorem tailD (m N : ℕ) (h : m < N) :
    ∃ t : ℤ, partialD N = partialD m + ((3*m).factorial:ℤ) * (1+3*t) := by
  induction N, h using Nat.le_induction with
  | base => exact ⟨_,jumpD m⟩
  | succ N h ih =>
    obtain ⟨t,ht⟩ := ih
    have hle : 3*(m+1) ≤ 3*N := by omega
    have hd : ((3*(m+1)).factorial:ℤ) ∣ ((3*N).factorial:ℤ) := by
      exact_mod_cast Nat.factorial_dvd_factorial hle
    rw [facD] at hd
    obtain ⟨k,hk⟩ := hd
    refine ⟨t+(((m:ℤ)+1)*(3*m+2)*(3*m+1))*k*(1+3*(3*(N:ℤ)^2+4*N+1)),?_⟩
    rw [jumpD N,ht,hk]
    ring
private theorem exactTailD (m N : ℕ) (hm : m < N) :
    m ≤ (3*m).factorial.factorization 3 ∧ ∃ u : ℤ, ¬ (3:ℤ) ∣ u ∧
      partialD N = partialD m + 3^((3*m).factorial.factorization 3)*u := by
  let v := (3*m).factorial.factorization 3
  have hn := (Nat.factorial_pos (3*m)).ne'
  have hle := (Nat.prime_three.pow_dvd_iff_le_factorization hn (k := m)).mp
    (by exact_mod_cast dvdD m)
  have hd : (3:ℤ)^v ∣ ((3*m).factorial:ℤ) := by
    exact_mod_cast (Nat.prime_three.pow_dvd_iff_le_factorization hn (k := v)).mpr le_rfl
  obtain ⟨r,hr⟩ := hd
  have hr3 : ¬ (3:ℤ) ∣ r := by
    intro h
    have d : (3:ℤ)^(v+1) ∣ ((3*m).factorial:ℤ) := by
      rw [hr,pow_succ]
      exact mul_dvd_mul_left _ h
    exact (Nat.not_succ_le_self v)
      ((Nat.prime_three.pow_dvd_iff_le_factorization hn).mp (by exact_mod_cast d))
  obtain ⟨t,ht⟩ := tailD m N hm
  refine ⟨hle,r*(1+3*t),?_,?_⟩
  · intro hu
    have hp : Prime (3:ℤ) := by norm_num
    exact (hp.dvd_mul.mp hu).elim hr3 (by omega)
  · rw [ht,hr,mul_assoc]

theorem OMA.solution : OMA.R_oeis_a341685_R1_H1_R1_H1_R1.H1 := exactTailD
