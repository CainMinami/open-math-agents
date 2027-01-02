import OMAReductions.R_oeis_a215050_R1_H1_R1
import Mathlib

/-! # Sieving even bases by divisors congruent to one modulo 32 -/

open Filter MeasureTheory Topology OMA.S_oeis_a215050

private theorem evenCount (n : ℕ) :
    a n = ((Finset.Icc 1 ((10^n-1)/2)).filter fun b : ℕ => (1+(2*b)^16).Prime).card := by
  have evenInput (b : ℕ) (hb : 2 ≤ b) (h : (1+b^16).Prime) : b%2 = 0 := by
    have hu : 2^16 ≤ b^16 := Nat.pow_le_pow_left hb 16
    have ho := h.eq_two_or_odd.resolve_left (by omega)
    by_contra hn
    rw [Nat.add_mod, Nat.pow_mod, show b%2 = 1 by omega] at ho
    norm_num at ho
  unfold a
  refine Finset.card_bij' (fun (b : ℕ) _ => b/2) (fun (j : ℕ) _ => 2*j) ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hb
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hm
    have he := evenInput b hl hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, by rwa [show 2*(b/2) = b by omega]⟩
  · intro j hj
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hj
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hm
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hp⟩
  · intro b hb
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hb
    have he := evenInput b (Finset.mem_Icc.mp hm).1 hp
    change 2*(b/2) = b
    omega
  · intro j _
    omega

private theorem primeCriterion {b : ℕ} (hb : 2 ≤ b) (he : 2 ∣ b) :
    (1+b^16).Prime ↔
    ∀ q ∈ Finset.Icc 2 (b^8), q.Prime → q%32 = 1 → ¬ q ∣ 1+b^16 := by
  have hpow : (b^8)^2 = b^16 := (pow_mul b 8 2).symm
  have hp8 : 1 ≤ b^8 := one_le_pow₀ (by omega)
  constructor
  · intro hp q hq hqp _ hd
    have heq := (Nat.prime_dvd_prime_iff_eq hqp hp).mp hd
    have hle := (Finset.mem_Icc.mp hq).2
    nlinarith
  · intro test
    by_contra h
    let q := (1+b^16).minFac
    have hq : q.Prime := Nat.minFac_prime (by nlinarith : 1+b^16 ≠ 1)
    have hd : q ∣ 1+b^16 := Nat.minFac_dvd _
    have hsq : q^2 ≤ 1+b^16 := Nat.minFac_sq_le_self (by omega) h
    have hle : q ≤ b^8 := by
      by_contra! hlt
      nlinarith [Nat.pow_le_pow_left (show b^8+1 ≤ q from hlt) 2]
    have hq2 : q ≠ 2 := by
      intro hh
      have hh' : 2 ∣ 1+b^16 := hh ▸ hd
      have := (Nat.dvd_add_iff_left (dvd_pow he (by decide : 16 ≠ 0))).mpr hh'
      omega
    obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt (a:=b) (n:=4) hq hq2
      (by rw [add_comm]; exact hd)
    have hr : q%32 = 1 := by
      change q = k*32+1 at hk
      omega
    exact test q (Finset.mem_Icc.mpr ⟨hq.two_le,hle⟩) hq hr hd

private theorem sieveCount (n : ℕ) :
    a n = ((Finset.Icc 1 ((10^n-1)/2)).filter fun j : ℕ =>
      ∀ q ∈ Finset.Icc 2 ((2*j)^8), q.Prime → q%32 = 1 → ¬ q ∣ 1+(2*j)^16).card := by
  rw [evenCount]
  congr 1
  apply Finset.filter_congr
  intro j hj
  have := (Finset.mem_Icc.mp hj).1
  exact primeCriterion (by omega) (dvd_mul_right 2 j)


theorem OMA.solution : OMA.R_oeis_a215050_R1_H1_R1.H2 := sieveCount
