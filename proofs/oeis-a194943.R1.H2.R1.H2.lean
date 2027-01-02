import OMAReductions.R_oeis_a194943_R1_H2_R1
import Mathlib

/-! Turn an omitted reduced residue into a lower bound on the least-prime quotient. -/

open OMA.S_oeis_a194943 Filter Real Finset Matrix

private theorem empty_class : ∀ n b L : ℕ, 0 < b → b < n → b.Coprime n →
    (∀ k < L, ¬ (k*n+b).Prime) → L ≤ a n := by
  intro n b L hb hbn hc hg
  obtain ⟨p,hp,hpr,hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq b (by omega : n ≠ 0) hc
  have hex : {x : ℕ | x.Prime ∧ b ≤ x ∧ n ∣ x-b}.Nonempty :=
    ⟨p,hpr,hp.le,(Nat.modEq_iff_dvd' hp.le).mp hmod.symm⟩
  have hs : (leastPrime n b).Prime ∧ b ≤ leastPrime n b ∧ n ∣ leastPrime n b - b :=
    Nat.sInf_mem hex
  have he : (leastPrime n b - b) / n * n + b = leastPrime n b := by
    rw [Nat.div_mul_cancel hs.2.2, Nat.sub_add_cancel hs.2.1]
  have hl : L ≤ (leastPrime n b - b) / n := by
    by_contra! h
    exact hg _ h (by rw [he]; exact hs.1)
  exact hl.trans (le_sup (f := fun c => (leastPrime n c - c) / n)
    (mem_filter.mpr ⟨mem_range.mpr hbn, hb, hc⟩))

theorem OMA.solution : OMA.R_oeis_a194943_R1_H2_R1.H2 := by
  rintro n L hn ⟨b,hb,hnot⟩
  obtain ⟨hbn,hc⟩ := mem_filter.mp hb
  have hlt := mem_range.mp hbn
  have hp : 0 < b := by
    by_contra! hz
    rw [show b = 0 by omega, Nat.coprime_zero_right] at hc
    omega
  apply empty_class n b L hp hlt hc.symm
  intro k hk hprime
  apply hnot
  have he : (k*n+b)%n = b := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
  refine mem_image.mpr ⟨k*n+b,mem_filter.mpr ⟨mem_range.mpr ?_,hprime,?_⟩,he⟩
  · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hk)
    nlinarith
  · rw [Nat.Coprime, Nat.gcd_rec, he, Nat.gcd_comm]
    exact hc
