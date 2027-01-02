import OMAReductions.R_oeis_a194943_R1_H1_R1
import Mathlib

/-! An empty initial interval forces a large least-prime quotient. -/

open OMA.S_oeis_a194943 Filter Real Finset

theorem OMA.solution : OMA.R_oeis_a194943_R1_H1_R1.H1 := by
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
