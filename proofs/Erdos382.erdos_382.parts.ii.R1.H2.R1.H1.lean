import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R1
import Mathlib

-- Credit: @jaredwilder
-- Independent finite witness: p = 1247209, product interval [p^2-9, p^2+3].

private def L : List ℕ := [10223, 311803, 69761, 99991, 1933, 5179, 3889, 695621, 15131, 6599, 13633,
  139487, 1039, 30881, 48481, 124721, 1247209, 352589, 129757, 3691, 35323, 93103, 85243]

set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1.H1 := by
  intro k _ _
  refine ⟨1555530289672, 1555530289684, ⟨by norm_num, by norm_num, by norm_num, ?_⟩, by omega⟩
  set P := ∏ m ∈ Finset.Icc 1555530289672 1555530289684, m with hP
  have hpos : 0 < P := Finset.prod_pos fun m hm => by
    have := (Finset.mem_Icc.mp hm).1
    omega
  have hp : Nat.Prime 1247209 := by norm_num
  have hsq : 1247209 ^ 2 ∣ P :=
    Finset.dvd_prod_of_mem (fun m : ℕ => m) (Finset.mem_Icc.2 (by norm_num))
  have hdiv := (dvd_pow_self 1247209 two_ne_zero).trans hsq
  have hB : P ∣ (Nat.factorial 1000 * L.prod) ^ 13 := by
    rw [hP]
    decide +kernel
  have h : P.maxPrimeFac = 1247209 := by
    refine Nat.maxPrimeFac_eq_of_dvd_of_le P _ hpos hp hdiv ?_
    have hq := Nat.prime_maxPrimeFac_of_one_lt P (hp.one_lt.trans_le (Nat.le_of_dvd hpos hdiv))
    rcases hq.prime.dvd_or_dvd (hq.prime.dvd_of_dvd_pow (Nat.maxPrimeFac_dvd.trans hB)) with h | h
    · exact (hq.dvd_factorial.1 h).trans (by norm_num)
    · obtain ⟨a, ha, hqa⟩ := hq.prime.dvd_prod_iff.1 h
      have : ∀ a ∈ L, 0 < a ∧ a ≤ 1247209 := by decide
      exact (Nat.le_of_dvd (this a ha).1 hqa).trans (this a ha).2
  rw [h]
  exact hsq
