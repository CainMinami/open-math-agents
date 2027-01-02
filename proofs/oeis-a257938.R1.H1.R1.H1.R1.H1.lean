import OMAReductions.R_oeis_a257938_R1_H1_R1_H1_R1
import Mathlib

open Finset ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a257938_R1_H1_R1_H1_R1.H1 := by
  intro a z
  let S := (Icc 2 z).filter fun q => q.Prime ∧ ¬q ∣ a
  let t := ∏ q ∈ S, q
  refine ⟨t,?_⟩
  intro p hp hz hd
  by_cases ha : p ∣ a
  · have avoid (T : Finset ℕ) (hT : T ⊆ S) : ¬ p ∣ ∏ q ∈ T, q := by
      induction T using Finset.induction_on with
      | empty => simpa using hp.ne_one
      | @insert q T hq ih =>
        have h := (mem_filter.mp (hT (mem_insert_self q T))).2
        rw [prod_insert hq,hp.dvd_mul]
        rintro (hdiv | hdiv)
        · rcases (Nat.dvd_prime h.1).mp hdiv with h₁|h₂
          · exact hp.ne_one h₁
          · exact h.2 (h₂ ▸ ha)
        · exact ih (fun x hx => hT (mem_insert_of_mem hx)) hdiv
    have ht : ¬ p ∣ t := avoid S (Subset.refl _)
    rcases hp.dvd_mul.mp hd with h | h
    · exact ht ((Nat.dvd_add_iff_right ha).mpr h)
    · exact ht (((hp.dvd_mul).mp ((Nat.dvd_add_iff_right ha).mpr h)).elim id id)
  · have ht : p ∣ t := dvd_prod_of_mem (fun q => q)
      (show p ∈ S from mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hz⟩,hp,ha⟩)
    rcases hp.dvd_mul.mp hd with h | h
    · exact ha ((Nat.dvd_add_iff_left ht).mpr h)
    · exact ha ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left ht t)).mpr h)
