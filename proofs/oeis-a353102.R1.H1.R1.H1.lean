import OMAReductions.R_oeis_a353102_R1_H1_R1
import Mathlib

open Finset
open OMA.R_oeis_a353102_R1 (small_prime)

theorem OMA.solution : OMA.R_oeis_a353102_R1_H1_R1.H1 := by
  intro n hn hr
  let pick := fun d : ℕ => if d^2 < n then d else n / d
  let J := n.divisors.filter (fun d => 1 < d ∧ d % 12 = 1)
  have hn0 : n ≠ 0 := by omega
  have good (d : ℕ) (hd : d ∈ J) : n / d % 12 = n % 12 := by
    obtain ⟨hm, _, hrd⟩ := Finset.mem_filter.mp hd
    have he := congrArg (fun m : ℕ => m % 12) (Nat.mul_div_cancel' (Nat.mem_divisors.mp hm).1)
    change d * (n / d) % 12 = n % 12 at he
    rw [Nat.mul_mod, hrd] at he
    omega
  have recover (d : ℕ) (hd : d ∈ J) :
      (if pick d % 12 = 1 then pick d else n / pick d) = d := by
    have hv := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    obtain ⟨hd1, hm⟩ := (Finset.mem_filter.mp hd).2
    have hc := good d hd
    unfold pick
    split
    · simp
    · rw [if_neg (by omega), Nat.div_div_self hv hn0]
  apply Finset.card_le_card_of_injOn pick
  · intro d hd
    have hv := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    obtain ⟨hd1, hm⟩ := (Finset.mem_filter.mp hd).2
    have hc := good d hd
    have he := Nat.mul_div_cancel' hv
    have hlow := Nat.mod_le (n / d) 12
    have hj : pick d ∣ n ∧ 1 < pick d ∧ (pick d)^2 < n ∧
        (pick d % 12 = 1 ∨ pick d % 12 = n % 12) := by
      unfold pick
      split
      · exact ⟨hv, by omega, by assumption, Or.inl hm⟩
      · rename_i h
        have hl : n / d < d := by
          rcases lt_trichotomy (n / d) d with hlt|heq|hgt
          · exact hlt
          · omega
          · exact False.elim (h (by rw [sq]; exact (Nat.mul_lt_mul_of_pos_left hgt
              (show 0 < d by omega)).trans_eq he))
        refine ⟨⟨d,(Nat.div_mul_cancel hv).symm⟩, by omega, ?_, Or.inr hc⟩
        rw [sq]
        exact (Nat.mul_lt_mul_of_pos_right hl (by omega)).trans_eq he
    obtain ⟨hdiv,h1,h2,hres⟩ := hj
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨small_prime hr hdiv h1 h2, hdiv, hn0⟩, h2, hres⟩
  · intro d hd e he eq
    exact (recover d hd).symm.trans
      ((congrArg (fun p => if p % 12 = 1 then p else n / p) eq).trans (recover e he))
