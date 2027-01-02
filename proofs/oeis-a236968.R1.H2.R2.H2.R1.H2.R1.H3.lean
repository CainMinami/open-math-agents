import OMAReductions.R_oeis_a236968_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-! Turning a survivor of the sieve into four primes. -/

open Finset

theorem OMA.solution : OMA.R_oeis_a236968_R1_H2_R2_H2_R1_H2_R1.H3 := by
  intro n d x hn hd B F hx hfree
  have hb : 8 ≤ B := Nat.le_sqrt.mpr (by omega)
  obtain ⟨hl,hu⟩ := mem_Ico.mp hx
  have hu' : x < (n-B)/d := (lt_max_iff.mp hu).resolve_left (by omega)
  have he : d*x < n-B := (Nat.mul_lt_mul_of_pos_left hu' (by omega : 0 < d)).trans_le
    (Nat.mul_div_le (n-B) d)
  have hex : x ≤ d*x := Nat.le_mul_of_pos_left _ (by omega)
  have primeFactor (m : ℕ) (hlo : 2 ≤ m) (hhi : m ≤ 6*n+1) (hm : (m : ℤ) ∣ F x) :
      m.Prime := by
    refine Nat.prime_def_le_sqrt.mpr ⟨hlo,?_⟩
    intro t ht hs htm
    have hq : t.minFac ∈ Nat.primesLE B := Nat.mem_primesLE.mpr
      ⟨(Nat.minFac_le (by omega : 0 < t)).trans (hs.trans (Nat.sqrt_le_sqrt hhi)),
        Nat.minFac_prime (by omega)⟩
    apply hfree _ hq
    have htm' : t.minFac ∣ m := (Nat.minFac_dvd t).trans htm
    exact dvd_trans (by exact_mod_cast htm' : (t.minFac : ℤ) ∣ (m : ℤ)) hm
  have idF : F x = (x : ℤ) * ((6*(n-d*x)-1 : ℕ) : ℤ) *
      ((6*(n-d*x)+1 : ℕ) : ℤ) * ((n+1-d-x : ℕ) : ℤ) := by
    dsimp only [F]
    push_cast [Nat.cast_sub (by omega : 1 ≤ 6*(n-d*x)),
      Nat.cast_sub (by omega : d*x ≤ n),Nat.cast_sub (by omega : x ≤ n+1-d),
      Nat.cast_sub (by omega : d ≤ n+1)]
    ring
  refine ⟨primeFactor _ (by omega) (by omega) ?_, fun h => ?_, by omega,
    primeFactor _ (by omega) (by omega) ?_, primeFactor _ (by omega) (by omega) ?_,
    primeFactor _ (by omega) (by omega) ?_⟩
  · rw [idF]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  · have := Nat.le_of_dvd (by omega : 0 < d) h
    omega
  · rw [idF]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · rw [idF]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · rw [idF]
    exact dvd_mul_left _ _
