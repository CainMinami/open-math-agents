import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R4_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
For odd squarefree n in (600, 1200] with at least four prime factors, the only
candidate is n = 1155 = 3 * 5 * 7 * 11; the divisibility hypothesis at r = 5
would demand 20 | (1155 / 5 - 1) = 230, which is false.
-/

open AgohGiuga
open scoped Nat

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R4_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hcomp hsqf hodd hcard hdiv hnd hwit
  rcases hodd with ⟨m, rfl⟩
  have hm_lo : 300 ≤ m := by omega
  have hm_hi : m ≤ 599 := by omega
  interval_cases m <;>
    (simp [← Nat.toFinset_factors, Nat.primeFactorsList_ofNat] at hcard; try omega)
