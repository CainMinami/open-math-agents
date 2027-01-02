import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R4.H4: hypothesis H4 of reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R4
-- Credit: @Zauberio

/-!
# Finite Coin-Averaging Principle (`R4.H1.R4.H2.R3.H3.R4.H4`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4.H4`:
if a predicate `P` holds on strictly less than a `q`-fraction of `Fin n → Bool` for every
fixed coin vector `r : Fin m → Bool`, then every subset `s ⊆ {z | P z = true}` has density
strictly below `q` in `(Fin n → Bool) × (Fin m → Bool)`.
-/

namespace OMA.Proof_R4_H1_R4_H2_R3_H3_R4_H4

open Finset

theorem h4_main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4.H4 := by
  intro n m P q hr s hs
  have hsub : s ⊆ univ.filter (fun z : (Fin n → Bool) × (Fin m → Bool) => P z = true) := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and]
    exact hs z hz
  have hcard_le : s.card ≤ (univ.filter (fun z : (Fin n → Bool) × (Fin m → Bool) => P z = true)).card :=
    card_le_card hsub
  have hfib : (univ.filter (fun z : (Fin n → Bool) × (Fin m → Bool) => P z = true)).card =
      ∑ r : Fin m → Bool, (univ.filter fun x : Fin n → Bool => P (x, r) = true).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hswap :
        (∑ z : (Fin n → Bool) × (Fin m → Bool), if P z = true then 1 else 0) =
        ∑ r : Fin m → Bool, ∑ x : Fin n → Bool, if P (x, r) = true then 1 else 0 := by
      rw [Fintype.sum_prod_type_right]
    rw [hswap]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have h2n_pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  have h2nm_pos : (0 : ℚ) < (2 : ℚ) ^ (n + m) := by positivity
  have hterm : ∀ r : Fin m → Bool,
      ((univ.filter fun x : Fin n → Bool => P (x, r) = true).card : ℚ) < q * (2 : ℚ) ^ n := by
    intro r
    exact (div_lt_iff₀ h2n_pos).mp (hr r)
  have hne : (univ : Finset (Fin m → Bool)).Nonempty := univ_nonempty
  have hsum_lt : (∑ r : Fin m → Bool,
      ((univ.filter fun x : Fin n → Bool => P (x, r) = true).card : ℚ)) <
      q * (2 : ℚ) ^ (n + m) := by
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun r _ => hterm r)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul] at hlt
    have heq : ((2 ^ m : ℕ) : ℚ) * (q * (2 : ℚ) ^ n) = q * (2 : ℚ) ^ (n + m) := by
      push_cast
      rw [pow_add]
      ring
    rwa [heq] at hlt
  have hle_q : (s.card : ℚ) ≤
      ∑ r : Fin m → Bool, ((univ.filter fun x : Fin n → Bool => P (x, r) = true).card : ℚ) := by
    exact_mod_cast (hcard_le.trans_eq hfib)
  exact (div_lt_iff₀ h2nm_pos).mpr (lt_of_le_of_lt hle_q hsum_lt)

end OMA.Proof_R4_H1_R4_H2_R3_H3_R4_H4

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4.H4 :=
  OMA.Proof_R4_H1_R4_H2_R3_H3_R4_H4.h4_main
