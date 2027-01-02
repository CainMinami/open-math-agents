import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4_H1_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R4.H1.R3.H3: hypothesis H3 of reduction ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R4.H1.R3
-- Credit: @Zauberio

/-!
# Exact IND-CPA Distinguishing Advantage Identity (`R4.H1.R1.H2.R4.H1.R3.H3`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4_H1_R3.H3`:
for the ciphertext distinguisher `A(n, ct, r) = decide (pred(n, ct.drop 1, r) = ct.headD false)`:
1. On `Enc(x, false) = B(x) :: f(x)`, `A` accepts iff `pred(n, f x, r) = B x`.
2. On `Enc(x, true) = (!B(x)) :: f(x)`, `A` accepts iff `pred(n, f x, r) ≠ B x`, which is the
   exact complement set in `Fin n → Bool`, so its cardinality is `2^n - card`.
3. Subtracting yields `card / 2^n - (2^n - card) / 2^n = 2 * (card / 2^n) - 1`.
-/

namespace OMA.Proof_R4_H1_R1_H2_R4_H1_R3_H3

open Finset

private lemma bool_eq_not_iff (a b : Bool) : (a = !b) ↔ (a ≠ b) := by
  cases a <;> cases b <;> decide

theorem h3_main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4_H1_R3.H3 := by
  intro f B pred n r
  dsimp only
  let S : Finset (Fin n → Bool) :=
    univ.filter fun x : Fin n → Bool => pred (n, f (List.ofFn x), r) = B (List.ofFn x)
  have h0 :
      (univ.filter fun x : Fin n → Bool =>
        decide (pred (n, ((B (List.ofFn x) ^^ false) :: f (List.ofFn x)).drop 1, r) =
          ((B (List.ofFn x) ^^ false) :: f (List.ofFn x)).headD false) = true) = S := by
    ext x
    simp [S]
  have h1 :
      (univ.filter fun x : Fin n → Bool =>
        decide (pred (n, ((B (List.ofFn x) ^^ true) :: f (List.ofFn x)).drop 1, r) =
          ((B (List.ofFn x) ^^ true) :: f (List.ofFn x)).headD false) = true) = Sᶜ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, S,
      List.drop_succ_cons, List.drop_zero, List.headD_cons, Bool.xor_true, decide_eq_true_eq]
    exact bool_eq_not_iff _ _
  rw [h0, h1]
  have hcard_compl : Sᶜ.card = 2 ^ n - S.card := by
    rw [Finset.card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hle : S.card ≤ 2 ^ n := by
    calc S.card ≤ (univ : Finset (Fin n → Bool)).card := Finset.card_le_univ S
      _ = 2 ^ n := by simp
  rw [hcard_compl]
  have hsubQ : ((2 ^ n - S.card : ℕ) : ℚ) = (2 : ℚ) ^ n - (S.card : ℚ) := by
    rw [Nat.cast_sub hle]
    push_cast
    rfl
  rw [hsubQ]
  have hpow : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [hpow]
  ring

end OMA.Proof_R4_H1_R1_H2_R4_H1_R3_H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R4_H1_R3.H3 :=
  OMA.Proof_R4_H1_R1_H2_R4_H1_R3_H3.h3_main
