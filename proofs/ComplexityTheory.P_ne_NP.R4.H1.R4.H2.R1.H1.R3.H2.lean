import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R3
import Mathlib
-- Credit: @charlesbreeze with GPT-6
-- Reduction by @Zauberio
open Finset
open scoped BigOperators

private lemma trans_exp (d : ℕ) (f : (Fin (2*d) → ZMod (2^d)) → ℚ)
    (s : Fin (2*d) → ZMod (2^d)) :
    (𝔼 b : Fin (2*d) → ZMod (2^d), f (b+s)) =
      𝔼 b : Fin (2*d) → ZMod (2^d), f b := by
  classical
  exact Fintype.expect_equiv (Equiv.addRight s) _ _ (fun _ => rfl)

set_option maxHeartbeats 1000000 in
private lemma norm_exp (n c k : ℕ) (S : Type) [Fintype S] [Nonempty S]
    (f : S → (Fin n → Bool) × (Fin c → Bool) → ℕ → Bool)
    (hn : 4 ≤ n) :
    let r := 2 * (n.sqrt / 2)
    (∀ j < r, (𝔼 θ : S, 𝔼 z : (Fin n → Bool) × (Fin c → Bool), ((f θ z j).toNat : ℚ)) <
      1 / (n : ℚ)^k) →
    (∑ θ : S, ∑ z : (Fin n → Bool) × (Fin c → Bool), ∑ j ∈ range r, (f θ z j).toNat) * n^k <
      2^(n+c) * Fintype.card S * r := by
  classical
  dsimp only
  let r := 2 * (n.sqrt / 2)
  change (∀ j < r, _) → _
  intro hf
  have hr : 0 < r := by
    have : 2 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    dsimp [r]; omega
  -- sum the pointwise inequalities
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega : r ≠ 0))
    (fun j hj => hf j (Finset.mem_range.mp hj))
  simp_rw [Fintype.expect_eq_sum_div_card] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  simp only [← Finset.sum_div] at hsum
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hsum
  have hc : (0 : ℚ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hn' : (0 : ℚ) < (n : ℚ)^k := by
    have : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hsum' := (div_lt_iff₀ hc).mp hsum
  have hsum'' := (div_lt_iff₀ (show (0 : ℚ) < ↑(2^n * 2^c : ℕ) by positivity)).mp hsum'
  have he : (∑ j ∈ range r, ∑ θ : S, ∑ z : (Fin n → Bool) × (Fin c → Bool),
      ((f θ z j).toNat : ℚ)) =
      ∑ θ : S, ∑ z : (Fin n → Bool) × (Fin c → Bool), ∑ j ∈ range r, ((f θ z j).toNat : ℚ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro θ _
    rw [Finset.sum_comm]
  rw [he] at hsum''
  have hrat : ((∑ θ : S, ∑ z : (Fin n → Bool) × (Fin c → Bool),
      ∑ j ∈ range r, (f θ z j).toNat : ℕ) : ℚ) * (n : ℚ)^k <
      (2 : ℚ)^(n+c) * Fintype.card S * r := by
    push_cast
    rw [pow_add]
    push_cast at hsum''
    field_simp at hsum''
    nlinarith
  exact_mod_cast hrat

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R3.H2 := by
  exact ⟨trans_exp, norm_exp⟩
