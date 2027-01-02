import OMAReductions.R_oeis_a218830_R1

/-!
Replace primality in the binary correlation by von Mangoldt weights.
Nonprime prime powers cost at most sqrt(m) times the binary logarithm
on each side. The remaining lower bound can therefore be much smaller
than a linear main term.
-/

namespace OMA.R_oeis_a218830_R1_H1_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ m : ℕ, ((Icc 1 m).filter (fun x => IsPrimePow x ∧ ¬ x.Prime)).card ≤
    Nat.sqrt m * Nat.log 2 m

def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∑ q ∈ Icc 1 ((m-1)/2), vonMangoldt q * vonMangoldt (m-2*q)) ≤
    ((((Icc 1 ((m-1)/2)).filter fun q => q.Prime ∧ (m-2*q).Prime).card +
      2 * ((Icc 1 m).filter fun x => IsPrimePow x ∧ ¬ x.Prime).card : ℕ) : ℝ) * Real.log m ^ 2

def H3 : Prop :=
  ∀ (k m : ℕ), k ≤ ((Icc 1 ((m-1)/2)).filter fun q => q.Prime ∧ (m-2*q).Prime).card →
    ∃ f : Fin k → ℕ × ℕ, Function.Injective f ∧
      ∀ i, ((f i).1).Prime ∧ ((f i).2).Prime ∧ m = (f i).1 + 2 * (f i).2

def H4 : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M < m → Odd m →
    ((Nat.sqrt m + 2 * (Nat.sqrt m * Nat.log 2 m) : ℕ) : ℝ) * Real.log m ^ 2 ≤
      ∑ q ∈ Icc 1 ((m-1)/2), vonMangoldt q * vonMangoldt (m-2*q)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a218830_R1.H1 := by
  intro powers upper extract lower k
  obtain ⟨M,hM⟩ := lower
  refine ⟨max (max M 2) (k*k), ?_⟩
  intro m hm ho
  have hg : 2 ≤ m := by omega
  have hp : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have h := le_of_mul_le_mul_right ((hM m (by omega) ho).trans (upper m hg)) (sq_pos_of_pos hp)
  have hnat := Nat.cast_le.mp h
  have hk : k ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
  exact extract k m (by have := powers m; omega)

end OMA.R_oeis_a218830_R1_H1_R1
