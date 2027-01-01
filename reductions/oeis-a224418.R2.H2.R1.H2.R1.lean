import OMAReductions.R_oeis_a224418_R2_H2_R1

/-!
Refine H2 at n = 800.
-/

namespace OMA.R_oeis_a224418_R2_H2_R1_H2_R1

open Polynomial OMA.S_oeis_a224418

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 800 → ∃ q : ℕ, q.Prime ∧ q < n^2 ∧
    let f : (ZMod q)[X] := ∑ k ∈ Finset.range (n+1), C (p k : ZMod q) * X^(n-k)
    IsCoprime f (derivative f) ∧ (Matrix.of fun j i : Fin (n-1) =>
      ((X^((i.val+1)*q)-X^(i.val+1)) %ₘ f).coeff
        (if j.val = 0 then 0 else j.val + 1)).det ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 800 < n → ∃ q : ℕ, q.Prime ∧ q < n^2 ∧
    let f : (ZMod q)[X] := ∑ k ∈ Finset.range (n+1), C (p k : ZMod q) * X^(n-k)
    IsCoprime f (derivative f) ∧ (Matrix.of fun j i : Fin (n-1) =>
      ((X^((i.val+1)*q)-X^(i.val+1)) %ₘ f).coeff
        (if j.val = 0 then 0 else j.val + 1)).det ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a224418_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 800
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a224418_R2_H2_R1_H2_R1
