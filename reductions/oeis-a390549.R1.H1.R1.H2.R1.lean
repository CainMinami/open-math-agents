import OMAReductions.R_oeis_a390549_R1_H1_R1
import Mathlib

/-!
Use one cutoff for all bases up to X. For each small prime remove
the residue classes on which the polynomial vanishes. A lower bound
of order X/log X for this ordinary sifted count suffices. The Abel
step keeps a positive fraction of its slope in reserve to absorb A.
-/

namespace OMA.R_oeis_a390549_R1_H1_R1_H2_R1
open Finset OMA.S_oeis_a390549
open scoped Classical

def H1 : Prop :=
  ∀ n X b : ℕ, 2 ≤ b → b ≤ X →
    let p := Nat.nth Nat.Prime (n-1)
    (∀ q : ℕ, q.Prime → q^5 ≤ (p+n) * X^(p-2) →
      (p : ZMod q) + ∑ k ∈ range (n-1), (b : ZMod q)^(p - Nat.nth Nat.Prime k) ≠ 0) →
    Q n b < (Q n b).minFac ^ 5

def H2 : Prop :=
  ∀ f : ℕ → ℝ, (∀ k, 0 ≤ f k) → ∀ d : ℝ, 0 < d → ∀ m : ℕ, 2 ≤ m →
    (∀ k ≥ m, d*k / Real.log k ≤ ∑ b ∈ Icc 2 k, f b) →
    ∀ A : ℝ, ∃ Y : ℕ, ∀ X ≥ Y,
      A + (d/4) * Real.log (Real.log X) ≤ ∑ b ∈ Icc 2 X, f b / b

def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ d : ℝ, 0 < d ∧ ∃ m : ℕ, 2 ≤ m ∧ ∀ X ≥ m,
    let p := Nat.nth Nat.Prime (n-1)
    d*X / Real.log X ≤ (((Icc 2 X).filter (fun b : ℕ =>
      ∀ q : ℕ, q.Prime → q^5 ≤ (p+n) * X^(p-2) →
        (p : ZMod q) + ∑ k ∈ range (n-1), (b : ZMod q)^(p - Nat.nth Nat.Prime k) ≠ 0)).card : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a390549_R1_H1_R1.H2 := by
  intro rough abel sift n hn
  obtain ⟨d,hd,m,hm,count⟩ := sift n hn
  let f := fun b : ℕ => if Q n b < (Q n b).minFac ^ 5 then (1:ℝ) else 0
  refine ⟨d/4,by positivity,abel f (by intro k; unfold f; split <;> norm_num) d hd m hm ?_⟩
  intro X hX
  simp only [f,sum_boole]
  apply (count X hX).trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro b hb
  obtain ⟨hb,safe⟩ := mem_filter.mp hb
  obtain ⟨lo,hi⟩ := mem_Icc.mp hb
  exact mem_filter.mpr ⟨hb,rough n X b lo hi safe⟩

end OMA.R_oeis_a390549_R1_H1_R1_H2_R1
