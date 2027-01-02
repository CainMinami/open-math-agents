import OMAReductions.R_oeis_a059455_R1
import Mathlib

/-!
Work cumulatively with q = 30k-1. Pairing the two possible prime
positions per block of six gives a local product at least 1/(2z²+1).
A fixed positive fraction of that density through z⁵ would produce
order z³ hits. If every sufficiently large dyadic block failed the
required bound, the cumulative count could only grow as z^(5/2).
-/

namespace OMA.R_oeis_a059455_R1_H1_R1
open Finset

/-- Telescoping lower bound for the product of the local fractions. -/
def H1 : Prop :=
  ∀ m : ℕ, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 5 < p ∧ p ≤ 6*m+5) →
    (∏ p ∈ P, p) ≤ (2*m+1) * ∏ p ∈ P, (p-3)

/-- The progression removes 2, 3 and 5 automatically. The common cutoff
is sufficient on every interval starting at or below 30z⁵. -/
def H2 : Prop :=
  ∀ z : ℕ, 0 < z →
    let P := (Ioc 5 (6*z^2+5)).filter Nat.Prime
    let T := (Icc 1 (z^5)).filter fun k =>
      ∀ p ∈ P, ¬ p ∣ (30*k-1)*(60*k-1)*(120*k-1)
    ∃ S : Finset ℕ, S ⊆ range (30*z^5) ∧ T.card ≤ S.card ∧
      ∀ N ≤ 30*z^5, (S ∩ Ico N (2*N)).card ≤
        ((Ico N (2*N)).filter fun q => N^2 < q.minFac^5 ∧
          N^2 < (2*q+1).minFac^5 ∧ N^2 < (4*q+3).minFac^5).card

/-- Quantitative passage from sparse dyadic blocks to a sparse prefix. -/
def H3 : Prop :=
  ∀ B X : ℕ, ∀ S : Finset ℕ, S ⊆ range X →
    (∀ N ≤ X, B < N → (S ∩ Ico N (2*N)).card^2 < N) →
      ∃ u : ℕ, u^2 ≤ 64*X ∧ S.card ≤ 2*B+2+u

/-- A cumulative lower sieve estimate with an arbitrary fixed loss. -/
def H4 : Prop :=
  ∃ C : ℕ, ∀ b : ℕ, ∃ z : ℕ, b < z ∧
    let P := (Ioc 5 (6*z^2+5)).filter Nat.Prime
    let T := (Icc 1 (z^5)).filter fun k =>
      ∀ p ∈ P, ¬ p ∣ (30*k-1)*(60*k-1)*(120*k-1)
    z^5 * (∏ p ∈ P, (p-3)) ≤ C * (∏ p ∈ P, p) * T.card

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a059455_R1.H1 := by
  rintro density lift sparse ⟨C,sieve⟩ B
  obtain ⟨z,hz,hlower⟩ := sieve (max ((2*B+2)^2) (34578*C^2))
  have hz0 : 0 < z := by omega
  let P := (Ioc 5 (6*z^2+5)).filter Nat.Prime
  let T := (Icc 1 (z^5)).filter fun k =>
    ∀ p ∈ P, ¬ p ∣ (30*k-1)*(60*k-1)*(120*k-1)
  let V := ∏ p ∈ P, (p-3)
  let D := ∏ p ∈ P, p
  change z^5 * V ≤ C * D * T.card at hlower
  have hv : 0 < V := prod_pos fun p h => by
    have := (mem_Ioc.mp (mem_filter.mp h).1).1
    omega
  have hD : D ≤ (2*z^2+1) * V := density (z^2) P (fun p hp =>
    ⟨(mem_filter.mp hp).2,mem_Ioc.mp (mem_filter.mp hp).1⟩)
  have h1 : 1 ≤ z^2 := Nat.one_le_pow _ _ hz0
  have hT : z^3 ≤ 3*C*T.card := by
    apply le_of_mul_le_mul_right _ (Nat.mul_pos (pow_pos hz0 2) hv)
    calc
      _ = z^5*V := by ring
      _ ≤ C*D*T.card := hlower
      _ ≤ C*((3*z^2)*V)*T.card := by
        have he : 2*z^2+1 ≤ 3*z^2 := by omega
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hD.trans (Nat.mul_le_mul_right _ he)))
      _ = _ := by ring
  obtain ⟨S,hsub,hsize,hmap⟩ := lift z hz0
  by_contra! hfail
  have hbad (N) (hN : N ≤ 30*z^5) (hb : B < N) : (S ∩ Ico N (2*N)).card^2 < N :=
    (Nat.pow_le_pow_left (hmap N hN) 2).trans_lt (hfail N hb)
  obtain ⟨u,hu,hs⟩ := sparse B _ S hsub hbad
  have hb : (2*B+2)^2 ≤ z^5 :=
    (show (2*B+2)^2 ≤ z by omega).trans (Nat.le_self_pow (by decide) z)
  have ha : T.card^2 ≤ 3842*z^5 := by
    refine (Nat.pow_le_pow_left (hsize.trans hs) 2).trans ?_
    nlinarith [sq_nonneg ((2*(B:ℤ)+2)-u)]
  have hfinal : z^5*z ≤ z^5*(34578*C^2) := by
    calc
      _ = (z^3)^2 := by ring
      _ ≤ (3*C*T.card)^2 := Nat.pow_le_pow_left hT 2
      _ = (3*C)^2*T.card^2 := by ring
      _ ≤ (3*C)^2*(3842*z^5) := Nat.mul_le_mul_left _ ha
      _ = _ := by ring
  have := le_of_mul_le_mul_left hfinal (pow_pos hz0 5)
  omega

end OMA.R_oeis_a059455_R1_H1_R1