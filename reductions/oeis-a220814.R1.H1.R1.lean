import OMAReductions.R_oeis_a220814_R1
import Mathlib

/-!
Loosen the cutoff from 4/9 to 3/8 and subtract only the semiprimes
in the intervening band. A shared odd exponent divisor already forces
a small factor, so the upper estimate may ignore all these exponent pairs.
-/

namespace OMA.R_oeis_a220814_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop := ∀ a b : ℕ, 0 < a → 0 < b →
  (let m := 2^a * 3^b + 1; m^3 < Nat.minFac m ^ 8) →
  ∀ d : ℕ, Odd d → d ∣ a → d ∣ b → d = 1

def H2 : Prop := ∀ m : ℕ, 1 < m → m^3 < m.minFac^8 → m.minFac^9 ≤ m^4 →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * q = m ∧ q^3 < p^5 ∧ p^5 ≤ q^4

def H3 : Prop := ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
  5*N < 4 * (((range N) ×ˢ (range N)).filter (fun ij =>
    let m := 2^(N+ij.1) * 3^(N+ij.2) + 1
    m^3 < Nat.minFac m ^ 8)).card

def H4 : Prop := ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
  4 * (((range N) ×ˢ (range N)).filter (fun ij =>
    (∀ d : ℕ, Odd d → d ∣ N+ij.1 → d ∣ N+ij.2 → d = 1) ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p*q = 2^(N+ij.1) * 3^(N+ij.2) + 1 ∧
      q^3 < p^5 ∧ p^5 ≤ q^4)).card ≤ 3*N

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a220814_R1.H1 := by
  intro hodd hband hl hu B
  obtain ⟨L,hL⟩ := hu
  obtain ⟨N,hN,hn⟩ := hl (B+L+1)
  refine ⟨N, by omega, ?_⟩
  have hb := hL N (by omega)
  let S := (range N) ×ˢ (range N)
  let M := fun ij : ℕ × ℕ => 2^(N+ij.1) * 3^(N+ij.2) + 1
  let U := S.filter fun ij => (M ij)^3 < (M ij).minFac ^ 8
  let V := S.filter fun ij => (M ij)^4 < (M ij).minFac ^ 9
  let W := S.filter fun ij =>
    (∀ d : ℕ, Odd d → d ∣ N+ij.1 → d ∣ N+ij.2 → d = 1) ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p*q = M ij ∧ q^3 < p^5 ∧ p^5 ≤ q^4
  have hsub : U ⊆ V ∪ W := by
    intro ij hij
    obtain ⟨hs,hm⟩ := mem_filter.mp hij
    apply mem_union.mpr
    by_cases hv : (M ij)^4 < (M ij).minFac ^ 9
    · exact Or.inl (mem_filter.mpr ⟨hs,hv⟩)
    refine Or.inr (mem_filter.mpr ⟨hs,hodd _ _ (by omega) (by omega) hm, ?_⟩)
    exact hband _ (by dsimp [M]; exact Nat.lt_add_of_pos_left (by positivity)) hm (le_of_not_gt hv)
  have hc := (card_le_card hsub).trans (card_union_le V W)
  change 5*N < 4 * U.card at hn
  change 4 * W.card ≤ 3*N at hb
  change N < 2 * V.card
  omega

end OMA.R_oeis_a220814_R1_H1_R1
