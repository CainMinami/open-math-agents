import OMAReductions.R_oeis_a251239_c2_R1
import Mathlib

/-!
# A sufficient condition from pairwise coprime earlier terms

The first multiple of p has form r*p with prime r. Any smaller
competitor x below p shares the factor r. Consider earlier choices
of size at least p whose entry two places back is divisible by r.
If x could not be chosen there, x had a common factor with the
intervening term. We can discard a factor t of that term whenever
t divides the term just after the first multiple, which is coprime
to x by hypothesis.

For pairwise coprime remaining factors b, these obstructions force
x to be at least r times the product of their least prime factors.
H3 asks for a list with large enough product, independently of x.
-/

namespace OMA.R_oeis_a251239_c2_R1_H4_R1

open OMA.S_oeis_a251239_c2

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p → ∃ r : ℕ, r.Prime ∧ Y (first p) = r*p

def H2 : Prop :=
  ∀ (L : List ℕ) (r x : ℕ), 0 < x → r ∣ x → L.Pairwise Nat.Coprime →
    (∀ b ∈ L, r.Coprime b ∧ ¬ x.Coprime b) →
    r * (L.map Nat.minFac).prod ≤ x

def H3 : Prop :=
  ∀ p r : ℕ, p.Prime → 7 < p → r.Prime → Y (first p) = r*p →
    ∃ L : List ℕ, L.Pairwise Nat.Coprime ∧ p ≤ r * (L.map Nat.minFac).prod ∧
      ∀ b ∈ L, r.Coprime b ∧
        ∃ j t : ℕ, 4 ≤ j ∧ j ≤ first p ∧ p ≤ Y j ∧ r ∣ Y (j-2) ∧
          Y (j-1) = b*t ∧ t ∣ Y (first p+1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a251239_c2_R1.H4 := by
  intro shape prod hist p hp lp x lx xp cx nx
  obtain ⟨r,hr,e⟩ := shape p hp lp
  rw [e,Nat.coprime_mul_iff_right] at nx
  have cp := hp.coprime_iff_not_dvd.mpr
    (show ¬ p ∣ x from fun d => Nat.not_le_of_gt xp (Nat.le_of_dvd (by omega) d))
  have dr : r ∣ x := by
    by_contra miss
    exact nx ⟨(hr.coprime_iff_not_dvd.mpr miss).symm,cp.symm⟩
  obtain ⟨L,pair,bound,step⟩ := hist p r hp lp hr e
  by_contra fail
  apply (Nat.not_le_of_gt xp)
  refine bound.trans (prod L r x (by omega) dr pair ?_)
  intro b mem
  obtain ⟨cop,j,t,l,u,big,d,f,g⟩ := step b mem
  refine ⟨cop,fun hc => fail ⟨j,l,u,xp.le.trans big,?_,?_⟩⟩
  · rw [f]
    exact hc.mul_right (cx.of_dvd_right g)
  · intro h
    exact hr.coprime_iff_not_dvd.mp (h.of_dvd_left dr) d

end OMA.R_oeis_a251239_c2_R1_H4_R1

