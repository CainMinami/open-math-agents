import OMAReductions.R_oeis_a141822_R1
import Mathlib

/-!
# A reciprocal residue sieve for the bound five

A partial quotient of at least six forces a lattice point of small
coordinate product. Interchanging its coordinates corresponds to
inverting the numerator modulo n. Thus H1 only tests multipliers
up to the square root of n/6, using ordinary modular arithmetic.
This is a sufficient criterion. No converse for the constant six
is assumed.
-/

namespace OMA.R_oeis_a141822_R1_H2_R1
open OMA.S_oeis_a141822

/-- Find two residues with product one among the survivors of the
same sieve, which is independent of any Euclidean quotient. -/
def H1 : Prop :=
  ∀ n : ℕ, 3000 < n →
    let survives := fun x : ZMod n =>
      ∀ t : ℕ, 0 < t → 6*t*t ≤ n →
        n < 6*t*min ((t : ZMod n)*x).val (-((t : ZMod n)*x)).val
    ∃ x y : ZMod n, x*y = 1 ∧ survives x ∧ survives y

/-- A large quotient creates a signed modular relation with small
coordinate product, even without coprimality. -/
def H2 : Prop :=
  ∀ n k : ℕ, k < n → 5 < cfMax k n →
    ∃ t s : ℕ, 0 < t ∧ 0 < s ∧ 6*t*s ≤ n ∧
      ((t : ZMod n)*k = s ∨ (t : ZMod n)*k = -s)

/-- Transpose the relation when its first coordinate is large. -/
def H3 : Prop :=
  ∀ (n : ℕ) (x y : ZMod n), x*y = 1 →
    (∃ t s : ℕ, 0 < t ∧ 0 < s ∧ 6*t*s ≤ n ∧
      ((t : ZMod n)*x = s ∨ (t : ZMod n)*x = -s)) →
    ∃ (z : ZMod n) (t : ℕ), (z = x ∨ z = y) ∧ 0 < t ∧ 6*t*t ≤ n ∧
      6*t*min ((t : ZMod n)*z).val (-((t : ZMod n)*z)).val ≤ n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a141822_R1.H2 := by
  intro sieve strip transpose n hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨x,y,xy,hx,hy⟩ := sieve n hn
  have cp : Nat.Coprime x.val n :=
    ZMod.val_coe_unit_coprime (⟨x,y,xy,by rw [mul_comm,xy]⟩ : (ZMod n)ˣ)
  have pos : 0 < x.val := by
    by_contra! h
    rw [show x.val = 0 by omega,Nat.coprime_zero_left] at cp
    omega
  refine ⟨x.val,pos,x.val_lt,cp,?_⟩
  by_contra! bad
  have point := strip n x.val x.val_lt bad
  simp only [ZMod.natCast_zmod_val] at point
  obtain ⟨z,t,hz,ht,small,h⟩ := transpose n x y xy point
  rcases hz with rfl | rfl
  · exact (hx t ht small).not_ge h
  · exact (hy t ht small).not_ge h

end OMA.R_oeis_a141822_R1_H2_R1
