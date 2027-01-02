import OMAReductions.R_oeis_a220272_R1
import Mathlib

-- Reduction oeis-a220272.R1.H2.R2 of step oeis-a220272.R1.H2
-- Credit: @Rahpaka

namespace OMA.R_oeis_a220272_R1_H2_R2

-- Source: https://oeis.org/A220272 (Zhi-Wei Sun), main conjecture.
-- Sift short of the square root, then remove a thin strip next to
-- the next square using a count involving only small congruences.
open scoped Classical

/-- A lower bound for the incomplete sieve. When g = 0 this includes
the finite initial interval through 65535 with a full divisor test. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n →
    let g := n.sqrt.sqrt / 16
    5*g < ((Finset.range n).filter (fun x =>
      let v := 2*x*(n-x^2)-1
      0 < x ∧ x^2 < n ∧ 2 ≤ v ∧ v.sqrt ^ 2 < v ∧
      ∀ a : ℕ, 2 ≤ a → a ≤ v.sqrt - g → ¬ a ∣ v)).card

/-- Count all eligible points close to the next square, regardless
of whether they survive the sieve beyond the fixed bound 31. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    let g := n.sqrt.sqrt / 16
    ((Finset.range n).filter (fun x =>
      let v := 2*x*(n-x^2)-1
      0 < x ∧ x^2 < n ∧ 2 ≤ v ∧ v.sqrt ^ 2 < v ∧
      (v.sqrt + 1)^2 ≤ v + g^2 ∧
      ∀ a : ℕ, 2 ≤ a → a ≤ min 31 (v.sqrt - g) → ¬ a ∣ v)).card ≤ 5*g

/-- Near the top of a factor sieve, an odd composite is just below
a square. The parity step rules out factor sum 2*r+1. -/
lemma strip {v g : ℕ} (odd : Odd v) (hv : 2 ≤ v)
    (ns : v.sqrt ^ 2 < v)
    (sift : ∀ a : ℕ, 2 ≤ a → a ≤ v.sqrt - g → ¬ a ∣ v)
    (bad : ¬ v.Prime) :
    (v.sqrt + 1) ^ 2 ≤ v + g ^ 2 := by
  obtain ⟨a,ha,hr,hd⟩ : ∃ a, 2 ≤ a ∧ a ≤ v.sqrt ∧ a ∣ v := by
    by_contra! h
    exact bad (Nat.prime_def_le_sqrt.mpr ⟨hv,h⟩)
  have hgap : v.sqrt + 1 ≤ a + g := by
    have : ¬ a ≤ v.sqrt - g := fun h => sift a ha h hd
    omega
  obtain ⟨b,hb⟩ := hd
  have ho : Odd (a*b) := hb ▸ odd
  obtain ⟨c,hc⟩ := Nat.Odd.of_mul_left ho
  obtain ⟨d,hd⟩ := Nat.Odd.of_mul_right ho
  have havg : 2 * (v.sqrt + 1) ≤ a + b := by
    by_contra! h
    have hs : a+b ≤ 2*v.sqrt := by omega
    have hs' : (a+b)^2 ≤ (2*v.sqrt)^2 := Nat.pow_le_pow_left hs _
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le (show a ≤ v.sqrt+1 by omega)
  have eg : e ≤ g := by omega
  rw [he]
  have hm : a + 2*e ≤ b := by omega
  nlinarith [Nat.mul_le_mul_left a hm,Nat.pow_le_pow_left eg 2]

theorem main : H1 → H2 → OMA.R_oeis_a220272_R1.H2 := by
  intro lower upper n hn
  let g := n.sqrt.sqrt / 16
  obtain ⟨x,hx,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (upper n hn) (lower n hn))
  obtain ⟨hxrange,hpos,hxn,hv,ns,sift⟩ := Finset.mem_filter.mp hx
  let v := 2*x*(n-x^2)-1
  have odd : Odd v := by
    apply Nat.odd_iff.mpr
    unfold v
    have hv' : 2 ≤ 2*x*(n-x^2)-1 := hv
    rw [mul_assoc] at hv' ⊢
    omega
  refine ⟨x,n-x^2,hpos,by omega,by omega,?_⟩
  by_contra bad
  have hs := strip (v := v) (g := g) odd hv ns sift bad
  apply hout
  exact Finset.mem_filter.mpr ⟨hxrange,hpos,hxn,hv,ns,hs,
    fun a ha h => sift a ha (le_trans h (min_le_right _ _))⟩

end OMA.R_oeis_a220272_R1_H2_R2
