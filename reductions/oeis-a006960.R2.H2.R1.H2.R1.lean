import OMAReductions.R_oeis_a006960_R2_H2_R1
import Mathlib

/-!
# A necessary quotient condition for overflow palindromes

If a reverse-and-add output has every reflected digit sum in {0,11},
the producing step had the same length. The two carries coming from
opposite sides give an offset for a division by 11. Every digit of
the quotient is then in {0,5,6}.
-/
namespace OMA.R_oeis_a006960_R2_H2_R1_H2_R1
open OMA.S_oeis_a006960

def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    let m := revAdd n
    let L := (Nat.digits 10 m).length
    let y := fun i : ℕ => m / 10^i % 10
    (∀ i < L, y i + y (L-1-i) = 0 ∨ y i + y (L-1-i) = 11) →
    ∃ c s : ℕ → ℕ, c 0 = 0 ∧ c L = 0 ∧ (∀ i, c i ≤ 1) ∧
      (∀ i < L, s i = s (L-1-i)) ∧ (∀ i < L, s i ≤ 18) ∧
      ∀ i < L, y i + 10*c (i+1) = s i + c i

def H2 : Prop :=
  ∀ m L : ℕ, m < 10^L →
    let y := fun i : ℕ => m / 10^i % 10
    ∀ c s : ℕ → ℕ, c 0 = 0 → c L = 0 → (∀ i, c i ≤ 1) →
      (∀ i < L, s i = s (L-1-i)) → (∀ i < L, s i ≤ 18) →
      (∀ i < L, y i + 10*c (i+1) = s i + c i) →
      (∀ i < L, y i + y (L-1-i) = 0 ∨ y i + y (L-1-i) = 11) →
      ∃ v : ℕ, m = 11*v ∧ ∀ j : ℕ, v / 10^j % 10 ∈ ({0,5,6} : Finset ℕ)

def H3 : Prop :=
  ∀ k v : ℕ, 300 ≤ k → revAdd^[k] 196 = 11*v →
    ∃ j : ℕ, v / 10^j % 10 ∉ ({0,5,6} : Finset ℕ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a006960_R2_H2_R1.H2 := by
  intro columns quotient excluded k hk
  cases k with
  | zero => omega
  | succ k =>
    have pos (a : ℕ) : 0 < revAdd^[a] 196 := by
      induction a with
      | zero => decide
      | succ a ih =>
        rw [Function.iterate_succ_apply',revAdd]
        omega
    rw [Function.iterate_succ_apply']
    intro m L _
    by_contra! bad
    have h (i : ℕ) (hi : i < L) :
        m / 10^i % 10 + m / 10^(L-1-i) % 10 = 0 ∨
        m / 10^i % 10 + m / 10^(L-1-i) % 10 = 11 := by
      by_cases hz : m / 10^i % 10 + m / 10^(L-1-i) % 10 = 0
      · exact Or.inl hz
      · exact Or.inr (Classical.byContradiction fun ne => bad i hi ⟨hz,ne⟩)
    obtain ⟨c,s,c0,cL,bnd,sy,sl,eq⟩ := columns _ (pos k) h
    obtain ⟨v,e,ds⟩ := quotient m L (Nat.lt_base_pow_length_digits (by decide))
      c s c0 cL bnd sy sl eq h
    obtain ⟨j,hj⟩ := excluded (k+1) v hk (by rw [Function.iterate_succ_apply']; exact e)
    exact hj (ds j)

end OMA.R_oeis_a006960_R2_H2_R1_H2_R1
