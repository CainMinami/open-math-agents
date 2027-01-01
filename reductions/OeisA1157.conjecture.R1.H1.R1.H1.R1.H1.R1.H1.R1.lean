import OMAReductions.R_OeisA1157_conjecture_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# A001157. Restrictions on a collision in the square divisor problem

Cancel all unchanged factors. Two independent tests remain.
The sum of the weights 1/(p²-1) over odd primes is strictly below 1/4
on every finite set. This forces an odd prime of bounded size to absorb
the loss from changing the exponent at two. Valuations at two and three
then constrain the exponents on the entire remaining support.
-/

namespace OMA.R_OeisA1157_conjecture_R1_H1_R1_H1_R1_H1_R1_H1_R1
open Finset

def H1 : Prop :=
  ∀ (s : Finset ℕ), 2 ∈ s → (∀ p ∈ s, p.Prime) → ∀ u v : ℕ → ℕ,
    (∀ p ∈ s, 2 ≤ u p) → (∀ p ∈ s, 2 ≤ v p) →
    (∀ p ∈ s, u p ≠ v p) → v 2 < u 2 →
    (3 ≤ v 2 ∧ ∃ p ∈ s.erase 2, u p < v p ∧
      3*p^(2*u p) < 2^(2*v 2)*(p^2-1) ∧ (v 2 = 3 → p = 3 ∧ u p = 2)) →
    ((2*u 2 + (∑ p ∈ s.erase 2, padicValNat 2 (v p)) =
     2*v 2 + (∑ p ∈ s.erase 2, padicValNat 2 (u p))) ∧
    (3 ∈ s → 2*u 3 + (∑ p ∈ s.erase 3, padicValNat 3 (v p)) =
      2*v 3 + (∑ p ∈ s.erase 3, padicValNat 3 (u p)))) →
    (∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (2*u p))) ≠
      (∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (2*v p)))

def H2 : Prop :=
  ∀ (s : Finset ℕ), 2 ∈ s → (∀ p ∈ s, p.Prime) → ∀ u v : ℕ → ℕ,
    (∀ p ∈ s, 2 ≤ u p) → (∀ p ∈ s, 2 ≤ v p) →
    (∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (2*u p))) =
      (∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (2*v p))) → v 2 < u 2 →
    3 ≤ v 2 ∧ ∃ p ∈ s.erase 2, u p < v p ∧
      3*p^(2*u p) < 2^(2*v 2)*(p^2-1) ∧ (v 2 = 3 → p = 3 ∧ u p = 2)

def H3 : Prop :=
  ∀ (s : Finset ℕ), 2 ∈ s → (∀ p ∈ s, p.Prime) → ∀ u v : ℕ → ℕ,
    (∀ p ∈ s, 2 ≤ u p) → (∀ p ∈ s, 2 ≤ v p) →
    (∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (2*u p))) =
      (∏ p ∈ s, (1 - 1 / (p : ℚ) ^ (2*v p))) →
    (2*u 2 + (∑ p ∈ s.erase 2, padicValNat 2 (v p)) =
     2*v 2 + (∑ p ∈ s.erase 2, padicValNat 2 (u p))) ∧
    (3 ∈ s → 2*u 3 + (∑ p ∈ s.erase 3, padicValNat 3 (v p)) =
      2*v 3 + (∑ p ∈ s.erase 3, padicValNat 3 (u p)))

theorem main : H1 → H2 → H3 → OMA.R_OeisA1157_conjecture_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 s mem hs u v hu hv e p _ ep
  subst p
  by_contra! lt
  let t := s.filter fun p => u p ≠ v p
  let f := fun (w : ℕ → ℕ) (q : ℕ) => 1 - 1 / (q:ℚ)^(2*w q)
  have sub : t ⊆ s := filter_subset _ _
  have mt : 2 ∈ t := mem_filter.mpr ⟨mem,lt.ne'⟩
  have nt (q) (hq : q ∈ t) : u q ≠ v q := (mem_filter.mp hq).2
  have same : (∏ q ∈ s \ t, f v q) = ∏ q ∈ s \ t, f u q := by
    apply prod_congr rfl
    intro q hq
    obtain ⟨m,n⟩ := mem_sdiff.mp hq
    have eq : u q = v q := Classical.byContradiction fun ne => n (mem_filter.mpr ⟨m,ne⟩)
    simp [f,eq]
  have nz : 0 < ∏ q ∈ s \ t, f u q := by
    apply prod_pos
    intro q hq
    have m := (mem_sdiff.mp hq).1
    have hg : (1:ℚ) < q := by exact_mod_cast (hs q m).one_lt
    have h := hu q m
    have hp := one_lt_pow₀ hg (by omega : 2*u q ≠ 0)
    exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (q:ℚ)^(2*u q))).mpr (by simpa using hp))
  change (∏ q ∈ s, f u q) = ∏ q ∈ s, f v q at e
  rw [← prod_sdiff sub,← prod_sdiff sub,same] at e
  have et := mul_left_cancel₀ nz.ne' e
  have ht (q) (hq : q ∈ t) := hs q (sub hq)
  have ut (q) (hq : q ∈ t) := hu q (sub hq)
  have vt (q) (hq : q ∈ t) := hv q (sub hq)
  exact h1 t mt ht u v ut vt nt lt (h2 t mt ht u v ut vt et lt) (h3 t mt ht u v ut vt et) et

end OMA.R_OeisA1157_conjecture_R1_H1_R1_H1_R1_H1_R1_H1_R1
