import OMAReductions.R_oeis_a055078_R1_H2_R1_H2_R1
import Mathlib

/-! A signed Hadamard transform produces four squares of units modulo six.
Count representations by convolving the two-square counts. The two
quantitative hypotheses allow a squared logarithmic loss when replacing
each pair by prime bases or ones. These are pointwise estimates for the
specified range, stronger than mere existence.

Related asymptotic result: B. Green and S. Peluse, Sums of four squares
of primes, https://arxiv.org/abs/2612.18845. No explicit cutoff or
quantitative comparison is taken from that paper. -/

namespace OMA.R_oeis_a055078_R1_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop := ∀ n : ℕ, ∃ x y z w : ℕ, x^2%6 = 1 ∧ y^2%6 = 1 ∧
    z^2%6 = 1 ∧ w^2%6 = 1 ∧ x^2+y^2+z^2+w^2 = 24*n+4

def H2 : Prop := ∀ (N : ℕ) (A B : Finset (ℕ × ℕ)),
    let F (S : Finset (ℕ × ℕ)) (t : ℕ) := #(S.filter fun u => u.1^2+u.2^2 = t)
    0 < ∑ t ∈ range (N+1), F A t * F B (N-t) ↔
    ∃ a ∈ A, ∃ b ∈ B, a.1^2+a.2^2+b.1^2+b.2^2 = N

def H3 : Prop := ∀ n : ℕ, 4043944 < n → n%5 ≠ 3 →
    let N := 24*n+4
    let V := range (N+1)
    let U := V.filter fun x => x^2%6 = 1
    let P := V.filter fun x => x = 1 ∨ x.Prime
    let F (S : Finset (ℕ × ℕ)) (t : ℕ) := #(S.filter fun u => u.1^2+u.2^2 = t)
    let C (A B : Finset ℕ) := ∑ t ∈ range (N+1), F (A ×ˢ A) t * F (B ×ˢ B) (N-t)
    C U U ≤ (Nat.log 2 N + 1)^2 * C P U

def H4 : Prop := ∀ n : ℕ, 4043944 < n → n%5 ≠ 3 →
    let N := 24*n+4
    let V := range (N+1)
    let U := V.filter fun x => x^2%6 = 1
    let P := V.filter fun x => x = 1 ∨ x.Prime
    let F (S : Finset (ℕ × ℕ)) (t : ℕ) := #(S.filter fun u => u.1^2+u.2^2 = t)
    let C (A B : Finset ℕ) := ∑ t ∈ range (N+1), F (A ×ˢ A) t * F (B ×ˢ B) (N-t)
    C P U ≤ (Nat.log 2 N + 1)^2 * C P P

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a055078_R1_H2_R1_H2_R1.H1 := by
  intro units conv first second n hn h5
  let N := 24*n+4
  let V := range (N+1)
  let U := V.filter fun x => x^2%6 = 1
  let P := V.filter fun x => x = 1 ∨ x.Prime
  let F (S : Finset (ℕ × ℕ)) (t : ℕ) := #(S.filter fun u => u.1^2+u.2^2 = t)
  let C (A B : Finset ℕ) := ∑ t ∈ range (N+1), F (A ×ˢ A) t * F (B ×ˢ B) (N-t)
  let L := (Nat.log 2 N + 1)^2
  obtain ⟨x,y,z,w,hx,hy,hz,hw,eq⟩ := units n
  have pos : 0 < C U U := by
    apply (conv N (U ×ˢ U) (U ×ˢ U)).mpr
    change x^2+y^2+z^2+w^2 = N at eq
    have mem (a : ℕ) (h : a^2 ≤ N) (hu : a^2%6 = 1) : a ∈ U :=
      mem_filter.mpr ⟨mem_range.mpr (by nlinarith),hu⟩
    exact ⟨(x,y),mem_product.mpr ⟨mem x (by omega) hx,mem y (by omega) hy⟩,
      (z,w),mem_product.mpr ⟨mem z (by omega) hz,mem w (by omega) hw⟩,eq⟩
  have h1 : C U U ≤ L * C P U := first n hn h5
  have h2 : C P U ≤ L * C P P := second n hn h5
  have hp : 0 < C P P :=
    Nat.pos_of_mul_pos_left ((Nat.pos_of_mul_pos_left (pos.trans_le h1)).trans_le h2)
  obtain ⟨a,ha,b,hb,he⟩ := (conv N (P ×ˢ P) (P ×ˢ P)).mp hp
  obtain ⟨hA,hB⟩ := mem_product.mp ha
  obtain ⟨hC,hD⟩ := mem_product.mp hb
  exact ⟨a.1,a.2,b.1,b.2,(mem_filter.mp hA).2,(mem_filter.mp hB).2,
    (mem_filter.mp hC).2,(mem_filter.mp hD).2,he⟩

end OMA.R_oeis_a055078_R1_H2_R1_H2_R1_H1_R1
