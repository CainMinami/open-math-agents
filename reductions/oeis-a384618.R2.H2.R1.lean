import OMAReductions.R_oeis_a384618_R2
import Mathlib

/-!
# A384618 via factorial moments in short intervals

Place the center at a prime, then count all other primes in an interval
about that center. The moments count subsets of any fixed size with no
consecutiveness constraint. In particular, H1 only concerns ordinary
prime tuples averaged over their offsets.

Alternating binomial sums bound the indicator of an empty interval
from both sides. We take the limit at each fixed truncation first.
This recovers the radial profile used by the parent reduction without
any exchange of limits or uniform error bound in the tuple size.
-/

namespace OMA.R_oeis_a384618_R2_H2_R1
open OMA.S_oeis_a384618 Finset Filter
open scoped Topology

/-- Averaged tuple counts, at arbitrarily fine mesh sizes u. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (u : ℝ) (w : ℕ → ℕ), 0 < u ∧ u < δ ∧ (∀ x, 0 < w x) ∧
    ∀ i j k : ℕ,
      let C := fun x p : ℕ =>
        (((Icc (p-i*w x) (p+j*w x)).filter Nat.Prime).erase p).card
      Tendsto (fun x => (∑ p ∈ (Nat.primesLE x).filter (fun p => 3 ≤ p),
          ((C x p).choose k : ℝ)) / Nat.primeCounting x)
        atTop (𝓝 ((((i+j : ℕ) : ℝ)*u)^k / k.factorial))

/-- The zero-count probability follows from binomial moments. -/
def H2 : Prop :=
  ∀ (S : ℕ → Finset ℕ) (a : ℕ → ℕ → ℕ) (b : ℕ → ℕ) (u : ℝ),
    (∀ k : ℕ, Tendsto (fun x => (∑ p ∈ S x, ((a x p).choose k : ℝ)) / b x)
      atTop (𝓝 (u^k / k.factorial))) →
    Tendsto (fun x => (∑ p ∈ S x, if a x p = 0 then (1:ℝ) else 0) / b x)
      atTop (𝓝 (Real.exp (-u)))

/-- Empty intervals detect the two adjacent gaps exactly. -/
def H3 : Prop :=
  ∀ p L R : ℕ, 3 ≤ p →
    ((((Icc (p-L) (p+R)).filter Nat.Prime).erase p).card = 0 ↔
      L < gapBefore p ∧ R < gapAfter p)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a384618_R2.H2 := by
  intro tuples zeroCount gaps
  apply OMA.R_oeis_a384618_R2.radial_suffices
  intro ε he
  obtain ⟨u,w,hu,small,hw,h⟩ := tuples (ε/2) (by linarith)
  let g := fun n : ℕ => Real.exp (-((n:ℝ)*u))
  have grow : Tendsto (fun N : ℕ => (↑(3*N : ℕ) : ℝ)*u) atTop atTop := by
    have hn : Tendsto (fun N : ℕ => 3*N) atTop atTop := by
      apply tendsto_atTop_mono (f := fun N : ℕ => N) _ tendsto_id
      intro N
      omega
    exact (tendsto_natCast_atTop_atTop.comp hn).atTop_mul_const hu
  have decay : Tendsto (fun N => g (3*N)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp grow
  obtain ⟨N,hN⟩ := (decay.eventually (gt_mem_nhds (show 0 < ε/2 by linarith))).exists
  refine ⟨N,w,g,hw,?_,?_⟩
  · change g (3*N) < ε/2 at hN
    rw [show g 0 = 1 by simp [g],show g 1 = Real.exp (-u) by simp [g]]
    linarith [Real.add_one_le_exp (-u)]
  · intro i j _
    let S := fun x => (Nat.primesLE x).filter (fun p => 3 ≤ p)
    let C := fun x p : ℕ =>
      (((Icc (p-i*w x) (p+j*w x)).filter Nat.Prime).erase p).card
    have limit := zeroCount S C Nat.primeCounting (((i+j : ℕ) : ℝ)*u) (h i j)
    apply limit.congr'
    filter_upwards with x
    change (∑ p ∈ S x, if C x p = 0 then (1:ℝ) else 0) / Nat.primeCounting x =
      ((∑ p ∈ S x, if i*w x < gapBefore p ∧ j*w x < gapAfter p then (1:ℤ) else 0) : ℤ) /
        (Nat.primeCounting x : ℝ)
    push_cast
    congr 1
    apply sum_congr rfl
    intro p hp
    have iffC : C x p = 0 ↔ i*w x < gapBefore p ∧ j*w x < gapAfter p :=
      gaps p _ _ (mem_filter.mp hp).2
    simp only [iffC]

end OMA.R_oeis_a384618_R2_H2_R1
