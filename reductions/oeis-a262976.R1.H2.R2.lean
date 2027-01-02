import OMAReductions.R_oeis_a262976_R1
import Mathlib

-- Reduction oeis-a262976.R1.H2.R2 of step oeis-a262976.R1.H2
-- Credit: @Rahpaka

namespace OMA.R_oeis_a262976_R1_H2_R2

-- Source: https://oeis.org/A262976, Zhi-Wei Sun, conjecture (i).
-- Primes have index 0,1,... .  For a positive residual m, the roots
-- at indices m-1 and m delimit the available values of z.
-- Both bounds have the same scale L sqrt(L), L = floor(log₂ n).

/-- Lower estimate on the sum of continuous square-root increments. -/
def H1 : Prop :=
  ∀ n : ℕ, 3000 < n →
    let R := fun k : ℕ => Real.sqrt (↑(Nat.nth Nat.Prime k - 1) : ℝ)
    let L := (n.log2 : ℝ)
    let S := ((Finset.range n) ×ˢ (Finset.range n)).filter
      (fun t => 2^t.1 + t.2^2 < n)
    (3/5 : ℝ) * L * Real.sqrt L <
      ∑ t ∈ S, let k := n - (2^t.1 + t.2^2) - 1
               R (k+1) - R k

/-- One-sided upper estimate on the total fractional-part error. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n →
    let R := fun k : ℕ => Real.sqrt (↑(Nat.nth Nat.Prime k - 1) : ℝ)
    let L := (n.log2 : ℝ)
    let S := ((Finset.range n) ×ˢ (Finset.range n)).filter
      (fun t => 2^t.1 + t.2^2 < n)
    (∑ t ∈ S, let k := n - (2^t.1 + t.2^2) - 1
              Int.fract (R (k+1)) - Int.fract (R k)) ≤
      (3/5 : ℝ) * L * Real.sqrt L

open OMA.S_oeis_a262976

/-- The set counted by a(n) is finite even when some prime counts
are attained at many squares. Bound z by the prime of index n+1. -/
lemma finite_representations (n : ℕ) :
    Set.Finite {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2} := by
  have fin := (Set.finite_Iic n).prod
    ((Set.finite_Iic n).prod (Set.finite_Iic (Nat.nth Nat.Prime (n+1))))
  apply fin.subset
  rintro ⟨x,y,z⟩ hp
  change P n x y z at hp
  obtain ⟨_,he⟩ := hp
  have hx : x < 2^x := Nat.lt_two_pow_self
  have hy : y ≤ y^2 := by nlinarith
  have hz : z ≤ Nat.nth Nat.Prime (n+1) := by
    by_contra! h
    have hzz : z ≤ z^2 := by nlinarith
    have hle : Nat.nth Nat.Prime (n+1) ≤ z^2+1 := by omega
    have hh := Nat.monotone_primeCounting' hle
    rw [Nat.primeCounting'_nth_eq] at hh
    change n+1 ≤ Nat.primeCounting (z^2) at hh
    omega
  exact ⟨show x ≤ n by omega,show y ≤ n by omega,hz⟩

/-- A square between consecutive primes of indices k and k+1 has
prime count exactly k+1. The lower endpoint is inclusive. -/
lemma interval_count {k t : ℕ}
    (lo : Nat.nth Nat.Prime k ≤ t)
    (hi : t < Nat.nth Nat.Prime (k+1)) :
    Nat.primeCounting t = k+1 := by
  have h : Nat.primeCounting (Nat.nth Nat.Prime k) = k+1 := by
    unfold Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_succ_eq_succ_count (Nat.prime_nth_prime k),
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  exact le_antisymm
    ((Nat.monotone_primeCounting' (show t+1 ≤ Nat.nth Nat.Prime (k+1) from hi)).trans_eq
        (Nat.primeCounting'_nth_eq _))
    (h.ge.trans (Nat.monotone_primeCounting lo))

/-- Crossing an integer after taking square roots gives a positive
square in the desired half-open interval. Subtracting one before
taking roots accounts for both endpoint conventions. -/
lemma jump (k : ℕ)
    (h : Int.fract (Real.sqrt (↑(Nat.nth Nat.Prime (k+1) - 1) : ℝ)) -
        Int.fract (Real.sqrt (↑(Nat.nth Nat.Prime k - 1) : ℝ)) <
        Real.sqrt (↑(Nat.nth Nat.Prime (k+1) - 1) : ℝ) -
        Real.sqrt (↑(Nat.nth Nat.Prime k - 1) : ℝ)) :
    ∃ z : ℕ, 0 < z ∧ Nat.primeCounting (z^2) = k+1 := by
  let u := Nat.nth Nat.Prime k - 1
  let v := Nat.nth Nat.Prime (k+1) - 1
  have hdiff : Real.sqrt (u : ℝ) - Int.fract (Real.sqrt (u : ℝ)) <
      Real.sqrt (v : ℝ) - Int.fract (Real.sqrt (v : ℝ)) := by
    unfold u v
    linarith
  rw [Int.self_sub_fract,Int.self_sub_fract,Real.floor_real_sqrt_eq_nat_sqrt,
    Real.floor_real_sqrt_eq_nat_sqrt] at hdiff
  have hnat : u.sqrt < v.sqrt := by exact_mod_cast hdiff
  refine ⟨u.sqrt.succ,Nat.succ_pos _,interval_count ?_ ?_⟩
  · have hsq := Nat.lt_succ_sqrt' u
    unfold u at *
    omega
  · have hsq := Nat.le_sqrt'.mp (show u.sqrt.succ ≤ v.sqrt from hnat)
    have := Nat.add_two_le_nth_prime (k+1)
    unfold v at hsq
    omega

theorem main : H1 → H2 → OMA.R_oeis_a262976_R1.H2 := by
  intro mass err n hn
  obtain ⟨⟨x,y⟩,hxy,hd⟩ :=
    Finset.exists_lt_of_sum_lt (lt_of_le_of_lt (err n hn) (mass n hn))
  have hlt : 2^x + y^2 < n := (Finset.mem_filter.mp hxy).2
  obtain ⟨z,hz,he⟩ := jump (n - (2^x + y^2) - 1) hd
  exact (Set.ncard_pos (finite_representations n)).2
    ⟨(x,y,z),show P n x y z from ⟨hz,by omega⟩⟩

end OMA.R_oeis_a262976_R1_H2_R2
