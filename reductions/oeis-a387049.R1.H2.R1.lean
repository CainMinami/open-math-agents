import OMAReductions.R_oeis_a387049_R1
import Mathlib

/-!
Separate the three contributions to the first moment. For each form, count
the smaller prime factor p together with a prime quotient. This counts a
prime square once. For the quadratic only primes congruent to one modulo
four occur in the resulting sum on sufficiently large blocks.
-/

namespace OMA.R_oeis_a387049_R1_H2_R1
open Finset

/-- The first moment separates into three counts of composites. -/
def H1 : Prop :=
  ∀ s : Finset ℕ, (∀ n ∈ s, 1 < n ∧ n^2 < n.minFac^5 ∧
      (3*n+2)^2 < (3*n+2).minFac^5 ∧
      (5*n^2+4*n+4)^2 < (5*n^2+4*n+4).minFac^5) →
    (∑ n ∈ s, ((n*(3*n+2)*(5*n^2+4*n+4)).primeFactorsList.length - 3)) =
      (s.filter fun n => n.minFac^2 ≤ n).card +
      (s.filter fun n => (3*n+2).minFac^2 ≤ 3*n+2).card +
      (s.filter fun n => (5*n^2+4*n+4).minFac^2 ≤ 5*n^2+4*n+4).card

/-- Count factorizations in increasing order, with any local restriction on the least prime. -/
def H2 : Prop :=
  ∀ (s : Finset ℕ) (f : ℕ → ℕ) (U : ℕ) (P : ℕ → Prop) [DecidablePred P],
    (∀ n ∈ s, 1 < f n ∧ f n ≤ U^2) →
    (∀ n ∈ s, (f n)^2 < (f n).minFac^5 → P (f n).minFac) →
    (s.filter fun n => (f n)^2 < (f n).minFac^5 ∧ (f n).minFac^2 ≤ f n).card =
      ∑ p ∈ (Icc 2 U).filter (fun p => p.Prime ∧ P p),
        (s.filter fun n => (f n)^2 < p^5 ∧ p^2 ≤ f n ∧ p ∣ f n ∧ (f n / p).Prime).card

/-- Only split primes can divide the quadratic at odd primes. -/
def H3 : Prop :=
  ∀ n p : ℕ, p.Prime → 2 < p → p ∣ 5*n^2+4*n+4 → p%4 = 1

/-- Upper bound for the two linear progressions and the split quadratic congruence,
with a prime complementary factor in each sum. -/
def H4 : Prop :=
  ∃ b : ℕ, ∀ m : ℕ, b < m →
    let J := Ico (2^m) (2^(m+1))
    let L := fun n : ℕ => 3*n+2
    let Q := fun n : ℕ => 5*n^2+4*n+4
    let A := J.filter fun n => (L n)^2 < (L n).minFac^5 ∧ (Q n)^2 < (Q n).minFac^5
    let B := J.filter fun n => n^2 < n.minFac^5 ∧ (Q n)^2 < (Q n).minFac^5
    let C := J.filter fun n => n^2 < n.minFac^5 ∧ (L n)^2 < (L n).minFac^5
    let U := 6*2^m
    let T := fun (s : Finset ℕ) (f : ℕ → ℕ) (p : ℕ) =>
      (s.filter fun n => (f n)^2 < p^5 ∧ p^2 ≤ f n ∧ p ∣ f n ∧ (f n / p).Prime).card
    (m+2)^3 * ((∑ p ∈ (Icc 2 U).filter Nat.Prime, (T A id p + T B L p)) +
      ∑ p ∈ (Icc 2 U).filter (fun p => p.Prime ∧ p%4 = 1), T C Q p) ≤ 30 * 2^m

set_option maxHeartbeats 650000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a387049_R1.H2 := by
  intro count part splitQ bound
  obtain ⟨b,hb⟩ := bound
  refine ⟨b+2, fun m hm => ?_⟩
  have est := hb m (by omega)
  dsimp only at est ⊢
  let J := Ico (2^m) (2^(m+1))
  let L := fun n : ℕ => 3*n+2
  let Q := fun n : ℕ => 5*n^2+4*n+4
  let A := J.filter fun n => (L n)^2 < (L n).minFac^5 ∧ (Q n)^2 < (Q n).minFac^5
  let B := J.filter fun n => n^2 < n.minFac^5 ∧ (Q n)^2 < (Q n).minFac^5
  let C := J.filter fun n => n^2 < n.minFac^5 ∧ (L n)^2 < (L n).minFac^5
  let U := 6*2^m
  let T := fun (s : Finset ℕ) (f : ℕ → ℕ) (p : ℕ) =>
    (s.filter fun n => (f n)^2 < p^5 ∧ p^2 ≤ f n ∧ p ∣ f n ∧ (f n / p).Prime).card
  let R := J.filter fun n => n^2 < n.minFac^5 ∧
    (L n)^2 < (L n).minFac^5 ∧ (Q n)^2 < (Q n).minFac^5
  have rangeJ (n : ℕ) (hn : n ∈ J) : 1 < n ∧ n < 2 * 2^m := by
    have h := mem_Ico.mp hn
    rw [pow_succ] at h
    have : m < 2^m := Nat.lt_two_pow_self
    omega
  have bounds (n : ℕ) (hn : n ∈ J) : n ≤ U^2 ∧ L n ≤ U^2 ∧ Q n ≤ U^2 := by
    obtain ⟨hn1,hn2⟩ := rangeJ n hn
    have he := Nat.pow_le_pow_left hn2.le 2
    unfold L Q U
    constructor
    · nlinarith
    constructor <;> nlinarith
  have cnt := count R (fun n hn => ⟨(rangeJ n (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩)
  have ca := part A id U (fun _ => True) (fun n hn =>
    ⟨(rangeJ n (mem_filter.mp hn).1).1,(bounds n (mem_filter.mp hn).1).1⟩)
    (fun _ _ _ => trivial)
  have cb := part B L U (fun _ => True) (fun n hn =>
    ⟨by unfold L; omega,(bounds n (mem_filter.mp hn).1).2.1⟩)
    (fun _ _ _ => trivial)
  have cc := part C Q U (fun p => p%4 = 1) (fun n hn =>
    ⟨by unfold Q; omega,(bounds n (mem_filter.mp hn).1).2.2⟩) (by
      intro n hn hr
      have hn' := (rangeJ n (mem_filter.mp hn).1).1
      have hq : 6 < Q n := by unfold Q; omega
      refine splitQ n _ (Nat.minFac_prime (by omega : Q n ≠ 1)) ?_ (Nat.minFac_dvd (Q n))
      by_contra! h
      have hd := Nat.pow_le_pow_left h 5
      norm_num at hd
      nlinarith)
  have a : (R.filter fun n => n.minFac^2 ≤ n).card =
      ∑ p ∈ (Icc 2 U).filter Nat.Prime, T A id p := by
    simp only [and_true] at ca
    refine Eq.trans ?_ ca
    congr 1
    unfold R A
    rw [filter_filter,filter_filter]
    refine filter_congr fun n _ => ?_
    simp only [id_eq]
    tauto
  have l : (R.filter fun n => (L n).minFac^2 ≤ L n).card =
      ∑ p ∈ (Icc 2 U).filter Nat.Prime, T B L p := by
    simp only [and_true] at cb
    refine Eq.trans ?_ cb
    congr 1
    unfold R B
    rw [filter_filter,filter_filter]
    refine filter_congr fun n _ => ?_
    tauto
  have q : (R.filter fun n => (Q n).minFac^2 ≤ Q n).card =
      ∑ p ∈ (Icc 2 U).filter (fun p => p.Prime ∧ p%4 = 1), T C Q p := by
    refine Eq.trans ?_ cc
    congr 1
    unfold R C
    rw [filter_filter,filter_filter]
    refine filter_congr fun n _ => ?_
    tauto
  rw [sum_add_distrib] at est
  rw [cnt]
  exact (Nat.mul_le_mul_left ((m+2)^3) (congrArg₂ Nat.add (congrArg₂ Nat.add a l) q).le).trans est

end OMA.R_oeis_a387049_R1_H2_R1