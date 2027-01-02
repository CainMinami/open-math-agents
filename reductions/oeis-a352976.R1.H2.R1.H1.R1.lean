import OMAReductions.R_oeis_a352976_R1_H2_R1

/-!
For each missing product pq counted when the reference has factor p,
the greedy output is a hole at the earlier prefix pq. Double-count
the incidences, using the record estimate and the prime holes. This
reduces the semiprime question to a local frequency estimate for
divisibility of consecutive maxima, independent of the sets of omissions.
-/

namespace OMA.R_oeis_a352976_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a352976 OMA.R_oeis_a352976_R1
open OMA.R_oeis_a352976_R1_H2_R1.Recur

/-- Arbitrarily large scales with a supply of primes in the top quarter. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ n ≥ B, 0 < n.primeCounting ∧
    10 * (3*n/4).primeCounting ≤ 9 * n.primeCounting

/-- Charge missing products pq at reference times to holes at prefix pq.
For fixed q all the charged outputs are distinct. -/
def H2 : Prop :=
  ∀ (p n m M : ℕ) (S : Finset ℕ), p.Prime →
    (∀ x ≤ 2*n, (Ioc 0 x \ (Ioc 0 x).image a).card ≤ M) →
    (∀ j ∈ S, 1 ≤ j ∧ j+1 ≤ 2*n ∧ p ∣ max (a j) (a (j+1)) ∧
      m ≤ ((Ioc 0 (j+1) \ (Ioc 0 (j+1)).image a) ∩
        (((j+1)/p).primesLE.image (p * ·))).card) →
    S.card * m ≤ n.primeCounting * M

/-- Uniform upper bound on all earlier hole counts and lower bound in
the chosen block, expressed on the respective prime-count scales. -/
def H3 : Prop :=
  ∃ K B : ℕ, ∀ n ≥ B, 0 < n.primeCounting →
    10 * (3*n/4).primeCounting ≤ 9 * n.primeCounting →
    (∀ x ≤ 2*n, (Ioc 0 x \ (Ioc 0 x).image a).card ≤ K*(2*n).primeCounting) ∧
    (∀ x ∈ Ioc n (n+n/4+1), n.primeCounting ≤ 10*(Ioc 0 x \ (Ioc 0 x).image a).card)

/-- A sufficient recurrence estimate involving only the successive maxima. -/
def H4 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ C : ℕ, ∃ B : ℕ, ∀ n ≥ B,
    C * (2*n).primeCounting <
      ((Ioc n (n+n/4)).filter (fun j => p ∣ max (a j) (a (j+1)))).card

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a352976_R1_H2_R1.H1 := by
  intro scales count sparse freq p hp ε pos N
  obtain ⟨D,d⟩ := exists_nat_gt (1/ε)
  have one := (div_lt_iff₀ pos).mp d
  have dp : 0 < D := by
    exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 1/ε) d)
  by_contra! fail
  have bad (k : ℕ) (h : k ≥ N) :
      let X := Ioc 0 k \ (Ioc 0 k).image a
      X.card < D * (X ∩ ((k/p).primesLE.image (p * ·))).card := by
    intro X
    have hh : ε*(X.card:ℝ) < ((X ∩ ((k/p).primesLE.image (p * ·))).card:ℝ) := lt_of_not_ge (fail k h)
    have high := mul_lt_mul_of_pos_left hh (by exact_mod_cast dp : (0:ℝ) < D)
    have low := mul_le_mul_of_nonneg_right one.le (Nat.cast_nonneg (α := ℝ) X.card)
    have lt : (X.card:ℝ) < (D:ℝ)*(X ∩ ((k/p).primesLE.image (p * ·))).card :=
      by linarith only [low,high]
    exact_mod_cast lt
  obtain ⟨K,B,holes⟩ := sparse
  obtain ⟨T,lower⟩ := freq p hp (10*D*K)
  obtain ⟨n,hn,hnp,hg⟩ := scales (T+B+N+4)
  obtain ⟨cap,low⟩ := holes n (by omega) hnp hg
  let S := (Ioc n (n+n/4)).filter (fun j => p ∣ max (a j) (a (j+1)))
  let m := n.primeCounting/(10*D)+1
  have b := count p n m (K*(2*n).primeCounting) S hp cap
  have ub : S.card * m ≤ n.primeCounting * (K*(2*n).primeCounting) := by
    apply b
    intro j hj
    obtain ⟨hj,hp'⟩ := mem_filter.mp hj
    obtain ⟨gt,le⟩ := mem_Ioc.mp hj
    refine ⟨by omega,by omega,hp',?_⟩
    have z := bad (j+1) (by omega)
    have l := low (j+1) (mem_Ioc.mpr ⟨by omega,by omega⟩)
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10*D)).mpr
    dsimp only at z
    nlinarith only [l,z]
  have fm : n.primeCounting < m*(10*D) :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10*D)).mp (Nat.lt_succ_self _)
  have bot : 10*D*K*(2*n).primeCounting < S.card := lower n (by omega)
  nlinarith only [Nat.mul_le_mul_left S.card fm.le,Nat.mul_le_mul_right (10*D) ub,
    Nat.mul_lt_mul_of_pos_right bot hnp]

end OMA.R_oeis_a352976_R1_H2_R1_H1_R1
