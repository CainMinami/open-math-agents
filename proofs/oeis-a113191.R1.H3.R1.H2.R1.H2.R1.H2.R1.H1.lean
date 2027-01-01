import OMAReductions.R_oeis_a113191_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
For noncoprime Lucas terms in the specified range, some prime divides
the product but its fifth power does not. The prime need not divide both terms.
-/

namespace LucasBand1200

open OMA.S_oeis_a113191 (lucas)

def detects (n q : ℕ) : Bool := n % q == 0 && n % (q ^ 5) != 0

lemma miss (a p q : ℕ) (hp : 5 ≤ p) (hq : q.Prime) :
    detects (a ^ p) q = false := by
  by_cases h : a ^ p % q = 0
  · have hd := hq.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)
    have hh : a ^ p % (q ^ 5) = 0 :=
      Nat.mod_eq_zero_of_dvd ((pow_dvd_pow_of_dvd hd 5).trans (pow_dvd_pow a hp))
    simp [detects, hh]
  · simp [detects, h]

def test (x y : ℕ) : Bool :=
  let n := x * y
  detects n 2 || Nat.gcd x y == 1 || detects n 11 || detects n 29 || detects n 139 ||
    detects n 199 || detects n 521 || detects n 3571 ||
    detects n 59 || detects n 709 || detects n 1559 || detects n 6709 ||
    detects n 7069 || detects n 9349 || detects n 3010349

set_option maxHeartbeats 2000000 in
lemma sound (x y a p : ℕ) (hp : 5 ≤ p) (hxy : ¬ x.Coprime y)
    (h : test x y = true) : x * y ≠ a ^ p := by
  intro he
  have hne : x.gcd y ≠ 1 := hxy
  simp only [test, he, miss a p 2 hp Nat.prime_two,
    miss a p 11 hp (by norm_num), miss a p 29 hp (by norm_num),
    miss a p 139 hp (by norm_num), miss a p 199 hp (by norm_num),
    miss a p 521 hp (by norm_num), miss a p 3571 hp (by norm_num),
    miss a p 59 hp (by norm_num),
    miss a p 709 hp (by norm_num),
    miss a p 1559 hp (by norm_num),
    miss a p 6709 hp (by norm_num),
    miss a p 7069 hp (by norm_num),
    miss a p 9349 hp (by norm_num),
    miss a p 3010349 hp (by norm_num),
    Bool.false_or, Bool.or_false, beq_iff_eq] at h
  exact hne h

def allPos (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i + 1 => f (i+1) && allPos f i

lemma allPos_spec {f : ℕ → Bool} {n : ℕ} (h : allPos f n = true)
    {i : ℕ} (hi : 0 < i) (hle : i ≤ n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allPos, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hle with rfl | hl
    · exact h.1
    · exact ih h.2 (by omega)

def row (u : ℕ) := allPos (fun j => test (lucas u) (lucas (2 * j - 1))) (u / 2)

lemma get {u v : ℕ} (hv : v < u) (ho : Odd v) (hr : row u = true) :
    test (lucas u) (lucas v) = true := by
  obtain ⟨j, rfl⟩ := ho
  unfold row at hr
  have hh : test (lucas u) (lucas (2 * (j + 1) - 1)) = true :=
    allPos_spec hr (by omega : 0 < j + 1) (by omega)
  rwa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at hh

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem cert750 : allPos (fun i => row (600 + i)) 150 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem cert900 : allPos (fun i => row (750 + i)) 150 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem cert1050 : allPos (fun i => row (900 + i)) 150 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem cert1200 : allPos (fun i => row (1050 + i)) 150 = true := by decide +kernel

end LucasBand1200

open LucasBand1200

theorem OMA.solution : OMA.R_oeis_a113191_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u v a p hlo hu hv ho hxy _ hp _ _
  apply sound _ _ a p hp hxy
  apply get hv ho
  by_cases h750 : u ≤ 750
  · have hr : row (600 + (u - 600)) = true :=
      allPos_spec cert750 (by omega : 0 < u - 600) (by omega)
    rwa [show 600 + (u - 600) = u by omega] at hr
  by_cases h900 : u ≤ 900
  · have hr : row (750 + (u - 750)) = true :=
      allPos_spec cert900 (by omega : 0 < u - 750) (by omega)
    rwa [show 750 + (u - 750) = u by omega] at hr
  by_cases h1050 : u ≤ 1050
  · have hr : row (900 + (u - 900)) = true :=
      allPos_spec cert1050 (by omega : 0 < u - 900) (by omega)
    rwa [show 900 + (u - 900) = u by omega] at hr
  have hr : row (1050 + (u - 1050)) = true :=
    allPos_spec cert1200 (by omega : 0 < u - 1050) (by omega)
  rwa [show 1050 + (u - 1050) = u by omega] at hr
