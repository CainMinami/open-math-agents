import OMAReductions.R_oeis_a113191_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
For noncoprime Lucas terms in the specified range, some prime divides
the product but its fifth power does not. The prime need not divide both terms.
-/

namespace LucasBand600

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
  detects n 2 || detects n 11 || detects n 29 || detects n 139 ||
    detects n 199 || detects n 521 || detects n 3571 ||
    detects n 59 || detects n 7069 ||  Nat.gcd x y == 1

lemma sound (x y a p : ℕ) (hp : 5 ≤ p) (hxy : ¬ x.Coprime y)
    (h : test x y = true) : x * y ≠ a ^ p := by
  intro he
  have hne : x.gcd y ≠ 1 := hxy
  simp only [test, he, miss a p 2 hp Nat.prime_two,
    miss a p 11 hp (by norm_num), miss a p 29 hp (by norm_num),
    miss a p 139 hp (by norm_num), miss a p 199 hp (by norm_num),
    miss a p 521 hp (by norm_num), miss a p 3571 hp (by norm_num),
    miss a p 59 hp (by norm_num),
    miss a p 7069 hp (by norm_num),
    Bool.false_or, beq_iff_eq] at h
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem cert : allPos (fun i => row (450 + i)) 150 = true := by decide +kernel

end LucasBand600

open LucasBand600

theorem OMA.solution : OMA.R_oeis_a113191_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro u v a p hlo hu hv ho hxy _ hp _ _
  have hr : row (450 + (u - 450)) = true :=
    allPos_spec cert (by omega : 0 < u - 450) (by omega)
  rw [show 450 + (u - 450) = u by omega] at hr
  exact sound _ _ a p hp hxy (get hv ho hr)
