import OMAReductions.R_oeis_a234972_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Nothing meets the conditions: q = 2r+1 with 1200 < q ≤ 2400 gives 600 ≤ r ≤ 1199, so 2r is an
even number in [1200, 2398]. Every such 2r is a sum of two distinct primes, found by the small
search `findA`. Each summand is tested for primality by `isP`: a number ≤ 50 must stand in the list
of primes `smallP`; a number from 51 to 2400 must be coprime to 50!, so it has no divisor from 2 up
to its square root (< 51 as 51 * 51 = 2601). The kernel checks the search output for all 600 values of r. That
contradicts the last hypothesis.
-/

namespace Aux234972

private def f50 : ℕ := 30414093201713378043612608166064768844377641568960512000000000000

private def smallP : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private lemma smallP_prime : ∀ p ∈ smallP, p.Prime := by
  intro p h
  simp only [smallP, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

private def isP (p : ℕ) : Bool :=
  decide (1 < p) && if p ≤ 50 then decide (p ∈ smallP) else Nat.beq (Nat.gcd p f50) 1

private def search (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, a => if isP a && isP (n - a) && (a != n - a) then a else search n f (a + 1)

private def findA (n : ℕ) : ℕ := search n 70 2

private theorem f50_eq : f50 = Nat.factorial 50 := by decide

private lemma isP_gt_one {p : ℕ} (h : isP p = true) : 1 < p := by
  unfold isP at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem isP_sound (p : ℕ) (h : isP p = true) (hle : p ≤ 2400) : p.Prime := by
  unfold isP at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  by_cases hp50 : p ≤ 50
  · have hm := h.2
    rw [if_pos hp50] at hm
    exact smallP_prime p (of_decide_eq_true hm)
  · have hm := h.2
    rw [if_neg hp50] at hm
    rw [f50_eq] at hm
    simp only [Nat.beq_eq] at hm
    refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
    intro d hd hs dvd
    have ds := Nat.le_sqrt.mp hs
    have dsmall : d ≤ 50 := by
      by_contra! hbig
      have := Nat.mul_self_le_mul_self (show 51 ≤ d by omega)
      omega
    have hdiv := Nat.dvd_gcd dvd (Nat.dvd_factorial (by omega) dsmall)
    rw [hm, Nat.dvd_one] at hdiv
    omega

set_option maxRecDepth 8000 in
private theorem table :
    (List.range' 600 600).all (fun r =>
      isP (findA (2 * r)) && isP (2 * r - findA (2 * r)) &&
        (findA (2 * r) != 2 * r - findA (2 * r))) = true := by
  decide +kernel

end Aux234972

open Aux234972 in
theorem OMA.solution :
    OMA.R_oeis_a234972_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q r hq1 hq2 hqp hrp hqr h7 h1 h2 h4 h8 h31 hno
  have hrlo : 600 ≤ r := by omega
  have hrhi : r ≤ 1199 := by omega
  have hmem : r ∈ List.range' 600 600 := List.mem_range'.mpr ⟨r - 600, by omega, by omega⟩
  have hrow := List.all_eq_true.mp table r hmem
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hrow
  have ha1 : 1 < findA (2 * r) := isP_gt_one hrow.1.1
  have hb1 : 1 < 2 * r - findA (2 * r) := isP_gt_one hrow.1.2
  have haP : (findA (2 * r)).Prime := isP_sound _ hrow.1.1 (by omega)
  have hbP : (2 * r - findA (2 * r)).Prime := isP_sound _ hrow.1.2 (by omega)
  have hne : findA (2 * r) ≠ 2 * r - findA (2 * r) := hrow.2
  have hsum : findA (2 * r) + (2 * r - findA (2 * r)) = 2 * r := by omega
  exact absurd ⟨findA (2 * r), 2 * r - findA (2 * r), haP, hbP, hne, hsum⟩ hno
