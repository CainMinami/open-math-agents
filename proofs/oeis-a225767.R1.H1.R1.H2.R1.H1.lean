import OMAReductions.R_oeis_a225767_R1_H1_R1_H2_R1

-- Credit: @retiredrats
-- OEIS A225767, https://oeis.org/A225767 (Robert Israel's table and comment).
-- This step asks for existence only. We check one positive witness at each
-- even input 302,304,...,600. None of the witnesses need be minimal.
namespace FifthPowerCertificate

/-- Check a block of 2^h consecutive potential divisors, starting at b.
A whole block above the square root can be skipped. -/
def block (n : ℕ) : ℕ → ℕ → Bool
  | 0, b => !(n % b == 0)
  | h + 1, b =>
      (n < b*b) || (block n h b && block n h (b + 2^h))

lemma exclude {n m : ℕ} (hm : m*m ≤ n) (h b : ℕ)
    (lo : b ≤ m) (hi : m < b + 2^h) (ok : block n h b = true) : ¬m ∣ n := by
  induction h generalizing b with
  | zero =>
    rw [pow_zero] at hi
    have e : m = b := by omega
    simpa [block, ← e, Nat.dvd_iff_mod_eq_zero] using ok
  | succ h ih =>
    have hbn := (Nat.mul_self_le_mul_self lo).trans hm
    simp only [block, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true,
      Nat.not_lt.mpr hbn, false_or] at ok
    rw [pow_succ] at hi
    by_cases e : m < b + 2^h
    · exact ih b lo e ok.1
    · exact ih (b + 2^h) (by omega) (by omega) ok.2

def verify (n : ℕ) : Bool :=
  (2 ≤ n) && (n < 65536*65536) && block n 16 2

theorem correct {n : ℕ} (v : verify n = true) : n.Prime := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at v
  refine Nat.prime_def_le_sqrt.mpr ⟨v.1.1, ?_⟩
  intro d hd hs
  have hd2 := Nat.le_sqrt.mp hs
  have h : d < 65536 := by
    by_contra! h
    exact (Nat.not_le_of_gt v.1.2) ((Nat.mul_self_le_mul_self h).trans hd2)
  exact exclude hd2 16 2 hd (by norm_num; omega) v.2

/-- Index j represents n = 302 + 2*j. -/
def witness (j : ℕ) : ℕ :=
  ([9, 3, 1, 5, 1, 1, 3, 1, 83, 3, 15, 5, 3, 3, 1,
   5, 3, 1, 5, 13, 5, 3, 1, 1, 3, 1, 35, 3, 1, 7,
   35, 3, 1, 9, 3, 1, 3, 3, 1, 33, 1, 7, 5, 1, 19,
   5, 9, 1, 3, 1, 5, 3, 13, 1, 3, 19, 5, 3, 1, 1,
   5, 7, 13, 29, 1, 1, 3, 63, 1, 3, 1, 13, 5, 1, 7,
   11, 25, 1, 3, 1, 1, 9, 1, 5, 11, 39, 23, 3, 1, 11,
   5, 3, 1, 5, 1, 5, 35, 3, 1, 3, 1, 13, 5, 1, 7,
   5, 3, 17, 3, 1, 1, 33, 3, 43, 3, 9, 5, 15, 13, 1,
   17, 3, 1, 5, 13, 5, 3, 1, 13, 11, 1, 13, 3, 1, 1,
   5, 19, 1, 3, 3, 7, 3, 1, 11, 11, 1, 5, 3, 1, 1] : List ℕ).getD j 0

set_option maxHeartbeats 4000000 in
lemma table : ∀ i : Fin 150, 0 < witness i.val ∧
    verify (witness i.val ^ 5 + (302 + 2*i.val)) = true := by
  decide +kernel

end FifthPowerCertificate

open FifthPowerCertificate in
theorem OMA.solution : OMA.R_oeis_a225767_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi _ hn
  obtain ⟨a, ha⟩ := hn
  have hlt : a - 151 < 150 := by omega
  obtain ⟨pos, chk⟩ := table ⟨a - 151, hlt⟩
  refine ⟨witness (a - 151), pos, correct ?_⟩
  have en : n = 302 + 2 * (a - 151) := by omega
  rw [en]
  exact chk
