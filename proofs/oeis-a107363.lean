import OMAStatements.S_oeis_a107363

-- Creighton Dement conjectured the Fibonacci and Pellian descriptions in OEIS A107363. The six residue classes satisfy the same second-order recurrence.

namespace FibColumns

open PowerSeries OMA.S_oeis_a107363

def expected (k : ℕ) : ℕ → ℤ
  | 0 => Nat.fib (3 * k + 2)
  | 1 => Nat.fib (3 * k + 1)
  | 2 => -b k
  | 3 => Nat.fib (3 * k + 1)
  | 4 => Nat.fib (3 * k + 3)
  | _ => 0

lemma fib_six (n : ℕ) : Nat.fib (n + 6) = 4 * Nat.fib (n + 3) + Nat.fib n := by
  simp [Nat.fib_add_two]
  ring

lemma expected_step (k r : ℕ) (hr : r < 6) :
    expected (k + 2) r = 4 * expected (k + 1) r + expected k r := by
  have hf (s : ℕ) : (Nat.fib (3 * (k + 2) + s) : ℤ) =
      4 * Nat.fib (3 * (k + 1) + s) + Nat.fib (3 * k + s) := by
    rw [show 3 * (k + 2) + s = (3 * k + s) + 6 by omega,
      show 3 * (k + 1) + s = (3 * k + s) + 3 by omega]
    exact_mod_cast fib_six (3 * k + s)
  interval_cases r <;> simp [expected, hf, b]
  ring


-- Assemble the six columns into a single series, then check its numerator.
lemma value (i : ℕ) : a i = expected (i / 6) (i % 6) := by
  let F : ℤ⟦X⟧ := mk fun n => expected (n / 6) (n % 6)
  have he : F * den = num := by
    rw [show den = 1-X^6*4-X^12 by unfold den; ring,
        show num = 1+X-X^2+X^3+X^4*2+X^6-X^7-X^8*3-X^9 by unfold num; ring]
    ext n
    simp [F,← map_ofNat C,-eq_intCast,mul_sub,← mul_assoc,coeff_mul_X_pow',coeff_X]
    by_cases h : n < 12
    · interval_cases n <;> norm_num [expected,Nat.fib,b]
    rw [if_pos (show 6 ≤ n by omega), if_pos (show 12 ≤ n by omega)]
    have r := expected_step ((n-12)/6) (n%6) (by omega)
    rw [show (n-12)/6 + 2 = n/6 by omega, show (n-12)/6 + 1 = (n-6)/6 by omega] at r
    rw [show (n-6)%6 = n%6 by omega, show (n-12)%6 = n%6 by omega]
    split_ifs <;> omega
  rw [a, ← he, mul_assoc, mul_invOfUnit den 1 (by simp [den]), mul_one, coeff_mk]

lemma pell_positive (k : ℕ) : 0 < b k := by
  induction k using Nat.twoStepInduction <;> rw [b] <;> omega

end FibColumns

open FibColumns OMA.S_oeis_a107363

theorem OMA.solution : type_of% @OMA.S_oeis_a107363.main := by
  have h (k r : ℕ) (hr : r < 6) : a (6*k+r) = expected k r := by
    rw [value, show (6*k+r)/6 = k by omega, show (6*k+r)%6 = r by omega]
  have member (i : ℕ) (hi : i % 6 ≠ 2) : a i ∈ Set.range (fun n : ℕ => (Nat.fib n : ℤ)) := by
    rw [value]
    have hr : i % 6 < 6 := by omega
    generalize i % 6 = r at hi hr ⊢

    interval_cases r <;> first | contradiction | exact ⟨_,rfl⟩ | exact ⟨0,rfl⟩
  have regular (i : ℕ) : i % 6 ≠ 2 ↔ 0 ≤ a i := by
    constructor
    · intro hi
      obtain ⟨j, hj⟩ := member i hi
      rw [← hj]
      exact Int.natCast_nonneg _
    · intro ha he
      have hv := value i
      rw [he] at hv
      change a i = -b (i / 6) at hv
      have hp := pell_positive (i / 6)
      omega

  have range_eq : Set.range (fun n : ℕ => (Nat.fib n : ℤ)) =
      {x : ℤ | ∃ n : ℕ, n % 6 ≠ 2 ∧ a n = x} := by
    ext x
    constructor
    · rintro ⟨_ | j, rfl⟩
      · exact ⟨5, by omega, h 0 5 (by omega)⟩
      rcases (show j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 by omega) with ht | ht | ht
      · refine ⟨6*(j/3)+1, by omega, h _ 1 (by omega) |>.trans ?_⟩
        simp [expected, show 3*(j/3)+1 = j+1 by omega]
      · refine ⟨6*(j/3)+0, by omega, h _ 0 (by omega) |>.trans ?_⟩
        simp [expected, show 3*(j/3)+2 = j+1 by omega]
      · refine ⟨6*(j/3)+4, by omega, h _ 4 (by omega) |>.trans ?_⟩
        simp [expected, show 3*(j/3)+3 = j+1 by omega]
    · rintro ⟨i, hi, rfl⟩
      exact member i hi
  refine ⟨?_, range_eq, fun n => h n 2 (by omega)⟩
  rw [range_eq]
  ext x
  simp only [Set.mem_setOf_eq, regular]
  grind
