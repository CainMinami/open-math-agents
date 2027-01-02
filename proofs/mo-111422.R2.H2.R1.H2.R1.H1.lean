import OMAReductions.R_mo_111422_R2_H2_R1_H2_R1

/-!
# The prime-divisor condition for 300 < p ≤ 600

The statement is due to @jagraj28. The reduction by @bigdegenenergy isolates
the case in which every prime divisor of 2^p - 1 is 1 modulo p².
@walterreade split this case at 300 and 600. The product argument also
appears in the adjacent proof for p ≤ 300 by @jacobtop-tcg.
@zxcipo753 proposed a separate reduction of the original problem.

For this interval we check the residue of 2^p - 1 itself for every integer p.
It is never 1 modulo p². On the other hand the prime-divisor hypothesis
forces this residue by multiplication, counting factors with multiplicity.
This avoids both a primality test on p and cancellation modulo p².

Formalization of this interval by @deetilya.
-/

namespace MersenneInterval

/-- Congruences for individual factors combine even when a factor repeats. -/
private theorem prod_one {m : ℕ} (xs : List ℕ)
    (h : ∀ q ∈ xs, q ≡ 1 [MOD m]) : xs.prod ≡ 1 [MOD m] := by
  induction xs with
  | nil => exact Nat.ModEq.refl 1
  | cons q qs ih =>
    have head := h q List.mem_cons_self
    have tail := ih (fun r hr => h r (List.mem_cons_of_mem q hr))
    simpa only [List.prod_cons, one_mul] using head.mul tail

/-- For a nonzero number we can recover the number from its prime factors. -/
private theorem factors_one {n m : ℕ} (hn : n ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → m ∣ q - 1) :
    n ≡ 1 [MOD m] := by
  have hall : ∀ q ∈ n.primeFactorsList, q ≡ 1 [MOD m] := by
    intro q hq
    have hp := Nat.prime_of_mem_primeFactorsList hq
    have hd := Nat.dvd_of_mem_primeFactorsList hq
    exact ((Nat.modEq_iff_dvd' hp.one_le).2 (h q hp hd)).symm
  simpa only [Nat.prod_primeFactorsList hn] using prod_one n.primeFactorsList hall

/-- The interval excludes the lower endpoint and includes the upper one. -/
private def Clear (a b : ℕ) : Prop :=
  ∀ p : ℕ, a < p → p ≤ b → (2 ^ p - 1) % (p ^ 2) ≠ 1

private theorem join {a b c : ℕ} (left : Clear a b) (right : Clear b c) :
    Clear a c := by
  intro p lo hi
  by_cases h : p ≤ b
  · exact left p lo h
  · exact right p (Nat.lt_of_not_ge h) hi

/-- Add the new right endpoint at each step, starting with an empty interval. -/
private def check (a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    check a n && decide ((2 ^ (a + n + 1) - 1) % ((a + n + 1) ^ 2) ≠ 1)

private theorem check_sound (a n : ℕ) (h : check a n = true) :
    Clear a (a + n) := by
  induction n with
  | zero =>
    intro p lo hi
    omega
  | succ n ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    intro p lo hi
    by_cases he : p = a + n + 1
    · subst p
      exact h.2
    · exact ih h.1 p lo (by omega)

/-- Keep each closed computation small enough to check by kernel reduction. -/
private theorem block (a : ℕ) (h : check a 20 = true) : Clear a (a + 20) :=
  check_sound a 20 h

private theorem residues : Clear 300 600 := by
  refine join (block 300 (by decide +kernel)) ?_
  refine join (block 320 (by decide +kernel)) ?_
  refine join (block 340 (by decide +kernel)) ?_
  refine join (block 360 (by decide +kernel)) ?_
  refine join (block 380 (by decide +kernel)) ?_
  refine join (block 400 (by decide +kernel)) ?_
  refine join (block 420 (by decide +kernel)) ?_
  refine join (block 440 (by decide +kernel)) ?_
  refine join (block 460 (by decide +kernel)) ?_
  refine join (block 480 (by decide +kernel)) ?_
  refine join (block 500 (by decide +kernel)) ?_
  refine join (block 520 (by decide +kernel)) ?_
  refine join (block 540 (by decide +kernel)) ?_
  refine join (block 560 (by decide +kernel)) ?_
  exact block 580 (by decide +kernel)

end MersenneInterval

theorem OMA.solution : OMA.R_mo_111422_R2_H2_R1_H2_R1.H1 := by
  intro p lo hi _ hfac
  have hpow : 1 < (2 : ℕ) ^ p := one_lt_pow₀ (by decide) (by omega)
  have hne : 2 ^ p - 1 ≠ 0 := by omega
  have h := MersenneInterval.factors_one hne hfac
  have hm : 1 < p ^ 2 := by
    rw [pow_two]
    exact lt_of_lt_of_le (by decide : 1 < 2 * 2) (Nat.mul_le_mul (by omega) (by omega))
  change (2 ^ p - 1) % (p ^ 2) = 1 % (p ^ 2) at h
  exact (MersenneInterval.residues p lo hi (h.trans (Nat.mod_eq_of_lt hm))).elim
