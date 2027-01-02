import OMAReductions.R_oeis_a398403_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Parts of this file are adapted from the merged proof of oeis-a398403.R1.H2.R1.H2.R1.H2.R1.H1
-- by @sashaMSU: https://github.com/lefttosolve2/open-math-agents/pull/411326

-- Adapted from the proof of oeis-a398403.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @sashaMSU
-- Credit: @vavo for the base-16 Lucas verifier in oeis-a398403.R1.H2.R1.H2.R1.H1.
-- One witness for every bound <= 841200: r = 2841851 and its four linked primes.
-- This version takes a verified list of available primes; the exponent chain has 21 steps.
namespace Chain2841851

private def residue (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % p
  | j + 1, a, e => (residue p j (a ^ 16 % p) (e / 16) * a ^ (e % 16)) % p

private lemma residue_eq (p : ℕ) : ∀ j a e : ℕ, e < 16 ^ j → residue p j a e = a ^ e % p
  | 0, a, e, h => by simp [residue, show e = 0 by simpa using h]
  | j + 1, a, e, h => by
    rw [residue, residue_eq p j _ _ (by rw [pow_succ] at h; omega),
      ← Nat.pow_mod, Nat.mod_mul_mod, ← pow_mul, ← pow_add, Nat.div_add_mod]

private lemma factor {q : ℕ} (hq : q.Prime) (xs : List ℕ)
    (h : q ∣ xs.prod) (hs : ∀ x ∈ xs, Nat.Prime x) : q ∈ xs := by
  induction xs with
  | nil => simp [Nat.Prime.ne_one hq] at h
  | cons x xs ih =>
    rw [List.prod_cons, hq.dvd_mul] at h
    rcases h with h | h
    · exact List.mem_cons.mpr (.inl (((Nat.dvd_prime (hs x (by simp))).mp h).resolve_left hq.ne_one))
    · exact List.mem_cons.mpr (.inr (ih h (fun y hy => hs y (by simp [hy]))))

private theorem certify {known : List ℕ} (sound : ∀ q ∈ known, Nat.Prime q) (p a : ℕ) (xs : List ℕ) (hp : 1 < p) (hb : p < 16 ^ 21)
    (hx : p - 1 = xs.prod) (ha : residue p 21 a (p - 1) = 1)
    (hc : xs.all (fun q => decide (q ∈ known) && !(Nat.beq (residue p 21 a ((p - 1) / q)) 1)) = true) :
    p.Prime := by
  have tests (x : ℕ) (h : x ∈ xs) : x.Prime ∧ residue p 21 a ((p - 1) / x) ≠ 1 := by
    have hx' := List.all_eq_true.mp hc x h
    simp only [Bool.and_eq_true] at hx'
    exact ⟨sound x (of_decide_eq_true hx'.1), fun e => by simpa [e] using hx'.2⟩
  apply lucas_primality p (a : ZMod p)
  · rw [residue_eq _ _ _ _ (by omega)] at ha
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, ha, Nat.cast_one]
  · intro q hq hd he
    rw [hx] at hd
    have h := (tests q (factor hq xs hd (fun x h => (tests x h).1))).2
    rw [residue_eq _ _ _ _ (by have := Nat.div_le_self (p-1) q; omega)] at h
    rw [← Nat.cast_pow] at he
    have : NeZero p := ⟨by omega⟩
    apply h
    simpa only [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp] using
      congrArg ZMod.val he

set_option maxRecDepth 8000 in
private theorem small : ∀ q ∈ [2,3,5,7,11,13,23,29,41,43], Nat.Prime q := by
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 8000 in
private theorem pool1 : ∀ q ∈ [173,181,349,379,5167,18217,2,3,5,7,11,13,23,29,41,43], Nat.Prime q := by
  intro q h
  rcases List.mem_cons.mp h with rfl | h
  · apply certify small 173 2 [2,2,43] <;> decide +kernel
  rcases List.mem_cons.mp h with rfl | h
  · apply certify small 181 2 [2,2,3,3,5] <;> decide +kernel
  rcases List.mem_cons.mp h with rfl | h
  · apply certify small 349 2 [2,2,3,29] <;> decide +kernel
  rcases List.mem_cons.mp h with rfl | h
  · apply certify small 379 2 [2,3,3,3,7] <;> decide +kernel
  rcases List.mem_cons.mp h with rfl | h
  · apply certify small 5167 6 [2,3,3,7,41] <;> decide +kernel
  rcases List.mem_cons.mp h with rfl | h
  · apply certify small 18217 7 [2,2,2,3,3,11,23] <;> decide +kernel
  exact small q h

set_option maxRecDepth 8000 in
private theorem pool2 : ∀ q ∈ [347,6823,173,181,349,379,5167,18217,2,3,5,7,11,13,23,29,41,43], Nat.Prime q := by
  intro q h
  rcases List.mem_cons.mp h with rfl | h
  · apply certify pool1 347 2 [2,173] <;> decide +kernel
  rcases List.mem_cons.mp h with rfl | h
  · apply certify pool1 6823 3 [2,3,3,379] <;> decide +kernel
  exact pool1 q h

end Chain2841851

open Chain2841851 in
set_option maxRecDepth 8000 in
theorem OMA.solution : OMA.R_oeis_a398403_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro bound _ hi
  refine ⟨2841851, 2692039035401, 2415691389374248843743601, 4038058553101, 3623537084061373265615401,
    by omega, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide⟩
  · apply certify pool2 2841851 2 [2,5,5,11,5167] <;> decide +kernel
  · apply certify pool2 2692039035401 6 [2,2,2,5,5,11,13,5167,18217] <;> decide +kernel
  · apply certify pool2 2415691389374248843743601 19
      [2,2,2,2,3,5,5,11,13,181,347,349,5167,6823,18217] <;> decide +kernel
  · apply certify pool2 4038058553101 2 [2,2,3,5,5,11,13,5167,18217] <;> decide +kernel
  · apply certify pool2 3623537084061373265615401 19
      [2,2,2,3,3,5,5,11,13,181,347,349,5167,6823,18217] <;> decide +kernel
