import OMAReductions.R_oeis_a309158_R1_H1_R1_H2_R1_H2_R1

-- Parts of this file are adapted from the merged proof of oeis-a309158.R1.H1.R1.H2.R1.H1
-- by @jdehorty: https://github.com/lefttosolve2/open-math-agents/pull/407625

/-!
A309158. Every prime 600 < p ≤ 1200 admits every even difference
2 ≤ d ≤ p-1 as a difference of two primes in [p, 3p].

For a block [a,b] of primes, all witnesses are taken in the common
interval [b,3a]: every even d < b that is a prime difference there gives
r ≥ b ≥ p with r + d < 3a ≤ 3p. One bit per prime position and a union
of translated copies give all differences at once. Two blocks suffice,
[601,859] and [860,1200].
-/

namespace PrimeRulerTwo

-- Between b and b² one gcd tests all possible small prime factors.
private lemma window {b n : ℕ} (hb : 1 ≤ b) (lo : b < n) (hi : n ≤ b*b) :
    n.gcd b.factorial = 1 ↔ n.Prime := by
  constructor
  · intro h
    by_contra hn
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    rw [sq] at hsq
    have hle : n.minFac ≤ b := by
      by_contra! big
      exact (Nat.not_lt_of_ge (hsq.trans hi)) (Nat.mul_self_lt_mul_self big)
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial hp.pos hle)
    rw [h] at hd
    exact hp.not_dvd_one hd
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun h => lo.not_ge (hp.dvd_factorial.mp h))

private def test (n : ℕ) : Bool :=
  if n ≤ 100 then decide n.Prime else decide (n.gcd (Nat.factorial 100) = 1)

private lemma test_iff {n : ℕ} (h : n ≤ 10000) : test n = true ↔ n.Prime := by
  unfold test
  split
  · exact decide_eq_true_iff
  · rw [decide_eq_true_eq]
    exact window (b := 100) (by decide) (by omega) h

-- Position i stands for the candidate b+i.
private def row (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => row b i ||| (if test (b+i) then 2^i else 0)

private theorem marked {b n i : ℕ} (hi : b+n ≤ 10001)
    (h : (row b n).testBit i = true) : i < n ∧ (b+i).Prime := by
  induction n with
  | zero => simp [row] at h
  | succ n ih =>
    rw [row, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · have t := ih (by omega) h
      exact ⟨by omega, t.2⟩
    · split at h
      next he =>
        rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
        subst i
        exact ⟨Nat.lt_succ_self _, (test_iff (by omega)).mp he⟩
      next => simp at h

private def diffs (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => diffs m i ||| (if m.testBit i then m >>> i else 0)

private theorem lift {m n d : ℕ} (h : (diffs m n).testBit d = true) :
    ∃ i, m.testBit i = true ∧ m.testBit (i+d) = true := by
  induction n with
  | zero => simp [diffs] at h
  | succ n ih =>
    rw [diffs, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    · split at h
      next he => exact ⟨n, he, by simpa only [Nat.testBit_shiftRight] using h⟩
      next => simp at h

private def required : ℕ → ℕ
  | 0 => 0
  | n+1 => required n ||| 2^(2*n+2)

private lemma need {n j : ℕ} (h : j < n) : (required n).testBit (2*j+2) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [required, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|hl
    · exact Or.inr rfl
    · exact Or.inl (ih hl)

private def check (a b : ℕ) : Bool :=
  let len := 3*a - b
  let want := required ((b-1)/2)
  Nat.beq (diffs (row b len) len &&& want) want

def Covers (p limit : ℕ) : Prop :=
  ∀ d, 2 ≤ d → d ≤ p-1 → Even d →
    ∃ r, p ≤ r ∧ r+d ≤ limit ∧ Nat.Prime r ∧ Nat.Prime (r+d)

theorem block {a b p : ℕ} (lo : a ≤ p) (hi : p ≤ b) (small : b ≤ 1200)
    (ok : check a b = true) : Covers p (3*a) := by
  intro d hl hu he
  have hd := Nat.even_iff.mp he
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < (b-1)/2 ∧ d = 2*j+2 := ⟨d/2-1, by omega, by omega⟩
  let len := 3*a - b
  simp only [check, Nat.beq_eq] at ok
  have hit := congrArg (fun t : ℕ => t.testBit (2*j+2)) ok
  have good : (diffs (row b len) len).testBit (2*j+2) = true := by
    simpa only [Nat.testBit_and, need hj, Bool.and_true] using hit
  obtain ⟨i,h₁,h₂⟩ := lift good
  have top : b+len ≤ 10001 := by unfold len; omega
  have l := marked top h₁
  have u := marked top h₂
  refine ⟨b+i, by omega, ?_, l.2, ?_⟩
  · unfold len at u
    omega
  · rw [Nat.add_assoc]
    exact u.2

private theorem c601 : check 601 859 = true := by decide +kernel
private theorem c860 : check 860 1200 = true := by decide +kernel

end PrimeRulerTwo

theorem OMA.solution : OMA.R_oeis_a309158_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hi hp h3 d hd
  by_cases h : p ≤ 859
  · obtain ⟨r, hr, hu, pr, pr'⟩ :=
      PrimeRulerTwo.block (a := 601) (b := 859) (by omega) h (by decide) PrimeRulerTwo.c601
        d hd.1 hd.2.1 hd.2.2
    exact ⟨r, hr, by omega, pr, pr'⟩
  · obtain ⟨r, hr, hu, pr, pr'⟩ :=
      PrimeRulerTwo.block (a := 860) (b := 1200) (by omega) hi (by decide) PrimeRulerTwo.c860
        d hd.1 hd.2.1 hd.2.2
    exact ⟨r, hr, by omega, pr, pr'⟩
