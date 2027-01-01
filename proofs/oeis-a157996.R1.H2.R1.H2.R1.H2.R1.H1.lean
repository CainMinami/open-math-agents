import OMAReductions.R_oeis_a157996_R1_H2_R1_H2_R1_H2_R1

/-!
A sharp small-summand bound for separated prime pairs, related to OEIS A157996.
No primality assumption on the target q is needed. For odd q we also
dispense with the hypothesis that q-1 already has a prime decomposition.
-/

namespace SeparatedPrimes

theorem sieve {n b : ℕ} (hb : 1 < b) (lo : b < n) (hi : n < (b+1)^2) :
    Nat.gcd n (Nat.factorial b) = 1 ↔ n.Prime := by
  constructor
  · intro h
    by_contra hn
    have hp := Nat.minFac_prime (n := n) (by omega)
    have hs := Nat.minFac_sq_le_self (n := n) (by omega) hn
    have hd : n.minFac ≤ b := by
      by_contra! hlt
      exact (not_lt.mpr (le_trans (Nat.pow_le_pow_left hlt 2) hs)) hi
    have hg := Nat.dvd_gcd (Nat.minFac_dvd n) (hp.dvd_factorial.mpr hd)
    rw [h] at hg
    exact hp.ne_one (Nat.dvd_one.mp hg)
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun hd => (not_le.mpr lo) (hp.dvd_factorial.mp hd))

def small (n : ℕ) : Bool :=
  if n ≤ 79 then decide n.Prime else Nat.gcd n (Nat.factorial 79) == 1

theorem small_spec {n : ℕ} (hi : n ≤ 6133) : small n = true ↔ n.Prime := by
  unfold small
  split
  · simp
  · rw [beq_iff_eq, sieve (by decide) (by omega) (by norm_num; omega)]

/-- Short gaps need only be inspected after the two endpoints pass the prime test. -/
def between (p b : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => decide (p+k+1 < b ∧ (p+k+1).Prime) || between p b k

theorem between_sound {p b t : ℕ} (h : between p b t = true) :
    ∃ r : ℕ, r.Prime ∧ p < r ∧ r < b := by
  induction t with
  | zero => simp [between] at h
  | succ k ih =>
    rw [between, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hlt,hp⟩ | h
    · exact ⟨_,hp,by omega,hlt⟩
    · exact ih h

def pair (q a : ℕ) : Bool :=
  let b := q-1-a
  small a && small b && decide (a+2 < b) && between a b 8

/-- Test t possible first summands starting at a. -/
def scan (q a : ℕ) : ℕ → Bool
  | 0 => false
  | t+1 => pair q a || scan q (a+1) t

def repr (q B : ℕ) : Prop :=
  ∃ a b : ℕ, a ≤ B ∧ a.Prime ∧ b.Prime ∧ a+2 < b ∧
    (∃ r : ℕ, r.Prime ∧ a < r ∧ r < b) ∧ q = 1+a+b

theorem sound {q a t : ℕ} (h : scan q a t = true) (hq : q ≤ 2642) : repr q (a+t-1) := by
  induction t generalizing a with
  | zero => simp [scan] at h
  | succ t ih =>
    rw [scan, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [pair, Bool.and_eq_true, decide_eq_true_eq] at h
      have hlt := h.1.2
      exact ⟨a, q-1-a, by omega, (small_spec (by omega)).mp h.1.1.1,
        (small_spec (by omega)).mp h.1.1.2, hlt, between_sound h.2, by omega⟩
    · rw [show a+(t+1)-1 = a+1+t-1 by omega]
      exact ih h

def batch : ℕ → Bool
  | 0 => true
  | n+1 => scan (15 + 2*n) 2 72 && batch n

theorem batch_spec {n k : ℕ} (h : batch n = true) (hk : k < n) (hb : 15+2*k ≤ 2642) : repr (15 + 2*k) 73 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [batch, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · exact ih h.2 hlt
    · exact sound h.1 hb

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem checked : batch 1314 = true := by decide +kernel

theorem odd_case {q : ℕ} (lo : 15 ≤ q) (hi : q ≤ 2642) (ho : Odd q) : repr q 73 := by
  obtain ⟨k,hk⟩ := ho
  rw [show q = 15 + 2*(k-7) by omega]
  exact batch_spec checked (by omega) (by omega)

theorem separated {q : ℕ} (lo : 15 ≤ q) (hi : q ≤ 2642)
    (hyp : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+2 < b ∧ q = 1+a+b) : repr q 73 := by
  rcases Nat.even_or_odd q with he | ho
  · obtain ⟨a,b,pa,pb,hab,hq⟩ := hyp
    have ha := pa.eq_two_or_odd
    have hb := pb.eq_two_or_odd
    obtain ⟨m, hm⟩ := he
    have : a = 2 := by omega
    exact ⟨a,b,by omega,pa,pb,hab,⟨3, Nat.prime_three, by omega, by omega⟩,hq⟩
  · exact odd_case lo hi ho

/-- Failure of a smaller bound is certified without imposing either gap condition. -/
def noPair (q : ℕ) : ℕ → Bool
  | 0 => true
  | t+1 => decide (¬((t+1).Prime ∧ (q-1-(t+1)).Prime)) && noPair q t

theorem exclude {q t : ℕ} (h : noPair q t = true) : ¬ repr q t := by
  have aux (a : ℕ) (ha : a ≤ t) (hp : a.Prime) : ¬ (q-1-a).Prime := by
    induction t with
    | zero => have := hp.pos; omega
    | succ t ih =>
      rw [noPair, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases Nat.lt_or_eq_of_le ha with hlt | rfl
      · exact ih h.2 (by omega)
      · exact fun hb => h.1 ⟨hp,hb⟩
  rintro ⟨a,b,ha,hp,hb,_,_,hq⟩
  exact aux a ha hp (by rwa [show q-1-a = b by omega])

theorem sharp : repr 993 73 ∧ ¬repr 993 72 ∧ ¬repr 2643 73 := by
  exact ⟨odd_case (by decide) (by decide) (by decide),
    exclude (by decide +kernel), exclude (by decide +kernel)⟩

end SeparatedPrimes

theorem OMA.solution : OMA.R_oeis_a157996_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q lo hi h
  obtain ⟨a,b,_,h'⟩ := SeparatedPrimes.separated (by omega) (by omega) h
  exact ⟨a,b,h'⟩
