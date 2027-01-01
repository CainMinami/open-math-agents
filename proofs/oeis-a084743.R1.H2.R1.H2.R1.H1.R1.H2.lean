import OMAReductions.R_oeis_a084743_R1_H2_R1_H2_R1_H1_R1
import Mathlib

private def pm (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | t+1, a, d =>
    if d = 0 then 1 else
      (pm n t (a*a%n) (d/2) * (if d%2=1 then a else 1)) % n

private lemma pm_spec (n t a d : ℕ) (hd : d < 2^t) :
    (pm n t a d : ZMod n) = (a : ZMod n)^d := by
  induction t generalizing a d with
  | zero =>
    have : d = 0 := by simpa using hd
    simp [this,pm]
  | succ t ih =>
    rw [pow_succ] at hd
    by_cases hz : d = 0
    · simp [hz,pm]
    rw [pm, if_neg hz, ZMod.natCast_mod, Nat.cast_mul, ih _ _ (by omega),
        ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul]
    split
    · rw [← pow_succ, show 2*(d/2)+1 = d by omega]
    · rw [Nat.cast_one,mul_one,show 2*(d/2) = d by omega]

private lemma by_order (n t a : ℕ) (l : List ℕ)
    (lo : 1 < n) (bd : n < 2^t)
    (f : l.prod = n-1) (p : ∀ q ∈ l, Nat.Prime q)
    (e : pm n t a (n-1) = 1)
    (go : ∀ q ∈ l, pm n t a ((n-1)/q) % n ≠ 1) : Nat.Prime n := by
  apply lucas_primality n (a : ZMod n)
  · rw [← pm_spec n t a _ (by omega),e,Nat.cast_one]
  intro q hq dv eq
  rw [← f] at dv
  obtain ⟨u,hu,d⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp dv
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (p _ hu)).mp d
  have le := Nat.div_le_self (n-1) q
  rw [← pm_spec n t a _ (by omega),← Nat.cast_one (R := ZMod n),
    ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt lo] at eq
  exact go _ hu eq


set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a084743_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro prime
  refine by_order (8^101+101) 304 6 [2,2,3,3,452674661407663574726321264090972924678104087481319166808031210967640288836297045818532753]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact Nat.prime_three
    · exact prime
  · decide +kernel
