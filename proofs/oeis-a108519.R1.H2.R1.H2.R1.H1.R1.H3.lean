import OMAReductions.R_oeis_a108519_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Powers with base at most N

If t = floor(N/p) is at least three, p^t divides N! and exceeds
N². For p larger than N/3, use the product of the three consecutive
integers centered at p. Every positive power of p is congruent
to p or p² modulo this product.
-/

private theorem blocks (p t N : ℕ) (hp : 0 < p) (ht : t * p ≤ N) :
    p ^ t ∣ N.factorial := by
  induction t generalizing N with
  | zero => simp
  | succ t ih =>
    apply dvd_trans _ (Nat.factorial_dvd_factorial ht)
    rw [show (t+1)*p = (t*p+(p-1))+1 by rw [Nat.add_mul]; omega, Nat.factorial_succ,
      pow_succ']
    apply Nat.mul_dvd_mul
    · rw [show t*p+(p-1)+1 = (t+1)*p by rw [Nat.add_mul]; omega]
      exact dvd_mul_left p (t+1)
    · exact ih _ (by omega)

private theorem blockBound (t p N : ℕ) (hN : 100 ≤ N) (hp : 2 ≤ p)
    (ht : 3 ≤ t) (hb : N < (t+1)*p) : N ^ 2 < p ^ t := by
  have key : (t+1)^2 < p^(t-2) := by
    by_cases big : 10 ≤ t
    · clear ht hb
      induction t, big using Nat.le_induction with
      | base =>
        exact lt_of_lt_of_le (by decide : (10+1)^2 < 2^(10-2))
          (Nat.pow_le_pow_left hp _)
      | succ t ht ih =>
        rw [show t+1-2 = t-2+1 by omega, pow_succ p (t-2)]
        nlinarith [Nat.mul_le_mul_left (p^(t-2)) hp]
    by_cases he : t = 3
    · subst t
      change 4^2 < p^1
      rw [pow_one]
      omega
    have hp' : 11 ≤ p := by nlinarith
    exact lt_of_lt_of_le (by nlinarith : (t+1)^2 < 11^2)
      ((Nat.pow_le_pow_left hp' _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  calc
    N ^ 2 < ((t+1)*p)^2 := by nlinarith
    _ = (t+1)^2*p^2 := mul_pow _ _ _
    _ < p^(t-2)*p^2 := Nat.mul_lt_mul_of_pos_right key (by positivity)
    _ = p^t := by rw [← pow_add, Nat.sub_add_cancel (by omega)]

private theorem triple (p N : ℕ) (hp : 2 ≤ p) (hle : p < N) :
    p*(p^2-1) ∣ N.factorial := by
  apply dvd_trans _ (Nat.factorial_dvd_factorial (show p+1 ≤ N by omega))
  obtain ⟨u,eu⟩ : ∃ u, p = u+2 := ⟨p-2,by omega⟩
  subst p
  refine ⟨u.factorial, ?_⟩
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
    show (u+2)^2-1 = (u+1)*(u+3) by
      apply Nat.sub_eq_of_eq_add
      ring]
  ring

private theorem residues (p k : ℕ) (hp : 2 ≤ p) (hk : 1 ≤ k) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ p^2 ∧ p^k ≡ b [MOD p*(p^2-1)] := by
  have hpp : p ≤ p^2 := by nlinarith
  have step : p^3 ≡ p [MOD p*(p^2-1)] := by
    symm
    apply (Nat.modEq_iff_dvd' (by nlinarith : p ≤ p^3)).mpr
    rw [pow_succ' p 2, Nat.mul_sub, mul_one]
  have alt : ∀ j : ℕ, 1 ≤ j →
      p^j ≡ p [MOD p*(p^2-1)] ∨ p^j ≡ p^2 [MOD p*(p^2-1)] := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => left; rw [pow_one]
    | succ j hj ihj =>
      rw [pow_succ p j]
      rcases ihj with h | h
      · right; simpa only [sq] using h.mul_right p
      · left
        exact (h.mul_right p).trans (by rw [← pow_succ]; exact step)
  rcases alt k hk with h | h
  · exact ⟨p,by omega,hpp,h⟩
  · exact ⟨p^2,by omega,le_rfl,h⟩

private theorem factLarge (N : ℕ) (hN : 6 ≤ N) : 2*N^2 < N.factorial := by
  induction N, hN using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    nlinarith [Nat.mul_le_mul_left n (show 2*n^2 + 1 ≤ n.factorial from ih)]

set_option maxHeartbeats 650000 in
theorem OMA.solution : OMA.R_oeis_a108519_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro n hn _ hen N p k hp hpN hk hle
  have hN : 100 ≤ N := by
    change 10 ^ 2 ≤ 10 ^ n
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp2 := hp.two_le
  by_contra! h
  let d := N.factorial - p^k
  have hd : p^k + d = N.factorial := by unfold d; omega
  have hu : d ≤ N^2 := by unfold d; omega
  have hl : 0 < d := by
    by_contra! hz
    have he : p^k = N.factorial := by omega
    have only : ∀ a : ℕ, a.Prime → a ≤ N → a = p := by
      intro a ha haN
      apply (Nat.prime_dvd_prime_iff_eq ha hp).mp
      apply ha.dvd_of_dvd_pow (n := k)
      rw [he]
      exact Nat.dvd_factorial ha.pos haN
    have := only 2 Nat.prime_two (by omega)
    have := only 3 Nat.prime_three (by omega)
    omega
  let t := N / p
  by_cases ht : 3 ≤ t
  · have htp : t*p ≤ N := Nat.div_mul_le_self N p
    have htp' : N < (t+1)*p := Nat.lt_mul_of_div_lt (by unfold t; omega) hp.pos
    have lower := blockBound t p N hN hp2 ht htp'
    have larger := factLarge N (by omega)
    have hdv : p^(min k t) ∣ d := by
      apply (Nat.dvd_add_right (pow_dvd_pow p (min_le_left k t))).mp
      rw [hd]
      exact (pow_dvd_pow p (min_le_right k t)).trans (blocks p t N hp.pos htp)
    have hdv' := Nat.le_of_dvd hl hdv
    rcases le_total k t with he | he
    · rw [min_eq_left he] at hdv'; omega
    · rw [min_eq_right he] at hdv'; omega
  have large : N < 3*p := Nat.lt_mul_of_div_lt (show N / p < 3 from lt_of_not_ge ht) hp.pos
  have hlt : p < N := by
    apply lt_of_le_of_ne hpN
    intro e
    have h2 : 2 ∣ N := by
      unfold N
      exact dvd_pow (by decide : 2 ∣ 10) (by omega)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (e.symm ▸ h2 : 2 ∣ p)
    omega
  obtain ⟨b,hb,hb',hmod⟩ := residues p k hp2 (by omega)
  have div : p*(p^2-1) ∣ b+d := by
    apply ((hmod.add_right d).dvd_iff (dvd_refl _)).mp
    rw [hd]
    exact triple p N hp2 hlt
  have hle' := Nat.le_of_dvd (by omega : 0 < b+d) div
  have hgap : N^2 < 9*p^2 := by nlinarith
  rw [Nat.mul_sub, mul_one] at hle'
  have pb := Nat.mul_le_mul_right (p^2) (show 34 ≤ p by omega)
  have pp : p ≤ p^2 := by nlinarith
  omega

