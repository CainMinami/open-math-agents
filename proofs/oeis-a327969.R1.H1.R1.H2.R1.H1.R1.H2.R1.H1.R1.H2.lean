import OMAReductions.R_oeis_a327969_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a327969 Finset

private lemma clean (f i j n : ℕ) (lt : i < j) :
    (Nat.nth Nat.Prime i).Coprime (expAux f j n) := by
  induction f generalizing j n with
  | zero => simp [expAux]
  | succ f ih =>
    rw [expAux]
    apply Nat.coprime_mul_iff_right.mpr
    refine ⟨?_,ih (j+1) _ (by omega)⟩
    have ne := Nat.ne_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime lt)
    exact ((Nat.coprime_primes (Nat.prime_nth_prime i)
      (Nat.prime_nth_prime j)).mpr ne).pow_right _

private def recovers (i x u : ℕ) : Prop :=
  ∀ f n, n ≤ f → expAux f i n = x → n = u

private lemma digit (i p d y v : ℕ) (e : Nat.nth Nat.Prime i = p)
    (hy : ¬ p ∣ y) (big : 1 < p^d*y) (tail : recovers (i+1) y v) :
    recovers i (p^d*y) (d+p*v) := by
  have hp : p.Prime := e ▸ Nat.prime_nth_prime i
  intro f n lt h
  cases f with
  | zero => rw [expAux] at h; omega
  | succ f =>
    rw [expAux,e] at h
    set z := expAux f (i+1) (n/p) with hz
    have hn : ¬ p ∣ z := hp.coprime_iff_not_dvd.mp (by
      rw [hz,← e]
      exact clean _ _ _ _ (by omega))
    have hz0 : z ≠ 0 := fun he => hn (he.symm ▸ dvd_zero p)
    have hy0 : y ≠ 0 := fun he => hy (he.symm ▸ dvd_zero p)
    have hd := congrArg (fun a : ℕ => a.factorization p) h
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hz0,
      Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hy0,
      Finsupp.add_apply,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hn,Nat.factorization_eq_zero_of_not_dvd hy,
      hp.factorization_pow,hp.factorization_pow,Finsupp.single_eq_same,
      Finsupp.single_eq_same,add_zero,add_zero] at hd
    rw [hd] at h
    have hq := Nat.mul_left_cancel (pow_pos hp.pos d) h
    have b : n/p ≤ f := by
      by_cases hn0 : n = 0
      · subst n
        simp
      have := Nat.div_lt_self (by omega : 0 < n) hp.one_lt
      omega
    have dv := tail f (n/p) b hq
    rw [← dv,← hd,add_comm,Nat.div_add_mod]

private lemma terminal (i : ℕ) : recovers i 1 0 := by
  intro f n lt h
  induction f generalizing i n with
  | zero => omega
  | succ f ih =>
    rw [expAux] at h
    let p := Nat.nth Nat.Prime i
    have hp : p.Prime := Nat.prime_nth_prime i
    have hv : p^(n%p) = 1 := Nat.eq_one_of_dvd_one ⟨_,h.symm⟩
    rw [hv,one_mul] at h
    have rem := (Nat.pow_eq_one.mp hv).resolve_left hp.ne_one
    by_contra hn
    have sm := Nat.div_lt_self (by omega : 0 < n) hp.one_lt
    have dv := ih (i+1) (n/p) (by omega) h
    have a := Nat.div_add_mod n p
    rw [dv,rem] at a
    omega

private lemma primeAt (i p : ℕ) (c : Nat.count Nat.Prime p = i) (h : p.Prime) :
    Nat.nth Nat.Prime i = p := by
  rw [← c]
  exact Nat.nth_count h

theorem OMA.solution : OMA.R_oeis_a327969_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro n hn
  have t23 := terminal 23
  have t22 : recovers 22 83 1 :=
    digit 22 83 1 1 0 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t23
  have t21 : recovers 21 83 79 :=
    digit 21 79 0 83 1 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t22
  have t20 : recovers 20 83 5767 :=
    digit 20 73 0 83 79 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t21
  have t19 : recovers 19 83 409457 :=
    digit 19 71 0 83 5767 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t20
  have t18 : recovers 18 83 27433619 :=
    digit 18 67 0 83 409457 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t19
  have t17 : recovers 17 83 1673450759 :=
    digit 17 61 0 83 27433619 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t18
  have t16 : recovers 16 83 98733594781 :=
    digit 16 59 0 83 1673450759 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t17
  have t15 : recovers 15 83 5232880523393 :=
    digit 15 53 0 83 98733594781 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t16
  have t14 : recovers 14 83 245945384599471 :=
    digit 14 47 0 83 5232880523393 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t15
  have t13 : recovers 13 83 10575651537777253 :=
    digit 13 43 0 83 245945384599471 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t14
  have t12 : recovers 12 83 433601713048867373 :=
    digit 12 41 0 83 10575651537777253 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t13
  have t11 : recovers 11 83 16043263382808092801 :=
    digit 11 37 0 83 433601713048867373 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t12
  have t10 : recovers 10 83 497341164867050876831 :=
    digit 10 31 0 83 16043263382808092801 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t11
  have t9 : recovers 9 83 14422893781144475428099 :=
    digit 9 29 0 83 497341164867050876831 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t10
  have t8 : recovers 8 83 331726556966322934846277 :=
    digit 8 23 0 83 14422893781144475428099 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t9
  have t7 : recovers 7 83 6302804582360135762079263 :=
    digit 7 19 0 83 331726556966322934846277 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t8
  have t6 : recovers 6 83 107147677900122307955347471 :=
    digit 6 17 0 83 6302804582360135762079263 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t7
  have t5 : recovers 5 83 1392919812701590003419517123 :=
    digit 5 13 0 83 107147677900122307955347471 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t6
  have t4 : recovers 4 83 15322117939717490037614688353 :=
    digit 4 11 0 83 1392919812701590003419517123 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t5
  have t3 : recovers 3 83 107254825578022430263302818471 :=
    digit 3 7 0 83 15322117939717490037614688353 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t4
  have t2 : recovers 2 83 536274127890112151316514092355 :=
    digit 2 5 0 83 107254825578022430263302818471 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t3
  have t1 : recovers 1 249 1608822383670336453949542277066 :=
    digit 1 3 1 83 536274127890112151316514092355 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t2
  have t0 : recovers 0 249 3217644767340672907899084554132 :=
    digit 0 2 0 249 1608822383670336453949542277066 (primeAt _ _ (by decide +kernel) (by decide)) (by decide) (by decide) t1
  exact t0 (n+1) n (by omega) hn

