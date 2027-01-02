import OMAReductions.R_oeis_a341685_R1_H1_R1_H1_R1
import Mathlib

open Finset Polynomial

private theorem simpleD (S : ℕ → ℤ) (P : ℤ[X]) (hne : P ≠ 0)
    (hz : ∀ n : ℕ, (3:ℤ)^n ∣ P.eval (S n)) :
    ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.natDegree ≤ P.natDegree ∧
      (∀ n : ℕ, (3:ℤ)^n ∣ Q.eval (S n)) ∧ ∃ n : ℕ, ¬ (3:ℤ)^n ∣ (derivative Q).eval (S n) := by
  classical
  let good := fun k : ℕ => ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.natDegree = k ∧
    ∀ n : ℕ, (3:ℤ)^n ∣ Q.eval (S n)
  have g : good P.natDegree := ⟨P,hne,rfl,hz⟩
  have hg : ∃ k, good k := ⟨_,g⟩
  obtain ⟨Q,hq,hd,hv⟩ := Nat.find_spec hg
  refine ⟨Q,hq,hd.le.trans (Nat.find_min' hg g),hv,?_⟩
  have hd0 : Q.natDegree ≠ 0 := by
    intro he
    let a := Q.coeff 0
    have ha : a ≠ 0 := by
      intro hh
      apply hq
      rw [eq_C_of_natDegree_eq_zero he,show Q.coeff 0 = 0 from hh,map_zero]
    have dv := hv a.natAbs
    rw [eq_C_of_natDegree_eq_zero he,eval_C] at dv
    have aux : 3^a.natAbs ∣ a.natAbs := by
      simpa only [Int.natAbs_pow,show (3:ℤ).natAbs = 3 from rfl] using
        Int.natAbs_dvd_natAbs.mpr dv
    exact (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) aux))
      ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide) _))
  by_contra! hc
  have hd' := natDegree_derivative_lt hd0
  rw [hd] at hd'
  exact Nat.find_min hg hd' ⟨_,mt derivative_eq_zero.mp hd0,rfl,hc⟩

private theorem normalizedD (S : ℕ → ℤ) (V : ℕ → ℕ)
    (ht : ∀ m N : ℕ, m < N → m ≤ V m ∧
      ∃ u : ℤ, ¬ (3:ℤ) ∣ u ∧ S N = S m + 3^(V m)*u)
    (htay : ∀ (P : ℤ[X]) (x h : ℤ), ∃ y : ℤ,
      P.eval (x+h) = P.eval x + h*(derivative P).eval x + h^2*y)
    (P : ℤ[X]) (hp : P ≠ 0) (hdeg : P.natDegree ≤ 10)
    (hval : ∀ n : ℕ, (3:ℤ)^n ∣ P.eval (S n)) :
    ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.natDegree ≤ 10 ∧ ∃ e : ℕ, ∀ m : ℕ, e < m →
      (3:ℤ)^(V m + e) ∣ Q.eval (S m) ∧ ¬ (3:ℤ)^(V m + e + 1) ∣ Q.eval (S m) := by
  classical
  obtain ⟨Q,hq,hd,hv,hw⟩ := simpleD S P hp hval
  have hcong : ∀ i j : ℕ, i ≤ j → ((3:ℤ)^i ∣ (derivative Q).eval (S j) ↔
      (3:ℤ)^i ∣ (derivative Q).eval (S i)) := by
    intro i j hij
    rcases hij.eq_or_lt with rfl|hij
    · rfl
    obtain ⟨hl,u,_,hu⟩ := ht i j hij
    obtain ⟨y,hy⟩ := htay (derivative Q) (S i) (3^(V i)*u)
    have h1 : (3:ℤ)^i ∣ 3^(V i)*u := dvd_mul_of_dvd_left (pow_dvd_pow _ hl) _
    rw [hu,hy,pow_two,dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _),
      dvd_add_left (dvd_mul_of_dvd_left h1 _)]
  have hw' := Nat.find_spec hw
  have hn : Nat.find hw ≠ 0 := by
    intro h
    rw [h,pow_zero] at hw'
    exact hw' (one_dvd _)
  obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hlo := not_not.mp (Nat.find_min hw (m := e) (by omega))
  rw [he] at hw'
  refine ⟨Q,hq,hd.trans hdeg,e,?_⟩
  intro m hm
  have hld := (hcong e m hm.le).mpr hlo
  have hnd := mt (hcong (e+1) m hm).mp hw'
  obtain ⟨z,hz⟩ := hld
  have hz3 : ¬ (3:ℤ) ∣ z := by
    intro h
    apply hnd
    rw [hz,pow_succ]
    exact mul_dvd_mul_left _ h
  have hle := (ht m (m+1) (by omega)).1
  obtain ⟨_,u,hu,hs⟩ := ht m (V m + e + 1) (by omega)
  obtain ⟨y,hy⟩ := htay Q (S m) (3^(V m)*u)
  have hdv := hv (V m + e + 1)
  rw [hs,hy,hz,show (3:ℤ)^V m*u*(3^e*z) = 3^(V m+e)*(u*z) by rw [pow_add]; ring] at hdv
  have ht2 : (3:ℤ)^(V m+e+1) ∣ (3^(V m)*u)^2*y := by
    rw [mul_pow,← pow_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  have hlin := (dvd_add_left ht2).mp hdv
  constructor
  · exact (dvd_add_left (dvd_mul_right _ (u*z))).mp ((pow_dvd_pow (3:ℤ)
      (Nat.le_succ (V m+e))).trans hlin)
  · intro h
    have hu3 := (dvd_add_right h).mp hlin
    rw [pow_succ,mul_dvd_mul_iff_left (by positivity)] at hu3
    have hp3 : Prime (3:ℤ) := by norm_num
    exact (hp3.dvd_mul.mp hu3).elim hu hz3

theorem OMA.solution : OMA.R_oeis_a341685_R1_H1_R1_H1_R1.H3 := normalizedD
