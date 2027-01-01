import OMAReductions.R_oeis_a212490_R1_H2_R1
import Mathlib

open ArithmeticFunction

private lemma sigRes (p : ℕ) (hp : p.Prime) (ho : Odd p) (k : ℕ) :
    sigma 1 (p^k) % 4 = if p%4 = 1 then (k+1)%4 else (k+1)%2 := by
  rw [sigma_apply_prime_pow hp]
  simp only [mul_one]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ', ← Finset.mul_sum, pow_zero]
    rw [Nat.add_mod, Nat.mul_mod, ih]
    have hh := Nat.odd_iff.mp ho
    split
    · rename_i hr
      rw [hr]
      omega
    · rw [show p%4 = 3 by omega]
      have hlt : (k+1)%2 < 2 := Nat.mod_lt _ (by decide)
      interval_cases hh : (k+1)%2 <;> omega

private lemma productResidue (a b : ℕ) (h : a*b%4 = 2) :
    a%4 = 2 ∧ Odd b ∨ b%4 = 2 ∧ Odd a := by
  rw [Nat.mul_mod] at h
  rw [Nat.odd_iff,Nat.odd_iff]
  have ha : a%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases hh : a%4 <;> omega

private def EulerForm (n : ℕ) : Prop :=
  ∃ p k m : ℕ, p.Prime ∧ p%4 = 1 ∧ p.Coprime m ∧ n = p^(4*k+1)*m^2

private lemma extendForm {a b : ℕ} (hc : a.Coprime b)
    (ha : EulerForm a) (hb : ∃ y : ℕ, b = y^2) : EulerForm (a*b) := by
  obtain ⟨p,k,m,hp,hr,hpm,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  have hd : p ∣ p^(4*k+1)*m^2 :=
    dvd_mul_of_dvd_left (dvd_pow_self p (by omega : 4*k+1 ≠ 0)) _
  have hpy := (hc.of_dvd_left hd).of_dvd_right (dvd_pow_self y (by decide : 2 ≠ 0))
  exact ⟨p,k,m*y,hp,hr,hpm.mul_right hpy,by ring⟩

private lemma shapes (n : ℕ) (ho : Odd n) :
    (Odd (sigma 1 n) → ∃ y : ℕ, n = y^2) ∧
    (sigma 1 n % 4 = 2 → EulerForm n) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp at ho
  | one => simp; exact ⟨1,rfl⟩
  | prime_pow p k hp hk =>
    have hop := (Nat.odd_pow_iff hk.ne').mp ho
    have hr := sigRes p hp hop k
    constructor
    · intro h
      rw [Nat.odd_iff] at h
      have he : k = 2*(k/2) := by split at hr <;> omega
      exact ⟨p^(k/2),by rw [← pow_mul, show k/2*2 = k by omega]⟩
    · intro h
      have ht : p%4 = 1 ∧ k = 4*(k/4)+1 := by split at hr <;> omega
      exact ⟨p,k/4,1,hp,ht.1,by simp,by rw [one_pow,mul_one,← ht.2]⟩
  | coprime a b _ _ hc iha ihb =>
    obtain ⟨ha,hb⟩ := Nat.odd_mul.mp ho
    rw [isMultiplicative_sigma.map_mul_of_coprime hc]
    constructor
    · intro h
      obtain ⟨hu,hv⟩ := Nat.odd_mul.mp h
      obtain ⟨x,hx⟩ := (iha ha).1 hu
      obtain ⟨y,hy⟩ := (ihb hb).1 hv
      exact ⟨x*y,by rw [hx,hy,mul_pow]⟩
    · intro h
      rcases productResidue _ _ h with ⟨hu,hv⟩ | ⟨hv,hu⟩
      · exact extendForm hc ((iha ha).2 hu) ((ihb hb).1 hv)
      · rw [mul_comm]
        exact extendForm hc.symm ((ihb hb).2 hv) ((iha ha).1 hu)

private lemma oddPerfectShape (n : ℕ) (h : n.Perfect) (ho : Odd n) : EulerForm n := by
  have hpos : 0 < n := by have := Nat.odd_iff.mp ho; omega
  apply (shapes n ho).2
  rw [sigma_one_apply, (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp h]
  have := Nat.odd_iff.mp ho
  omega

theorem OMA.solution : OMA.R_oeis_a212490_R1_H2_R1.H1 := oddPerfectShape
