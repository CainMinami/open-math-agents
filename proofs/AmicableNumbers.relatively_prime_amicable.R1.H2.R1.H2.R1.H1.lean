import OMAReductions.R_AmicableNumbers_relatively_prime_amicable_R1_H2_R1_H2_R1

-- Credit: @kumagi
/-! Strengthen the mixed branch of #428700 using its Jacobi obstruction.
If p has exponent e in either odd square, every odd divisor 2t+1 of
e+1 must satisfy 1+t(p+1) ≡ 1 or 3 modulo eight. Thus for p ≡ 3,
for example, every prime factor of e+1 is 1 modulo four. -/

open Finset ArithmeticFunction OMA.R_AmicableNumbers_relatively_prime_amicable_R1_H2_R1_H2_R1
open scoped ArithmeticFunction.sigma

namespace AmicableCore

lemma odd_square_eight {m : ℕ} (ho : Odd m) (hs : IsSquare m) : m % 8 = 1 := by
  obtain ⟨x,rfl⟩ := hs
  have h := Nat.odd_iff.mp (Nat.odd_mul.mp ho).1
  have hh : x%8 = 1 ∨ x%8 = 3 ∨ x%8 = 5 ∨ x%8 = 7 := by omega
  rw [Nat.mul_mod]
  rcases hh with e|e|e|e <;> rw [e]

/-- The complementary divisor eliminates the residue 5 as well as 7. -/
theorem norm_factors {m b : ℕ} (hm : Odd m) (hb : Odd b) (sm : IsSquare m)
    (sb : IsSquare b) (hc : m.Coprime b) {D : ℕ} (hd : D ∣ 2*m+b) :
    D%8 = 1 ∨ D%8 = 3 := by
  have h8 : (2*m+b)%8 = 3 := by
    have := odd_square_eight hm sm
    have := odd_square_eight hb sb
    omega
  have bad (s : ℕ) (hs : s ∣ 2*m+b) : s%8 ≠ 7 := by
    intro h
    have co : m.Coprime (2*m+b) := by
      rw [add_comm, Nat.coprime_add_mul_right_right]
      exact hc
    obtain ⟨x,rfl⟩ := sb
    exact obstruction h sm (co.of_dvd_right hs) (by rwa [add_comm])
  obtain ⟨s,hs⟩ := hd
  have h1 := bad D ⟨s,hs⟩
  have h2 := bad s ⟨D,by rw [hs,mul_comm]⟩
  rw [hs, Nat.mul_mod] at h8
  have hD : Odd D := (Nat.odd_mul.mp (show Odd (D*s) by
    rw [← hs]; exact Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hb; omega))).1
  have h := Nat.odd_iff.mp hD
  by_contra he
  rw [show D%8 = 5 by omega] at h8
  omega

lemma geom_dvd (p : ℕ) {r n : ℕ} (h : r ∣ n) :
    (∑ i ∈ range r, p^i) ∣ ∑ i ∈ range n, p^i := by
  obtain ⟨k,rfl⟩ := h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add]
    apply dvd_add ih
    simp_rw [pow_add]
    rw [← mul_sum]
    exact dvd_mul_left _ _

lemma geom_residue {p : ℕ} (hp : Odd p) (t : ℕ) :
    (∑ i ∈ range (2*t+1), p^i) ≡ 1 + t*(p+1) [MOD 8] := by
  have h : p^2 ≡ 1 [MOD 8] := by
    rw [pow_two]
    exact odd_square_eight (hp.mul hp) ⟨p,rfl⟩
  induction t with
  | zero => simp [Nat.ModEq]
  | succ t ih =>
    have he : p^(2*(t+1)) ≡ 1 [MOD 8] := by
      rw [pow_mul]
      simpa using h.pow (t+1)
    have ho : p^(2*t+1) ≡ p [MOD 8] := by
      rw [pow_succ,pow_mul]
      simpa using (h.pow t).mul_right p
    rw [sum_range_succ, show 2*(t+1) = 2*t+1+1 by omega, sum_range_succ,
      show 1+(t+1)*(p+1) = 1+t*(p+1)+p+1 by ring]
    rw [show 2*(t+1) = 2*t+1+1 by omega] at he
    exact (ih.add ho).add he

theorem exponent_filter {m b n p t : ℕ} (hm : Odd m) (hb : Odd b) (sm : IsSquare m)
    (sb : IsSquare b) (hc : m.Coprime b) (hn : Odd n) (hs : σ 1 n ∣ 2*m+b)
    (hp : p ∈ n.primeFactors) (ht : 2*t+1 ∣ n.factorization p + 1) :
    (1+t*(p+1))%8 = 1 ∨ (1+t*(p+1))%8 = 3 := by
  have h0 : n ≠ 0 := by have := Nat.odd_iff.mp hn; omega
  have ho := Nat.coprime_two_left.mp
    ((Nat.coprime_two_left.mpr hn).of_dvd_right (Nat.dvd_of_mem_primeFactors hp))
  have hd : σ 1 (p ^ n.factorization p) ∣ σ 1 n := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ h0]
    exact dvd_prod_of_mem (fun q => σ 1 (q ^ n.factorization q)) hp
  rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)] at hd
  have h := norm_factors hm hb sm sb hc ((geom_dvd p ht).trans (hd.trans hs))
  rw [← (geom_residue ho t : (∑ i ∈ range (2*t+1), p^i)%8 = (1+t*(p+1))%8)]
  exact h

/-- Sieve on the two odd parts of a coprime mixed pair. -/
theorem sieve {m b : ℕ} (h : IsAmicable (2*m) b) (hc : (2*m).Coprime b) :
    IsSquare m ∧ IsSquare b ∧ b%8 = m%8 ∧
    ∀ n ∈ ({m,b} : Finset ℕ), ∀ p ∈ n.primeFactors, ∀ t : ℕ,
      2*t+1 ∣ n.factorization p + 1 →
      (1+t*(p+1))%8 = 1 ∨ (1+t*(p+1))%8 = 3 := by
  obtain ⟨r,e,hr,sr,sb⟩ := mixed h hc (dvd_mul_right _ _)
  have eq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e
  subst r
  have hb := Nat.coprime_two_left.mp (hc.of_dvd_left (dvd_mul_right 2 m))
  have co := hc.of_dvd_left (dvd_mul_left m 2)
  refine ⟨sr,sb,(odd_square_eight hb sb).trans (odd_square_eight hr sr).symm,?_⟩
  intro n hn p hp t ht
  simp only [mem_insert, mem_singleton] at hn
  rcases hn with rfl|rfl
  · have hd : σ 1 n ∣ 2*n+b := by rw [← h.left,double_sigma hr]; exact dvd_mul_left _ _
    exact exponent_filter hr hb sr sb co hr hd hp ht
  · exact exponent_filter hr hb sr sb co hb (dvd_of_eq h.right) hp ht

/-- Recover the extra square and divisor constraints from the bare sigma equation. -/
theorem mixed_test {m d : ℕ} (hm : Odd m) (he : σ 1 m = m+d)
    (hc : m.Coprime d) (hd : ¬ Odd d) (h3 : ¬3 ∣ m)
    (hs : σ 1 (m+3*d) = 3*(m+d)) :
    IsAmicable (2*m) (m+3*d) ∧ (2*m).Coprime (m+3*d) ∧
    IsSquare m ∧ IsSquare (m+3*d) ∧ 8 ∣ d ∧
    ∀ n ∈ ({m,m+3*d} : Finset ℕ), ∀ p ∈ n.primeFactors, ∀ t : ℕ,
      2*t+1 ∣ n.factorization p + 1 →
      (1+t*(p+1))%8 = 1 ∨ (1+t*(p+1))%8 = 3 := by
  have hb : Odd (m+3*d) := by rw [Nat.odd_iff] at hd hm ⊢; omega
  have co : (2*m).Coprime (m+3*d) := by
    refine (Nat.coprime_two_left.mpr hb).mul_left ?_
    rw [Nat.coprime_self_add_right]
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.mul_right hc
  have ha : IsAmicable (2*m) (m+3*d) := by
    refine ⟨?_,hs.trans (by ring),?_⟩
    · rw [double_sigma hm,he]
      ring
    · have := Nat.odd_iff.mp hb
      omega
  obtain ⟨sm,sb,h8,hf⟩ := sieve ha co
  exact ⟨ha,co,sm,sb,by omega,hf⟩

end AmicableCore

theorem OMA.solution : OMA.R_AmicableNumbers_relatively_prime_amicable_R1_H2_R1_H2_R1.H1 := by
  intro m hm d
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  have he : σ 1 m = m+d := by
    have := OMA.R_AmicableNumbers_relatively_prime_amicable_R1.sigma_ge m (by omega)
    unfold d
    omega
  constructor
  · rintro (⟨b,h,hc,hb⟩|⟨b,h,hc⟩)
    · have eq := Nat.add_left_cancel (h.left.symm.trans he)
      subst b
      rw [if_pos hb]
      exact ⟨hc,h.ne.symm,h.right⟩
    · have eq : b = m+3*d := by
        have e := h.left
        rw [double_sigma ho,he] at e
        omega
      subst b
      have hb := Nat.coprime_two_left.mp (hc.of_dvd_left (dvd_mul_right 2 m))
      have hd : ¬ Odd d := by
        rw [Nat.odd_iff] at hb ho ⊢
        omega
      have co := hc.of_dvd_left (dvd_mul_left m 2)
      rw [Nat.coprime_self_add_right,Nat.coprime_mul_iff_right] at co
      have h3 := Nat.prime_three.coprime_iff_not_dvd.mp co.1.symm
      have hs := h.right.trans (show 2*m+(m+3*d) = 3*(m+d) by ring)
      obtain ⟨_,_,sm,sb,_⟩ := AmicableCore.mixed_test ho he co.2 hd h3 hs
      rw [if_neg hd]
      exact ⟨co.2,h3,sm,sb,hs⟩
  · rintro ⟨hc,h⟩
    split at h
    · next hd => exact Or.inl ⟨d,⟨he,h.2,h.1.symm⟩,hc,hd⟩
    · next hd =>
      obtain ⟨ha,hco,_⟩ := AmicableCore.mixed_test ho he hc hd h.1 h.2.2.2
      exact Or.inr ⟨_,ha,hco⟩
