import OMAReductions.R_oeis_a114888_R1_H1_R2_H1_R1
import Mathlib

open ArithmeticFunction Finset OMA.S_oeis_a114888
open scoped ArithmeticFunction.sigma

private theorem rankD (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ Odd p)
    (m : ℕ) (hm : ∀ p ∈ s, p ≤ m) : 3*s.card ≤ m+2 := by
  have hg : ∀ p ∈ s, 3 ≤ p ∧ (p=3 ∨ p%6=1 ∨ p%6=5) := by
    intro p hp
    obtain ⟨h1,h2⟩ := hs p hp
    have := h1.two_le
    have he := Nat.odd_iff.mp h2
    by_cases hd : 3 ∣ p
    · have := (Nat.dvd_prime h1).mp hd
      omega
    omega
  have hc : s.card ≤ (range ((m+2)/3)).card := by
    apply card_le_card_of_injOn (fun p => (p+2)/3-1)
    · intro p hp
      apply mem_range.mpr
      dsimp
      have := (hg p hp).1
      have := hm p hp
      omega
    · intro p hp q hq h
      have hp' := hg p hp
      have hq' := hg q hq
      dsimp at h
      omega
  rw [card_range] at hc
  omega

private theorem cubeStepD (p r : ℕ) (hp : 3 ≤ p) (hr : 0 < r)
    (hpr : 3*(r+1) ≤ p+2) :
    (3*r-1)*p^3 ≤ (3*(r+1)-1)*(p-1)^3 := by
  obtain ⟨a,ha⟩ : ∃ a, p = a+3 := ⟨p-3,by omega⟩
  subst p
  rw [show a+3-1 = a+2 by omega,show 3*(r+1)-1 = 3*r-1+3 by omega]
  have h : 3*r-1 ≤ a+1 := by omega
  have h2 := Nat.mul_le_mul_right (3*a^2+15*a+19) h
  nlinarith

private theorem prodD (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ Odd p)
    (hne : s.Nonempty) :
    16*(∏ p ∈ s, p)^3 ≤ 27*(3*s.card-1)*(∏ p ∈ s, (p-1))^3 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let p := s.max' hne
    have hp : p ∈ s := max'_mem _ _
    have hpr := (hs p hp).1.two_le
    have hop := Nat.odd_iff.mp (hs p hp).2
    have h3 : 3 ≤ p := by omega
    have hr := rankD s hs p (fun _ h => le_max' _ _ h)
    have he := card_erase_add_one hp
    rw [← prod_erase_mul _ _ hp,← prod_erase_mul _ (fun x => x-1) hp,← he,mul_pow,mul_pow]
    by_cases hne' : (s.erase p).Nonempty
    · have hi := ih _ (erase_ssubset hp) (fun x hx => hs x (mem_of_mem_erase hx)) hne'
      have hl := cubeStepD p (s.erase p).card h3 (card_pos.mpr hne') (by omega)
      calc
        _ = 16*(∏ i ∈ s.erase p, i)^3*p^3 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hi
        _ = 27 * (∏ i ∈ s.erase p, (i-1))^3 * ((3*(s.erase p).card-1)*p^3) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hl
        _ = _ := by ring
    · rw [not_nonempty_iff_eq_empty.mp hne']
      simp only [prod_empty,card_empty,one_pow,one_mul]
      have hj := Nat.pow_le_pow_left (show 2*p ≤ 3*(p-1) by omega) 3
      norm_num
      nlinarith

private theorem abundanceD (n k : ℕ) (hn : 1 < n) (ho : Odd n) (hk : σ 1 n = k*n) :
    16*k^3 ≤ 27*(3*n.primeFactors.card-1) := by
  have hn0 : n ≠ 0 := by omega
  have hs : ∀ p ∈ n.primeFactors, p.Prime ∧ Odd p := by
    intro p h
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
    exact ⟨hp,ho.of_dvd_nat hd⟩
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hne : n.primeFactors.Nonempty := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpd,hn0⟩⟩
  have hprod := prodD n.primeFactors hs hne
  have hd : 0 < ∏ p ∈ n.primeFactors, (p-1) :=
    prod_pos fun p h => Nat.sub_pos_of_lt (hs p h).1.one_lt
  have hle : k*(∏ p ∈ n.primeFactors, (p-1)) ≤ ∏ p ∈ n.primeFactors, p := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.zero_lt_of_lt hn)
    rw [mul_right_comm k,← hk]
    have he : σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p^n.factorization p) :=
      isMultiplicative_sigma.multiplicative_factorization _ hn0
    rw [he,← prod_mul_distrib]
    refine le_trans ?_ (congrArg (fun t => (∏ p ∈ n.primeFactors, p)*t)
      (Nat.prod_primeFactors_pow_factorization hn0).symm).le
    rw [← prod_mul_distrib]
    apply prod_le_prod' (s := n.primeFactors)
    intro a ha
    have ha' := (hs a ha).1
    have hg := geom_sum_mul_add (a-1) (n.factorization a+1)
    rw [Nat.sub_add_cancel ha'.one_lt.le,pow_succ,mul_comm _ a] at hg
    rw [sigma_one_apply_prime_pow ha']
    exact (Nat.le_succ _).trans hg.le
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hd 3)
  rw [mul_assoc,← mul_pow]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 3)).trans hprod

theorem OMA.solution : OMA.R_oeis_a114888_R1_H1_R2_H1_R1.H2 := abundanceD
