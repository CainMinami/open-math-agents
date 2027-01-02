import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

/-!
For `N ≤ 300` the hypotheses force `N` to be the product of exactly three distinct primes to
positive powers.  Indeed `¬ Squarefree N` gives a prime `t` with `t² ∣ N`; `N ≠ 1`, `N ≠ p^e`,
`N ≠ p^a q^b` and (for four distinct primes) `N ≥ t * rad(N) ≥ 2 * 2·3·5·7 = 420 > 300` leave only
three distinct prime factors.  Then the last hypothesis makes each of the three primes divide both
`S.card` and `T.card`, so their product divides both, its square divides `S.card * T.card = N`, and
`N ≥ (2·3·5)² = 900 > 300`, a contradiction.
-/

namespace SplitSmall

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

private lemma prod_three_primes_ge {Q : Finset ℕ} (hcard : Q.card = 3)
    (hQ : ∀ x ∈ Q, x.Prime) : 30 ≤ ∏ x ∈ Q, x := by
  set e := Q.orderEmbOfFin hcard
  have hprod : ∏ x ∈ Q, x = ∏ i : Fin 3, e i := by
    rw [← Finset.image_orderEmbOfFin_univ Q hcard, Finset.prod_image]
    intro i _ j _ h
    exact e.injective h
  rw [hprod, Fin.prod_univ_three]
  have h0 : 2 ≤ e 0 := (hQ _ (by simp [e])).two_le
  have hgt01 : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 3) < 1)
  have h1 : 3 ≤ e 1 := by omega
  have hgt12 : e 1 < e 2 := e.strictMono (by decide : (1 : Fin 3) < 2)
  have hp2 : (e 2).Prime := hQ _ (by simp [e])
  have hne2 : e 2 ≠ 2 := by omega
  have hodd := hp2.odd_of_ne_two hne2
  have h2 : 5 ≤ e 2 := by
    obtain ⟨u, hu⟩ := hodd
    omega
  have s1 : 2 * 3 ≤ e 0 * e 1 := Nat.mul_le_mul h0 h1
  calc 30 = (2 * 3) * 5 := by norm_num
    _ ≤ (e 0 * e 1) * e 2 := Nat.mul_le_mul s1 h2

private lemma prod_four_primes_ge {Q : Finset ℕ} (hcard : Q.card = 4)
    (hQ : ∀ x ∈ Q, x.Prime) : 210 ≤ ∏ x ∈ Q, x := by
  set e := Q.orderEmbOfFin hcard
  have hprod : ∏ x ∈ Q, x = ∏ i : Fin 4, e i := by
    rw [← Finset.image_orderEmbOfFin_univ Q hcard, Finset.prod_image]
    intro i _ j _ h
    exact e.injective h
  rw [hprod, Fin.prod_univ_four]
  have h0 : 2 ≤ e 0 := (hQ _ (by simp [e])).two_le
  have hgt01 : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 4) < 1)
  have h1 : 3 ≤ e 1 := by omega
  have hgt12 : e 1 < e 2 := e.strictMono (by decide : (1 : Fin 4) < 2)
  have hp2 : (e 2).Prime := hQ _ (by simp [e])
  have hne2 : e 2 ≠ 2 := by omega
  have hodd2 := hp2.odd_of_ne_two hne2
  have h2 : 5 ≤ e 2 := by
    obtain ⟨u, hu⟩ := hodd2
    omega
  have hgt23 : e 2 < e 3 := e.strictMono (by decide : (2 : Fin 4) < 3)
  have hp3 : (e 3).Prime := hQ _ (by simp [e])
  have hne3 : e 3 ≠ 2 := by omega
  have hodd3 := hp3.odd_of_ne_two hne3
  have h3 : 7 ≤ e 3 := by
    obtain ⟨v, hv⟩ := hodd3
    omega
  have s1 : 2 * 3 ≤ e 0 * e 1 := Nat.mul_le_mul h0 h1
  have s2 : 5 * 7 ≤ e 2 * e 3 := Nat.mul_le_mul h2 h3
  have s3 : (2 * 3) * (5 * 7) ≤ (e 0 * e 1) * (e 2 * e 3) := Nat.mul_le_mul s1 s2
  calc 210 = (2 * 3) * (5 * 7) := by norm_num
    _ ≤ (e 0 * e 1) * (e 2 * e 3) := s3
    _ = e 0 * e 1 * e 2 * e 3 := by ring

theorem solve (N : ℕ) (hle : N ≤ 300) [NeZero N] (hN4 : N ≠ 4) (hnsq0 : ¬ Squarefree N)
    (h1 : ∀ p m : ℕ, p.Prime → N ≠ p ^ (m + 1))
    (h2 : ∀ p m a : ℕ, p.Prime → ¬ p ∣ m → 2 < p → N = m * p ^ (a + 1) → ∀ d : ℕ,
      ¬ m ∣ p ^ d + 1)
    (h3 : ∀ q m b : ℕ, q.Prime → ¬ q ∣ m → 2 ≤ b → N = m * q ^ (b + 1) → 2 * q ≤ m)
    (S T : Finset (ZMod N)) (_hdual : IsFormallyDual S T) (_hprimS : IsPrimitive S)
    (_hprimT : IsPrimitive T)
    (hcardST : S.card * T.card = N) (_hcop : ¬ Nat.Coprime S.card T.card)
    (h7 : ∀ m a : ℕ, (¬ 2 ∣ m) → N = m * 2 ^ (a + 1) → (∃ d : ℕ, m ∣ 2 ^ d + 1) →
      a = 1 ∧ 2 ∣ S.card ∧ 2 ∣ T.card)
    (h8 : ∀ y : ZMod N, S.card ∣ T.card ^ 2 * nu S y ∧ (y ≠ 0 → nu S y < S.card))
    (h9 : ∀ y : ZMod N, T.card ∣ S.card ^ 2 * nu T y ∧ (y ≠ 0 → nu T y < T.card))
    (h10 : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y)
    (h11 : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u * y) = nu T y)
    (h12 : ∀ p q a b : ℕ, p.Prime → q.Prime → p < q → N ≠ p ^ (a + 1) * q ^ (b + 1))
    (h13 : ∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p < q → q < r →
      N = p ^ (a + 1) * q ^ (b + 1) * r ^ (c + 1) →
      ((q - 1) * (r - 1) * nu S 1 * T.card ≤ q * r * S.card ∧
        (q - 1) * (r - 1) * nu T 1 * S.card ≤ q * r * T.card ∧
        (∃ l : ℕ, l.Prime ∧ l ∣ S.card ∧ l ∣ T.card ∧ l ^ 3 ∣ N)))
    (h14 : ∀ X ∈ [S, T], ∀ p : ℕ, p.Prime → 2 < p → p ^ 2 ∣ N → p ∣ X.card →
      ∀ i : ℕ, p ∣ (X.filter fun x => x.val % p = i).card)
    (h15 : ∀ p q r k e f : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q < r →
      e ≤ 1 → f ≤ 1 → N ≠ p ^ (k + 1) * q ^ (e + 1) * r ^ (f + 1))
    (h16 : ∀ s t : ℕ, (s = S.card ∧ t = T.card) ∨ (s = T.card ∧ t = S.card) →
      ∀ (q r E k D H : ℕ), q.Prime → r.Prime → q ∣ N → r ∣ N → 1 < E → E ∣ (q * r) ^ k →
        E ∣ t → E.Coprime s → s.gcd (t ^ 2) = D * H ^ 2 → Squarefree D → E * N.totient < H * N)
    (h17 : ∀ p q r l i j k m : ℕ, p.Prime → q.Prime → r.Prime → l.Prime →
      p < q → q < r → r < l → i ≤ 1 → j ≤ 1 → k ≤ 1 → m ≤ 1 →
      N ≠ p ^ (i + 1) * q ^ (j + 1) * r ^ (k + 1) * l ^ (m + 1))
    (h18 : ∀ p q r e : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
      1 ≤ e → e ≤ 3 → N ≠ p ^ 3 * q ^ 3 * r ^ e)
    (h19 : ∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
      1 ≤ a → 1 ≤ b → 1 ≤ c → N = p ^ a * q ^ b * r ^ c → r ∣ S.card ∧ r ∣ T.card) :
    False := by
  have hN0 : N ≠ 0 := NeZero.ne N
  have hnsq : ∃ x, x.Prime ∧ x * x ∣ N := by
    have := hnsq0
    rw [Nat.squarefree_iff_prime_squarefree] at this
    push_neg at this
    exact this
  obtain ⟨t, htp, ht2⟩ := hnsq
  set P := N.primeFactors with hP
  have hmem : ∀ p ∈ P, p.Prime ∧ p ∣ N := by
    intro p hp
    have hp' : p ∈ N.primeFactors := by rw [← hP]; exact hp
    rw [Nat.mem_primeFactors] at hp'
    exact ⟨hp'.1, hp'.2.1⟩
  have hpe1 : ∀ p ∈ P, 1 ≤ N.factorization p := by
    intro p hp
    exact ((hmem p hp).1).dvd_iff_one_le_factorization hN0 |>.mp (hmem p hp).2
  have hprodN : N = ∏ p ∈ P, p ^ N.factorization p := by
    rw [hP]
    exact Nat.prod_primeFactors_pow_factorization hN0
  have hcard0 : P.card ≠ 0 := by
    intro hc
    have hPe : P = ∅ := Finset.card_eq_zero.mp hc
    have hN1 : N = 1 := by
      rw [hprodN, hPe]
      simp
    rw [hN1] at hnsq0
    exact hnsq0 (isUnit_one.squarefree)
  have hcard1 : P.card ≠ 1 := by
    intro hc
    obtain ⟨p, hPp⟩ := Finset.card_eq_one.mp hc
    have hpm : p ∈ P := by rw [hPp]; simp
    obtain ⟨hpp, -⟩ := hmem p hpm
    have hN : N = p ^ N.factorization p := by
      conv_lhs => rw [hprodN, hPp]
      rw [Finset.prod_singleton]
    have hge := hpe1 p hpm
    have h := h1 p (N.factorization p - 1) hpp
    rw [Nat.sub_add_cancel hge] at h
    exact h hN
  have hcard2 : P.card ≠ 2 := by
    intro hc
    obtain ⟨p, q, hpq, hPp⟩ := Finset.card_eq_two.mp hc
    have hpm : p ∈ P := by rw [hPp]; simp
    have hqm : q ∈ P := by rw [hPp]; simp
    obtain ⟨hpp, -⟩ := hmem p hpm
    obtain ⟨hqp, -⟩ := hmem q hqm
    have hN : N = p ^ N.factorization p * q ^ N.factorization q := by
      conv_lhs => rw [hprodN, hPp]
      rw [Finset.prod_pair hpq]
    have hpe := hpe1 p hpm
    have hqe := hpe1 q hqm
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · have h := h12 p q (N.factorization p - 1) (N.factorization q - 1) hpp hqp hlt
      rw [Nat.sub_add_cancel hpe, Nat.sub_add_cancel hqe] at h
      exact h hN
    · have h := h12 q p (N.factorization q - 1) (N.factorization p - 1) hqp hpp hgt
      rw [Nat.sub_add_cancel hqe, Nat.sub_add_cancel hpe] at h
      have hN' : N = q ^ N.factorization q * p ^ N.factorization p := by
        conv_lhs => rw [hN]
        ring
      exact h hN'
  have hcard3le : P.card ≤ 3 := by
    by_contra hc
    have h4 : 4 ≤ P.card := by omega
    obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq h4
    have hQprime : ∀ x ∈ Q, x.Prime := fun x hx => (hmem x (hQP hx)).1
    have hQ210 : 210 ≤ ∏ x ∈ Q, x := prod_four_primes_ge hQcard hQprime
    have hrad210 : 210 ≤ ∏ x ∈ P, x := by
      have hle' : ∏ x ∈ Q, x ≤ ∏ x ∈ P, x := by
        apply Finset.prod_le_prod_of_subset_of_one_le' hQP
        intro x hx _
        have := (hmem x hx).1.two_le
        omega
      omega
    have hdvd : t ∣ N := (dvd_mul_right t t).trans ht2
    have htmem : t ∈ P := by
      rw [hP]
      exact Nat.mem_primeFactors.mpr ⟨htp, hdvd, hN0⟩
    have hradP : ∏ x ∈ P, x ∣ N := by
      rw [hP]
      exact Nat.prod_primeFactors_dvd N
    have hrad'dvd : ∏ x ∈ P.erase t, x ∣ N :=
      (Finset.prod_dvd_prod_of_subset (P.erase t) P (fun x => x)
        (Finset.erase_subset t P)).trans hradP
    have hcopt : Nat.Coprime (t * t) (∏ x ∈ P.erase t, x) := by
      apply Nat.Coprime.prod_right
      intro x hx
      have hxP : x ∈ P := Finset.mem_of_mem_erase hx
      have hxp : x.Prime := (hmem x hxP).1
      have hne : x ≠ t := (Finset.mem_erase.mp hx).1
      have hc : Nat.Coprime t x := (Nat.coprime_primes htp hxp).mpr (Ne.symm hne)
      simpa [pow_two] using hc.pow_left 2
    have hdvd_prod : t * t * ∏ x ∈ P.erase t, x ∣ N :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd hcopt ht2 hrad'dvd
    have hleN : t * t * ∏ x ∈ P.erase t, x ≤ N :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hdvd_prod
    have hsplit : ∏ x ∈ P, x = t * ∏ x ∈ P.erase t, x :=
      (Finset.mul_prod_erase P (fun x => x) htmem).symm
    have ht2le : 2 ≤ t := htp.two_le
    have hNge : 420 ≤ N := by
      have h1' : 2 * 210 ≤ t * ∏ x ∈ P, x := Nat.mul_le_mul ht2le hrad210
      rw [hsplit] at h1'
      have heq : t * t * ∏ x ∈ P.erase t, x = t * (t * ∏ x ∈ P.erase t, x) := by ring
      rw [heq] at hleN
      omega
    omega
  have hcard3 : P.card = 3 := by omega
  have hcard3' : N.primeFactors.card = 3 := by rw [← hP]; exact hcard3
  obtain ⟨p, q, r, hpq, hpr, hqr, hPpqr⟩ := Finset.card_eq_three.mp hcard3'
  have hpm : p ∈ P := by rw [hP, hPpqr]; simp
  have hqm : q ∈ P := by rw [hP, hPpqr]; simp
  have hrm : r ∈ P := by rw [hP, hPpqr]; simp
  obtain ⟨hpp, -⟩ := hmem p hpm
  obtain ⟨hqp, -⟩ := hmem q hqm
  obtain ⟨hrp, -⟩ := hmem r hrm
  have hN3 : N = p ^ N.factorization p * q ^ N.factorization q * r ^ N.factorization r := by
    conv_lhs => rw [hprodN, hP, hPpqr]
    rw [Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_pair hqr]
    ring
  have hfp := hpe1 p hpm
  have hfq := hpe1 q hqm
  have hfr := hpe1 r hrm
  have hdr : r ∣ S.card ∧ r ∣ T.card :=
    h19 p q r (N.factorization p) (N.factorization q) (N.factorization r)
      hpp hqp hrp hpq hpr hqr hfp hfq hfr hN3
  have hdp : p ∣ S.card ∧ p ∣ T.card :=
    h19 q r p (N.factorization q) (N.factorization r) (N.factorization p)
      hqp hrp hpp hqr hpq.symm hpr.symm hfq hfr hfp (hN3.trans (by ac_rfl))
  have hdq : q ∣ S.card ∧ q ∣ T.card :=
    h19 r p q (N.factorization r) (N.factorization p) (N.factorization q)
      hrp hpp hqp hpr.symm hqr.symm hpq hfr hfp hfq (hN3.trans (by ac_rfl))
  have hc_pq : Nat.Coprime p q := (Nat.coprime_primes hpp hqp).mpr hpq
  have hc_pr : Nat.Coprime p r := (Nat.coprime_primes hpp hrp).mpr hpr
  have hc_qr : Nat.Coprime q r := (Nat.coprime_primes hqp hrp).mpr hqr
  have hc_pqr : Nat.Coprime (p * q) r := hc_pr.mul_left hc_qr
  have hS_dvd : p * q * r ∣ S.card :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hc_pqr
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd hc_pq hdp.1 hdq.1) hdr.1
  have hT_dvd : p * q * r ∣ T.card :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hc_pqr
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd hc_pq hdp.2 hdq.2) hdr.2
  have hN_dvd : (p * q * r) * (p * q * r) ∣ N := by
    have h := Nat.mul_dvd_mul hS_dvd hT_dvd
    rwa [hcardST] at h
  have hleN : (p * q * r) * (p * q * r) ≤ N :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hN_dvd
  have hQcard : ({p, q, r} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.mpr ⟨p, q, r, hpq, hpr, hqr, rfl⟩
  have hQprod : ∏ x ∈ ({p, q, r} : Finset ℕ), x = p * q * r := by
    rw [Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_pair hqr]
    ring
  have h30 : 30 ≤ p * q * r := by
    have h := prod_three_primes_ge hQcard (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hpp
      · exact hqp
      · exact hrp)
    rwa [hQprod] at h
  have h900 : 900 ≤ (p * q * r) * (p * q * r) := by
    calc 900 = 30 * 30 := by norm_num
      _ ≤ (p * q * r) * (p * q * r) := Nat.mul_le_mul h30 h30
  omega

end SplitSmall

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := SplitSmall.solve

