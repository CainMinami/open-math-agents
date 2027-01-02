import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R3
import Mathlib

/-
Proof of `ErdosMoser.erdos_moser_conjecture.R3.H1` (Moser 1953 prime-factor-count obstruction).

For any squarefree integer `N ≥ 2` satisfying Moser's Giuga-type congruence
`∀ p ∈ N.primeFactors, p ∣ N / p + 1`:
1. `N ∣ (∑ p ∈ N.primeFactors, N / p) + 1`, hence `1 ≤ (∑ p ∈ N.primeFactors, (1 : ℚ) / p) + 1 / N`.
2. When `m % 16 = 0`, `N = m - 1` is odd and `15 ≤ N`. For `ω(N) ≤ 8`, comparing `N.primeFactors`
   against the first 2, 7, or 8 odd primes gives `∑ 1 / p + 1 / N < 1`, contradicting `1 ≤ ...`.
3. When `m % 16 = 3`, `N = m - 1` is even (`N % 16 = 2`) with `15 ≤ N`. For `ω(N) ≤ 3`, the
   integrality bound forces `N = 2 * q * r` with `1 / 2 + 1 / q + 1 / r + 1 / (2 * q * r) = 1`,
   i.e. `(q - 2) * (r - 2) = 5`, uniquely giving `q = 3, r = 7, N = 42, m = 43`, which
   contradicts `m % 16 = 3`.
-/

open Finset

private lemma prod_primeFactors_eq_of_squarefree {N : ℕ} (hN : N ≠ 0) (hsqf : Squarefree N) :
    ∏ p ∈ N.primeFactors, p = N := by
  have hfac := Nat.prod_factorization_pow_eq_self hN
  rw [Finsupp.prod] at hfac
  have hsupp : N.factorization.support = N.primeFactors := Nat.support_factorization N
  rw [hsupp] at hfac
  have h1 : ∀ p ∈ N.primeFactors, p ^ N.factorization p = p := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
    have hpos : 0 < N.factorization p := Nat.Prime.factorization_pos_of_dvd hp_prime hN hdvd
    have hle1 : N.factorization p ≤ 1 := by
      by_contra hge
      have h2 : 2 ≤ N.factorization p := by omega
      have hsq : p * p ∣ N := by
        rw [← sq]
        exact dvd_trans (Nat.pow_dvd_pow p h2) (Nat.ordProj_dvd N p)
      exact (Nat.squarefree_iff_prime_squarefree.mp hsqf p hp_prime) hsq
    have heq1 : N.factorization p = 1 := by omega
    rw [heq1, pow_one]
  calc ∏ p ∈ N.primeFactors, p = ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
        (Finset.prod_congr rfl h1).symm
    _ = N := hfac

private lemma moser_reciprocal_ge_one {N : ℕ} (hN2 : 2 ≤ N) (hsqf : Squarefree N)
    (hcong : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ N / p + 1) :
    (1 : ℚ) ≤ (∑ p ∈ N.primeFactors, (1 : ℚ) / p) + (1 : ℚ) / N := by
  have hN0 : N ≠ 0 := by omega
  let S : Finset ℕ := N.primeFactors
  let M : ℕ := (∑ p ∈ S, N / p) + 1
  have hprod : ∏ p ∈ S, p = N := prod_primeFactors_eq_of_squarefree hN0 hsqf
  have hdvd_each : ∀ q ∈ S, q ∣ M := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    have hsum_split : M = (∑ p ∈ S.erase q, N / p) + (N / q + 1) := by
      dsimp only [M]
      rw [← Finset.add_sum_erase S (fun p => N / p) hq]
      ring
    rw [hsum_split]
    refine dvd_add ?_ (hcong q hq_prime hq_dvd)
    refine Finset.dvd_sum fun p hp => ?_
    have hpq : p ≠ q := Finset.ne_of_mem_erase hp
    have hpS : p ∈ S := Finset.mem_of_mem_erase hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have hp_dvd : p ∣ N := Nat.dvd_of_mem_primeFactors hpS
    have hcop : q.Coprime p := (Nat.coprime_primes hq_prime hp_prime).mpr hpq.symm
    have hmul : q ∣ p * (N / p) := by rw [Nat.mul_div_cancel' hp_dvd]; exact hq_dvd
    exact hcop.dvd_of_dvd_mul_left hmul
  have hNdvd : N ∣ M := by
    rw [← hprod]
    exact Finset.prod_primes_dvd M (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) hdvd_each
  have hMpos : 0 < M := by dsimp only [M]; omega
  have hNleM : N ≤ M := Nat.le_of_dvd hMpos hNdvd
  have hNpos_q : (0 : ℚ) < N := by exact_mod_cast (by omega : 0 < N)
  have hdiv : ∀ p ∈ S, ((N / p : ℕ) : ℚ) = (N : ℚ) / (p : ℚ) := by
    intro p hp
    have hp_dvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
    have hp_pos : (0 : ℚ) < p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    rw [eq_div_iff hp_pos.ne']
    exact_mod_cast Nat.div_mul_cancel hp_dvd
  have hMq : (M : ℚ) = (N : ℚ) * ((∑ p ∈ S, (1 : ℚ) / p) + (1 : ℚ) / N) := by
    dsimp only [M]
    push_cast
    rw [mul_add, Finset.mul_sum, mul_one_div_cancel hNpos_q.ne']
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hdiv p hp, mul_one_div]
  have hNleMq : (N : ℚ) ≤ (M : ℚ) := by exact_mod_cast hNleM
  rw [hMq] at hNleMq
  nlinarith

private lemma sum_inv_le_of_threshold {S P : Finset ℕ} {B : ℕ} (hB : 0 < B)
    (hcard : S.card ≤ P.card)
    (hP_le : ∀ q ∈ P, 0 < q ∧ q ≤ B)
    (hS_ge : ∀ p ∈ S, p ∉ P → B ≤ p) :
    ∑ p ∈ S, (1 : ℚ) / p ≤ ∑ q ∈ P, (1 : ℚ) / q := by
  let A := S ∩ P
  let S2 := S \ P
  let P2 := P \ S
  have hSsplit : S = A ∪ S2 := by ext x; simp [A, S2]; tauto
  have hPsplit : P = A ∪ P2 := by ext x; simp [A, P2]; tauto
  have hdisjS : Disjoint A S2 := Finset.disjoint_left.mpr fun x hx1 hx2 =>
    (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hdisjP : Disjoint A P2 := Finset.disjoint_left.mpr fun x hx1 hx2 =>
    (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
  have hS2_le_P2 : S2.card ≤ P2.card := by
    have hcS : S.card = A.card + S2.card := by rw [hSsplit, Finset.card_union_of_disjoint hdisjS]
    have hcP : P.card = A.card + P2.card := by rw [hPsplit, Finset.card_union_of_disjoint hdisjP]
    omega
  rw [hSsplit, Finset.sum_union hdisjS, hPsplit, Finset.sum_union hdisjP]
  have hBpos : (0 : ℚ) < B := by exact_mod_cast hB
  have h1 : ∑ p ∈ S2, (1 : ℚ) / p ≤ (S2.card : ℚ) * ((1 : ℚ) / B) := by
    calc ∑ p ∈ S2, (1 : ℚ) / p ≤ ∑ _p ∈ S2, (1 : ℚ) / B := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpB : B ≤ p := hS_ge p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2
          have hpBq : (B : ℚ) ≤ (p : ℚ) := by exact_mod_cast hpB
          exact one_div_le_one_div_of_le hBpos hpBq
      _ = (S2.card : ℚ) * ((1 : ℚ) / B) := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : (P2.card : ℚ) * ((1 : ℚ) / B) ≤ ∑ q ∈ P2, (1 : ℚ) / q := by
    calc (P2.card : ℚ) * ((1 : ℚ) / B) = ∑ _q ∈ P2, (1 : ℚ) / B := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ P2, (1 : ℚ) / q := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hqP := hP_le q (Finset.mem_sdiff.mp hq).1
          have hqpos : (0 : ℚ) < q := by exact_mod_cast hqP.1
          have hqB : (q : ℚ) ≤ (B : ℚ) := by exact_mod_cast hqP.2
          exact one_div_le_one_div_of_le hqpos hqB
  have h3 : (S2.card : ℚ) * ((1 : ℚ) / B) ≤ (P2.card : ℚ) * ((1 : ℚ) / B) := by
    have hcardq : (S2.card : ℚ) ≤ (P2.card : ℚ) := by exact_mod_cast hS2_le_P2
    have hinv_nn : (0 : ℚ) ≤ (1 : ℚ) / B := by positivity
    exact mul_le_mul_of_nonneg_right hcardq hinv_nn
  exact add_le_add (le_refl _) (le_trans h1 (le_trans h3 h2))

private lemma odd_prime_ge_of_notMem_2 {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hnot : p ∉ ({3, 5} : Finset ℕ)) : 7 ≤ p := by
  by_contra hlt
  have h2 := hp.two_le
  interval_cases p <;> (try norm_num at hp) <;> simp at hnot hodd

private lemma odd_prime_ge_of_notMem_7 {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hnot : p ∉ ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ)) : 23 ≤ p := by
  by_contra hlt
  have h2 := hp.two_le
  interval_cases p <;> (try norm_num at hp) <;> simp at hnot hodd

private lemma odd_prime_ge_of_notMem_8 {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hnot : p ∉ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ)) : 29 ≤ p := by
  by_contra hlt
  have h2 := hp.two_le
  interval_cases p <;> (try norm_num at hp) <;> simp at hnot hodd

theorem OMA.solution : OMA.R_ErdosMoser_erdos_moser_conjecture_R3.H1 := by
  intro k m _ _ hm16 _ hsqf hsub hpf _
  let N : ℕ := m - 1
  have hN15 : 15 ≤ N := by omega
  have hN0 : N ≠ 0 := by omega
  have hrec := moser_reciprocal_ge_one (N := N) (by omega) hsqf (fun p hp hd => (hsub p hp hd).2)
  have hprod : ∏ p ∈ N.primeFactors, p = N := prod_primeFactors_eq_of_squarefree hN0 hsqf
  rcases hpf with ⟨hm0, hcard8⟩ | ⟨hm3, hcard3⟩
  · -- Case 1: `m % 16 = 0`, so `N = m - 1` is odd and `N.primeFactors.card ≤ 8`
    change N.primeFactors.card ≤ 8 at hcard8
    have hodd_p : ∀ p ∈ N.primeFactors, p ≠ 2 := by
      intro p hp h2
      subst h2
      have hd : 2 ∣ N := Nat.dvd_of_mem_primeFactors hp
      omega
    have hge3_p : ∀ p ∈ N.primeFactors, 3 ≤ p := by
      intro p hp
      have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
      have hne := hodd_p p hp
      omega
    have hpow3 : 3 ^ N.primeFactors.card ≤ N := by
      calc 3 ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, 3 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ N.primeFactors, p := Finset.prod_le_prod' fun p hp => hge3_p p hp
        _ = N := hprod
    by_cases hc2 : N.primeFactors.card ≤ 2
    · have hsum : ∑ p ∈ N.primeFactors, (1 : ℚ) / p ≤
          ∑ q ∈ ({3, 5} : Finset ℕ), (1 : ℚ) / q := by
        refine sum_inv_le_of_threshold (B := 7) (by omega) (by simpa using hc2) ?_ ?_
        · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> omega
        · intro p hp hnot
          exact odd_prime_ge_of_notMem_2 (Nat.prime_of_mem_primeFactors hp) (hodd_p p hp) hnot
      have hval : ∑ q ∈ ({3, 5} : Finset ℕ), (1 : ℚ) / q = 8 / 15 := by norm_num
      have hNinv : (1 : ℚ) / N ≤ 1 / 15 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN15)
      linarith
    · by_cases hc7 : N.primeFactors.card ≤ 7
      · have hsum : ∑ p ∈ N.primeFactors, (1 : ℚ) / p ≤
            ∑ q ∈ ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ), (1 : ℚ) / q := by
          refine sum_inv_le_of_threshold (B := 23) (by omega) (by simpa using hc7) ?_ ?_
          · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          · intro p hp hnot
            exact odd_prime_ge_of_notMem_7 (Nat.prime_of_mem_primeFactors hp) (hodd_p p hp) hnot
        have hN27 : 27 ≤ N := by
          have : 3 ^ 3 ≤ 3 ^ N.primeFactors.card := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hNinv : (1 : ℚ) / N ≤ 1 / 27 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN27)
        have hnum : (∑ q ∈ ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ), (1 : ℚ) / q) + 1 / 27 < 1 := by
          norm_num
        linarith
      · have hc8 : N.primeFactors.card = 8 := by omega
        have hsum : ∑ p ∈ N.primeFactors, (1 : ℚ) / p ≤
            ∑ q ∈ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (1 : ℚ) / q := by
          refine sum_inv_le_of_threshold (B := 29) (by omega) (by simp [hc8]) ?_ ?_
          · intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          · intro p hp hnot
            exact odd_prime_ge_of_notMem_8 (Nat.prime_of_mem_primeFactors hp) (hodd_p p hp) hnot
        have hN6561 : 6561 ≤ N := by
          rw [hc8] at hpow3
          omega
        have hNinv : (1 : ℚ) / N ≤ 1 / 6561 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN6561)
        have hnum : (∑ q ∈ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (1 : ℚ) / q) +
            1 / 6561 < 1 := by
          norm_num
        linarith
  · -- Case 2: `m % 16 = 3`, so `N = m - 1` is even (`2 ∈ N.primeFactors`) and `N.primeFactors.card ≤ 3`
    change N.primeFactors.card ≤ 3 at hcard3
    have h2mem : 2 ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, hN0⟩
    let T := N.primeFactors.erase 2
    have hTcard : T.card ≤ 2 := by
      change (N.primeFactors.erase 2).card ≤ 2
      rw [Finset.card_erase_of_mem h2mem]
      omega
    have hTprod : 2 * ∏ p ∈ T, p = N := by
      have hsplit := Finset.mul_prod_erase N.primeFactors (fun p => p) h2mem
      exact hsplit.trans hprod
    have hT_ge3 : ∀ p ∈ T, 3 ≤ p := by
      intro p hp
      have hne2 : p ≠ 2 := Finset.ne_of_mem_erase hp
      have h2 := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).two_le
      omega
    by_cases hT0 : T.card = 0
    · have hTe : T = ∅ := Finset.card_eq_zero.mp hT0
      rw [hTe, Finset.prod_empty, mul_one] at hTprod
      omega
    · by_cases hT1 : T.card = 1
      · obtain ⟨q, hTq⟩ := Finset.card_eq_one.mp hT1
        rw [hTq, Finset.prod_singleton] at hTprod
        have hqT : q ∈ T := by rw [hTq]; simp
        have hqmem : q ∈ N.primeFactors := Finset.mem_of_mem_erase hqT
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hqmem
        have hq_dvd : q ∣ N := Nat.dvd_of_mem_primeFactors hqmem
        have hq_cong : q ∣ N / q + 1 := (hsub q hq_prime hq_dvd).2
        have hdiv_eq : N / q = 2 := by
          rw [← hTprod, Nat.mul_div_cancel _ hq_prime.pos]
        rw [hdiv_eq] at hq_cong
        have hqle : q ≤ 3 := Nat.le_of_dvd (by omega) hq_cong
        omega
      · have hT2 : T.card = 2 := by omega
        obtain ⟨q, r, hqr, hTqr⟩ := Finset.card_eq_two.mp hT2
        have hqT : q ∈ T := by rw [hTqr]; simp
        have hrT : r ∈ T := by rw [hTqr]; simp
        have hq3 : 3 ≤ q := hT_ge3 q hqT
        have hr3 : 3 ≤ r := hT_ge3 r hrT
        have hN_eq : N = 2 * q * r := by
          rw [← hTprod, hTqr, Finset.prod_pair hqr]; ring
        have hsum_eq : ∑ p ∈ N.primeFactors, (1 : ℚ) / p = 1 / 2 + 1 / q + 1 / r := by
          rw [← Finset.add_sum_erase N.primeFactors (fun p => (1 : ℚ) / p) h2mem]
          change (1 : ℚ) / 2 + ∑ p ∈ T, (1 : ℚ) / p = _
          rw [hTqr, Finset.sum_pair hqr]
          ring
        rw [hsum_eq, hN_eq] at hrec
        have hqpos : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
        have hrpos : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
        have hmul_rec : (2 : ℚ) * q * r ≤ q * r + 2 * r + 2 * q + 1 := by
          have h2qr : (0 : ℚ) < 2 * q * r := by positivity
          have h1 := mul_le_mul_of_nonneg_left hrec h2qr.le
          have h2 : (2 : ℚ) * q * r * (1 / 2 + 1 / q + 1 / r + 1 / ((2 * q * r : ℕ) : ℚ)) =
              q * r + 2 * r + 2 * q + 1 := by
            push_cast
            field_simp [hqpos.ne', hrpos.ne']
          linarith
        have hnat_ineq : q * r ≤ 2 * q + 2 * r + 1 := by
          have : (q : ℚ) * r ≤ 2 * q + 2 * r + 1 := by linarith
          exact_mod_cast this
        have hfac : (q - 2) * (r - 2) ≤ 5 := by
          zify [show 2 ≤ q by omega, show 2 ≤ r by omega]
          have : ((q : ℤ) * r) ≤ 2 * q + 2 * r + 1 := by exact_mod_cast hnat_ineq
          nlinarith
        have hq_le7 : q ≤ 7 := by nlinarith
        have hr_le7 : r ≤ 7 := by nlinarith
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hqT)
        have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hrT)
        interval_cases q <;> interval_cases r <;>
          (try norm_num at hq_prime) <;> (try norm_num at hr_prime) <;>
          (try exact (hqr rfl).elim) <;> omega
