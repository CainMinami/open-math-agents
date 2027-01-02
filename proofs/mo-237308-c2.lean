import OMAStatements.S_mo_237308_c2

-- Problem: mo-237308-c2
-- Upstream: open-math-agents statements/mo-237308-c2.lean (declaration OMA.S_mo_237308_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
We prove all three parts of the segmented Moebius sieve Mertens verifier `checkAll`:
1. Correctness: `sieve a b D` strips all primes `p ≤ D + 1` (setting `(1, 0)` on prime squares),
   so `finish` produces `moebius n` for `1 ≤ n < (D + 1)^2`; `scan` accumulates `mertens n`
   and checks `mertens n ^ 2 ≤ n` across all blocks `k < X / b + 1` covering `[1, X]`.
2. Work bound: harmonic sum `∑_{j < D} (b / (j + 2) + 2) ≤ b * (L + 1) + 2 * D` via dyadic
   grouping yields `(checkAll X).work ≤ 32 * (X + 1) * digits X ^ 2`.
3. Space bound: for `X ≥ (2 ^ (68 * K + 10))^2`, `L = Nat.log 2 D + 1` satisfies
   `K * L * (34 + 2 * (D / L^2)) ≤ D = Nat.sqrt X`.
-/

namespace OMA.P1

open OMA.S_mo_237308_c2

-- ==================== PART 1: CORRECTNESS ====================

private lemma strike_apply_pos {b : ℕ} (a d k : ℕ) (hd : 1 ≤ d) (v : Buffer b) (i : Fin b) :
    strike a d k v i =
      if (a / d + k + 1) * d = a + 1 + i.val then strip d (v i) else v i := by
  unfold strike
  set n := (a / d + k + 1) * d
  have hge : a + 1 ≤ n := by
    have h1 : a < (a / d + 1) * d := by
      have := Nat.div_add_mod a d
      have := Nat.mod_lt a (by omega : 0 < d)
      nlinarith
    have h2 : (a / d + 1) * d ≤ (a / d + k + 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : n - (a + 1) < b
  · rw [dif_pos hlt]
    by_cases heq : n = a + 1 + i.val
    · have hidx : (⟨n - (a + 1), hlt⟩ : Fin b) = i := Fin.ext (by dsimp only; omega)
      rw [if_pos heq, hidx, Function.update_self]
    · have hidx : i ≠ (⟨n - (a + 1), hlt⟩ : Fin b) := by
        intro h; apply heq
        have hv := congr_arg Fin.val h; dsimp only at hv; omega
      rw [if_neg heq, Function.update_of_ne hidx]
  · rw [dif_neg hlt]
    have hne : n ≠ a + 1 + i.val := by
      intro h; apply hlt; have := i.isLt; omega
    rw [if_neg hne]

private lemma sweep_apply {b : ℕ} (a d : ℕ) (hd : 1 ≤ d) (v : Buffer b) (K : ℕ) (i : Fin b) :
    sweep a d v K i =
      if ∃ k < K, (a / d + k + 1) * d = a + 1 + i.val then strip d (v i) else v i := by
  induction K with
  | zero => simp [sweep]
  | succ K ih =>
    unfold sweep
    rw [strike_apply_pos a d K hd, ih]
    by_cases hK : (a / d + K + 1) * d = a + 1 + i.val
    · have hnot : ¬ ∃ k < K, (a / d + k + 1) * d = a + 1 + i.val := by
        rintro ⟨k, hk, heq⟩
        have hlt : (a / d + k + 1) * d < (a / d + K + 1) * d :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      rw [if_pos hK, if_neg hnot, if_pos ⟨K, Nat.lt_succ_self K, hK⟩]
    · rw [if_neg hK]
      have hiff : (∃ k < K, (a / d + k + 1) * d = a + 1 + i.val) ↔
          (∃ k < K + 1, (a / d + k + 1) * d = a + 1 + i.val) := by
        constructor
        · rintro ⟨k, hk, heq⟩; exact ⟨k, by omega, heq⟩
        · rintro ⟨k, hk, heq⟩
          have hne : k ≠ K := fun h => hK (h ▸ heq)
          exact ⟨k, by omega, heq⟩
      by_cases hex : ∃ k < K, (a / d + k + 1) * d = a + 1 + i.val
      · rw [if_pos hex, if_pos (hiff.mp hex)]
      · rw [if_neg hex, if_neg (fun h => hex (hiff.mpr h))]

private lemma sweep_full {b : ℕ} (a d : ℕ) (hd : 1 ≤ d) (v : Buffer b) (i : Fin b) :
    sweep a d v (b / d + 1) i =
      if d ∣ a + 1 + i.val then strip d (v i) else v i := by
  rw [sweep_apply a d hd]
  have hiff : (∃ k < b / d + 1, (a / d + k + 1) * d = a + 1 + i.val) ↔ d ∣ a + 1 + i.val := by
    constructor
    · rintro ⟨k, _, heq⟩
      exact ⟨a / d + k + 1, by linarith⟩
    · rintro ⟨q, hq⟩
      have hq_gt : a / d < q := by
        by_contra hle
        push Not at hle
        have h1 : d * q ≤ d * (a / d) := Nat.mul_le_mul_left d hle
        have hmod := Nat.div_add_mod a d
        omega
      refine ⟨q - (a / d + 1), ?_, ?_⟩
      · have h1 : a + 1 + i.val ≤ a + b := by have := i.isLt; omega
        have h2 : a < (a / d + 1) * d := by
          have := Nat.div_add_mod a d; have := Nat.mod_lt a (by omega : 0 < d); nlinarith
        have h3 : b < (b / d + 1) * d := by
          have := Nat.div_add_mod b d; have := Nat.mod_lt b (by omega : 0 < d); nlinarith
        have h4 : q * d < (a / d + 1 + (b / d + 1)) * d := by nlinarith
        have h5 : q < a / d + 1 + (b / d + 1) := Nat.lt_of_mul_lt_mul_right h4
        omega
      · have : a / d + (q - (a / d + 1)) + 1 = q := by omega
        rw [this, mul_comm]; exact hq.symm
  by_cases h : d ∣ a + 1 + i.val
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

open Classical in
private lemma sieve_invariant (a b j : ℕ) (i : Fin b) :
    let n := a + 1 + i.val
    let P := n.primeFactors.filter (fun p => p ≤ j + 1)
    if ∃ p, p.Prime ∧ p ≤ j + 1 ∧ p * p ∣ n then
      (sieve a b j).1 i = (1, 0)
    else
      (sieve a b j).1 i = (n / ∏ p ∈ P, p, (-1 : ℤ) ^ P.card) := by
  induction j with
  | zero =>
    dsimp only [sieve]
    have hno : ¬ ∃ p, p.Prime ∧ p ≤ 1 ∧ p * p ∣ a + 1 + i.val := by
      rintro ⟨p, hp, hle, _⟩; have := hp.two_le; omega
    have hP : ((a + 1 + i.val).primeFactors.filter (fun p => p ≤ 1)) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.notMem_empty, iff_false, not_and]
      intro hp hle; have := hp.1.two_le; omega
    rw [if_neg hno, hP]
    simp
  | succ j ih =>
    dsimp only [sieve]
    set n := a + 1 + i.val
    set d := j + 2
    rw [sweep_full a d (by omega)]
    by_cases hprev_sq : ∃ p, p.Prime ∧ p ≤ j + 1 ∧ p * p ∣ n
    · rw [if_pos hprev_sq] at ih
      have hnow_sq : ∃ p, p.Prime ∧ p ≤ j + 1 + 1 ∧ p * p ∣ n := by
        rcases hprev_sq with ⟨p, hp, hle, hdvd⟩; exact ⟨p, hp, by omega, hdvd⟩
      rw [if_pos hnow_sq, ih]
      split_ifs with hdvd
      · unfold strip
        have hnd : ¬ d ∣ 1 := by intro h; have := Nat.le_of_dvd (by decide) h; omega
        rw [if_neg hnd]
      · rfl
    · rw [if_neg hprev_sq] at ih
      set P := n.primeFactors.filter (fun p => p ≤ j + 1)
      set prodP := ∏ p ∈ P, p
      have hprod_dvd : prodP ∣ n := by
        have h1 : prodP ∣ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
        exact h1.trans (Nat.prod_primeFactors_dvd n)
      have hprod_pos : 0 < prodP := by
        apply Finset.prod_pos
        intro p hp
        exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
      set r := n / prodP
      have hr_mul : prodP * r = n := Nat.mul_div_cancel' hprod_dvd
      have hr_pos : 0 < r := by
        by_contra h0
        have hr0 : r = 0 := Nat.eq_zero_of_not_pos h0
        rw [hr0, mul_zero] at hr_mul; omega
      -- Key fact: no prime q ≤ j + 1 divides r!
      have hr_no_small : ∀ q, q.Prime → q ≤ j + 1 → ¬ q ∣ r := by
        intro q hq hqle hqr
        have hqn : q ∣ n := hqr.trans ⟨prodP, by linarith⟩
        have hqP : q ∈ P := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqn, by omega⟩, hqle⟩
        have hq_prod : q ∣ prodP := Finset.dvd_prod_of_mem _ hqP
        have hqq : q * q ∣ prodP * r := mul_dvd_mul hq_prod hqr
        rw [hr_mul] at hqq
        exact hprev_sq ⟨q, hq, hqle, hqq⟩
      by_cases hd_prime : d.Prime
      · -- d = j + 2 is prime!
        have hd_coprime : Nat.Coprime d prodP := by
          apply Nat.Coprime.prod_right
          intro p hp
          have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have hp_le := (Finset.mem_filter.mp hp).2
          exact (Nat.coprime_primes hd_prime hp_pr).mpr (by omega)
        have hd_dvd_iff : d ∣ r ↔ d ∣ n := by
          rw [← hr_mul]
          exact ⟨fun h => dvd_mul_of_dvd_right h prodP, fun h => hd_coprime.dvd_of_dvd_mul_left h⟩
        have hd_sq_iff : d * d ∣ n ↔ d ∣ r ∧ d ∣ r / d := by
          constructor
          · intro hdd
            have hdn : d ∣ n := (dvd_mul_right d d).trans hdd
            have hdr : d ∣ r := hd_dvd_iff.mpr hdn
            refine ⟨hdr, ?_⟩
            have hcop2 : Nat.Coprime (d * d) prodP := hd_coprime.mul_left hd_coprime
            have hddr : d * d ∣ r := hcop2.dvd_of_dvd_mul_left (hr_mul.symm ▸ hdd)
            rcases hddr with ⟨k, hk⟩
            refine ⟨k, ?_⟩
            have : r / d = d * k := by
              rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hd_prime.pos]
            exact this
          · rintro ⟨hdr, hdd⟩
            have hmul : d * (r / d) = r := Nat.mul_div_cancel' hdr
            rcases hdd with ⟨k, hk⟩
            have hddr : d * d ∣ r := ⟨k, by rw [← hmul, hk]; ring⟩
            exact hddr.trans ⟨prodP, by linarith⟩
        by_cases hdd : d * d ∣ n
        · have hnow_sq : ∃ p, p.Prime ∧ p ≤ j + 1 + 1 ∧ p * p ∣ n := ⟨d, hd_prime, by omega, hdd⟩
          rw [if_pos hnow_sq]
          have hdn : d ∣ n := (dvd_mul_right d d).trans hdd
          have ⟨hdr, hddr⟩ := hd_sq_iff.mp hdd
          rw [if_pos hdn, ih]
          unfold strip
          rw [if_pos hdr, if_pos hddr]
        · have hnow_sq : ¬ ∃ p, p.Prime ∧ p ≤ j + 1 + 1 ∧ p * p ∣ n := by
            rintro ⟨p, hp, hle, hpp⟩
            by_cases hpeq : p = d
            · subst hpeq; exact hdd hpp
            · exact hprev_sq ⟨p, hp, by omega, hpp⟩
          rw [if_neg hnow_sq]
          set P' := n.primeFactors.filter (fun p => p ≤ j + 1 + 1)
          by_cases hdn : d ∣ n
          · have hdr : d ∣ r := hd_dvd_iff.mpr hdn
            have hnot_ddr : ¬ d ∣ r / d := fun h => hdd (hd_sq_iff.mpr ⟨hdr, h⟩)
            rw [if_pos hdn, ih]
            unfold strip
            rw [if_pos hdr, if_neg hnot_ddr]
            have hP'_eq : P' = insert d P := by
              ext p
              simp only [P', P, Finset.mem_filter, Finset.mem_insert, Nat.mem_primeFactors]
              constructor
              · rintro ⟨⟨hp, hpn, hn0⟩, hle⟩
                by_cases hpd : p = d
                · left; exact hpd
                · right; exact ⟨⟨hp, hpn, hn0⟩, by omega⟩
              · rintro (rfl | ⟨⟨hp, hpn, hn0⟩, hle⟩)
                · exact ⟨⟨hd_prime, hdn, by omega⟩, by omega⟩
                · exact ⟨⟨hp, hpn, hn0⟩, by omega⟩
            have hd_notP : d ∉ P := by
              intro h; have := (Finset.mem_filter.mp h).2; omega
            rw [hP'_eq, Finset.prod_insert hd_notP, Finset.card_insert_of_notMem hd_notP,
              pow_succ', neg_one_mul]
            congr 1
            rw [Nat.div_div_eq_div_mul, mul_comm d prodP]
          · rw [if_neg hdn, ih]
            have hP'_eq : P' = P := by
              ext p
              simp only [P', P, Finset.mem_filter, Nat.mem_primeFactors]
              constructor
              · rintro ⟨⟨hp, hpn, hn0⟩, hle⟩
                have hne : p ≠ d := fun h => hdn (h ▸ hpn)
                exact ⟨⟨hp, hpn, hn0⟩, by omega⟩
              · rintro ⟨⟨hp, hpn, hn0⟩, hle⟩
                exact ⟨⟨hp, hpn, hn0⟩, by omega⟩
            rw [hP'_eq]
      · -- d = j + 2 is composite! No prime = d, and d cannot divide r!
        have hnow_sq : ¬ ∃ p, p.Prime ∧ p ≤ j + 1 + 1 ∧ p * p ∣ n := by
          rintro ⟨p, hp, hle, hpp⟩
          have hne : p ≠ d := fun h => hd_prime (h ▸ hp)
          exact hprev_sq ⟨p, hp, by omega, hpp⟩
        rw [if_neg hnow_sq]
        have hP'_eq : n.primeFactors.filter (fun p => p ≤ j + 1 + 1) = P := by
          ext p
          simp only [P, Finset.mem_filter, Nat.mem_primeFactors]
          constructor
          · rintro ⟨⟨hp, hpn, hn0⟩, hle⟩
            have hne : p ≠ d := fun h => hd_prime (h ▸ hp)
            exact ⟨⟨hp, hpn, hn0⟩, by omega⟩
          · rintro ⟨⟨hp, hpn, hn0⟩, hle⟩
            exact ⟨⟨hp, hpn, hn0⟩, by omega⟩
        rw [hP'_eq, ih]
        split_ifs with hdn
        · unfold strip
          have hnd_r : ¬ d ∣ r := by
            intro hdr
            have hmin := Nat.minFac_prime (by omega : d ≠ 1)
            have hmin_dvd : d.minFac ∣ d := Nat.minFac_dvd d
            have hmin_lt : d.minFac < d := by
              have hle := Nat.minFac_le (by omega : 0 < d)
              have hne : d.minFac ≠ d := fun h => hd_prime (h ▸ hmin)
              omega
            exact hr_no_small d.minFac hmin (by omega) (hmin_dvd.trans hdr)
          rw [if_neg hnd_r]
        · rfl

private lemma finish_sieve_eq_moebius (X a b : ℕ) (i : Fin b) (hle : a + 1 + i.val ≤ X) :
    finish ((sieve a b (Nat.sqrt X)).1 i) = ArithmeticFunction.moebius (a + 1 + i.val) := by
  set D := Nat.sqrt X
  set n := a + 1 + i.val
  have hn_pos : 0 < n := by omega
  have hlt_sq : n < (D + 1) * (D + 1) := by
    have h1 : X < (D + 1) * (D + 1) := Nat.lt_succ_sqrt X
    omega
  have hinv := sieve_invariant a b D i
  dsimp only at hinv
  by_cases hsq : Squarefree n
  · have hno_sq : ¬ ∃ p, p.Prime ∧ p ≤ D + 1 ∧ p * p ∣ n := by
      rintro ⟨p, hp, _, hpp⟩
      exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))
    rw [if_neg hno_sq] at hinv
    rw [hinv, ArithmeticFunction.moebius_apply_of_squarefree hsq]
    set P := n.primeFactors.filter (fun p => p ≤ D + 1)
    set prodP := ∏ p ∈ P, p
    have hprod_dvd : prodP ∣ n :=
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
    set r := n / prodP
    have hr_mul : prodP * r = n := Nat.mul_div_cancel' hprod_dvd
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := Nat.eq_zero_of_not_pos h0
      rw [hr0, mul_zero] at hr_mul; omega
    -- No prime ≤ D + 1 divides r
    have hr_big : ∀ p, p.Prime → p ∣ r → D + 1 < p := by
      intro p hp hpr
      by_contra hle'
      push Not at hle'
      have hpn : p ∣ n := hpr.trans ⟨prodP, by linarith⟩
      have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩, hle'⟩
      have hp_prod : p ∣ prodP := Finset.dvd_prod_of_mem _ hpP
      have hpp : p * p ∣ n := hr_mul ▸ mul_dvd_mul hp_prod hpr
      exact hno_sq ⟨p, hp, hle', hpp⟩
    unfold finish
    by_cases hr1 : r = 1
    · rw [if_pos hr1]
      have hP_eq : P = n.primeFactors := by
        ext p
        simp only [P, Finset.mem_filter, and_iff_left_iff_imp]
        intro hp
        have hpn := (Nat.mem_primeFactors.mp hp).2.1
        have hpr := (Nat.mem_primeFactors.mp hp).1
        rw [← hr_mul, hr1, mul_one] at hpn
        have hex : ∃ q ∈ P, p ∣ q := (hpr.prime.dvd_finsetProd_iff _).mp hpn
        rcases hex with ⟨q, hq, hpq⟩
        have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hq_pr).mp hpq
        rw [hpeq]
        exact (Finset.mem_filter.mp hq).2
      have hcard_eq : ArithmeticFunction.cardFactors n = n.primeFactors.card := by
        have hpf : n.primeFactors = n.primeFactorsList.toFinset := by
          ext q; simp [Nat.mem_primeFactors]
        rw [ArithmeticFunction.cardFactors_apply, hpf,
          List.toFinset_card_of_nodup ((Nat.squarefree_iff_nodup_primeFactorsList (by omega)).mp hsq)]
      rw [hP_eq, hcard_eq]
    · rw [if_neg hr1]
      -- r > 1 and every prime factor of r is > D + 1, while r ≤ n < (D + 1)^2, so r is PRIME!
      have hr_prime : r.Prime := by
        have hmin := Nat.minFac_prime hr1
        have hmin_dvd : r.minFac ∣ r := Nat.minFac_dvd r
        have hmin_big : D + 1 < r.minFac := hr_big r.minFac hmin hmin_dvd
        by_contra hnotp
        have hsq_le := Nat.minFac_sq_le_self hr_pos hnotp
        have hr_le : r ≤ n := Nat.div_le_self n prodP
        nlinarith
      have hP_ins : n.primeFactors = insert r P := by
        ext p
        simp only [P, Finset.mem_insert, Finset.mem_filter, Nat.mem_primeFactors]
        constructor
        · rintro ⟨hp, hpn, hn0⟩
          rw [← hr_mul] at hpn
          rcases hp.dvd_mul.mp hpn with h1 | h2
          · right
            have hex : ∃ q ∈ P, p ∣ q := (hp.prime.dvd_finsetProd_iff _).mp h1
            rcases hex with ⟨q, hq, hpq⟩
            have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
            have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hpq
            exact ⟨⟨hp, by rw [← hr_mul]; exact dvd_mul_of_dvd_left h1 r, hn0⟩, hpeq ▸ (Finset.mem_filter.mp hq).2⟩
          · left
            exact (Nat.prime_dvd_prime_iff_eq hp hr_prime).mp h2
        · rintro (rfl | ⟨⟨hp, hpn, hn0⟩, _⟩)
          · exact ⟨hr_prime, ⟨prodP, by linarith⟩, by omega⟩
          · exact ⟨hp, hpn, hn0⟩
      have hr_notP : r ∉ P := by
        intro h
        have hle' := (Finset.mem_filter.mp h).2
        have hbig := hr_big r hr_prime dvd_rfl
        omega
      have hcard_eq : ArithmeticFunction.cardFactors n = n.primeFactors.card := by
        have hpf : n.primeFactors = n.primeFactorsList.toFinset := by
          ext q; simp [Nat.mem_primeFactors]
        rw [ArithmeticFunction.cardFactors_apply, hpf,
          List.toFinset_card_of_nodup ((Nat.squarefree_iff_nodup_primeFactorsList (by omega)).mp hsq)]
      rw [hcard_eq,
        hP_ins, Finset.card_insert_of_notMem hr_notP, pow_succ', neg_one_mul]
  · -- n is NOT squarefree! So ∃ p prime with p * p ∣ n, and p ≤ D < D + 1!
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    have hex_sq : ∃ p, p.Prime ∧ p ≤ D + 1 ∧ p * p ∣ n := by
      have hnot_all : ¬ ∀ p : ℕ, p.Prime → ¬ p * p ∣ n := by
        intro hall
        apply hsq
        exact Nat.squarefree_iff_prime_squarefree.mpr fun p hp => hall p hp
      push Not at hnot_all
      obtain ⟨p, hp, hpp⟩ := hnot_all
      have hp_le : p * p ≤ n := Nat.le_of_dvd hn_pos hpp
      have hp_le_D : p ≤ D := by
        by_contra hgt; push Not at hgt
        have : (D + 1) * (D + 1) ≤ p * p := Nat.mul_le_mul hgt hgt
        omega
      exact ⟨p, hp, by omega, hpp⟩
    rw [if_pos hex_sq] at hinv
    rw [hinv]
    simp [finish]

private lemma mertens_succ (n : ℕ) :
    mertens (n + 1) = mertens n + ArithmeticFunction.moebius (n + 1) := by
  unfold mertens
  exact Finset.sum_range_succ _ n

private lemma scan_spec {b : ℕ} (X a : ℕ) (v : Buffer b)
    (hv : ∀ i : Fin b, a + 1 + i.val ≤ X → finish (v i) = ArithmeticFunction.moebius (a + 1 + i.val))
    (z₀ : ℤ) (ok₀ : Bool) (hz₀ : z₀ = mertens (min a X))
    (hok₀ : ok₀ = true ↔ ∀ n ≤ min a X, mertens n ^ 2 ≤ (n : ℤ))
    (j : ℕ) (hj : j ≤ b) :
    (scan X a v (z₀, ok₀) j).1 = mertens (min (a + j) X) ∧
    ((scan X a v (z₀, ok₀) j).2 = true ↔ ∀ n ≤ min (a + j) X, mertens n ^ 2 ≤ (n : ℤ)) := by
  induction j with
  | zero => simp only [scan, add_zero]; exact ⟨hz₀, hok₀⟩
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    unfold scan
    have hjlt : j < b := by omega
    rw [dif_pos hjlt]
    by_cases hle : a + 1 + j ≤ X
    · rw [if_pos hle]
      have hmin_prev : min (a + j) X = a + j := min_eq_left (by omega)
      have hmin_now : min (a + (j + 1)) X = a + j + 1 := min_eq_left (by omega)
      have hfin : finish (v ⟨j, hjlt⟩) = ArithmeticFunction.moebius (a + j + 1) := by
        have := hv ⟨j, hjlt⟩ (by omega)
        simpa [add_assoc, add_comm 1 j] using this
      have hz_eq : (scan X a v (z₀, ok₀) j).1 + finish (v ⟨j, hjlt⟩) = mertens (a + j + 1) := by
        rw [ih1, hmin_prev, hfin, mertens_succ]
      refine ⟨by dsimp only; rw [hz_eq, hmin_now], ?_⟩
      dsimp only
      rw [Bool.and_eq_true, ih2, hmin_prev, hmin_now, hz_eq, decide_eq_true_eq]
      have hcast : ((a + 1 + j : ℕ) : ℤ) = ((a + j + 1 : ℕ) : ℤ) := by
        congr 1; omega
      rw [hcast]
      constructor
      · rintro ⟨hall, hcur⟩ n hn
        by_cases hne : n = a + j + 1
        · subst hne; simpa [sq] using hcur
        · exact hall n (by omega)
      · intro hall
        exact ⟨fun n hn => hall n (by omega), by simpa [sq] using hall (a + j + 1) le_rfl⟩
    · rw [if_neg hle]
      have hmin_eq : min (a + (j + 1)) X = min (a + j) X := by omega
      rw [hmin_eq]
      exact ⟨ih1, ih2⟩

private lemma blocks_state_spec (X b D L : ℕ) (hD : D = Nat.sqrt X) (k : ℕ) :
    (blocks X b D L k).state.1 = mertens (min (k * b) X) ∧
    ((blocks X b D L k).state.2 = true ↔ ∀ n ≤ min (k * b) X, mertens n ^ 2 ≤ (n : ℤ)) := by
  induction k with
  | zero =>
    simp [blocks, mertens]
  | succ k ih =>
    unfold blocks
    dsimp only
    subst hD
    have hscan := scan_spec X (k * b) (sieve (k * b) b (Nat.sqrt X)).1
      (fun i hle => finish_sieve_eq_moebius X (k * b) b i hle)
      (blocks X b (Nat.sqrt X) L k).state.1 (blocks X b (Nat.sqrt X) L k).state.2
      ih.1 ih.2 b le_rfl
    have hmul : (k + 1) * b = k * b + b := by ring
    rw [hmul]
    exact hscan

private lemma part1_correct (X : ℕ) :
    ((checkAll X).state.2 = true ↔ ∀ n ≤ X, (mertens n) ^ 2 ≤ (n : ℤ)) := by
  unfold checkAll
  set D := Nat.sqrt X
  set L := digits X
  set b := D / L ^ 2 + 1
  have hspec := (blocks_state_spec X b D L rfl (X / b + 1)).2
  have hb_pos : 0 < b := Nat.succ_pos _
  have hge : X ≤ (X / b + 1) * b := by
    have hmod := Nat.div_add_mod X b
    have hlt := Nat.mod_lt X hb_pos
    nlinarith
  rw [min_eq_right hge] at hspec
  exact hspec

-- ==================== PART 2: WORK BOUND ====================

private lemma harmonic_div_bound (b D : ℕ) :
    ∑ j ∈ Finset.range D, b / (j + 2) ≤ b * (Nat.log 2 D + 2) := by
  by_cases hD0 : D = 0
  · subst hD0; simp
  · set K := Nat.log 2 D + 1
    -- Every j ∈ range D has j + 2 < 2^(K + 1) = 2^(log 2 D + 2)
    have hlt : D + 1 < 2 ^ (K + 1) := by
      have h1 : D < 2 ^ K := Nat.lt_pow_succ_log_self (by decide) D
      have h2 : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
      omega
    -- Reindex d = j + 2 ∈ Ico 2 (D + 2) ⊆ Ico 1 (2^(K + 1)) = ⋃_{e < K + 1} Ico (2^e) (2^(e+1))
    have hle1 : ∑ j ∈ Finset.range D, b / (j + 2) ≤
        ∑ d ∈ Finset.Ico 1 (2 ^ (K + 1)), b / d := by
      have hinj : ∑ j ∈ Finset.range D, b / (j + 2) = ∑ d ∈ Finset.Ico 2 (D + 2), b / d := by
        refine Finset.sum_bij (fun j _ => j + 2) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
        · intro a _ b' _ h; omega
        · intro d hd; simp only [Finset.mem_Ico, Finset.mem_range] at hd ⊢
          exact ⟨d - 2, by omega, by omega⟩
        · intro _ _; rfl
      rw [hinj]
      refine Finset.sum_le_sum_of_subset ?_
      intro d hd; simp only [Finset.mem_Ico] at hd ⊢; omega
    -- Bound ∑ d ∈ Ico 1 (2^(K+1)), b / d ≤ (K + 1) * b by induction on K + 1!
    have hdyadic : ∀ m : ℕ, ∑ d ∈ Finset.Ico 1 (2 ^ m), b / d ≤ b * m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hsplit : Finset.Ico 1 (2 ^ (m + 1)) = Finset.Ico 1 (2 ^ m) ∪ Finset.Ico (2 ^ m) (2 ^ (m + 1)) := by
          ext d; simp only [Finset.mem_Ico, Finset.mem_union]
          have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
          have h2 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hdisj : Disjoint (Finset.Ico 1 (2 ^ m)) (Finset.Ico (2 ^ m) (2 ^ (m + 1))) := by
          rw [Finset.disjoint_left]; intro d h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hblock : ∑ d ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), b / d ≤ b := by
          calc ∑ d ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), b / d
              ≤ ∑ _d ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (b / 2 ^ m) := by
                refine Finset.sum_le_sum fun d hd => ?_
                exact Nat.div_le_div_left (Finset.mem_Ico.mp hd).1 (Nat.pos_of_ne_zero (by positivity))
            _ = (2 ^ (m + 1) - 2 ^ m) * (b / 2 ^ m) := by
                rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
            _ = 2 ^ m * (b / 2 ^ m) := by
                congr 1; rw [pow_succ]; omega
            _ ≤ b := Nat.mul_div_le b (2 ^ m)
        linarith
    exact hle1.trans (hdyadic (K + 1))

private lemma sieve_work_eq (a b D : ℕ) :
    (sieve a b D).2 = b + ∑ j ∈ Finset.range D, (b / (j + 2) + 2) := by
  induction D with
  | zero => simp [sieve]
  | succ D ih =>
    simp only [sieve, ih, Finset.sum_range_succ]
    omega

private lemma blocks_work_eq (X b D L k : ℕ) :
    (blocks X b D L k).work = (D + 1 + L) + k * ((sieve 0 b D).2 + b + 1) := by
  have hwork_indep : ∀ a : ℕ, (sieve a b D).2 = (sieve 0 b D).2 := fun a => by
    rw [sieve_work_eq, sieve_work_eq]
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    simp only [blocks, ih, hwork_indep]
    ring

private lemma part2_work (X : ℕ) :
    (checkAll X).work ≤ 32 * (X + 1) * digits X ^ 2 := by
  unfold checkAll
  set D := Nat.sqrt X
  set L := digits X
  set b := D / L ^ 2 + 1
  rw [blocks_work_eq, sieve_work_eq]
  have hL_pos : 1 ≤ L := by dsimp only [L, digits]; omega
  have hL_sq : L ≤ L ^ 2 := by nlinarith
  have hD_le : D ≤ X := Nat.sqrt_le_self X
  have hb_pos : 1 ≤ b := Nat.succ_pos _
  have hb_le : b ≤ D + 1 := by
    have : D / L ^ 2 ≤ D := Nat.div_le_self D (L ^ 2)
    dsimp only [b]; omega
  have hD_le_bL2 : D ≤ b * L ^ 2 := by
    have hmod := Nat.div_add_mod D (L ^ 2)
    have hlt := Nat.mod_lt D (by positivity : 0 < L ^ 2)
    have hb_eq : b * L ^ 2 = (D / L ^ 2) * L ^ 2 + L ^ 2 := by dsimp only [b]; ring
    nlinarith
  have hharm : ∑ j ∈ Finset.range D, (b / (j + 2) + 2) ≤ b * (L + 1) + 2 * D := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h1 := harmonic_div_bound b D
    have hL_eq : Nat.log 2 D + 2 = L + 1 := by dsimp only [L, digits, D]
    rw [hL_eq] at h1
    omega
  -- Per-block work ≤ b * (L + 3) + 2 * D + 1
  have hper : b + (∑ j ∈ Finset.range D, (b / (j + 2) + 2)) + b + 1 ≤ b * (L + 3) + 2 * D + 1 := by
    linarith
  have hkb : (X / b + 1) * b ≤ X + b := by
    have : X / b * b ≤ X := Nat.div_mul_le_self X b
    linarith
  have hkD : (X / b + 1) * D ≤ X * L ^ 2 + D := by
    have h1 : (X / b) * D ≤ (X / b) * (b * L ^ 2) := Nat.mul_le_mul_left _ hD_le_bL2
    have h2 : (X / b) * (b * L ^ 2) = (X / b * b) * L ^ 2 := by ring
    have h3 : (X / b * b) * L ^ 2 ≤ X * L ^ 2 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self X b)
    nlinarith
  have hk1 : X / b + 1 ≤ X + 1 := by
    have : X / b ≤ X := Nat.div_le_self X b
    omega
  have hmul_per : (X / b + 1) * (b + (∑ j ∈ Finset.range D, (b / (j + 2) + 2)) + b + 1) ≤
      (X / b + 1) * (b * (L + 3) + 2 * D + 1) := Nat.mul_le_mul_left _ hper
  have hexpand : (X / b + 1) * (b * (L + 3) + 2 * D + 1) =
      ((X / b + 1) * b) * (L + 3) + 2 * ((X / b + 1) * D) + (X / b + 1) := by ring
  have hterm1 : ((X / b + 1) * b) * (L + 3) ≤ (2 * X + 1) * (L + 3) := by
    have : (X / b + 1) * b ≤ 2 * X + 1 := by omega
    exact Nat.mul_le_mul_right _ this
  have hterm2 : (2 * X + 1) * (L + 3) ≤ 8 * ((X + 1) * L ^ 2) := by nlinarith
  have hterm3 : 2 * ((X / b + 1) * D) ≤ 4 * ((X + 1) * L ^ 2) := by nlinarith
  have hterm4 : (D + 1 + L) + (X / b + 1) ≤ 4 * ((X + 1) * L ^ 2) := by nlinarith
  change D + 1 + L + (X / b + 1) * (b + (∑ j ∈ Finset.range D, (b / (j + 2) + 2)) + b + 1) ≤
    32 * (X + 1) * L ^ 2
  have h32 : 32 * (X + 1) * L ^ 2 = 32 * ((X + 1) * L ^ 2) := by ring
  rw [h32]
  rw [hexpand] at hmul_per
  have hcomb : D + 1 + L + (X / b + 1) * (b + (∑ j ∈ Finset.range D, (b / (j + 2) + 2)) + b + 1) ≤
      ((X / b + 1) * b) * (L + 3) + 2 * ((X / b + 1) * D) + ((D + 1 + L) + (X / b + 1)) := by
    omega
  omega

-- ==================== PART 3: SPACE BOUND ====================

private lemma blocks_space_le (X b D L k : ℕ) :
    (blocks X b D L k).space ≤ 32 + 2 * b := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    simp only [blocks]
    exact max_le ih le_rfl

private lemma sq_le_two_pow (m : ℕ) (hm : 4 ≤ m) : m * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h4 : m = 3
    · subst h4; decide
    · have hih := ih (by omega)
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [hpow]
      nlinarith

private lemma part3_space (K : ℕ) :
    ∃ N : ℕ, ∀ X ≥ N, K * digits X * (checkAll X).space ≤ Nat.sqrt X := by
  let M : ℕ := 68 * K + 10
  refine ⟨(2 ^ M) ^ 2, fun X hX => ?_⟩
  unfold checkAll
  set D := Nat.sqrt X
  set L := digits X
  set b := D / L ^ 2 + 1
  have hD_ge : 2 ^ M ≤ D := by
    have hsqrt : Nat.sqrt (2 ^ M * 2 ^ M) = 2 ^ M := Nat.sqrt_eq (2 ^ M)
    rw [← hsqrt, ← sq]
    exact Nat.sqrt_le_sqrt hX
  have hL_def : L = Nat.log 2 D + 1 := rfl
  have hL_ge : M + 1 ≤ L := by
    have hlog : M ≤ Nat.log 2 D := Nat.le_log_of_pow_le (by decide) hD_ge
    omega
  have hL_pos : 1 ≤ L := by omega
  have hsp : (blocks X b D L (X / b + 1)).space ≤ 34 + 2 * (D / L ^ 2) :=
    (blocks_space_le X b D L (X / b + 1)).trans (by dsimp only [b]; omega)
  have hbound : K * L * (blocks X b D L (X / b + 1)).space ≤
      34 * K * L + 2 * K * (L * (D / L ^ 2)) := by
    have h1 := Nat.mul_le_mul_left (K * L) hsp
    linarith
  have hhalf2 : 2 * K * (L * (D / L ^ 2)) ≤ D / 2 := by
    have h1 : L * (D / L ^ 2) ≤ D / L := by
      rw [Nat.le_div_iff_mul_le hL_pos]
      calc L * (D / L ^ 2) * L = L ^ 2 * (D / L ^ 2) := by ring
        _ ≤ D := Nat.mul_div_le D (L ^ 2)
    have h2 : 2 * K * (L * (D / L ^ 2)) ≤ 2 * K * (D / L) := Nat.mul_le_mul_left _ h1
    have h3 : 2 * (2 * K * (D / L)) ≤ D := by
      calc 2 * (2 * K * (D / L)) = (4 * K) * (D / L) := by ring
        _ ≤ L * (D / L) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ D := Nat.mul_div_le D L
    omega
  have hhalf1 : 34 * K * L ≤ D / 2 := by
    have hD_pow : 2 ^ (L - 1) ≤ D := by
      have : L - 1 = Nat.log 2 D := by omega
      rw [this]
      exact Nat.pow_log_le_self 2 (by
        have h2pos : 0 < 2 ^ M := by positivity
        exact Nat.ne_of_gt (lt_of_lt_of_le h2pos hD_ge))
    have hsq : (L - 1) * (L - 1) ≤ 2 ^ (L - 1) := sq_le_two_pow (L - 1) (by omega)
    have h68 : 68 * K * L ≤ (L - 1) * (L - 1) := by
      have hM_def : M = 68 * K + 10 := rfl
      set m := L - 1
      have hLm : L = m + 1 := by omega
      have hm_ge : M ≤ m := by omega
      rw [hLm]
      nlinarith
    have : 2 * (34 * K * L) = 68 * K * L := by ring
    omega
  change K * L * (blocks X b D L (X / b + 1)).space ≤ D
  omega

theorem sol_aux :
    (∀ X : ℕ, ((checkAll X).state.2 = true ↔
      ∀ n ≤ X, (mertens n) ^ 2 ≤ (n : ℤ))) ∧
    (∀ X : ℕ, (checkAll X).work ≤ 32 * (X + 1) * digits X ^ 2) ∧
    (∀ K : ℕ, ∃ N : ℕ, ∀ X ≥ N,
      K * digits X * (checkAll X).space ≤ Nat.sqrt X) :=
  ⟨part1_correct, part2_work, part3_space⟩

end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_237308_c2.main := OMA.P1.sol_aux
