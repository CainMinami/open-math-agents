import OMAStatements.S_oeis_a246821

-- Reduction oeis-a246821.R1 of A246821: Max _{2<=k<=n} floor(A242720(k)/prime(k)) - prime(n).
-- Credit: @para1lel
-- Proves unconditionally:
--   1. Nonemptiness of the admissible set for A242720(n) for every n >= 2 via elementary CRT.
--   2. Exact OEIS lower bounds A242720(n) >= pr(n)^2 + 3 (n >= 2), A242720(n) >= pr(n)^2 + 2*pr(n) + 3 (n >= 3),
--      and a(n) >= 0 (n >= 2).
--   3. Reduction of the running-max IsLittleO conjecture to two clean analytic hypotheses:
--      H1 (short-interval Prime Number Theorem) and H2 (Mertens-scale rough shifted prime products q*r+2).

namespace OMA.R_oeis_a246821_R1

open Filter OMA.S_oeis_a246821
open scoped Topology

private lemma pr_prime (n : ℕ) : (pr n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)

private lemma pr_strictMono {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) : pr m < pr n :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

private lemma pr_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : pr m ≤ pr n := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · exact (pr_strictMono hm hlt).le

private lemma pr_ge_three {n : ℕ} (hn : 2 ≤ n) : 3 ≤ pr n := by
  have h1 : pr 1 = 2 := by
    simp [pr, Nat.nth_prime_zero_eq_two]
  have hlt : pr 1 < pr n := pr_strictMono (by omega) (by omega)
  omega

private lemma pr_ge_five {n : ℕ} (hn : 3 ≤ n) : 5 ≤ pr n := by
  have h2 : pr 2 = 3 := by
    simp [pr, Nat.nth_prime_one_eq_three]
  have hlt : pr 2 < pr n := pr_strictMono (by omega) (by omega)
  have hp := pr_prime n
  have hne4 : pr n ≠ 4 := by
    intro h4
    rw [h4] at hp
    norm_num at hp
  omega

private lemma pr_tendsto_atTop : Tendsto pr atTop atTop := by
  have hle : ∀ n : ℕ, n - 1 ≤ pr n := fun n =>
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (n - 1)
  have hsub : Tendsto (fun n : ℕ => n - 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun b => ⟨b + 1, fun n hn => by omega⟩
  exact tendsto_atTop_mono hle hsub

/-! ### Part 1: Unconditional CRT nonemptiness of the admissible set of A242720(n) -/

private lemma exists_crt_avoiding (q : ℕ) (hq : q.Prime) (_hq3 : 3 ≤ q) :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p < q) →
      ∃ r : ℕ, ∀ p ∈ S, ¬ p ∣ r ∧ ¬ p ∣ q * r + 2 := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨1, by simp⟩
  | @insert p S hpS ih =>
    intro hS
    have hp_all := hS p (Finset.mem_insert_self p S)
    have hp : p.Prime := hp_all.1
    have hpq : p < q := hp_all.2
    have hS' : ∀ t ∈ S, t.Prime ∧ t < q := fun t ht => hS t (Finset.mem_insert_of_mem ht)
    rcases ih hS' with ⟨r₀, hr₀⟩
    set M : ℕ := ∏ t ∈ S, t
    have hcop_M : p.Coprime M := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hdvd
      rw [Prime.dvd_finsetProd_iff hp.prime] at hdvd
      rcases hdvd with ⟨t, htS, hpt⟩
      have ht_prime : t.Prime := (hS' t htS).1
      have hpeq : p = t := (Nat.prime_dvd_prime_iff_eq hp ht_prime).mp hpt
      exact hpS (hpeq ▸ htS)
    have hcop_q : p.Coprime q := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hdvd
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd
      omega
    have hpres : ∀ x : ℕ, ∀ t ∈ S, ¬ t ∣ (r₀ + M * x) ∧ ¬ t ∣ (q * (r₀ + M * x) + 2) := by
      intro x t htS
      have htM : t ∣ M := Finset.dvd_prod_of_mem _ htS
      have ht_old := hr₀ t htS
      refine ⟨?_, ?_⟩
      · intro hd
        have : t ∣ r₀ := (Nat.dvd_add_left (dvd_mul_of_dvd_left htM x)).mp hd
        exact ht_old.1 this
      · intro hd
        have heq : q * (r₀ + M * x) + 2 = (q * r₀ + 2) + M * (q * x) := by ring
        rw [heq] at hd
        have : t ∣ q * r₀ + 2 := (Nat.dvd_add_left (dvd_mul_of_dvd_left htM (q * x))).mp hd
        exact ht_old.2 this
    by_cases hp2 : p = 2
    · subst hp2
      have hM_odd : ¬ 2 ∣ M := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop_M
      have hq_odd : ¬ 2 ∣ q := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop_q
      have hx : ∃ x : ℕ, ¬ 2 ∣ (r₀ + M * x) := by
        by_cases h0 : 2 ∣ r₀
        · refine ⟨1, ?_⟩
          rw [mul_one]
          intro h1
          exact hM_odd ((Nat.dvd_add_right h0).mp h1)
        · exact ⟨0, by simpa using h0⟩
      rcases hx with ⟨x, hx⟩
      refine ⟨r₀ + M * x, fun t ht => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | htS
      · refine ⟨hx, ?_⟩
        intro hd
        have h2qr : 2 ∣ q * (r₀ + M * x) := (Nat.dvd_add_left (dvd_refl 2)).mp hd
        rcases Nat.prime_two.dvd_mul.mp h2qr with hq2 | hr2
        · exact hq_odd hq2
        · exact hx hr2
      · exact hpres x t htS
    · have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      have huniq1 : ∀ x y : ℕ, x < 3 → y < 3 → p ∣ (r₀ + M * x) → p ∣ (r₀ + M * y) → x = y := by
        intro x y hx hy hpx hpy
        wlog hxy : x ≤ y generalizing x y
        · exact (this y x hy hx hpy hpx (by omega)).symm
        have hsub : p ∣ M * (y - x) := by
          have heq : (r₀ + M * x) + M * (y - x) = r₀ + M * y := by
            have : M * x + M * (y - x) = M * y := by
              rw [← mul_add, Nat.add_sub_of_le hxy]
            omega
          rw [← heq] at hpy
          exact (Nat.dvd_add_right hpx).mp hpy
        have hdx : p ∣ (y - x) := hcop_M.dvd_of_dvd_mul_left hsub
        have hlt : y - x < p := by omega
        have h0 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdx hlt
        omega
      have huniq2 : ∀ x y : ℕ, x < 3 → y < 3 →
          p ∣ (q * (r₀ + M * x) + 2) → p ∣ (q * (r₀ + M * y) + 2) → x = y := by
        intro x y hx hy hpx hpy
        wlog hxy : x ≤ y generalizing x y
        · exact (this y x hy hx hpy hpx (by omega)).symm
        have hsub : p ∣ q * (M * (y - x)) := by
          have heq : (q * (r₀ + M * x) + 2) + q * (M * (y - x)) = q * (r₀ + M * y) + 2 := by
            have : M * x + M * (y - x) = M * y := by
              rw [← mul_add, Nat.add_sub_of_le hxy]
            have : q * (r₀ + M * x) + q * (M * (y - x)) = q * (r₀ + M * y) := by
              rw [← mul_add]
              congr 1
              omega
            omega
          rw [← heq] at hpy
          exact (Nat.dvd_add_right hpx).mp hpy
        have hdx : p ∣ (y - x) := hcop_M.dvd_of_dvd_mul_left (hcop_q.dvd_of_dvd_mul_left hsub)
        have hlt : y - x < p := by omega
        have h0 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdx hlt
        omega
      have hx_good : ∃ x < 3, ¬ p ∣ (r₀ + M * x) ∧ ¬ p ∣ (q * (r₀ + M * x) + 2) := by
        by_contra hnone
        push Not at hnone
        have h0 := hnone 0 (by omega)
        have h1 := hnone 1 (by omega)
        have h2 := hnone 2 (by omega)
        by_cases a0 : p ∣ (r₀ + M * 0)
        · have b1 : ¬ p ∣ (r₀ + M * 1) := fun h => by
            have := huniq1 0 1 (by omega) (by omega) a0 h; omega
          have b2 : ¬ p ∣ (r₀ + M * 2) := fun h => by
            have := huniq1 0 2 (by omega) (by omega) a0 h; omega
          have c1 := h1 b1
          have c2 := h2 b2
          have := huniq2 1 2 (by omega) (by omega) c1 c2
          omega
        · have c0 := h0 a0
          by_cases a1 : p ∣ (r₀ + M * 1)
          · have b2 : ¬ p ∣ (r₀ + M * 2) := fun h => by
              have := huniq1 1 2 (by omega) (by omega) a1 h; omega
            have c2 := h2 b2
            have := huniq2 0 2 (by omega) (by omega) c0 c2
            omega
          · have c1 := h1 a1
            have := huniq2 0 1 (by omega) (by omega) c0 c1
            omega
      rcases hx_good with ⟨x, _, hpx1, hpx2⟩
      refine ⟨r₀ + M * x, fun t ht => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | htS
      · exact ⟨hpx1, hpx2⟩
      · exact hpres x t htS

private lemma admissible_nonempty {n : ℕ} (hn : 2 ≤ n) :
    {k : ℕ | 4 ≤ k ∧ Even k ∧ ¬ (Nat.Prime (k - 3) ∧ Nat.Prime (k - 1)) ∧
      Nat.minFac (k - 3) < Nat.minFac (k - 1) ∧ pr n ≤ Nat.minFac (k - 3)}.Nonempty := by
  set q := pr n
  have hq : q.Prime := pr_prime n
  have hq3 : 3 ≤ q := pr_ge_three hn
  set S : Finset ℕ := (Finset.range q).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime ∧ p < q := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_range] at hp
    exact ⟨hp.2, hp.1⟩
  rcases exists_crt_avoiding q hq hq3 S hS with ⟨r₀, hr₀⟩
  set M : ℕ := ∏ t ∈ S, t
  have h2S : 2 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Nat.prime_two⟩
  have hM_pos : 0 < M := Finset.prod_pos (fun t ht => (hS t ht).1.pos)
  set r : ℕ := r₀ + 2 * M
  have hr_ge : 2 ≤ r := by omega
  have hr_avoid : ∀ p ∈ S, ¬ p ∣ r ∧ ¬ p ∣ q * r + 2 := by
    intro p hp
    have hpM : p ∣ M := Finset.dvd_prod_of_mem _ hp
    have hold := hr₀ p hp
    refine ⟨?_, ?_⟩
    · intro hd
      exact hold.1 ((Nat.dvd_add_left (dvd_mul_of_dvd_right hpM 2)).mp hd)
    · intro hd
      have heq : q * (r₀ + 2 * M) + 2 = (q * r₀ + 2) + M * (2 * q) := by ring
      rw [heq] at hd
      exact hold.2 ((Nat.dvd_add_left (dvd_mul_of_dvd_left hpM (2 * q))).mp hd)
  refine ⟨q * r + 3, ?_⟩
  have hqr_ge : 6 ≤ q * r := by nlinarith
  have h2_ndvd_r : ¬ 2 ∣ r := (hr_avoid 2 h2S).1
  have h2_ndvd_q : ¬ 2 ∣ q := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hd
    omega
  have hqr_odd : ¬ 2 ∣ q * r := by
    intro hd
    rcases Nat.prime_two.dvd_mul.mp hd with h | h
    · exact h2_ndvd_q h
    · exact h2_ndvd_r h
  have heven : Even (q * r + 3) := by
    rw [Nat.even_iff]
    omega
  have hnotprime : ¬ Nat.Prime (q * r) :=
    Nat.not_prime_mul (by omega) (by omega)
  have hmf_qr : Nat.minFac (q * r) = q := by
    have hmf_le : Nat.minFac (q * r) ≤ q :=
      Nat.minFac_le_of_dvd hq.two_le (dvd_mul_right q r)
    have hmf_prime : (Nat.minFac (q * r)).Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : Nat.minFac (q * r) ∣ q * r := Nat.minFac_dvd (q * r)
    by_contra hne
    have hlt : Nat.minFac (q * r) < q := lt_of_le_of_ne hmf_le hne
    have hmem : Nat.minFac (q * r) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨hlt, hmf_prime⟩
    rcases hmf_prime.dvd_mul.mp hmf_dvd with hq' | hr'
    · have := (Nat.prime_dvd_prime_iff_eq hmf_prime hq).mp hq'
      omega
    · exact (hr_avoid _ hmem).1 hr'
  have hmf_gt : q < Nat.minFac (q * r + 2) := by
    have hmf_prime : (Nat.minFac (q * r + 2)).Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : Nat.minFac (q * r + 2) ∣ q * r + 2 := Nat.minFac_dvd (q * r + 2)
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hmf_dvd
      have hq2 : q ∣ 2 := (Nat.dvd_add_right (dvd_mul_right q r)).mp hmf_dvd
      have := Nat.le_of_dvd (by norm_num) hq2
      omega
    · have hmem : Nat.minFac (q * r + 2) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨hlt, hmf_prime⟩
      exact (hr_avoid _ hmem).2 hmf_dvd
  have hsub3 : q * r + 3 - 3 = q * r := by omega
  have hsub1 : q * r + 3 - 1 = q * r + 2 := by omega
  refine ⟨by omega, heven, ?_, ?_, ?_⟩
  · rw [hsub3]; exact fun h => hnotprime h.1
  · rw [hsub3, hsub1, hmf_qr]; exact hmf_gt
  · rw [hsub3, hmf_qr]

/-! ### Part 2: Unconditional lower bounds on A242720(n) and a(n) >= 0 -/

private lemma admissible_lower_sq {n k : ℕ} (hn : 2 ≤ n)
    (hk4 : 4 ≤ k) (_hkeven : Even k)
    (hnottwin : ¬ (Nat.Prime (k - 3) ∧ Nat.Prime (k - 1)))
    (hlt : Nat.minFac (k - 3) < Nat.minFac (k - 1))
    (hge : pr n ≤ Nat.minFac (k - 3)) :
    pr n ^ 2 + 3 ≤ k := by
  have hpr3 : 3 ≤ pr n := pr_ge_three hn
  set m := k - 3
  have hm_ge3 : 3 ≤ m := by
    have hmf3 : 3 ≤ m.minFac := le_trans hpr3 hge
    by_contra hm_lt
    interval_cases m <;> simp at hmf3
  have hnotprime_m : ¬ m.Prime := by
    intro hm_prime
    have hmf_m : m.minFac = m := hm_prime.minFac_eq
    have hk1_eq : k - 1 = m + 2 := by omega
    rw [hmf_m, hk1_eq] at hlt
    have hm2_prime : (m + 2).Prime := by
      by_contra hm2_comp
      have hsq : (m + 2).minFac ^ 2 ≤ m + 2 := Nat.minFac_sq_le_self (by omega) hm2_comp
      nlinarith
    rw [hk1_eq] at hnottwin
    exact hnottwin ⟨hm_prime, hm2_prime⟩
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnotprime_m
  have hpr_sq : pr n ^ 2 ≤ m := le_trans (Nat.pow_le_pow_left hge 2) hsq
  omega

private lemma A242720_ge_sq_add_three {n : ℕ} (hn : 2 ≤ n) :
    pr n ^ 2 + 3 ≤ A242720 n := by
  have hmem := Nat.sInf_mem (admissible_nonempty hn)
  rcases hmem with ⟨hk4, hkeven, hnottwin, hlt, hge⟩
  exact admissible_lower_sq hn hk4 hkeven hnottwin hlt hge

private lemma admissible_lower_oeis {n k : ℕ} (hn : 3 ≤ n)
    (hk4 : 4 ≤ k) (hkeven : Even k)
    (hnottwin : ¬ (Nat.Prime (k - 3) ∧ Nat.Prime (k - 1)))
    (hlt : Nat.minFac (k - 3) < Nat.minFac (k - 1))
    (hge : pr n ≤ Nat.minFac (k - 3)) :
    pr n ^ 2 + 2 * pr n + 3 ≤ k := by
  have hn2 : 2 ≤ n := by omega
  have hpr5 : 5 ≤ pr n := pr_ge_five hn
  have hpr_prime : (pr n).Prime := pr_prime n
  set m := k - 3
  have hsq : pr n ^ 2 + 3 ≤ k := admissible_lower_sq hn2 hk4 hkeven hnottwin hlt hge
  have hm_ge : pr n ^ 2 ≤ m := by omega
  have hm_ge25 : 25 ≤ m := by nlinarith
  have hk_eq : k = m + 3 := by omega
  have hk1_eq : k - 1 = m + 2 := by omega
  have hm_odd : m % 2 = 1 := by
    rw [Nat.even_iff] at hkeven
    omega
  have hnotprime_m : ¬ m.Prime := by
    intro hm_prime
    have hmf_m : m.minFac = m := hm_prime.minFac_eq
    have hlt' : m < (m + 2).minFac := by
      rw [← hk1_eq]
      rwa [hmf_m] at hlt
    have hm2_prime : (m + 2).Prime := by
      by_contra hm2_comp
      have hsq2 : (m + 2).minFac ^ 2 ≤ m + 2 := Nat.minFac_sq_le_self (by omega) hm2_comp
      nlinarith
    rw [hk1_eq] at hnottwin
    exact hnottwin ⟨hm_prime, hm2_prime⟩
  have hne_sq : m ≠ pr n ^ 2 := by
    intro hmeq
    have h3_ndvd : ¬ 3 ∣ pr n := by
      intro hd
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr_prime).mp hd
      omega
    have h3_dvd : 3 ∣ pr n ^ 2 + 2 := by
      have hmod : pr n % 3 = 1 ∨ pr n % 3 = 2 := by omega
      rcases hmod with h1 | h2
      · apply Nat.dvd_of_mod_eq_zero
        rw [sq, Nat.add_mod, Nat.mul_mod, h1]
      · apply Nat.dvd_of_mod_eq_zero
        rw [sq, Nat.add_mod, Nat.mul_mod, h2]
    have hmf3 : (m + 2).minFac ≤ 3 := by
      rw [hmeq]
      exact Nat.minFac_le_of_dvd (by omega) h3_dvd
    rw [hk1_eq] at hlt
    omega
  set d := m.minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ m := Nat.minFac_dvd m
  rcases hd_dvd with ⟨t, ht⟩
  have hd_ge : pr n ≤ d := hge
  have ht_ge_d : d ≤ t := by
    have hsqd : d ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnotprime_m
    rw [ht, sq] at hsqd
    exact Nat.le_of_mul_le_mul_left hsqd hd_prime.pos
  have hd_odd : d % 2 = 1 := by
    by_contra h
    have h2d : 2 ∣ d := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hd_prime).mp h2d
    omega
  have ht_odd : t % 2 = 1 := by
    by_contra h
    have h2t : 2 ∣ t := by omega
    have h2m : 2 ∣ m := ht ▸ dvd_mul_of_dvd_right h2t d
    omega
  by_cases hdeq : d = pr n
  · have htned : t ≠ d := by
      intro htd
      apply hne_sq
      rw [ht, htd, hdeq, sq]
    have ht_ge : pr n + 2 ≤ t := by omega
    have hm_bound : pr n * (pr n + 2) ≤ m := by
      rw [ht, hdeq]
      exact Nat.mul_le_mul_left (pr n) ht_ge
    nlinarith
  · have hpr_odd : pr n % 2 = 1 := by
      by_contra h
      have h2p : 2 ∣ pr n := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr_prime).mp h2p
      omega
    have hd_ge2' : pr n + 2 ≤ d := by omega
    have hm_bound : (pr n + 2) * (pr n + 2) ≤ m := by
      rw [ht]
      exact Nat.mul_le_mul hd_ge2' (le_trans hd_ge2' ht_ge_d)
    nlinarith

private lemma A242720_ge_oeis_bound {n : ℕ} (hn : 3 ≤ n) :
    pr n ^ 2 + 2 * pr n + 3 ≤ A242720 n := by
  have hmem := Nat.sInf_mem (admissible_nonempty (by omega : 2 ≤ n))
  rcases hmem with ⟨hk4, hkeven, hnottwin, hlt, hge⟩
  exact admissible_lower_oeis hn hk4 hkeven hnottwin hlt hge

private lemma a_nonneg {n : ℕ} (hn : 2 ≤ n) : (0 : ℤ) ≤ a n := by
  unfold a
  have hmem : n ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  have hle : A242720 n / pr n ≤ (Finset.Icc 2 n).sup (fun k => A242720 k / pr k) :=
    Finset.le_sup (f := fun k => A242720 k / pr k) hmem
  have hpr_pos : 0 < pr n := (pr_prime n).pos
  have hdiv : pr n ≤ A242720 n / pr n := by
    rw [Nat.le_div_iff_mul_le hpr_pos]
    have hsq := A242720_ge_sq_add_three hn
    nlinarith
  have hcomb : pr n ≤ (Finset.Icc 2 n).sup (fun k => A242720 k / pr k) := le_trans hdiv hle
  omega

/-! ### Part 3: Admissibility of rough prime pairs and running-max IsLittleO passage -/

private lemma A242720_le_of_rough_prime_pair {n q r : ℕ} (hn : 2 ≤ n)
    (hq : q.Prime) (hr : r.Prime) (hqp : pr n ≤ q) (hrp : pr n ≤ r)
    (hrough : q < (q * r + 2).minFac) :
    A242720 n ≤ q * r + 3 := by
  have hpr3 : 3 ≤ pr n := pr_ge_three hn
  have hq3 : 3 ≤ q := le_trans hpr3 hqp
  have hr3 : 3 ≤ r := le_trans hpr3 hrp
  have hq_odd : q % 2 = 1 := by
    by_contra h
    have h2q : 2 ∣ q := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q
    omega
  have hr_odd : r % 2 = 1 := by
    by_contra h
    have h2r : 2 ∣ r := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h2r
    omega
  have heven : Even (q * r + 3) := by
    rw [Nat.even_iff]
    have : (q * r) % 2 = 1 := by
      rw [Nat.mul_mod, hq_odd, hr_odd]
    omega
  have hnotprime : ¬ Nat.Prime (q * r) := Nat.not_prime_mul (by omega) (by omega)
  have hmf_qr : (q * r).minFac = min q r := by
    have hle : (q * r).minFac ≤ min q r :=
      le_min (Nat.minFac_le_of_dvd hq.two_le (dvd_mul_right q r))
        (Nat.minFac_le_of_dvd hr.two_le (dvd_mul_left r q))
    have hmf_p : (q * r).minFac.Prime := Nat.minFac_prime (by nlinarith)
    have hmf_d : (q * r).minFac ∣ q * r := Nat.minFac_dvd (q * r)
    have hge : min q r ≤ (q * r).minFac := by
      rcases hmf_p.dvd_mul.mp hmf_d with h1 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hmf_p hq).mp h1]; exact min_le_left q r
      · rw [(Nat.prime_dvd_prime_iff_eq hmf_p hr).mp h2]; exact min_le_right q r
    exact le_antisymm hle hge
  apply Nat.sInf_le
  have hsub3 : q * r + 3 - 3 = q * r := by omega
  have hsub1 : q * r + 3 - 1 = q * r + 2 := by omega
  refine ⟨by nlinarith, heven, ?_, ?_, ?_⟩
  · rw [hsub3]; exact fun h => hnotprime h.1
  · rw [hsub3, hsub1, hmf_qr]
    exact lt_of_le_of_lt (min_le_left q r) hrough
  · rw [hsub3, hmf_qr]
    exact le_min hqp hrp

private lemma isLittleO_of_A242720_upper
    (hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (A242720 n : ℝ) ≤ (1 + ε) * (pr n : ℝ) ^ 2) :
    Asymptotics.IsLittleO atTop
      (fun n : ℕ => ((a n : ℤ) : ℝ)) (fun n : ℕ => ((pr n : ℕ) : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  rcases eventually_atTop.mp (hupper ε hε) with ⟨K₀, hK₀⟩
  set K := max K₀ 2
  set M₀ : ℕ := (Finset.Icc 2 K).sup (fun k => A242720 k / pr k)
  have hpr_large : ∀ᶠ n : ℕ in atTop, M₀ ≤ pr n :=
    pr_tendsto_atTop.eventually (eventually_ge_atTop M₀)
  filter_upwards [eventually_ge_atTop K, hpr_large] with n hn hM₀
  have hn2 : 2 ≤ n := le_trans (le_max_right K₀ 2) hn
  have ha_nn : (0 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast a_nonneg hn2
  have hpr_nn : (0 : ℝ) ≤ (pr n : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg ha_nn, Real.norm_of_nonneg hpr_nn]
  have hsup_le : (((Finset.Icc 2 n).sup (fun k => A242720 k / pr k) : ℕ) : ℝ) ≤
      (1 + ε) * (pr n : ℝ) := by
    have hle_all : ∀ k ∈ Finset.Icc 2 n, ((A242720 k / pr k : ℕ) : ℝ) ≤ (1 + ε) * (pr n : ℝ) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      by_cases hkK : k ≤ K
      · have hle_M : A242720 k / pr k ≤ M₀ :=
          Finset.le_sup (f := fun j => A242720 j / pr j) (Finset.mem_Icc.mpr ⟨hk.1, hkK⟩)
        have hle_pr : ((A242720 k / pr k : ℕ) : ℝ) ≤ (pr n : ℝ) := by
          exact_mod_cast le_trans hle_M hM₀
        nlinarith
      · have hkK₀ : K₀ ≤ k := by omega
        have hub := hK₀ k hkK₀
        have hprk_pos : (0 : ℝ) < (pr k : ℝ) := by exact_mod_cast (pr_prime k).pos
        have hdiv_le : ((A242720 k / pr k : ℕ) : ℝ) ≤ (A242720 k : ℝ) / (pr k : ℝ) := by
          rw [le_div_iff₀ hprk_pos]
          exact_mod_cast Nat.div_mul_le_self (A242720 k) (pr k)
        have hratio : (A242720 k : ℝ) / (pr k : ℝ) ≤ (1 + ε) * (pr k : ℝ) := by
          rw [div_le_iff₀ hprk_pos]
          nlinarith
        have hpr_mono_R : (pr k : ℝ) ≤ (pr n : ℝ) := by
          exact_mod_cast pr_mono (by omega) hk.2
        nlinarith
    have hne : (Finset.Icc 2 n).Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hn2⟩⟩
    obtain ⟨k₀, hk₀, hsup_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 2 n) hne (fun k => A242720 k / pr k)
    rw [hsup_eq]
    exact hle_all k₀ hk₀
  have ha_eq : ((a n : ℤ) : ℝ) =
      (((Finset.Icc 2 n).sup (fun k => A242720 k / pr k) : ℕ) : ℝ) - (pr n : ℝ) := by
    simp [a]
  linarith

def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ →
    Tendsto
      (fun P : ℕ =>
        ((((Finset.Icc P ⌊(1 + δ) * (P : ℝ)⌋₊).filter Nat.Prime).card : ℝ) *
          Real.log (P : ℝ)) / (P : ℝ))
      atTop (𝓝 δ)

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ P : ℕ in atTop,
        let I := (Finset.Icc P ⌊(1 + δ) * (P : ℝ)⌋₊).filter Nat.Prime
        c * ((I.card : ℝ) ^ 2 / Real.log (P : ℝ)) ≤
          (((I ×ˢ I).filter (fun qr => qr.1 < (qr.1 * qr.2 + 2).minFac)).card : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a246821.main := by
  intro h1 h2
  apply isLittleO_of_A242720_upper
  intro ε hε
  set δ : ℝ := min (ε / 8) (1 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le1 : δ ≤ ε / 8 := min_le_left _ _
  have hδ_le2 : δ ≤ 1 / 4 := min_le_right _ _
  have hsq_δ : (1 + δ) ^ 2 ≤ 1 + ε / 2 := by nlinarith
  have h1_ev : ∀ᶠ P : ℕ in atTop,
      δ / 2 < ((((Finset.Icc P ⌊(1 + δ) * (P : ℝ)⌋₊).filter Nat.Prime).card : ℝ) *
        Real.log (P : ℝ)) / (P : ℝ) :=
    (h1 δ hδ).eventually (Ioi_mem_nhds (by linarith))
  rcases h2 δ hδ with ⟨c, hc, h2_ev⟩
  have hex_P : ∀ᶠ P : ℕ in atTop,
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ P ≤ q ∧ q ≤ ⌊(1 + δ) * (P : ℝ)⌋₊ ∧
        P ≤ r ∧ r ≤ ⌊(1 + δ) * (P : ℝ)⌋₊ ∧ q < (q * r + 2).minFac := by
    filter_upwards [h1_ev, h2_ev, eventually_ge_atTop 2] with P hP1 hP2 hP_ge2
    set I := (Finset.Icc P ⌊(1 + δ) * (P : ℝ)⌋₊).filter Nat.Prime
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    have hlog_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
    have hI_pos : (0 : ℝ) < (I.card : ℝ) := by
      by_contra hle
      push Not at hle
      have h0 : (I.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      rw [h0, zero_mul, zero_div] at hP1
      linarith
    have hgood_pos : (0 : ℝ) <
        (((I ×ˢ I).filter (fun qr => qr.1 < (qr.1 * qr.2 + 2).minFac)).card : ℝ) := by
      have hpos_lhs : 0 < c * ((I.card : ℝ) ^ 2 / Real.log (P : ℝ)) := by positivity
      exact lt_of_lt_of_le hpos_lhs hP2
    have hgood_card : 0 < ((I ×ˢ I).filter (fun qr => qr.1 < (qr.1 * qr.2 + 2).minFac)).card := by
      exact_mod_cast hgood_pos
    rcases Finset.card_pos.mp hgood_card with ⟨⟨q, r⟩, hqr⟩
    simp only [Finset.mem_filter, Finset.mem_product, I, Finset.mem_Icc] at hqr
    exact ⟨q, r, hqr.1.1.2, hqr.1.2.2, hqr.1.1.1.1, hqr.1.1.1.2, hqr.1.2.1.1, hqr.1.2.1.2, hqr.2⟩
  have hpr_ex := pr_tendsto_atTop.eventually hex_P
  have hpr_big : ∀ᶠ n : ℕ in atTop, (3 : ℝ) ≤ (ε / 2) * (pr n : ℝ) ^ 2 := by
    have hsq_tend : Tendsto (fun P : ℕ => (ε / 2) * (P : ℝ) ^ 2) atTop atTop := by
      have h1 : Tendsto (fun P : ℕ => (P : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun P : ℕ => (P : ℝ) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
      exact h2.const_mul_atTop (by linarith)
    exact (hsq_tend.comp pr_tendsto_atTop).eventually (eventually_ge_atTop (3 : ℝ))
  filter_upwards [eventually_ge_atTop 2, hpr_ex, hpr_big] with n hn hpair hbig
  rcases hpair with ⟨q, r, hq, hr, hqp, hqup, hrp, hrup, hrough⟩
  have hle_nat : A242720 n ≤ q * r + 3 :=
    A242720_le_of_rough_prime_pair hn hq hr hqp hrp hrough
  have hqR : (q : ℝ) ≤ (1 + δ) * (pr n : ℝ) := by
    have h1 : (q : ℝ) ≤ (⌊(1 + δ) * (pr n : ℝ)⌋₊ : ℝ) := by exact_mod_cast hqup
    exact le_trans h1 (Nat.floor_le (by positivity))
  have hrR : (r : ℝ) ≤ (1 + δ) * (pr n : ℝ) := by
    have h1 : (r : ℝ) ≤ (⌊(1 + δ) * (pr n : ℝ)⌋₊ : ℝ) := by exact_mod_cast hrup
    exact le_trans h1 (Nat.floor_le (by positivity))
  have hqrR : (q : ℝ) * (r : ℝ) ≤ (1 + δ) ^ 2 * (pr n : ℝ) ^ 2 := by
    have hmul := mul_le_mul hqR hrR (Nat.cast_nonneg r) (by positivity)
    linarith [show ((1 + δ) * (pr n : ℝ)) * ((1 + δ) * (pr n : ℝ)) =
      (1 + δ) ^ 2 * (pr n : ℝ) ^ 2 by ring]
  have hleR : (A242720 n : ℝ) ≤ (q : ℝ) * (r : ℝ) + 3 := by exact_mod_cast hle_nat
  nlinarith [sq_nonneg (pr n : ℝ)]

end OMA.R_oeis_a246821_R1
