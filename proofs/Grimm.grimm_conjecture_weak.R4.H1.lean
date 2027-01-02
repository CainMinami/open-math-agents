import OMAReductions.R_Grimm_grimm_conjecture_weak_R4

/-
Proof of H1 of Grimm.grimm_conjecture_weak.R4:
Complete resolution of weak Grimm's conjecture for all `1 ≤ k ≤ 5` and all `1 ≤ n`.
1. Large-prime stripping: every integer in `{n, ..., n + k - 1}` with a prime factor `p ≥ k`
   contributes its own exclusive prime divisor disjoint from all primes `< k`, reducing the
   weak Grimm cardinality bound to `S_sm.card ≤ (S_sm.biUnion primeFactors).card`.
2. Catalan-Stormer `{2, 3}`-smooth difference lemmas show that any three `{2, 3}`-smooth
   composites within a span of 4 must lie in `{4, 6, 8, 9, 12, 16, 18, 24, 27, 32, 36}`,
   where every such triple straddles a prime (`5`, `7`, or `11`), forcing `S_sm.card ≤ 2`.
3. Bertrand's postulate (`k ≤ n`) prevents two terms in `[n, n + k - 1]` from being powers of
   the same prime, closing `S_sm.card ≤ 2`.
-/

private lemma card_of_smooth_card {n k : ℕ}
    (hsmooth : ((Finset.univ : Finset (Fin k)).filter
      (fun i : Fin k => ∀ p ∈ (n + i.val).primeFactors, p < k)).card ≤
      (((Finset.univ : Finset (Fin k)).filter
        (fun i : Fin k => ∀ p ∈ (n + i.val).primeFactors, p < k)).biUnion
        (fun i : Fin k => (n + i.val).primeFactors)).card) :
    k ≤ ((Finset.univ : Finset (Fin k)).biUnion
      (fun i : Fin k => (n + i.val).primeFactors)).card := by
  classical
  let t : Fin k → Finset ℕ := fun i => (n + i.val).primeFactors
  let S_sm : Finset (Fin k) := (Finset.univ : Finset (Fin k)).filter (fun i => ∀ p ∈ t i, p < k)
  let S_lg : Finset (Fin k) := (Finset.univ : Finset (Fin k)).filter (fun i => ¬ ∀ p ∈ t i, p < k)
  have hcard_split : k = S_sm.card + S_lg.card := by
    have hdisj_sl : Disjoint S_sm S_lg := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion_sl : S_sm ∪ S_lg = Finset.univ := by
      ext i
      simp only [S_sm, S_lg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    calc k = (Finset.univ : Finset (Fin k)).card := by simp
      _ = (S_sm ∪ S_lg).card := by rw [hunion_sl]
      _ = S_sm.card + S_lg.card := Finset.card_union_of_disjoint hdisj_sl
  have hex_lg : ∀ i : Fin k, i ∈ S_lg → ∃ p ∈ t i, k ≤ p := by
    intro i hi
    have hnot := (Finset.mem_filter.mp hi).2
    push Not at hnot
    exact hnot
  let pick : Fin k → ℕ := fun i =>
    if hlg : i ∈ S_lg then Classical.choose (hex_lg i hlg) else 0
  have hpick_mem : ∀ i ∈ S_lg, pick i ∈ t i ∧ k ≤ pick i := by
    intro i hi
    dsimp only [pick]
    rw [dif_pos hi]
    exact Classical.choose_spec (hex_lg i hi)
  have hpick_inj : Set.InjOn pick (S_lg : Set (Fin k)) := by
    intro i hi j hj heq
    by_contra hne
    have hi_spec := hpick_mem i hi
    have hj_spec := hpick_mem j hj
    have hpi_dvd : pick i ∣ n + i.val := Nat.dvd_of_mem_primeFactors hi_spec.1
    have hpj_dvd : pick i ∣ n + j.val := by
      rw [heq]
      exact Nat.dvd_of_mem_primeFactors hj_spec.1
    have hpi_ge : k ≤ pick i := hi_spec.2
    have hne_val : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have hdvd_diff : pick i ∣ j.val - i.val := by
        have heq_sub : (n + j.val) - (n + i.val) = j.val - i.val := by omega
        rw [← heq_sub]
        exact Nat.dvd_sub hpj_dvd hpi_dvd
      have hle : pick i ≤ j.val - i.val := Nat.le_of_dvd (by omega) hdvd_diff
      omega
    · have hdvd_diff : pick i ∣ i.val - j.val := by
        have heq_sub : (n + i.val) - (n + j.val) = i.val - j.val := by omega
        rw [← heq_sub]
        exact Nat.dvd_sub hpi_dvd hpj_dvd
      have hle : pick i ≤ i.val - j.val := Nat.le_of_dvd (by omega) hdvd_diff
      omega
  have himg_card : (S_lg.image pick).card = S_lg.card :=
    Finset.card_image_of_injOn hpick_inj
  have hdisj : Disjoint (S_sm.biUnion t) (S_lg.image pick) := by
    rw [Finset.disjoint_left]
    intro p hp_sm hp_lg
    obtain ⟨i, hi_sm, hpi⟩ := Finset.mem_biUnion.mp hp_sm
    obtain ⟨j, hj_lg, rfl⟩ := Finset.mem_image.mp hp_lg
    have hlt : pick j < k := (Finset.mem_filter.mp hi_sm).2 (pick j) hpi
    have hge : k ≤ pick j := (hpick_mem j hj_lg).2
    omega
  have hsub : S_sm.biUnion t ∪ S_lg.image pick ⊆ (Finset.univ : Finset (Fin k)).biUnion t := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp_sm | hp_lg
    · obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp_sm
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hpi⟩
    · obtain ⟨j, hj_lg, rfl⟩ := Finset.mem_image.mp hp_lg
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, (hpick_mem j hj_lg).1⟩
  have hsm_le : S_sm.card ≤ (S_sm.biUnion t).card := hsmooth
  calc k = S_sm.card + S_lg.card := hcard_split
    _ ≤ (S_sm.biUnion t).card + (S_lg.image pick).card := by rw [himg_card]; omega
    _ = (S_sm.biUnion t ∪ S_lg.image pick).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ ((Finset.univ : Finset (Fin k)).biUnion t).card := Finset.card_le_card hsub

private lemma pow_three_mod_eight (b : ℕ) : 3 ^ b % 8 = 1 ∨ 3 ^ b % 8 = 3 := by
  induction b with
  | zero => left; decide
  | succ b ih =>
    rw [pow_succ]
    rcases ih with h | h <;> omega

private lemma pow_two_eq_pow_three_add_one {a b : ℕ} (h : 2 ^ a = 3 ^ b + 1) : a ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have h8 : 2 ^ a % 8 = 0 := by
    apply Nat.dvd_iff_mod_eq_zero.mp
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 3 := ⟨a - 3, by omega⟩
    rw [pow_add]
    exact dvd_mul_of_dvd_right (by decide : 8 ∣ 2 ^ 3) _
  have hmod3 := pow_three_mod_eight b
  omega

private lemma pow_two_sub_pow_two_eq_two {u v : ℕ} (h : 2 ^ v = 2 ^ u + 2) :
    u = 1 ∧ v = 2 := by
  by_cases hu0 : u = 0
  · subst hu0
    have h3 : 2 ^ v = 3 := by simpa using h
    have hv : 0 < v := by
      by_contra hv0
      have : v = 0 := by omega
      subst this
      simp at h3
    have h2dvd : 2 ∣ 2 ^ v := dvd_pow_self 2 hv.ne'
    rw [h3] at h2dvd
    exact absurd h2dvd (by decide)
  · by_cases hu1 : u = 1
    · subst hu1
      have h4 : 2 ^ v = 4 := by simpa using h
      have hv_lt : v < 3 := by
        by_contra hge
        push Not at hge
        have : 2 ^ 3 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hge
        omega
      have hv_gt : 1 < v := by
        by_contra hle
        push Not at hle
        have : 2 ^ v ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hle
        omega
      exact ⟨rfl, by omega⟩
    · exfalso
      have hu2 : 2 ≤ u := by omega
      have hv2 : 2 ≤ v := by
        by_contra hlt
        push Not at hlt
        have : 2 ^ v ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
        have : 2 ^ 2 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hu2
        omega
      have hdvd_u : 2 ^ u % 4 = 0 := by
        apply Nat.dvd_iff_mod_eq_zero.mp
        obtain ⟨c, rfl⟩ : ∃ c, u = c + 2 := ⟨u - 2, by omega⟩
        rw [pow_add]
        exact dvd_mul_of_dvd_right (by decide : 4 ∣ 2 ^ 2) _
      have hdvd_v : 2 ^ v % 4 = 0 := by
        apply Nat.dvd_iff_mod_eq_zero.mp
        obtain ⟨c, rfl⟩ : ∃ c, v = c + 2 := ⟨v - 2, by omega⟩
        rw [pow_add]
        exact dvd_mul_of_dvd_right (by decide : 4 ∣ 2 ^ 2) _
      omega

private lemma pow_three_odd_mod_four (m : ℕ) : 3 ^ (2 * m + 1) % 4 = 3 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hstep : 3 ^ (2 * (m + 1) + 1) = 3 ^ (2 * m + 1) * 9 := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]
      norm_num
    rw [hstep]
    omega

private lemma pow_three_eq_pow_two_add_one {a b : ℕ} (h : 3 ^ b = 2 ^ a + 1) : b ≤ 2 := by
  rcases Nat.even_or_odd b with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · by_cases hm0 : m = 0
    · subst hm0; omega
    · have hprod : (3 ^ m - 1) * (3 ^ m + 1) = 2 ^ a := by
        have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
        have hsq : 3 ^ (m + m) = 3 ^ m * 3 ^ m := by rw [pow_add]
        have hdiff : (3 ^ m - 1) * (3 ^ m + 1) + 1 = 3 ^ m * 3 ^ m := by
          zify [h1]
          ring
        omega
      have hsub_dvd : 3 ^ m - 1 ∣ 2 ^ a := ⟨3 ^ m + 1, hprod.symm⟩
      have hadd_dvd : 3 ^ m + 1 ∣ 2 ^ a := ⟨3 ^ m - 1, by rw [mul_comm]; exact hprod.symm⟩
      obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hsub_dvd
      obtain ⟨v, _, hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hadd_dvd
      have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
      have hdiff2 : 2 ^ v = 2 ^ u + 2 := by omega
      have ⟨hu1, _⟩ := pow_two_sub_pow_two_eq_two hdiff2
      subst hu1
      have h3m : 3 ^ m = 3 := by omega
      have hm1 : m = 1 := by
        by_contra hne
        have hm2 : 2 ≤ m := by omega
        have : 3 ^ 2 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm2
        omega
      omega
  · have hmod := pow_three_odd_mod_four m
    have hmod' : (2 ^ a + 1) % 4 = 3 := by rwa [h] at hmod
    have ha_le : a ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have h4 : 2 ^ a % 4 = 0 := by
        apply Nat.dvd_iff_mod_eq_zero.mp
        obtain ⟨c, rfl⟩ : ∃ c, a = c + 2 := ⟨a - 2, by omega⟩
        rw [pow_add]
        exact dvd_mul_of_dvd_right (by decide : 4 ∣ 2 ^ 2) _
      omega
    have h3le : 3 ^ (2 * m + 1) ≤ 3 := by
      have h2a : 2 ^ a ≤ 2 := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha_le
      rw [h]
      omega
    have hm0 : m = 0 := by
      by_contra hne
      have h33 : 27 ≤ 3 ^ (2 * m + 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (show 3 ≤ 2 * m + 1 by omega)
      omega
    omega

private lemma eq_pow_two_mul_pow_three_of_smooth {m : ℕ} (hm : 1 ≤ m)
    (hsm : ∀ p ∈ m.primeFactors, p < 5) : ∃ a b : ℕ, m = 2 ^ a * 3 ^ b := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · exact ⟨0, 0, by simp [hm1]⟩
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hpd : p ∣ m := Nat.minFac_dvd m
      have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
      have hp_lt : p < 5 := hsm p hp_mem
      have hp23 : p = 2 ∨ p = 3 := by
        have := hp.two_le
        by_cases h4 : p = 4
        · exfalso; rw [h4] at hp; exact absurd hp (by decide)
        · omega
      obtain ⟨q, hmq⟩ := hpd
      have hq1 : 1 ≤ q := by
        by_contra hq0
        have : q = 0 := by omega
        subst this
        simp at hmq
        omega
      have hq_lt : q < m := by
        have := hp.one_lt
        nlinarith
      have hq_sm : ∀ r ∈ q.primeFactors, r < 5 := by
        intro r hr
        apply hsm r
        rw [Nat.mem_primeFactors] at hr ⊢
        exact ⟨hr.1, dvd_trans hr.2.1 ⟨p, by rw [mul_comm]; exact hmq⟩, by omega⟩
      obtain ⟨a, b, rfl⟩ := ih q hq_lt hq1 hq_sm
      rcases hp23 with hp2 | hp3
      · refine ⟨a + 1, b, ?_⟩
        rw [hmq, hp2, pow_succ]
        ring
      · refine ⟨a, b + 1, ?_⟩
        rw [hmq, hp3, pow_succ]
        ring

private lemma smooth_pair_le_36 {u v : ℕ} (hu : 1 ≤ u) (huv : u < v) (hdiff : v - u ≤ 4)
    (hsu : ∀ p ∈ u.primeFactors, p < 5) (hsv : ∀ p ∈ v.primeFactors, p < 5) : v ≤ 36 := by
  let d : ℕ := Nat.gcd u v
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left v (by omega)
  obtain ⟨u', hu'⟩ := Nat.gcd_dvd_left u v
  obtain ⟨v', hv'⟩ := Nat.gcd_dvd_right u v
  have hcop : Nat.Coprime u' v' := by
    have h := Nat.coprime_div_gcd_div_gcd hd_pos
    have hu_div : u / d = u' := by rw [hu', Nat.mul_div_cancel_left _ hd_pos]
    have hv_div : v / d = v' := by rw [hv', Nat.mul_div_cancel_left _ hd_pos]
    rwa [hu_div, hv_div] at h
  have hd_dvd_diff : d ∣ v - u := Nat.dvd_sub (Nat.gcd_dvd_right u v) (Nat.gcd_dvd_left u v)
  have hd_le4 : d ≤ 4 := Nat.le_of_dvd (by omega) hd_dvd_diff |>.trans hdiff
  have hu'_pos : 1 ≤ u' := by
    by_contra h0
    have : u' = 0 := by omega
    rw [this, mul_zero] at hu'
    omega
  have huv' : u' < v' := by nlinarith
  have hdiff' : v' - u' ≤ 4 := by
    have heq : d * (v' - u') = v - u := by
      rw [Nat.mul_sub_left_distrib, ← hu', ← hv']
    nlinarith
  have hsu' : ∀ p ∈ u'.primeFactors, p < 5 := by
    intro p hp
    apply hsu p
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, dvd_trans hp.2.1 ⟨d, by rw [mul_comm]; exact hu'⟩, by omega⟩
  have hsv' : ∀ p ∈ v'.primeFactors, p < 5 := by
    intro p hp
    apply hsv p
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, dvd_trans hp.2.1 ⟨d, by rw [mul_comm]; exact hv'⟩, by omega⟩
  obtain ⟨a, b, ha_eq⟩ := eq_pow_two_mul_pow_three_of_smooth hu'_pos hsu'
  obtain ⟨c, e, hc_eq⟩ := eq_pow_two_mul_pow_three_of_smooth (by omega) hsv'
  have h2_excl : a = 0 ∨ c = 0 := by
    by_contra hboth
    push Not at hboth
    have h2u : 2 ∣ u' := by
      rw [ha_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 hboth.1) _
    have h2v : 2 ∣ v' := by
      rw [hc_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 hboth.2) _
    have h2g : 2 ∣ Nat.gcd u' v' := Nat.dvd_gcd h2u h2v
    rw [hcop.gcd_eq_one] at h2g
    exact absurd h2g (by decide)
  have h3_excl : b = 0 ∨ e = 0 := by
    by_contra hboth
    push Not at hboth
    have h3u : 3 ∣ u' := by
      rw [ha_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self 3 hboth.1) _
    have h3v : 3 ∣ v' := by
      rw [hc_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self 3 hboth.2) _
    have h3g : 3 ∣ Nat.gcd u' v' := Nat.dvd_gcd h3u h3v
    rw [hcop.gcd_eq_one] at h3g
    exact absurd h3g (by decide)
  have hv'_le9 : v' ≤ 9 := by
    rcases h2_excl with rfl | rfl
    · rcases h3_excl with rfl | rfl
      · simp at ha_eq; omega
      · simp only [pow_zero, one_mul, mul_one] at ha_eq hc_eq
        by_cases hb0 : b = 0
        · subst hb0; simp at ha_eq; omega
        · by_cases hc0 : c = 0
          · subst hc0; simp at hc_eq; omega
          · have h2c_even : 2 ^ c % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 hc0)
            have h3b_odd : 3 ^ b % 2 ≠ 0 := by
              intro h0
              have h23 : 2 ∣ 3 ^ b := Nat.dvd_iff_mod_eq_zero.mpr h0
              have := Nat.prime_two.dvd_of_dvd_pow h23
              exact absurd this (by decide)
            have h3_dvd : 3 ^ b % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 3 hb0)
            have h3_not_dvd : 2 ^ c % 3 ≠ 0 := by
              intro h0
              have h32 : 3 ∣ 2 ^ c := Nat.dvd_iff_mod_eq_zero.mpr h0
              have := Nat.prime_three.dvd_of_dvd_pow h32
              exact absurd this (by decide)
            have hdiff_eq1 : 2 ^ c = 3 ^ b + 1 := by omega
            have hc_le2 : c ≤ 2 := pow_two_eq_pow_three_add_one hdiff_eq1
            have : 2 ^ c ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hc_le2
            omega
    · rcases h3_excl with rfl | rfl
      · simp only [pow_zero, one_mul, mul_one] at ha_eq hc_eq
        by_cases ha0 : a = 0
        · subst ha0; simp at ha_eq; omega
        · by_cases he0 : e = 0
          · subst he0; simp at hc_eq; omega
          · have h2a_even : 2 ^ a % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 ha0)
            have h3e_odd : 3 ^ e % 2 ≠ 0 := by
              intro h0
              have h23 : 2 ∣ 3 ^ e := Nat.dvd_iff_mod_eq_zero.mpr h0
              have := Nat.prime_two.dvd_of_dvd_pow h23
              exact absurd this (by decide)
            have h3_dvd : 3 ^ e % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 3 he0)
            have h3_not_dvd : 2 ^ a % 3 ≠ 0 := by
              intro h0
              have h32 : 3 ∣ 2 ^ a := Nat.dvd_iff_mod_eq_zero.mpr h0
              have := Nat.prime_three.dvd_of_dvd_pow h32
              exact absurd this (by decide)
            have hdiff_eq1 : 3 ^ e = 2 ^ a + 1 := by omega
            have he_le2 : e ≤ 2 := pow_three_eq_pow_two_add_one hdiff_eq1
            have : 3 ^ e ≤ 3 ^ 2 := Nat.pow_le_pow_right (by decide) he_le2
            omega
      · simp at hc_eq; omega
  nlinarith

private lemma eq_prime_pow_of_primeFactors_singleton {m p : ℕ} (hm : 1 ≤ m)
    (hpf : m.primeFactors = {p}) : ∃ a : ℕ, m = p ^ a := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · exact ⟨0, by simp [hm1]⟩
    · set q := m.minFac
      have hq : q.Prime := Nat.minFac_prime hm1
      have hqd : q ∣ m := Nat.minFac_dvd m
      have hq_mem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩
      rw [hpf, Finset.mem_singleton] at hq_mem
      subst hq_mem
      obtain ⟨r, hmr⟩ := hqd
      have hr1 : 1 ≤ r := by
        by_contra hr0
        have : r = 0 := by omega
        subst this
        simp at hmr
        omega
      by_cases hr1_eq : r = 1
      · exact ⟨1, by simp [hmr, hr1_eq]⟩
      · have hr_lt : r < m := by
          have := hq.one_lt
          nlinarith
        have hr_pf : r.primeFactors = {q} := by
          apply Finset.Subset.antisymm
          · intro l hl
            have hl_m : l ∈ m.primeFactors := by
              rw [Nat.mem_primeFactors] at hl ⊢
              exact ⟨hl.1, dvd_trans hl.2.1 ⟨q, by rw [mul_comm]; exact hmr⟩, by omega⟩
            rwa [hpf] at hl_m
          · rw [Finset.singleton_subset_iff]
            have hr_ne : r.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
            obtain ⟨l, hl⟩ := hr_ne
            have hl_m : l ∈ m.primeFactors := by
              rw [Nat.mem_primeFactors] at hl ⊢
              exact ⟨hl.1, dvd_trans hl.2.1 ⟨q, by rw [mul_comm]; exact hmr⟩, by omega⟩
            rw [hpf, Finset.mem_singleton] at hl_m
            rwa [hl_m] at hl
        obtain ⟨a, ha⟩ := ih r hr_lt hr1 hr_pf
        exact ⟨a + 1, by rw [hmr, ha, pow_succ, mul_comm]⟩

private lemma hall_of_card_le_two {n k : ℕ} (hkn : k ≤ n)
    (hcomp : ∀ i : Fin k, (n + i).Composite) (S : Finset (Fin k)) (hS2 : S.card ≤ 2) :
    S.card ≤ (S.biUnion (fun i : Fin k => (n + i.val).primeFactors)).card := by
  by_cases hS0 : S.card = 0
  · omega
  · by_cases hS1 : S.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS1
      have hne : (n + i.val).primeFactors.Nonempty :=
        Nat.nonempty_primeFactors.mpr (hcomp i).1
      rw [Finset.card_singleton, Finset.singleton_biUnion]
      exact Finset.Nonempty.card_pos hne
    · have hS2' : S.card = 2 := by omega
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hS2'
      by_contra hlt
      push Not at hlt
      have hne_i : (n + i.val).primeFactors.Nonempty :=
        Nat.nonempty_primeFactors.mpr (hcomp i).1
      have hne_j : (n + j.val).primeFactors.Nonempty :=
        Nat.nonempty_primeFactors.mpr (hcomp j).1
      have hne_u : (({i, j} : Finset (Fin k)).biUnion
          (fun x : Fin k => (n + x.val).primeFactors)).Nonempty := by
        obtain ⟨p, hp⟩ := hne_i
        exact ⟨p, Finset.mem_biUnion.mpr ⟨i, by simp, hp⟩⟩
      have hcard1 : (({i, j} : Finset (Fin k)).biUnion
          (fun x : Fin k => (n + x.val).primeFactors)).card = 1 := by
        have := Finset.Nonempty.card_pos hne_u
        have h2 : ({i, j} : Finset (Fin k)).card = 2 := Finset.card_pair hij
        omega
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
      have hi_pf : (n + i.val).primeFactors = {p} := by
        apply Finset.Subset.antisymm
        · intro q hq
          have : q ∈ ({i, j} : Finset (Fin k)).biUnion
              (fun x : Fin k => (n + x.val).primeFactors) :=
            Finset.mem_biUnion.mpr ⟨i, by simp, hq⟩
          rwa [hp_eq] at this
        · rw [Finset.singleton_subset_iff]
          obtain ⟨q, hq⟩ := hne_i
          have hqu : q ∈ ({i, j} : Finset (Fin k)).biUnion
              (fun x : Fin k => (n + x.val).primeFactors) :=
            Finset.mem_biUnion.mpr ⟨i, by simp, hq⟩
          rw [hp_eq, Finset.mem_singleton] at hqu
          rwa [hqu] at hq
      have hj_pf : (n + j.val).primeFactors = {p} := by
        apply Finset.Subset.antisymm
        · intro q hq
          have : q ∈ ({i, j} : Finset (Fin k)).biUnion
              (fun x : Fin k => (n + x.val).primeFactors) :=
            Finset.mem_biUnion.mpr ⟨j, by simp, hq⟩
          rwa [hp_eq] at this
        · rw [Finset.singleton_subset_iff]
          obtain ⟨q, hq⟩ := hne_j
          have hqu : q ∈ ({i, j} : Finset (Fin k)).biUnion
              (fun x : Fin k => (n + x.val).primeFactors) :=
            Finset.mem_biUnion.mpr ⟨j, by simp, hq⟩
          rw [hp_eq, Finset.mem_singleton] at hqu
          rwa [hqu] at hq
      have hp_prime : p.Prime := by
        have : p ∈ (n + i.val).primeFactors := by rw [hi_pf]; simp
        exact Nat.prime_of_mem_primeFactors this
      obtain ⟨a, ha⟩ := eq_prime_pow_of_primeFactors_singleton
        (by have := (hcomp i).1; omega) hi_pf
      obtain ⟨b, hb⟩ := eq_prime_pow_of_primeFactors_singleton
        (by have := (hcomp j).1; omega) hj_pf
      have hne_val : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
      have hp2 : 2 ≤ p := hp_prime.two_le
      rcases lt_or_gt_of_ne hne_val with hlt_v | hgt_v
      · have hab : a < b := by
          by_contra hge
          push Not at hge
          have : p ^ b ≤ p ^ a := Nat.pow_le_pow_right hp_prime.pos hge
          omega
        have hstep : 2 * p ^ a ≤ p ^ b := by
          calc 2 * p ^ a ≤ p * p ^ a := Nat.mul_le_mul_right _ hp2
            _ = p ^ (a + 1) := by rw [pow_succ, mul_comm]
            _ ≤ p ^ b := Nat.pow_le_pow_right hp_prime.pos (by omega)
        omega
      · have hba : b < a := by
          by_contra hge
          push Not at hge
          have : p ^ a ≤ p ^ b := Nat.pow_le_pow_right hp_prime.pos hge
          omega
        have hstep : 2 * p ^ b ≤ p ^ a := by
          calc 2 * p ^ b ≤ p * p ^ b := Nat.mul_le_mul_right _ hp2
            _ = p ^ (b + 1) := by rw [pow_succ, mul_comm]
            _ ≤ p ^ a := Nat.pow_le_pow_right hp_prime.pos (by omega)
        omega

private lemma smooth_le_36_fin :
    ∀ a : Fin 6, ∀ b : Fin 4, 1 < 2 ^ a.val * 3 ^ b.val → 2 ^ a.val * 3 ^ b.val ≤ 36 →
      ¬ (2 ^ a.val * 3 ^ b.val).Prime →
      2 ^ a.val * 3 ^ b.val = 4 ∨ 2 ^ a.val * 3 ^ b.val = 6 ∨ 2 ^ a.val * 3 ^ b.val = 8 ∨
      2 ^ a.val * 3 ^ b.val = 9 ∨ 2 ^ a.val * 3 ^ b.val = 12 ∨ 2 ^ a.val * 3 ^ b.val = 16 ∨
      2 ^ a.val * 3 ^ b.val = 18 ∨ 2 ^ a.val * 3 ^ b.val = 24 ∨ 2 ^ a.val * 3 ^ b.val = 27 ∨
      2 ^ a.val * 3 ^ b.val = 32 ∨ 2 ^ a.val * 3 ^ b.val = 36 := by
  decide

private lemma smooth_le_36_cases {m : ℕ} (hm1 : 1 < m) (hm36 : m ≤ 36)
    (hnp : ¬ m.Prime) (hsm : ∀ p ∈ m.primeFactors, p < 5) :
    m = 4 ∨ m = 6 ∨ m = 8 ∨ m = 9 ∨ m = 12 ∨ m = 16 ∨ m = 18 ∨
      m = 24 ∨ m = 27 ∨ m = 32 ∨ m = 36 := by
  obtain ⟨a, b, rfl⟩ := eq_pow_two_mul_pow_three_of_smooth (by omega) hsm
  have ha : a ≤ 5 := by
    by_contra hgt
    push Not at hgt
    have h1 : 2 ^ 6 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hgt
    have h2 : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
    nlinarith
  have hb : b ≤ 3 := by
    by_contra hgt
    push Not at hgt
    have h1 : 3 ^ 4 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) hgt
    have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
    nlinarith
  exact smooth_le_36_fin ⟨a, by omega⟩ ⟨b, by omega⟩ hm1 hm36 hnp

private lemma no_three_smooth_composite_span4 {n k : ℕ} (hk5 : k ≤ 5)
    (hcomp : ∀ i : Fin k, (n + i).Composite)
    {i₁ i₂ i₃ : Fin k} (h12 : i₁.val < i₂.val) (h23 : i₂.val < i₃.val)
    (hs1 : ∀ p ∈ (n + i₁.val).primeFactors, p < 5)
    (hs2 : ∀ p ∈ (n + i₂.val).primeFactors, p < 5)
    (hs3 : ∀ p ∈ (n + i₃.val).primeFactors, p < 5) : False := by
  have hle36 : n + i₃.val ≤ 36 :=
    smooth_pair_le_36 (u := n + i₁.val) (v := n + i₃.val)
      (by have := (hcomp i₁).1; omega) (by omega) (by omega) hs1 hs3
  have hc1 := smooth_le_36_cases (hcomp i₁).1 (by omega) (hcomp i₁).2 hs1
  have hc2 := smooth_le_36_cases (hcomp i₂).1 (by omega) (hcomp i₂).2 hs2
  have hc3 := smooth_le_36_cases (hcomp i₃).1 hle36 (hcomp i₃).2 hs3
  have hspan : (n + i₃.val) - (n + i₁.val) ≤ 4 := by omega
  have hno5 : ¬ (n + i₁.val ≤ 5 ∧ 5 ≤ n + i₃.val) := by
    rintro ⟨hl, hu⟩
    have hlt : 5 - n < k := by omega
    have hc := hcomp ⟨5 - n, hlt⟩
    have hadd : n + (5 - n) = 5 := by omega
    rw [hadd] at hc
    exact hc.2 (by decide)
  have hno7 : ¬ (n + i₁.val ≤ 7 ∧ 7 ≤ n + i₃.val) := by
    rintro ⟨hl, hu⟩
    have hlt : 7 - n < k := by omega
    have hc := hcomp ⟨7 - n, hlt⟩
    have hadd : n + (7 - n) = 7 := by omega
    rw [hadd] at hc
    exact hc.2 (by decide)
  have hno11 : ¬ (n + i₁.val ≤ 11 ∧ 11 ≤ n + i₃.val) := by
    rintro ⟨hl, hu⟩
    have hlt : 11 - n < k := by omega
    have hc := hcomp ⟨11 - n, hlt⟩
    have hadd : n + (11 - n) = 11 := by omega
    rw [hadd] at hc
    exact hc.2 (by decide)
  rcases hc1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · omega
  · omega
  · have h2ge : 9 ≤ n + i₂.val := by
      rcases hc2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> omega
    have h3ge : 12 ≤ n + i₃.val := by
      rcases hc3 with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;> omega
    omega
  · have h2ge : 12 ≤ n + i₂.val := by
      rcases hc2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> omega
    have h3ge : 16 ≤ n + i₃.val := by
      rcases hc3 with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;> omega
    omega
  · have h2ge : 16 ≤ n + i₂.val := by
      rcases hc2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> omega
    have h3ge : 18 ≤ n + i₃.val := by
      rcases hc3 with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;> omega
    omega
  · have h2ge : 18 ≤ n + i₂.val := by
      rcases hc2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> omega
    have h3ge : 24 ≤ n + i₃.val := by
      rcases hc3 with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;> omega
    omega
  · have h2ge : 24 ≤ n + i₂.val := by
      rcases hc2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> omega
    have h3ge : 27 ≤ n + i₃.val := by
      rcases hc3 with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;> omega
    omega
  · have h2ge : 27 ≤ n + i₂.val := by
      rcases hc2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> omega
    have h3ge : 32 ≤ n + i₃.val := by
      rcases hc3 with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;> omega
    omega
  · have h2ge : 32 ≤ n + i₂.val := by
      rcases hc2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> omega
    have h3ge : 36 ≤ n + i₃.val := by
      rcases hc3 with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;> omega
    omega
  · have h2ge : 36 ≤ n + i₂.val := by
      rcases hc2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> omega
    omega
  · omega

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R4.H1 := by
  intro n k hn hk hk5 hcomp _
  have hkn : k ≤ n := by
    by_contra hlt
    push Not at hlt
    obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
    have hdiff : p - n < k := by omega
    have hc := hcomp ⟨p - n, hdiff⟩
    have hadd : n + (p - n) = p := by omega
    rw [hadd] at hc
    exact hc.2 hp
  apply card_of_smooth_card
  let S : Finset (Fin k) := (Finset.univ : Finset (Fin k)).filter
    (fun i : Fin k => ∀ p ∈ (n + i.val).primeFactors, p < k)
  have hS : ∀ i ∈ S, ∀ p ∈ (n + i.val).primeFactors, p < k :=
    fun i hi => (Finset.mem_filter.mp hi).2
  have hS2 : S.card ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have hcard3 : 3 ≤ S.card := by omega
    obtain ⟨a, ha, S1, hS1_eq, ha_not⟩ :
        ∃ a ∈ S, ∃ S1 : Finset (Fin k), S = insert a S1 ∧ a ∉ S1 := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact ⟨a, ha, S.erase a, (Finset.insert_erase ha).symm, Finset.notMem_erase a S⟩
    have hS1_card : 2 ≤ S1.card := by
      rw [hS1_eq, Finset.card_insert_of_notMem ha_not] at hcard3
      omega
    obtain ⟨b, hb1, c, hc1, hbc⟩ := Finset.one_lt_card.mp (by omega : 1 < S1.card)
    have hb : b ∈ S := by rw [hS1_eq]; exact Finset.mem_insert_of_mem hb1
    have hc : c ∈ S := by rw [hS1_eq]; exact Finset.mem_insert_of_mem hc1
    have hab : a ≠ b := fun h => ha_not (h ▸ hb1)
    have hac : a ≠ c := fun h => ha_not (h ▸ hc1)
    have hab_v : a.val ≠ b.val := fun hv => hab (Fin.ext hv)
    have hac_v : a.val ≠ c.val := fun hv => hac (Fin.ext hv)
    have hbc_v : b.val ≠ c.val := fun hv => hbc (Fin.ext hv)
    have hsa : ∀ p ∈ (n + a.val).primeFactors, p < 5 :=
      fun p hp => lt_of_lt_of_le (hS a ha p hp) hk5
    have hsb : ∀ p ∈ (n + b.val).primeFactors, p < 5 :=
      fun p hp => lt_of_lt_of_le (hS b hb p hp) hk5
    have hsc : ∀ p ∈ (n + c.val).primeFactors, p < 5 :=
      fun p hp => lt_of_lt_of_le (hS c hc p hp) hk5
    rcases lt_or_gt_of_ne hab_v with h1 | h1 <;>
      rcases lt_or_gt_of_ne hbc_v with h2 | h2 <;>
      rcases lt_or_gt_of_ne hac_v with h3 | h3
    · exact no_three_smooth_composite_span4 hk5 hcomp h1 h2 hsa hsb hsc
    · omega
    · exact no_three_smooth_composite_span4 hk5 hcomp h3 h2 hsa hsc hsb
    · exact no_three_smooth_composite_span4 hk5 hcomp h3 h1 hsc hsa hsb
    · exact no_three_smooth_composite_span4 hk5 hcomp h1 h3 hsb hsa hsc
    · exact no_three_smooth_composite_span4 hk5 hcomp h2 h3 hsb hsc hsa
    · omega
    · exact no_three_smooth_composite_span4 hk5 hcomp h2 h1 hsc hsb hsa
  exact hall_of_card_le_two hkn hcomp S hS2
