import OMAStatements.S_arxiv_2305_12007_c2

namespace OMA.P_arxiv_2305_12007_c2

open OMA.S_arxiv_2305_12007_c2
open ArithmeticFunction (moebius)

/-! ### Section 1: Basic properties of `vonSterneck` and `ramanujanSum` -/

private lemma totient_div_gcd_dvd (d r : ℕ) (_hd : 0 < d) :
    (d / d.gcd r).totient ∣ d.totient := by
  exact Nat.totient_dvd_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d r))

private lemma vonSterneck_eq_cast (d r : ℕ) (hd : 0 < d) :
    (vonSterneck d r : ℤ) * ((d / d.gcd r).totient : ℤ) =
      (d.totient : ℤ) * moebius (d / d.gcd r) := by
  unfold vonSterneck
  have hdvd := totient_div_gcd_dvd d r hd
  have hmul : (d.totient / (d / d.gcd r).totient) * (d / d.gcd r).totient = d.totient :=
    Nat.div_mul_cancel hdvd
  calc ((d.totient / (d / d.gcd r).totient : ℕ) : ℤ) * moebius (d / d.gcd r) *
        ((d / d.gcd r).totient : ℤ)
      = (((d.totient / (d / d.gcd r).totient) * (d / d.gcd r).totient : ℕ) : ℤ) *
        moebius (d / d.gcd r) := by push_cast; ring
    _ = (d.totient : ℤ) * moebius (d / d.gcd r) := by rw [hmul]

private lemma vonSterneck_one (r : ℕ) : vonSterneck 1 r = 1 := by
  simp [vonSterneck]

private lemma vonSterneck_eq_of_gcd_eq {d r₁ r₂ : ℕ} (h : d.gcd r₁ = d.gcd r₂) :
    vonSterneck d r₁ = vonSterneck d r₂ := by
  simp [vonSterneck, h]

private lemma vonSterneck_prime_pow (q a n : ℕ) (hq : q.Prime) (ha : 1 ≤ a) :
    vonSterneck (q ^ a) n =
      if q ^ a ∣ n then ((q ^ a).totient : ℤ)
      else if q ^ (a - 1) ∣ n then -((q ^ (a - 1) : ℕ) : ℤ)
      else 0 := by
  have hpos : 0 < q ^ a := pow_pos hq.pos a
  have hg_dvd : (q ^ a).gcd n ∣ q ^ a := Nat.gcd_dvd_left _ _
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hq).mp hg_dvd
  have hdiv : q ^ a / (q ^ a).gcd n = q ^ (a - j) := by
    rw [hj_eq]
    have hqpow : q ^ a = q ^ j * q ^ (a - j) := by rw [← pow_add, Nat.add_sub_cancel' hj_le]
    rw [hqpow, Nat.mul_div_cancel_left _ (pow_pos hq.pos j)]
  have hjdvd : ∀ k : ℕ, k ≤ a → (q ^ k ∣ n ↔ k ≤ j) := by
    intro k hk
    constructor
    · intro hkn
      have hkg : q ^ k ∣ (q ^ a).gcd n := Nat.dvd_gcd (Nat.pow_dvd_pow q hk) hkn
      rw [hj_eq] at hkg
      exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hkg
    · intro hkj
      exact dvd_trans (Nat.pow_dvd_pow q hkj) (hj_eq ▸ Nat.gcd_dvd_right (q ^ a) n)
  unfold vonSterneck
  rw [hdiv]
  by_cases h1 : q ^ a ∣ n
  · have hja : j = a := le_antisymm hj_le ((hjdvd a le_rfl).mp h1)
    simp [h1, hja]
  · simp only [h1, ite_false]
    have hja : j < a := lt_of_le_of_ne hj_le (fun heq => h1 ((hjdvd a le_rfl).mpr heq.ge))
    by_cases h2 : q ^ (a - 1) ∣ n
    · have hj_ge : a - 1 ≤ j := (hjdvd (a - 1) (Nat.sub_le a 1)).mp h2
      have hsub : a - j = 1 := by omega
      simp only [h2, ite_true, hsub, pow_one]
      have hphi_q : (q.totient : ℕ) = q - 1 := Nat.totient_prime hq
      have hphi_qa : (q ^ a).totient = q ^ (a - 1) * (q - 1) := by
        have := Nat.totient_prime_pow hq (by omega : 0 < a); exact this
      have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
      rw [hphi_qa, hphi_q, Nat.mul_div_cancel _ hq1_pos,
          ArithmeticFunction.moebius_apply_prime hq]
      ring
    · have hj_lt : j < a - 1 := by
        by_contra hge
        exact h2 ((hjdvd (a - 1) (Nat.sub_le a 1)).mpr (by omega))
      have hsub : 2 ≤ a - j := by omega
      simp only [h2, ite_false]
      rw [ArithmeticFunction.moebius_apply_prime_pow hq (by omega : a - j ≠ 0),
          if_neg (by omega : a - j ≠ 1)]
      simp

private lemma coprime_gcd_mul_eq {m n r : ℕ} (hmn : Nat.Coprime m n) :
    (m * n).gcd r = m.gcd r * n.gcd r := by
  by_cases hm0 : m = 0
  · subst hm0; have hn1 : n = 1 := Nat.coprime_zero_left n |>.mp hmn; subst hn1; simp
  by_cases hn0 : n = 0
  · subst hn0; have hm1 : m = 1 := Nat.coprime_zero_right m |>.mp hmn; subst hm1; simp
  have hcm : Nat.Coprime (m.gcd r) (n.gcd r) :=
    (hmn.coprime_dvd_left (Nat.gcd_dvd_left m r)).coprime_dvd_right (Nat.gcd_dvd_left n r)
  apply Nat.dvd_antisymm
  · set d := (m * n).gcd r
    have hdg : d ∣ m * n := Nat.gcd_dvd_left _ _
    have hdr : d ∣ r := Nat.gcd_dvd_right _ _
    have hdm : d.gcd m ∣ d := Nat.gcd_dvd_left d m
    have hd_dvd_mul : d / d.gcd m ∣ n := by
      by_cases h0 : d.gcd m = 0
      · exact absurd (Nat.gcd_eq_zero_iff.mp h0).2 hm0
      · have hco : Nat.Coprime (d / d.gcd m) (m / d.gcd m) :=
          Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero h0)
        have hd_mul : d / d.gcd m ∣ (m / d.gcd m) * n := by
          obtain ⟨t, ht⟩ := hdg
          have hmul : d.gcd m * (d / d.gcd m * t) = d.gcd m * (m / d.gcd m * n) := by
            calc d.gcd m * (d / d.gcd m * t) = d * t := by rw [← mul_assoc, Nat.mul_div_cancel' hdm]
              _ = m * n := ht.symm
              _ = d.gcd m * (m / d.gcd m * n) := by
                  rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d m)]
          exact ⟨t, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0) hmul.symm⟩
        exact hco.dvd_of_dvd_mul_left hd_mul
    have hd_div_gn : d / d.gcd m ∣ d.gcd n :=
      Nat.dvd_gcd (Nat.div_dvd_of_dvd hdm) hd_dvd_mul
    have hd_split : d ∣ d.gcd m * d.gcd n := by
      conv_lhs => rw [← Nat.mul_div_cancel' hdm]
      exact mul_dvd_mul_left (d.gcd m) hd_div_gn
    exact dvd_trans hd_split (mul_dvd_mul
      (Nat.dvd_gcd (Nat.gcd_dvd_right d m) (dvd_trans hdm hdr))
      (Nat.dvd_gcd (Nat.gcd_dvd_right d n) (dvd_trans (Nat.gcd_dvd_left d n) hdr)))
  · exact hcm.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left m r) (dvd_mul_right m n)) (Nat.gcd_dvd_right m r))
      (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left n r) (dvd_mul_left n m)) (Nat.gcd_dvd_right n r))

private lemma vonSterneck_coprime_mul {m n : ℕ} (hmn : Nat.Coprime m n) (r : ℕ) :
    vonSterneck (m * n) r = vonSterneck m r * vonSterneck n r := by
  by_cases hm : m = 0
  · subst hm; simp [vonSterneck]
  by_cases hn : n = 0
  · subst hn; simp [vonSterneck]
  have hm0 : 0 < m := Nat.pos_of_ne_zero hm
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  have hgcd : (m * n).gcd r = m.gcd r * n.gcd r := coprime_gcd_mul_eq hmn
  have hdiv : m * n / (m * n).gcd r = (m / m.gcd r) * (n / n.gcd r) := by
    rw [hgcd, Nat.mul_div_mul_comm (Nat.gcd_dvd_left m r) (Nat.gcd_dvd_left n r)]
  have hcop_div : Nat.Coprime (m / m.gcd r) (n / n.gcd r) :=
    hmn.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m r))
      |>.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n r))
  have hphi1 : (m * n).totient = m.totient * n.totient := Nat.totient_mul hmn
  have hphi2 : ((m / m.gcd r) * (n / n.gcd r)).totient =
      (m / m.gcd r).totient * (n / n.gcd r).totient := Nat.totient_mul hcop_div
  have hmu : moebius ((m / m.gcd r) * (n / n.gcd r)) =
      moebius (m / m.gcd r) * moebius (n / n.gcd r) :=
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_div
  have hd1 := totient_div_gcd_dvd m r hm0
  have hd2 := totient_div_gcd_dvd n r hn0
  have hdiv_nat : (m.totient * n.totient) / ((m / m.gcd r).totient * (n / n.gcd r).totient) =
      (m.totient / (m / m.gcd r).totient) * (n.totient / (n / n.gcd r).totient) :=
    Nat.mul_div_mul_comm hd1 hd2
  unfold vonSterneck
  rw [hdiv, hphi1, hphi2, hmu, hdiv_nat]
  push_cast; ring

private lemma vonSterneck_factorisation (m n x y : ℕ) (hcop : Nat.Coprime (m * x) (n * y)) :
    vonSterneck (m * n) (x * y) = vonSterneck m x * vonSterneck n y := by
  have hmn : Nat.Coprime m n := (hcop.coprime_dvd_left (dvd_mul_right m x)).coprime_dvd_right (dvd_mul_right n y)
  have hmy' : Nat.Coprime m y := (hcop.coprime_dvd_left (dvd_mul_right m x)).coprime_dvd_right (dvd_mul_left y n)
  have hnx' : Nat.Coprime n x := (hcop.symm.coprime_dvd_left (dvd_mul_right n y)).coprime_dvd_right (dvd_mul_left x m)
  rw [vonSterneck_coprime_mul hmn (x * y)]
  have h1 : m.gcd (x * y) = m.gcd x := by
    rw [Nat.gcd_comm m (x * y), mul_comm x y, hmy'.symm.gcd_mul_left_cancel x, Nat.gcd_comm]
  have h2 : n.gcd (x * y) = n.gcd y := by
    rw [Nat.gcd_comm n (x * y), hnx'.symm.gcd_mul_left_cancel y, Nat.gcd_comm]
  rw [vonSterneck_eq_of_gcd_eq h1, vonSterneck_eq_of_gcd_eq h2]

private lemma sum_divisors_vonSterneck (d r : ℕ) (hd : 0 < d) :
    (∑ e ∈ d.divisors, vonSterneck e r) = if d ∣ r then (d : ℤ) else 0 := by
  -- Prove by strong induction peeling off prime powers via coprime multiplicativity
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h1 : d = 1
    · subst h1; simp [vonSterneck]
    have hgt : 1 < d := by omega
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd h1
    set a : ℕ := d.factorization q
    have ha : 1 ≤ a := Nat.pos_of_ne_zero (by
      intro h0
      exact absurd hqd (by
        have := Nat.Prime.dvd_iff_one_le_factorization hq hd.ne'
        omega))
    set m : ℕ := d / q ^ a
    have hqa_dvd : q ^ a ∣ d := Nat.ordProj_dvd d q
    have hdm : q ^ a * m = d := Nat.mul_div_cancel' hqa_dvd
    have hm_pos : 0 < m := by
      have : 0 < q ^ a * m := hdm.symm ▸ hd
      exact Nat.pos_of_mul_pos_left this

    have hpp : ∀ k : ℕ, (∑ e ∈ (q ^ k).divisors, vonSterneck e r) =
        if q ^ k ∣ r then ((q ^ k : ℕ) : ℤ) else 0 := by
      intro k
      induction k with
      | zero => simp [vonSterneck]
      | succ k ihk =>
        rw [Nat.divisors_prime_pow hq (k + 1), Finset.sum_map, Finset.sum_range_succ]
        simp only [Function.Embedding.coeFn_mk]
        have hprev : (∑ x ∈ Finset.range (k + 1), vonSterneck (q ^ x) r) =
            ∑ e ∈ (q ^ k).divisors, vonSterneck e r := by
          rw [Nat.divisors_prime_pow hq k, Finset.sum_map]; rfl
        rw [hprev, ihk, vonSterneck_prime_pow q (k + 1) r hq (by omega)]
        simp only [Nat.add_sub_cancel]
        by_cases hkr : q ^ k ∣ r
        · by_cases hk1 : q ^ (k + 1) ∣ r
          · simp only [hkr, hk1, ite_true]
            have htot : (q ^ (k + 1)).totient = q ^ k * (q - 1) := by
              exact Nat.totient_prime_pow hq (Nat.succ_pos k)
            rw [htot]
            have hq1 : 1 ≤ q := hq.pos
            rw [show ((q ^ k * (q - 1) : ℕ) : ℤ) = (q : ℤ) ^ k * ((q : ℤ) - 1) by
              rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq1, Nat.cast_one]]
            push_cast; ring
          · simp [hkr, hk1]
        · have hk1 : ¬ q ^ (k + 1) ∣ r := fun h => hkr (dvd_trans (Nat.pow_dvd_pow q (Nat.le_succ k)) h)
          simp [hkr, hk1]
    by_cases hm1 : m = 1
    · have : d = q ^ a := by rw [← hdm, hm1, mul_one]
      rw [this]; exact hpp a
    · have hm_lt : m < d := by
        rw [← hdm]; exact lt_mul_of_one_lt_left hm_pos (one_lt_pow₀ hq.one_lt (by omega))
      have hcop' : Nat.Coprime (q ^ a) m := (Nat.coprime_ordCompl hq hd.ne').pow_left a
      have hsum_mul : (∑ e ∈ (q ^ a * m).divisors, vonSterneck e r) =
          (∑ e₁ ∈ (q ^ a).divisors, vonSterneck e₁ r) * (∑ e₂ ∈ m.divisors, vonSterneck e₂ r) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        symm
        refine Finset.sum_bij (fun (p : ℕ × ℕ) _ => p.1 * p.2) ?_ ?_ ?_ ?_
        · intro ⟨e₁, e₂⟩ hp
          simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
          exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero (pow_ne_zero a hq.ne_zero) hm_pos.ne'⟩
        · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
          simp only [Finset.mem_product, Nat.mem_divisors] at h1 h2
          have hc1 : Nat.Coprime a₁ b₂ :=
            (hcop'.coprime_dvd_left h1.1.1).coprime_dvd_right h2.2.1
          have hc2 : Nat.Coprime a₂ b₁ :=
            (hcop'.coprime_dvd_left h2.1.1).coprime_dvd_right h1.2.1
          have ha_eq : a₁ = a₂ := Nat.dvd_antisymm
            (hc1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a₁ b₁))
            (hc2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right a₂ b₂))
          subst ha_eq
          have hb_eq : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos h1.1.1 (pow_pos hq.pos a)) heq
          subst hb_eq; rfl
        · intro e he
          simp only [Nat.mem_divisors] at he
          refine ⟨(e.gcd (q ^ a), e.gcd m), ?_, ?_⟩
          · simp only [Finset.mem_product, Nat.mem_divisors]
            exact ⟨⟨Nat.gcd_dvd_right _ _, pow_ne_zero a hq.ne_zero⟩,
              ⟨Nat.gcd_dvd_right _ _, hm_pos.ne'⟩⟩
          · dsimp only
            exact (by rw [Nat.gcd_comm e (q ^ a), Nat.gcd_comm e m, ← coprime_gcd_mul_eq hcop', Nat.gcd_comm, Nat.gcd_eq_left he.1])
        · intro ⟨e₁, e₂⟩ hp
          simp only [Finset.mem_product, Nat.mem_divisors] at hp
          exact (vonSterneck_coprime_mul
            ((hcop'.coprime_dvd_left hp.1.1).coprime_dvd_right hp.2.1) r).symm
      rw [← hdm, hsum_mul, hpp a, ih m hm_lt hm_pos]
      by_cases h1r : q ^ a ∣ r <;> by_cases h2r : m ∣ r
      · have : q ^ a * m ∣ r := hcop'.mul_dvd_of_dvd_of_dvd h1r h2r
        simp [h1r, h2r, this]
      · have : ¬ q ^ a * m ∣ r := fun h => h2r (dvd_trans (dvd_mul_left m (q ^ a)) h)
        simp [h1r, h2r, this]
      · have : ¬ q ^ a * m ∣ r := fun h => h1r (dvd_trans (dvd_mul_right (q ^ a) m) h)
        simp [h1r, h2r, this]
      · have : ¬ q ^ a * m ∣ r := fun h => h1r (dvd_trans (dvd_mul_right (q ^ a) m) h)
        simp [h1r, h2r, this]

private lemma sum_divisors_ramanujanSum (d r : ℕ) (hd : 0 < d) :
    (∑ e ∈ d.divisors, ramanujanSum e r) = if d ∣ r then (d : ℂ) else 0 := by
  have : NeZero d := ⟨hd.ne'⟩
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / d)) d :=
    Complex.isPrimitiveRoot_exp d hd.ne'
  -- Bijection between ⋃_{e | d} primitiveRoots e ℂ and Finset.range d via k ↦ ζ^k
  have hdisj : Set.PairwiseDisjoint (d.divisors : Set ℕ) (fun e => primitiveRoots e ℂ) := by
    intro e₁ he₁ e₂ he₂ hne
    show Disjoint (primitiveRoots e₁ ℂ) (primitiveRoots e₂ ℂ)
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have he₁p : 0 < e₁ := Nat.pos_of_mem_divisors (Finset.mem_coe.mp he₁)
    have he₂p : 0 < e₂ := Nat.pos_of_mem_divisors (Finset.mem_coe.mp he₂)
    exact hne (((mem_primitiveRoots he₁p).mp hz₁).unique ((mem_primitiveRoots he₂p).mp hz₂))
  have hbiu : d.divisors.biUnion (fun e => primitiveRoots e ℂ) =
      (Finset.range d).image (fun k : ℕ => (Complex.exp (2 * Real.pi * Complex.I / d)) ^ k) := by
    ext z
    simp only [Finset.mem_biUnion, Nat.mem_divisors, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨e, ⟨hed, _⟩, hze⟩
      have hep : 0 < e := Nat.pos_of_dvd_of_pos hed hd
      have hzp : IsPrimitiveRoot z e := (mem_primitiveRoots hep).mp hze
      have hzd : z ^ d = 1 := by
        obtain ⟨m, rfl⟩ := hed; rw [pow_mul, hzp.pow_eq_one, one_pow]
      obtain ⟨k, hk, rfl⟩ := hζ.eq_pow_of_pow_eq_one hzd
      exact ⟨k, hk, rfl⟩
    · rintro ⟨k, _, rfl⟩
      set w := (Complex.exp (2 * Real.pi * Complex.I / d)) ^ k
      have hwd : w ^ d = 1 := by dsimp [w]; rw [← pow_mul, mul_comm _ d, pow_mul, hζ.pow_eq_one, one_pow]
      set e := orderOf w
      have hed : e ∣ d := orderOf_dvd_of_pow_eq_one hwd
      have hep : 0 < e := Nat.pos_of_dvd_of_pos hed hd
      exact ⟨e, ⟨hed, hd.ne'⟩, (mem_primitiveRoots hep).mpr (IsPrimitiveRoot.orderOf w)⟩
  have hsum_biu : (∑ e ∈ d.divisors, ramanujanSum e r) =
      ∑ k ∈ Finset.range d, ((Complex.exp (2 * Real.pi * Complex.I / d)) ^ r) ^ k := by
    unfold ramanujanSum
    rw [← Finset.sum_biUnion hdisj, hbiu, Finset.sum_image]
    · refine Finset.sum_congr rfl fun k _ => by rw [← pow_mul, mul_comm k r, pow_mul]
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (Complex.exp (2 * Real.pi * Complex.I / d)) ^ (k₂ - k₁) = 1 := by
          have hz : (Complex.exp (2 * Real.pi * Complex.I / d)) ^ k₁ ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
          apply mul_left_cancel₀ hz
          dsimp only at heq; rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, heq]
        have hdvd : d ∣ k₂ - k₁ := hζ.dvd_of_pow_eq_one (k₂ - k₁) h1
        have := Nat.le_of_dvd (by omega) hdvd; omega
      · have h1 : (Complex.exp (2 * Real.pi * Complex.I / d)) ^ (k₁ - k₂) = 1 := by
          have hz : (Complex.exp (2 * Real.pi * Complex.I / d)) ^ k₂ ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
          apply mul_left_cancel₀ hz
          dsimp only at heq; rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one, heq]
        have hdvd : d ∣ k₁ - k₂ := hζ.dvd_of_pow_eq_one (k₁ - k₂) h1
        have := Nat.le_of_dvd (by omega) hdvd; omega
  rw [hsum_biu]
  set ω : ℂ := (Complex.exp (2 * Real.pi * Complex.I / d)) ^ r
  by_cases hdr : d ∣ r
  · have hω1 : ω = 1 := by
      obtain ⟨k, rfl⟩ := hdr; dsimp [ω]; rw [pow_mul, hζ.pow_eq_one, one_pow]
    rw [if_pos hdr]; simp [hω1]
  · have hωne : ω ≠ 1 := by
      intro h1
      exact hdr (hζ.dvd_of_pow_eq_one r h1)
    have hωd : ω ^ d = 1 := by dsimp [ω]; rw [← pow_mul, mul_comm _ d, pow_mul, hζ.pow_eq_one, one_pow]
    have hgeom : (∑ k ∈ Finset.range d, ω ^ k) * (ω - 1) = ω ^ d - 1 := geom_sum_mul ω d
    rw [hωd, sub_self] at hgeom
    have hzero : ∑ k ∈ Finset.range d, ω ^ k = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hωne)
    simp [hdr, hzero]

private lemma ramanujanSum_eq_vonSterneck (d r : ℕ) (hd : 0 < d) :
    ramanujanSum d r = (vonSterneck d r : ℂ) := by
  let f₁ : ℕ → ℂ := fun e => if e = 0 then 0 else ramanujanSum e r
  let f₂ : ℕ → ℂ := fun e => if e = 0 then 0 else (vonSterneck e r : ℂ)
  let g : ℕ → ℂ := fun e => if e = 0 then 0 else if e ∣ r then (e : ℂ) else 0
  have h1 : ∀ n : ℕ, 0 < n → (∑ e ∈ n.divisors, f₁ e) = g n := by
    intro n hn
    have : (∑ e ∈ n.divisors, f₁ e) = ∑ e ∈ n.divisors, ramanujanSum e r :=
      Finset.sum_congr rfl fun e he => by simp [f₁, (Nat.pos_of_mem_divisors he).ne']
    rw [this, sum_divisors_ramanujanSum n r hn]; simp [g, hn.ne']
  have h2 : ∀ n : ℕ, 0 < n → (∑ e ∈ n.divisors, f₂ e) = g n := by
    intro n hn
    have : (∑ e ∈ n.divisors, f₂ e) = ((∑ e ∈ n.divisors, vonSterneck e r : ℤ) : ℂ) := by
      push_cast; exact Finset.sum_congr rfl fun e he => by simp [f₂, (Nat.pos_of_mem_divisors he).ne']
    rw [this, sum_divisors_vonSterneck n r hn]; simp only [g, hn.ne', ite_false]; split_ifs <;> simp
  have hf1_eq := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp (fun n hn => h1 n hn)) d hd
  have hf2_eq := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp (fun n hn => h2 n hn)) d hd
  have : f₁ d = f₂ d := by rw [← hf1_eq, ← hf2_eq]
  simpa [f₁, f₂, hd.ne'] using this

/-! ### Section 2: Parent bound (Prop 6), `prop:Ramsum0pm1` -/

private lemma parent_bound (d r : ℕ) (hd : 0 < d) (hr : 0 < r) :
    ‖∑ ζ ∈ primitiveRoots d ℂ, ζ ^ r‖ ≤ (d.totient : ℝ) ∧
    (‖∑ ζ ∈ primitiveRoots d ℂ, ζ ^ r‖ = (d.totient : ℝ) ↔
      (∃ k : ℕ, 1 ≤ k ∧ r = k * d) ∨
      (Even d ∧ ∃ k : ℕ, 1 ≤ k ∧ r = (2 * k - 1) * (d / 2))) := by
  have hram : (∑ ζ ∈ primitiveRoots d ℂ, ζ ^ r) = (vonSterneck d r : ℂ) :=
    ramanujanSum_eq_vonSterneck d r hd
  rw [hram, Complex.norm_intCast]
  set g : ℕ := d / d.gcd r
  have hg_pos : 0 < g := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d r)) (Nat.gcd_pos_of_pos_left r hd)
  have hg_dvd : g ∣ d := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d r)
  have hmul : g * d.gcd r = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d r)
  have hphi_g_pos : 0 < g.totient := Nat.totient_pos.mpr hg_pos
  have hphi_d_pos : 0 < d.totient := Nat.totient_pos.mpr hd
  have hvdvd := totient_div_gcd_dvd d r hd
  have hmu_le : |moebius g| ≤ 1 := by
    by_cases hsf : Squarefree g
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; norm_num
  have hnorm_eq : (|vonSterneck d r| : ℝ) =
      ((d.totient / g.totient : ℕ) : ℝ) * (|moebius g| : ℝ) := by
    unfold vonSterneck; rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hdiv_le : d.totient / g.totient ≤ d.totient := Nat.div_le_self _ _
  have hle : (|vonSterneck d r| : ℝ) ≤ (d.totient : ℝ) := by
    rw [hnorm_eq]
    calc ((d.totient / g.totient : ℕ) : ℝ) * (|moebius g| : ℝ)
        ≤ (d.totient : ℝ) * 1 := mul_le_mul (by exact_mod_cast hdiv_le) (by exact_mod_cast hmu_le)
          (by positivity) (by positivity)
      _ = (d.totient : ℝ) := mul_one _
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    rw [hnorm_eq] at heq
    have hphi_g1 : g.totient = 1 := by
      have h1 : (d.totient / g.totient : ℕ) = d.totient := by
        have hmu1 : (|moebius g| : ℝ) ≤ 1 := by exact_mod_cast hmu_le
        have hd_le : ((d.totient / g.totient : ℕ) : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast hdiv_le
        have hge : (d.totient : ℝ) ≤ ((d.totient / g.totient : ℕ) : ℝ) := by nlinarith
        exact_mod_cast le_antisymm hd_le hge
      have := Nat.div_mul_cancel hvdvd
      rw [h1] at this
      exact Nat.eq_of_mul_eq_mul_left hphi_d_pos (this.trans (mul_one _).symm)
    have hg12 : g = 1 ∨ g = 2 := Nat.totient_eq_one_iff.mp hphi_g1
    rcases hg12 with hg1 | hg2
    · left
      have hd_gcd : d.gcd r = d := by rw [hg1, one_mul] at hmul; exact hmul
      have hdr : d ∣ r := hd_gcd ▸ Nat.gcd_dvd_right d r
      obtain ⟨k, rfl⟩ := hdr
      have hk : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp at hr)
      exact ⟨k, hk, mul_comm d k⟩
    · right
      have hd_even : Even d := ⟨d.gcd r, by rw [hg2] at hmul; linarith⟩
      have hd2 : d.gcd r = d / 2 := by rw [hg2] at hmul; omega
      have hd2_dvd : d / 2 ∣ r := hd2 ▸ Nat.gcd_dvd_right d r
      obtain ⟨m, hm⟩ := hd2_dvd
      have hm_odd : Odd m := by
        by_contra hne
        obtain ⟨t, rfl⟩ := Nat.not_odd_iff_even.mp hne
        have : d ∣ r := ⟨t, by
          have hd2 : 2 * (d / 2) = d := Nat.mul_div_cancel' (even_iff_two_dvd.mp hd_even)
          calc r = d / 2 * (t + t) := hm
            _ = (2 * (d / 2)) * t := by ring
            _ = d * t := by rw [hd2]⟩
        have : d.gcd r = d := Nat.gcd_eq_left this
        have hpos_g : 0 < d.gcd r := Nat.gcd_pos_of_pos_left r hd
        rw [this] at hmul
        have : g * d = 1 * d := by linarith
        have hg1' : g = 1 := Nat.eq_of_mul_eq_mul_right hd this
        omega
      obtain ⟨j, rfl⟩ := hm_odd
      refine ⟨hd_even, j + 1, by omega, ?_⟩
      have : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      rw [this, mul_comm, hm]
  · rintro (⟨k, hk, rfl⟩ | ⟨heven, k, hk, rfl⟩)
    · have hgcd : d.gcd (k * d) = d := Nat.gcd_eq_left (dvd_mul_left d k)
      have hg1 : g = 1 := by dsimp [g]; rw [hgcd, Nat.div_self hd]
      rw [hnorm_eq, hg1]; norm_num
    · set e : ℕ := d / 2
      have hde : d = 2 * e := (Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)).symm
      have hcop : Nat.Coprime 2 (2 * k - 1) :=
        Nat.coprime_two_left.mpr ⟨k - 1, by omega⟩
      have hgcd : d.gcd ((2 * k - 1) * e) = e := by
        rw [hde, Nat.gcd_mul_right 2 e (2 * k - 1), hcop.gcd_eq_one, one_mul]
      have he_pos : 0 < e := by omega
      have hg2 : g = 2 := by
        dsimp [g]; rw [hgcd, hde, Nat.mul_div_cancel 2 he_pos]
      rw [hnorm_eq, hg2]
      have hmu2 : moebius 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
      rw [hmu2]; norm_num

/-! ### Section 3: Coprime multiplicativity helper for divisor sums -/

private lemma sum_divisors_coprime_mul {α : Type*} [CommSemiring α] {n₁ n₂ : ℕ}
    (hcop : Nat.Coprime n₁ n₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (f : ℕ → α) (g : ℕ → α) (h : ℕ → α)
    (hmul : ∀ d₁ d₂ : ℕ, d₁ ∣ n₁ → d₂ ∣ n₂ → h (d₁ * d₂) = f d₁ * g d₂) :
    (∑ d ∈ (n₁ * n₂).divisors, h d) =
      (∑ d₁ ∈ n₁.divisors, f d₁) * (∑ d₂ ∈ n₂.divisors, g d₂) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun (p : ℕ × ℕ) _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro ⟨d₁, d₂⟩ hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hn₁.ne' hn₂.ne'⟩
  · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    simp only [Finset.mem_product, Nat.mem_divisors] at h1 h2
    have hc1 : Nat.Coprime a₁ b₂ := (hcop.coprime_dvd_left h1.1.1).coprime_dvd_right h2.2.1
    have hc2 : Nat.Coprime a₂ b₁ := (hcop.coprime_dvd_left h2.1.1).coprime_dvd_right h1.2.1
    have ha_eq : a₁ = a₂ := Nat.dvd_antisymm
      (hc1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a₁ b₁))
      (hc2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right a₂ b₂))
    subst ha_eq
    have hb_eq : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos h1.1.1 hn₁) heq
    subst hb_eq; rfl
  · intro d hd
    simp only [Nat.mem_divisors] at hd
    refine ⟨(d.gcd n₁, d.gcd n₂), ?_, ?_⟩
    · simp only [Finset.mem_product, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_right _ _, hn₁.ne'⟩, ⟨Nat.gcd_dvd_right _ _, hn₂.ne'⟩⟩
    · dsimp only
      exact (by rw [Nat.gcd_comm d n₁, Nat.gcd_comm d n₂, ← coprime_gcd_mul_eq hcop, Nat.gcd_comm, Nat.gcd_eq_left hd.1])
  · intro ⟨d₁, d₂⟩ hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp
    exact (hmul d₁ d₂ hp.1.1 hp.2.1).symm

private lemma coprime_div_split {n₁ n₂ d : ℕ} (hcop : Nat.Coprime n₁ n₂) (hd : d ∣ n₁ * n₂) :
    ∃ d₁ d₂ : ℕ, d₁ ∣ n₁ ∧ d₂ ∣ n₂ ∧ d = d₁ * d₂ :=
  ⟨d.gcd n₁, d.gcd n₂, Nat.gcd_dvd_right _ _, Nat.gcd_dvd_right _ _,
    (Nat.gcd_eq_left hd).symm.trans (by rw [Nat.gcd_comm d (n₁ * n₂), coprime_gcd_mul_eq hcop, Nat.gcd_comm n₁ d, Nat.gcd_comm n₂ d])⟩

private lemma peel_prime_pow {n : ℕ} (hn : 1 < n) :
    ∃ q a m : ℕ, q.Prime ∧ 1 ≤ a ∧ 0 < m ∧ Nat.Coprime (q ^ a) m ∧ n = q ^ a * m := by
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hn.ne'
  refine ⟨q, n.factorization q, n / q ^ (n.factorization q), hq, ?_, ?_, ?_, ?_⟩
  · exact (hq.dvd_iff_one_le_factorization (by omega)).mp hqd
  · exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n q)) (pow_pos hq.pos _)
  · exact (Nat.coprime_ordCompl hq (by omega)).pow_left _
  · exact (Nat.mul_div_cancel' (Nat.ordProj_dvd n q)).symm

private lemma vonSterneck_diag_coprime_mul {n₁ n₂ d₁ d₂ : ℕ}
    (hcop : Nat.Coprime n₁ n₂) (hd₁ : d₁ ∣ n₁) (hd₂ : d₂ ∣ n₂) :
    vonSterneck (d₁ * d₂) ((n₁ * n₂) / (d₁ * d₂)) =
      vonSterneck d₁ (n₁ / d₁) * vonSterneck d₂ (n₂ / d₂) := by
  have hdiv : (n₁ * n₂) / (d₁ * d₂) = (n₁ / d₁) * (n₂ / d₂) :=
    Nat.mul_div_mul_comm hd₁ hd₂
  rw [hdiv]
  have hcop_all : Nat.Coprime (d₁ * (n₁ / d₁)) (d₂ * (n₂ / d₂)) := by
    rw [Nat.mul_div_cancel' hd₁, Nat.mul_div_cancel' hd₂]; exact hcop
  exact vonSterneck_factorisation d₁ d₂ (n₁ / d₁) (n₂ / d₂) hcop_all

private lemma vonSterneck_cross_coprime_mul {n₁ n₂ k₁ k₂ d₁ d₂ : ℕ}
    (hcop : Nat.Coprime n₁ n₂) (hk₁ : k₁ ∣ n₁) (hk₂ : k₂ ∣ n₂) (hd₁ : d₁ ∣ n₁) (hd₂ : d₂ ∣ n₂) :
    vonSterneck (k₁ * k₂) ((n₁ * n₂) / (d₁ * d₂)) =
      vonSterneck k₁ (n₁ / d₁) * vonSterneck k₂ (n₂ / d₂) := by
  have hdiv : (n₁ * n₂) / (d₁ * d₂) = (n₁ / d₁) * (n₂ / d₂) :=
    Nat.mul_div_mul_comm hd₁ hd₂
  rw [hdiv]
  have hc1 : k₁ * (n₁ / d₁) ∣ n₁ * n₁ := mul_dvd_mul hk₁ (Nat.div_dvd_of_dvd hd₁)
  have hc2 : k₂ * (n₂ / d₂) ∣ n₂ * n₂ := mul_dvd_mul hk₂ (Nat.div_dvd_of_dvd hd₂)
  have hcop_all : Nat.Coprime (k₁ * (n₁ / d₁)) (k₂ * (n₂ / d₂)) :=
    ((hcop.mul_left hcop).mul_right (hcop.mul_left hcop)).coprime_dvd_left hc1
      |>.coprime_dvd_right hc2
  exact vonSterneck_factorisation k₁ k₂ (n₁ / d₁) (n₂ / d₂) hcop_all

/-! ### Section 4: `prop:Ramsum0pm1` -/

private lemma ram_sqfree (n d : ℕ) (hn : Squarefree n) (hd : d ∣ n) :
    vonSterneck d (n / d) = moebius d ∧ |vonSterneck d (n / d)| = 1 := by
  have hd_sf : Squarefree d := hn.squarefree_of_dvd hd
  have hcop : Nat.Coprime d (n / d) := by
    by_contra hnc
    obtain ⟨p, hp, hpd, hpnd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hp2 : p * p ∣ d * (n / d) := mul_dvd_mul hpd hpnd
    rw [Nat.mul_div_cancel' hd] at hp2
    exact absurd (hn p hp2) hp.not_isUnit
  have hmu : |moebius d| = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hd_sf]
    simp
  have hval : vonSterneck d (n / d) = moebius d := by
    unfold vonSterneck
    rw [hcop.gcd_eq_one, Nat.div_one, Nat.div_self (Nat.totient_pos.mpr (by
      exact Nat.pos_of_ne_zero (by rintro rfl; exact not_squarefree_zero hd_sf)))]
    simp
  exact ⟨hval, hval ▸ hmu⟩

private lemma ram_4m (m d : ℕ) (hm : Odd m) (hsf : Squarefree m) (hd : d ∣ 4 * m) :
    (Squarefree d → |vonSterneck d (4 * m / d)| = 1) ∧
    (4 ∣ d → vonSterneck d (4 * m / d) = 0) := by
  have hm_pos : 0 < m := by obtain ⟨t, rfl⟩ := hm; omega
  have hcop4m : Nat.Coprime 4 m := (Nat.coprime_two_left.mpr hm).pow_left 2
  obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := coprime_div_split hcop4m hd
  rw [vonSterneck_diag_coprime_mul hcop4m hd₁ hd₂]
  have ⟨_, h2abs⟩ := ram_sqfree m d₂ hsf hd₂
  have hcases : d₁ = 1 ∨ d₁ = 2 ∨ d₁ = 4 := by
    have := (Nat.dvd_prime_pow Nat.prime_two).mp (show d₁ ∣ 2 ^ 2 by simpa using hd₁)
    obtain ⟨j, hj, rfl⟩ := this
    interval_cases j <;> simp
  constructor
  · intro hd_sf
    rcases hcases with rfl | rfl | rfl
    · have : vonSterneck 1 (4 / 1) = 1 := vonSterneck_one _
      rw [this, one_mul, h2abs]
    · have : vonSterneck 2 (4 / 2) = 1 := by
        rw [show vonSterneck 2 (4 / 2) = vonSterneck (2 ^ 1) 2 by norm_num, vonSterneck_prime_pow 2 1 2 Nat.prime_two (by norm_num)]
        norm_num
      rw [this, one_mul, h2abs]
    · exfalso
      have h2u := hd_sf 2 (dvd_trans (by norm_num : 2 * 2 ∣ 4) (dvd_mul_right 4 d₂))
      exact Nat.prime_two.not_isUnit h2u
  · intro h4d
    have h4d1 : 4 ∣ d₁ := (hcop4m.coprime_dvd_right hd₂).dvd_of_dvd_mul_right h4d
    rcases hcases with rfl | rfl | rfl
    · norm_num at h4d1
    · norm_num at h4d1
    · have : vonSterneck 4 (4 / 4) = 0 := by
        rw [show vonSterneck 4 (4 / 4) = vonSterneck (2 ^ 2) 1 by norm_num, vonSterneck_prime_pow 2 2 1 Nat.prime_two (by norm_num)]
        norm_num
      rw [this, zero_mul]

private lemma prop_ramsum0pm1 (n : ℕ) (hn : 1 ≤ n) :
    (∀ d ∈ n.divisors,
        vonSterneck d (n / d) = -1 ∨ vonSterneck d (n / d) = 0 ∨ vonSterneck d (n / d) = 1) ↔
      Squarefree n ∨ ∃ m : ℕ, Odd m ∧ Squarefree m ∧ n = 4 * m := by
  constructor
  · intro hall
    have habs_le : ∀ d : ℕ, d ∣ n → |vonSterneck d (n / d)| ≤ 1 := by
      intro d hd
      have := hall d (Nat.mem_divisors.mpr ⟨hd, by omega⟩)
      rcases this with h | h | h <;> simp [h]
    -- First show no prime power p^a with p odd and a ≥ 2, and no 8 = 2^3, divides n
    have hno_odd_sq : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p ^ 2 ∣ n) := by
      intro p hp hp2 hpd
      have hnd := habs_le p (dvd_trans (by rw [sq]; exact dvd_mul_right p p) hpd)
      have hp_dvd_nd : p ∣ n / p := by
        obtain ⟨t, ht⟩ := hpd
        have : n / p = p * t := by
          rw [ht, sq, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
        exact ⟨t, this⟩
      have hval : vonSterneck p (n / p) = ((p - 1 : ℕ) : ℤ) := by
        have := vonSterneck_prime_pow p 1 (n / p) hp le_rfl
        simpa [hp_dvd_nd, Nat.totient_prime hp] using this
      rw [hval, abs_of_nonneg (Nat.cast_nonneg _)] at hnd
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      omega
    have hno_8 : ¬ (8 ∣ n) := by
      intro h8d
      have hnd := habs_le 4 (dvd_trans (by norm_num : 4 ∣ 8) h8d)
      have h2_dvd : 2 ∣ n / 4 := by
        obtain ⟨t, ht⟩ := h8d
        exact ⟨t, by rw [ht]; omega⟩
      have h4_or : vonSterneck 4 (n / 4) = 2 ∨ vonSterneck 4 (n / 4) = -2 := by
        have := vonSterneck_prime_pow 2 2 (n / 4) Nat.prime_two (by norm_num)
        rw [show (2 : ℕ) ^ 2 = 4 by norm_num, show (2 : ℕ) ^ (2 - 1) = 2 by norm_num] at this
        by_cases h4n : 4 ∣ n / 4
        · left; simp [h4n] at this; exact this
        · right; simp [h4n, h2_dvd] at this; exact this
      rcases h4_or with h | h <;> (rw [h] at hnd; norm_num at hnd)
    by_cases h4 : 4 ∣ n
    · right
      set m : ℕ := n / 4
      have hnm : n = 4 * m := (Nat.mul_div_cancel' h4).symm
      have hm_odd : Odd m := by
        by_contra hne
        obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hne
        exact hno_8 ⟨t, by rw [hnm, ht]; ring⟩
      have hm_sf : Squarefree m := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hp2
        by_cases hp_eq2 : p = 2
        · subst hp_eq2; obtain ⟨t, ht⟩ := hm_odd; obtain ⟨s, hs⟩ := hp2; omega
        · exact hno_odd_sq p hp hp_eq2 (by rw [hnm]; exact dvd_trans (by rwa [sq]) (dvd_mul_left _ 4))
      exact ⟨m, hm_odd, hm_sf, hnm⟩
    · left
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hp2
      by_cases hp_eq2 : p = 2
      · subst hp_eq2; exact h4 (by simpa using hp2)
      · exact hno_odd_sq p hp hp_eq2 (by simpa [sq] using hp2)
  · rintro (hsf | ⟨m, hm, hsf, rfl⟩) d hd
    · have ⟨_, habs⟩ := ram_sqfree n d hsf (Nat.dvd_of_mem_divisors hd)
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habs with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · have hdvd := Nat.dvd_of_mem_divisors hd
      have ⟨h1, h2⟩ := ram_4m m d hm hsf hdvd
      by_cases h4 : 4 ∣ d
      · exact Or.inr (Or.inl (h2 h4))
      · have hd_sf : Squarefree d := by
          rw [Nat.squarefree_iff_prime_squarefree]
          intro p hp hp2
          by_cases hp2' : p = 2
          · subst hp2'; exact h4 hp2
          · have hcop : Nat.Coprime (p * p) 4 := by
              have : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2'
              exact (this.pow_right 2).mul_left (this.pow_right 2)
            have hpm : p * p ∣ m := hcop.dvd_of_dvd_mul_left (dvd_trans hp2 hdvd)
            exact absurd (hsf p hpm) hp.not_isUnit
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp (h1 hd_sf) with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl h

/-! ### Section 5: Orthogonality, KeyFact, Trace, Signed Trace -/

private lemma ortho_prime_pow (q a i j : ℕ) (hq : q.Prime) (hi : i ≤ a) (hj : j ≤ a) :
    (∑ k ∈ (q ^ a).divisors, vonSterneck k (q ^ a / q ^ i) * vonSterneck (q ^ j) (q ^ a / k)) =
      if q ^ i = q ^ j then ((q ^ a : ℕ) : ℤ) else 0 := by
  have hdiv_pow : ∀ x : ℕ, x ≤ a → q ^ a / q ^ x = q ^ (a - x) := fun x hx => by
    have : q ^ a = q ^ x * q ^ (a - x) := by rw [← pow_add, Nat.add_sub_cancel' hx]
    rw [this, Nat.mul_div_cancel_left _ (pow_pos hq.pos x)]
  rw [Nat.divisors_prime_pow hq a, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, hdiv_pow i hi]
  have heq_iff : (q ^ i = q ^ j) ↔ (i = j) :=
    ⟨fun h => Nat.pow_right_injective hq.two_le h, fun h => by rw [h]⟩
  simp only [heq_iff]
  have hrew : (∑ x ∈ Finset.range (a + 1),
      vonSterneck (q ^ x) (q ^ (a - i)) * vonSterneck (q ^ j) (q ^ a / q ^ x)) =
      ∑ x ∈ Finset.range (a + 1),
        vonSterneck (q ^ x) (q ^ (a - i)) * vonSterneck (q ^ j) (q ^ (a - x)) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hdiv_pow x (by exact Nat.le_of_lt_succ (Finset.mem_range.mp hx))]
  rw [hrew]
  -- Evaluate termwise using c_{q^x}(q^{a-i}) and c_{q^j}(q^{a-x}):
  have hck : ∀ x y : ℕ,
      vonSterneck (q ^ x) (q ^ y) =
        if x = 0 then 1
        else if x ≤ y then ((q ^ x - q ^ (x - 1) : ℕ) : ℤ)
        else if x = y + 1 then -((q ^ (x - 1) : ℕ) : ℤ)
        else 0 := by
    intro x y
    by_cases hx0 : x = 0
    · subst hx0; simp [vonSterneck]
    simp only [hx0, ite_false]
    rw [vonSterneck_prime_pow q x (q ^ y) hq (by omega)]
    simp only [Nat.pow_dvd_pow_iff_le_right hq.one_lt]
    by_cases hxy : x ≤ y
    · simp only [hxy, ite_true]
      rw [Nat.totient_prime_pow hq (by omega : 0 < x)]
      have hsub : q ^ x - q ^ (x - 1) = q ^ (x - 1) * (q - 1) := by
        have hxpow : q ^ x = q ^ (x - 1) * q := by
          conv_lhs => rw [show x = (x - 1) + 1 by omega, pow_succ]
        rw [hxpow, Nat.mul_sub_left_distrib, mul_one]
      rw [hsub]
    · simp only [hxy, ite_false]
      by_cases hxy1 : x = y + 1
      · have : x - 1 ≤ y := by omega
        simp [hxy1]
      · have hle' : ¬ x - 1 ≤ y := by omega
        rw [if_neg hle', if_neg hxy1]
  -- Sum over x = 0..min(a - i + 1, a - j + 1):
  set M : ℕ := min a (min (a - i) (a - j))
  have hsum_phi : ∀ m : ℕ, (∑ x ∈ Finset.range (m + 1), (q ^ x).totient) = q ^ m := by
    intro m
    have := Nat.sum_totient (q ^ m)
    rw [Nat.divisors_prime_pow hq m, Finset.sum_map] at this
    exact this
  have hsum_phi_z : ∀ m : ℕ,
      (∑ x ∈ Finset.range (m + 1), ((q ^ x).totient : ℤ)) = (q : ℤ) ^ m := fun m => by
    have := hsum_phi m; exact_mod_cast this
  have hphi_val : ∀ x : ℕ, 1 ≤ x → ((q ^ x - q ^ (x - 1) : ℕ) : ℤ) = ((q ^ x).totient : ℤ) := by
    intro x hx
    rw [Nat.totient_prime_pow hq (by omega : 0 < x)]
    have hsub : q ^ x - q ^ (x - 1) = q ^ (x - 1) * (q - 1) := by
      have hxpow : q ^ x = q ^ (x - 1) * q := by
        conv_lhs => rw [show x = (x - 1) + 1 by omega, pow_succ]
      rw [hxpow, Nat.mul_sub_left_distrib, mul_one]
    rw [hsub]
  have hterm : ∀ x : ℕ, x ∈ Finset.range (a + 1) →
      vonSterneck (q ^ x) (q ^ (a - i)) * vonSterneck (q ^ j) (q ^ (a - x)) =
        (if x ≤ a - i then ((q ^ x).totient : ℤ)
         else if x = a - i + 1 then -((q ^ (a - i) : ℕ) : ℤ) else 0) *
        (if x ≤ a - j then ((q ^ j).totient : ℤ)
         else if x = a - j + 1 then -((q ^ (j - 1) : ℕ) : ℤ) else 0) := by
    intro x hx
    have hxa : x ≤ a := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
    congr 1
    · rw [hck x (a - i)]
      by_cases hx0 : x = 0
      · subst hx0; simp
      · simp only [hx0, ite_false]
        split_ifs with h1 h2
        · exact hphi_val x (by omega)
        · rw [h2]; simp
        · rfl
    · rw [hck j (a - x)]
      by_cases hj0 : j = 0
      · subst hj0; simp only [pow_zero, Nat.sub_zero, hxa, ite_true, Nat.totient_one, Nat.cast_one]
      · simp only [hj0, ite_false]
        by_cases hxj : x ≤ a - j
        · have : j ≤ a - x := by omega
          simp only [hxj, this, ite_true]
          exact hphi_val j (by omega)
        · by_cases hxj1 : x = a - j + 1
          · have h1 : ¬ j ≤ a - x := by omega
            have h2 : j = a - x + 1 := by omega
            rw [if_neg h1, if_pos h2, if_neg hxj, if_pos hxj1]
          · have hxa : x ≤ a := Nat.le_of_lt_succ (Finset.mem_range.mp ‹_›)
            have h1 : ¬ j ≤ a - x := by omega
            have h2 : ¬ j = a - x + 1 := by omega
            simp only [hxj, hxj1, h1, h2, ite_false]
  rw [Finset.sum_congr rfl hterm]
  rcases lt_trichotomy i j with hij | rfl | hji
  · -- i < j => a - j + 1 ≤ a - i
    have hsplit : (∑ x ∈ Finset.range (a + 1),
        (if x ≤ a - i then ((q ^ x).totient : ℤ)
         else if x = a - i + 1 then -((q ^ (a - i) : ℕ) : ℤ) else 0) *
        (if x ≤ a - j then ((q ^ j).totient : ℤ)
         else if x = a - j + 1 then -((q ^ (j - 1) : ℕ) : ℤ) else 0)) =
        (∑ x ∈ Finset.range (a - j + 1), ((q ^ x).totient : ℤ) * ((q ^ j).totient : ℤ)) +
        ((q ^ (a - j + 1)).totient : ℤ) * (-((q ^ (j - 1) : ℕ) : ℤ)) := by
      have hcut : (∑ x ∈ Finset.range (a + 1),
          (if x ≤ a - i then ((q ^ x).totient : ℤ)
           else if x = a - i + 1 then -((q ^ (a - i) : ℕ) : ℤ) else 0) *
          (if x ≤ a - j then ((q ^ j).totient : ℤ)
           else if x = a - j + 1 then -((q ^ (j - 1) : ℕ) : ℤ) else 0)) =
          ∑ x ∈ Finset.range (a - j + 2),
            (if x ≤ a - i then ((q ^ x).totient : ℤ)
             else if x = a - i + 1 then -((q ^ (a - i) : ℕ) : ℤ) else 0) *
            (if x ≤ a - j then ((q ^ j).totient : ℤ)
             else if x = a - j + 1 then -((q ^ (j - 1) : ℕ) : ℤ) else 0) := by
        symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun x _ hx => ?_
        simp only [Finset.mem_range] at hx
        have h1 : ¬ x ≤ a - j := by omega
        have h2 : ¬ x = a - j + 1 := by omega
        rw [if_neg h1, if_neg h2, mul_zero]
      rw [hcut, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun x hx => ?_
        simp only [Finset.mem_range] at hx
        have h1 : x ≤ a - i := by omega
        have h2 : x ≤ a - j := by omega
        rw [if_pos h1, if_pos h2]
      · have h1 : a - j + 1 ≤ a - i := by omega
        have h2 : ¬ a - j + 1 ≤ a - j := by omega
        rw [if_pos h1, if_neg h2, if_pos rfl]
    rw [if_neg hij.ne, hsplit, ← Finset.sum_mul, hsum_phi_z (a - j)]
    have hj_pos : 0 < j := by omega
    rw [Nat.totient_prime_pow hq hj_pos, Nat.totient_prime_pow hq (by omega : 0 < a - j + 1)]
    have hq1 : 1 ≤ q := hq.pos
    simp only [Nat.add_sub_cancel]
    push_cast [hq1]; ring
  · -- i = j
    simp only [ite_true]
    by_cases hi0 : i = 0
    · subst hi0
      have hcut : (∑ x ∈ Finset.range (a + 1),
          (if x ≤ a - 0 then ((q ^ x).totient : ℤ)
           else if x = a - 0 + 1 then -((q ^ (a - 0) : ℕ) : ℤ) else 0) *
          (if x ≤ a - 0 then ((q ^ 0).totient : ℤ)
           else if x = a - 0 + 1 then -((q ^ (0 - 1) : ℕ) : ℤ) else 0)) =
          ∑ x ∈ Finset.range (a + 1), ((q ^ x).totient : ℤ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp only [Finset.mem_range] at hx
        simp [Nat.le_of_lt_succ hx]
      rw [hcut, hsum_phi_z a]; push_cast; rfl
    · have hcut : (∑ x ∈ Finset.range (a + 1),
          (if x ≤ a - i then ((q ^ x).totient : ℤ)
           else if x = a - i + 1 then -((q ^ (a - i) : ℕ) : ℤ) else 0) *
          (if x ≤ a - i then ((q ^ i).totient : ℤ)
           else if x = a - i + 1 then -((q ^ (i - 1) : ℕ) : ℤ) else 0)) =
          (∑ x ∈ Finset.range (a - i + 1), ((q ^ x).totient : ℤ) * ((q ^ i).totient : ℤ)) +
          (-((q ^ (a - i) : ℕ) : ℤ)) * (-((q ^ (i - 1) : ℕ) : ℤ)) := by
        have hsub : (∑ x ∈ Finset.range (a + 1),
            (if x ≤ a - i then ((q ^ x).totient : ℤ)
             else if x = a - i + 1 then -((q ^ (a - i) : ℕ) : ℤ) else 0) *
            (if x ≤ a - i then ((q ^ i).totient : ℤ)
             else if x = a - i + 1 then -((q ^ (i - 1) : ℕ) : ℤ) else 0)) =
            ∑ x ∈ Finset.range (a - i + 2),
              (if x ≤ a - i then ((q ^ x).totient : ℤ)
               else if x = a - i + 1 then -((q ^ (a - i) : ℕ) : ℤ) else 0) *
              (if x ≤ a - i then ((q ^ i).totient : ℤ)
               else if x = a - i + 1 then -((q ^ (i - 1) : ℕ) : ℤ) else 0) := by
          symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun x _ hx => ?_
          simp only [Finset.mem_range] at hx
          simp [show ¬ x ≤ a - i by omega, show ¬ x = a - i + 1 by omega]
        rw [hsub, Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun x hx => ?_
          simp [Nat.le_of_lt_succ (Finset.mem_range.mp hx)]
        · simp [show ¬ a - i + 1 ≤ a - i by omega]
      rw [hcut, ← Finset.sum_mul, hsum_phi_z (a - i), Nat.totient_prime_pow hq (by omega : 0 < i)]
      have hq1 : 1 ≤ q := hq.pos
      have hpow : (q : ℤ) ^ (a - i) * (q : ℤ) ^ (i - 1) * (q : ℤ) = (q : ℤ) ^ a := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      push_cast [hq1]; linarith
  · -- j < i => a - i + 1 ≤ a - j
    have hsplit : (∑ x ∈ Finset.range (a + 1),
        (if x ≤ a - i then ((q ^ x).totient : ℤ)
         else if x = a - i + 1 then -((q ^ (a - i) : ℕ) : ℤ) else 0) *
        (if x ≤ a - j then ((q ^ j).totient : ℤ)
         else if x = a - j + 1 then -((q ^ (j - 1) : ℕ) : ℤ) else 0)) =
        (∑ x ∈ Finset.range (a - i + 1), ((q ^ x).totient : ℤ) * ((q ^ j).totient : ℤ)) +
        (-((q ^ (a - i) : ℕ) : ℤ)) * ((q ^ j).totient : ℤ) := by
      have hcut : (∑ x ∈ Finset.range (a + 1),
          (if x ≤ a - i then ((q ^ x).totient : ℤ)
           else if x = a - i + 1 then -((q ^ (a - i) : ℕ) : ℤ) else 0) *
          (if x ≤ a - j then ((q ^ j).totient : ℤ)
           else if x = a - j + 1 then -((q ^ (j - 1) : ℕ) : ℤ) else 0)) =
          ∑ x ∈ Finset.range (a - i + 2),
            (if x ≤ a - i then ((q ^ x).totient : ℤ)
             else if x = a - i + 1 then -((q ^ (a - i) : ℕ) : ℤ) else 0) *
            (if x ≤ a - j then ((q ^ j).totient : ℤ)
             else if x = a - j + 1 then -((q ^ (j - 1) : ℕ) : ℤ) else 0) := by
        symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun x _ hx => ?_
        simp only [Finset.mem_range] at hx
        simp [show ¬ x ≤ a - i by omega, show ¬ x = a - i + 1 by omega]
      rw [hcut, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun x hx => ?_
        simp only [Finset.mem_range] at hx
        simp [show x ≤ a - i by omega, show x ≤ a - j by omega]
      · simp [show ¬ a - i + 1 ≤ a - i by omega, show a - i + 1 ≤ a - j by omega]
    rw [if_neg hji.ne', hsplit, ← Finset.sum_mul, hsum_phi_z (a - i)]
    push_cast; ring

private lemma prop_orthogonality (n d₁ d₂ : ℕ) (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n) :
    (∑ k ∈ n.divisors, vonSterneck k (n / d₁) * vonSterneck d₂ (n / k)) =
      if d₁ = d₂ then (n : ℤ) else 0 := by
  induction n using Nat.strongRecOn generalizing d₁ d₂ with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1
      have : d₁ = 1 := Nat.dvd_one.mp hd₁
      have : d₂ = 1 := Nat.dvd_one.mp hd₂
      subst_vars; simp [vonSterneck]
    obtain ⟨q, a, m, hq, ha, hm, hcop, rfl⟩ := peel_prime_pow (by omega : 1 < n)
    obtain ⟨a₁, b₁, ha₁, hb₁, rfl⟩ := coprime_div_split hcop hd₁
    obtain ⟨a₂, b₂, ha₂, hb₂, rfl⟩ := coprime_div_split hcop hd₂
    rw [sum_divisors_coprime_mul hcop (pow_pos hq.pos a) hm
      (fun k₁ => vonSterneck k₁ (q ^ a / a₁) * vonSterneck a₂ (q ^ a / k₁))
      (fun k₂ => vonSterneck k₂ (m / b₁) * vonSterneck b₂ (m / k₂))
      (fun k => vonSterneck k (q ^ a * m / (a₁ * b₁)) * vonSterneck (a₂ * b₂) (q ^ a * m / k))
      (fun k₁ k₂ hk₁ hk₂ => by
        rw [vonSterneck_cross_coprime_mul hcop hk₁ hk₂ ha₁ hb₁,
            vonSterneck_cross_coprime_mul hcop ha₂ hb₂ hk₁ hk₂]
        ring)]
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hq).mp ha₁
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hq).mp ha₂
    have hm_lt : m < q ^ a * m := lt_mul_of_one_lt_left hm (one_lt_pow₀ hq.one_lt (by omega))
    rw [ortho_prime_pow q a i j hq hi hj, ih m hm_lt b₁ b₂ hm hb₁ hb₂]
    by_cases hA : q ^ i = q ^ j <;> by_cases hB : b₁ = b₂
    · simp [hA, hB]
    · have : q ^ i * b₁ ≠ q ^ j * b₂ := fun heq => hB (by rw [hA] at heq; exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos j) heq)
      rw [if_pos hA, if_neg hB, if_neg this, mul_zero]
    · have hne : q ^ i * b₁ ≠ q ^ j * b₂ := fun heq => hA (by
        have hc1 := (hcop.coprime_dvd_left (Nat.pow_dvd_pow q hi)).coprime_dvd_right hb₂
        have hc2 := (hcop.coprime_dvd_left (Nat.pow_dvd_pow q hj)).coprime_dvd_right hb₁
        exact Nat.dvd_antisymm
          (hc1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right _ _))
          (hc2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right _ _)))
      rw [if_neg hA, if_neg hne, zero_mul]
    · have hne : q ^ i * b₁ ≠ q ^ j * b₂ := fun heq => hA (by
        have hc1 := (hcop.coprime_dvd_left (Nat.pow_dvd_pow q hi)).coprime_dvd_right hb₂
        have hc2 := (hcop.coprime_dvd_left (Nat.pow_dvd_pow q hj)).coprime_dvd_right hb₁
        exact Nat.dvd_antisymm
          (hc1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right _ _))
          (hc2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right _ _)))
      rw [if_neg hA, if_neg hne, zero_mul]

private lemma prop_keyFact (n d : ℕ) (hn : 0 < n) (hd : d ∣ n) :
    (∑ k ∈ n.divisors, vonSterneck d (n / k) * moebius k) = if d = n then (n : ℤ) else 0 := by
  have h := prop_orthogonality n n d hn dvd_rfl hd
  have hconv : (∑ k ∈ n.divisors, vonSterneck d (n / k) * moebius k) =
      ∑ k ∈ n.divisors, vonSterneck k (n / n) * vonSterneck d (n / k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.div_self hn]
    have hck1 : vonSterneck k 1 = moebius k := by
      unfold vonSterneck
      simp [Nat.div_self (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hk))]
    rw [hck1, mul_comm]
  rw [hconv, h]
  simp only [eq_comm]

private lemma sum_totient_prime_pow_z (q r : ℕ) (hq : q.Prime) :
    (∑ j ∈ Finset.range (r + 1), ((q ^ j).totient : ℤ)) = (q : ℤ) ^ r := by
  have := Nat.sum_totient (q ^ r)
  rw [Nat.divisors_prime_pow hq r, Finset.sum_map] at this
  exact_mod_cast this

private lemma trace_prime_pow (q a : ℕ) (hq : q.Prime) :
    (∑ d ∈ (q ^ a).divisors, vonSterneck d (q ^ a / d)) =
      if Even a then (q : ℤ) ^ (a / 2) else 0 := by
  rw [Nat.divisors_prime_pow hq a, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hdiv : ∀ j : ℕ, j ≤ a → q ^ a / q ^ j = q ^ (a - j) := fun j hj => by
    have : q ^ a = q ^ j * q ^ (a - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
    rw [this, Nat.mul_div_cancel_left _ (pow_pos hq.pos j)]
  have hterm : ∀ j ∈ Finset.range (a + 1),
      vonSterneck (q ^ j) (q ^ a / q ^ j) =
        if j ≤ a / 2 then ((q ^ j).totient : ℤ)
        else if Even a then 0
        else if j = a / 2 + 1 then -((q ^ (a / 2) : ℕ) : ℤ)
        else 0 := by
    intro j hj
    have hj_le : j ≤ a := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [hdiv j hj_le]
    by_cases hj0 : j = 0
    · subst hj0; simp [vonSterneck]
    rw [vonSterneck_prime_pow q j (q ^ (a - j)) hq (by omega)]
    simp only [Nat.pow_dvd_pow_iff_le_right hq.one_lt]
    by_cases h1 : j ≤ a / 2
    · have : j ≤ a - j := by omega
      simp [h1, this]
    · have h1' : ¬ j ≤ a - j := by omega
      simp only [h1, h1', ite_false]
      by_cases he : Even a
      · have h2 : ¬ j - 1 ≤ a - j := by obtain ⟨r, rfl⟩ := he; omega
        simp [he, h2]
      · simp only [he, ite_false]
        by_cases h2 : j = a / 2 + 1
        · have : j - 1 ≤ a - j := by
            have ho : Odd a := Nat.not_even_iff_odd.mp he
            obtain ⟨r, rfl⟩ := ho; omega
          have hsub_eq : j - 1 = a / 2 := by obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp he; omega
          rw [if_pos this, if_pos h2, hsub_eq]
        · have hle' : ¬ j - 1 ≤ a - j := by
            have ho : Odd a := Nat.not_even_iff_odd.mp he
            obtain ⟨r, rfl⟩ := ho; omega
          rw [if_neg hle', if_neg h2]
  rw [Finset.sum_congr rfl hterm]
  by_cases he : Even a
  · simp only [he, ite_true]
    have hcut : (∑ j ∈ Finset.range (a + 1),
        if j ≤ a / 2 then ((q ^ j).totient : ℤ) else 0) =
        ∑ j ∈ Finset.range (a / 2 + 1), ((q ^ j).totient : ℤ) := by
      rw [← Finset.sum_filter]
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hcut, sum_totient_prime_pow_z q (a / 2) hq]
  · simp only [he, ite_false]
    have ho : Odd a := Nat.not_even_iff_odd.mp he
    obtain ⟨r, rfl⟩ := ho
    have hr : (2 * r + 1) / 2 = r := by omega
    rw [hr]
    have hcut : (∑ j ∈ Finset.range (2 * r + 1 + 1),
        if j ≤ r then ((q ^ j).totient : ℤ)
        else if j = r + 1 then -((q ^ r : ℕ) : ℤ) else 0) =
        (∑ j ∈ Finset.range (r + 1), ((q ^ j).totient : ℤ)) + (-((q ^ r : ℕ) : ℤ)) := by
      have hsub : (∑ j ∈ Finset.range (2 * r + 1 + 1),
          if j ≤ r then ((q ^ j).totient : ℤ)
          else if j = r + 1 then -((q ^ r : ℕ) : ℤ) else 0) =
          ∑ j ∈ Finset.range (r + 2),
            if j ≤ r then ((q ^ j).totient : ℤ)
            else if j = r + 1 then -((q ^ r : ℕ) : ℤ) else 0 := by
        symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun x _ hx => ?_
        simp only [Finset.mem_range] at hx
        simp [show ¬ x ≤ r by omega, show ¬ x = r + 1 by omega]
      rw [hsub, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun x hx => by simp [Nat.le_of_lt_succ (Finset.mem_range.mp hx)]
      · simp
    rw [hcut, sum_totient_prime_pow_z q r hq]; push_cast; ring

private lemma prop_trM (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, vonSterneck d (n / d)) =
      if IsSquare n then (Nat.sqrt n : ℤ) else 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; simp [vonSterneck]
    obtain ⟨q, a, m, hq, ha, hm, hcop, rfl⟩ := peel_prime_pow (by omega : 1 < n)
    rw [sum_divisors_coprime_mul hcop (pow_pos hq.pos a) hm
      (fun d₁ => vonSterneck d₁ (q ^ a / d₁))
      (fun d₂ => vonSterneck d₂ (m / d₂))
      (fun d => vonSterneck d (q ^ a * m / d))
      (fun d₁ d₂ hd₁ hd₂ => vonSterneck_diag_coprime_mul hcop hd₁ hd₂)]
    have hm_lt : m < q ^ a * m := lt_mul_of_one_lt_left hm (one_lt_pow₀ hq.one_lt (by omega))
    rw [trace_prime_pow q a hq, ih m hm_lt hm]
    have hsq_iff : IsSquare (q ^ a * m) ↔ Even a ∧ IsSquare m := by
      constructor
      · rintro ⟨s, hs⟩
        have hfac := congr_arg (fun x => x.factorization q) hs
        rw [Nat.factorization_mul (pow_ne_zero a hq.ne_zero) hm.ne',
            Nat.factorization_mul (by intro h0; rw [h0, zero_mul] at hs; exact mul_ne_zero (pow_ne_zero a hq.ne_zero) hm.ne' hs)
              (by intro h0; rw [h0, zero_mul] at hs; exact mul_ne_zero (pow_ne_zero a hq.ne_zero) hm.ne' hs)] at hfac
        have hmf : m.factorization q = 0 := by
          apply Nat.factorization_eq_zero_of_not_dvd
          intro hqm
          have := Nat.Coprime.coprime_dvd_left (dvd_pow_self q (by omega : a ≠ 0)) hcop
          exact absurd (this.gcd_eq_one) (by
            have : q ∣ q.gcd m := Nat.dvd_gcd dvd_rfl hqm
            intro heq; rw [heq] at this; exact hq.not_isUnit (Nat.isUnit_iff.mpr (Nat.dvd_one.mp this)))
        simp only [Finsupp.add_apply, hmf, add_zero, hq.factorization_pow, Finsupp.single_eq_same] at hfac
        have hae : Even a := ⟨s.factorization q, hfac⟩
        refine ⟨hae, ?_⟩
        obtain ⟨r, rfl⟩ := hae
        have hqr : q ^ r ∣ s := by
          have : q ^ (r + r) ∣ s * s := hs ▸ dvd_mul_right _ _
          have hs_ne : s ≠ 0 := by intro h0; rw [h0, zero_mul] at hs; exact mul_ne_zero (pow_ne_zero _ hq.ne_zero) hm.ne' hs
          have hs_fac : r + r ≤ 2 * s.factorization q := by
            have hle := (hq.pow_dvd_iff_le_factorization (mul_ne_zero hs_ne hs_ne)).mp this
            rw [Nat.factorization_mul hs_ne hs_ne, Finsupp.add_apply] at hle
            omega
          exact (hq.pow_dvd_iff_le_factorization hs_ne).mpr (by omega)
        obtain ⟨t, ht⟩ := hqr
        exact ⟨t, by
          have : q ^ (r + r) * m = q ^ (r + r) * (t * t) := by rw [hs, ht]; ring
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos _) this⟩
      · rintro ⟨⟨r, rfl⟩, ⟨t, rfl⟩⟩
        exact ⟨q ^ r * t, by ring⟩
    by_cases hae : Even a <;> by_cases hms : IsSquare m
    · have hns : IsSquare (q ^ a * m) := hsq_iff.mpr ⟨hae, hms⟩
      simp only [hae, hms, hns, ite_true]
      obtain ⟨r, rfl⟩ := hae
      obtain ⟨t, rfl⟩ := hms
      have h1 : (r + r) / 2 = r := by omega
      have h2 : Nat.sqrt (t * t) = t := Nat.sqrt_eq t
      have h3 : Nat.sqrt (q ^ (r + r) * (t * t)) = q ^ r * t := by
        rw [show q ^ (r + r) * (t * t) = (q ^ r * t) * (q ^ r * t) by ring, Nat.sqrt_eq]
      rw [h1, h2, h3]; push_cast; rfl
    · have hns : ¬ IsSquare (q ^ a * m) := fun h => hms (hsq_iff.mp h).2
      simp [hae, hms, hns]
    · have hns : ¬ IsSquare (q ^ a * m) := fun h => hae (hsq_iff.mp h).1
      simp [hae, hms, hns]
    · have hns : ¬ IsSquare (q ^ a * m) := fun h => hae (hsq_iff.mp h).1
      simp [hae, hms, hns]

private lemma prop_signed_trM (n : ℕ) (hn : 1 ≤ n) (heven : Even n) :
    (∑ d ∈ n.divisors, vonSterneck d (n / d) * (-1 : ℤ) ^ (n / d)) =
      if IsSquare n then (Nat.sqrt n : ℤ)
      else if IsSquare (n / 2) ∧ Odd (Nat.sqrt (n / 2)) then 2 * (Nat.sqrt (n / 2) : ℤ)
      else 0 := by
  have hsplit_2 : ∃ (a b : ℕ), 1 ≤ a ∧ 0 < b ∧ Nat.Coprime (2 ^ a) b ∧ n = 2 ^ a * b := by
    have h2 : 2 ∣ n := even_iff_two_dvd.mp heven
    exact ⟨n.factorization 2, n / 2 ^ (n.factorization 2),
      (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2,
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n 2)) (pow_pos (by norm_num) _),
      (Nat.coprime_ordCompl Nat.prime_two (by omega)).pow_left _,
      (Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)).symm⟩
  obtain ⟨a, b, ha, hb, hcop, rfl⟩ := hsplit_2
  have hb_odd : Odd b := by
    have := Nat.coprime_ordCompl Nat.prime_two (show 2 ^ a * b ≠ 0 by positivity)
    exact Nat.coprime_two_left.mp ((hcop.coprime_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0))))
  have htr : (∑ d ∈ (2 ^ a * b).divisors, vonSterneck d (2 ^ a * b / d)) =
      if IsSquare (2 ^ a * b) then (Nat.sqrt (2 ^ a * b) : ℤ) else 0 :=
    prop_trM (2 ^ a * b) hn
  -- Split the sum into n/d even and n/d odd (i.e. d = 2^a * f for f | b)
  have hdiff : (∑ d ∈ (2 ^ a * b).divisors, vonSterneck d (2 ^ a * b / d) * (-1 : ℤ) ^ (2 ^ a * b / d)) -
      (∑ d ∈ (2 ^ a * b).divisors, vonSterneck d (2 ^ a * b / d)) =
      -2 * ∑ f ∈ b.divisors, vonSterneck (2 ^ a * f) (b / f) := by
    rw [← Finset.sum_sub_distrib]
    have hrew : (∑ d ∈ (2 ^ a * b).divisors,
        (vonSterneck d (2 ^ a * b / d) * (-1 : ℤ) ^ (2 ^ a * b / d) - vonSterneck d (2 ^ a * b / d))) =
        ∑ d ∈ (2 ^ a * b).divisors,
          if Odd (2 ^ a * b / d) then -2 * vonSterneck d (2 ^ a * b / d) else 0 := by
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases ho : Odd (2 ^ a * b / d)
      · rw [if_pos ho, ho.neg_one_pow]; ring
      · rw [if_neg ho, (Nat.not_odd_iff_even.mp ho).neg_one_pow]; ring
    rw [hrew, ← Finset.sum_filter, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun f _ => 2 ^ a * f) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Nat.mem_divisors] at hf ⊢
      refine ⟨⟨mul_dvd_mul_left _ hf.1, by positivity⟩, ?_⟩
      rw [Nat.mul_div_mul_left _ _ (pow_pos (by norm_num) a)]
      exact hb_odd.of_dvd_nat (Nat.div_dvd_of_dvd hf.1)
    · intro f₁ _ f₂ _ heq; exact Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) a) heq
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := coprime_div_split hcop hd.1.1
      have hd₁_eq : d₁ = 2 ^ a := by
        obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd₁
        by_contra hne
        have hjlt : j < a := lt_of_le_of_ne hj (fun h => hne (by rw [h]))
        have hev : Even (2 ^ a * b / (2 ^ j * d₂)) := by
          rw [Nat.mul_div_mul_comm hd₁ hd₂]
          have : 2 ^ a / 2 ^ j = 2 ^ (a - j) := by
            conv_lhs => rw [show a = j + (a - j) by omega, pow_add]
            exact Nat.mul_div_cancel_left _ (pow_pos (by norm_num) j)
          rw [this]
          exact (even_two.pow_of_ne_zero (by omega)).mul_right _
        exact (Nat.not_even_iff_odd.mpr hd.2) hev
      subst hd₁_eq
      exact ⟨d₂, Nat.mem_divisors.mpr ⟨hd₂, hb.ne'⟩, rfl⟩
    · intro f hf
      simp only [Nat.mem_divisors] at hf
      rw [Nat.mul_div_mul_left _ _ (pow_pos (by norm_num) a)]
  have hsum_f : (∑ f ∈ b.divisors, vonSterneck (2 ^ a * f) (b / f)) =
      if a = 1 then -(if IsSquare b then (Nat.sqrt b : ℤ) else 0) else 0 := by
    have hf_eq : ∀ f ∈ b.divisors,
        vonSterneck (2 ^ a * f) (b / f) = vonSterneck (2 ^ a) 1 * vonSterneck f (b / f) := by
      intro f hf
      have hf_dvd : f ∣ b := Nat.dvd_of_mem_divisors hf
      have hcop_all : Nat.Coprime (2 ^ a * 1) (f * (b / f)) := by
        rw [mul_one, Nat.mul_div_cancel' hf_dvd]; exact hcop
      simpa [one_mul] using vonSterneck_factorisation (2 ^ a) f 1 (b / f) hcop_all
    rw [Finset.sum_congr rfl hf_eq, ← Finset.mul_sum, prop_trM b hb]
    have h2a1 : vonSterneck (2 ^ a) 1 = if a = 1 then -1 else 0 := by
      rw [vonSterneck_prime_pow 2 a 1 Nat.prime_two ha]
      by_cases ha1 : a = 1
      · subst ha1; norm_num
      · have h1 : ¬ 2 ^ a ∣ 1 := by intro h; have := Nat.le_of_dvd one_pos h; have := one_lt_pow₀ (by norm_num : 1 < 2) (by omega : a ≠ 0); omega
        have h2 : ¬ 2 ^ (a - 1) ∣ 1 := by intro h; have := Nat.le_of_dvd one_pos h; have := one_lt_pow₀ (by norm_num : 1 < 2) (by omega : a - 1 ≠ 0); omega
        simp [ha1, h1, h2]
    rw [h2a1]; split_ifs <;> ring
  by_cases ha1 : a = 1
  · subst ha1
    have hnsq : ¬ IsSquare (2 ^ 1 * b) := by
      rintro ⟨s, hs⟩
      have h2s : 2 ∣ s := (Nat.prime_two.dvd_mul.mp (hs ▸ dvd_mul_right 2 b)).elim id id
      obtain ⟨t, rfl⟩ := h2s
      have : b = 2 * (t * t) := by linarith
      obtain ⟨k, hk⟩ := hb_odd; omega
    have hdiv2 : 2 ^ 1 * b / 2 = b := by omega
    rw [if_neg hnsq, hdiv2]
    rw [if_neg hnsq] at htr
    rw [if_pos rfl] at hsum_f
    rw [htr, hsum_f] at hdiff
    by_cases hbs : IsSquare b
    · have hodd_sq : Odd (Nat.sqrt b) := by
        obtain ⟨t, rfl⟩ := hbs
        rw [Nat.sqrt_eq]
        exact by by_contra h; exact (Nat.not_even_iff_odd.mpr hb_odd) ((Nat.not_odd_iff_even.mp h).mul_right t)
      simp only [hbs, hodd_sq, and_self, ite_true] at hdiff ⊢
      linarith
    · simp only [hbs, false_and, ite_false] at hdiff ⊢
      linarith
  · have ha2 : 2 ≤ a := by omega
    have hnot_odd : ¬ (IsSquare (2 ^ a * b / 2) ∧ Odd (Nat.sqrt (2 ^ a * b / 2))) := by
      rintro ⟨⟨s, hs⟩, hodd_s⟩
      have hdiv2 : 2 ^ a * b / 2 = 2 ^ (a - 1) * b := by
        have h2pow : 2 ^ a = 2 * 2 ^ (a - 1) := by
          conv_lhs => rw [show a = 1 + (a - 1) by omega, pow_add, pow_one]
        rw [h2pow, mul_assoc]
        exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [hdiv2] at hs
      have h2s : 2 ∣ s := (Nat.prime_two.dvd_mul.mp (hs ▸ dvd_trans (dvd_pow_self 2 (by omega : a - 1 ≠ 0)) (dvd_mul_right _ b))).elim id id
      rw [hdiv2, hs, Nat.sqrt_eq] at hodd_s
      exact (Nat.not_even_iff_odd.mpr hodd_s) (even_iff_two_dvd.mpr h2s)
    rw [if_neg ha1] at hsum_f
    rw [hsum_f, mul_zero] at hdiff
    have heq_tr : (∑ d ∈ (2 ^ a * b).divisors, vonSterneck d (2 ^ a * b / d) * (-1 : ℤ) ^ (2 ^ a * b / d)) =
        ∑ d ∈ (2 ^ a * b).divisors, vonSterneck d (2 ^ a * b / d) := by linarith
    rw [heq_tr, htr]
    by_cases hns : IsSquare (2 ^ a * b)
    · simp [hns]
    · simp [hns, hnot_odd]

/-! ### Section 6: FGK row sums (`thm:FowlerGarciaKaraali`, `cor:Ramrowsum-nonneg`) -/

private lemma ramRowSum_prime_pow (q α β : ℕ) (hq : q.Prime) (hβα : β ≤ α) :
    ramRowSum (q ^ α) (q ^ β) =
      (((α - β + 1 : ℕ) : ℤ) * ((q ^ β).totient : ℤ) -
        if β = 0 then 0 else ((q ^ (β - 1) : ℕ) : ℤ)) := by
  unfold ramRowSum
  rw [Nat.divisors_prime_pow hq α, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  by_cases hβ0 : β = 0
  · subst hβ0
    simp [vonSterneck]
  · simp only [hβ0, ite_false]
    have hterm : ∀ j ∈ Finset.range (α + 1),
        vonSterneck (q ^ β) (q ^ j) =
          if β ≤ j then ((q ^ β).totient : ℤ)
          else if j = β - 1 then -((q ^ (β - 1) : ℕ) : ℤ)
          else 0 := by
      intro j _
      rw [vonSterneck_prime_pow q β (q ^ j) hq (by omega)]
      simp only [Nat.pow_dvd_pow_iff_le_right hq.one_lt]
      by_cases h1 : β ≤ j
      · simp [h1]
      · by_cases h2 : j = β - 1
        · simp [h2]
        · have : ¬ β - 1 ≤ j := by omega
          simp [h1, h2, this]
    rw [Finset.sum_congr rfl hterm]
    have hsplit : (∑ j ∈ Finset.range (α + 1),
        if β ≤ j then ((q ^ β).totient : ℤ)
        else if j = β - 1 then -((q ^ (β - 1) : ℕ) : ℤ) else 0) =
        (∑ j ∈ Finset.Ico β (α + 1), ((q ^ β).totient : ℤ)) +
        (-((q ^ (β - 1) : ℕ) : ℤ)) := by
      have h1 : (∑ j ∈ Finset.range (α + 1),
          if β ≤ j then ((q ^ β).totient : ℤ) else 0) =
          ∑ j ∈ Finset.Ico β (α + 1), ((q ^ β).totient : ℤ) := by
        rw [← Finset.sum_filter]; congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      have hsum2 : (∑ j ∈ Finset.range (α + 1),
          if j = β - 1 then -((q ^ (β - 1) : ℕ) : ℤ) else 0) =
          -((q ^ (β - 1) : ℕ) : ℤ) := by
        rw [Finset.sum_ite_eq']; simp [show β - 1 < α + 1 by omega]
      calc (∑ j ∈ Finset.range (α + 1),
              if β ≤ j then ((q ^ β).totient : ℤ)
              else if j = β - 1 then -((q ^ (β - 1) : ℕ) : ℤ) else 0)
          = ∑ j ∈ Finset.range (α + 1),
              ((if β ≤ j then ((q ^ β).totient : ℤ) else 0) +
               (if j = β - 1 then -((q ^ (β - 1) : ℕ) : ℤ) else 0)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hb : β ≤ j
            · have hne : j ≠ β - 1 := by omega
              rw [if_pos hb, if_pos hb, if_neg hne, add_zero]
            · by_cases hjβ : j = β - 1
              · have hb' : ¬ β ≤ β - 1 := by omega
                simp [hjβ, hb']
              · simp [hb, hjβ]
        _ = (∑ j ∈ Finset.range (α + 1), if β ≤ j then ((q ^ β).totient : ℤ) else 0) +
            (∑ j ∈ Finset.range (α + 1), if j = β - 1 then -((q ^ (β - 1) : ℕ) : ℤ) else 0) :=
            Finset.sum_add_distrib
        _ = (∑ j ∈ Finset.Ico β (α + 1), ((q ^ β).totient : ℤ)) +
            (-((q ^ (β - 1) : ℕ) : ℤ)) := by
            rw [h1, hsum2]
    rw [hsplit, Finset.sum_const, Nat.card_Ico]
    have : α + 1 - β = α - β + 1 := by omega
    rw [this]; simp [sub_eq_add_neg]

private lemma ramRowSum_coprime_mul {n₁ n₂ d₁ d₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hcop : Nat.Coprime n₁ n₂) (hd₁ : d₁ ∣ n₁) (hd₂ : d₂ ∣ n₂) :
    ramRowSum (n₁ * n₂) (d₁ * d₂) = ramRowSum n₁ d₁ * ramRowSum n₂ d₂ := by
  unfold ramRowSum
  refine sum_divisors_coprime_mul hcop hn₁ hn₂ _ _ _ (fun k₁ k₂ hk₁ hk₂ => ?_)
  exact vonSterneck_factorisation d₁ d₂ k₁ k₂
    (((hcop.mul_left hcop).mul_right (hcop.mul_left hcop)).coprime_dvd_left (mul_dvd_mul hd₁ hk₁)
      |>.coprime_dvd_right (mul_dvd_mul hd₂ hk₂))

private lemma thm_FGK (n d : ℕ) (hn : 1 ≤ n) (hd : d ∣ n) :
    ramRowSum n d =
      ∏ p ∈ n.primeFactors,
        (((n.factorization p - d.factorization p + 1 : ℕ) : ℤ) *
          ((p ^ d.factorization p).totient : ℤ) -
          if d.factorization p = 0 then 0 else ((p ^ (d.factorization p - 1) : ℕ) : ℤ)) := by
  induction n using Nat.strongRecOn generalizing d with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; have : d = 1 := Nat.dvd_one.mp hd; subst this; simp [ramRowSum, vonSterneck]
    obtain ⟨q, α, m, hq, hα, hm, hcop, rfl⟩ := peel_prime_pow (by omega : 1 < n)
    obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := coprime_div_split hcop hd
    obtain ⟨β, hβ, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd₁
    have hm_lt : m < q ^ α * m := lt_mul_of_one_lt_left hm (one_lt_pow₀ hq.one_lt (by omega))
    rw [ramRowSum_coprime_mul (pow_pos hq.pos α) hm hcop (Nat.pow_dvd_pow q hβ) hd₂,
        ramRowSum_prime_pow q α β hq hβ, ih m hm_lt d₂ hm hd₂]
    have hq_not_m : q ∉ m.primeFactors := by
      intro hmem
      have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors hmem
      have := hcop.coprime_dvd_left (dvd_pow_self q (by omega : α ≠ 0))
      exact hq.not_isUnit (Nat.isUnit_iff.mpr (Nat.dvd_one.mp (this.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqm)))
    have hpf : (q ^ α * m).primeFactors = insert q m.primeFactors := by
      rw [Nat.primeFactors_mul (pow_ne_zero α hq.ne_zero) hm.ne',
          Nat.primeFactors_prime_pow (by omega) hq]
      simp
    rw [hpf, Finset.prod_insert hq_not_m]
    congr 1
    · have hfn : (q ^ α * m).factorization q = α := by
        rw [Nat.factorization_mul (pow_ne_zero α hq.ne_zero) hm.ne', Finsupp.add_apply,
            hq.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (fun h => hq_not_m (Nat.mem_primeFactors.mpr ⟨hq, h, hm.ne'⟩)),
            add_zero]
      have hfd : (q ^ β * d₂).factorization q = β := by
        have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂ hm
        have hq_not_d2 : ¬ q ∣ d₂ := fun h => hq_not_m (Nat.mem_primeFactors.mpr ⟨hq, dvd_trans h hd₂, hm.ne'⟩)
        rw [Nat.factorization_mul (pow_ne_zero β hq.ne_zero) hd₂_pos.ne', Finsupp.add_apply,
            hq.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hq_not_d2, add_zero]
      rw [hfn, hfd]
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hp_ne : p ≠ q := fun heq => hq_not_m (heq ▸ hp)
      have hfn : (q ^ α * m).factorization p = m.factorization p := by
        rw [Nat.factorization_mul (pow_ne_zero α hq.ne_zero) hm.ne', Finsupp.add_apply,
            hq.factorization_pow, Finsupp.single_eq_of_ne hp_ne, zero_add]
      have hfd : (q ^ β * d₂).factorization p = d₂.factorization p := by
        have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂ hm
        rw [Nat.factorization_mul (pow_ne_zero β hq.ne_zero) hd₂_pos.ne', Finsupp.add_apply,
            hq.factorization_pow, Finsupp.single_eq_of_ne hp_ne, zero_add]
      rw [hfn, hfd]

private lemma cor_ramRowSum_nonneg (n d : ℕ) (hn : 1 ≤ n) (hd : d ∣ n) :
    0 ≤ ramRowSum n d ∧ (ramRowSum n d = 0 ↔ Even n ∧ Odd (n / d)) := by
  rw [thm_FGK n d hn hd]
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  let f : ℕ → ℤ := fun p =>
    (((n.factorization p - d.factorization p + 1 : ℕ) : ℤ) *
      ((p ^ d.factorization p).totient : ℤ) -
      if d.factorization p = 0 then 0 else ((p ^ (d.factorization p - 1) : ℕ) : ℤ))
  have hf_ge : ∀ p ∈ n.primeFactors, 0 ≤ f p ∧ (f p = 0 ↔ p = 2 ∧ n.factorization p = d.factorization p) := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hα : 1 ≤ n.factorization p := (hprime.dvd_iff_one_le_factorization (by omega)).mp (Nat.dvd_of_mem_primeFactors hp)
    have hβ_le : d.factorization p ≤ n.factorization p :=
      (Nat.factorization_le_iff_dvd hd_pos.ne' (by omega)).mpr hd p
    dsimp [f]
    by_cases hβ0 : d.factorization p = 0
    · simp only [hβ0, ite_true, sub_zero, pow_zero, Nat.totient_one]
      constructor
      · positivity
      · constructor
        · intro h; omega
        · rintro ⟨_, heq⟩; omega
    · simp only [hβ0, ite_false]
      have htot : (p ^ d.factorization p).totient = p ^ (d.factorization p - 1) * (p - 1) :=
        Nat.totient_prime_pow hprime (by omega)
      rw [htot]
      have hp1 : 1 ≤ p := hprime.pos
      have hfac : (((n.factorization p - d.factorization p : ℕ) : ℤ) + 1) *
          ((p ^ (d.factorization p - 1) * (p - 1) : ℕ) : ℤ) -
          (p : ℤ) ^ (d.factorization p - 1) =
          (p : ℤ) ^ (d.factorization p - 1) *
            ((((n.factorization p - d.factorization p + 1 : ℕ) : ℤ)) * ((p : ℤ) - 1) - 1) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp1, Nat.cast_one, Nat.cast_add, Nat.cast_one]
        ring
      rw [hfac]
      have hpow_pos : (0 : ℤ) < (p : ℤ) ^ (d.factorization p - 1) := pow_pos (by exact_mod_cast hprime.pos) _
      have hinner_nn : 0 ≤ ((n.factorization p - d.factorization p + 1 : ℕ) : ℤ) * ((p : ℤ) - 1) - 1 := by
        have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hprime.two_le
        have h1 : (1 : ℤ) ≤ ((n.factorization p - d.factorization p + 1 : ℕ) : ℤ) := by
          exact_mod_cast Nat.succ_pos _
        nlinarith
      refine ⟨mul_nonneg hpow_pos.le hinner_nn, ?_⟩
      rw [mul_eq_zero]
      constructor
      · intro h
        have h0 := h.resolve_left hpow_pos.ne'
        have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hprime.two_le
        have h1 : (1 : ℤ) ≤ ((n.factorization p - d.factorization p + 1 : ℕ) : ℤ) := by
          exact_mod_cast Nat.succ_pos _
        have hpeq : p = 2 := by
          by_contra hne
          have hp3 : (3 : ℤ) ≤ p := by omega
          nlinarith
        have hdeq : n.factorization p - d.factorization p + 1 = 1 := by
          rw [hpeq] at h0
          norm_num at h0
          rw [hpeq, h0]
        exact ⟨hpeq, by omega⟩
      · rintro ⟨hp2, hdeq⟩
        right; rw [hdeq, hp2]; simp
  refine ⟨Finset.prod_nonneg (fun p hp => (hf_ge p hp).1), ?_⟩
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨p, hp, hfp⟩
    obtain ⟨rfl, hdeq⟩ := (hf_ge p hp).2.mp hfp
    refine ⟨even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp), ?_⟩
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2div
    have := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.div_pos (Nat.le_of_dvd hn hd) hd_pos).ne').mp h2div
    rw [Nat.factorization_div hd] at this
    simp [hdeq] at this
  · rintro ⟨hev, hodd⟩
    have h2mem : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp hev, by omega⟩
    refine ⟨2, h2mem, (hf_ge 2 h2mem).2.mpr ⟨rfl, ?_⟩⟩
    have hle : d.factorization 2 ≤ n.factorization 2 :=
      (Nat.factorization_le_iff_dvd hd_pos.ne' (by omega)).mpr hd 2
    have hnd : (n / d).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h2; exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)
    rw [Nat.factorization_div hd] at hnd
    simp at hnd; omega

/-! ### Section 7: `YCoeff` theory (`lem:multiplicativity`, `lem:n-has-SqFreepart`, prime powers) -/

private lemma YCoeff_mul (u n₁ n₂ k₁ k₂ : ℕ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hcop : Nat.Coprime n₁ n₂) (hk₁ : k₁ ∣ n₁) (hk₂ : k₂ ∣ n₂) :
    YCoeff u (n₁ * n₂) (k₁ * k₂) = YCoeff u n₁ k₁ * YCoeff u n₂ k₂ := by
  unfold YCoeff
  refine sum_divisors_coprime_mul hcop hn₁ hn₂ _ _ _ (fun d₁ d₂ hd₁ hd₂ => ?_)
  rw [vonSterneck_cross_coprime_mul hcop hk₁ hk₂ hd₁ hd₂,
      vonSterneck_diag_coprime_mul hcop hd₁ hd₂, mul_pow]
  ring

private lemma YCoeff_sqfree (u s t : ℕ) (hs : 0 < s) (hsf : Squarefree s) (ht : t ∣ s) :
    YCoeff u s t = if Odd u then (if t = s then (s : ℤ) else 0) else ramRowSum s t := by
  unfold YCoeff
  by_cases hou : Odd u
  · simp only [hou, ite_true]
    have hconv : (∑ d ∈ s.divisors, vonSterneck t (s / d) * (vonSterneck d (s / d)) ^ u) =
        ∑ d ∈ s.divisors, vonSterneck t (s / d) * moebius d := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have ⟨hval, _⟩ := ram_sqfree s d hsf (Nat.dvd_of_mem_divisors hd)
      rw [hval]
      have hd_sf : Squarefree d := hsf.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
      have hpow : (moebius d) ^ u = moebius d := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hd_sf]
        have : (-1 : ℤ) ^ u = -1 := hou.neg_one_pow
        have hpm : ((-1 : ℤ) ^ ArithmeticFunction.cardFactors d) = 1 ∨
            ((-1 : ℤ) ^ ArithmeticFunction.cardFactors d) = -1 :=
          neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors d)
        rcases hpm with h | h
        · rw [h, one_pow]
        · rw [h, this]
      rw [hpow]
    rw [hconv, prop_keyFact s t hs ht]
  · simp only [hou, ite_false]
    have heu : Even u := Nat.not_odd_iff_even.mp hou
    have hconv : (∑ d ∈ s.divisors, vonSterneck t (s / d) * (vonSterneck d (s / d)) ^ u) =
        ∑ d ∈ s.divisors, vonSterneck t (s / d) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have ⟨hval, habs⟩ := ram_sqfree s d hsf (Nat.dvd_of_mem_divisors hd)
      have hpow : (vonSterneck d (s / d)) ^ u = 1 := by
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habs with h | h
        · rw [h, one_pow]
        · rw [h, heu.neg_one_pow]
      rw [hpow, mul_one]
    rw [hconv]
    unfold ramRowSum
    symm
    refine Finset.sum_bij (fun d _ => s / d) ?_ ?_ ?_ ?_
    · intro d hd; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hs.ne'⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
      have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)
      have hd1p := Nat.pos_of_mem_divisors hd₁
      have : d₁ * (s / d₁) = d₂ * (s / d₂) := h1.trans h2.symm
      rw [heq] at this
      exact Nat.eq_of_mul_eq_mul_right (Nat.div_pos (Nat.le_of_dvd hs (Nat.dvd_of_mem_divisors hd₂)) (Nat.pos_of_mem_divisors hd₂)) this
    · intro d hd
      exact ⟨s / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hs.ne'⟩,
        Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hs.ne'⟩
    · intro d hd; exact congr_arg (vonSterneck t) (Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hs.ne').symm

private lemma YCoeff_odd_prime_pow (q r i : ℕ) (hq : q.Prime) (hi : i ≤ 2 * r + 1) :
    YCoeff 1 (q ^ (2 * r + 1)) (q ^ i) =
      if i = r + 1 then ((q ^ (2 * r + 1) : ℕ) : ℤ) else 0 := by
  unfold YCoeff
  rw [Nat.divisors_prime_pow hq (2 * r + 1), Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, pow_one]
  have hdiv : ∀ a : ℕ, a ≤ 2 * r + 1 → q ^ (2 * r + 1) / q ^ a = q ^ (2 * r + 1 - a) := fun a ha => by
    have : q ^ (2 * r + 1) = q ^ a * q ^ (2 * r + 1 - a) := by rw [← pow_add, Nat.add_sub_cancel' ha]
    rw [this, Nat.mul_div_cancel_left _ (pow_pos hq.pos a)]
  have hstep1 : (∑ a ∈ Finset.range (2 * r + 1 + 1),
      vonSterneck (q ^ i) (q ^ (2 * r + 1) / q ^ a) * vonSterneck (q ^ a) (q ^ (2 * r + 1) / q ^ a)) =
      (∑ a ∈ Finset.range (r + 1), vonSterneck (q ^ i) (q ^ (2 * r + 1 - a)) * ((q ^ a).totient : ℤ)) +
      vonSterneck (q ^ i) (q ^ r) * (-((q ^ r : ℕ) : ℤ)) := by
    have hcut : (∑ a ∈ Finset.range (2 * r + 1 + 1),
        vonSterneck (q ^ i) (q ^ (2 * r + 1) / q ^ a) * vonSterneck (q ^ a) (q ^ (2 * r + 1) / q ^ a)) =
        ∑ a ∈ Finset.range (r + 2),
          vonSterneck (q ^ i) (q ^ (2 * r + 1) / q ^ a) * vonSterneck (q ^ a) (q ^ (2 * r + 1) / q ^ a) := by
      symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun a ha hna => ?_
      simp only [Finset.mem_range] at ha hna
      rw [hdiv a (by omega), vonSterneck_prime_pow q a _ hq (by omega)]
      simp only [Nat.pow_dvd_pow_iff_le_right hq.one_lt]
      simp [show ¬ a ≤ 2 * r + 1 - a by omega, show ¬ a - 1 ≤ 2 * r + 1 - a by omega]
    rw [hcut, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun a ha => ?_
      simp only [Finset.mem_range] at ha
      rw [hdiv a (by omega)]
      congr 1
      by_cases ha0 : a = 0
      · subst ha0; simp [vonSterneck]
      · rw [vonSterneck_prime_pow q a _ hq (by omega)]; simp only [Nat.pow_dvd_pow_iff_le_right hq.one_lt]
        simp [show a ≤ 2 * r + 1 - a by omega]
    · rw [hdiv (r + 1) (by omega), show 2 * r + 1 - (r + 1) = r by omega]
      congr 1
      rw [vonSterneck_prime_pow q (r + 1) _ hq (by omega)]
      simp only [Nat.pow_dvd_pow_iff_le_right hq.one_lt]
      simp
  rw [hstep1]
  have hqi_val : ∀ m : ℕ, vonSterneck (q ^ i) (q ^ m) =
      if i ≤ m then ((q ^ i).totient : ℤ)
      else if i = m + 1 then -((q ^ (i - 1) : ℕ) : ℤ)
      else 0 := by
    intro m
    by_cases hi0 : i = 0
    · subst hi0; simp [vonSterneck]
    rw [vonSterneck_prime_pow q i _ hq (by omega)]
    simp only [Nat.pow_dvd_pow_iff_le_right hq.one_lt]
    by_cases h1 : i ≤ m
    · simp [h1]
    · by_cases h2 : i = m + 1
      · simp [h2]
      · simp [h1, h2, show ¬ i - 1 ≤ m by omega]
  by_cases hir : i = r + 1
  · subst hir
    simp only [ite_true]
    have hsum : (∑ a ∈ Finset.range (r + 1),
        vonSterneck (q ^ (r + 1)) (q ^ (2 * r + 1 - a)) * ((q ^ a).totient : ℤ)) =
        ((q ^ (r + 1)).totient : ℤ) * ∑ a ∈ Finset.range (r + 1), ((q ^ a).totient : ℤ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha => ?_
      rw [hqi_val, if_pos (by simp only [Finset.mem_range] at ha; omega), mul_comm]
    rw [hsum, sum_totient_prime_pow_z q r hq, hqi_val r, if_neg (by omega), if_pos rfl,
        Nat.totient_prime_pow hq (by omega : 0 < r + 1)]
    have hq1 : 1 ≤ q := hq.pos
    simp only [Nat.add_sub_cancel]; push_cast [hq1]; ring
  · rw [if_neg hir]
    by_cases hlt : i ≤ r
    · have hsum : (∑ a ∈ Finset.range (r + 1),
          vonSterneck (q ^ i) (q ^ (2 * r + 1 - a)) * ((q ^ a).totient : ℤ)) =
          ((q ^ i).totient : ℤ) * ∑ a ∈ Finset.range (r + 1), ((q ^ a).totient : ℤ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha => ?_
        rw [hqi_val, if_pos (by simp only [Finset.mem_range] at ha; omega), mul_comm]
      rw [hsum, sum_totient_prime_pow_z q r hq, hqi_val r, if_pos hlt]; push_cast; ring
    · have hge : r + 2 ≤ i := by omega
      rw [hqi_val r, if_neg (by omega), if_neg (by omega), zero_mul, add_zero]
      set M : ℕ := 2 * r + 1 - i
      have hcut : (∑ a ∈ Finset.range (r + 1),
          vonSterneck (q ^ i) (q ^ (2 * r + 1 - a)) * ((q ^ a).totient : ℤ)) =
          (∑ a ∈ Finset.range (M + 1), ((q ^ i).totient : ℤ) * ((q ^ a).totient : ℤ)) +
          (-((q ^ (i - 1) : ℕ) : ℤ)) * ((q ^ (M + 1)).totient : ℤ) := by
        have hsub : (∑ a ∈ Finset.range (r + 1),
            vonSterneck (q ^ i) (q ^ (2 * r + 1 - a)) * ((q ^ a).totient : ℤ)) =
            ∑ a ∈ Finset.range (M + 2),
              vonSterneck (q ^ i) (q ^ (2 * r + 1 - a)) * ((q ^ a).totient : ℤ) := by
          symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun a _ hna => ?_
          simp only [Finset.mem_range] at hna
          rw [hqi_val, if_neg (by omega), if_neg (by omega), zero_mul]
        rw [hsub, Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun a ha => ?_
          rw [hqi_val, if_pos (by simp only [Finset.mem_range] at ha; omega)]
        · rw [hqi_val, if_neg (by omega), if_pos (by omega)]
      rw [hcut, ← Finset.mul_sum, sum_totient_prime_pow_z q M hq,
          Nat.totient_prime_pow hq (by omega : 0 < i),
          Nat.totient_prime_pow hq (by omega : 0 < M + 1)]
      have hq1 : 1 ≤ q := hq.pos
      simp only [Nat.add_sub_cancel]
      have hpow : (q : ℤ) ^ (i - 1) * (q : ℤ) ^ M = (q : ℤ) ^ (2 * r) := by
        rw [← pow_add]; congr 1; omega
      push_cast [hq1]; ring

private lemma YCoeff_even_prime_pow (q r i : ℕ) (hq : q.Prime) (hr : 1 ≤ r) (hi : i ≤ 2 * r) :
    YCoeff 1 (q ^ (2 * r)) (q ^ i) =
      if i ≤ r then ((q ^ r * (q ^ i).totient : ℕ) : ℤ) else 0 := by
  unfold YCoeff
  rw [Nat.divisors_prime_pow hq (2 * r), Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, pow_one]
  have hdiv : ∀ a : ℕ, a ≤ 2 * r → q ^ (2 * r) / q ^ a = q ^ (2 * r - a) := fun a ha => by
    have : q ^ (2 * r) = q ^ a * q ^ (2 * r - a) := by rw [← pow_add, Nat.add_sub_cancel' ha]
    rw [this, Nat.mul_div_cancel_left _ (pow_pos hq.pos a)]
  have hstep1 : (∑ a ∈ Finset.range (2 * r + 1),
      vonSterneck (q ^ i) (q ^ (2 * r) / q ^ a) * vonSterneck (q ^ a) (q ^ (2 * r) / q ^ a)) =
      ∑ a ∈ Finset.range (r + 1), vonSterneck (q ^ i) (q ^ (2 * r - a)) * ((q ^ a).totient : ℤ) := by
    have hcut : (∑ a ∈ Finset.range (2 * r + 1),
        vonSterneck (q ^ i) (q ^ (2 * r) / q ^ a) * vonSterneck (q ^ a) (q ^ (2 * r) / q ^ a)) =
        ∑ a ∈ Finset.range (r + 1),
          vonSterneck (q ^ i) (q ^ (2 * r) / q ^ a) * vonSterneck (q ^ a) (q ^ (2 * r) / q ^ a) := by
      symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun a ha hna => ?_
      simp only [Finset.mem_range] at ha hna
      rw [hdiv a (by omega), vonSterneck_prime_pow q a _ hq (by omega)]
      simp only [Nat.pow_dvd_pow_iff_le_right hq.one_lt]
      simp [show ¬ a ≤ 2 * r - a by omega, show ¬ a - 1 ≤ 2 * r - a by omega]
    rw [hcut]; refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_range] at ha
    rw [hdiv a (by omega)]
    congr 1
    by_cases ha0 : a = 0
    · subst ha0; simp [vonSterneck]
    · rw [vonSterneck_prime_pow q a _ hq (by omega)]; simp only [Nat.pow_dvd_pow_iff_le_right hq.one_lt]
      simp [show a ≤ 2 * r - a by omega]
  rw [hstep1]
  have hqi_val : ∀ m : ℕ, vonSterneck (q ^ i) (q ^ m) =
      if i ≤ m then ((q ^ i).totient : ℤ)
      else if i = m + 1 then -((q ^ (i - 1) : ℕ) : ℤ)
      else 0 := by
    intro m
    by_cases hi0 : i = 0
    · subst hi0; simp [vonSterneck]
    rw [vonSterneck_prime_pow q i _ hq (by omega)]
    simp only [Nat.pow_dvd_pow_iff_le_right hq.one_lt]
    by_cases h1 : i ≤ m
    · simp [h1]
    · by_cases h2 : i = m + 1
      · simp [h2]
      · simp [h1, h2, show ¬ i - 1 ≤ m by omega]
  by_cases hir : i ≤ r
  · rw [if_pos hir]
    have hsum : (∑ a ∈ Finset.range (r + 1),
        vonSterneck (q ^ i) (q ^ (2 * r - a)) * ((q ^ a).totient : ℤ)) =
        ((q ^ i).totient : ℤ) * ∑ a ∈ Finset.range (r + 1), ((q ^ a).totient : ℤ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha => ?_
      rw [hqi_val, if_pos (by simp only [Finset.mem_range] at ha; omega), mul_comm]
    rw [hsum, sum_totient_prime_pow_z q r hq]; push_cast; ring
  · rw [if_neg hir]
    set M : ℕ := 2 * r - i
    have hcut : (∑ a ∈ Finset.range (r + 1),
        vonSterneck (q ^ i) (q ^ (2 * r - a)) * ((q ^ a).totient : ℤ)) =
        (∑ a ∈ Finset.range (M + 1), ((q ^ i).totient : ℤ) * ((q ^ a).totient : ℤ)) +
        (-((q ^ (i - 1) : ℕ) : ℤ)) * ((q ^ (M + 1)).totient : ℤ) := by
      have hsub : (∑ a ∈ Finset.range (r + 1),
          vonSterneck (q ^ i) (q ^ (2 * r - a)) * ((q ^ a).totient : ℤ)) =
          ∑ a ∈ Finset.range (M + 2),
            vonSterneck (q ^ i) (q ^ (2 * r - a)) * ((q ^ a).totient : ℤ) := by
        symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun a _ hna => ?_
        simp only [Finset.mem_range] at hna
        rw [hqi_val, if_neg (by omega), if_neg (by omega), zero_mul]
      rw [hsub, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun a ha => ?_
        rw [hqi_val, if_pos (by simp only [Finset.mem_range] at ha; omega)]
      · rw [hqi_val, if_neg (by omega), if_pos (by omega)]
    rw [hcut, ← Finset.mul_sum, sum_totient_prime_pow_z q M hq,
        Nat.totient_prime_pow hq (by omega : 0 < i),
        Nat.totient_prime_pow hq (by omega : 0 < M + 1)]
    have hq1 : 1 ≤ q := hq.pos
    simp only [Nat.add_sub_cancel]; push_cast [hq1]; ring

private lemma YCoeff0_eq_ramRowSum (n k : ℕ) (hn : 1 ≤ n) :
    YCoeff 0 n k = ramRowSum n k := by
  unfold YCoeff ramRowSum
  simp only [pow_zero, mul_one]
  symm
  refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
  · intro d hd; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), by omega⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
    have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)
    have : d₁ * (n / d₁) = d₂ * (n / d₂) := h1.trans h2.symm
    rw [heq] at this
    exact Nat.eq_of_mul_eq_mul_right (Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd₂)) (Nat.pos_of_mem_divisors hd₂)) this
  · intro d hd
    exact ⟨n / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), by omega⟩,
      Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega)⟩
  · intro d hd; exact congr_arg (vonSterneck k) (Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega)).symm

private lemma scaleFactor_mul {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hcop : Nat.Coprime n₁ n₂) :
    scaleFactor (n₁ * n₂) = scaleFactor n₁ * scaleFactor n₂ := by
  unfold scaleFactor
  rw [Nat.primeFactors_mul hn₁.ne' hn₂.ne',
      Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp_ne : ¬ p ∣ n₂ := fun h => Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, hn₂.ne'⟩)
    rw [Nat.factorization_mul hn₁.ne' hn₂.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hp_ne, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp_ne : ¬ p ∣ n₁ := fun h => Finset.disjoint_left.mp hcop.disjoint_primeFactors.symm hp
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, hn₁.ne'⟩)
    rw [Nat.factorization_mul hn₁.ne' hn₂.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hp_ne, zero_add]

private lemma scaleFactor_prime_pow (q a : ℕ) (hq : q.Prime) (ha : 1 ≤ a) :
    scaleFactor (q ^ a) = if Odd a then q ^ a else q ^ (a / 2) := by
  unfold scaleFactor
  rw [Nat.primeFactors_prime_pow (by omega) hq, Finset.prod_singleton,
      hq.factorization_pow, Finsupp.single_eq_same]

private lemma YCoeff1_nonneg_and_dvd (n k : ℕ) (hn : 1 ≤ n) (hk : k ∣ n) :
    0 ≤ YCoeff 1 n k ∧ (scaleFactor n : ℤ) ∣ YCoeff 1 n k := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; have : k = 1 := Nat.dvd_one.mp hk; subst this
      simp [YCoeff, vonSterneck, scaleFactor]
    obtain ⟨q, a, m, hq, ha, hm, hcop, rfl⟩ := peel_prime_pow (by omega : 1 < n)
    obtain ⟨k₁, k₂, hk₁, hk₂, rfl⟩ := coprime_div_split hcop hk
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hq).mp hk₁
    have hm_lt : m < q ^ a * m := lt_mul_of_one_lt_left hm (one_lt_pow₀ hq.one_lt (by omega))
    rw [YCoeff_mul 1 (q ^ a) m (q ^ i) k₂ (pow_pos hq.pos a) hm hcop (Nat.pow_dvd_pow q hi) hk₂,
        scaleFactor_mul (pow_pos hq.pos a) hm hcop, Nat.cast_mul]
    obtain ⟨hnn2, hdvd2⟩ := ih m hm_lt k₂ hm hk₂
    have ⟨hnn1, hdvd1⟩ : 0 ≤ YCoeff 1 (q ^ a) (q ^ i) ∧
        (scaleFactor (q ^ a) : ℤ) ∣ YCoeff 1 (q ^ a) (q ^ i) := by
      rw [scaleFactor_prime_pow q a hq ha]
      by_cases hao : Odd a
      · obtain ⟨r, rfl⟩ := hao
        rw [if_pos ⟨r, rfl⟩, YCoeff_odd_prime_pow q r i hq hi]
        split_ifs
        · exact ⟨by positivity, dvd_rfl⟩
        · exact ⟨le_rfl, dvd_zero _⟩
      · have hae : Even a := Nat.not_odd_iff_even.mp hao
        obtain ⟨r, rfl⟩ := hae
        have hr : 1 ≤ r := by omega
        have hr2 : r + r = 2 * r := by omega
        have hd2 : (r + r) / 2 = r := by omega
        rw [if_neg hao, hd2, hr2]
        rw [hr2] at hi
        rw [YCoeff_even_prime_pow q r i hq hr hi]
        split_ifs
        · refine ⟨by positivity, ⟨((q ^ i).totient : ℤ), by push_cast; ring⟩⟩
        · exact ⟨le_rfl, dvd_zero _⟩
    exact ⟨mul_nonneg hnn1 hnn2, mul_dvd_mul hdvd1 hdvd2⟩

private lemma YCoeff_u_4m_nonneg (u n k : ℕ) (hn : 1 ≤ n) (hk : k ∣ n)
    (h : Squarefree n ∨ ∃ m : ℕ, Odd m ∧ Squarefree m ∧ n = 4 * m) :
    0 ≤ YCoeff u n k := by
  rcases h with hsf | ⟨m, hm, hsf, rfl⟩
  · rw [YCoeff_sqfree u n k hn hsf hk]
    split_ifs
    · positivity
    · exact le_rfl
    · exact (cor_ramRowSum_nonneg n k hn hk).1
  · have hm_pos : 0 < m := by obtain ⟨t, rfl⟩ := hm; omega
    have hcop4m : Nat.Coprime 4 m := (Nat.coprime_two_left.mpr hm).pow_left 2
    obtain ⟨k₁, k₂, hk₁, hk₂, rfl⟩ := coprime_div_split hcop4m hk
    rw [YCoeff_mul u 4 m k₁ k₂ (by norm_num) hm_pos hcop4m hk₁ hk₂]
    have h2 : 0 ≤ YCoeff u m k₂ := by
      rw [YCoeff_sqfree u m k₂ hm_pos hsf hk₂]
      split_ifs
      · positivity
      · exact le_rfl
      · exact (cor_ramRowSum_nonneg m k₂ hm_pos hk₂).1
    have h1 : 0 ≤ YCoeff u 4 k₁ := by
      have hk1_cases : k₁ = 1 ∨ k₁ = 2 ∨ k₁ = 4 := by
        obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show k₁ ∣ 2 ^ 2 by simpa using hk₁)
        interval_cases j <;> simp
      have hds : (4 : ℕ).divisors = {1, 2, 4} := by decide
      have hc41 : vonSterneck 4 1 = 0 := by
        rw [show vonSterneck 4 1 = vonSterneck (2 ^ 2) 1 by norm_num, vonSterneck_prime_pow 2 2 1 Nat.prime_two (by norm_num)]; norm_num
      have hc22 : vonSterneck 2 2 = 1 := by
        rw [show vonSterneck 2 2 = vonSterneck (2 ^ 1) 2 by norm_num, vonSterneck_prime_pow 2 1 2 Nat.prime_two (by norm_num)]; norm_num
      have hc21 : vonSterneck 2 1 = -1 := by
        rw [show vonSterneck 2 1 = vonSterneck (2 ^ 1) 1 by norm_num, vonSterneck_prime_pow 2 1 1 Nat.prime_two (by norm_num)]; norm_num
      have hc42 : vonSterneck 4 2 = -2 := by
        rw [show vonSterneck 4 2 = vonSterneck (2 ^ 2) 2 by norm_num, vonSterneck_prime_pow 2 2 2 Nat.prime_two (by norm_num)]; norm_num
      have hc44 : vonSterneck 4 4 = 2 := by
        rw [show vonSterneck 4 4 = vonSterneck (2 ^ 2) 4 by norm_num, vonSterneck_prime_pow 2 2 4 Nat.prime_two (by norm_num)]
        rw [if_pos (by norm_num : 2 ^ 2 ∣ 4)]
        exact_mod_cast (by decide : (2 ^ 2).totient = 2)
      have h0u : 0 ≤ (0 : ℤ) ^ u := by cases u <;> simp
      unfold YCoeff
      rw [hds]
      rcases hk1_cases with rfl | rfl | rfl <;>
        simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4} : Finset ℕ)),
          Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4} : Finset ℕ)),
          Finset.sum_singleton, Nat.div_one, show (4 : ℕ) / 2 = 2 by norm_num, Nat.div_self (by norm_num : 0 < 4),
          vonSterneck_one, hc41, hc22, hc21, hc42, hc44] <;>
        (cases u <;> norm_num <;> positivity)
    exact mul_nonneg h1 h2

/-! ### Section 8: Example `nonnegLinCombElls` and `prop:prime-powers-u-NOT-pos` -/

private lemma trivMult_prime_pow (q a u : ℕ) (hq : q.Prime) (hu : 1 ≤ u) :
    trivMult (q ^ a) u =
      1 + ∑ j ∈ Finset.Icc 1 (a / 2), ((q ^ j - q ^ (j - 1) : ℕ) : ℤ) ^ u +
        if Odd a then (-((q ^ (a / 2) : ℕ) : ℤ)) ^ u else 0 := by
  unfold trivMult
  rw [Nat.divisors_prime_pow hq a, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hdiv : ∀ j : ℕ, j ≤ a → q ^ a / q ^ j = q ^ (a - j) := fun j hj => by
    have : q ^ a = q ^ j * q ^ (a - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
    rw [this, Nat.mul_div_cancel_left _ (pow_pos hq.pos j)]
  have hterm : ∀ j ∈ Finset.range (a + 1),
      (vonSterneck (q ^ j) (q ^ a / q ^ j)) ^ u =
        (if j = 0 then 1 else 0) +
        (if 1 ≤ j ∧ j ≤ a / 2 then ((q ^ j - q ^ (j - 1) : ℕ) : ℤ) ^ u else 0) +
        (if Odd a ∧ j = a / 2 + 1 then (-((q ^ (a / 2) : ℕ) : ℤ)) ^ u else 0) := by
    intro j hj
    have hj_le : j ≤ a := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [hdiv j hj_le]
    by_cases hj0 : j = 0
    · subst hj0; simp [vonSterneck]
    rw [vonSterneck_prime_pow q j _ hq (by omega)]
    simp only [Nat.pow_dvd_pow_iff_le_right hq.one_lt]
    by_cases h1 : j ≤ a / 2
    · have hle : j ≤ a - j := by omega
      have hne : j ≠ a / 2 + 1 := by omega
      have hj1 : 1 ≤ j := by omega
      rw [if_pos hle, if_neg hj0, if_pos ⟨hj1, h1⟩, if_neg (by tauto : ¬ (Odd a ∧ j = a / 2 + 1))]
      rw [Nat.totient_prime_pow hq (by omega : 0 < j)]
      have hsub : q ^ j - q ^ (j - 1) = q ^ (j - 1) * (q - 1) := by
        have hjpow : q ^ j = q ^ (j - 1) * q := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
        rw [hjpow, Nat.mul_sub_left_distrib, mul_one]
      rw [hsub]; simp
    · have h1' : ¬ j ≤ a - j := by omega
      rw [if_neg h1', if_neg hj0, if_neg (by tauto : ¬ (1 ≤ j ∧ j ≤ a / 2))]
      by_cases ho : Odd a
      · by_cases h2 : j = a / 2 + 1
        · have hle' : j - 1 ≤ a - j := by obtain ⟨k, rfl⟩ := ho; omega
          rw [if_pos hle', if_pos ⟨ho, h2⟩]
          have : j - 1 = a / 2 := by omega
          rw [this]; simp
        · have hle' : ¬ j - 1 ≤ a - j := by obtain ⟨k, rfl⟩ := ho; omega
          rw [if_neg hle', if_neg (by tauto : ¬ (Odd a ∧ j = a / 2 + 1)), zero_pow (by omega : u ≠ 0)]; ring
      · have he : Even a := Nat.not_odd_iff_even.mp ho
        have hle' : ¬ j - 1 ≤ a - j := by obtain ⟨k, rfl⟩ := he; omega
        rw [if_neg hle', if_neg (by tauto : ¬ (Odd a ∧ j = a / 2 + 1)), zero_pow (by omega : u ≠ 0)]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · simp
    · rw [← Finset.sum_filter]; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  · by_cases ho : Odd a
    · simp only [ho, true_and, ite_true, Finset.sum_ite_eq']
      have : a / 2 + 1 < a + 1 := by obtain ⟨k, rfl⟩ := ho; omega
      simp [this]
    · simp [ho]

private lemma sum_geom_phi_pow (q k u : ℕ) (hq : q.Prime) :
    (∑ j ∈ Finset.Icc 1 k, ((q ^ j - q ^ (j - 1) : ℕ) : ℤ) ^ u) * ((q : ℤ) ^ u - 1) =
      ((q : ℤ) ^ (k * u) - 1) * ((q : ℤ) - 1) ^ u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert hmem, add_mul, ih]
    have hval : ((q ^ (k + 1) - q ^ k : ℕ) : ℤ) = (q : ℤ) ^ k * ((q : ℤ) - 1) := by
      have h1 : q ^ (k + 1) - q ^ k = q ^ k * (q - 1) := by
        rw [pow_succ, Nat.mul_sub_left_distrib, mul_one]
      rw [h1]; push_cast [hq.pos]; ring
    simp only [Nat.add_sub_cancel, hval, mul_pow]
    have hpow : ((q : ℤ) ^ k) ^ u = (q : ℤ) ^ (k * u) := (pow_mul _ _ _).symm
    have hpow2 : (q : ℤ) ^ ((k + 1) * u) = (q : ℤ) ^ (k * u) * (q : ℤ) ^ u := by
      rw [← pow_add]; congr 1; ring
    rw [hpow, hpow2]; ring

private lemma trivMult_even_gt (q k u : ℕ) (hq : q.Prime) (hk : 1 ≤ k) (hu : 3 ≤ u)
    (hne4 : q ^ (2 * k) ≠ 4) (h3 : u = 3 → q ^ (2 * k) ≠ 9 ∧ q ^ (2 * k) ≠ 16) :
    ((q ^ (2 * k) : ℕ) : ℤ) < trivMult (q ^ (2 * k)) u := by
  rw [trivMult_prime_pow q (2 * k) u hq (by omega), if_neg (by simp : ¬ Odd (2 * k)), add_zero]
  have hd2 : 2 * k / 2 = k := by omega
  rw [hd2]
  have hden : (0 : ℤ) < (q : ℤ) ^ u - 1 := by
    have : 2 ^ 3 ≤ q ^ u := le_trans (Nat.pow_le_pow_left hq.two_le 3) (Nat.pow_le_pow_right hq.pos hu)
    have h1 : (1 : ℤ) < ((q ^ u : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 < q ^ u)
    rw [Nat.cast_pow] at h1; linarith
  have hmul := sum_geom_phi_pow q k u hq
  -- Enough to show (q^(k*u) - 1)*(q - 1)^u > (q^(2*k) - 1)*(q^u - 1)
  suffices hkey : ((q : ℤ) ^ (2 * k) - 1) * ((q : ℤ) ^ u - 1) <
      ((q : ℤ) ^ (k * u) - 1) * ((q : ℤ) - 1) ^ u by
    have hsub : (∑ j ∈ Finset.Icc 1 k, ((q ^ j - q ^ (j - 1) : ℕ) : ℤ) ^ u) >
        (q : ℤ) ^ (2 * k) - 1 := by
      nlinarith
    push_cast; linarith
  have hq2 : 2 ≤ q := hq.two_le
  -- Monotonicity: suffices for u0 = 3 (or 4 when (q, k) ∈ {(3, 1), (2, 2)}, or 4 when (q, k) = (2, 1) -> excluded!)
  have hgeom_mono : ∀ v : ℕ, 3 ≤ v → v ≤ u →
      ((q : ℤ) ^ (k * v) - 1) * ((q : ℤ) - 1) ^ v * ((q : ℤ) ^ u - 1) ≤
      ((q : ℤ) ^ (k * u) - 1) * ((q : ℤ) - 1) ^ u * ((q : ℤ) ^ v - 1) := by
    intro v hv hvu
    have h1 : (q : ℤ) - 1 ≥ 1 := by omega
    have hpow_le : ((q : ℤ) - 1) ^ v ≤ ((q : ℤ) - 1) ^ u := pow_le_pow_right₀ h1 hvu
    have hS : (∑ j ∈ Finset.Icc 1 k, ((q ^ j - q ^ (j - 1) : ℕ) : ℤ) ^ v) ≤
        ∑ j ∈ Finset.Icc 1 k, ((q ^ j - q ^ (j - 1) : ℕ) : ℤ) ^ u := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hbase : (1 : ℤ) ≤ ((q ^ j - q ^ (j - 1) : ℕ) : ℤ) := by
        have hpos : 0 < q ^ j - q ^ (j - 1) := Nat.sub_pos_of_lt
          (Nat.pow_lt_pow_right hq.one_lt (by omega))
        exact_mod_cast hpos
      exact pow_le_pow_right₀ hbase hvu
    have hv_eq := sum_geom_phi_pow q k v hq
    have hdv : (0 : ℤ) < (q : ℤ) ^ v - 1 := by
      have : 2 ^ 3 ≤ q ^ v := le_trans (Nat.pow_le_pow_left hq2 3) (Nat.pow_le_pow_right hq.pos hv)
      have h1 : (1 : ℤ) < ((q ^ v : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 < q ^ v)
      rw [Nat.cast_pow] at h1; linarith
    calc ((q : ℤ) ^ (k * v) - 1) * ((q : ℤ) - 1) ^ v * ((q : ℤ) ^ u - 1)
        = (∑ j ∈ Finset.Icc 1 k, ((q ^ j - q ^ (j - 1) : ℕ) : ℤ) ^ v) * ((q : ℤ) ^ v - 1) * ((q : ℤ) ^ u - 1) := by rw [hv_eq]
      _ ≤ (∑ j ∈ Finset.Icc 1 k, ((q ^ j - q ^ (j - 1) : ℕ) : ℤ) ^ u) * ((q : ℤ) ^ u - 1) * ((q : ℤ) ^ v - 1) := by
          have hSv_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 k, ((q ^ j - q ^ (j - 1) : ℕ) : ℤ) ^ v :=
            Finset.sum_nonneg fun j _ => by positivity
          have hprod_pos : (0 : ℤ) < ((q : ℤ) ^ v - 1) * ((q : ℤ) ^ u - 1) := mul_pos hdv hden
          have hmul_le := mul_le_mul_of_nonneg_right hS hprod_pos.le
          linarith
      _ = ((q : ℤ) ^ (k * u) - 1) * ((q : ℤ) - 1) ^ u * ((q : ℤ) ^ v - 1) := by rw [hmul]
  have lift : ∀ v : ℕ, 3 ≤ v → v ≤ u →
      ((q : ℤ) ^ (2 * k) - 1) * ((q : ℤ) ^ v - 1) < ((q : ℤ) ^ (k * v) - 1) * ((q : ℤ) - 1) ^ v →
      ((q : ℤ) ^ (2 * k) - 1) * ((q : ℤ) ^ u - 1) < ((q : ℤ) ^ (k * u) - 1) * ((q : ℤ) - 1) ^ u := by
    intro v hv hvu hlt
    have hdv : (0 : ℤ) < (q : ℤ) ^ v - 1 := by
      have : 2 ^ 3 ≤ q ^ v := le_trans (Nat.pow_le_pow_left hq2 3) (Nat.pow_le_pow_right hq.pos hv)
      have h1 : (1 : ℤ) < ((q ^ v : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 < q ^ v)
      rw [Nat.cast_pow] at h1; linarith
    have hmo := hgeom_mono v hv hvu
    nlinarith
  by_cases hk1 : k = 1
  · subst hk1
    have hq_ne2 : q ≠ 2 := by intro h; subst h; exact hne4 (by norm_num)
    have hq3 : 3 ≤ q := by omega
    by_cases hq_eq3 : q = 3
    · subst hq_eq3
      have hu4 : 4 ≤ u := by
        by_contra hlt; have : u = 3 := by omega
        exact (h3 this).1 (by norm_num)
      exact lift 4 (by norm_num) hu4 (by norm_num)
    · have hq5 : 5 ≤ q := by
        have := hq.eq_one_or_self_of_dvd 2
        omega
      refine lift 3 (by norm_num) hu ?_
      have hq5z : (5 : ℤ) ≤ q := by exact_mod_cast hq5
      have hdiff : ((q : ℤ) ^ 3 - 1) * ((q : ℤ) - 1) ^ 3 - ((q : ℤ) ^ 2 - 1) * ((q : ℤ) ^ 3 - 1) =
          ((q : ℤ) ^ 3 - 1) * ((q : ℤ) - 1) * (q : ℤ) * ((q : ℤ) - 3) := by ring
      have hq3_gt1 : 0 < (q : ℤ) ^ 3 - 1 := by nlinarith [sq_nonneg (q : ℤ)]
      have hpos : 0 < ((q : ℤ) ^ 3 - 1) * ((q : ℤ) - 1) * (q : ℤ) * ((q : ℤ) - 3) :=
        mul_pos (mul_pos (mul_pos hq3_gt1 (by linarith)) (by linarith)) (by linarith)
      simp only [show (2 : ℕ) * 1 = 2 by norm_num, show (1 : ℕ) * 3 = 3 by norm_num]; linarith
  · by_cases hk2 : k = 2
    · subst hk2
      by_cases hq_eq2 : q = 2
      · subst hq_eq2
        have hu4 : 4 ≤ u := by
          by_contra hlt; have : u = 3 := by omega
          exact (h3 this).2 (by norm_num)
        exact lift 4 (by norm_num) hu4 (by norm_num)
      · have hq3z : (3 : ℤ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
        refine lift 3 (by norm_num) hu ?_

        have hf1 : ((q : ℤ) ^ 6 - 1) * ((q : ℤ) - 1) ^ 3 =
            ((q : ℤ) ^ 3 - 1) * ((q : ℤ) - 1) * (((q : ℤ) ^ 3 + 1) * ((q : ℤ) - 1) ^ 2) := by ring
        have hf2 : ((q : ℤ) ^ 4 - 1) * ((q : ℤ) ^ 3 - 1) =
            ((q : ℤ) ^ 3 - 1) * ((q : ℤ) - 1) * ((q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + 1) := by ring
        have hpos : 0 < ((q : ℤ) ^ 3 - 1) * ((q : ℤ) - 1) := by nlinarith
        have hcmp : ((q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + 1) < ((q : ℤ) ^ 3 + 1) * ((q : ℤ) - 1) ^ 2 := by
          have : ((q : ℤ) ^ 3 + 1) * ((q : ℤ) - 1) ^ 2 - ((q : ℤ) ^ 3 + (q : ℤ) ^ 2 + (q : ℤ) + 1) =
              (q : ℤ) ^ 4 * ((q : ℤ) - 3) + (q : ℤ) * ((q : ℤ) ^ 3 - 3) := by ring
          nlinarith
        simp only [show (2 : ℕ) * 2 = 4 by norm_num, show (2 : ℕ) * 3 = 6 by norm_num]
        rw [hf1, hf2]
        exact mul_lt_mul_of_pos_left hcmp hpos
    · have hk3 : 3 ≤ k := by omega
      refine lift 3 (by norm_num) hu ?_
      have hq2z : (2 : ℤ) ≤ q := by exact_mod_cast hq2
      have hq3_pos : (0 : ℤ) < (q : ℤ) ^ 3 := by positivity
      have hq2k_ge : (q : ℤ) ^ 3 ≤ (q : ℤ) ^ k := pow_le_pow_right₀ (by linarith) hk3
      have h1 : (q : ℤ) ^ (3 * k) - 1 = (q : ℤ) ^ (2 * k) * (q : ℤ) ^ k - 1 := by
        rw [← pow_add]; congr 2; ring
      have h2 : (q : ℤ) ^ (k * 3) = (q : ℤ) ^ (3 * k) := by rw [mul_comm]
      rw [h2, h1]
      have hq_sub1 : (1 : ℤ) ≤ ((q : ℤ) - 1) ^ 3 := by nlinarith
      have hq3_gt : (q : ℤ) ^ 3 - 1 ≥ 7 := by nlinarith
      have hq3_le : (q : ℤ) ^ 3 ≤ (q : ℤ) ^ (2 * k) := pow_le_pow_right₀ (by linarith) (by omega)
      have hq2k_pos : (0 : ℤ) < (q : ℤ) ^ (2 * k) := pow_pos (by linarith) _
      have hstep1 : (q : ℤ) ^ (2 * k) * (q : ℤ) ^ 3 ≤ (q : ℤ) ^ (2 * k) * (q : ℤ) ^ k :=
        mul_le_mul_of_nonneg_left hq2k_ge hq2k_pos.le
      have hstep2 : ((q : ℤ) ^ (2 * k) * (q : ℤ) ^ 3 - 1) ≤
          ((q : ℤ) ^ (2 * k) * (q : ℤ) ^ k - 1) * ((q : ℤ) - 1) ^ 3 := by
        have hq3_ge1 : (1 : ℤ) ≤ (q : ℤ) ^ 3 := by nlinarith
        have hprod_ge : (1 : ℤ) ≤ (q : ℤ) ^ (2 * k) * (q : ℤ) ^ 3 :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hq3_ge1
        have h1pos : 0 ≤ (q : ℤ) ^ (2 * k) * (q : ℤ) ^ k - 1 := by linarith
        calc (q : ℤ) ^ (2 * k) * (q : ℤ) ^ 3 - 1
            ≤ (q : ℤ) ^ (2 * k) * (q : ℤ) ^ k - 1 := by linarith
          _ = ((q : ℤ) ^ (2 * k) * (q : ℤ) ^ k - 1) * 1 := (mul_one _).symm
          _ ≤ ((q : ℤ) ^ (2 * k) * (q : ℤ) ^ k - 1) * ((q : ℤ) - 1) ^ 3 :=
              mul_le_mul_of_nonneg_left hq_sub1 h1pos
      have hstep3 : ((q : ℤ) ^ (2 * k) - 1) * ((q : ℤ) ^ 3 - 1) <
          (q : ℤ) ^ (2 * k) * (q : ℤ) ^ 3 - 1 := by
        have : (q : ℤ) ^ (2 * k) * (q : ℤ) ^ 3 - 1 - ((q : ℤ) ^ (2 * k) - 1) * ((q : ℤ) ^ 3 - 1) =
            (q : ℤ) ^ (2 * k) + ((q : ℤ) ^ 3 - 2) := by ring
        linarith
      linarith

private lemma trivMult_odd_fail (q k u : ℕ) (hq : q.Prime) (hk : 1 ≤ k) (hu : 3 ≤ u) :
    ¬ (0 ≤ trivMult (q ^ (2 * k + 1)) u ∧
        trivMult (q ^ (2 * k + 1)) u ≤ ((q ^ (2 * k + 1) : ℕ) : ℤ)) := by
  rw [trivMult_prime_pow q (2 * k + 1) u hq (by omega), if_pos ⟨k, rfl⟩]
  have hd2 : (2 * k + 1) / 2 = k := by omega
  rw [hd2]
  have hmul := sum_geom_phi_pow q k u hq
  have hden : (0 : ℤ) < (q : ℤ) ^ u - 1 := by
    have : 2 ^ 3 ≤ q ^ u := le_trans (Nat.pow_le_pow_left hq.two_le 3) (Nat.pow_le_pow_right hq.pos hu)
    have h1 : (1 : ℤ) < ((q ^ u : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 < q ^ u)
    rw [Nat.cast_pow] at h1; linarith
  have hq2z : (2 : ℤ) ≤ q := by exact_mod_cast hq.two_le
  by_cases hou : Odd u
  · intro ⟨hge0, _⟩
    rw [hou.neg_pow] at hge0
    have hq1_lt : ((q : ℤ) - 1) ^ u < (q : ℤ) ^ u - 1 := by
      have : ((q : ℤ) - 1) ^ u + 1 < ((q : ℤ) - 1 + 1) ^ u := by
        have hstep : ∀ m : ℕ, 2 ≤ m → ∀ x : ℤ, 1 ≤ x → x ^ m + 1 < (x + 1) ^ m := by
          intro m hm x hx
          induction m with
          | zero => omega
          | succ m ihm =>
            by_cases hm1 : m = 1
            · subst hm1; norm_num; linarith
            · have hih := ihm (by omega)
              have hx_p : 1 ≤ x ^ m := one_le_pow₀ hx
              have hx1_p : 1 ≤ (x + 1) ^ m := one_le_pow₀ (by linarith)
              calc x ^ (m + 1) + 1 = x * x ^ m + 1 := by ring
                _ < x * (x ^ m + 1) + 1 := by linarith
                _ ≤ (x + 1) * (x ^ m + 1) - 1 := by nlinarith
                _ < (x + 1) * (x + 1) ^ m := by nlinarith
                _ = (x + 1) ^ (m + 1) := by ring
        exact hstep u (by omega) ((q : ℤ) - 1) (by omega)
      have : ((q : ℤ) - 1 + 1) ^ u = (q : ℤ) ^ u := by ring
      linarith
    have hqku_gt1 : (1 : ℤ) < (q : ℤ) ^ (k * u) := by
      have : 2 ^ 3 ≤ q ^ (k * u) := le_trans (Nat.pow_le_pow_left hq.two_le 3)
        (Nat.pow_le_pow_right hq.pos (by nlinarith))
      have h1 : (1 : ℤ) < ((q ^ (k * u) : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 < q ^ (k * u))
      simpa using h1
    have hlt : ((q : ℤ) ^ (k * u) - 1) * ((q : ℤ) - 1) ^ u <
        ((q : ℤ) ^ (k * u) - 1) * ((q : ℤ) ^ u - 1) :=
      mul_lt_mul_of_pos_left hq1_lt (by linarith)
    push_cast at hge0
    have hpow_eq : ((q : ℤ) ^ k) ^ u = (q : ℤ) ^ (k * u) := (pow_mul _ _ _).symm
    rw [hpow_eq] at hge0
    have hsum_eq : (∑ j ∈ Finset.Icc 1 k, ((q ^ j - q ^ (j - 1) : ℕ) : ℤ) ^ u) * ((q : ℤ) ^ u - 1) =
        ((q : ℤ) ^ (k * u) - 1) * ((q : ℤ) - 1) ^ u := hmul
    have hge_mul := mul_nonneg (show 0 ≤ 1 + (∑ j ∈ Finset.Icc 1 k, ((q ^ j - q ^ (j - 1) : ℕ) : ℤ) ^ u) - (q : ℤ) ^ (k * u) by linarith) hden.le
    linarith
  · intro ⟨_, hle⟩
    have heu : Even u := Nat.not_odd_iff_even.mp hou
    rw [heu.neg_pow] at hle
    have hu4 : 4 ≤ u := by obtain ⟨t, rfl⟩ := heu; omega
    have hsum_nn : (0 : ℤ) ≤ ∑ j ∈ Finset.Icc 1 k, ((q ^ j - q ^ (j - 1) : ℕ) : ℤ) ^ u :=
      Finset.sum_nonneg fun j _ => by positivity
    have hpow_gt : (q : ℤ) ^ (2 * k + 1) < (q : ℤ) ^ (k * u) :=
      pow_lt_pow_right₀ (by linarith : (1 : ℤ) < q) (by nlinarith)
    push_cast at hle
    have : ((q : ℤ) ^ k) ^ u = (q : ℤ) ^ (k * u) := (pow_mul _ _ _).symm
    rw [this] at hle
    linarith

private lemma twice_odd_prime_pow_mult (q r u : ℕ) (hq : q.Prime) (hqo : Odd q) :
    (Even u → trivMult (2 * q ^ r) u = 2 * trivMult (q ^ r) u) ∧
    (Odd u → signMult (2 * q ^ r) u = 2 * trivMult (q ^ r) u) := by
  have hcop : Nat.Coprime 2 (q ^ r) := (Nat.coprime_two_left.mpr hqo).pow_right r
  have hqr_pos : 0 < q ^ r := pow_pos hq.pos r
  have hqr_odd : Odd (q ^ r) := hqo.pow
  have hc21 : vonSterneck 2 1 = -1 := by
    rw [show vonSterneck 2 1 = vonSterneck (2 ^ 1) 1 by norm_num, vonSterneck_prime_pow 2 1 1 Nat.prime_two (by norm_num)]; norm_num
  have hc22 : vonSterneck 2 2 = 1 := by
    rw [show vonSterneck 2 (4 / 2) = vonSterneck (2 ^ 1) 2 by norm_num, vonSterneck_prime_pow 2 1 2 Nat.prime_two (by norm_num)]; norm_num
  constructor
  · intro heu
    unfold trivMult
    rw [sum_divisors_coprime_mul hcop (by norm_num) hqr_pos
      (fun d₁ => (vonSterneck d₁ (2 / d₁)) ^ u)
      (fun d₂ => (vonSterneck d₂ (q ^ r / d₂)) ^ u)
      (fun d => (vonSterneck d (2 * q ^ r / d)) ^ u)
      (fun d₁ d₂ hd₁ hd₂ => by rw [vonSterneck_diag_coprime_mul hcop hd₁ hd₂, mul_pow])]
    have h2 : (∑ d₁ ∈ (2 : ℕ).divisors, (vonSterneck d₁ (2 / d₁)) ^ u) = 2 := by
      have : (2 : ℕ).divisors = {1, 2} := by decide
      rw [this]; simp [vonSterneck_one, hc21, heu.neg_one_pow]
    rw [h2]
  · intro hou
    unfold signMult trivMult
    rw [sum_divisors_coprime_mul hcop (by norm_num) hqr_pos
      (fun d₁ => (vonSterneck d₁ (2 / d₁)) ^ u * (-1 : ℤ) ^ (2 / d₁))
      (fun d₂ => (vonSterneck d₂ (q ^ r / d₂)) ^ u)
      (fun d => (vonSterneck d (2 * q ^ r / d)) ^ u * (-1 : ℤ) ^ (2 * q ^ r - 2 * q ^ r / d))
      (fun d₁ d₂ hd₁ hd₂ => by
        rw [vonSterneck_diag_coprime_mul hcop hd₁ hd₂, mul_pow]
        have hdiv : 2 * q ^ r / (d₁ * d₂) = (2 / d₁) * (q ^ r / d₂) := Nat.mul_div_mul_comm hd₁ hd₂
        have hev : Even (2 * q ^ r) := even_two.mul_right _
        have hpar : (-1 : ℤ) ^ (2 * q ^ r - (2 / d₁) * (q ^ r / d₂)) = (-1 : ℤ) ^ (2 / d₁) := by
          have hd_le : (2 / d₁) * (q ^ r / d₂) ≤ 2 * q ^ r := by
            rw [← hdiv]; exact Nat.div_le_self _ _
          have h1 : (-1 : ℤ) ^ (2 * q ^ r - (2 / d₁) * (q ^ r / d₂)) =
              (-1 : ℤ) ^ ((2 / d₁) * (q ^ r / d₂)) := by
            have h_ev_pow : (-1 : ℤ) ^ (2 * q ^ r) = 1 := hev.neg_one_pow
            have hmul : (-1 : ℤ) ^ (2 * q ^ r - (2 / d₁) * (q ^ r / d₂)) *
                (-1 : ℤ) ^ ((2 / d₁) * (q ^ r / d₂)) = 1 := by
              rw [← pow_add, Nat.sub_add_cancel hd_le, h_ev_pow]
            have hsq : (-1 : ℤ) ^ ((2 / d₁) * (q ^ r / d₂)) *
                (-1 : ℤ) ^ ((2 / d₁) * (q ^ r / d₂)) = 1 := by
              rw [← pow_add, ← two_mul]; exact (even_two_mul _).neg_one_pow
            have hne0 : (-1 : ℤ) ^ ((2 / d₁) * (q ^ r / d₂)) ≠ 0 := by
              rcases neg_one_pow_eq_or ℤ ((2 / d₁) * (q ^ r / d₂)) with h | h <;> (rw [h]; norm_num)
            exact mul_right_cancel₀ hne0 (hmul.trans hsq.symm)
          rw [h1]
          have hq_odd : Odd (q ^ r / d₂) := hqr_odd.of_dvd_nat (Nat.div_dvd_of_dvd hd₂)
          by_cases hd1e : Even (2 / d₁)
          · rw [hd1e.neg_one_pow, (hd1e.mul_right _).neg_one_pow]
          · have hd1o : Odd (2 / d₁) := Nat.not_even_iff_odd.mp hd1e
            rw [hd1o.neg_one_pow, (hd1o.mul hq_odd).neg_one_pow]
        rw [hdiv, hpar]; ring)]
    have h2 : (∑ d₁ ∈ (2 : ℕ).divisors, (vonSterneck d₁ (2 / d₁)) ^ u * (-1 : ℤ) ^ (2 / d₁)) = 2 := by
      have : (2 : ℕ).divisors = {1, 2} := by decide
      rw [this]; simp [vonSterneck_one, hc21, hou.neg_one_pow]
    rw [h2]

end OMA.P_arxiv_2305_12007_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_12007_c2.main := by
  open OMA.S_arxiv_2305_12007_c2 OMA.P_arxiv_2305_12007_c2 in
  refine ⟨parent_bound,
    fun d r hd => ⟨totient_div_gcd_dvd d r hd, ramanujanSum_eq_vonSterneck d r hd⟩,
    fun m n x y _ _ hcop => vonSterneck_factorisation m n x y hcop,
    vonSterneck_prime_pow,
    prop_ramsum0pm1,
    fun n _ hsf d hd => ram_sqfree n d hsf (Nat.dvd_of_mem_divisors hd),
    fun m hm hsf d hd => ram_4m m d hm hsf (Nat.dvd_of_mem_divisors hd),
    prop_orthogonality,
    prop_keyFact,
    prop_trM,
    prop_signed_trM,
    thm_FGK,
    cor_ramRowSum_nonneg,
    YCoeff_mul,
    ?_,
    YCoeff_odd_prime_pow,
    YCoeff_even_prime_pow,
    fun n k hn hk => ⟨by rw [YCoeff0_eq_ramRowSum n k hn]; exact (cor_ramRowSum_nonneg n k hn hk).1,
      (YCoeff1_nonneg_and_dvd n k hn hk).1, (YCoeff1_nonneg_and_dvd n k hn hk).2⟩,
    YCoeff_u_4m_nonneg,
    ?_,
    ?_,
    trivMult_odd_fail,
    trivMult_even_gt,
    ?_,
    ?_⟩
  · intro u x s z t hx hs hsf hcop hz ht
    rw [YCoeff_mul u x s z t hx hs hcop hz ht, YCoeff_sqfree u s t hs hsf ht]
  · -- YCoeff 1 2 1 = 0
    have hds : (2 : ℕ).divisors = {1, 2} := by decide
    unfold YCoeff; rw [hds]; simp [vonSterneck_one,
      show vonSterneck 2 1 = -1 by
        rw [show vonSterneck 2 1 = vonSterneck (2 ^ 1) 1 by norm_num, vonSterneck_prime_pow 2 1 1 Nat.prime_two (by norm_num)]; norm_num]
  · -- (7a) Example nonnegLinCombElls
    have hds8 : (8 : ℕ).divisors = {1, 2, 4, 8} := by decide
    have hds9 : (9 : ℕ).divisors = {1, 3, 9} := by decide
    have hphi : ∀ (p a : ℕ), p.Prime → 1 ≤ a → (p ^ a).totient = p ^ (a - 1) * (p - 1) :=
      fun p a hp ha => Nat.totient_prime_pow hp ha
    have hv : ∀ (p a n : ℕ), p.Prime → 1 ≤ a →
        vonSterneck (p ^ a) n =
          if p ^ a ∣ n then ((p ^ (a - 1) * (p - 1) : ℕ) : ℤ)
          else if p ^ (a - 1) ∣ n then -((p ^ (a - 1) : ℕ) : ℤ)
          else 0 := fun p a n hp ha => by
      rw [vonSterneck_prime_pow p a n hp ha, hphi p a hp ha]
    have hc2_1 : vonSterneck 2 1 = -1 := by rw [show vonSterneck 2 1 = vonSterneck (2^1) 1 by norm_num, hv 2 1 1 Nat.prime_two (by norm_num)]; norm_num
    have hc2_2 : vonSterneck 2 2 = 1 := by rw [show vonSterneck 2 2 = vonSterneck (2^1) 2 by norm_num, hv 2 1 2 Nat.prime_two (by norm_num)]; norm_num
    have hc2_4 : vonSterneck 2 4 = 1 := by rw [show vonSterneck 2 4 = vonSterneck (2^1) 4 by norm_num, hv 2 1 4 Nat.prime_two (by norm_num)]; norm_num
    have hc2_8 : vonSterneck 2 8 = 1 := by rw [show vonSterneck 2 8 = vonSterneck (2^1) 8 by norm_num, hv 2 1 8 Nat.prime_two (by norm_num)]; norm_num
    have hc4_1 : vonSterneck 4 1 = 0 := by rw [show vonSterneck 4 1 = vonSterneck (2^2) 1 by norm_num, hv 2 2 1 Nat.prime_two (by norm_num)]; norm_num
    have hc4_2 : vonSterneck 4 2 = -2 := by rw [show vonSterneck 4 2 = vonSterneck (2^2) 2 by norm_num, hv 2 2 2 Nat.prime_two (by norm_num)]; norm_num
    have hc4_4 : vonSterneck 4 4 = 2 := by rw [show vonSterneck 4 4 = vonSterneck (2^2) 4 by norm_num, hv 2 2 4 Nat.prime_two (by norm_num)]; norm_num
    have hc4_8 : vonSterneck 4 8 = 2 := by rw [show vonSterneck 4 8 = vonSterneck (2^2) 8 by norm_num, hv 2 2 8 Nat.prime_two (by norm_num)]; norm_num
    have hc8_1 : vonSterneck 8 1 = 0 := by rw [show vonSterneck 8 1 = vonSterneck (2^3) 1 by norm_num, hv 2 3 1 Nat.prime_two (by norm_num)]; norm_num
    have hc8_2 : vonSterneck 8 2 = 0 := by rw [show vonSterneck 8 2 = vonSterneck (2^3) 2 by norm_num, hv 2 3 2 Nat.prime_two (by norm_num)]; norm_num
    have hc8_4 : vonSterneck 8 4 = -4 := by rw [show vonSterneck 8 4 = vonSterneck (2^3) 4 by norm_num, hv 2 3 4 Nat.prime_two (by norm_num)]; norm_num
    have hc8_8 : vonSterneck 8 8 = 4 := by rw [show vonSterneck 8 8 = vonSterneck (2^3) 8 by norm_num, hv 2 3 8 Nat.prime_two (by norm_num)]; norm_num
    have hc3_1 : vonSterneck 3 1 = -1 := by rw [show vonSterneck 3 1 = vonSterneck (3^1) 1 by norm_num, hv 3 1 1 Nat.prime_three (by norm_num)]; norm_num
    have hc3_3 : vonSterneck 3 3 = 2 := by rw [show vonSterneck 3 3 = vonSterneck (3^1) 3 by norm_num, hv 3 1 3 Nat.prime_three (by norm_num)]; norm_num
    have hc3_9 : vonSterneck 3 9 = 2 := by rw [show vonSterneck 3 9 = vonSterneck (3^1) 9 by norm_num, hv 3 1 9 Nat.prime_three (by norm_num)]; norm_num
    have hc9_1 : vonSterneck 9 1 = 0 := by rw [show vonSterneck 9 1 = vonSterneck (3^2) 1 by norm_num, hv 3 2 1 Nat.prime_three (by norm_num)]; norm_num
    have hc9_3 : vonSterneck 9 3 = -3 := by rw [show vonSterneck 9 3 = vonSterneck (3^2) 3 by norm_num, hv 3 2 3 Nat.prime_three (by norm_num)]; norm_num
    have hc9_9 : vonSterneck 9 9 = 6 := by rw [show vonSterneck 9 9 = vonSterneck (3^2) 9 by norm_num, hv 3 2 9 Nat.prime_three (by norm_num)]; norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [YCoeff, hds8, hds9, vonSterneck_one, hc2_1, hc2_2, hc2_4, hc2_8,
        hc4_1, hc4_2, hc4_4, hc4_8, hc8_1, hc8_2, hc8_4, hc8_8,
        hc3_1, hc3_3, hc3_9, hc9_1, hc9_3, hc9_9]
  · -- (7b)(3) twice odd prime power
    intro q r u hq hqo hr hu hne18
    have ⟨he, ho⟩ := twice_odd_prime_pow_mult q r u hq hqo
    have hfail : ¬ (0 ≤ trivMult (q ^ r) u ∧ trivMult (q ^ r) u ≤ ((q ^ r : ℕ) : ℤ)) := by
      by_cases hre : Even r
      · obtain ⟨k, hk⟩ := hre
        have hk1 : 1 ≤ k := by omega
        have hr2k : r = 2 * k := by omega
        subst hr2k
        have hne4 : q ^ (2 * k) ≠ 4 := by
          intro h; have h2q : q ∣ 4 := h ▸ dvd_pow_self q (by omega)
          have := hq.dvd_of_dvd_pow (by simpa using h2q : q ∣ 2 ^ 2)
          have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this
          subst this; exact (Nat.not_even_iff_odd.mpr hqo) even_two
        have h3 : u = 3 → q ^ (2 * k) ≠ 9 ∧ q ^ (2 * k) ≠ 16 := by
          intro hu3
          refine ⟨fun h9 => hne18 hu3 (by rw [h9]), fun h16 => ?_⟩
          have : q ∣ 2 ^ 4 := by simpa using (h16 ▸ dvd_pow_self q (by omega) : q ∣ 16)
          have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow this)
          subst this; exact (Nat.not_even_iff_odd.mpr hqo) even_two
        have hgt := trivMult_even_gt q k u hq hk1 hu hne4 h3
        omega
      · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hre
        have hk1 : 1 ≤ k := by omega
        have hr2k1 : r = 2 * k + 1 := by omega
        subst hr2k1
        exact trivMult_odd_fail q k u hq hk1 hu
    constructor
    · intro heu; rw [he heu]
      have : 0 ≤ trivMult (q ^ r) u := by
        rw [trivMult_prime_pow q r u hq (by omega)]
        have hsum : (0 : ℤ) ≤ ∑ j ∈ Finset.Icc 1 (r / 2), ((q ^ j - q ^ (j - 1) : ℕ) : ℤ) ^ u :=
          Finset.sum_nonneg fun j _ => by positivity
        split_ifs
        · rw [heu.neg_pow]; positivity
        · positivity
      have hgt : ((q ^ r : ℕ) : ℤ) < trivMult (q ^ r) u := by
        by_contra hle; exact hfail ⟨this, by linarith⟩
      have : ((2 * q ^ r : ℕ) : ℤ) = 2 * ((q ^ r : ℕ) : ℤ) := by push_cast; ring
      linarith
    · intro hou; rw [ho hou]
      intro ⟨h0, hle⟩
      have : ((2 * q ^ r : ℕ) : ℤ) = 2 * ((q ^ r : ℕ) : ℤ) := by push_cast; ring
      exact hfail ⟨by linarith, by linarith⟩
  · -- (7c) Exception values: n = 4, 9, 16, 18
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u
      have h1 := YCoeff_u_4m_nonneg u 4 1 (by norm_num) (by norm_num)
        (Or.inr ⟨1, by decide, by exact squarefree_one, by norm_num⟩)
      have h2 := YCoeff_u_4m_nonneg u 4 2 (by norm_num) (by norm_num)
        (Or.inr ⟨1, by decide, by exact squarefree_one, by norm_num⟩)
      have h4 := YCoeff_u_4m_nonneg u 4 4 (by norm_num) (by norm_num)
        (Or.inr ⟨1, by decide, by exact squarefree_one, by norm_num⟩)
      refine ⟨h1, h2, h4, fun hu => ?_⟩
      unfold trivMult
      have hds4 : (4 : ℕ).divisors = {1, 2, 4} := by decide
      have hc2_2 : vonSterneck 2 2 = 1 := by
        rw [show vonSterneck 2 2 = vonSterneck (2 ^ 1) 2 by norm_num, vonSterneck_prime_pow 2 1 2 Nat.prime_two (by norm_num)]; norm_num
      have hc4_1 : vonSterneck 4 1 = 0 := by
        rw [show vonSterneck 4 1 = vonSterneck (2 ^ 2) 1 by norm_num, vonSterneck_prime_pow 2 2 1 Nat.prime_two (by norm_num)]; norm_num
      rw [hds4]; simp [vonSterneck_one, hc2_2, hc4_1, zero_pow (by omega : u ≠ 0)]
    · rw [show (9 : ℕ) = 3 ^ 2 by norm_num, trivMult_prime_pow 3 2 3 Nat.prime_three (by norm_num)]
      norm_num
    · rw [show (16 : ℕ) = 2 ^ 4 by norm_num, trivMult_prime_pow 2 4 3 Nat.prime_two (by norm_num)]
      norm_num [Finset.sum_Icc_succ_top]
    · have := (twice_odd_prime_pow_mult 3 2 3 Nat.prime_three (by decide)).2 (by decide)
      rw [show 2 * 3 ^ 2 = 18 by norm_num] at this
      rw [this, trivMult_prime_pow 3 2 3 Nat.prime_three (by norm_num)]; norm_num
