import OMAStatements.S_mo_70548_c2

namespace OMA.P_mo_70548_c2

open OMA.S_mo_70548_c2

/-! ### Part 1: Product factorizations and pairwise coprimality of Fermat numbers -/

private lemma two_pow_sub_one_eq_prod (n : ℕ) :
    2 ^ (2 ^ n) - 1 = ∏ k ∈ Finset.range n, fermat k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    unfold fermat
    have h1 : 1 ≤ 2 ^ (2 ^ n) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ (2 ^ (n + 1)) := Nat.one_le_pow _ _ (by decide)
    have hpow : 2 ^ (2 ^ (n + 1)) = (2 ^ (2 ^ n)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    zify [h1, show 1 ≤ (2 ^ (2 ^ n)) ^ 2 by nlinarith]
    ring

private lemma three_pow_sub_one_eq_prod (n : ℕ) :
    3 ^ (2 ^ n) - 1 = 2 * ∏ k ∈ Finset.range n, (3 ^ (2 ^ k) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih]
    have h1 : 1 ≤ 3 ^ (2 ^ n) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 3 ^ (2 ^ (n + 1)) := Nat.one_le_pow _ _ (by decide)
    have hpow : 3 ^ (2 ^ (n + 1)) = (3 ^ (2 ^ n)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    zify [h1, show 1 ≤ (3 ^ (2 ^ n)) ^ 2 by nlinarith]
    ring

private lemma fermat_odd (k : ℕ) : Odd (fermat k) := by
  unfold fermat
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
  have h2 : 2 ∣ 2 ^ (2 ^ k) := dvd_pow_self 2 (by omega)
  rcases h2 with ⟨m, hm⟩
  exact ⟨m, by omega⟩

private lemma fermat_coprime_of_lt {i j : ℕ} (hij : i < j) :
    Nat.Coprime (fermat i) (fermat j) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd (fermat i) (fermat j)
  have hd_i : d ∣ fermat i := Nat.gcd_dvd_left _ _
  have hd_j : d ∣ fermat j := Nat.gcd_dvd_right _ _
  have hd_prod : fermat i ∣ 2 ^ (2 ^ j) - 1 := by
    rw [two_pow_sub_one_eq_prod]
    exact Finset.dvd_prod_of_mem fermat (Finset.mem_range.mpr hij)
  have hd_sub : d ∣ 2 ^ (2 ^ j) - 1 := dvd_trans hd_i hd_prod
  have h1 : 1 ≤ 2 ^ (2 ^ j) := Nat.one_le_pow _ _ (by decide)
  have hfj : fermat j = (2 ^ (2 ^ j) - 1) + 2 := by unfold fermat; omega
  have hd_two : d ∣ 2 := by
    rw [hfj] at hd_j
    exact (Nat.dvd_add_right hd_sub).mp hd_j
  have hodd : ¬ (2 ∣ fermat i) := by
    rcases fermat_odd i with ⟨m, hm⟩
    omega
  rcases (Nat.dvd_prime Nat.prime_two).mp hd_two with h1 | h2
  · exact h1
  · exfalso; exact hodd (h2 ▸ hd_i)

private lemma fermat_coprime (i j : ℕ) (hne : i ≠ j) :
    Nat.Coprime (fermat i) (fermat j) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact fermat_coprime_of_lt h
  · exact (fermat_coprime_of_lt h).symm

/-! ### Part 2: Exact product decomposition, divisibility chain, and small prime obstructions -/

private lemma a_eq_prod_gcd (n : ℕ) :
    a n = ∏ k ∈ Finset.range n, Nat.gcd (fermat k) (3 ^ (2 ^ n) - 1) := by
  unfold a
  rw [two_pow_sub_one_eq_prod]
  set M := 3 ^ (2 ^ n) - 1
  have hgen : ∀ m : ℕ,
      Nat.gcd (∏ k ∈ Finset.range m, fermat k) M =
        ∏ k ∈ Finset.range m, Nat.gcd (fermat k) M := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ← ih]
      have hcop : Nat.Coprime (∏ k ∈ Finset.range m, fermat k) (fermat m) := by
        refine Nat.Coprime.prod_left fun k hk => ?_
        exact fermat_coprime k m (ne_of_lt (Finset.mem_range.mp hk))
      rw [Nat.gcd_comm, hcop.gcd_mul M, Nat.gcd_comm M, Nat.gcd_comm M]
  exact hgen n

private lemma a_dvd_succ (n : ℕ) : a n ∣ a (n + 1) := by
  unfold a
  apply Nat.dvd_gcd
  · refine dvd_trans (Nat.gcd_dvd_left _ _) ?_
    rw [two_pow_sub_one_eq_prod n, two_pow_sub_one_eq_prod (n + 1), Finset.prod_range_succ]
    exact dvd_mul_right _ _
  · refine dvd_trans (Nat.gcd_dvd_right _ _) ?_
    rw [three_pow_sub_one_eq_prod n, three_pow_sub_one_eq_prod (n + 1), Finset.prod_range_succ,
      ← mul_assoc]
    exact dvd_mul_right _ _

private lemma a_dvd_of_le {m n : ℕ} (h : m ≤ n) : a m ∣ a n := by
  induction h with
  | refl => exact dvd_refl _
  | @step k _ ih => exact dvd_trans ih (a_dvd_succ k)

private lemma not_two_three_dvd (n : ℕ) : ¬ (2 ∣ a n) ∧ ¬ (3 ∣ a n) := by
  constructor
  · intro h2
    have hd : 2 ∣ 2 ^ (2 ^ n) - 1 := dvd_trans h2 (Nat.gcd_dvd_left _ _)
    have hpow : 2 ∣ 2 ^ (2 ^ n) := dvd_pow_self 2 (by positivity)
    have hge : 1 ≤ 2 ^ (2 ^ n) := Nat.one_le_pow _ _ (by decide)
    omega
  · intro h3
    have hd : 3 ∣ 3 ^ (2 ^ n) - 1 := dvd_trans h3 (Nat.gcd_dvd_right _ _)
    have hpow : 3 ∣ 3 ^ (2 ^ n) := dvd_pow_self 3 (by positivity)
    have hge : 1 ≤ 3 ^ (2 ^ n) := Nat.one_le_pow _ _ (by decide)
    omega

/-! ### Part 3: Prime factor structure and Euler–Lucas theorem -/

private lemma orderOf_eq_two_pow_of_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (b : ZMod p) (m : ℕ) (hneg : b ^ (2 ^ m) = -1) :
    orderOf b = 2 ^ (m + 1) := by
  have h1 : b ^ (2 ^ (m + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg]; ring
  have hdvd : orderOf b ∣ 2 ^ (m + 1) := orderOf_dvd_of_pow_eq_one h1
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨r, hrle, hreq⟩
  by_cases hrm : r ≤ m
  · exfalso
    have hpow1 : b ^ (2 ^ m) = 1 := by
      have hdiv : 2 ^ r ∣ 2 ^ m := Nat.pow_dvd_pow 2 hrm
      rcases hdiv with ⟨q, hq⟩
      rw [hq, pow_mul, ← hreq, pow_orderOf_eq_one, one_pow]
    rw [hpow1] at hneg
    have h2z : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination hneg
    rw [ZMod.natCast_eq_zero_iff] at h2z
    have hle := Nat.le_of_dvd (by decide) h2z
    have hgt := (Fact.out : p.Prime).two_le
    omega
  · have : r = m + 1 := by omega
    rw [hreq, this]

private lemma prime_dvd_a_structure (n p : ℕ) (hp : p.Prime) (hdvd : p ∣ a n) :
    (∃ k < n, p ∣ fermat k ∧ 2 ^ (k + 1) ∣ p - 1) ∧
    (∃ j < n, p ∣ 3 ^ (2 ^ j) + 1) := by
  have hp2 : p ≠ 2 := by
    rintro rfl; exact (not_two_three_dvd n).1 hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  constructor
  · have h2 : p ∣ ∏ k ∈ Finset.range n, fermat k := by
      rw [← two_pow_sub_one_eq_prod]; exact dvd_trans hdvd (Nat.gcd_dvd_left _ _)
    rcases (hp.prime.dvd_finsetProd_iff fermat).mp h2 with ⟨k, hk, hpk⟩
    rw [Finset.mem_range] at hk
    refine ⟨k, hk, hpk, ?_⟩
    have hneg : (2 : ZMod p) ^ (2 ^ k) = -1 := by
      have hz : ((2 ^ (2 ^ k) + 1 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hpk
      push_cast at hz
      linear_combination hz
    have hord := orderOf_eq_two_pow_of_neg_one hp2 (2 : ZMod p) k hneg
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      change ((2 : ℕ) : ZMod p) = 0 at h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have hle := Nat.le_of_dvd (by decide) h0
      have hgt := hp.two_le
      omega
    have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hflt
  · have h3 : p ∣ 2 * ∏ j ∈ Finset.range n, (3 ^ (2 ^ j) + 1) := by
      rw [← three_pow_sub_one_eq_prod]; exact dvd_trans hdvd (Nat.gcd_dvd_right _ _)
    have hprod : p ∣ ∏ j ∈ Finset.range n, (3 ^ (2 ^ j) + 1) := by
      rcases hp.dvd_mul.mp h3 with h | h
      · exfalso
        have := Nat.le_of_dvd (by decide) h
        have := hp.two_le
        omega
      · exact h
    rcases (hp.prime.dvd_finsetProd_iff _).mp hprod with ⟨j, hj, hpj⟩
    exact ⟨j, Finset.mem_range.mp hj, hpj⟩

/-! ### Part 4: Exact Fermat-prime threshold theorem (Pépin / Quadratic Reciprocity) -/

private lemma fermat_mod_three {k : ℕ} (hk : 1 ≤ k) : fermat k % 3 = 2 := by
  unfold fermat
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hmod : 2 ^ (2 ^ k) % 3 = 1 := by
    rw [h2k, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    clear h2k hk
    induction (2 ^ (k - 1)) with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.mul_mod, ih]
  omega

private lemma fermat_prime_order_three {k : ℕ} (hk : 1 ≤ k) (hp : (fermat k).Prime) :
    letI : Fact (fermat k).Prime := ⟨hp⟩
    orderOf (3 : ZMod (fermat k)) = 2 ^ (2 ^ k) := by
  haveI : Fact (fermat k).Prime := ⟨hp⟩
  set p := fermat k
  have hp_ge5 : 5 ≤ p := by
    change 5 ≤ 2 ^ (2 ^ k) + 1
    have h2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    have h4 : 4 ≤ 2 ^ (2 ^ k) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by decide) h2
    omega
  have hp2 : p ≠ 2 := by omega
  have hneg : (3 : ZMod p) ^ (2 ^ (2 ^ k - 1)) = -1 := by
    by_cases hk1 : k = 1
    · subst hk1
      have h5 : (3 : ZMod 5) ^ 2 = -1 := by decide
      exact h5
    · have hk2 : 2 ≤ k := by omega
      have h4_le : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
      have h4_dvd : 4 ∣ 2 ^ (2 ^ k) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide]
        exact Nat.pow_dvd_pow 2 (by omega)
      have hp_mod4 : p % 4 = 1 := by
        change (2 ^ (2 ^ k) + 1) % 4 = 1
        rcases h4_dvd with ⟨q, hq⟩
        rw [hq]; omega
      have hp_mod3 : p % 3 = 2 := fermat_mod_three hk
      have hleg3 : legendreSym 3 p = -1 := by
        have hp_cast : ((p : ℤ) : ZMod 3) = (2 : ZMod 3) := by
          rw [Int.cast_natCast, ← ZMod.natCast_mod, hp_mod3]
          rfl
        have h3eq : legendreSym 3 (p : ℤ) = legendreSym 3 2 := by
          unfold legendreSym
          rw [hp_cast]
          rfl
        rw [h3eq]
        decide
      have hleg : legendreSym p 3 = -1 := by
        have hqr := legendreSym.quadratic_reciprocity hp2 (by decide : (3 : ℕ) ≠ 2) (by omega : p ≠ 3)
        have heven : Even (p / 2 * (3 / 2)) := by
          rw [Nat.even_iff]; omega
        rw [heven.neg_one_pow, hleg3] at hqr
        push_cast at hqr
        linarith
      have heuler := legendreSym.eq_pow p (3 : ℤ)
      rw [hleg] at heuler
      have hhalf : p / 2 = 2 ^ (2 ^ k - 1) := by
        change (2 ^ (2 ^ k) + 1) / 2 = 2 ^ (2 ^ k - 1)
        have h2k : 2 ^ (2 ^ k) = 2 * 2 ^ (2 ^ k - 1) := by
          conv_lhs => rw [show 2 ^ k = (2 ^ k - 1) + 1 by omega, pow_succ']
        omega
      rw [hhalf] at heuler
      simpa using heuler.symm
  have hord := orderOf_eq_two_pow_of_neg_one hp2 (3 : ZMod p) (2 ^ k - 1) hneg
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
  rwa [show 2 ^ k - 1 + 1 = 2 ^ k by omega] at hord

private lemma fermat_prime_dvd_a_iff (k : ℕ) (hk : 1 ≤ k) (hp : (fermat k).Prime) (n : ℕ) :
    fermat k ∣ a n ↔ 2 ^ k ≤ n := by
  haveI : Fact (fermat k).Prime := ⟨hp⟩
  have hord : orderOf (3 : ZMod (fermat k)) = 2 ^ (2 ^ k) := fermat_prime_order_three hk hp
  have h3_iff : fermat k ∣ 3 ^ (2 ^ n) - 1 ↔ 2 ^ k ≤ n := by
    have hge : 1 ≤ 3 ^ (2 ^ n) := Nat.one_le_pow _ _ (by decide)
    have hz : fermat k ∣ 3 ^ (2 ^ n) - 1 ↔ (3 : ZMod (fermat k)) ^ (2 ^ n) = 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      constructor
      · intro h0
        have hcast : ((3 ^ (2 ^ n) - 1 : ℕ) : ZMod (fermat k)) =
            (3 : ZMod (fermat k)) ^ (2 ^ n) - 1 := by
          rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        rw [hcast] at h0
        exact sub_eq_zero.mp h0
      · intro h1
        rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h1, sub_self]
    rw [hz, ← orderOf_dvd_iff_pow_eq_one, hord]
    exact Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)
  constructor
  · intro hdvd
    exact h3_iff.mp (dvd_trans hdvd (Nat.gcd_dvd_right _ _))
  · intro hle
    unfold a
    apply Nat.dvd_gcd
    · rw [two_pow_sub_one_eq_prod]
      exact Finset.dvd_prod_of_mem fermat (Finset.mem_range.mpr (lt_of_lt_of_le Nat.lt_two_pow_self hle))
    · exact h3_iff.mpr hle

/-! ### Part 5: Universal divisibility for `n ≥ 20` and initial values -/

private def sqMod (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % m
  | k + 1, x => sqMod m k ((x * x) % m)

private lemma sqMod_eq (m : ℕ) : ∀ (k x : ℕ), sqMod m k x = x ^ (2 ^ k) % m
  | 0, x => by simp [sqMod]
  | k + 1, x => by
    rw [sqMod, sqMod_eq m k ((x * x) % m)]
    rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← sq, ← pow_mul, ← pow_succ']

private lemma dvd_pow_sub_one_of_sqMod {m k b : ℕ} (h : sqMod m k b = 1) (hb : 1 ≤ b) :
    m ∣ b ^ (2 ^ k) - 1 := by
  have hmod : b ^ (2 ^ k) % m = 1 := by rw [← sqMod_eq, h]
  have hge : 1 ≤ b ^ (2 ^ k) := Nat.one_le_pow _ _ hb
  have hdiv := Nat.div_add_mod (b ^ (2 ^ k)) m
  rw [hmod] at hdiv
  refine ⟨b ^ (2 ^ k) / m, ?_⟩
  omega

private lemma dvd_a_of_ge_20 (n : ℕ) (hn : 20 ≤ n) :
    5 * 17 * 257 * 65537 * 13631489 ∣ a n := by
  suffices h20 : 5 * 17 * 257 * 65537 * 13631489 ∣ a 20 from
    dvd_trans h20 (a_dvd_of_le hn)
  have h5 : 5 ∣ a 20 := (fermat_prime_dvd_a_iff 1 (by decide) (by norm_num [fermat]) 20).mpr (by decide)
  have h17 : 17 ∣ a 20 := (fermat_prime_dvd_a_iff 2 (by decide) (by norm_num [fermat]) 20).mpr (by decide)
  have h257 : 257 ∣ a 20 := (fermat_prime_dvd_a_iff 3 (by decide) (by norm_num [fermat]) 20).mpr (by decide)
  have h65537 : 65537 ∣ a 20 := (fermat_prime_dvd_a_iff 4 (by decide) (by norm_num [fermat]) 20).mpr (by decide)
  have hbig : 13631489 ∣ a 20 := by
    unfold a
    apply Nat.dvd_gcd
    · exact dvd_pow_sub_one_of_sqMod (by decide : sqMod 13631489 20 2 = 1) (by decide)
    · exact dvd_pow_sub_one_of_sqMod (by decide : sqMod 13631489 20 3 = 1) (by decide)
  have h1 : 5 * 17 ∣ a 20 := (by decide : Nat.Coprime 5 17).mul_dvd_of_dvd_of_dvd h5 h17
  have h2 : 5 * 17 * 257 ∣ a 20 := (by decide : Nat.Coprime (5 * 17) 257).mul_dvd_of_dvd_of_dvd h1 h257
  have h3 : 5 * 17 * 257 * 65537 ∣ a 20 :=
    (by decide : Nat.Coprime (5 * 17 * 257) 65537).mul_dvd_of_dvd_of_dvd h2 h65537
  exact (by decide : Nat.Coprime (5 * 17 * 257 * 65537) 13631489).mul_dvd_of_dvd_of_dvd h3 hbig

private lemma small_a : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 5 ∧ a 3 = 5 ∧ a 4 = 85 := by
  norm_num [a]

end OMA.P_mo_70548_c2

open OMA.S_mo_70548_c2 OMA.P_mo_70548_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_70548_c2.main :=
  ⟨two_pow_sub_one_eq_prod, three_pow_sub_one_eq_prod, fermat_coprime,
   a_eq_prod_gcd, a_dvd_succ, not_two_three_dvd,
   prime_dvd_a_structure, fermat_prime_dvd_a_iff, dvd_a_of_ge_20, small_a⟩
