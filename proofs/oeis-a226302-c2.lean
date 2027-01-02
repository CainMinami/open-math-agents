import OMAStatements.S_oeis_a226302_c2

namespace OMA.S_oeis_a226302_c2

open Polynomial PowerSeries Finset

private lemma S_zero : S 0 = 1 := by simp [S]

private lemma S_succ (m : ℕ) : S (m + 1) = S m * (1 + Polynomial.X ^ (m + 1)) := by
  simp only [S]
  rw [Finset.prod_Ioc_succ_top (by omega)]

private noncomputable def vh (n : ℕ) : Polynomial ℤ :=
  2 * (∑ i ∈ Finset.Icc 1 ((n - 1) / 2),
    S (n - i - 2) * S (i - 1) * Polynomial.X ^ (n - i - 1)) +
  S ((n - 2) / 2) ^ 2

private lemma vh_eq_VH (n : ℕ) : vh n = VH n := by
  simp only [vh, VH]
  congr 1; congr 1
  refine Finset.sum_bij (fun i _ => i - 1)
    (fun i hi => by simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_range]; omega)
    (fun a ha b hb h => by simp only [Finset.mem_Icc] at ha hb; omega)
    (fun j hj => ⟨j + 1, by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega, by omega⟩)
    (fun i hi => by
      simp only [Finset.mem_Icc] at hi
      rw [show n - 3 - (i - 1) = n - i - 2 by omega, show n - 2 - (i - 1) = n - i - 1 by omega])

private lemma D_eq_Icc (n : ℕ) : D n = ∏ j ∈ Finset.Icc 1 n, S ((n - 2) / 2 ^ j) := by
  simp only [D]
  refine Finset.prod_bij (fun j _ => j + 1)
    (fun j hj => by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega)
    (fun a _ b _ h => by omega)
    (fun j hj => ⟨j - 1, by simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega, by simp only [Finset.mem_Icc] at hj; omega⟩)
    (fun _ _ => rfl)

private lemma S_monic (m : ℕ) : (S m).Monic := by
  induction m with
  | zero => rw [S_zero]; exact Polynomial.monic_one
  | succ m ih =>
    rw [S_succ]
    refine ih.mul ?_
    rw [add_comm]
    exact Polynomial.monic_X_pow_add_C 1 (by omega)

private lemma D_monic (n : ℕ) : (D n).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ => S_monic _

/-! ### Cyclotomic factorization of `S m` and `D n` (Theorem 3) -/

private lemma one_add_X_pow_eq_prod_cyclotomic (k : ℕ) (hk : 0 < k) :
    (1 + Polynomial.X ^ k : Polynomial ℤ) =
      ∏ j ∈ k.divisors.filter (fun j => Odd (k / j)), Polynomial.cyclotomic (2 * j) ℤ := by
  have h1 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hk ℤ
  have h2 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < 2 * k) ℤ
  have hdiv : (2 * k).divisors =
      k.divisors ∪ (k.divisors.filter (fun j => Odd (k / j))).image (2 * ·) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨hd, _⟩
      by_cases hdk : d ∣ k
      · exact Or.inl ⟨hdk, by omega⟩
      · right
        have hd_even : 2 ∣ d := by
          by_contra hodd
          have hcop : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm
          exact hdk (hcop.dvd_of_dvd_mul_left hd)
        obtain ⟨j, rfl⟩ := hd_even
        have hjk : j ∣ k := by
          obtain ⟨q, hq⟩ := hd
          exact ⟨q, by linarith⟩
        have hodd : Odd (k / j) := by
          rw [Nat.odd_iff]
          by_contra hev
          have h2q : 2 ∣ k / j := Nat.dvd_of_mod_eq_zero (by omega)
          obtain ⟨q, hq⟩ := h2q
          have hj0 : 0 < j := Nat.pos_of_dvd_of_pos hjk hk
          have hk_eq : k = 2 * j * q := by
            have := Nat.div_mul_cancel hjk
            rw [hq] at this; linarith
          exact hdk ⟨q, hk_eq⟩
        exact ⟨j, ⟨⟨hjk, by omega⟩, hodd⟩, rfl⟩
    · rintro (⟨hdk, _⟩ | ⟨j, ⟨⟨hjk, _⟩, _⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_right hdk 2, by omega⟩
      · exact ⟨mul_dvd_mul_left 2 hjk, by omega⟩
  have hdisj : Disjoint k.divisors ((k.divisors.filter (fun j => Odd (k / j))).image (2 * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd2
    have hjk := (Nat.mem_divisors.mp (Finset.mem_filter.mp hj).1).1
    have hodd := (Finset.mem_filter.mp hj).2
    have h2jk := (Nat.mem_divisors.mp hd1).1
    obtain ⟨q, hq⟩ := h2jk
    have hj0 : 0 < j := Nat.pos_of_dvd_of_pos hjk hk
    have hdiv_eq : k / j = 2 * q := by
      rw [hq, show 2 * j * q = j * (2 * q) by ring, Nat.mul_div_cancel_left _ hj0]
    rw [hdiv_eq] at hodd
    exact Nat.not_odd_iff_even.mpr ⟨q, by ring⟩ hodd
  rw [hdiv, Finset.prod_union hdisj, Finset.prod_image (fun a _ b _ h => by omega)] at h2
  rw [h1] at h2
  have hmul : (Polynomial.X ^ k - 1 : Polynomial ℤ) * (1 + Polynomial.X ^ k) =
      Polynomial.X ^ (2 * k) - 1 := by
    rw [show (2 * k : ℕ) = k + k by omega, pow_add]; ring
  rw [← hmul] at h2
  have hne : (Polynomial.X ^ k - 1 : Polynomial ℤ) ≠ 0 := by
    exact (Polynomial.monic_X_pow_sub_C (1 : ℤ) (by omega : k ≠ 0)).ne_zero
  exact mul_left_cancel₀ hne h2.symm

private lemma card_odd_multiples (m j : ℕ) (hj : 0 < j) :
    ((Finset.Icc 1 m).filter (fun k => j ∣ k ∧ Odd (k / j))).card = (m + j) / (2 * j) := by
  let t := (Finset.range ((m + j) / (2 * j))).image (fun r => (2 * r + 1) * j)
  have heq : (Finset.Icc 1 m).filter (fun k => j ∣ k ∧ Odd (k / j)) = t := by
    ext k
    simp only [t, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hk1, hkm⟩, hjk, r, hr⟩
      refine ⟨r, ?_, ?_⟩
      · have hkeq : k = (2 * r + 1) * j := by
          have := Nat.div_mul_cancel hjk; rw [hr] at this; linarith
        have : (2 * r + 1) * j ≤ m := hkeq ▸ hkm
        have hle : r + 1 ≤ (m + j) / (2 * j) := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * j)).mpr (by nlinarith); omega
      · have := Nat.div_mul_cancel hjk; rw [hr] at this; linarith
    · rintro ⟨r, hr, rfl⟩
      have hmul : (r + 1) * (2 * j) ≤ m + j := (Nat.lt_div_iff_mul_lt (by omega : 0 < 2 * j)).mp hr |>
        fun h => by
          have hq := Nat.div_mul_le_self (m + j) (2 * j)
          nlinarith
      refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨2 * r + 1, by ring⟩, ?_⟩
      rw [Nat.mul_div_cancel _ hj]
      exact ⟨r, rfl⟩
  rw [heq, Finset.card_image_of_injective _ (fun a b h => by nlinarith), Finset.card_range]

private lemma S_eq_prod_cyclotomic_le (m N : ℕ) (hmN : m ≤ N) :
    S m = ∏ j ∈ Finset.Icc 1 N, (Polynomial.cyclotomic (2 * j) ℤ) ^ ((m + j) / (2 * j)) := by
  have h1 : S m = ∏ k ∈ Finset.Icc 1 m,
      ∏ j ∈ Finset.Icc 1 N,
        if j ∣ k ∧ Odd (k / j) then Polynomial.cyclotomic (2 * j) ℤ else 1 := by
    simp only [S]
    have hIoc : Finset.Ioc 0 m = Finset.Icc 1 m := by ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [hIoc]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    rw [one_add_X_pow_eq_prod_cyclotomic k (by omega), ← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hjk, _⟩, hodd⟩
      have hj1 : 1 ≤ j := Nat.pos_of_dvd_of_pos hjk (by omega)
      have hjk' : j ≤ k := Nat.le_of_dvd (by omega) hjk
      exact ⟨⟨hj1, by omega⟩, hjk, hodd⟩
    · rintro ⟨_, hjk, hodd⟩
      exact ⟨⟨hjk, by omega⟩, hodd⟩
  rw [h1, Finset.prod_comm]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [← Finset.prod_filter, Finset.prod_const, card_odd_multiples m j (by omega)]

private lemma sum_floor_halving (m j N : ℕ) (hj : 0 < j) (hN : m < 2 ^ N) :
    ∑ i ∈ Finset.Icc 1 N, (m / 2 ^ i + j) / (2 * j) = m / (2 * j) := by
  have hterm : ∀ i : ℕ, (m / 2 ^ i + j) / (2 * j) =
      m / (2 ^ i * j) - m / (2 ^ (i + 1) * j) := fun i => by
    have hq1 : (m / 2 ^ i + j) / (2 * j) = (m / (2 ^ i * j) + 1) / 2 := by
      have ha : (m / 2 ^ i + j) / j = m / (2 ^ i * j) + 1 := by
        rw [Nat.add_div_right _ hj, Nat.div_div_eq_div_mul]
      rw [show 2 * j = j * 2 by ring, ← Nat.div_div_eq_div_mul, ha]
    have hq2 : m / (2 ^ (i + 1) * j) = m / (2 ^ i * j) / 2 := by
      rw [show 2 ^ (i + 1) * j = 2 ^ i * j * 2 by ring, Nat.div_div_eq_div_mul]
    rw [hq1, hq2]
    set q := m / (2 ^ i * j)
    rcases Nat.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩ <;> (rw [ht]; omega)
  have hsub : ∑ i ∈ Finset.Icc 1 N, (m / 2 ^ i + j) / (2 * j) =
      ∑ k ∈ Finset.range N, (m / (2 ^ (k + 1) * j) - m / (2 ^ (k + 2) * j)) := by
    refine Finset.sum_bij (fun i _ => i - 1)
      (fun i hi => by simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_range]; omega)
      (fun a ha b hb h => by simp only [Finset.mem_Icc] at ha hb; omega)
      (fun k hk => ⟨k + 1, by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega, by omega⟩)
      (fun i hi => by
        simp only [Finset.mem_Icc] at hi
        rw [hterm i, show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega])
  rw [hsub]
  have htel : ∀ r : ℕ, ∑ k ∈ Finset.range r, (m / (2 ^ (k + 1) * j) - m / (2 ^ (k + 2) * j)) =
      m / (2 * j) - m / (2 ^ (r + 1) * j) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : m / (2 ^ (r + 2) * j) ≤ m / (2 ^ (r + 1) * j) :=
        Nat.div_le_div_left (Nat.mul_le_mul_right j (Nat.pow_le_pow_right (by omega) (by omega))) (by positivity)
      have h2 : m / (2 ^ (r + 1) * j) ≤ m / (2 * j) :=
        Nat.div_le_div_left (by
          have hp : 2 ≤ 2 ^ (r + 1) := by
            calc 2 = 2 ^ 1 := by ring
              _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          nlinarith) (by positivity)
      show m / (2 * j) - m / (2 ^ (r + 1) * j) +
          (m / (2 ^ (r + 1) * j) - m / (2 ^ (r + 2) * j)) =
          m / (2 * j) - m / (2 ^ (r + 2) * j)
      omega
  rw [htel N]
  have hzero : m / (2 ^ (N + 1) * j) = 0 :=
    Nat.div_eq_of_lt (by
      have : 2 ^ N ≤ 2 ^ (N + 1) * j := by nlinarith [pow_succ 2 N]
      omega)
  rw [hzero, Nat.sub_zero]

private lemma D_eq_prod_cyclotomic (n : ℕ) (hn : 2 ≤ n) :
    D n = ∏ j ∈ Finset.Icc 1 (n - 2), (Polynomial.cyclotomic (2 * j) ℤ) ^ ((n - 2) / (2 * j)) := by
  have h1 : D n = ∏ i ∈ Finset.Icc 1 n,
      ∏ j ∈ Finset.Icc 1 (n - 2),
        (Polynomial.cyclotomic (2 * j) ℤ) ^ (((n - 2) / 2 ^ i + j) / (2 * j)) := by
    rw [D_eq_Icc]
    refine Finset.prod_congr rfl fun i _ =>
      S_eq_prod_cyclotomic_le ((n - 2) / 2 ^ i) (n - 2) (Nat.div_le_self _ _)
  rw [h1, Finset.prod_comm]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.prod_pow_eq_pow_sum]
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hlt : n - 2 < 2 ^ n := by
    have : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  rw [sum_floor_halving (n - 2) j n (by omega) hlt]

private lemma D_dvd_vh (n : ℕ) (hn : 2 ≤ n) : D n ∣ vh n := by
  rw [D_eq_prod_cyclotomic n hn]
  have hle_prod : ∀ e : ℕ → ℕ, (∀ j ∈ Finset.Icc 1 (n - 2), (n - 2) / (2 * j) ≤ e j) →
      (∏ j ∈ Finset.Icc 1 (n - 2), (Polynomial.cyclotomic (2 * j) ℤ) ^ ((n - 2) / (2 * j))) ∣
      (∏ j ∈ Finset.Icc 1 (n - 2), (Polynomial.cyclotomic (2 * j) ℤ) ^ e j) := fun e he =>
    Finset.prod_dvd_prod_of_dvd _ _ fun j hj => pow_dvd_pow _ (he j hj)
  unfold vh
  apply dvd_add
  · apply dvd_mul_of_dvd_right
    apply Finset.dvd_sum
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi2 : i ≤ (n - 1) / 2 := (Finset.mem_Icc.mp hi).2
    apply dvd_mul_of_dvd_left
    rw [S_eq_prod_cyclotomic_le (n - i - 2) (n - 2) (by omega),
        S_eq_prod_cyclotomic_le (i - 1) (n - 2) (by omega),
        ← Finset.prod_mul_distrib]
    refine (hle_prod (fun j => (n - i - 2 + j) / (2 * j) + (i - 1 + j) / (2 * j)) fun j hj => ?_).trans
      (by simp_rw [← pow_add]; exact dvd_rfl)
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    set a := n - i - 2; set b := i - 1
    have hab : n - 2 = a + b + 1 := by omega
    rw [hab]
    set q1 := a / (2 * j); set r1 := a % (2 * j)
    set q2 := b / (2 * j); set r2 := b % (2 * j)
    have ha : a = 2 * j * q1 + r1 := (Nat.div_add_mod a (2 * j)).symm
    have hb : b = 2 * j * q2 + r2 := (Nat.div_add_mod b (2 * j)).symm
    have hr1 : r1 < 2 * j := Nat.mod_lt _ (by omega)
    have hr2 : r2 < 2 * j := Nat.mod_lt _ (by omega)
    have hL : (a + b + 1) / (2 * j) = q1 + q2 + (r1 + r2 + 1) / (2 * j) := by
      rw [show a + b + 1 = (r1 + r2 + 1) + (2 * j) * (q1 + q2) by linarith,
          Nat.add_mul_div_left _ _ (by omega)]; omega
    have hR1 : (a + j) / (2 * j) = q1 + (r1 + j) / (2 * j) := by
      rw [show a + j = (r1 + j) + (2 * j) * q1 by linarith,
          Nat.add_mul_div_left _ _ (by omega)]; omega
    have hR2 : (b + j) / (2 * j) = q2 + (r2 + j) / (2 * j) := by
      rw [show b + j = (r2 + j) + (2 * j) * q2 by linarith,
          Nat.add_mul_div_left _ _ (by omega)]; omega
    rw [hL, hR1, hR2]
    by_cases hc : r1 < j ∧ r2 < j
    · have : (r1 + r2 + 1) / (2 * j) = 0 := Nat.div_eq_of_lt (by omega)
      rw [this]; have := Nat.zero_le ((r1 + j) / (2 * j)); have := Nat.zero_le ((r2 + j) / (2 * j)); omega
    · have h1 : (r1 + r2 + 1) / (2 * j) ≤ 1 := by
        have hlt : r1 + r2 + 1 < 2 * (2 * j) := by omega
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * j)).mpr hlt
        omega
      rcases not_and_or.mp hc with h1' | h2'
      · have hge : 1 ≤ (r1 + j) / (2 * j) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have := Nat.zero_le ((r2 + j) / (2 * j)); omega
      · have hge : 1 ≤ (r2 + j) / (2 * j) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have := Nat.zero_le ((r1 + j) / (2 * j)); omega
  · rw [S_eq_prod_cyclotomic_le ((n - 2) / 2) (n - 2) (Nat.div_le_self _ _),
        sq, ← Finset.prod_mul_distrib]
    have hsq : ∏ j ∈ Finset.Icc 1 (n - 2),
        (Polynomial.cyclotomic (2 * j) ℤ) ^ (((n - 2) / 2 + j) / (2 * j)) *
        (Polynomial.cyclotomic (2 * j) ℤ) ^ (((n - 2) / 2 + j) / (2 * j)) =
        ∏ j ∈ Finset.Icc 1 (n - 2),
          (Polynomial.cyclotomic (2 * j) ℤ) ^ (2 * (((n - 2) / 2 + j) / (2 * j))) :=
      Finset.prod_congr rfl fun _ _ => by rw [← pow_add, ← two_mul]
    rw [hsq]
    refine hle_prod _ fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    set m := n - 2
    set q := m / (2 * j); set r := m % (2 * j)
    have hm : m = 2 * j * q + r := (Nat.div_add_mod m (2 * j)).symm
    have hr : r < 2 * j := Nat.mod_lt _ (by omega)
    have hm2 : m / 2 = j * q + r / 2 := by
      rw [show m = r + 2 * (j * q) by linarith, Nat.add_mul_div_left _ _ (by omega)]; omega
    rw [hm2]
    rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
    · have : j * q + r / 2 + j = (r / 2 + j) + (2 * j) * k := by rw [hk]; ring
      rw [this, Nat.add_mul_div_left _ _ (by omega)]; have := Nat.zero_le ((r / 2 + j) / (2 * j)); omega
    · have : j * q + r / 2 + j = (r / 2) + (2 * j) * (k + 1) := by rw [hk]; ring
      rw [this, Nat.add_mul_div_left _ _ (by omega)]; have := Nat.zero_le ((r / 2) / (2 * j)); omega

private lemma vh_eq_quot_mul_D (n : ℕ) (hn : 2 ≤ n) : vh n = (vh n /ₘ D n) * D n := by
  have hd := D_dvd_vh n hn
  have hmod : vh n %ₘ D n = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd (D_monic n)).mpr hd
  have hdiv := Polynomial.modByMonic_add_div (vh n) (D n)
  rw [hmod, zero_add, mul_comm] at hdiv
  exact hdiv.symm

/-! ### Exact evaluation of `P_n(-1)` via factoring out `(X + 1)^⌊(n-2)/2⌋` -/

private def c (m : ℕ) : ℕ := m.factorial / (m / 2).factorial

private lemma c_zero : c 0 = 1 := by simp [c]

private lemma c_step_even (k : ℕ) (hk : 1 ≤ k) : c (2 * k) = 2 * (2 * k - 1) * c (2 * k - 2) := by
  have hdvd : ∀ m : ℕ, (m / 2).factorial ∣ m.factorial := fun m =>
    Nat.factorial_dvd_factorial (Nat.div_le_self m 2)
  have h1 : c (2 * k) * k.factorial = (2 * k).factorial := by
    simp only [c, show 2 * k / 2 = k by omega]; exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
  have h2 : c (2 * k - 2) * (k - 1).factorial = (2 * k - 2).factorial := by
    simp only [c, show (2 * k - 2) / 2 = k - 1 by omega]
    exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
  have hf1 : (2 * k).factorial = (2 * k) * (2 * k - 1) * (2 * k - 2).factorial := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [Nat.mul_succ, Nat.factorial_succ]; ring
  have hf2 : k.factorial = k * (k - 1).factorial := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [Nat.factorial_succ]
  have hpos : 0 < k.factorial := Nat.factorial_pos k
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [h1, hf1, ← h2, hf2]; ring

private lemma c_step_odd (k : ℕ) (hk : 1 ≤ k) : 2 * c (2 * k - 1) = c (2 * k) := by
  have hdvd : ∀ m : ℕ, (m / 2).factorial ∣ m.factorial := fun m =>
    Nat.factorial_dvd_factorial (Nat.div_le_self m 2)
  have h1 : c (2 * k) * k.factorial = (2 * k).factorial := by
    simp only [c, show 2 * k / 2 = k by omega]; exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
  have h2 : c (2 * k - 1) * (k - 1).factorial = (2 * k - 1).factorial := by
    simp only [c, show (2 * k - 1) / 2 = k - 1 by omega]
    exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
  have hf1 : (2 * k).factorial = (2 * k) * (2 * k - 1).factorial := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [Nat.mul_succ, Nat.factorial_succ]
  have hf2 : k.factorial = k * (k - 1).factorial := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [Nat.factorial_succ]
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k)
  rw [h1, hf1, ← h2, hf2]; ring

private lemma c_even_choose (r : ℕ) : c (2 * r) = r.factorial * Nat.choose (2 * r) r := by
  have h := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
  rw [show 2 * r - r = r by omega] at h
  have hd : r.factorial ∣ (2 * r).factorial := Nat.factorial_dvd_factorial (by omega)
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos r)
  simp only [c, show 2 * r / 2 = r by omega]
  rw [Nat.div_mul_cancel hd]; linarith

private lemma one_add_X_pow_factor (k : ℕ) (hk : 1 ≤ k) :
    ∃ Q : Polynomial ℤ,
      (1 + Polynomial.X ^ k : Polynomial ℤ) =
        (if Odd k then Polynomial.X + 1 else 1) * Q ∧
      Q.eval (-1) = if Odd k then (k : ℤ) else 2 := by
  by_cases hodd : Odd k
  · refine ⟨∑ t ∈ Finset.range k, (-Polynomial.X : Polynomial ℤ) ^ t, ?_, ?_⟩
    · rw [if_pos hodd]
      have hgeom : (∑ t ∈ Finset.range k, (-Polynomial.X : Polynomial ℤ) ^ t) *
          (-Polynomial.X - 1 : Polynomial ℤ) = (-Polynomial.X : Polynomial ℤ) ^ k - 1 :=
        geom_sum_mul (-Polynomial.X : Polynomial ℤ) k
      have hneg : (-Polynomial.X : Polynomial ℤ) ^ k = -(Polynomial.X ^ k) := by
        obtain ⟨r, rfl⟩ := hodd; rw [Odd.neg_pow ⟨r, rfl⟩]
      rw [hneg] at hgeom
      calc (1 + Polynomial.X ^ k : Polynomial ℤ) = -(-Polynomial.X ^ k - 1) := by ring
        _ = -((∑ t ∈ Finset.range k, (-Polynomial.X : Polynomial ℤ) ^ t) * (-Polynomial.X - 1)) := by rw [← hgeom]
        _ = (Polynomial.X + 1) * ∑ t ∈ Finset.range k, (-Polynomial.X : Polynomial ℤ) ^ t := by ring
    · rw [if_pos hodd, Polynomial.eval_finset_sum]
      simp [Polynomial.eval_pow]
  · refine ⟨1 + Polynomial.X ^ k, ?_, ?_⟩
    · simp [hodd]
    · rw [if_neg hodd, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
          Polynomial.eval_X, (Nat.not_odd_iff_even.mp hodd).neg_one_pow]; norm_num

private lemma S_factor (m : ℕ) :
    ∃ Q : Polynomial ℤ,
      S m = (Polynomial.X + 1) ^ ((m + 1) / 2) * Q ∧ Q.eval (-1) = (c m : ℤ) := by
  induction m with
  | zero => exact ⟨1, by simp [S_zero], by simp [c_zero]⟩
  | succ m ih =>
    obtain ⟨Q, hQ, hQv⟩ := ih
    obtain ⟨q, hq, hqv⟩ := one_add_X_pow_factor (m + 1) (by omega)
    rw [S_succ, hQ, hq]
    by_cases hodd : Odd (m + 1)
    · refine ⟨Q * q, ?_, ?_⟩
      · simp only [if_pos hodd]
        have hexp : (m + 1 + 1) / 2 = (m + 1) / 2 + 1 := by
          obtain ⟨k, hk⟩ := hodd; omega
        rw [hexp, pow_succ]; ring
      · rw [Polynomial.eval_mul, hQv, hqv, if_pos hodd]
        have hc : c (m + 1) = c m * (m + 1) := by
          obtain ⟨k, hk⟩ := hodd
          have h1 : (m + 1) / 2 = m / 2 := by omega
          have hd := Nat.factorial_dvd_factorial (Nat.div_le_self m 2)
          simp only [c, h1, Nat.factorial_succ]
          exact_mod_cast (by
            apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (m / 2))
            rw [Nat.div_mul_cancel (hd.trans (dvd_mul_left _ _)), mul_comm (m + 1),
                mul_assoc, mul_comm (m + 1), ← mul_assoc, Nat.div_mul_cancel hd, mul_comm])
        push_cast [hc]; ring
    · refine ⟨Q * q, ?_, ?_⟩
      · simp only [if_neg hodd, one_mul]
        have hev : Even (m + 1) := Nat.not_odd_iff_even.mp hodd
        have hexp : (m + 1 + 1) / 2 = (m + 1) / 2 := by obtain ⟨k, hk⟩ := hev; omega
        rw [hexp]; ring
      · rw [Polynomial.eval_mul, hQv, hqv, if_neg hodd]
        have hc : c (m + 1) = c m * 2 := by
          obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd
          have h1 : (m + 1) / 2 = m / 2 + 1 := by omega
          have hk1 : 1 ≤ k := by omega
          have heq1 : m + 1 = 2 * k := by omega
          have heq2 : m = 2 * k - 1 := by omega
          rw [heq1, heq2, mul_comm (c (2 * k - 1)) 2, c_step_odd k hk1]
        push_cast [hc]; ring

private lemma D_factor' (n : ℕ) (hn : 2 ≤ n) :
    ∃ R : Polynomial ℤ,
      D n = (Polynomial.X + 1) ^ ((n - 2) / 2) * R ∧
      R.eval (-1) = (((n - 2) / 2).factorial : ℤ) := by
  let Q : ℕ → Polynomial ℤ := fun i => Classical.choose (S_factor ((n - 2) / 2 ^ i))
  have hQ : ∀ i, S ((n - 2) / 2 ^ i) = (Polynomial.X + 1) ^ (((n - 2) / 2 ^ i + 1) / 2) * Q i ∧
      (Q i).eval (-1) = (c ((n - 2) / 2 ^ i) : ℤ) := fun i =>
    Classical.choose_spec (S_factor ((n - 2) / 2 ^ i))
  refine ⟨∏ i ∈ Finset.Icc 1 n, Q i, ?_, ?_⟩
  · have h1 : D n = ∏ i ∈ Finset.Icc 1 n,
        ((Polynomial.X + 1) ^ (((n - 2) / 2 ^ i + 1) / 2) * Q i) :=
      by rw [D_eq_Icc]; exact Finset.prod_congr rfl fun i _ => (hQ i).1
    rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hlt : n - 2 < 2 ^ n := by have := @Nat.lt_two_pow_self n; omega
    have hexp := sum_floor_halving (n - 2) 1 n (by omega) hlt
    simp only [mul_one] at hexp
    rw [hexp]
  · rw [Polynomial.eval_prod]
    have h1 : ∏ i ∈ Finset.Icc 1 n, (Q i).eval (-1) =
        ((∏ i ∈ Finset.Icc 1 n, c ((n - 2) / 2 ^ i) : ℕ) : ℤ) := by
      push_cast; exact Finset.prod_congr rfl fun i _ => (hQ i).2
    rw [h1]; congr 1
    -- telescoping product: ∏_{i=1}^n (m / 2^i)! / (m / 2^(i+1))! = (m / 2)!
    have htel : ∀ r : ℕ, ∏ i ∈ Finset.range r, c ((n - 2) / 2 ^ (i + 1)) =
        ((n - 2) / 2).factorial / ((n - 2) / 2 ^ (r + 1)).factorial := by
      intro r
      induction r with
      | zero =>
        simp [Nat.div_self (Nat.factorial_pos _)]
      | succ r ih =>
        rw [Finset.prod_range_succ, ih]
        set x := (n - 2) / 2 ^ (r + 1)
        have hx2 : x / 2 = (n - 2) / 2 ^ (r + 2) := by
          rw [show (2 : ℕ) ^ (r + 2) = 2 ^ (r + 1) * 2 by ring, ← Nat.div_div_eq_div_mul]
        have hd1 : x.factorial ∣ ((n - 2) / 2).factorial :=
          Nat.factorial_dvd_factorial (Nat.div_le_div_left
            (by calc 2 = 2 ^ 1 := by ring
                  _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)) (by positivity))
        have hd2 : (x / 2).factorial ∣ x.factorial :=
          Nat.factorial_dvd_factorial (Nat.div_le_self x 2)
        simp only [c]
        rw [show (n - 2) / 2 ^ (r + 1 + 1) = x / 2 from hx2.symm]
        apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (x / 2))
        rw [mul_assoc, Nat.div_mul_cancel hd2, Nat.div_mul_cancel hd1,
            Nat.div_mul_cancel (hd2.trans hd1)]
    have hshift : ∏ i ∈ Finset.Icc 1 n, c ((n - 2) / 2 ^ i) =
        ∏ i ∈ Finset.range n, c ((n - 2) / 2 ^ (i + 1)) :=
      Finset.prod_bij (fun i _ => i - 1)
        (fun i hi => by simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_range]; omega)
        (fun a ha b hb h => by simp only [Finset.mem_Icc] at ha hb; omega)
        (fun k hk => ⟨k + 1, by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega, by omega⟩)
        (fun i hi => by simp only [Finset.mem_Icc] at hi; rw [show i - 1 + 1 = i by omega])
    rw [hshift, htel n]
    have hz : (n - 2) / 2 ^ (n + 1) = 0 :=
      Nat.div_eq_of_lt (by have := @Nat.lt_two_pow_self n; have : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega); omega)
    simp [hz]

private def aClosed (n : ℕ) : ℤ :=
  if Even n then (Nat.choose (n - 2) ((n - 2) / 2) : ℤ)
  else -∑ j ∈ Finset.range ((n - 3) / 2 + 1),
    (2 : ℤ) ^ j * (Nat.choose (2 * ((n - 3) / 2 - j)) ((n - 3) / 2 - j) : ℤ)

private lemma odd_sum_identity (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), c (2 * k) * c (2 * (r - k)) =
      r.factorial * ∑ j ∈ Finset.range (r + 1), 2 ^ j * Nat.choose (2 * (r - j)) (r - j) := by
  let g : ℕ → ℕ := fun m => ∑ k ∈ Finset.range (m + 1), c (2 * k) * c (2 * (m - k))
  have hg_rec : ∀ m : ℕ, g (m + 1) = c (2 * (m + 1)) + 2 * (m + 1) * g m := fun m => by
    have hsplit : g (m + 1) = c (2 * (m + 1)) +
        ∑ k ∈ Finset.range (m + 1), c (2 * (k + 1)) * c (2 * (m - k)) := by
      simp only [g]
      rw [Finset.sum_range_succ']
      simp only [mul_zero, c_zero, one_mul, Nat.sub_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by rw [show m + 1 - (k + 1) = m - k by omega]
    have hrev : ∑ k ∈ Finset.range (m + 1), c (2 * (k + 1)) * c (2 * (m - k)) =
        ∑ k ∈ Finset.range (m + 1), c (2 * k) * c (2 * (m - k + 1)) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => by
        simp only [Finset.mem_range] at hk
        rw [show m + 1 - 1 - k = m - k by omega, show m - (m - k) = k by omega, mul_comm]
    have h2 : 2 * ∑ k ∈ Finset.range (m + 1), c (2 * (k + 1)) * c (2 * (m - k)) =
        4 * (m + 1) * g m := by
      calc 2 * ∑ k ∈ Finset.range (m + 1), c (2 * (k + 1)) * c (2 * (m - k))
          = (∑ k ∈ Finset.range (m + 1), c (2 * (k + 1)) * c (2 * (m - k))) +
            (∑ k ∈ Finset.range (m + 1), c (2 * (k + 1)) * c (2 * (m - k))) := two_mul _
        _ = (∑ k ∈ Finset.range (m + 1), c (2 * (k + 1)) * c (2 * (m - k))) +
            (∑ k ∈ Finset.range (m + 1), c (2 * k) * c (2 * (m - k + 1))) := by rw [hrev]
        _ = ∑ k ∈ Finset.range (m + 1), (c (2 * (k + 1)) * c (2 * (m - k)) +
              c (2 * k) * c (2 * (m - k + 1))) := (Finset.sum_add_distrib).symm
        _ = _ := by
          have hterm : ∀ k ∈ Finset.range (m + 1),
              c (2 * (k + 1)) * c (2 * (m - k)) + c (2 * k) * c (2 * (m - k + 1)) =
              4 * (m + 1) * (c (2 * k) * c (2 * (m - k))) := fun k hk => by
            simp only [Finset.mem_range] at hk
            have h1 := c_step_even (k + 1) (by omega)
            have h2' := c_step_even (m - k + 1) (by omega)
            rw [show 2 * (k + 1) - 2 = 2 * k by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at h1
            rw [show 2 * (m - k + 1) - 2 = 2 * (m - k) by omega,
                show 2 * (m - k + 1) - 1 = 2 * (m - k) + 1 by omega] at h2'
            rw [h1, h2']
            have hsum_coeff : 2 * (2 * k + 1) + 2 * (2 * (m - k) + 1) = 4 * (m + 1) := by omega
            calc 2 * (2 * k + 1) * c (2 * k) * c (2 * (m - k)) +
                  c (2 * k) * (2 * (2 * (m - k) + 1) * c (2 * (m - k)))
                = (2 * (2 * k + 1) + 2 * (2 * (m - k) + 1)) * (c (2 * k) * c (2 * (m - k))) := by ring
              _ = 4 * (m + 1) * (c (2 * k) * c (2 * (m - k))) := by rw [hsum_coeff]
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    linarith
  change g r = _
  induction r with
  | zero => simp [g, c_zero]
  | succ r ih =>
    rw [hg_rec, ih, c_step_even (r + 1) (by omega), Nat.factorial_succ]
    -- simpler: rewrite c (2 * (r + 1)) using c_even_choose!
    rw [show 2 * (2 * (r + 1) - 1) * c (2 * (r + 1) - 2) = c (2 * (r + 1)) from
      (c_step_even (r + 1) (by omega)).symm, c_even_choose (r + 1)]
    have hrhs : ∑ j ∈ Finset.range (r + 2), 2 ^ j * Nat.choose (2 * (r + 1 - j)) (r + 1 - j) =
        Nat.choose (2 * (r + 1)) (r + 1) +
        2 * ∑ j ∈ Finset.range (r + 1), 2 ^ j * Nat.choose (2 * (r - j)) (r - j) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.sub_zero, Finset.mul_sum]
      rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun j _ => by
        rw [show r + 1 - (j + 1) = r - j by omega, pow_succ]; ring
    rw [hrhs, Nat.factorial_succ]; ring

private lemma a_eq_aClosed (n : ℕ) (hn : 2 ≤ n) : a n = aClosed n := by
  obtain ⟨R, hDR, hRv⟩ := D_factor' n hn
  let e := (n - 2) / 2
  have hQ_s : ∀ m : ℕ, ∃ Q : Polynomial ℤ,
      S m = (Polynomial.X + 1) ^ ((m + 1) / 2) * Q ∧ Q.eval (-1) = (c m : ℤ) := S_factor
  let Qs : ℕ → Polynomial ℤ := fun m => Classical.choose (hQ_s m)
  have hQs : ∀ m, S m = (Polynomial.X + 1) ^ ((m + 1) / 2) * Qs m ∧
      (Qs m).eval (-1) = (c m : ℤ) := fun m => Classical.choose_spec (hQ_s m)
  -- Express vh n = (X + 1)^e * W and evaluate W(-1)
  let term : ℕ → Polynomial ℤ := fun i =>
    let vi := (n - i - 1) / 2 + i / 2
    2 * (Polynomial.X + 1) ^ (vi - e) * Qs (n - i - 2) * Qs (i - 1) * Polynomial.X ^ (n - i - 1)
  let sqTerm : Polynomial ℤ :=
    (Polynomial.X + 1) ^ (2 * ((e + 1) / 2) - e) * Qs e ^ 2
  let W : Polynomial ℤ := (∑ i ∈ Finset.Icc 1 ((n - 1) / 2), term i) + sqTerm
  have hvhW : vh n = (Polynomial.X + 1) ^ e * W := by
    simp only [vh, W, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hi2 : i ≤ (n - 1) / 2 := (Finset.mem_Icc.mp hi).2
      have hge : e ≤ (n - i - 1) / 2 + i / 2 := by omega
      simp only [term]
      rw [(hQs (n - i - 2)).1, (hQs (i - 1)).1,
          show n - i - 2 + 1 = n - i - 1 by omega, show i - 1 + 1 = i by omega]
      calc 2 * ((Polynomial.X + 1) ^ ((n - i - 1) / 2) * Qs (n - i - 2) *
              ((Polynomial.X + 1) ^ (i / 2) * Qs (i - 1)) * Polynomial.X ^ (n - i - 1))
          = (Polynomial.X + 1) ^ ((n - i - 1) / 2 + i / 2) *
              (2 * Qs (n - i - 2) * Qs (i - 1) * Polynomial.X ^ (n - i - 1)) := by rw [pow_add]; ring
        _ = (Polynomial.X + 1) ^ (e + ((n - i - 1) / 2 + i / 2 - e)) *
              (2 * Qs (n - i - 2) * Qs (i - 1) * Polynomial.X ^ (n - i - 1)) := by rw [Nat.add_sub_of_le hge]
        _ = _ := by rw [pow_add]; ring
    · simp only [sqTerm]
      have hge : e ≤ 2 * ((e + 1) / 2) := by omega
      rw [(hQs e).1, mul_pow, ← pow_mul, mul_comm ((e + 1) / 2) 2]
      calc (Polynomial.X + 1) ^ (2 * ((e + 1) / 2)) * Qs e ^ 2
          = (Polynomial.X + 1) ^ (e + (2 * ((e + 1) / 2) - e)) * Qs e ^ 2 := by rw [Nat.add_sub_of_le hge]
        _ = _ := by rw [pow_add]; ring
  have hfact_eq : W = (vh n /ₘ D n) * R := by
    have h1 : (Polynomial.X + 1) ^ e * W = (Polynomial.X + 1) ^ e * ((vh n /ₘ D n) * R) := by
      calc (Polynomial.X + 1) ^ e * W = vh n := hvhW.symm
        _ = (vh n /ₘ D n) * D n := vh_eq_quot_mul_D n hn
        _ = (vh n /ₘ D n) * ((Polynomial.X + 1) ^ e * R) := by rw [hDR]
        _ = (Polynomial.X + 1) ^ e * ((vh n /ₘ D n) * R) := by ring
    have hne : ((Polynomial.X + 1 : Polynomial ℤ) ^ e) ≠ 0 :=
      pow_ne_zero _ (Polynomial.monic_X_add_C (1 : ℤ)).ne_zero
    exact mul_left_cancel₀ hne h1
  have heval_eq : W.eval (-1) = a n * (e.factorial : ℤ) := by
    have := congrArg (Polynomial.eval (-1)) hfact_eq
    rw [Polynomial.eval_mul, hRv] at this
    simpa only [a, P, ← vh_eq_VH] using this
  have hWeval : W.eval (-1) =
      (∑ i ∈ Finset.Icc 1 ((n - 1) / 2),
        if (n - i - 1) / 2 + i / 2 = e then
          2 * (c (n - i - 2) : ℤ) * (c (i - 1) : ℤ) * (-1 : ℤ) ^ (n - i - 1)
        else 0) +
      (if Even e then (c e : ℤ) ^ 2 else 0) := by
    simp only [W, Polynomial.eval_add, Polynomial.eval_finset_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hi2 : i ≤ (n - 1) / 2 := (Finset.mem_Icc.mp hi).2
      have hge : e ≤ (n - i - 1) / 2 + i / 2 := by omega
      simp only [term, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, (hQs _).2]
      by_cases heq : (n - i - 1) / 2 + i / 2 = e
      · rw [if_pos heq, heq, Nat.sub_self, pow_zero, mul_one]
      · rw [if_neg heq, show (-1 : ℤ) + 1 = 0 by ring, zero_pow (by omega)]; ring
    · simp only [sqTerm, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, (hQs _).2]
      by_cases hev : Even e
      · rw [if_pos hev, show 2 * ((e + 1) / 2) - e = 0 by obtain ⟨k, hk⟩ := hev; omega,
            pow_zero, one_mul]
      · rw [if_neg hev, show (-1 : ℤ) + 1 = 0 by ring,
            zero_pow (by have := Nat.not_even_iff_odd.mp hev; obtain ⟨k, hk⟩ := this; omega), zero_mul]
  have hnum : W.eval (-1) = aClosed n * (e.factorial : ℤ) := by
    rw [hWeval]
    rcases Nat.even_or_odd n with ⟨s, hs⟩ | ⟨s, hs⟩
    · -- Even n = 2*r + 2
      set r := e
      have hn_eq : n = 2 * r + 2 := by omega
      have hup : (n - 1) / 2 = r := by omega
      rw [hup]
      have hterm_eq : ∀ i ∈ Finset.Icc 1 r,
          (if (n - i - 1) / 2 + i / 2 = r then
            2 * (c (n - i - 2) : ℤ) * (c (i - 1) : ℤ) * (-1 : ℤ) ^ (n - i - 1)
          else 0) =
          if Odd i then (c (2 * (r - i / 2)) : ℤ) * (c (2 * (i / 2)) : ℤ)
          else -((c (2 * (r - i / 2)) : ℤ) * (c (2 * (i / 2)) : ℤ)) := fun i hi => by
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hi2 : i ≤ r := (Finset.mem_Icc.mp hi).2
        have hveq : (n - i - 1) / 2 + i / 2 = r := by omega
        rw [if_pos hveq]
        rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [if_neg (Nat.not_odd_iff_even.mpr ⟨k, hk⟩)]
          have hpow : (-1 : ℤ) ^ (n - i - 1) = -1 := by
            rw [show n - i - 1 = 2 * (r - k) + 1 by omega]; exact Odd.neg_one_pow ⟨r - k, rfl⟩
          rw [hpow, show i / 2 = k by omega, show n - i - 2 = 2 * (r - k) by omega,
              show i - 1 = 2 * k - 1 by omega]
          have hco : (2 : ℤ) * (c (2 * k - 1) : ℤ) = (c (2 * k) : ℤ) := by
            exact_mod_cast c_step_odd k (by omega)
          calc 2 * (c (2 * (r - k)) : ℤ) * (c (2 * k - 1) : ℤ) * (-1)
              = -((c (2 * (r - k)) : ℤ) * (2 * (c (2 * k - 1) : ℤ))) := by ring
            _ = -((c (2 * (r - k)) : ℤ) * (c (2 * k) : ℤ)) := by rw [hco]
        · rw [if_pos ⟨k, hk⟩]
          have hpow : (-1 : ℤ) ^ (n - i - 1) = 1 := by
            rw [show n - i - 1 = 2 * (r - k) by omega]; exact Even.neg_one_pow ⟨r - k, two_mul _⟩
          rw [hpow, show i / 2 = k by omega, show n - i - 2 = 2 * (r - k) - 1 by omega,
              show i - 1 = 2 * k by omega]
          have hco : (2 : ℤ) * (c (2 * (r - k) - 1) : ℤ) = (c (2 * (r - k)) : ℤ) := by
            exact_mod_cast c_step_odd (r - k) (by omega)
          calc 2 * (c (2 * (r - k) - 1) : ℤ) * (c (2 * k) : ℤ) * 1
              = (2 * (c (2 * (r - k) - 1) : ℤ)) * (c (2 * k) : ℤ) := by ring
            _ = (c (2 * (r - k)) : ℤ) * (c (2 * k) : ℤ) := by rw [hco]
      rw [Finset.sum_congr rfl hterm_eq]
      -- telescoping sum by induction on r!
      have htel_even : ∀ t : ℕ,
          (∑ i ∈ Finset.Icc 1 t,
            if Odd i then (c (2 * (t - i / 2)) : ℤ) * (c (2 * (i / 2)) : ℤ)
            else -((c (2 * (t - i / 2)) : ℤ) * (c (2 * (i / 2)) : ℤ))) +
          (if Even t then (c t : ℤ) ^ 2 else 0) = (c (2 * t) : ℤ) := by
        intro t
        have hstep_sum : ∀ f : ℕ → ℤ,
            (∑ i ∈ Finset.Icc 1 t, if Odd i then f (i / 2) else -f (i / 2)) +
            (if Even t then f (t / 2) else 0) = f 0 := fun f => by
          induction t with
          | zero => simp
          | succ u ih =>
            rw [Finset.sum_Icc_succ_top (by omega)]
            rcases Nat.even_or_odd u with ⟨k, hk⟩ | ⟨k, hk⟩
            · have hodd : Odd (u + 1) := ⟨k, by omega⟩
              have hne : ¬ Even (u + 1) := Nat.not_even_iff_odd.mpr hodd
              rw [if_pos hodd, if_neg hne, show (u + 1) / 2 = k by omega]
              rw [if_pos ⟨k, by omega⟩, show u / 2 = k by omega] at ih
              linarith
            · have hev : Even (u + 1) := ⟨k + 1, by omega⟩
              have hno : ¬ Odd (u + 1) := Nat.not_odd_iff_even.mpr hev
              rw [if_neg hno, if_pos hev, show (u + 1) / 2 = k + 1 by omega]
              rw [if_neg (Nat.not_even_iff_odd.mpr ⟨k, hk⟩)] at ih
              linarith
        have hspec := hstep_sum (fun k => (c (2 * (t - k)) : ℤ) * (c (2 * k) : ℤ))
        have hlast : (if Even t then (c t : ℤ) ^ 2 else 0) =
            (if Even t then (c (2 * (t - t / 2)) : ℤ) * (c (2 * (t / 2)) : ℤ) else 0) := by
          split_ifs with hev
          · obtain ⟨k, hk⟩ := hev
            rw [show t / 2 = k by omega, show 2 * (t - k) = t by omega, show 2 * k = t by omega, sq]
          · rfl
        rw [hlast, hspec]; simp [c_zero]
      rw [htel_even r]
      have hcl : aClosed n = (Nat.choose (2 * r) r : ℤ) := by
        rw [aClosed, if_pos ⟨r + 1, by omega⟩]; simp [hn_eq, show 2 * r + 2 - 2 = 2 * r by omega]
      rw [hcl]
      exact_mod_cast (by rw [c_even_choose r, mul_comm])
    · -- Odd n = 2*r + 3
      set r := e
      have hn_eq : n = 2 * r + 3 := by omega
      have hup : (n - 1) / 2 = r + 1 := by omega
      rw [hup]
      have hterm_eq : ∀ i ∈ Finset.Icc 1 (r + 1),
          (if (n - i - 1) / 2 + i / 2 = r then
            2 * (c (n - i - 2) : ℤ) * (c (i - 1) : ℤ) * (-1 : ℤ) ^ (n - i - 1)
          else 0) =
          if Odd i then -(2 * (c (2 * (r - i / 2)) : ℤ) * (c (2 * (i / 2)) : ℤ)) else 0 := fun i hi => by
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hi2 : i ≤ r + 1 := (Finset.mem_Icc.mp hi).2
        rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [if_neg (by omega : ¬ (n - i - 1) / 2 + i / 2 = r),
              if_neg (Nat.not_odd_iff_even.mpr ⟨k, hk⟩)]
        · rw [if_pos (by omega : (n - i - 1) / 2 + i / 2 = r), if_pos ⟨k, hk⟩]
          have hpow : (-1 : ℤ) ^ (n - i - 1) = -1 := by
            rw [show n - i - 1 = 2 * (r - k) + 1 by omega]; exact Odd.neg_one_pow ⟨r - k, rfl⟩
          rw [hpow, show i / 2 = k by omega, show n - i - 2 = 2 * (r - k) by omega,
              show i - 1 = 2 * k by omega]; ring
      rw [Finset.sum_congr rfl hterm_eq]
      have hfold : (∑ i ∈ Finset.Icc 1 (r + 1),
            if Odd i then -(2 * (c (2 * (r - i / 2)) : ℤ) * (c (2 * (i / 2)) : ℤ)) else 0) +
          (if Even r then (c r : ℤ) ^ 2 else 0) =
          -((∑ k ∈ Finset.range (r + 1), c (2 * k) * c (2 * (r - k)) : ℕ) : ℤ) := by
        let f : ℕ → ℤ := fun k => (c (2 * k) : ℤ) * (c (2 * (r - k)) : ℤ)
        have hsum_odd : (∑ i ∈ Finset.Icc 1 (r + 1),
            if Odd i then -(2 * (c (2 * (r - i / 2)) : ℤ) * (c (2 * (i / 2)) : ℤ)) else 0) =
            -(2 * ∑ k ∈ Finset.range (r / 2 + 1), f k) := by
          rw [← Finset.sum_filter, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun i _ => i / 2)
            (fun i hi => by simp only [Finset.mem_filter, Finset.mem_Icc] at hi; rcases hi.2 with ⟨k, hk⟩; simp only [Finset.mem_range]; omega)
            (fun a ha b hb h => by
              have ha' := Finset.mem_filter.mp ha
              have hb' := Finset.mem_filter.mp hb
              rcases ha'.2 with ⟨ka, hka⟩; rcases hb'.2 with ⟨kb, hkb⟩; omega)
            (fun k hk => by
              simp only [Finset.mem_range] at hk
              exact ⟨2 * k + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨k, rfl⟩⟩, by omega⟩)
            (fun i _ => by simp only [f]; ring)
        have hsym : ∑ k ∈ Finset.range (r + 1), f k =
            (2 * ∑ k ∈ Finset.range (r / 2 + 1), f k) - (if Even r then f (r / 2) else 0) := by
          have hsp : ∑ k ∈ Finset.range (r + 1), f k =
              (∑ k ∈ Finset.range (r / 2 + 1), f k) +
              (∑ k ∈ Finset.Ico (r / 2 + 1) (r + 1), f k) := by
            rw [← Finset.sum_union]
            · congr 1; ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
            · rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
          have href : ∑ k ∈ Finset.Ico (r / 2 + 1) (r + 1), f k =
              ∑ k ∈ Finset.range ((r + 1) / 2), f k := by
            refine Finset.sum_bij (fun k _ => r - k)
              (fun k hk => by simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega)
              (fun a ha b hb h => by simp only [Finset.mem_Ico] at ha hb; omega)
              (fun k hk => by simp only [Finset.mem_range] at hk; exact ⟨r - k, by simp only [Finset.mem_Ico]; omega, by omega⟩)
              (fun k hk => by
                simp only [Finset.mem_Ico] at hk
                simp only [f, show r - (r - k) = k by omega]; ring)
          rw [hsp, href]
          rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [if_pos ⟨t, ht⟩, show r / 2 = t by omega, show (r + 1) / 2 = t by omega,
                Finset.sum_range_succ]; ring
          · rw [if_neg (Nat.not_even_iff_odd.mpr ⟨t, ht⟩),
                show r / 2 = t by omega, show (r + 1) / 2 = t + 1 by omega]; ring
        have hfmid : (if Even r then (c r : ℤ) ^ 2 else 0) = (if Even r then f (r / 2) else 0) := by
          split_ifs with hev
          · obtain ⟨t, ht⟩ := hev
            simp only [f, show r / 2 = t by omega, show 2 * t = r by omega,
              show 2 * (r - t) = r by omega, sq]
          · rfl
        have hcast : ((∑ k ∈ Finset.range (r + 1), c (2 * k) * c (2 * (r - k)) : ℕ) : ℤ) =
            ∑ k ∈ Finset.range (r + 1), f k := by push_cast; rfl
        rw [hsum_odd, hfmid, hcast, hsym]; ring
      rw [hfold, odd_sum_identity r]
      have hcl : aClosed n = -∑ j ∈ Finset.range (r + 1),
          (2 : ℤ) ^ j * (Nat.choose (2 * (r - j)) (r - j) : ℤ) := by
        simp only [aClosed, if_neg (Nat.not_even_iff_odd.mpr ⟨s, hs⟩),
          show (n - 3) / 2 = r by omega]
      rw [hcl]; push_cast; ring
  have hne : (e.factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero e)
  exact mul_right_cancel₀ hne (heval_eq.symm.trans hnum)

/-! ### Mathar's order-5 recurrence -/

private lemma mathar_rec (n : ℕ) (hn : 7 ≤ n) :
    (-(n : ℤ) + 2) * a n + (-(n : ℤ) + 2) * a (n - 1) +
    2 * (3 * (n : ℤ) - 11) * a (n - 2) + 2 * (3 * (n : ℤ) - 14) * a (n - 3) +
    4 * (-2 * (n : ℤ) + 9) * a (n - 4) + 8 * (-(n : ℤ) + 6) * a (n - 5) = 0 := by
  rw [a_eq_aClosed n (by omega), a_eq_aClosed (n - 1) (by omega),
      a_eq_aClosed (n - 2) (by omega), a_eq_aClosed (n - 3) (by omega),
      a_eq_aClosed (n - 4) (by omega), a_eq_aClosed (n - 5) (by omega)]
  have hcb_rec : ∀ r : ℕ, ((r : ℤ) + 1) * (Nat.choose (2 * (r + 1)) (r + 1) : ℤ) =
      2 * (2 * (r : ℤ) + 1) * (Nat.choose (2 * r) r : ℤ) := fun r => by
    have hnat : (r + 1) * Nat.choose (2 * (r + 1)) (r + 1) =
        2 * (2 * r + 1) * Nat.choose (2 * r) r := by
      have ha := Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ 2 * (r + 1) by omega)
      have hb := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
      rw [show 2 * (r + 1) - (r + 1) = r + 1 by omega] at ha
      rw [show 2 * r - r = r by omega] at hb
      have hf1 : (2 * (r + 1)).factorial = (2 * r + 2) * (2 * r + 1) * (2 * r).factorial := by
        simp [Nat.mul_succ, Nat.factorial_succ]; ring
      have hf2 : (r + 1).factorial = (r + 1) * r.factorial := Nat.factorial_succ r
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos r))
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < r + 1)
      have hL : (r + 1) * Nat.choose (2 * (r + 1)) (r + 1) * (r.factorial * r.factorial) * (r + 1) = (2 * (r + 1)).factorial := by rw [← ha, hf2]; ring
      have hR : 2 * (2 * r + 1) * Nat.choose (2 * r) r * (r.factorial * r.factorial) * (r + 1) = (2 * (r + 1)).factorial := by rw [hf1, ← hb]; ring
      omega
    exact_mod_cast hnat
  let f : ℕ → ℤ := fun r =>
    ∑ j ∈ Finset.range (r + 1), (2 : ℤ) ^ j * (Nat.choose (2 * (r - j)) (r - j) : ℤ)
  have hf_rec : ∀ r : ℕ, f (r + 1) = (Nat.choose (2 * (r + 1)) (r + 1) : ℤ) + 2 * f r := fun r => by
    simp only [f]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Finset.mul_sum]
    rw [add_comm]; congr 1
    refine Finset.sum_congr rfl fun j _ => by
      rw [show r + 1 - (j + 1) = r - j by omega, pow_succ]; ring
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- n = 2*r + 6, r ≥ 1
    set r := k - 3
    have hn_eq : n = 2 * r + 6 := by omega
    have hcb1 := hcb_rec r
    have hcb2 := hcb_rec (r + 1)
    have hf1 := hf_rec r
    have hf2 := hf_rec (r + 1)
    have hn0 : aClosed n = (Nat.choose (2 * (r + 2)) (r + 2) : ℤ) := by
      rw [aClosed, if_pos ⟨r + 3, by omega⟩]
      simp [hn_eq, show 2 * r + 6 - 2 = 2 * (r + 2) by omega, show (2 * r + 6 - 2) / 2 = r + 2 by omega]
    have hn1 : aClosed (n - 1) = -f (r + 1) := by
      rw [aClosed, if_neg (Nat.not_even_iff_odd.mpr ⟨r + 2, by omega⟩)]
      simp only [f, show (n - 1 - 3) / 2 = r + 1 by omega]
    have hn2 : aClosed (n - 2) = (Nat.choose (2 * (r + 1)) (r + 1) : ℤ) := by
      rw [aClosed, if_pos ⟨r + 2, by omega⟩]
      simp only [show n - 2 - 2 = 2 * (r + 1) by omega, show (2 * (r + 1)) / 2 = r + 1 by omega]
    have hn3 : aClosed (n - 3) = -f r := by
      rw [aClosed, if_neg (Nat.not_even_iff_odd.mpr ⟨r + 1, by omega⟩)]
      simp only [f, show (n - 3 - 3) / 2 = r by omega]
    have hn4 : aClosed (n - 4) = (Nat.choose (2 * r) r : ℤ) := by
      rw [aClosed, if_pos ⟨r + 1, by omega⟩]
      simp only [show n - 4 - 2 = 2 * r by omega, show (2 * r) / 2 = r by omega]
    have hn5 : aClosed (n - 5) = -f (r - 1) := by
      rw [aClosed, if_neg (Nat.not_even_iff_odd.mpr ⟨r, by omega⟩)]
      simp only [f, show (n - 5 - 3) / 2 = r - 1 by omega]
    have hf0 := hf_rec (r - 1)
    rw [show r - 1 + 1 = r by omega] at hf0
    rw [hn0, hn1, hn2, hn3, hn4, hn5, hn_eq]; push_cast at hcb2 ⊢
    linear_combination -2 * hcb2 + 6 * hcb1 + (2 * (r : ℤ) + 4) * hf1 - 8 * (r : ℤ) * hf0
  · -- n = 2*r + 7, r ≥ 0
    set r := k - 3
    have hn_eq : n = 2 * r + 7 := by omega
    have hcb1 := hcb_rec r
    have hf1 := hf_rec r
    have hf2 := hf_rec (r + 1)
    have hn0 : aClosed n = -f (r + 2) := by
      rw [aClosed, if_neg (Nat.not_even_iff_odd.mpr ⟨r + 3, by omega⟩)]
      simp only [f, show (n - 3) / 2 = r + 2 by omega]
    have hn1 : aClosed (n - 1) = (Nat.choose (2 * (r + 2)) (r + 2) : ℤ) := by
      rw [aClosed, if_pos ⟨r + 3, by omega⟩]
      simp only [show n - 1 - 2 = 2 * (r + 2) by omega, show (2 * (r + 2)) / 2 = r + 2 by omega]
    have hn2 : aClosed (n - 2) = -f (r + 1) := by
      rw [aClosed, if_neg (Nat.not_even_iff_odd.mpr ⟨r + 2, by omega⟩)]
      simp only [f, show (n - 2 - 3) / 2 = r + 1 by omega]
    have hn3 : aClosed (n - 3) = (Nat.choose (2 * (r + 1)) (r + 1) : ℤ) := by
      rw [aClosed, if_pos ⟨r + 2, by omega⟩]
      simp only [show n - 3 - 2 = 2 * (r + 1) by omega, show (2 * (r + 1)) / 2 = r + 1 by omega]
    have hn4 : aClosed (n - 4) = -f r := by
      rw [aClosed, if_neg (Nat.not_even_iff_odd.mpr ⟨r + 1, by omega⟩)]
      simp only [f, show (n - 4 - 3) / 2 = r by omega]
    have hn5 : aClosed (n - 5) = (Nat.choose (2 * r) r : ℤ) := by
      rw [aClosed, if_pos ⟨r + 1, by omega⟩]
      simp only [show n - 5 - 2 = 2 * r by omega, show (2 * r) / 2 = r by omega]
    rw [hn0, hn1, hn2, hn3, hn4, hn5, hn_eq]; push_cast at ⊢
    linear_combination (2 * (r : ℤ) + 5) * hf2 - (8 * (r : ℤ) + 10) * hf1 + 4 * hcb1

end OMA.S_oeis_a226302_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a226302_c2.main :=
  OMA.S_oeis_a226302_c2.mathar_rec
