import OMAStatements.S_oeis_a277411_c2

namespace OMA.P_oeis_a277411_c2

open MvPowerSeries
open OMA.S_oeis_a277411_c2

/-! ### Part 1: Closed form, recurrence, and g.f. for parent `base`/`linear`/`a`/`gf` -/

private lemma base_eq (n : ℕ) : base n = if n = 0 then 0 else 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      simp only [base, Nat.add_one_ne_zero, ↓reduceIte, add_zero] at ih ⊢
      exact ih

private lemma sum_productTerm_eq (m : ℕ) :
    ∑ i ∈ Finset.range (m + 2), productTerm (m + 1) i =
      if m = 0 then 0 else 2 ^ (m + 1) - m - 3 := by
  cases m with
  | zero =>
    simp [productTerm, base_eq, Finset.sum_range_succ]
  | succ m' =>
    have hsplit : ∑ i ∈ Finset.range (m' + 3), productTerm (m' + 2) i =
        ∑ i ∈ Finset.range (m' + 3), (m' + 2).choose i -
        ((m' + 2).choose 0 + (m' + 2).choose 1 + (m' + 2).choose (m' + 2)) := by
      have hterm : ∀ i ∈ Finset.range (m' + 3),
          productTerm (m' + 2) i =
            if i = 0 ∨ i = 1 ∨ i = m' + 2 then 0 else (m' + 2).choose i := fun i hi => by
        rw [Finset.mem_range] at hi
        unfold productTerm
        rw [base_eq i, base_eq (m' + 2 - i)]
        by_cases h0 : i = 0
        · subst h0; simp
        · by_cases h1 : i = 1
          · subst h1; simp
          · by_cases ht : i = m' + 2
            · subst ht; simp
            · have hne : m' + 2 - i ≠ 0 := by omega
              simp [h0, h1, ht, hne]
      rw [Finset.sum_congr rfl hterm]
      have hle : (m' + 2).choose 0 + (m' + 2).choose 1 + (m' + 2).choose (m' + 2) ≤
          ∑ i ∈ Finset.range (m' + 3), (m' + 2).choose i := by
        rw [Nat.sum_range_choose]
        have : (m' + 2).choose 0 + (m' + 2).choose 1 + (m' + 2).choose (m' + 2) = m' + 4 := by
          simp [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self]; omega
        rw [this]
        clear hterm this
        induction m' with
        | zero => decide
        | succ k ihk =>
          have : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
          have : 2 ^ (k + 1 + 2) = 2 ^ (k + 2) + 2 ^ (k + 2) := by ring
          omega
      have heq : ∑ i ∈ Finset.range (m' + 3),
            (if i = 0 ∨ i = 1 ∨ i = m' + 2 then 0 else (m' + 2).choose i) +
          ((m' + 2).choose 0 + (m' + 2).choose 1 + (m' + 2).choose (m' + 2)) =
          ∑ i ∈ Finset.range (m' + 3), (m' + 2).choose i := by
        have hind : ∑ i ∈ Finset.range (m' + 3),
              (if i = 0 ∨ i = 1 ∨ i = m' + 2 then (m' + 2).choose i else 0) =
            (m' + 2).choose 0 + (m' + 2).choose 1 + (m' + 2).choose (m' + 2) := by
          rw [← Finset.sum_filter]
          have hfil : (Finset.range (m' + 3)).filter (fun i => i = 0 ∨ i = 1 ∨ i = m' + 2) =
              {0, 1, m' + 2} := by
            ext x; simp [Finset.mem_range]; omega
          rw [hfil, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
            Finset.sum_singleton]
          ring
        rw [← hind, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      omega
    rw [hsplit, Nat.sum_range_choose]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
      Nat.add_one_ne_zero, ↓reduceIte]
    have h4 : 1 + (m' + 2) + 1 = m' + 1 + 3 := by omega
    rw [h4, Nat.sub_sub]

private lemma linear_closed (n : ℕ) (hn : 1 ≤ n) :
    (linear (n + 1) : ℚ) = (8 * ((2 : ℚ) ^ n - 1) - n * ((n : ℚ) + 7)) / 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      norm_num [linear, productTerm, base, Finset.sum_range_succ]
    | succ k =>
      have hk := ih (by omega)
      have hstep : (linear (k + 3) : ℚ) =
          (linear (k + 2) : ℚ) + ((2 : ℚ) ^ (k + 3) - (k + 2 : ℚ) - 3) := by
        have hnat := sum_productTerm_eq (k + 2)
        simp only [Nat.add_one_ne_zero, ↓reduceIte] at hnat
        have hge : k + 2 + 3 ≤ 2 ^ (k + 3) := by
          clear hk ih hnat
          induction k with
          | zero => decide
          | succ j ihj =>
            have : 1 ≤ 2 ^ (j + 3) := Nat.one_le_pow _ _ (by omega)
            have : 2 ^ (j + 1 + 3) = 2 ^ (j + 3) + 2 ^ (j + 3) := by ring
            omega
        have hlin : linear (k + 3) = linear (k + 2) + (2 ^ (k + 3) - (k + 2) - 3) := by
          show linear (k + 2) + ∑ i ∈ Finset.range (k + 4), productTerm (k + 3) i = _
          rw [hnat]
        rw [hlin]
        push_cast [Nat.cast_sub (by omega : k + 2 ≤ 2 ^ (k + 3)),
          Nat.cast_sub (by omega : 3 ≤ 2 ^ (k + 3) - (k + 2))]
        ring
      rw [hstep, hk]
      push_cast
      ring

private lemma parent_closed (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = (8 * ((2 : ℚ) ^ n - 1) - n * ((n : ℚ) + 7)) / 2 :=
  linear_closed n hn

private lemma a_zero : (a 0 : ℚ) = 0 := by
  simp [a, linear, productTerm, base, Finset.sum_range_succ]

private lemma rec_of_closed (f : ℕ → ℚ)
    (hf : ∀ n : ℕ, 1 ≤ n → f n = (8 * ((2 : ℚ) ^ n - 1) - n * ((n : ℚ) + 7)) / 2)
    (n : ℕ) (hn : 4 < n) :
    f n = 5 * f (n - 1) - 9 * f (n - 2) + 7 * f (n - 3) - 2 * f (n - 4) := by
  rw [hf n (by omega), hf (n - 1) (by omega), hf (n - 2) (by omega),
    hf (n - 3) (by omega), hf (n - 4) (by omega)]
  have h1 : (2 : ℚ) ^ n = 16 * (2 : ℚ) ^ (n - 4) := by
    nth_rw 1 [show n = (n - 4) + 4 by omega]; rw [pow_add]; ring
  have h2 : (2 : ℚ) ^ (n - 1) = 8 * (2 : ℚ) ^ (n - 4) := by
    rw [show n - 1 = (n - 4) + 3 by omega, pow_add]; ring
  have h3 : (2 : ℚ) ^ (n - 2) = 4 * (2 : ℚ) ^ (n - 4) := by
    rw [show n - 2 = (n - 4) + 2 by omega, pow_add]; ring
  have h4 : (2 : ℚ) ^ (n - 3) = 2 * (2 : ℚ) ^ (n - 4) := by
    rw [show n - 3 = (n - 4) + 1 by omega, pow_add]; ring
  have hc1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    have : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by exact_mod_cast (show (n - 1) + 1 = n by omega)
    linarith
  have hc2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
    have : ((n - 2 : ℕ) : ℚ) + 2 = (n : ℚ) := by exact_mod_cast (show (n - 2) + 2 = n by omega)
    linarith
  have hc3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by
    have : ((n - 3 : ℕ) : ℚ) + 3 = (n : ℚ) := by exact_mod_cast (show (n - 3) + 3 = n by omega)
    linarith
  have hc4 : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by
    have : ((n - 4 : ℕ) : ℚ) + 4 = (n : ℚ) := by exact_mod_cast (show (n - 4) + 4 = n by omega)
    linarith
  rw [h1, h2, h3, h4, hc1, hc2, hc3, hc4]; ring

private lemma gf_of_closed (f : PowerSeries ℚ)
    (hf0 : PowerSeries.coeff 0 f = 0)
    (hfc : ∀ n : ℕ, 1 ≤ n →
      PowerSeries.coeff n f = (8 * ((2 : ℚ) ^ n - 1) - n * ((n : ℚ) + 7)) / 2) :
    f * ((1 - PowerSeries.X) ^ 3 * (1 - 2 * PowerSeries.X)) =
      PowerSeries.X ^ 2 * (3 - 2 * PowerSeries.X) := by
  have hpoly : ((1 - PowerSeries.X) ^ 3 * (1 - 2 * PowerSeries.X) : PowerSeries ℚ) =
      1 - PowerSeries.C (5 : ℚ) * PowerSeries.X + PowerSeries.C (9 : ℚ) * PowerSeries.X ^ 2 -
      PowerSeries.C (7 : ℚ) * PowerSeries.X ^ 3 + PowerSeries.C (2 : ℚ) * PowerSeries.X ^ 4 := by
    simp only [map_ofNat]; ring
  rw [hpoly]
  ext n
  have hlhs : PowerSeries.coeff n (f * (1 - PowerSeries.C (5 : ℚ) * PowerSeries.X +
      PowerSeries.C (9 : ℚ) * PowerSeries.X ^ 2 - PowerSeries.C (7 : ℚ) * PowerSeries.X ^ 3 +
      PowerSeries.C (2 : ℚ) * PowerSeries.X ^ 4)) =
      PowerSeries.coeff n f -
      5 * (if 1 ≤ n then PowerSeries.coeff (n - 1) f else 0) +
      9 * (if 2 ≤ n then PowerSeries.coeff (n - 2) f else 0) -
      7 * (if 3 ≤ n then PowerSeries.coeff (n - 3) f else 0) +
      2 * (if 4 ≤ n then PowerSeries.coeff (n - 4) f else 0) := by
    rw [show f * (1 - PowerSeries.C (5 : ℚ) * PowerSeries.X +
          PowerSeries.C (9 : ℚ) * PowerSeries.X ^ 2 - PowerSeries.C (7 : ℚ) * PowerSeries.X ^ 3 +
          PowerSeries.C (2 : ℚ) * PowerSeries.X ^ 4) =
        f - PowerSeries.X ^ 1 * (PowerSeries.C 5 * f) +
        PowerSeries.X ^ 2 * (PowerSeries.C 9 * f) -
        PowerSeries.X ^ 3 * (PowerSeries.C 7 * f) +
        PowerSeries.X ^ 4 * (PowerSeries.C 2 * f) by ring]
    simp only [map_add, map_sub, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp [PowerSeries.coeff_C_mul]
  rw [hlhs]
  have hrhs_eq : (PowerSeries.X ^ 2 * (3 - 2 * PowerSeries.X) : PowerSeries ℚ) =
      PowerSeries.C 3 * PowerSeries.X ^ 2 - PowerSeries.C 2 * PowerSeries.X ^ 3 := by
    simp only [map_ofNat]; ring
  rw [hrhs_eq]
  match n with
  | 0 => simp [hf0]
  | 1 => norm_num [hf0, hfc 1 (by omega), PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  | 2 => norm_num [hf0, hfc 1 (by omega), hfc 2 (by omega), PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  | 3 => norm_num [hf0, hfc 1 (by omega), hfc 2 (by omega), hfc 3 (by omega), PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  | 4 => norm_num [hf0, hfc 1 (by omega), hfc 2 (by omega), hfc 3 (by omega), hfc 4 (by omega), PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  | m + 5 =>
    simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      show m + 5 ≠ 2 by omega, show m + 5 ≠ 3 by omega, ↓reduceIte, mul_zero, sub_self,
      show 1 ≤ m + 5 by omega, show 2 ≤ m + 5 by omega, show 3 ≤ m + 5 by omega,
      show 4 ≤ m + 5 by omega]
    have hrec := rec_of_closed (fun k => PowerSeries.coeff k f) hfc (m + 5) (by omega)
    linarith

private lemma parent_all :
    (gf * ((1 - PowerSeries.X) ^ 3 * (1 - 2 * PowerSeries.X)) =
        PowerSeries.X ^ 2 * (3 - 2 * PowerSeries.X)) ∧
      (∀ n : ℕ, 4 < n → (a n : ℚ) =
        5 * a (n - 1) - 9 * a (n - 2) + 7 * a (n - 3) - 2 * a (n - 4)) ∧
      (∀ n : ℕ, 1 ≤ n → (a n : ℚ) =
        (8 * ((2 : ℚ) ^ n - 1) - n * ((n : ℚ) + 7)) / 2) :=
  ⟨gf_of_closed gf (by simp [gf, a_zero]) (fun n hn => by simp [gf, parent_closed n hn]),
   rec_of_closed (fun k => (a k : ℚ)) parent_closed, parent_closed⟩

/-! ### Part 2: Bivariate e.g.f. functional equation of A277410 -/

private lemma exp2_apply_0 (n k : ℕ) : exp2 n k 0 = n := by simp [exp2]
private lemma exp2_apply_1 (n k : ℕ) : exp2 n k 1 = k := by simp [exp2]

private lemma fin2_eq_exp2 (e : Fin 2 →₀ ℕ) : e = exp2 (e 0) (e 1) := by
  ext i; fin_cases i <;> simp [exp2]

private lemma exp2_eq_iff {n1 k1 n2 k2 : ℕ} : exp2 n1 k1 = exp2 n2 k2 ↔ n1 = n2 ∧ k1 = k2 := by
  constructor
  · intro h; exact ⟨by simpa [exp2] using congrArg (· 0) h, by simpa [exp2] using congrArg (· 1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma exp2_zero : exp2 0 0 = 0 := by ext i; fin_cases i <;> simp [exp2]

private lemma intX_coeff (A : MvPowerSeries (Fin 2) ℚ) (n k : ℕ) :
    coeff (exp2 n k) (intX A) =
      if n = 0 then 0 else coeff (exp2 (n - 1) k) A / (n : ℚ) := by
  change intX A (exp2 n k) = _
  unfold intX
  rw [exp2_apply_0]
  split_ifs with h0
  · rfl
  · have hexp : exp2 n k - Finsupp.single (0 : Fin 2) 1 = exp2 (n - 1) k := by
      ext i; fin_cases i <;> simp [exp2]
    rw [hexp]

private lemma substVec_hasSubst (A : MvPowerSeries (Fin 2) ℚ) :
    HasSubst ![X 0 - X 1 * intX A, (X 1 : MvPowerSeries (Fin 2) ℚ)] := by
  refine hasSubst_of_constantCoeff_zero fun i => ?_
  fin_cases i
  · simp [map_sub, map_mul, constantCoeff_X]
  · simp [constantCoeff_X]

private lemma coeff_X1_mul_eq (f : MvPowerSeries (Fin 2) ℚ) (n k : ℕ) :
    coeff (exp2 n k) (X 1 * f) = if k = 0 then 0 else coeff (exp2 n (k - 1)) f := by
  rw [coeff_mul]
  cases k with
  | zero =>
    simp only [↓reduceIte]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hy : p.1 1 + p.2 1 = 0 := by
      simpa [exp2] using congrArg (· 1) (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
    have hp1 : p.1 ≠ Finsupp.single 1 1 := fun h => by
      have := congrArg (· 1) h; simp at this; omega
    simp [coeff_X, hp1]
  | succ k' =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Finset.sum_eq_single (exp2 0 1, exp2 n k')]
    · rw [show exp2 0 1 = Finsupp.single (1 : Fin 2) 1 by simp [exp2], coeff_X, if_pos rfl, one_mul]
    · intro p hp hne
      have hx : p.1 0 + p.2 0 = n := by
        simpa [exp2] using congrArg (· 0) (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
      have hy : p.1 1 + p.2 1 = k' + 1 := by
        simpa [exp2] using congrArg (· 1) (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
      have hp1 : p.1 ≠ Finsupp.single 1 1 := fun h => by
        apply hne
        refine Prod.ext (by rw [h]; ext i; fin_cases i <;> simp [exp2]) ?_
        rw [fin2_eq_exp2 p.2]
        have h0 : p.1 0 = 0 := by simpa using congrArg (· 0) h
        have h1 : p.1 1 = 1 := by simpa using congrArg (· 1) h
        rw [show p.2 0 = n by omega, show p.2 1 = k' by omega]
      simp [coeff_X, hp1]
    · intro h; exfalso; apply h
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by
        ext i; fin_cases i
        · change exp2 0 1 0 + exp2 n k' 0 = exp2 n (k' + 1) 0; simp [exp2]
        · change exp2 0 1 1 + exp2 n k' 1 = exp2 n (k' + 1) 1; simp [exp2]; omega)

private lemma u_coeff (A : MvPowerSeries (Fin 2) ℚ) (n k : ℕ) :
    coeff (exp2 n k) (X 0 - X 1 * intX A) =
      (if n = 1 ∧ k = 0 then 1 else 0) -
      (if k = 0 ∨ n = 0 then 0 else coeff (exp2 (n - 1) (k - 1)) A / (n : ℚ)) := by
  rw [map_sub, coeff_X, coeff_X1_mul_eq, intX_coeff]
  have hx : exp2 n k = Finsupp.single (0 : Fin 2) 1 ↔ n = 1 ∧ k = 0 := by
    rw [show Finsupp.single (0 : Fin 2) 1 = exp2 1 0 by simp [exp2], exp2_eq_iff]
  simp only [hx]
  by_cases hk : k = 0 <;> by_cases hn : n = 0 <;> simp [hk, hn]

private lemma coeff_pow_vanish_x (f : MvPowerSeries (Fin 2) ℚ)
    (hf0 : ∀ k : ℕ, coeff (exp2 0 k) f = 0) :
    ∀ d n k : ℕ, n < d → coeff (exp2 n k) (f ^ d) = 0 := by
  intro d
  induction d with
  | zero => intro n k h; omega
  | succ d ih =>
    intro n k h
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 0 + p.2 0 = n := by
      simpa [exp2] using congrArg (· 0) (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
    by_cases h1 : p.1 0 < d
    · rw [fin2_eq_exp2 p.1, ih (p.1 0) (p.1 1) h1, zero_mul]
    · have h2 : p.2 0 = 0 := by omega
      rw [fin2_eq_exp2 p.2, h2, hf0 (p.2 1), mul_zero]

private lemma coeff_mul_X1_pow (f : MvPowerSeries (Fin 2) ℚ) (d n k : ℕ) :
    coeff (exp2 n k) (f * X 1 ^ d) = if k < d then 0 else coeff (exp2 n (k - d)) f := by
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, show f * (X 1 ^ d * X 1) = X 1 * (f * X 1 ^ d) by ring, coeff_X1_mul_eq]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ih k']
      by_cases h : k' < d
      · simp [h, show k' + 1 < d + 1 by omega]
      · simp [h, show ¬ (k' + 1 < d + 1) by omega]

private lemma u_pow_congr (A B : MvPowerSeries (Fin 2) ℚ) (n : ℕ)
    (hAB : ∀ i < n, ∀ j : ℕ, coeff (exp2 i j) A = coeff (exp2 i j) B) :
    ∀ d m k : ℕ, m ≤ n →
      coeff (exp2 m k) ((X 0 - X 1 * intX A) ^ d) =
      coeff (exp2 m k) ((X 0 - X 1 * intX B) ^ d) := by
  intro d
  induction d with
  | zero => intro m k _; rfl
  | succ d ih =>
    intro m k hm
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hx : p.1 0 + p.2 0 = m := by
      simpa [exp2] using congrArg (· 0) (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
    rw [fin2_eq_exp2 p.1, fin2_eq_exp2 p.2, ih (p.1 0) (p.1 1) (by omega), u_coeff, u_coeff]
    by_cases h0 : p.2 1 = 0 ∨ p.2 0 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, hAB (p.2 0 - 1) (by omega) (p.2 1 - 1)]

private lemma coeff_u_pow_diag_gen (A : MvPowerSeries (Fin 2) ℚ)
    (hA0 : ∀ k : ℕ, coeff (exp2 0 k) A = 0) (d k : ℕ) :
    coeff (exp2 d k) ((X 0 - X 1 * intX A) ^ d) = if k = 0 then 1 else 0 := by
  induction d generalizing k with
  | zero =>
    simp only [pow_zero, coeff_one]
    simp [show (exp2 0 k = 0) ↔ k = 0 by rw [← exp2_zero, exp2_eq_iff]; simp]
  | succ d ih =>
    rw [pow_succ, coeff_mul]
    rw [Finset.sum_eq_single (exp2 d 0, exp2 1 k)]
    · rw [ih 0, if_pos rfl, one_mul, u_coeff]
      cases k with
      | zero => simp
      | succ k' => simp [hA0 k']
    · intro p hp hne
      have hx : p.1 0 + p.2 0 = d + 1 := by
        simpa [exp2] using congrArg (· 0) (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
      have hy : p.1 1 + p.2 1 = k := by
        simpa [exp2] using congrArg (· 1) (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
      by_cases h1 : p.1 0 < d
      · rw [fin2_eq_exp2 p.1, coeff_pow_vanish_x _ (fun j => by simp [u_coeff]) d _ _ h1, zero_mul]
      · by_cases h2 : p.2 0 = 0
        · rw [fin2_eq_exp2 p.2, h2, u_coeff]; simp
        · have h1e : p.1 0 = d := by omega
          have h2e : p.2 0 = 1 := by omega
          by_cases h4 : p.1 1 = 0
          · exfalso; apply hne
            exact Prod.ext (by rw [fin2_eq_exp2 p.1, h1e, h4])
              (by rw [fin2_eq_exp2 p.2, h2e]; congr 1; omega)
          · rw [fin2_eq_exp2 p.1, h1e, ih (p.1 1), if_neg h4, zero_mul]
    · intro h; exfalso; apply h
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by ext i; fin_cases i <;> simp [exp2])

private lemma coeff_subst_eq (A : MvPowerSeries (Fin 2) ℚ)
    (hA0 : ∀ k : ℕ, coeff (exp2 0 k) A = 0) (n k : ℕ) :
    coeff (exp2 n k) (A.subst ![X 0 - X 1 * intX A, X 1]) =
      coeff (exp2 n k) A +
      ∑ d1 ∈ Finset.range n, ∑ d2 ∈ Finset.range (k + 1),
        coeff (exp2 d1 d2) A * coeff (exp2 n (k - d2)) ((X 0 - X 1 * intX A) ^ d1) := by
  rw [coeff_subst (substVec_hasSubst A) A (exp2 n k)]
  set S : Finset (Fin 2 →₀ ℕ) :=
    (Finset.range (n + 1) ×ˢ Finset.range (k + 1)).image (fun p => exp2 p.1 p.2)
  have hprod_eq : ∀ d : Fin 2 →₀ ℕ,
      (d.prod fun s m => (![X 0 - X 1 * intX A, (X 1 : MvPowerSeries (Fin 2) ℚ)] s) ^ m) =
        (X 0 - X 1 * intX A) ^ d 0 * X 1 ^ d 1 := fun d => by
    rw [Finsupp.prod_of_support_subset d (Finset.subset_univ d.support) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_two]
    rfl
  rw [finsum_eq_sum_of_support_subset _ (s := S) (fun d hd => by
    simp only [Function.mem_support, ne_eq, smul_eq_mul] at hd
    rw [hprod_eq d, coeff_mul_X1_pow] at hd
    have hd2 : d 1 ≤ k := by
      by_contra hgt; push Not at hgt; simp [hgt] at hd
    have hd1 : d 0 ≤ n := by
      by_contra hgt; push Not at hgt
      simp only [show ¬ k < d 1 by omega, ↓reduceIte] at hd
      rw [coeff_pow_vanish_x _ (fun j => by simp [u_coeff]) (d 0) n (k - d 1) hgt, mul_zero] at hd
      exact hd rfl
    exact Finset.mem_image.mpr ⟨(d 0, d 1),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
      (fin2_eq_exp2 d).symm⟩)]
  rw [Finset.sum_image (fun p1 _ p2 _ h => by
    have := exp2_eq_iff.mp h; exact Prod.ext this.1 this.2), Finset.sum_product]
  rw [Finset.sum_range_succ]
  have htop : ∑ d2 ∈ Finset.range (k + 1),
      coeff (exp2 n d2) A • coeff (exp2 n k)
        ((exp2 n d2).prod fun s m => (![X 0 - X 1 * intX A, (X 1 : MvPowerSeries (Fin 2) ℚ)] s) ^ m) =
      coeff (exp2 n k) A := by
    rw [Finset.sum_eq_single k]
    · rw [hprod_eq, exp2_apply_0, exp2_apply_1, coeff_mul_X1_pow,
        if_neg (lt_irrefl k), Nat.sub_self, coeff_u_pow_diag_gen A hA0 n 0, if_pos rfl,
        smul_eq_mul, mul_one]
    · intro d2 hd2 hne
      rw [Finset.mem_range] at hd2
      rw [hprod_eq, exp2_apply_0, exp2_apply_1, coeff_mul_X1_pow,
        if_neg (by omega), coeff_u_pow_diag_gen A hA0 n (k - d2),
        if_neg (by omega), smul_eq_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [htop, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 hd2 => ?_
  rw [Finset.mem_range] at hd2
  rw [hprod_eq, exp2_apply_0, exp2_apply_1, coeff_mul_X1_pow, if_neg (by omega), smul_eq_mul]

private lemma coeff_subst_zero_eq (A : MvPowerSeries (Fin 2) ℚ) (k : ℕ) :
    coeff (exp2 0 k) (A.subst ![X 0 - X 1 * intX A, X 1]) = coeff (exp2 0 k) A := by
  rw [coeff_subst (substVec_hasSubst A) A (exp2 0 k)]
  have hprod_eq : ∀ d : Fin 2 →₀ ℕ,
      (d.prod fun s m => (![X 0 - X 1 * intX A, (X 1 : MvPowerSeries (Fin 2) ℚ)] s) ^ m) =
        (X 0 - X 1 * intX A) ^ d 0 * X 1 ^ d 1 := fun d => by
    rw [Finsupp.prod_of_support_subset d (Finset.subset_univ d.support) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_two]
    rfl
  rw [finsum_eq_single _ (exp2 0 k)]
  · rw [hprod_eq, exp2_apply_0, exp2_apply_1, pow_zero, coeff_mul_X1_pow,
      if_neg (lt_irrefl k), Nat.sub_self, coeff_one, if_pos exp2_zero, smul_eq_mul, mul_one]
  · intro d hne
    rw [hprod_eq, coeff_mul_X1_pow]
    by_cases h1 : 0 < d 0
    · simp only [smul_eq_mul]
      split_ifs
      · simp
      · rw [coeff_pow_vanish_x _ (fun j => by simp [u_coeff]) (d 0) 0 (k - d 1) h1, mul_zero]
    · have hd0 : d 0 = 0 := by omega
      have hd1 : d 1 ≠ k := fun h => hne (by rw [fin2_eq_exp2 d, hd0, h])
      simp only [hd0, pow_zero, smul_eq_mul]
      split_ifs with hlt
      · simp
      · have hne' : exp2 0 (k - d 1) ≠ 0 := fun h => by
          have := congrArg (· 1) h; simp [exp2] at this; omega
        rw [coeff_one, if_neg hne', mul_zero]

private lemma rhs_coeff (A : MvPowerSeries (Fin 2) ℚ) (n k : ℕ) :
    coeff (exp2 n k) (X 0 + (1 - X 1) * intX A) =
      (if n = 1 ∧ k = 0 then 1 else 0) +
      (if n = 0 then 0 else coeff (exp2 (n - 1) k) A / (n : ℚ)) -
      (if k = 0 ∨ n = 0 then 0 else coeff (exp2 (n - 1) (k - 1)) A / (n : ℚ)) := by
  rw [show X 0 + (1 - X 1) * intX A = X 0 + intX A - X 1 * intX A by ring,
    map_sub, map_add, coeff_X, intX_coeff, coeff_X1_mul_eq, intX_coeff]
  have hx : exp2 n k = Finsupp.single (0 : Fin 2) 1 ↔ n = 1 ∧ k = 0 := by
    rw [show Finsupp.single (0 : Fin 2) 1 = exp2 1 0 by simp [exp2], exp2_eq_iff]
  simp only [hx]
  by_cases hk : k = 0 <;> by_cases hn : n = 0 <;> simp [hk, hn]

private lemma A_coeff_x0 (A : MvPowerSeries (Fin 2) ℚ) (hA : IsA277410 A) (k : ℕ) :
    coeff (exp2 0 k) A = 0 := by
  have hc := congrArg (coeff (exp2 0 k)) hA
  rw [coeff_subst_zero_eq, rhs_coeff] at hc
  simpa using hc

private noncomputable def aFn : ℕ → ℕ → ℚ
  | 0, _ => 0
  | n + 1, k =>
    let prev : MvPowerSeries (Fin 2) ℚ := fun e =>
      if e 0 < n + 1 then aFn (e 0) (e 1) else 0
    coeff (exp2 (n + 1) k) (X 0 + (1 - X 1) * intX prev) -
      ∑ d1 ∈ Finset.range (n + 1), ∑ d2 ∈ Finset.range (k + 1),
        prev (exp2 d1 d2) * coeff (exp2 (n + 1) (k - d2)) ((X 0 - X 1 * intX prev) ^ d1)
termination_by n _ => n

private lemma exists_unique_A277410 : ∃! A : MvPowerSeries (Fin 2) ℚ, IsA277410 A := by
  let A0 : MvPowerSeries (Fin 2) ℚ := fun e => aFn (e 0) (e 1)
  have hA0_0 : ∀ k : ℕ, coeff (exp2 0 k) A0 = 0 := fun k => by
    change aFn (exp2 0 k 0) (exp2 0 k 1) = 0
    rw [exp2_apply_0, aFn]
  have hA0_sol : IsA277410 A0 := by
    ext e
    rw [fin2_eq_exp2 e]
    cases hn : e 0 with
    | zero =>
      rw [coeff_subst_zero_eq, rhs_coeff, hA0_0]
      simp
    | succ m =>
      rw [coeff_subst_eq A0 hA0_0 (m + 1) (e 1)]
      let prev : MvPowerSeries (Fin 2) ℚ := fun e' =>
        if h : e' 0 < m + 1 then aFn (e' 0) (e' 1) else 0
      have hagree : ∀ i < m + 1, ∀ j : ℕ, coeff (exp2 i j) A0 = coeff (exp2 i j) prev :=
        fun i hi j => by
          change aFn (exp2 i j 0) (exp2 i j 1) =
            if h : exp2 i j 0 < m + 1 then aFn (exp2 i j 0) (exp2 i j 1) else 0
          simp [exp2_apply_0, hi]
      have hdef : coeff (exp2 (m + 1) (e 1)) A0 =
          coeff (exp2 (m + 1) (e 1)) (X 0 + (1 - X 1) * intX prev) -
          ∑ d1 ∈ Finset.range (m + 1), ∑ d2 ∈ Finset.range (e 1 + 1),
            prev (exp2 d1 d2) * coeff (exp2 (m + 1) (e 1 - d2)) ((X 0 - X 1 * intX prev) ^ d1) := by
        change aFn (exp2 (m + 1) (e 1) 0) (exp2 (m + 1) (e 1) 1) = _
        rw [exp2_apply_0, exp2_apply_1, aFn]
        rfl
      have hrhs_eq : coeff (exp2 (m + 1) (e 1)) (X 0 + (1 - X 1) * intX prev) =
          coeff (exp2 (m + 1) (e 1)) (X 0 + (1 - X 1) * intX A0) := by
        rw [rhs_coeff, rhs_coeff]
        simp only [Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte,
          hagree m (by omega)]
      have hsum_eq :
          ∑ d1 ∈ Finset.range (m + 1), ∑ d2 ∈ Finset.range (e 1 + 1),
            coeff (exp2 d1 d2) A0 * coeff (exp2 (m + 1) (e 1 - d2)) ((X 0 - X 1 * intX A0) ^ d1) =
          ∑ d1 ∈ Finset.range (m + 1), ∑ d2 ∈ Finset.range (e 1 + 1),
            prev (exp2 d1 d2) * coeff (exp2 (m + 1) (e 1 - d2)) ((X 0 - X 1 * intX prev) ^ d1) := by
        refine Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 _ => ?_
        rw [Finset.mem_range] at hd1
        rw [hagree d1 hd1 d2, u_pow_congr A0 prev (m + 1) hagree d1 (m + 1) (e 1 - d2) le_rfl]
        rfl
      linarith
  refine ⟨A0, hA0_sol, fun B hB => ?_⟩
  have hB0 : ∀ k : ℕ, coeff (exp2 0 k) B = 0 := A_coeff_x0 B hB
  have hEq : ∀ n k : ℕ, coeff (exp2 n k) B = coeff (exp2 n k) A0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro k
      cases n with
      | zero => rw [hB0 k, hA0_0 k]
      | succ m =>
        have hBe := congrArg (coeff (exp2 (m + 1) k)) hB
        have hAe := congrArg (coeff (exp2 (m + 1) k)) hA0_sol
        rw [coeff_subst_eq B hB0 (m + 1) k, rhs_coeff] at hBe
        rw [coeff_subst_eq A0 hA0_0 (m + 1) k, rhs_coeff] at hAe
        have hagree : ∀ i < m + 1, ∀ j : ℕ, coeff (exp2 i j) B = coeff (exp2 i j) A0 :=
          fun i hi j => ih i hi j
        have hsum :
            ∑ d1 ∈ Finset.range (m + 1), ∑ d2 ∈ Finset.range (k + 1),
              coeff (exp2 d1 d2) B * coeff (exp2 (m + 1) (k - d2)) ((X 0 - X 1 * intX B) ^ d1) =
            ∑ d1 ∈ Finset.range (m + 1), ∑ d2 ∈ Finset.range (k + 1),
              coeff (exp2 d1 d2) A0 * coeff (exp2 (m + 1) (k - d2)) ((X 0 - X 1 * intX A0) ^ d1) := by
          refine Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 _ => ?_
          rw [Finset.mem_range] at hd1
          rw [ih d1 hd1 d2, u_pow_congr B A0 (m + 1) hagree d1 (m + 1) (k - d2) le_rfl]
        simp only [Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte,
          ih m (by omega)] at hBe hAe
        linarith
  ext e
  rw [fin2_eq_exp2 e]
  exact hEq (e 0) (e 1)

/-! ### Part 3: Triangle support, column 0, column 1 = `a n`, and Barker's conjectures -/

private lemma coeff_u_pow_k0 (A : MvPowerSeries (Fin 2) ℚ) (d n : ℕ) :
    coeff (exp2 n 0) ((X 0 - X 1 * intX A) ^ d) = if n = d then 1 else 0 := by
  induction d generalizing n with
  | zero =>
    simp only [pow_zero, coeff_one]
    simp [show (exp2 n 0 = 0) ↔ n = 0 by rw [← exp2_zero, exp2_eq_iff]; simp]
  | succ d ih =>
    rw [pow_succ, coeff_mul]
    by_cases hn : n = d + 1
    · subst hn
      rw [Finset.sum_eq_single (exp2 d 0, exp2 1 0)]
      · rw [ih d, if_pos rfl, one_mul, u_coeff]; simp
      · intro p hp hne
        have hx : p.1 0 + p.2 0 = d + 1 := by
          simpa [exp2] using congrArg (· 0) (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
        have hy : p.1 1 + p.2 1 = 0 := by
          simpa [exp2] using congrArg (· 1) (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
        rw [fin2_eq_exp2 p.1, fin2_eq_exp2 p.2,
          show p.1 1 = 0 by omega, show p.2 1 = 0 by omega, ih (p.1 0), u_coeff]
        by_cases h1 : p.1 0 = d
        · exfalso; apply hne
          exact Prod.ext (by rw [fin2_eq_exp2 p.1, h1, show p.1 1 = 0 by omega])
            (by rw [fin2_eq_exp2 p.2, show p.2 0 = 1 by omega, show p.2 1 = 0 by omega])
        · simp [h1]
      · intro h; exfalso; apply h
        exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by ext i; fin_cases i <;> simp [exp2])
    · rw [if_neg hn]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hx : p.1 0 + p.2 0 = n := by
        simpa [exp2] using congrArg (· 0) (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
      have hy : p.1 1 + p.2 1 = 0 := by
        simpa [exp2] using congrArg (· 1) (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
      rw [fin2_eq_exp2 p.1, fin2_eq_exp2 p.2,
        show p.1 1 = 0 by omega, show p.2 1 = 0 by omega, ih (p.1 0), u_coeff]
      by_cases h1 : p.1 0 = d
      · have h2 : p.2 0 ≠ 1 := by omega
        simp [h1, h2]
      · simp [h1]

private lemma A_coeff_k0 (A : MvPowerSeries (Fin 2) ℚ) (hA : IsA277410 A) (n : ℕ) :
    coeff (exp2 n 0) A = if n = 0 then 0 else (n.factorial : ℚ)⁻¹ := by
  have hA0 := A_coeff_x0 A hA
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa using hA0 0
    | succ m =>
      have hc := congrArg (coeff (exp2 (m + 1) 0)) hA
      rw [coeff_subst_eq A hA0 (m + 1) 0, rhs_coeff] at hc
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
        Nat.add_one_ne_zero, Nat.add_sub_cancel, ↓reduceIte, true_or, sub_zero] at hc
      have hsum0 : ∑ d1 ∈ Finset.range (m + 1),
          coeff (exp2 d1 0) A * coeff (exp2 (m + 1) 0) ((X 0 - X 1 * intX A) ^ d1) = 0 :=
        Finset.sum_eq_zero fun d1 hd1 => by
          rw [Finset.mem_range] at hd1
          rw [coeff_u_pow_k0, if_neg (by omega), mul_zero]
      rw [hsum0, add_zero] at hc
      rw [hc]
      cases m with
      | zero => simp [hA0 0]
      | succ m' =>
        have hfac : ((m' + 1 + 1).factorial : ℚ) =
            ((m' + 1 + 1 : ℕ) : ℚ) * ((m' + 1).factorial : ℚ) := by
          exact_mod_cast Nat.factorial_succ (m' + 1)
        rw [ih (m' + 1) (by omega), if_neg (Nat.add_one_ne_zero m'), hfac]
        have hm' : ((m' + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hf : ((m' + 1).factorial : ℚ) ≠ 0 := by positivity
        simp only [Nat.add_one_ne_zero, ↓reduceIte, show m' + 1 + 1 ≠ 1 by omega, false_and, zero_add]
        field_simp [hm', hf]

private lemma A_coeff_tri (A : MvPowerSeries (Fin 2) ℚ) (hA : IsA277410 A) :
    ∀ n k : ℕ, (n = 0 ∨ n ≤ k) → coeff (exp2 n k) A = 0 := by
  have hA0 := A_coeff_x0 A hA
  have hvan_u : ∀ (N d i j : ℕ),
      (∀ n k : ℕ, n < N → (n = 0 ∨ n ≤ k) → coeff (exp2 n k) A = 0) →
      i ≤ N → i < d + j →
      coeff (exp2 i j) ((X 0 - X 1 * intX A) ^ d) = 0 := by
    intro N d
    induction d with
    | zero =>
      intro i j _ _ hlt
      simp only [pow_zero, coeff_one]
      have hne : exp2 i j ≠ 0 := fun h => by
        have := congrArg (· 1) h; simp [exp2] at this; omega
      rw [if_neg hne]
    | succ d ih =>
      intro i j hhyp hi hlt
      rw [pow_succ, coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hx : p.1 0 + p.2 0 = i := by
        simpa [exp2] using congrArg (· 0) (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
      have hy : p.1 1 + p.2 1 = j := by
        simpa [exp2] using congrArg (· 1) (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
      by_cases h1 : p.1 0 < d + p.1 1
      · rw [fin2_eq_exp2 p.1, ih (p.1 0) (p.1 1) hhyp (by omega) h1, zero_mul]
      · have h2 : p.2 0 < 1 + p.2 1 := by omega
        have hu := u_coeff A (p.2 0) (p.2 1)
        rw [← fin2_eq_exp2 p.2] at hu
        rw [hu]
        by_cases hcond : p.2 0 = 1 ∧ p.2 1 = 0
        · omega
        · rw [if_neg hcond, zero_sub, mul_neg, neg_eq_zero]
          by_cases hz : p.2 1 = 0 ∨ p.2 0 = 0
          · simp [hz]
          · rw [if_neg hz, hhyp (p.2 0 - 1) (p.2 1 - 1) (by omega) (Or.inr (by omega)), zero_div, mul_zero]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k hnk
    cases n with
    | zero => exact hA0 k
    | succ m =>
      have hk : m + 1 ≤ k := hnk.resolve_left (Nat.add_one_ne_zero m)
      have hc := congrArg (coeff (exp2 (m + 1) k)) hA
      rw [coeff_subst_eq A hA0 (m + 1) k, rhs_coeff] at hc
      have hsum : ∑ d1 ∈ Finset.range (m + 1), ∑ d2 ∈ Finset.range (k + 1),
          coeff (exp2 d1 d2) A * coeff (exp2 (m + 1) (k - d2)) ((X 0 - X 1 * intX A) ^ d1) = 0 :=
        Finset.sum_eq_zero fun d1 hd1 => Finset.sum_eq_zero fun d2 hd2 => by
          rw [Finset.mem_range] at hd1 hd2
          by_cases htri : d1 = 0 ∨ d1 ≤ d2
          · rw [ih d1 hd1 d2 htri, zero_mul]
          · rw [hvan_u (m + 1) d1 (m + 1) (k - d2) (fun n' k' hn' => ih n' hn' k') le_rfl (by omega), mul_zero]
      rw [hsum, add_zero] at hc
      have hr : coeff (exp2 m k) A = 0 := ih m (by omega) k (Or.inr (by omega))
      have hr' : coeff (exp2 m (k - 1)) A = 0 := ih m (by omega) (k - 1) (Or.inr (by omega))
      rw [hc]
      simp [hr, hr']
      omega

private lemma coeff_u_pow_k1 (A : MvPowerSeries (Fin 2) ℚ)
    (hA0 : coeff (exp2 0 0) A = 0) (d n : ℕ) :
    coeff (exp2 n 1) ((X 0 - X 1 * intX A) ^ d) =
      if d ≤ n ∧ 1 ≤ d then
        -(d : ℚ) * (if n - d = 0 then 0 else coeff (exp2 (n - d) 0) A / ((n - d + 1 : ℕ) : ℚ))
      else 0 := by
  induction d generalizing n with
  | zero =>
    simp only [pow_zero, coeff_one, Nat.not_le_of_gt Nat.zero_lt_one, and_false, ↓reduceIte]
    exact if_neg (fun h => by have := congrArg (· 1) h; simp [exp2] at this)
  | succ d ih =>
    rw [pow_succ, coeff_mul]
    have hsplit : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal (exp2 n 1),
        coeff p.1 ((X 0 - X 1 * intX A) ^ d) * coeff p.2 (X 0 - X 1 * intX A) =
        (if p = (exp2 (n - 1) 1, exp2 1 0) ∧ 1 ≤ n then
          coeff (exp2 (n - 1) 1) ((X 0 - X 1 * intX A) ^ d) else 0) +
        (if p = (exp2 d 0, exp2 (n - d) 1) ∧ d ≤ n then
          -(if n - d = 0 then 0 else coeff (exp2 (n - d - 1) 0) A / ((n - d : ℕ) : ℚ)) else 0) :=
      fun p hp => by
        have hx : p.1 0 + p.2 0 = n := by
          simpa [exp2] using congrArg (· 0) (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
        have hy : p.1 1 + p.2 1 = 1 := by
          simpa [exp2] using congrArg (· 1) (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
        have hcases : (p.1 1 = 1 ∧ p.2 1 = 0) ∨ (p.1 1 = 0 ∧ p.2 1 = 1) := by omega
        rcases hcases with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
        · have he1 : p.1 = exp2 (p.1 0) 1 := by conv_lhs => rw [fin2_eq_exp2 p.1, hy1]
          have he2 : p.2 = exp2 (p.2 0) 0 := by conv_lhs => rw [fin2_eq_exp2 p.2, hy2]
          have hnot2 : ¬ (p = (exp2 d 0, exp2 (n - d) 1) ∧ d ≤ n) := fun ⟨h, _⟩ => by
            have := congrArg (· 1) (congrArg Prod.fst h); simp [exp2, hy1] at this
          rw [if_neg hnot2, add_zero]
          by_cases hp2 : p.2 0 = 1
          · have hp1 : p.1 0 = n - 1 := by omega
            have hpe : p = (exp2 (n - 1) 1, exp2 1 0) ∧ 1 ≤ n :=
              ⟨Prod.ext (by rw [he1, hp1]) (by rw [he2, hp2]), by omega⟩
            rw [if_pos hpe, he1, he2, hp1, hp2, u_coeff]; simp
          · have hne : ¬ (p = (exp2 (n - 1) 1, exp2 1 0) ∧ 1 ≤ n) := fun ⟨h, _⟩ => by
              have := congrArg (· 0) (congrArg Prod.snd h); simp [exp2] at this; exact hp2 this
            rw [if_neg hne, he1, he2, u_coeff]; simp [hp2]
        · have he1 : p.1 = exp2 (p.1 0) 0 := by conv_lhs => rw [fin2_eq_exp2 p.1, hy1]
          have he2 : p.2 = exp2 (p.2 0) 1 := by conv_lhs => rw [fin2_eq_exp2 p.2, hy2]
          have hnot1 : ¬ (p = (exp2 (n - 1) 1, exp2 1 0) ∧ 1 ≤ n) := fun ⟨h, _⟩ => by
            have := congrArg (· 1) (congrArg Prod.fst h); simp [exp2, hy1] at this
          rw [if_neg hnot1, zero_add]
          by_cases hp1 : p.1 0 = d
          · have hp2 : p.2 0 = n - d := by omega
            have hpe : p = (exp2 d 0, exp2 (n - d) 1) ∧ d ≤ n :=
              ⟨Prod.ext (by rw [he1, hp1]) (by rw [he2, hp2]), by omega⟩
            rw [if_pos hpe, he1, he2, hp1, hp2, coeff_u_pow_k0, if_pos rfl, one_mul, u_coeff]
            simp
          · have hne : ¬ (p = (exp2 d 0, exp2 (n - d) 1) ∧ d ≤ n) := fun ⟨h, _⟩ => by
              have := congrArg (· 0) (congrArg Prod.fst h); simp [exp2] at this; exact hp1 this
            rw [if_neg hne, he1, coeff_u_pow_k0, if_neg hp1, zero_mul]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hsum1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (exp2 n 1),
        (if p = (exp2 (n - 1) 1, exp2 1 0) ∧ 1 ≤ n then
          coeff (exp2 (n - 1) 1) ((X 0 - X 1 * intX A) ^ d) else 0) =
        if 1 ≤ n then coeff (exp2 (n - 1) 1) ((X 0 - X 1 * intX A) ^ d) else 0 := by
      by_cases hn1 : 1 ≤ n
      · simp only [hn1, and_true, ↓reduceIte]
        rw [Finset.sum_eq_single (exp2 (n - 1) 1, exp2 1 0)]
        · simp
        · intro p _ hne; exact if_neg hne
        · intro h; exfalso; apply h
          exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by
            ext i; fin_cases i
            · change exp2 (n - 1) 1 0 + exp2 1 0 0 = exp2 n 1 0; simp [exp2]; omega
            · change exp2 (n - 1) 1 1 + exp2 1 0 1 = exp2 n 1 1; simp [exp2])
      · simp [hn1]
    have hsum2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (exp2 n 1),
        (if p = (exp2 d 0, exp2 (n - d) 1) ∧ d ≤ n then
          -(if n - d = 0 then 0 else coeff (exp2 (n - d - 1) 0) A / ((n - d : ℕ) : ℚ)) else 0) =
        if d ≤ n then
          -(if n - d = 0 then 0 else coeff (exp2 (n - d - 1) 0) A / ((n - d : ℕ) : ℚ)) else 0 := by
      by_cases hdn : d ≤ n
      · simp only [hdn, and_true, ↓reduceIte]
        rw [Finset.sum_eq_single (exp2 d 0, exp2 (n - d) 1)]
        · simp
        · intro p _ hne; exact if_neg hne
        · intro h; exfalso; apply h
          exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by
            ext i; fin_cases i
            · change exp2 d 0 0 + exp2 (n - d) 1 0 = exp2 n 1 0; simp [exp2]; omega
            · change exp2 d 0 1 + exp2 (n - d) 1 1 = exp2 n 1 1; simp [exp2])
      · simp [hdn]
    rw [hsum1, hsum2]
    by_cases hle : d + 1 ≤ n
    · have h1 : 1 ≤ n := by omega
      have hdn : d ≤ n := by omega
      have hnd0 : n - d ≠ 0 := by omega
      have hnd_eq : n - d - 1 = n - (d + 1) := by omega
      have hnd_add : n - (d + 1) + 1 = n - d := by omega
      simp only [hle, h1, hdn, hnd0, le_add_iff_nonneg_left, Nat.zero_le,
        and_self, ↓reduceIte, ih (n - 1), hnd_eq, hnd_add]
      cases d with
      | zero =>
        by_cases hn1 : n - 1 = 0 <;> simp [hn1, hA0]
      | succ d' =>
        have h' : d' + 1 ≤ n - 1 := by omega
        have h'' : n - 1 - (d' + 1) = n - (d' + 1 + 1) := by omega
        simp only [h', le_add_iff_nonneg_left, Nat.zero_le, and_self, ↓reduceIte, h'']
        by_cases h0 : n - (d' + 1 + 1) = 0
        · simp [h0, hA0]
        · simp only [h0, ↓reduceIte, show n - (d' + 1 + 1) + 1 = n - (d' + 1) by omega]
          push_cast; ring
    · simp only [hle, false_and, ↓reduceIte]
      by_cases hdn : d = n
      · subst hdn; simp [ih (d - 1)]
      · have hgt : n < d := by omega
        simp [show ¬ d ≤ n by omega, show ¬ d ≤ n - 1 by omega, ih (n - 1)]

private lemma A_col1_eq_linear (A : MvPowerSeries (Fin 2) ℚ) (hA : IsA277410 A) :
    ∀ n : ℕ, T A n 1 = (linear n : ℚ) := by
  have hA0 := A_coeff_x0 A hA
  have hk0 := A_coeff_k0 A hA
  have htri := A_coeff_tri A hA
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [T, hA0 1, linear]
    | succ m =>
      cases m with
      | zero =>
        simp [T, htri 1 1 (Or.inr le_rfl), linear, productTerm, base, Finset.sum_range_succ]
      | succ k =>
        -- m + 1 = k + 2 >= 2
        have hc := congrArg (coeff (exp2 (k + 2) 1)) hA
        rw [coeff_subst_eq A hA0 (k + 2) 1, rhs_coeff] at hc
        simp only [Nat.add_one_ne_zero, one_ne_zero, false_or,
          show k + 2 ≠ 1 by omega, false_and, zero_add, ↓reduceIte,
          show k + 2 - 1 = k + 1 by omega,
          Finset.sum_range_succ (n := 1), Finset.sum_range_one, Nat.sub_zero, Nat.sub_self] at hc
        have hsum_d2_1 : ∑ d1 ∈ Finset.range (k + 2),
            coeff (exp2 d1 1) A * coeff (exp2 (k + 2) 0) ((X 0 - X 1 * intX A) ^ d1) = 0 :=
          Finset.sum_eq_zero fun d1 hd1 => by
            rw [Finset.mem_range] at hd1
            rw [coeff_u_pow_k0, if_neg (by omega), mul_zero]
        have hsum_d2_0 : ∑ d1 ∈ Finset.range (k + 2),
            coeff (exp2 d1 0) A * coeff (exp2 (k + 2) 1) ((X 0 - X 1 * intX A) ^ d1) =
            -((k + 1).factorial : ℚ)⁻¹ / ((k + 2 : ℕ) : ℚ) -
            ∑ i ∈ Finset.range k, ((i + 2 : ℕ) : ℚ) *
              ((i + 2).factorial : ℚ)⁻¹ * ((k + 1 - i).factorial : ℚ)⁻¹ := by
          rw [show Finset.range (k + 2) = {0, 1} ∪ (Finset.range k).image (· + 2) by
            ext x
            simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_image]
            constructor
            · intro hx
              by_cases h0 : x = 0
              · exact Or.inl (Or.inl h0)
              · by_cases h1 : x = 1
                · exact Or.inl (Or.inr h1)
                · exact Or.inr ⟨x - 2, by omega, by omega⟩
            · rintro ((rfl | rfl) | ⟨a, ha, rfl⟩) <;> omega]
          rw [Finset.sum_union (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
            Finset.sum_image (fun a _ b _ h => by omega)]
          rw [hA0 0, zero_mul, zero_add]
          have hd1_1 : coeff (exp2 1 0) A * coeff (exp2 (k + 2) 1) ((X 0 - X 1 * intX A) ^ 1) =
              -((k + 1).factorial : ℚ)⁻¹ / ((k + 2 : ℕ) : ℚ) := by
            rw [hk0 1, coeff_u_pow_k1 A (hA0 0)]
            simp only [one_ne_zero, ↓reduceIte, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
              show 1 ≤ k + 2 by omega, le_rfl, and_self, show k + 2 - 1 = k + 1 by omega,
              Nat.add_one_ne_zero, hk0 (k + 1), show k + 1 + 1 = k + 2 by omega]
            ring
          rw [hd1_1]
          have htail : ∑ i ∈ Finset.range k,
              coeff (exp2 (i + 2) 0) A * coeff (exp2 (k + 2) 1) ((X 0 - X 1 * intX A) ^ (i + 2)) =
              -∑ i ∈ Finset.range k, ((i + 2 : ℕ) : ℚ) *
                ((i + 2).factorial : ℚ)⁻¹ * ((k + 1 - i).factorial : ℚ)⁻¹ := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_range] at hi
            rw [hk0 (i + 2), coeff_u_pow_k1 A (hA0 0), if_neg (Nat.add_one_ne_zero _),
              if_pos ⟨by omega, by omega⟩, if_neg (by omega), hk0 (k + 2 - (i + 2)),
              if_neg (by omega)]
            have hsub : k + 2 - (i + 2) + 1 = k + 1 - i := by omega
            rw [hsub, show ((k + 1 - i).factorial : ℚ) =
              ((k + 1 - i : ℕ) : ℚ) * ((k - i).factorial : ℚ) by
                have := Nat.factorial_succ (k - i)
                rw [show k - i + 1 = k + 1 - i by omega] at this
                exact_mod_cast this]
            rw [show k + 2 - (i + 2) = k - i by omega]
            have h1 : ((k + 1 - i : ℕ) : ℚ) ≠ 0 := by
              exact_mod_cast (show k + 1 - i ≠ 0 by omega)
            have h2 : ((k - i).factorial : ℚ) ≠ 0 := by positivity
            have h3 : ((i + 2).factorial : ℚ) ≠ 0 := by positivity
            field_simp [h1, h2, h3]
          rw [htail]; ring
        have hstep : coeff (exp2 (k + 2) 1) A =
            coeff (exp2 (k + 1) 1) A / ((k + 2 : ℕ) : ℚ) +
            ∑ i ∈ Finset.range k, ((i + 2 : ℕ) : ℚ) *
              ((i + 2).factorial : ℚ)⁻¹ * ((k + 1 - i).factorial : ℚ)⁻¹ := by
          rw [Finset.sum_add_distrib] at hc
          rw [hsum_d2_0, hsum_d2_1, add_zero, hk0 (k + 1), if_neg (Nat.add_one_ne_zero k), neg_div] at hc
          linarith
        unfold T
        rw [hstep, mul_add, show ((k + 2).factorial : ℚ) = ((k + 2 : ℕ) : ℚ) * ((k + 1).factorial : ℚ) by
          exact_mod_cast Nat.factorial_succ (k + 1)]
        have hk2 : ((k + 2 : ℕ) : ℚ) ≠ 0 := by positivity
        have hprev : ((k + 1).factorial : ℚ) * coeff (exp2 (k + 1) 1) A = (linear (k + 1) : ℚ) :=
          ih (k + 1) (by omega)
        have hterm1 : ((k + 2 : ℕ) : ℚ) * ((k + 1).factorial : ℚ) *
            (coeff (exp2 (k + 1) 1) A / ((k + 2 : ℕ) : ℚ)) = (linear (k + 1) : ℚ) := by
          calc ((k + 2 : ℕ) : ℚ) * ((k + 1).factorial : ℚ) *
                (coeff (exp2 (k + 1) 1) A / ((k + 2 : ℕ) : ℚ))
              = ((k + 1).factorial : ℚ) * coeff (exp2 (k + 1) 1) A := by field_simp [hk2]
            _ = (linear (k + 1) : ℚ) := hprev
        rw [hterm1]
        have hlin : (linear (k + 2) : ℚ) =
            (linear (k + 1) : ℚ) + ∑ j ∈ Finset.range (k + 3), (productTerm (k + 2) j : ℚ) := by
          change ((linear (k + 1) + ∑ j ∈ Finset.range (k + 3), productTerm (k + 2) j : ℕ) : ℚ) = _
          push_cast; rfl
        rw [hlin]
        congr 1
        rw [Finset.mul_sum]
        have hsum_rhs : ∑ j ∈ Finset.range (k + 3), (productTerm (k + 2) j : ℚ) =
            ∑ i ∈ Finset.range k, ((k + 2).choose (k + 1 - i) : ℚ) := by
          have h1 : ∑ j ∈ Finset.range (k + 3), (productTerm (k + 2) j : ℚ) =
              ∑ i ∈ Finset.range k, ((k + 2).choose (i + 2) : ℚ) := by
            rw [show Finset.range (k + 3) = {0, 1, k + 2} ∪ (Finset.range k).image (· + 2) by
              ext x
              simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
                Finset.mem_singleton, Finset.mem_image]
              constructor
              · intro hx
                by_cases h0 : x = 0
                · exact Or.inl (Or.inl h0)
                · by_cases h1 : x = 1
                  · exact Or.inl (Or.inr (Or.inl h1))
                  · by_cases ht : x = k + 2
                    · exact Or.inl (Or.inr (Or.inr ht))
                    · exact Or.inr ⟨x - 2, by omega, by omega⟩
              · rintro ((rfl | rfl | rfl) | ⟨a, ha, rfl⟩) <;> omega]
            rw [Finset.sum_union (by
                  rw [Finset.disjoint_left]
                  intro x hx1 hx2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
                  simp only [Finset.mem_image, Finset.mem_range] at hx2
                  rcases hx2 with ⟨a, ha, rfl⟩
                  omega),
              Finset.sum_insert (by simp),
              Finset.sum_insert (by simp),
              Finset.sum_singleton,
              Finset.sum_image (fun a _ b _ h => by omega)]
            have hpt0 : (productTerm (k + 2) 0 : ℚ) = 0 := by simp [productTerm, base_eq]
            have hpt1 : (productTerm (k + 2) 1 : ℚ) = 0 := by simp [productTerm, base_eq]
            have hptt : (productTerm (k + 2) (k + 2) : ℚ) = 0 := by simp [productTerm, base_eq]
            rw [hpt0, hpt1, hptt, zero_add, zero_add, zero_add]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_range] at hi
            simp [productTerm, base_eq, show i + 2 ≠ 1 by omega,
              show k - i ≠ 0 by omega]
          rw [h1, ← Finset.sum_range_reflect (fun i => ((k + 2).choose (i + 2) : ℚ)) k]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          congr 1; congr 1; omega
        rw [hsum_rhs]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hchoose : ((k + 2).choose (k + 1 - i) : ℚ) =
            ((k + 2).factorial : ℚ) / (((k + 1 - i).factorial : ℚ) * ((i + 1).factorial : ℚ)) := by
          have := Nat.choose_mul_factorial_mul_factorial (show k + 1 - i ≤ k + 2 by omega)
          rw [show k + 2 - (k + 1 - i) = i + 1 by omega] at this
          have hq : ((k + 2).choose (k + 1 - i) : ℚ) * ((k + 1 - i).factorial : ℚ) * ((i + 1).factorial : ℚ) =
              ((k + 2).factorial : ℚ) := by exact_mod_cast this
          have h1 : ((k + 1 - i).factorial : ℚ) ≠ 0 := by positivity
          have h2 : ((i + 1).factorial : ℚ) ≠ 0 := by positivity
          field_simp [h1, h2]; linarith
        have hfi : ((i + 2).factorial : ℚ) = ((i + 2 : ℕ) : ℚ) * ((i + 1).factorial : ℚ) := by
          exact_mod_cast Nat.factorial_succ (i + 1)
        have h1 : ((i + 2 : ℕ) : ℚ) ≠ 0 := by positivity
        have h2 : ((i + 1).factorial : ℚ) ≠ 0 := by positivity
        have h3 : ((k + 1 - i).factorial : ℚ) ≠ 0 := by positivity
        rw [hfi, hchoose]
        rw [show ((k + 2).factorial : ℚ) = ((k + 2 : ℕ) : ℚ) * ((k + 1).factorial : ℚ) by
          exact_mod_cast Nat.factorial_succ (k + 1)]
        field_simp [h1, h2, h3]

private lemma A_all (A : MvPowerSeries (Fin 2) ℚ) (hA : IsA277410 A) :
    (∀ n k : ℕ, (n = 0 ∨ n ≤ k) → T A n k = 0) ∧
    T A 1 0 = 1 ∧
    (∀ n : ℕ, 1 ≤ n → T A (n + 1) 1 = (a n : ℚ)) ∧
    (col1GF A * ((1 - PowerSeries.X) ^ 3 * (1 - 2 * PowerSeries.X)) =
      PowerSeries.X ^ 2 * (3 - 2 * PowerSeries.X)) ∧
    (∀ n : ℕ, 4 < n → T A (n + 1) 1 =
      5 * T A n 1 - 9 * T A (n - 1) 1 + 7 * T A (n - 2) 1 - 2 * T A (n - 3) 1) ∧
    (∀ n : ℕ, 1 ≤ n → T A (n + 1) 1 =
      (8 * ((2 : ℚ) ^ n - 1) - n * ((n : ℚ) + 7)) / 2) := by
  have htri : ∀ n k : ℕ, (n = 0 ∨ n ≤ k) → T A n k = 0 := fun n k h => by
    simp [T, A_coeff_tri A hA n k h]
  have h10 : T A 1 0 = 1 := by
    simp [T, A_coeff_k0 A hA 1]
  have hcol1 : ∀ n : ℕ, 1 ≤ n → T A (n + 1) 1 = (a n : ℚ) := fun n _ =>
    A_col1_eq_linear A hA (n + 1)
  have hclosed : ∀ n : ℕ, 1 ≤ n → T A (n + 1) 1 =
      (8 * ((2 : ℚ) ^ n - 1) - n * ((n : ℚ) + 7)) / 2 := fun n hn => by
    rw [hcol1 n hn, parent_closed n hn]
  have hgf : col1GF A * ((1 - PowerSeries.X) ^ 3 * (1 - 2 * PowerSeries.X)) =
      PowerSeries.X ^ 2 * (3 - 2 * PowerSeries.X) :=
    gf_of_closed (col1GF A) (by simp [col1GF]) (fun n hn => by
      simp [col1GF, show n ≠ 0 by omega, hclosed n hn])
  have hrec : ∀ n : ℕ, 4 < n → T A (n + 1) 1 =
      5 * T A n 1 - 9 * T A (n - 1) 1 + 7 * T A (n - 2) 1 - 2 * T A (n - 3) 1 := fun n hn => by
    have hr := rec_of_closed (fun m => T A (m + 1) 1) hclosed n hn
    simpa only [show n - 1 + 1 = n by omega, show n - 2 + 1 = n - 1 by omega,
      show n - 3 + 1 = n - 2 by omega, show n - 4 + 1 = n - 3 by omega] using hr
  exact ⟨htri, h10, hcol1, hgf, hrec, hclosed⟩

end OMA.P_oeis_a277411_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a277411_c2.main :=
  ⟨OMA.P_oeis_a277411_c2.parent_all,
   OMA.P_oeis_a277411_c2.exists_unique_A277410,
   OMA.P_oeis_a277411_c2.A_all⟩
