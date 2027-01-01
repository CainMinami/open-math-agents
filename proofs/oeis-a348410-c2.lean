import OMAStatements.S_oeis_a348410_c2

-- Completing edition oeis-a348410-c2 (@pankajarm). The recurrence part below is the merged
-- upstream proofs/oeis-a348410.lean (credited there to @weizj99), namespace renamed; the counting
-- clause (card_tuple, count_T, count_eq) is new.
import Mathlib

namespace A348410C2

open PowerSeries

noncomputable def kernel : PowerSeries ℚ :=
  expand 2 (by decide) (mk 1) * mk 1

theorem kernel_unit :
    (1 - X : PowerSeries ℚ) * (1 - X ^ 2) * kernel = 1 := by
  have h₁ := mk_one_mul_one_sub_eq_one ℚ
  have h₂ := congrArg (expand 2 (by decide) (R := ℚ)) h₁
  simp only [map_mul, map_sub, map_one, expand_X] at h₂
  calc
    _ = (expand 2 (by decide) (mk 1) * (1-X^2)) *
        ((mk 1 : PowerSeries ℚ) * (1-X)) := by unfold kernel; ring
    _ = 1 := by rw [h₂, h₁, one_mul]

private theorem coeff_geometric_pow (n i : ℕ) (hn : 0 < n) :
    coeff i ((mk 1 : PowerSeries ℚ) ^ n) = ((n-1+i).choose i : ℚ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [mk_one_pow_eq_mk_choose_add, coeff_mk]
  simp only [Nat.add_one_sub_one]
  exact_mod_cast Nat.choose_symm_add

private theorem sum_even (f : ℕ → ℚ) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), if 2 ∣ i then f (i/2) else 0) =
      ∑ k ∈ Finset.range (n/2+1), f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hd : 2 ∣ n+1
    · have he : (n+1)/2 = n/2+1 := by omega
      rw [if_pos hd, he, Finset.sum_range_succ (n := n/2+1)]
    · have he : (n+1)/2 = n/2 := by omega
      simp [hd, he]

theorem coeff_kernel (n : ℕ) (hn : 0 < n) :
    coeff n (kernel ^ n) = (OMA.S_oeis_a348410_c2.a n : ℚ) := by
  simp only [kernel, mul_pow, ← map_pow, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [OMA.S_oeis_a348410_c2.a, Nat.cast_sum]
  simp only [Nat.cast_mul]
  rw [← sum_even]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_expand]
  by_cases hd : 2 ∣ i
  · have hi' := Finset.mem_range.mp hi
    simp only [if_pos hd, coeff_geometric_pow _ _ hn]
    rw [mul_comm]
    congr 3 <;> omega
  · simp [hd]

def den {R : Type*} [CommRing R] (x : R) : R := (1 - x) * (1 - x ^ 2)

def scale (u : ℚ) : ℚ := (u - 4) * (u - 3) * (u - 2)

def weight (u : ℚ) : ℕ → ℚ
  | 0 => 7168 * u * (2 * u - 1) * (u - 1)
  | 1 => -64 * (u - 1) * (1759 * u^2 - 5294 * u + 5112)
  | 2 => 12 * (7561 * u^3 - 75690 * u^2 + 165271 * u - 101070)
  | 3 => 5 * (110593 * u^3 - 743946 * u^2 + 1659971 * u - 1232778)
  | 4 => 2680 * (4 * u - 15) * (2 * u - 7) * (4 * u - 13)
  | _ => 0

def multiplier (u : ℚ) : ℕ → ℚ
  | 0 => -7168 * (u - 4) * (u - 3) * (u - 2) * (u - 1) * (2 * u - 1)
  | 1 => 64 * (u - 4) * (u - 3) * (u - 2) * (1535 * u^2 - 5182 * u + 5112)
  | 2 => -4 * (u - 4) * (u - 3) * (40603 * u^3 - 285678 * u^2 + 598437 * u - 388586)
  | 3 => -(u - 4) * (253529 * u^4 - 2058196 * u^3 + 6555967 * u^2 - 10029656 * u + 6167748)
  | 4 => (u - 2) * (873266 * u^4 - 9526429 * u^3 + 37736896 * u^2 - 64362839 * u + 39794370)
  | 5 => -2 * (80369 * u^5 - 845217 * u^4 + 2710128 * u^3 - 828282 * u^2 - 9316496 * u + 11139960)
  | 6 => -2 * (586091 * u^5 - 7758497 * u^4 + 40600813 * u^3 - 105586102 * u^2 + 136996167 * u - 71034990)
  | 7 => 10 * (u - 2) * (65500 * u^4 - 626149 * u^3 + 1995680 * u^2 - 2242835 * u + 344388)
  | 8 => 10 * (u - 2) * (65125 * u^4 - 849662 * u^3 + 4172821 * u^2 - 9161610 * u + 7590486)
  | 9 => -10 * (u - 4) * (u - 2) * (46639 * u^3 - 321683 * u^2 + 744031 * u - 582087)
  | 10 => -10 * (u - 2) * (26267 * u^4 - 397911 * u^3 + 2204389 * u^2 - 5306631 * u + 4701066)
  | 11 => 335 * (u - 3) * (u - 2) * (647 * u^3 - 6879 * u^2 + 24344 * u - 28672)
  | 12 => 335 * (u - 3) * (u - 2) * (4 * u - 13) * (53 * u^2 - 383 * u + 690)
  | 13 => -670 * (u - 3) * (u - 2) * (2 * u - 7) * (4 * u - 13) * (17 * u - 64)
  | 14 => 670 * (u - 3) * (u - 2) * (2 * u - 7) * (4 * u - 15) * (4 * u - 13)
  | _ => 0

def block {R : Type*} [CommRing R] (f : ℚ →+* R) (u : ℚ) (j : ℕ) (x : R) : R :=
  f (j - u) * x ^ j + f u * x ^ (j + 1) + f (4 * u - 2 - j) * x ^ (j + 2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
/-- Polynomial identity for the five recurrence coefficients. -/
theorem polynomial_certificate {R : Type*} [CommRing R] (f : ℚ →+* R) (u : ℚ) (x : R) :
    f (scale u) * (∑ i ∈ Finset.range 5, f (weight u i) * (x * den x) ^ i) =
    ∑ j ∈ Finset.range 15, f (multiplier u j) * block f u j x := by
  simp [Finset.sum_range_succ, scale, weight, multiplier, block, den, map_ofNat]
  ring

theorem coeff_euler (n : ℕ) (v : PowerSeries ℚ) :
    coeff n (X * derivative ℚ v - C (n : ℚ) * v) = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

theorem kernel_power_diff (K : PowerSeries ℚ) (hk : den X * K = 1) (n : ℕ) :
    (1 - X ^ 2) * derivative ℚ (K ^ n) = (n : PowerSeries ℚ) * (1 + 3 * X) * K ^ n := by
  have h := congrArg (derivative ℚ) hk
  simp only [den, Derivation.leibniz, map_sub, PowerSeries.derivative_one,
    derivative_pow, derivative_X, smul_eq_mul] at h
  norm_num at h
  have base : (1 - X ^ 2) * derivative ℚ K = (1 + 3 * X) * K := by
    unfold den at hk
    linear_combination (norm := ring_nf)
      ((1 - X ^ 2) * K) * h - ((1 - X ^ 2) * derivative ℚ K - (1 + 3 * X) * K) * hk
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, Derivation.leibniz, smul_eq_mul, Nat.cast_succ]
    linear_combination (K ^ n) * base + K * ih

theorem moment_zero (K : PowerSeries ℚ) (hk : den X * K = 1) (n j : ℕ) :
    coeff n (block C (n : ℚ) j X * K ^ n) = 0 := by
  have hj : X * derivative ℚ ((X : PowerSeries ℚ) ^ j) = (j : PowerSeries ℚ) * X ^ j := by
    cases j with
    | zero => simp
    | succ j =>
      rw [derivative_pow, derivative_X, pow_succ X j]
      simp
      ring
  rw [← coeff_euler n (X ^ j * (1 - X ^ 2) * K ^ n)]
  congr 1
  symm
  simp only [Derivation.leibniz, smul_eq_mul, map_sub, PowerSeries.derivative_one,
    block, map_natCast, map_mul, map_ofNat, pow_add]
  rw [show derivative ℚ ((X : PowerSeries ℚ)^2) = 2 * X by
    rw [derivative_pow, derivative_X]; norm_num]
  linear_combination (norm := ring_nf)
    ((1 - X ^ 2) * K ^ n) * hj + (X * X ^ j) * kernel_power_diff K hk n

theorem shifted_coeff (K : PowerSeries ℚ) (hk : den X * K = 1) {i n : ℕ} (hi : i ≤ n) :
    coeff n ((X * den X) ^ i * K ^ n) = coeff (n - i) (K ^ (n - i)) := by
  rw [mul_pow, mul_assoc, show K ^ n = K ^ i * K ^ (n-i) by
    rw [← pow_add, Nat.add_sub_of_le hi], ← mul_assoc (den X ^ i), ← mul_pow, hk,
    one_pow, one_mul, coeff_X_pow_mul', if_pos hi]

theorem recurrence_coeff (K : PowerSeries ℚ) (hk : den X * K = 1) {n : ℕ} (hn : 5 ≤ n) :
    (∑ i ∈ Finset.range 5, weight n i * coeff (n-i) (K ^ (n-i))) = 0 := by
  have h := congrArg (fun v : PowerSeries ℚ => coeff n (v * K ^ n))
    (polynomial_certificate C (n : ℚ) X)
  simp only [mul_assoc, coeff_C_mul, Finset.sum_mul, map_sum] at h
  simp only [moment_zero K hk, mul_zero, Finset.sum_const_zero] at h
  have hsc : scale (n : ℚ) ≠ 0 := by
    have h5 : (5 : ℚ) ≤ n := by exact_mod_cast hn
    unfold scale
    exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)
  have hs := (mul_eq_zero.mp h).resolve_left hsc
  convert hs using 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [shifted_coeff K hk (by have := Finset.mem_range.mp hi; omega)]

private theorem card_tuple (m s : ℕ) :
    (Finset.Nat.antidiagonalTuple m s).card = (m + s - 1).choose s := by
  have h := Finset.card_finsuppAntidiag_nat_eq_choose (s := (Finset.univ : Finset (Fin m))) s
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [← h]
  refine Finset.card_bij' (fun f _ => Finsupp.equivFunOnFinite.symm f) (fun g _ => ⇑g)
    ?_ ?_ ?_ ?_
  · intro f hf
    rw [Finset.Nat.mem_antidiagonalTuple] at hf
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, by simp⟩
    simpa using hf
  · intro g hg
    rw [Finset.mem_finsuppAntidiag] at hg
    rw [Finset.Nat.mem_antidiagonalTuple]
    simpa using hg.1
  · intro f hf
    simp
  · intro g hg
    simp

private theorem count_T (m n : ℕ) :
    {p : (Fin m → ℕ) × (Fin m → ℕ) | ∑ i, p.1 i + 2 * ∑ i, p.2 i = n}.ncard =
      ∑ k ∈ Finset.range (n / 2 + 1), (m + (n - 2 * k) - 1).choose (n - 2 * k) *
        (m + k - 1).choose k := by
  have hset : {p : (Fin m → ℕ) × (Fin m → ℕ) | ∑ i, p.1 i + 2 * ∑ i, p.2 i = n} =
      ↑((Finset.range (n / 2 + 1)).biUnion fun k =>
        Finset.Nat.antidiagonalTuple m (n - 2 * k) ×ˢ Finset.Nat.antidiagonalTuple m k) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe,
      Finset.mem_range, Finset.mem_product, Finset.Nat.mem_antidiagonalTuple, exists_prop]
    constructor
    · intro h
      exact ⟨∑ i, p.2 i, by omega, by omega, rfl⟩
    · rintro ⟨k, hk, h1, h2⟩
      omega
  rw [hset, Set.ncard_coe_finset, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro k _
    rw [Finset.card_product, card_tuple, card_tuple]
  · intro k _ l _ hkl
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_product, Finset.Nat.mem_antidiagonalTuple] at hp hq
    omega


theorem count_eq (n : ℕ) : (OMA.S_oeis_a348410_c2.solutions n).ncard = OMA.S_oeis_a348410_c2.a n := by
  have himg : OMA.S_oeis_a348410_c2.solutions n =
      (fun p : (Fin n → ℕ) × (Fin n → ℕ) => (p.1, fun i => 2 * p.2 i)) ''
        {p : (Fin n → ℕ) × (Fin n → ℕ) | ∑ i, p.1 i + 2 * ∑ i, p.2 i = n} := by
    ext ⟨x, b⟩
    simp only [OMA.S_oeis_a348410_c2.solutions, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hb, hs⟩
      refine ⟨(x, fun i => b i / 2), ?_, rfl, ?_⟩
      · have h2 : ∀ i, 2 * (b i / 2) = b i := fun i => Nat.two_mul_div_two_of_even (hb i)
        simp only
        rw [Finset.mul_sum]
        simp only [h2]
        rw [Finset.sum_add_distrib] at hs
        exact hs.symm
      · funext i
        exact Nat.two_mul_div_two_of_even (hb i)
    · rintro ⟨⟨x', y⟩, hs, hx, hb⟩
      subst hx hb
      change ∑ i, x' i + 2 * ∑ i, y i = n at hs
      refine ⟨fun i => even_two_mul _, ?_⟩
      show n = ∑ i, (x' i + 2 * y i)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      omega
  have hinj : Function.Injective
      (fun p : (Fin n → ℕ) × (Fin n → ℕ) => (p.1, fun i => 2 * p.2 i)) := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext h1 ?_
    funext i
    have := congrFun h2 i
    beta_reduce at this
    show y i = y' i
    omega
  rw [himg, Set.ncard_image_of_injective _ hinj, count_T, OMA.S_oeis_a348410_c2.a]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  congr 2
  omega

end A348410C2

open A348410C2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a348410_c2.main := by
  refine ⟨?_, count_eq⟩
  intro n hn
  have h := recurrence_coeff kernel kernel_unit hn
  norm_num [Finset.sum_range_succ, weight] at h
  simp (disch := omega) only [coeff_kernel] at h
  qify
  linear_combination h
