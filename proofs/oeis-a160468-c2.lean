import OMAStatements.S_oeis_a160468_c2
section
open PowerSeries OMA.S_oeis_a160468_c2
namespace ResProof
noncomputable section
abbrev S := PowerSeries ℚ
abbrev D := PowerSeries.derivative ℚ

/-- Formal expansion of cosh²(x). Its inverse powers encode the ECGP recurrence. -/
def H : S := mk fun n => if n = 0 then 1 else
  if Even n then (2 : ℚ)^n / (2 * n.factorial) else 0

@[simp] lemma hc : constantCoeff H = 1 := by simp [H]

lemma hd : D (D H) = 4 * H - 2 := by
  ext n
  rw [coeff_derivative, coeff_derivative, map_sub, show (4 : S) = C 4 by rw [map_ofNat],
    show (2 : S) = C 2 by rw [map_ofNat], coeff_C_mul, coeff_C, H, coeff_mk, coeff_mk]
  cases n with
  | zero => norm_num [Nat.factorial, Nat.even_iff]
  | succ n =>
    simp only [Nat.succ_ne_zero, if_false, Nat.even_add_one, not_not]
    split <;> simp [Nat.factorial_succ, pow_succ]
    field_simp
    ring


lemma energy : (D H)^2 = 4 * H^2 - 4 * H := by
  apply PowerSeries.derivative.ext
  · simp only [derivative_pow, hd, map_sub, Derivation.leibniz, show D 4 = 0 from D.map_natCast 4, smul_eq_mul]
    norm_num
    ring
  · have h : constantCoeff (D H) = 0 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_derivative, H, coeff_mk]
      norm_num [Nat.even_iff]
    simp [h]

abbrev F := H⁻¹
lemma fh : F * H = 1 := PowerSeries.inv_mul_cancel _ (by simp)
lemma df (j : ℕ) : D (F^j) = -(j : S) * F^(j+1) * D H := by
  cases j with
  | zero => simp
  | succ j =>
    rw [derivative_pow, Nat.add_sub_cancel, show D F = -F^2 * D H from derivative_inv' _]
    ring

lemma ddf (j : ℕ) : D (D (F^j)) =
    C (4 * (j : ℚ)^2) * F^j - C (2 * (j : ℚ) * (2*j+1)) * F^(j+1) := by
  rw [df, Derivation.leibniz, Derivation.leibniz, map_neg, show D (j : S) = 0 from D.map_natCast j, df, hd]
  simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one, pow_succ, map_mul, map_pow, map_add,
    map_natCast, map_ofNat, map_one]
  linear_combination
    (j : S) * (j+1) * F^j * F^2 * energy +
    (4*(j : S)*(j+1)*F^j*(F*H+1) - 4*j*(j+1)*F^j*F - 4*j*F^j) * fh

@[simp] lemma fc : constantCoeff F = 1 := by simp [F, constantCoeff_inv]

lemma formula (k j : ℕ) :
    ((2*k).factorial : ℚ) * coeff (2*k) (F^j) = (-2 : ℚ)^k * ecgp k j := by
  induction k generalizing j with
  | zero => simp [ecgp, coeff_zero_eq_constantCoeff]
  | succ k ih =>
    have h := congrArg (coeff (2*k)) (ddf j)
    simp only [coeff_derivative, map_sub, coeff_C_mul] at h
    rw [Nat.mul_succ, Nat.factorial_succ, Nat.factorial_succ, ecgp, pow_succ]
    push_cast at *
    linear_combination
      ((2*k).factorial : ℚ) * h + 4 * (j : ℚ)^2 * ih j -
        2 * (j : ℚ) * (2*j+1) * ih (j+1)

/-- Rationals with odd denominator. -/
def R : Subring ℚ where
  carrier := {q | Odd q.den}
  one_mem' := odd_one
  zero_mem' := odd_one
  add_mem' hx hy := (Odd.mul hx hy).of_dvd_nat (Rat.add_den_dvd _ _)
  mul_mem' hx hy := (Odd.mul hx hy).of_dvd_nat (Rat.mul_den_dvd _ _)
  neg_mem' := by simp

abbrev v (n : ℕ) := padicValNat 2 n.factorial

lemma factor (n : ℕ) : ∃ b : ℕ, Odd b ∧ n.factorial = 2^v n * b :=
  ⟨_, Nat.coprime_two_left.1 (Nat.coprime_ordCompl Nat.prime_two n.factorial_ne_zero), by
    rw [v, ← Nat.factorization_def _ Nat.prime_two, Nat.ordProj_mul_ordCompl_eq_self]⟩

lemma hmem (n : ℕ) : coeff n H ∈ R := by
  rw [H, coeff_mk]
  split
  · exact R.one_mem
  split
  · obtain ⟨b, hb, he⟩ := factor n
    have lt : v n + 1 ≤ n := padicValNat_factorial_lt_of_ne_zero 2 ‹_›
    have e : (2:ℚ)^n / (2 * n.factorial) = (2^(n-(v n+1)) : ℕ) * (b:ℚ)⁻¹ := by
      rw [he, ← pow_sub_mul_pow (2:ℚ) lt]
      push_cast
      rw [pow_succ]
      field_simp
    rw [e]
    exact R.mul_mem (natCast_mem R _) (show Odd _ by rwa [Rat.inv_natCast_den_of_pos hb.pos])
  · exact R.zero_mem

lemma fpmem (j n : ℕ) : coeff n (F^j) ∈ R := by
  let h : PowerSeries R := mk fun n => ⟨_, hmem n⟩
  have e : F = map R.subtype (invOfUnit h 1) := by
    refine ((eq_inv_iff_mul_eq_one (by simp)).2 ?_).symm
    rw [show H = map R.subtype h by ext; simp [h], ← map_mul,
      invOfUnit_mul h 1 (Subtype.ext (by simp [h])), map_one]
  rw [e, ← map_pow, coeff_map]
  exact SetLike.coe_mem _

def B (k j : ℕ) : ℚ := ecgp k j / (2 : ℚ)^v k

lemma scale (k : ℕ) : ∃ b : ℤ, Odd b ∧
    (2 : ℚ)^(v k+k) * ((-1:ℚ)^k * b) = (2*k).factorial ∧
    ∀ j, B k j = b * coeff (2*k) (F^j) := by
  obtain ⟨b, hb, he⟩ := factor (2*k)
  rw [show v (2*k) = v k + k from padicValNat_factorial_mul k] at he
  have s : (-1:ℚ)^k * (-1)^k = 1 := by simp [← mul_pow]
  have e : (2 : ℚ)^(v k+k) * ((-1:ℚ)^k * ((-1)^k * b : ℤ)) = (2*k).factorial := by
    rw [he]
    push_cast
    linear_combination (2^(v k+k) * b : ℚ) * s
  refine ⟨(-1)^k * b, (odd_one.neg.pow).mul (by exact_mod_cast hb), e, fun j => ?_⟩
  rw [B, div_eq_iff (by positivity)]
  apply mul_left_cancel₀ (pow_ne_zero k (show (-2:ℚ) ≠ 0 by norm_num))
  rw [← formula, ← e, pow_add, show (-2:ℚ)^k = (-1)^k * 2^k by rw [← mul_pow]; norm_num]
  ring

lemma integral (k j : ℕ) : ∃ a : ℤ, B k j = a := by
  obtain ⟨b, _, _, he⟩ := scale k
  have h : Odd (B k j).den :=
    (he j ▸ R.mul_mem (intCast_mem R b) (fpmem j (2*k)) : B k j ∈ R)
  have d := Rat.den_dvd (ecgp k j) (2^v k)
  rw [Rat.divInt_eq_div] at d
  push_cast at d
  refine ⟨_, (Rat.coe_int_num_of_den_eq_one
    ((h.coprime_two_right.pow_right (v k)).eq_one_of_dvd ?_)).symm⟩
  rw [B]
  exact_mod_cast d

lemma gv (k : ℕ) : (gould k : ℚ) * 2^v k = 2^k := by
  have := Nat.digit_sum_le 2 k
  have := sub_one_mul_padicValNat_factorial (p := 2) k
  exact_mod_cast (show gould k * 2^v k = 2^k by
    rw [gould, ← pow_add, show (Nat.digits 2 k).sum + v k = k by unfold v; omega])

/-- Padded row generating series after r backward differences. -/
def A (k r : ℕ) : S := (1-X)^r * mk (B k)

lemma step (k r : ℕ) : A k (r+1) = A k r - X * A k r := by
  unfold A
  rw [pow_succ]
  ring

lemma shift (n : ℕ) (f : S) : coeff (n+1) (X*f) = coeff n f := by
  simp

lemma atZero (k : ℕ) (hk : 0 < k) (r : ℕ) : coeff 0 (A k r) = 0 := by
  cases k <;> simp_all [A, B, ecgp, coeff_zero_eq_constantCoeff]

lemma link (k : ℕ) (hk : 0 < k) : A k (k+1) = X * reSeries k := by
  have e : mk (B k) = X * (C ((-1:ℚ)^k * 2 * gould k) * gf k) := by
    ext (_|n)
    · simpa [A] using atZero k hk 0
    · rw [coeff_mk, shift, coeff_C_mul, gf, coeff_mk, B, res1]
      have h := gv k
      rw [pow_succ]
      field_simp
      have s : (-1:ℚ)^k * (-1)^k = 1 := by rw [← mul_pow]; norm_num
      grind
  rw [A, e, reSeries, show X - (1:S) = -(1-X) by ring, neg_pow (1-X : S), pow_succ (-1:S)]
  simp only [map_mul, map_pow, map_neg, map_one, map_ofNat]
  ring

lemma lead : ∃ U : S, F - 1 = X^2 * U ∧ constantCoeff U = -1 := by
  have h : (X:S)^2 ∣ H - 1 := by
    rw [X_pow_dvd_iff]
    intro n hn
    interval_cases n <;> norm_num [map_sub, H, coeff_mk, coeff_one, Nat.even_iff]
  obtain ⟨u, hu⟩ := h
  have e := congrArg (coeff 2) hu
  rw [map_sub, H, coeff_mk, coeff_one, show (2 : ℕ) = 0 + 2 by rfl,
    coeff_X_pow_mul, coeff_zero_eq_constantCoeff] at e
  norm_num [Nat.factorial, Nat.even_iff] at e
  refine ⟨-(F*u), ?_, by simp [← e]⟩
  linear_combination fh - F * hu

lemma diff (k b₀ : ℕ) (b : ℤ) (hb : ∀ j, B k j = b * coeff (2*k) (F^j))
    (j : ℕ) : coeff (j+b₀) (A k b₀) = b * coeff (2*k) (F^j*(F-1)^b₀) := by
  induction b₀ generalizing j with
  | zero => simp [A, coeff_mk, hb]
  | succ r ih =>
    rw [step, map_sub, ← Nat.add_assoc, shift, show j+r+1 = j+1+r by omega, ih, ih,
      show F^j*(F-1)^(r+1) = F^(j+1)*(F-1)^r - F^j*(F-1)^r by ring, map_sub, mul_sub]

/-- The kth difference is constant and odd since F - 1 starts with -X². -/
lemma plateau (k : ℕ) : ∃ c : ℤ, Odd c ∧ ∀ n ≥ k, coeff n (A k k) = c := by
  obtain ⟨b, hb, _, h⟩ := scale k
  obtain ⟨u, hu, hc'⟩ := lead
  refine ⟨b * (-1)^k, hb.mul (odd_one.neg.pow), ?_⟩
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm k j, diff k k b h, hu, mul_pow, ← pow_mul,
    mul_left_comm, show coeff (2*k) (X^(2*k)*(F^j*u^k)) = coeff 0 (F^j*u^k) by
      simpa using coeff_X_pow_mul (F^j*u^k) (2*k) 0, coeff_zero_eq_constantCoeff]
  simp [hc']

lemma intA (k r n : ℕ) : ∃ a : ℤ, coeff n (A k r) = a := by
  induction r generalizing n with
  | zero => simpa [A, coeff_mk] using integral k n
  | succ r ih =>
    rw [step, map_sub]
    obtain ⟨a, ha⟩ := ih n
    rw [ha]
    cases n with
    | zero => exact ⟨a, by simp [coeff_zero_eq_constantCoeff]⟩
    | succ n =>
      obtain ⟨b, hb⟩ := ih n
      exact ⟨a-b, by rw [shift, hb, Int.cast_sub]⟩

lemma firstOdd (k : ℕ) (hk : 0 < k) (n : ℕ) (a : ℤ)
    (ha : coeff n (A k k) = a) (ho : Odd a) :
    ∃ i < n, ∃ z : ℤ, Odd z ∧ triangle k i = z := by
  induction n generalizing a with
  | zero =>
    rw [atZero k hk, eq_comm, Int.cast_eq_zero] at ha
    exact absurd (ha ▸ ho) Int.not_odd_zero
  | succ n ih =>
    obtain ⟨b, hb⟩ := intA k k n
    by_cases h : Odd b
    · obtain ⟨i, hi, hz⟩ := ih b hb h
      exact ⟨i, by omega, hz⟩
    exact ⟨n, by omega, _, ho.sub_even (Int.not_odd_iff_even.1 h),
      by rw [triangle, ← shift, ← link k hk, step, map_sub, shift, ha, hb, Int.cast_sub]⟩

/-- At the left boundary the missing term at j = -1 contributes H. -/
lemma boundary (k r : ℕ) (b : ℤ) (hb : ∀ j, B k j = b * coeff (2*k) (F^j)) :
    coeff r (A k (r+1)) = b * (coeff (2*k) (H*(F-1)^(r+1)) -
      (-1:ℚ)^(r+1) * coeff (2*k) H) := by
  have h (n : ℕ) : H*(F-1)^(n+1) = (F-1)^n - H*(F-1)^n := by
    rw [pow_succ]
    linear_combination (F-1)^n * fh
  induction r with
  | zero =>
    rw [step, map_sub, h, map_sub]
    have e : coeff 0 (A k 0) = b * coeff (2*k) 1 := by simp [A, coeff_mk, hb]
    rw [e, show coeff 0 (X * A k 0) = 0 by simp [coeff_zero_eq_constantCoeff]]
    ring
  | succ r ih =>
    have d := diff k (r+1) b hb 0
    rw [zero_add, pow_zero, one_mul] at d
    rw [step k (r+1), map_sub, shift, ih, d, h (r+1), map_sub, pow_succ (-1:ℚ) (r+1)]
    ring

lemma edge (k : ℕ) (hk : 0 < k) : 2 * triangle k (k-1) = gould k := by
  obtain ⟨b, _, he, hb⟩ := scale k
  obtain ⟨u, hu, _⟩ := lead
  have hz : coeff (2*k) (H*(F-1)^(k+1)) = 0 := by
    refine (X_pow_dvd_iff (n := 2*(k+1))).mp ?_ (2*k) (by omega)
    rw [hu, mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [triangle, ← shift, Nat.sub_add_cancel hk, ← link k hk, boundary k k b hb, hz,
    H, coeff_mk, if_neg (by omega), if_pos (even_two_mul k), pow_succ (-1:ℚ)]
  have hg := gv k
  field_simp
  rw [← he, pow_add, Nat.mul_comm 2 k, pow_mul]
  linear_combination -((2:ℚ)^k * ((-1:ℚ)^k * b)) * hg

lemma initial : reSeries 0 = 1 := by
  have h : C 2 * gf 0 = mk 1 := by
    ext
    simp [gf, res1, ecgp]
  rw [← mk_one_mul_one_sub_eq_one ℚ, ← h, reSeries, show gould 0 = 1 by simp [gould],
    Nat.cast_one, mul_one]
  ring

end
end ResProof

open ResProof in
theorem OMA.solution : type_of% @OMA.S_oeis_a160468_c2.main := by
  intro k
  obtain rfl | pos := Nat.eq_zero_or_pos k
  · simp only [triangle, initial, coeff_one, Nat.max_zero]
    exact ⟨fun i => ⟨if i = 0 then 1 else 0, by simp⟩, fun i hi => if_neg (by omega),
      ⟨0, one_pos, 1, odd_one, by simp⟩, by omega⟩
  rw [max_eq_right pos]
  obtain ⟨c, hc', e⟩ := plateau k
  refine ⟨fun i => ?_, fun i hi => ?_, firstOdd k pos k c (e k le_rfl) hc', edge k⟩
  · rw [triangle, ← shift, ← link k pos]
    exact intA _ _ _
  · rw [triangle, ← shift, ← link k pos, step, map_sub, shift, e i hi, e (i+1) (by omega), sub_self]
end
