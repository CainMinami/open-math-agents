import OMAStatements.S_oeis_a144503_c2

namespace OMA.P_oeis_a144503_c2

open Polynomial MeasureTheory
open OMA.S_oeis_a144503_c2

/-! ### Part 1: Row e.g.f. differential recurrence -/

private lemma rowEGF_zero : rowEGF 0 = PowerSeries.exp ℚ := by
  ext r
  simp [rowEGF, giftArray, PowerSeries.coeff_exp]

private lemma rowEGF_step (p : ℕ) :
    rowEGF (p + 1) * (1 - PowerSeries.X) = PowerSeries.derivative ℚ (rowEGF p) := by
  ext r
  rw [mul_sub, mul_one, map_sub, mul_comm (rowEGF (p + 1)) PowerSeries.X,
    ← pow_one (PowerSeries.X : PowerSeries ℚ), PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_derivative]
  cases r with
  | zero =>
    simp [rowEGF, giftArray]
  | succ r' =>
    simp only [Nat.add_sub_cancel, rowEGF, PowerSeries.coeff_mk, giftArray]
    have hf1 : ((r' + 1).factorial : ℚ) = ((r' + 1 : ℕ) : ℚ) * (r'.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ r'
    have hf2 : ((r' + 2).factorial : ℚ) = ((r' + 2 : ℕ) : ℚ) * ((r' + 1).factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ (r' + 1)
    have h1 : ((r' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h2 : ((r' + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have h3 : (r'.factorial : ℚ) ≠ 0 := by positivity
    rw [if_pos (by omega : 1 ≤ r' + 1), show r' + 1 + 1 = r' + 2 by omega, hf2, hf1]
    push_cast
    field_simp [h1, h2, h3]
    ring

/-! ### Part 2: Laplace functional `L(t^m) = m!` on `ℚ[X]` -/

private noncomputable def L (p : ℚ[X]) : ℚ :=
  ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m * (m.factorial : ℚ)

private lemma L_eq_sum (p : ℚ[X]) {d : ℕ} (hd : p.natDegree ≤ d) :
    L p = ∑ m ∈ Finset.range (d + 1), p.coeff m * (m.factorial : ℚ) := by
  unfold L
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hnot => ?_
  rw [Finset.mem_range] at hnot
  rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

private lemma L_zero : L 0 = 0 := by simp [L]

private lemma L_one : L 1 = 1 := by simp [L]

private lemma L_add (p q : ℚ[X]) : L (p + q) = L p + L q := by
  set d := max p.natDegree q.natDegree
  rw [L_eq_sum (p + q) (natDegree_add_le p q), L_eq_sum p (le_max_left _ _),
    L_eq_sum q (le_max_right _ _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => by rw [coeff_add, add_mul]

private lemma L_sub (p q : ℚ[X]) : L (p - q) = L p - L q := by
  have h := L_add (p - q) q
  rw [sub_add_cancel] at h
  linarith

private lemma L_neg (p : ℚ[X]) : L (-p) = -L p := by
  have h := L_sub 0 p
  simpa [L_zero] using h

private lemma L_C_mul (c : ℚ) (p : ℚ[X]) : L (C c * p) = c * L p := by
  rw [L_eq_sum (C c * p) (natDegree_C_mul_le c p)]
  unfold L
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by rw [coeff_C_mul, mul_assoc]

private lemma L_monomial (m : ℕ) (c : ℚ) : L (monomial m c) = c * (m.factorial : ℚ) := by
  rw [L_eq_sum (monomial m c) (natDegree_monomial_le c), Finset.sum_eq_single m]
  · simp
  · intro k _ hne; simp [coeff_monomial, hne.symm]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma L_deriv (p : ℚ[X]) : L (derivative p) = L p - p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, L_add, hp, hq, L_add, eval_add]; ring
  | monomial m c =>
    rw [derivative_monomial, L_monomial, L_monomial, eval_monomial]
    cases m with
    | zero => simp
    | succ k =>
      have hf : ((k + 1).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
        exact_mod_cast Nat.factorial_succ k
      rw [hf, zero_pow (Nat.add_one_ne_zero k), mul_zero, sub_zero]
      push_cast; ring

/-! ### Part 3: Polynomial representation of A144502 and Greubel's recurrence -/

private noncomputable def uPoly : ℚ[X] := 1 + X
private noncomputable def qPoly : ℚ[X] := X + C (1 / 2 : ℚ) * X ^ 2

private noncomputable def Bpoly : ℕ → ℕ → ℚ[X]
  | 0, _ => 1
  | n + 1, k => C ((n.factorial : ℚ)⁻¹) * uPoly ^ k * qPoly ^ n

private lemma Bpoly_succ (n k : ℕ) :
    Bpoly (n + 1) k = C ((n.factorial : ℚ)⁻¹) * uPoly ^ k * qPoly ^ n := rfl

private lemma deriv_uPoly : derivative uPoly = 1 := by
  simp [uPoly]

private lemma deriv_qPoly : derivative qPoly = uPoly := by
  unfold qPoly uPoly
  simp only [map_add, derivative_X, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X_pow]
  rw [← mul_assoc, ← map_mul]
  norm_num

private lemma L_Bpoly_eq (p r : ℕ) : L (Bpoly p r) = (giftArray p r : ℚ) := by
  induction p generalizing r with
  | zero => simp [Bpoly, L_one, giftArray]
  | succ n ihp =>
    induction r with
    | zero =>
      cases n with
      | zero => simp [Bpoly, L_one, giftArray]
      | succ n' =>
        have hderiv : derivative (Bpoly (n' + 2) 0) = Bpoly (n' + 1) 1 := by
          rw [Bpoly_succ, Bpoly_succ]
          simp only [pow_zero, mul_one, derivative_mul, derivative_C, zero_mul, zero_add,
            derivative_pow, deriv_qPoly, Nat.add_sub_cancel]
          have hf : (((n' + 1).factorial : ℚ)⁻¹) * ((n' + 1 : ℕ) : ℚ) =
              ((n'.factorial : ℚ)⁻¹) := by
            have h1 : ((n' + 1).factorial : ℚ) = ((n' + 1 : ℕ) : ℚ) * (n'.factorial : ℚ) := by
              exact_mod_cast Nat.factorial_succ n'
            have hne1 : ((n' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
            have hne2 : (n'.factorial : ℚ) ≠ 0 := by positivity
            rw [h1]; field_simp [hne1, hne2]
          rw [show C ((n' + 1).factorial : ℚ)⁻¹ *
                (C ((n' + 1 : ℕ) : ℚ) * qPoly ^ n' * uPoly) =
              C (((n' + 1).factorial : ℚ)⁻¹ * ((n' + 1 : ℕ) : ℚ)) * uPoly * qPoly ^ n' by
                rw [map_mul]; ring, hf]
          simp [pow_one]
        have hev0 : (Bpoly (n' + 2) 0).eval 0 = 0 := by
          rw [Bpoly_succ]; simp [qPoly]
        have hL := L_deriv (Bpoly (n' + 2) 0)
        rw [hderiv, hev0, sub_zero] at hL
        rw [← hL, ihp 1]
        rw [show n' + 1 + 1 = (n' + 1) + 1 by rfl, giftArray]
    | succ r' ihr =>
      cases n with
      | zero =>
        have hderiv : derivative (Bpoly 1 (r' + 1)) = C ((r' + 1 : ℕ) : ℚ) * Bpoly 1 r' := by
          rw [Bpoly_succ, Bpoly_succ]
          simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_mul, pow_zero,
            mul_one, derivative_pow, deriv_uPoly, Nat.add_sub_cancel]
        have hev0 : (Bpoly 1 (r' + 1)).eval 0 = 1 := by
          rw [Bpoly_succ]; simp [uPoly]
        have hL := L_deriv (Bpoly 1 (r' + 1))
        rw [hderiv, L_C_mul, hev0] at hL
        have hg : (giftArray 1 (r' + 1) : ℚ) = 1 + ((r' + 1 : ℕ) : ℚ) * (giftArray 1 r' : ℚ) := by
          conv_lhs => rw [giftArray]
          simp [giftArray]
        rw [hg, ← ihr]; linarith
      | succ n' =>
        have hderiv : derivative (Bpoly (n' + 2) (r' + 1)) =
            Bpoly (n' + 1) (r' + 2) + C ((r' + 1 : ℕ) : ℚ) * Bpoly (n' + 2) r' := by
          rw [Bpoly_succ, Bpoly_succ, Bpoly_succ]
          simp only [derivative_mul, derivative_C, zero_mul, zero_add,
            derivative_pow, deriv_uPoly, deriv_qPoly, Nat.add_sub_cancel]
          have hf : (((n' + 1).factorial : ℚ)⁻¹) * ((n' + 1 : ℕ) : ℚ) =
              ((n'.factorial : ℚ)⁻¹) := by
            have h1 : ((n' + 1).factorial : ℚ) = ((n' + 1 : ℕ) : ℚ) * (n'.factorial : ℚ) := by
              exact_mod_cast Nat.factorial_succ n'
            have hne1 : ((n' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
            have hne2 : (n'.factorial : ℚ) ≠ 0 := by positivity
            rw [h1]; field_simp [hne1, hne2]
          have h1 : C ((n' + 1).factorial : ℚ)⁻¹ * uPoly ^ (r' + 1) *
              (C ((n' + 1 : ℕ) : ℚ) * qPoly ^ n' * uPoly) =
              C (((n' + 1).factorial : ℚ)⁻¹ * ((n' + 1 : ℕ) : ℚ)) *
                uPoly ^ (r' + 2) * qPoly ^ n' := by
            rw [map_mul, show uPoly ^ (r' + 2) = uPoly ^ (r' + 1) * uPoly by rw [pow_succ]]; ring
          rw [h1, hf]; ring
        have hev0 : (Bpoly (n' + 2) (r' + 1)).eval 0 = 0 := by
          rw [Bpoly_succ]; simp [qPoly]
        have hL := L_deriv (Bpoly (n' + 2) (r' + 1))
        rw [hderiv, L_add, L_C_mul, hev0, sub_zero] at hL
        have hg : (giftArray (n' + 2) (r' + 1) : ℚ) =
            (giftArray (n' + 1) (r' + 2) : ℚ) +
              ((r' + 1 : ℕ) : ℚ) * (giftArray (n' + 2) r' : ℚ) := by
          conv_lhs => rw [giftArray]
          push_cast; rfl
        rw [hg, ← ihp (r' + 2), ← ihr]; linarith

private noncomputable def pSeq (d : ℕ) : ℚ[X] :=
  ∑ r ∈ Finset.range d, Bpoly (r + 1) (d - 1 - r)

private lemma L_pSeq_eq (d : ℕ) : L (pSeq d) = (a144503 d : ℚ) - 1 := by
  have hsum : ∀ (f : ℕ → ℚ[X]) (n : ℕ), L (∑ i ∈ Finset.range n, f i) = ∑ i ∈ Finset.range n, L (f i) := by
    intro f n; induction n with
    | zero => simp [L_zero]
    | succ n ih => rw [Finset.sum_range_succ, L_add, ih, Finset.sum_range_succ]
  unfold pSeq a144503
  rw [hsum, Finset.sum_range_succ]
  have h0 : (giftArray (d - d) d : ℚ) = 1 := by simp [giftArray]
  push_cast
  rw [h0]
  have heq : ∑ r ∈ Finset.range d, L (Bpoly (r + 1) (d - 1 - r)) =
      ∑ k ∈ Finset.range d, (giftArray (d - k) k : ℚ) := by
    rw [← Finset.sum_range_reflect (fun k => (giftArray (d - k) k : ℚ)) d]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [L_Bpoly_eq, show d - (d - 1 - r) = r + 1 by omega]
  linarith

private lemma pSeq_eval_zero (d : ℕ) (hd : 1 ≤ d) : (pSeq d).eval 0 = 1 := by
  unfold pSeq
  rw [eval_finsetSum, Finset.sum_eq_single 0]
  · simp [Bpoly, uPoly]
  · intro r _ hne
    cases r with
    | zero => exact absurd rfl hne
    | succ r' => simp [Bpoly, qPoly]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma pSeq_rec (d : ℕ) (hd : 1 ≤ d) :
    2 * (d : ℚ) * L (pSeq d) = L (pSeq (d + 1)) - L (pSeq (d - 1)) - 2 := by
  set sSeq : ℚ[X] := ∑ r ∈ Finset.range d, C ((d - r : ℕ) : ℚ) * Bpoly (r + 1) (d - 1 - r)
  -- (1) derivative (pSeq (d + 1)) = sSeq + pSeq (d + 1) - Bpoly (d + 1) 0
  have h1 : derivative (pSeq (d + 1)) = sSeq + pSeq (d + 1) - Bpoly (d + 1) 0 := by
    unfold pSeq
    simp only [Nat.add_sub_cancel]
    rw [map_sum, Finset.sum_range_succ (n := d)]
    have hsplit : ∀ r ∈ Finset.range d,
        derivative (Bpoly (r + 1) (d - r)) =
          C ((d - r : ℕ) : ℚ) * Bpoly (r + 1) (d - 1 - r) +
          (if r = 0 then 0 else Bpoly r (d + 1 - r)) := fun r hr => by
      rw [Finset.mem_range] at hr
      have hk : d - r = (d - 1 - r) + 1 := by omega
      rw [hk, Bpoly_succ, Bpoly_succ, derivative_mul, mul_assoc, derivative_mul,
        derivative_C, zero_mul, zero_add, derivative_pow, deriv_uPoly, mul_one]
      cases r with
      | zero =>
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_mul, pow_zero,
          derivative_one, mul_zero, add_zero, ↓reduceIte,
          show d - 1 - 0 + 1 = d - 0 by omega, mul_one]
        rw [show d - 0 - 1 = d - 1 - 0 by omega]
      | succ r' =>
        rw [Bpoly_succ]
        simp only [Nat.add_one_ne_zero, ↓reduceIte, derivative_pow, deriv_qPoly,
          Nat.add_sub_cancel]
        have hf : (((r' + 1).factorial : ℚ)⁻¹) * ((r' + 1 : ℕ) : ℚ) =
            ((r'.factorial : ℚ)⁻¹) := by
          have hfac : ((r' + 1).factorial : ℚ) = ((r' + 1 : ℕ) : ℚ) * (r'.factorial : ℚ) := by
            exact_mod_cast Nat.factorial_succ r'
          have hne1 : ((r' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have hne2 : (r'.factorial : ℚ) ≠ 0 := by positivity
          rw [hfac]; field_simp [hne1, hne2]
        have hterm2 : C ((r' + 1).factorial : ℚ)⁻¹ *
              (uPoly ^ (d - 1 - (r' + 1) + 1) * (C ((r' + 1 : ℕ) : ℚ) * qPoly ^ r' * uPoly)) =
            C (((r' + 1).factorial : ℚ)⁻¹ * ((r' + 1 : ℕ) : ℚ)) *
              uPoly ^ (d + 1 - (r' + 1)) * qPoly ^ r' := by
          rw [map_mul, show d + 1 - (r' + 1) = (d - 1 - (r' + 1) + 1) + 1 by omega, pow_succ]
          ring
        rw [show d - 1 - (r' + 1) + 1 = d - (r' + 1) by omega] at hterm2 ⊢
        rw [hterm2, hf]
        ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hlast : derivative (Bpoly (d + 1) 0) = Bpoly d 1 := by
      cases d with
      | zero => omega
      | succ d' =>
        rw [Bpoly_succ, Bpoly_succ]
        simp only [pow_zero, mul_one, derivative_mul, derivative_C, zero_mul, zero_add,
          derivative_pow, deriv_qPoly, Nat.add_sub_cancel]
        have hf : (((d' + 1).factorial : ℚ)⁻¹) * ((d' + 1 : ℕ) : ℚ) =
            ((d'.factorial : ℚ)⁻¹) := by
          have hfac : ((d' + 1).factorial : ℚ) = ((d' + 1 : ℕ) : ℚ) * (d'.factorial : ℚ) := by
            exact_mod_cast Nat.factorial_succ d'
          have hne1 : ((d' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have hne2 : (d'.factorial : ℚ) ≠ 0 := by positivity
          rw [hfac]; field_simp [hne1, hne2]
        rw [show C ((d' + 1).factorial : ℚ)⁻¹ * (C ((d' + 1 : ℕ) : ℚ) * qPoly ^ d' * uPoly) =
              C (((d' + 1).factorial : ℚ)⁻¹ * ((d' + 1 : ℕ) : ℚ)) * uPoly ^ 1 * qPoly ^ d' by
                rw [map_mul, pow_one]; ring, hf]
    have hshift : (∑ r ∈ Finset.range d, if r = 0 then (0 : ℚ[X]) else Bpoly r (d + 1 - r)) +
        Bpoly d 1 = ∑ r ∈ Finset.range d, Bpoly (r + 1) (d - r) := by
      cases d with
      | zero => omega
      | succ d' =>
        rw [Finset.sum_range_succ' _ d', if_pos rfl, add_zero, Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun r _ => ?_
          simp [show d' + 1 + 1 - (r + 1) = d' + 1 - r by omega]
        · simp
    rw [Nat.sub_self, hlast, Finset.sum_range_succ (n := d), Nat.sub_self]
    calc sSeq + ∑ r ∈ Finset.range d, (if r = 0 then 0 else Bpoly r (d + 1 - r)) + Bpoly d 1
        = sSeq + ((∑ r ∈ Finset.range d, if r = 0 then 0 else Bpoly r (d + 1 - r)) + Bpoly d 1) := by ring
      _ = sSeq + ∑ r ∈ Finset.range d, Bpoly (r + 1) (d - r) := by rw [hshift]
      _ = sSeq + ((∑ r ∈ Finset.range d, Bpoly (r + 1) (d - r)) + Bpoly (d + 1) 0) - Bpoly (d + 1) 0 := by ring
  -- (2) 2 * qPoly * pSeq (d - 1) = pSeq (d + 1) - pSeq (d - 1) - Bpoly (d + 1) 0 - derivative (Bpoly (d + 1) 0)
  have h2q : 2 * qPoly = uPoly ^ 2 - 1 := by
    unfold qPoly uPoly
    rw [show (2 : ℚ[X]) * (X + C (1 / 2 : ℚ) * X ^ 2) =
          2 * X + (C 2 * C (1 / 2 : ℚ)) * X ^ 2 by
        rw [show (2 : ℚ[X]) = C 2 from (map_ofNat (C : ℚ →+* ℚ[X]) 2).symm]; ring, ← map_mul]
    norm_num; ring
  have h2 : 2 * qPoly * pSeq (d - 1) =
      pSeq (d + 1) - pSeq (d - 1) - Bpoly (d + 1) 0 - derivative (Bpoly (d + 1) 0) := by
    rw [h2q, sub_mul, one_mul]
    have hlast : derivative (Bpoly (d + 1) 0) = Bpoly d 1 := by
      cases d with
      | zero => omega
      | succ d' =>
        rw [Bpoly_succ, Bpoly_succ]
        simp only [pow_zero, mul_one, derivative_mul, derivative_C, zero_mul, zero_add,
          derivative_pow, deriv_qPoly, Nat.add_sub_cancel]
        have hf : (((d' + 1).factorial : ℚ)⁻¹) * ((d' + 1 : ℕ) : ℚ) =
            ((d'.factorial : ℚ)⁻¹) := by
          have hfac : ((d' + 1).factorial : ℚ) = ((d' + 1 : ℕ) : ℚ) * (d'.factorial : ℚ) := by
            exact_mod_cast Nat.factorial_succ d'
          have hne1 : ((d' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have hne2 : (d'.factorial : ℚ) ≠ 0 := by positivity
          rw [hfac]; field_simp [hne1, hne2]
        rw [show C ((d' + 1).factorial : ℚ)⁻¹ * (C ((d' + 1 : ℕ) : ℚ) * qPoly ^ d' * uPoly) =
              C (((d' + 1).factorial : ℚ)⁻¹ * ((d' + 1 : ℕ) : ℚ)) * uPoly ^ 1 * qPoly ^ d' by
                rw [map_mul, pow_one]; ring, hf]
    have hu2 : uPoly ^ 2 * pSeq (d - 1) = pSeq (d + 1) - Bpoly (d + 1) 0 - Bpoly d 1 := by
      unfold pSeq
      simp only [Nat.add_sub_cancel]
      rw [Finset.mul_sum, Finset.sum_range_succ, Nat.sub_self]
      cases d with
      | zero => omega
      | succ d' =>
        simp only [Nat.add_sub_cancel]
        rw [Finset.sum_range_succ]
        have hterm : ∑ r ∈ Finset.range d', uPoly ^ 2 * Bpoly (r + 1) (d' - 1 - r) =
            ∑ r ∈ Finset.range d', Bpoly (r + 1) (d' + 1 - r) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [Finset.mem_range] at hr
          rw [Bpoly_succ, Bpoly_succ, show d' + 1 - r = (d' - 1 - r) + 2 by omega, pow_add]; ring
        rw [hterm, show d' + 1 - d' = 1 by omega]
        ring
    rw [hu2, hlast]; ring
  -- (3) 2 * d * pSeq d = 2 * sSeq + 2 * qPoly * pSeq (d - 1)
  have h3 : C (2 * (d : ℚ)) * pSeq d = 2 * sSeq + 2 * qPoly * pSeq (d - 1) := by
    have hq_shift : 2 * qPoly * pSeq (d - 1) =
        ∑ r ∈ Finset.range d, C (2 * (r : ℚ)) * Bpoly (r + 1) (d - 1 - r) := by
      unfold pSeq
      rw [Finset.mul_sum]
      cases d with
      | zero => omega
      | succ d' =>
        simp only [Nat.add_sub_cancel]
        rw [Finset.sum_range_succ' _ d']
        simp only [Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_range] at hr
        rw [Bpoly_succ, Bpoly_succ]
        have hf : ((r.factorial : ℚ)⁻¹) =
            ((r + 1 : ℕ) : ℚ) * (((r + 1).factorial : ℚ)⁻¹) := by
          have hfac : ((r + 1).factorial : ℚ) = ((r + 1 : ℕ) : ℚ) * (r.factorial : ℚ) := by
            exact_mod_cast Nat.factorial_succ r
          have hne1 : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have hne2 : (r.factorial : ℚ) ≠ 0 := by positivity
          rw [hfac]; field_simp [hne1, hne2]
        rw [show d' - (r + 1) = d' - 1 - r by omega,
            show (2 : ℚ[X]) = C 2 from (map_ofNat (C : ℚ →+* ℚ[X]) 2).symm,
            show C (2 * ((r + 1 : ℕ) : ℚ)) = C 2 * C ((r + 1 : ℕ) : ℚ) by rw [map_mul],
            hf, map_mul, show qPoly ^ (r + 1) = qPoly * qPoly ^ r by rw [pow_succ']]
        ring
    rw [hq_shift]
    unfold sSeq pSeq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [show (2 : ℚ[X]) = C 2 from (map_ofNat (C : ℚ →+* ℚ[X]) 2).symm,
        ← mul_assoc, ← map_mul, ← add_mul, ← map_add]
    congr 2
    have hsub : ((d - r : ℕ) : ℚ) = (d : ℚ) - (r : ℚ) := by
      have : ((d - r : ℕ) : ℚ) + (r : ℚ) = (d : ℚ) := by exact_mod_cast (show d - r + r = d by omega)
      linarith
    rw [hsub]; ring
  have hcomb : C (2 * (d : ℚ)) * pSeq d =
      pSeq (d + 1) - pSeq (d - 1) + 2 * (derivative (pSeq (d + 1)) - pSeq (d + 1)) -
      (derivative (Bpoly (d + 1) 0) - Bpoly (d + 1) 0) := by
    rw [h3, h2]
    linear_combination -2 * h1
  have hL := congrArg L hcomb
  rw [L_C_mul, L_sub, L_add, L_sub,
    show (2 : ℚ[X]) = C 2 from (map_ofNat (C : ℚ →+* ℚ[X]) 2).symm, L_C_mul, L_sub, L_sub,
    L_deriv (pSeq (d + 1)), L_deriv (Bpoly (d + 1) 0),
    pSeq_eval_zero (d + 1) (by omega)] at hL
  have hBeval0 : (Bpoly (d + 1) 0).eval 0 = 0 := by
    cases d with
    | zero => omega
    | succ d' => simp [Bpoly, qPoly]
  rw [hBeval0] at hL
  linarith

private lemma a144503_eq_giftExchange (n : ℕ) : (a144503 n : ℤ) = giftExchange n := by
  have hq : ∀ n : ℕ, (a144503 n : ℚ) = (giftExchange n : ℚ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simp [a144503, giftArray, giftExchange]
      | 1 => norm_num [a144503, giftArray, giftExchange, Finset.sum_range_succ]
      | k + 2 =>
        have hrec := pSeq_rec (k + 1) (by omega)
        rw [show k + 1 + 1 = k + 2 by omega, show k + 1 - 1 = k by omega,
          L_pSeq_eq (k + 1), L_pSeq_eq (k + 2), L_pSeq_eq k,
          ih (k + 1) (by omega), ih k (by omega)] at hrec
        unfold giftExchange
        push_cast at hrec ⊢
        linarith
  exact_mod_cast hq n

/-! ### Part 4: Laplace integral of `U_{n-1}(x + 1)` and main theorem -/

private lemma integral_pow_mul_exp_neg (m : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ m / Real.exp x = (m.factorial : ℝ) := by
  have h1 := Real.Gamma_eq_integral (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h1
  rw [h1]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [Set.mem_Ioi] at hx
  have hrp : x ^ ((m : ℝ) + 1 - 1) = x ^ m := by
    rw [show (m : ℝ) + 1 - 1 = (m : ℝ) by ring, Real.rpow_natCast]
  rw [hrp, Real.exp_neg, div_eq_mul_inv, mul_comm]

private lemma integrableOn_pow_mul_exp_neg (m : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ m / Real.exp x) (Set.Ioi 0) := by
  have h := Real.GammaIntegral_convergent (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  rw [Set.mem_Ioi] at hx
  simp only [Real.exp_neg, show (m : ℝ) + 1 - 1 = (m : ℝ) by ring, Real.rpow_natCast,
    div_eq_mul_inv, mul_comm]

private lemma L_eq_integral (p : ℚ[X]) :
    (L p : ℝ) = ∫ x in Set.Ioi (0 : ℝ), (p.map (Rat.castHom ℝ)).eval x / Real.exp x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [L_add, Rat.cast_add, hp, hq]
    have hint : ∀ r : ℚ[X],
        IntegrableOn (fun x : ℝ => (r.map (Rat.castHom ℝ)).eval x / Real.exp x) (Set.Ioi 0) := by
      intro r
      induction r using Polynomial.induction_on' with
      | add r1 r2 h1 h2 =>
        refine (h1.add h2).congr_fun (fun x _ => ?_) measurableSet_Ioi
        simp [eval_add, add_div]
      | monomial m c =>
        exact IntegrableOn.congr_fun ((integrableOn_pow_mul_exp_neg m).const_mul (c : ℝ))
          (fun x _ => by simp [eval_monomial, mul_div_assoc]) measurableSet_Ioi
    rw [← integral_add (hint p) (hint q)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp [eval_add, add_div]
  | monomial m c =>
    rw [L_monomial, Rat.cast_mul, Rat.cast_natCast, ← integral_pow_mul_exp_neg m,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp [eval_monomial, mul_div_assoc]

private lemma chebU_deriv_ids (m : ℕ) :
    (X * derivative (Chebyshev.U ℚ ((m + 1 : ℕ) : ℤ)) -
      derivative (Chebyshev.U ℚ (m : ℤ)) = ((m + 1 : ℕ) : ℚ[X]) * Chebyshev.U ℚ ((m + 1 : ℕ) : ℤ)) ∧
    (derivative (Chebyshev.U ℚ ((m + 1 : ℕ) : ℤ)) -
      X * derivative (Chebyshev.U ℚ (m : ℤ)) = ((m + 2 : ℕ) : ℚ[X]) * Chebyshev.U ℚ (m : ℤ)) := by
  induction m with
  | zero =>
    constructor <;>
    · simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Chebyshev.U_zero, Chebyshev.U_one,
        derivative_one, derivative_mul, derivative_ofNat, derivative_X, zero_mul, zero_add,
        mul_one, sub_zero, one_mul]
      ring
  | succ m ih =>
    rcases ih with ⟨h1, h2⟩
    have hrec := Chebyshev.U_add_two ℚ (m : ℤ)
    rw [show (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) by push_cast; ring,
        show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring] at hrec
    have hd : derivative (Chebyshev.U ℚ ((m + 2 : ℕ) : ℤ)) =
        2 * Chebyshev.U ℚ ((m + 1 : ℕ) : ℤ) +
        2 * X * derivative (Chebyshev.U ℚ ((m + 1 : ℕ) : ℤ)) -
        derivative (Chebyshev.U ℚ (m : ℤ)) := by
      rw [hrec, map_sub, derivative_mul, derivative_mul, derivative_ofNat, derivative_X]
      ring
    constructor
    · rw [hd]
      have : X * (2 * Chebyshev.U ℚ ((m + 1 : ℕ) : ℤ) +
              2 * X * derivative (Chebyshev.U ℚ ((m + 1 : ℕ) : ℤ)) -
              derivative (Chebyshev.U ℚ (m : ℤ))) -
            derivative (Chebyshev.U ℚ ((m + 1 : ℕ) : ℤ)) =
          2 * X * Chebyshev.U ℚ ((m + 1 : ℕ) : ℤ) +
          2 * X * (X * derivative (Chebyshev.U ℚ ((m + 1 : ℕ) : ℤ)) -
            derivative (Chebyshev.U ℚ (m : ℤ))) -
          (derivative (Chebyshev.U ℚ ((m + 1 : ℕ) : ℤ)) -
            X * derivative (Chebyshev.U ℚ (m : ℤ))) := by ring
      rw [this, h1, h2]
      push_cast at hrec ⊢
      rw [show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by ring]
      linear_combination ((m : ℚ[X]) + 2) * hrec.symm
    · rw [hd]
      have : 2 * Chebyshev.U ℚ ((m + 1 : ℕ) : ℤ) +
              2 * X * derivative (Chebyshev.U ℚ ((m + 1 : ℕ) : ℤ)) -
              derivative (Chebyshev.U ℚ (m : ℤ)) -
            X * derivative (Chebyshev.U ℚ ((m + 1 : ℕ) : ℤ)) =
          2 * Chebyshev.U ℚ ((m + 1 : ℕ) : ℤ) +
          (X * derivative (Chebyshev.U ℚ ((m + 1 : ℕ) : ℤ)) -
            derivative (Chebyshev.U ℚ (m : ℤ))) := by ring
      rw [this, h1]
      push_cast; ring

private lemma chebU_eval_one (m : ℕ) : (Chebyshev.U ℚ (m : ℤ)).eval 1 = (m : ℚ) + 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [Chebyshev.U_zero]
    | 1 => norm_num [Chebyshev.U_one]
    | k + 2 =>
      have hrec := Chebyshev.U_add_two ℚ (k : ℤ)
      rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by push_cast; ring,
          show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hrec
      rw [hrec, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X,
        ih (k + 1) (by omega), ih k (by omega)]
      push_cast; ring

private lemma giftExchange_eq_L (n : ℕ) :
    (giftExchange n : ℚ) = 1 + L ((Chebyshev.U ℚ ((n : ℤ) - 1)).comp (X + 1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp [giftExchange, Chebyshev.U_neg_one, L_zero]
    | 1 =>
      simp [giftExchange, Chebyshev.U_zero, L_one]
      norm_num
    | 2 =>
      have hU1 : ((Chebyshev.U ℚ (1 : ℤ)).comp (X + 1)) = 2 * X + 2 := by
        rw [Chebyshev.U_one, mul_comp, ofNat_comp, X_comp]; ring
      rw [show ((2 : ℕ) : ℤ) - 1 = 1 by norm_num, hU1,
        show (2 * X + 2 : ℚ[X]) = monomial 1 2 + monomial 0 2 by
          rw [monomial_zero_left, ← C_mul_X_pow_eq_monomial, pow_one,
            show (2 : ℚ[X]) = C 2 from (map_ofNat (C : ℚ →+* ℚ[X]) 2).symm],
        L_add, L_monomial, L_monomial]
      norm_num [giftExchange]
    | k + 3 =>
      have hdiff : derivative (Chebyshev.U ℚ ((k + 2 : ℕ) : ℤ)) -
          derivative (Chebyshev.U ℚ (k : ℤ)) =
          ((2 * (k + 2) : ℕ) : ℚ[X]) * Chebyshev.U ℚ ((k + 1 : ℕ) : ℤ) := by
        have hA := (chebU_deriv_ids (k + 1)).2
        have hB := (chebU_deriv_ids k).1
        push_cast at hA hB ⊢
        rw [show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by ring] at hA
        linear_combination hA + hB
      have hcomp := congrArg (fun p : ℚ[X] => p.comp (X + 1)) hdiff
      simp only [sub_comp, mul_comp, natCast_comp] at hcomp
      have hdc : ∀ p : ℚ[X], (derivative p).comp (X + 1) = derivative (p.comp (X + 1)) := fun p => by
        rw [derivative_comp, derivative_add, derivative_X, derivative_one, add_zero, one_mul]
      rw [hdc, hdc] at hcomp
      have hL := congrArg L hcomp
      rw [L_sub, L_deriv, L_deriv,
        show ((2 * (k + 2) : ℕ) : ℚ[X]) = C ((2 * (k + 2) : ℕ) : ℚ) from
          (map_natCast (C : ℚ →+* ℚ[X]) _).symm,
        L_C_mul] at hL
      have hev1 : ((Chebyshev.U ℚ ((k + 2 : ℕ) : ℤ)).comp (X + 1)).eval 0 = (k : ℚ) + 3 := by
        rw [eval_comp, eval_add, eval_X, eval_one, zero_add, chebU_eval_one]; push_cast; ring
      have hev2 : ((Chebyshev.U ℚ (k : ℤ)).comp (X + 1)).eval 0 = (k : ℚ) + 1 := by
        rw [eval_comp, eval_add, eval_X, eval_one, zero_add, chebU_eval_one]
      rw [hev1, hev2] at hL
      have ih1 := ih (k + 2) (by omega)
      have ih2 := ih (k + 1) (by omega)
      rw [show ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) by omega] at ih1
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega] at ih2
      rw [show ((k + 3 : ℕ) : ℤ) - 1 = ((k + 2 : ℕ) : ℤ) by omega]
      unfold giftExchange
      rw [show k + 1 + 1 = k + 2 by rfl]
      push_cast at hL ih1 ih2 ⊢
      rw [ih1, ih2]
      linarith

private lemma giftExchange_integral (n : ℕ) :
    (giftExchange n : ℝ) =
      1 + ∫ x in Set.Ioi (0 : ℝ),
        (Chebyshev.U ℝ ((n : ℤ) - 1)).eval (x + 1) / Real.exp x := by
  have hq := congrArg (fun q : ℚ => (q : ℝ)) (giftExchange_eq_L n)
  simp only [Rat.cast_intCast, Rat.cast_add, Rat.cast_one, L_eq_integral] at hq
  rw [hq]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  have hmap : (((Chebyshev.U ℚ ((n : ℤ) - 1)).comp (X + 1)).map (Rat.castHom ℝ)) =
      (Chebyshev.U ℝ ((n : ℤ) - 1)).comp (X + 1) := by
    rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
      Chebyshev.map_U]
  rw [hmap, eval_comp, eval_add, eval_X, eval_one]

end OMA.P_oeis_a144503_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a144503_c2.main :=
  ⟨OMA.P_oeis_a144503_c2.giftExchange_integral,
   OMA.P_oeis_a144503_c2.rowEGF_zero,
   OMA.P_oeis_a144503_c2.rowEGF_step,
   OMA.P_oeis_a144503_c2.a144503_eq_giftExchange,
   fun n => by
     rw [show (OMA.S_oeis_a144503_c2.a144503 n : ℝ) = (OMA.S_oeis_a144503_c2.giftExchange n : ℝ) by
       exact_mod_cast OMA.P_oeis_a144503_c2.a144503_eq_giftExchange n]
     exact OMA.P_oeis_a144503_c2.giftExchange_integral n⟩
