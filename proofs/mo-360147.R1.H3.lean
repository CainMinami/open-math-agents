-- Credit: @CainMinami
import OMAReductions.R_mo_360147_R1

section LegendrePoly
open Polynomial OMA.S_mo_360147 OMA.R_mo_360147_R1

noncomputable def legendre (l : ℕ) : Polynomial ℝ := legendreDeriv l 0

lemma legendreDeriv_succ (l k : ℕ) :
    derivative (legendreDeriv l k) = legendreDeriv l (k + 1) := by
  unfold legendreDeriv
  rw [derivative_C_mul, ← Function.iterate_succ_apply' derivative (l + k)]
  rfl

lemma legendreDeriv_natDegree_le (l k : ℕ) :
    (legendreDeriv l k).natDegree ≤ l - k := by
  unfold legendreDeriv
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_iterate_derivative _ _).trans ?_
  rw [(rod_data l).1]
  omega

lemma legendreDeriv_coeff_top (l k : ℕ) (hk : k ≤ l) :
    (legendreDeriv l k).coeff (l - k) =
      ((2 * l).factorial : ℝ) / ((2 : ℝ) ^ l * (l.factorial : ℝ) * ((l - k).factorial : ℝ)) := by
  unfold legendreDeriv
  rw [coeff_C_mul, coeff_iterate_derivative, show l - k + (l + k) = 2 * l by omega]
  have hd := rod_data l
  rw [← hd.1, coeff_natDegree, hd.2, hd.1, nsmul_eq_mul, mul_one]
  have hf : ((l - k).factorial : ℝ) * ((2 * l).descFactorial (l + k) : ℝ) = ((2 * l).factorial : ℝ) := by
    have ht := Nat.factorial_mul_descFactorial (show l + k ≤ 2 * l by omega)
    rw [show 2 * l - (l + k) = l - k by omega] at ht
    exact_mod_cast ht
  have h1 : (2 : ℝ) ^ l * (l.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((l - k).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

lemma legendreDeriv_natDegree (l k : ℕ) (hk : k ≤ l) :
    (legendreDeriv l k).natDegree = l - k := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (legendreDeriv_natDegree_le l k) ?_
  rw [legendreDeriv_coeff_top l k hk]
  positivity

private lemma descFactorial_succ_succ_nat (n m : ℕ) :
    (n + 1).descFactorial (m + 1) = (n + 1) * n.descFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ (n + 1) (m + 1), ih, Nat.descFactorial_succ n m,
      show n + 1 - (m + 1) = n - m by omega]
    ring

lemma legendreDeriv_eval_one (l k : ℕ) (hk : k ≤ l) :
    (legendreDeriv l k).eval 1 =
      ((l + k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((l - k).factorial : ℝ)) := by
  unfold legendreDeriv
  have hfac : (X ^ 2 - 1 : Polynomial ℝ) ^ l = (X - 1) ^ l * (X + 1) ^ l := by
    rw [← mul_pow]; ring_nf
  rw [eval_mul, eval_C, hfac, Polynomial.iterate_derivative_mul, eval_finsetSum]
  have hterm : ∀ i ∈ Finset.range (l + k + 1),
      ((l + k).choose i • (derivative^[l + k - i] ((X - 1 : Polynomial ℝ) ^ l) *
        derivative^[i] ((X + 1 : Polynomial ℝ) ^ l))).eval 1 =
      if i = k then
        ((l + k).choose k : ℝ) * (l.factorial : ℝ) * ((l.descFactorial k : ℝ) * (2 : ℝ) ^ (l - k))
      else 0 := by
    intro i hi
    have hi_le : i ≤ l + k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [nsmul_eq_mul, eval_mul, eval_natCast, eval_mul]
    by_cases hik : i = k
    · subst hik
      rw [if_pos rfl, show l + i - i = l by omega]
      have hdeg1 : ((X - 1 : Polynomial ℝ) ^ l).natDegree = l := by
        rw [natDegree_pow, ← map_one (C : ℝ →+* Polynomial ℝ), natDegree_X_sub_C, mul_one]
      have hlc1 : ((X - 1 : Polynomial ℝ) ^ l).leadingCoeff = 1 := by
        rw [leadingCoeff_pow, ← map_one (C : ℝ →+* Polynomial ℝ), leadingCoeff_X_sub_C, one_pow]
      rw [top_part _ l hdeg1, hlc1, mul_one, eval_C]
      have hder : ∀ n (a : ℝ) m,
          (derivative^[m] ((X + C a : Polynomial ℝ) ^ n)).eval 1 =
            (n.descFactorial m : ℝ) * (1 + a) ^ (n - m) := by
        intro n a m
        induction m generalizing n with
        | zero => simp
        | succ m ih =>
          cases n with
          | zero => simp [Function.iterate_succ_apply]
          | succ n =>
            rw [Function.iterate_succ_apply]
            have hd : derivative ((X + C a : Polynomial ℝ) ^ (n + 1)) =
                C ((n + 1 : ℕ) : ℝ) * (X + C a) ^ n := by
              rw [derivative_pow, derivative_add, derivative_X, derivative_C, add_zero, mul_one,
                Nat.add_sub_cancel]
            rw [hd, iterate_derivative_C_mul, eval_mul, eval_C, ih n,
              descFactorial_succ_succ_nat]
            push_cast
            ring
      have hp1 : (X + 1 : Polynomial ℝ) = X + C 1 := by simp
      rw [hp1, hder l 1 i]
      norm_num
      ring
    · rw [if_neg hik]
      rcases lt_or_gt_of_ne hik with hlt | hgt
      · have hgt' : l < l + k - i := by omega
        have hdeg : ((X - 1 : Polynomial ℝ) ^ l).natDegree < l + k - i := by
          rw [natDegree_pow, ← map_one (C : ℝ →+* Polynomial ℝ), natDegree_X_sub_C, mul_one]
          exact hgt'
        rw [iterate_derivative_eq_zero hdeg, eval_zero, zero_mul, mul_zero]
      · have hlt' : l + k - i < l := by omega
        have hz := jet_zero (X - 1) 1 1 (by simp) l (l + k - i) hlt'
        rw [mul_one] at hz
        rw [hz, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (l + k + 1)) k,
    if_pos (Finset.mem_range.mpr (by omega))]
  have hchoose : ((l + k).choose k : ℝ) * (k.factorial : ℝ) * (l.factorial : ℝ) = ((l + k).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ l + k by omega)
    rw [show l + k - k = l by omega] at h
    exact_mod_cast h
  have hdesc : ((l - k).factorial : ℝ) * (l.descFactorial k : ℝ) = (l.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hk
  have hpow : (2 : ℝ) ^ k * (2 : ℝ) ^ (l - k) = (2 : ℝ) ^ l := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  have hnz1 : (2 : ℝ) ^ l * (l.factorial : ℝ) ≠ 0 := by positivity
  have hnz2 : (2 : ℝ) ^ k * (k.factorial : ℝ) * ((l - k).factorial : ℝ) ≠ 0 := by positivity
  have hkey : ((l + k).choose k : ℝ) * (l.factorial : ℝ) * ((l.descFactorial k : ℝ) * (2 : ℝ) ^ (l - k)) *
      ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((l - k).factorial : ℝ)) =
      ((l + k).factorial : ℝ) * ((2 : ℝ) ^ l * (l.factorial : ℝ)) := by
    calc _ = (((l + k).choose k : ℝ) * (k.factorial : ℝ) * (l.factorial : ℝ)) *
            (((l - k).factorial : ℝ) * (l.descFactorial k : ℝ)) *
            ((2 : ℝ) ^ k * (2 : ℝ) ^ (l - k)) := by ring
      _ = ((l + k).factorial : ℝ) * (l.factorial : ℝ) * (2 : ℝ) ^ l := by rw [hchoose, hdesc, hpow]
      _ = _ := by ring
  have hlf : (l.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  apply mul_right_cancel₀ hlf
  linarith

lemma legendre_eval_one (l : ℕ) : (legendre l).eval 1 = 1 := by
  have h := legendreDeriv_eval_one l 0 (Nat.zero_le l)
  simp [legendre] at h ⊢
  rw [h]
  field_simp

lemma coeff_comp_neg_X (p : Polynomial ℝ) (i : ℕ) :
    (p.comp (-X)).coeff i = (-1 : ℝ) ^ i * p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [add_comp, hp, hq]; ring
  | monomial n a =>
    rw [monomial_comp, neg_eq_neg_one_mul, mul_pow,
      show (-1 : Polynomial ℝ) ^ n = C ((-1 : ℝ) ^ n) by simp,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : i = n
    · subst h; simp; ring
    · simp [h, Ne.symm h]

lemma iterate_derivative_comp_neg_X (n : ℕ) (p : Polynomial ℝ) :
    (derivative^[n] p).comp (-X) = C ((-1 : ℝ) ^ n) * derivative^[n] (p.comp (-X)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hstep : ∀ q : Polynomial ℝ, (derivative q).comp (-X) = - derivative (q.comp (-X)) := by
      intro q
      have h := derivative_comp q (-X)
      simp only [derivative_neg, derivative_X] at h
      linear_combination h
    rw [hstep, ih, derivative_C_mul, pow_succ]
    simp only [map_mul, map_neg, map_one]
    ring

lemma legendreDeriv_comp_neg_X (l k : ℕ) :
    (legendreDeriv l k).comp (-X) = C ((-1 : ℝ) ^ (l + k)) * legendreDeriv l k := by
  unfold legendreDeriv
  have heven : (((X ^ 2 - 1 : Polynomial ℝ) ^ l).comp (-X)) = (X ^ 2 - 1) ^ l := by
    simp [pow_comp, sub_comp, X_comp]
  rw [mul_comp, C_comp, iterate_derivative_comp_neg_X, heven]
  ring

lemma legendreDeriv_coeff_eq_zero_of_odd (l k i : ℕ) (hodd : (l + k + i) % 2 = 1) :
    (legendreDeriv l k).coeff i = 0 := by
  have h1 := congrArg (fun p : Polynomial ℝ => p.coeff i) (legendreDeriv_comp_neg_X l k)
  rw [coeff_comp_neg_X, coeff_C_mul] at h1
  have hpow : (-1 : ℝ) ^ (l + k) = -((-1 : ℝ) ^ i) := by
    rcases Nat.even_or_odd (l + k) with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hi : Odd i := by rw [Nat.odd_iff]; omega
      rcases hi with ⟨b, hb⟩
      rw [ha, hb, pow_add, pow_add, pow_mul]; norm_num
      rw [← mul_pow]; norm_num
    · have hi : Even i := by rw [Nat.even_iff]; omega
      rcases hi with ⟨b, hb⟩
      rw [ha, hb, pow_add, pow_add, pow_mul]; norm_num
      rw [← mul_pow]; norm_num
  rw [hpow] at h1
  have hne : (-1 : ℝ) ^ i ≠ 0 := pow_ne_zero i (by norm_num)
  have hzero : (-1 : ℝ) ^ i * (legendreDeriv l k).coeff i = 0 := by linarith
  exact (mul_eq_zero.mp hzero).resolve_left hne

lemma legendre_eval_neg_one (l : ℕ) : (legendre l).eval (-1) = (-1 : ℝ) ^ l := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval 1) (legendreDeriv_comp_neg_X l 0)
  simp only [eval_comp, eval_neg, eval_X, eval_mul, eval_C, add_zero] at h
  change (legendre l).eval (-1) = (-1 : ℝ) ^ l * (legendre l).eval 1 at h
  rw [legendre_eval_one, mul_one] at h
  exact h

private lemma iter_deriv_mul_X_sq_sub_one (n : ℕ) (p : Polynomial ℝ) :
    derivative^[n + 2] (p * (X ^ 2 - 1)) =
      derivative^[n + 2] p * (X ^ 2 - 1) +
      C (2 * ((n + 2 : ℕ) : ℝ)) * X * derivative^[n + 1] p +
      C ((((n + 2) * (n + 1) : ℕ) : ℝ)) * derivative^[n] p := by
  induction n with
  | zero =>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Nat.zero_add,
      Nat.cast_ofNat, mul_one]
    simp only [derivative_add, derivative_mul, derivative_sub, derivative_pow, derivative_X,
      derivative_one, derivative_C, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, sub_zero,
      zero_mul, zero_add]
    have h4 : C (2 * 2 : ℝ) = C (2 : ℝ) + C (2 : ℝ) := by rw [← map_add]; norm_num
    rw [h4]
    ring
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, Function.iterate_succ_apply' derivative (n + 2), ih]
    simp only [derivative_add, derivative_mul, derivative_sub, derivative_pow, derivative_X,
      derivative_one, derivative_C, zero_mul, zero_add, Nat.cast_ofNat, Nat.reduceSub, pow_one,
      mul_one, sub_zero]
    rw [← Function.iterate_succ_apply' derivative (n + 2),
        ← Function.iterate_succ_apply' derivative (n + 1),
        ← Function.iterate_succ_apply' derivative n]
    have ha : C (2 * ((n + 3 : ℕ) : ℝ)) = C (2 * ((n + 2 : ℕ) : ℝ)) + C 2 := by
      rw [← map_add]; congr 1; push_cast; ring
    have hb : C ((((n + 3) * (n + 2) : ℕ) : ℝ)) =
        C (2 * ((n + 2 : ℕ) : ℝ)) + C ((((n + 2) * (n + 1) : ℕ) : ℝ)) := by
      rw [← map_add]; congr 1; push_cast; ring
    rw [show n + 2 + 1 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega, ha, hb]
    ring

lemma legendreDeriv_ode (l k : ℕ) (hk : k ≤ l) :
    (1 - X ^ 2) * legendreDeriv l (k + 2) -
      C (2 * ((k + 1 : ℕ) : ℝ)) * X * legendreDeriv l (k + 1) +
      C (((l - k) * (l + k + 1) : ℕ) : ℝ) * legendreDeriv l k = 0 := by
  by_cases hl : l = 0
  · subst hl
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    unfold legendreDeriv
    simp [Function.iterate_succ_apply]
  · set R : Polynomial ℝ := (X ^ 2 - 1) ^ l
    have hR : derivative R * (X ^ 2 - 1) = C (2 * (l : ℝ)) * (R * X) := by
      have h1 : l = (l - 1) + 1 := by omega
      have hd : derivative R = C (l : ℝ) * (X ^ 2 - 1) ^ (l - 1) * (C 2 * X) := by
        dsimp only [R]
        rw [derivative_pow, derivative_sub, derivative_pow, derivative_X, derivative_one]
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, sub_zero]
      rw [hd]
      have hp : (X ^ 2 - 1 : Polynomial ℝ) ^ (l - 1) * (X ^ 2 - 1) = R := by
        dsimp only [R]; conv_rhs => rw [h1, pow_succ]
      rw [map_mul]
      calc C (l : ℝ) * (X ^ 2 - 1) ^ (l - 1) * (C 2 * X) * (X ^ 2 - 1)
          = C 2 * C (l : ℝ) * (((X ^ 2 - 1) ^ (l - 1) * (X ^ 2 - 1)) * X) := by ring
        _ = C 2 * C (l : ℝ) * (R * X) := by rw [hp]
    have hdiff := congrArg (derivative^[l + k + 1]) hR
    have hidx : l + k + 1 = (l - 1 + k) + 2 := by omega
    rw [hidx, iter_deriv_mul_X_sq_sub_one, iterate_derivative_C_mul,
      Polynomial.iterate_derivative_mul_X] at hdiff
    have hs1 : derivative^[l - 1 + k + 2] (derivative R) = derivative^[l + (k + 2)] R := by
      rw [← Function.iterate_succ_apply derivative (l - 1 + k + 2) R]; congr 1; omega
    have hs2 : derivative^[l - 1 + k + 1] (derivative R) = derivative^[l + (k + 1)] R := by
      rw [← Function.iterate_succ_apply derivative (l - 1 + k + 1) R]; congr 1; omega
    have hs3 : derivative^[l - 1 + k] (derivative R) = derivative^[l + k] R := by
      rw [← Function.iterate_succ_apply derivative (l - 1 + k) R]; congr 1; omega
    have hs4 : derivative^[l - 1 + k + 2] R = derivative^[l + (k + 1)] R := by congr 1; omega
    have hs5 : derivative^[l - 1 + k + 2 - 1] R = derivative^[l + k] R := by congr 1; omega
    have hc1 : l - 1 + k + 2 = l + k + 1 := by omega
    have hc2 : l - 1 + k + 1 = l + k := by omega
    rw [hs1, hs2, hs3, hs4, hs5, hc1, hc2, nsmul_eq_mul] at hdiff
    have hcast_n : ((l + k + 1 : ℕ) : Polynomial ℝ) = C ((l + k + 1 : ℕ) : ℝ) := by
      simp
    rw [hcast_n] at hdiff
    unfold legendreDeriv
    set a := C (1 / ((2 : ℝ) ^ l * (l.factorial : ℝ)))
    have hscale := congrArg (a * ·) hdiff
    have hlin : C (((l - k) * (l + k + 1) : ℕ) : ℝ) =
        C (2 * (l : ℝ)) * C ((l + k + 1 : ℕ) : ℝ) - C (((l + k + 1) * (l + k) : ℕ) : ℝ) := by
      rw [← map_mul, ← map_sub]; congr 1
      rw [Nat.cast_mul, Nat.cast_sub hk]
      push_cast; ring
    have hlin2 : C (2 * ((k + 1 : ℕ) : ℝ)) =
        C (2 * ((l + k + 1 : ℕ) : ℝ)) - C (2 * (l : ℝ)) := by
      rw [← map_sub]; congr 1; push_cast; ring
    rw [hlin, hlin2]
    linear_combination -hscale

lemma legendre_zero : legendre 0 = 1 := by
  unfold legendre legendreDeriv
  simp

lemma legendre_one : legendre 1 = X := by
  unfold legendre legendreDeriv
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, add_zero,
    Function.iterate_one, derivative_sub, derivative_pow, derivative_X, derivative_one,
    Nat.cast_ofNat, Nat.reduceSub, sub_zero]
  rw [← mul_assoc, ← C_mul]
  norm_num

lemma poly_expand_legendre : ∀ (n : ℕ) (p : Polynomial ℝ), p.natDegree ≤ n →
    ∃ c : ℕ → ℝ, p = ∑ j ∈ Finset.range (n + 1), C (c j) * legendre j := by
  intro n
  induction n with
  | zero =>
    intro p hp
    refine ⟨fun _ => p.coeff 0, ?_⟩
    rw [Finset.sum_range_one, legendre_zero, mul_one]
    exact eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
  | succ n ih =>
    intro p hp
    have hdeg : (legendre (n + 1)).natDegree = n + 1 := by
      simpa [legendre] using legendreDeriv_natDegree (n + 1) 0 (Nat.zero_le _)
    have hlc_ne : (legendre (n + 1)).leadingCoeff ≠ 0 := by
      rw [leadingCoeff_ne_zero]
      intro hz
      have h1 := legendre_eval_one (n + 1)
      rw [hz, eval_zero] at h1
      norm_num at h1
    set α := p.coeff (n + 1) / (legendre (n + 1)).leadingCoeff
    set q := p - C α * legendre (n + 1)
    have hqdeg : q.natDegree ≤ n := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · have hle : q.natDegree ≤ n + 1 := by
          refine (natDegree_sub_le _ _).trans (max_le hp ?_)
          exact (natDegree_C_mul_le _ _).trans hdeg.le
        have htop : q.coeff (n + 1) = 0 := by
          simp only [q, coeff_sub, coeff_C_mul]
          rw [show (legendre (n + 1)).coeff (n + 1) = (legendre (n + 1)).leadingCoeff by
            have := @coeff_natDegree ℝ _ (legendre (n + 1)); rwa [hdeg] at this]
          dsimp only [α]
          field_simp
          ring
        by_contra hgt
        have heq : q.natDegree = n + 1 := by omega
        have hnz : q.coeff q.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hq0
        rw [heq] at hnz
        exact hnz htop
    obtain ⟨c, hc⟩ := ih q hqdeg
    refine ⟨fun j => if j = n + 1 then α else c j, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [if_pos rfl]
    have hsum : ∑ x ∈ Finset.range (n + 1), C (if x = n + 1 then α else c x) * legendre x =
        ∑ x ∈ Finset.range (n + 1), C (c x) * legendre x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [if_neg (ne_of_lt (Finset.mem_range.mp hx))]
    rw [hsum, ← hc]
    dsimp [q]
    ring

lemma legendre_orth_poly (l : ℕ) (q : Polynomial ℝ) (hq : q.natDegree < l) :
    (∫ x in (-1 : ℝ)..1, (legendre l).eval x * q.eval x) = 0 := by
  cases l with
  | zero => omega
  | succ l =>
    obtain ⟨c, hc⟩ := poly_expand_legendre l q (Nat.lt_succ_iff.mp hq)
    have hfun : ∀ x : ℝ, (legendre (l + 1)).eval x * q.eval x =
        ∑ j ∈ Finset.range (l + 1), c j * ((legendre (l + 1)).eval x * (legendre j).eval x) := by
      intro x
      rw [hc, eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [eval_mul, eval_C]; ring
    simp_rw [hfun]
    rw [intervalIntegral.integral_finsetSum (fun j _ => by apply Continuous.intervalIntegrable; fun_prop)]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [intervalIntegral.integral_const_mul]
    have hi := legendre_inner (l + 1) j 0 (Nat.zero_le _) (Nat.zero_le _)
    simp only [pow_zero, one_mul] at hi
    have hne : l + 1 ≠ j := by
      have := Finset.mem_range.mp hj; omega
    rw [if_neg hne] at hi
    change c j * (∫ x in (-1 : ℝ)..1, (legendreDeriv (l + 1) 0).eval x * (legendreDeriv j 0).eval x) = 0
    rw [hi, mul_zero]

lemma legendre_bonnet_poly (l : ℕ) (hl : 1 ≤ l) :
    C ((l + 1 : ℕ) : ℝ) * legendre (l + 1) + C (l : ℝ) * legendre (l - 1) =
      C ((2 * l + 1 : ℕ) : ℝ) * X * legendre l := by
  have hdegX : (X * legendre l).natDegree ≤ l + 1 := by
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_X, show (legendre l).natDegree = l by simpa [legendre] using legendreDeriv_natDegree l 0 (Nat.zero_le _)]
    omega
  obtain ⟨c, hc⟩ := poly_expand_legendre (l + 1) (X * legendre l) hdegX
  have hc_zero : ∀ j < l - 1, c j = 0 := by
    intro j hj
    have hint := congrArg (fun p : Polynomial ℝ => ∫ x in (-1 : ℝ)..1, p.eval x * (legendre j).eval x) hc
    have hlhs : (∫ x in (-1 : ℝ)..1, (X * legendre l).eval x * (legendre j).eval x) = 0 := by
      have hfun : ∀ x, (X * legendre l).eval x * (legendre j).eval x =
          (legendre l).eval x * (X * legendre j).eval x := fun x => by simp; ring
      simp_rw [hfun]
      refine legendre_orth_poly l (X * legendre j) ?_
      refine (natDegree_mul_le).trans_lt ?_
      rw [natDegree_X, show (legendre j).natDegree = j by simpa [legendre] using legendreDeriv_natDegree j 0 (Nat.zero_le _)]
      omega
    have hrhs : (∫ x in (-1 : ℝ)..1, (∑ k ∈ Finset.range (l + 2), C (c k) * legendre k).eval x * (legendre j).eval x) =
        c j * (2 / (2 * (j : ℝ) + 1)) := by
      have hfun : ∀ x, (∑ k ∈ Finset.range (l + 2), C (c k) * legendre k).eval x * (legendre j).eval x =
          ∑ k ∈ Finset.range (l + 2), c k * ((legendre k).eval x * (legendre j).eval x) := by
        intro x
        rw [eval_finsetSum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by simp; ring
      simp_rw [hfun]
      rw [intervalIntegral.integral_finsetSum (fun k _ => by apply Continuous.intervalIntegrable; fun_prop)]
      have hterm : ∀ k ∈ Finset.range (l + 2),
          (∫ x in (-1 : ℝ)..1, c k * ((legendre k).eval x * (legendre j).eval x)) =
          if k = j then c j * (2 / (2 * (j : ℝ) + 1)) else 0 := by
        intro k _
        rw [intervalIntegral.integral_const_mul]
        have hi := legendre_inner k j 0 (Nat.zero_le _) (Nat.zero_le _)
        simp only [pow_zero, one_mul, add_zero, Nat.sub_zero] at hi
        change c k * (∫ x in (-1 : ℝ)..1, (legendreDeriv k 0).eval x * (legendreDeriv j 0).eval x) = _
        rw [hi]
        split_ifs with hkj
        · subst hkj
          have hnz : (k.factorial : ℝ) ≠ 0 := by positivity
          rw [div_self hnz, mul_one]
        · ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (l + 2)) j,
        if_pos (Finset.mem_range.mpr (by omega))]
    rw [hlhs, hrhs] at hint
    have hpos : (0 : ℝ) < 2 / (2 * (j : ℝ) + 1) := by positivity
    exact (mul_eq_zero.mp hint.symm).resolve_right hpos.ne'
  have h3 : X * legendre l =
      C (c (l - 1)) * legendre (l - 1) + C (c l) * legendre l + C (c (l + 1)) * legendre (l + 1) := by
    rw [hc]
    have hsplit : Finset.range (l + 2) =
        insert (l + 1) (insert l (insert (l - 1) (Finset.range (l - 1)))) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp)]
    have h0 : ∑ x ∈ Finset.range (l - 1), C (c x) * legendre x = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [hc_zero x (Finset.mem_range.mp hx), map_zero, zero_mul]
    rw [h0]; ring
  have he1 := congrArg (fun p : Polynomial ℝ => p.eval 1) h3
  simp only [eval_mul, eval_X, eval_add, eval_C, legendre_eval_one, mul_one] at he1
  have hem1 := congrArg (fun p : Polynomial ℝ => p.eval (-1)) h3
  simp only [eval_mul, eval_X, eval_add, eval_C, legendre_eval_neg_one] at hem1
  have hp1 : (-1 : ℝ) ^ (l - 1) = (-1 : ℝ) ^ (l + 1) := by
    rw [show l + 1 = (l - 1) + 2 by omega, pow_add]; norm_num
  have hp2 : (-1 : ℝ) ^ (l + 1) = -((-1 : ℝ) ^ l) := by rw [pow_succ]; ring
  rw [hp1, hp2] at hem1
  have hne : (-1 : ℝ) ^ l ≠ 0 := pow_ne_zero l (by norm_num)
  have he2 : 1 = c (l - 1) - c l + c (l + 1) := by
    have h : (-1 : ℝ) ^ l * (c (l - 1) - c l + c (l + 1) - 1) = 0 := by linarith
    have h' := (mul_eq_zero.mp h).resolve_left hne
    linarith
  have hcl : c l = 0 := by linarith
  have htop := congrArg (fun p : Polynomial ℝ => p.coeff (l + 1)) h3
  rw [coeff_X_mul, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul] at htop
  have hz1 : (legendre (l - 1)).coeff (l + 1) = 0 := coeff_eq_zero_of_natDegree_lt
    ((legendreDeriv_natDegree_le (l - 1) 0).trans_lt (by omega))
  have hz2 : (legendre l).coeff (l + 1) = 0 := coeff_eq_zero_of_natDegree_lt
    ((legendreDeriv_natDegree_le l 0).trans_lt (by omega))
  rw [hz1, hz2, mul_zero, mul_zero, add_zero, zero_add] at htop
  have hl1 : (legendre l).coeff l = ((2 * l).factorial : ℝ) / ((2 : ℝ) ^ l * (l.factorial : ℝ) * (l.factorial : ℝ)) := by
    simpa [legendre] using legendreDeriv_coeff_top l 0 (Nat.zero_le l)
  have hl2 : (legendre (l + 1)).coeff (l + 1) =
      ((2 * (l + 1)).factorial : ℝ) / ((2 : ℝ) ^ (l + 1) * ((l + 1).factorial : ℝ) * ((l + 1).factorial : ℝ)) := by
    simpa [legendre] using legendreDeriv_coeff_top (l + 1) 0 (Nat.zero_le _)
  rw [hl1, hl2] at htop
  have hc_top : c (l + 1) = ((l + 1 : ℕ) : ℝ) / ((2 * l + 1 : ℕ) : ℝ) := by
    have hfac1 : ((2 * (l + 1)).factorial : ℝ) = ((2 * l + 2 : ℕ) : ℝ) * ((2 * l + 1 : ℕ) : ℝ) * ((2 * l).factorial : ℝ) := by
      rw [show 2 * (l + 1) = (2 * l + 1) + 1 by omega, Nat.factorial_succ (2 * l + 1),
        Nat.factorial_succ (2 * l)]
      push_cast; ring
    have hfac2 : ((l + 1).factorial : ℝ) = ((l + 1 : ℕ) : ℝ) * (l.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac1, hfac2, pow_succ] at htop
    have hnz1 : (2 : ℝ) ^ l ≠ 0 := by positivity
    have hnz2 : (l.factorial : ℝ) ≠ 0 := by positivity
    have hnz3 : ((2 * l).factorial : ℝ) ≠ 0 := by positivity
    have hnz4 : ((l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnz5 : ((2 * l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp at htop ⊢
    push_cast at htop ⊢
    nlinarith
  have hc_bot : c (l - 1) = (l : ℝ) / ((2 * l + 1 : ℕ) : ℝ) := by
    have hnz : ((2 * l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hcl, hc_top] at he1
    field_simp at he1 ⊢
    push_cast at he1 ⊢
    linarith
  rw [hcl, hc_top, hc_bot, map_zero, zero_mul, add_zero] at h3
  have hnz : ((2 * l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmul := congrArg (C ((2 * l + 1 : ℕ) : ℝ) * ·) h3
  simp only [mul_add, ← mul_assoc, ← C_mul] at hmul
  rw [mul_div_cancel₀ _ hnz, mul_div_cancel₀ _ hnz] at hmul
  linear_combination -hmul

lemma legendre_bonnet (l : ℕ) (hl : 1 ≤ l) (x : ℝ) :
    ((l + 1 : ℕ) : ℝ) * (legendre (l + 1)).eval x + (l : ℝ) * (legendre (l - 1)).eval x =
      ((2 * l + 1 : ℕ) : ℝ) * x * (legendre l).eval x := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval x) (legendre_bonnet_poly l hl)
  simpa [eval_add, eval_mul, eval_C, eval_X] using h

lemma legendre_telescope (n : ℕ) (x : ℝ) :
    (1 - x) * ∑ l ∈ Finset.range (n + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x =
      ((n + 1 : ℕ) : ℝ) * ((legendre n).eval x - (legendre (n + 1)).eval x) := by
  induction n with
  | zero =>
    simp [legendre_zero, legendre_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hb := legendre_bonnet (n + 1) (Nat.succ_pos n) x
    simp only [Nat.add_sub_cancel] at hb
    push_cast at hb ⊢
    linarith



end LegendrePoly

section AdditionThm
open MvPolynomial OMA.S_mo_360147
open scoped ComplexConjugate

abbrev P3 := MvPolynomial (Fin 3) ℂ

noncomputable def X0 : P3 := MvPolynomial.X 0
noncomputable def X1 : P3 := MvPolynomial.X 1
noncomputable def X2 : P3 := MvPolynomial.X 2
noncomputable def R3 : P3 := X0 ^ 2 + X1 ^ 2 + X2 ^ 2

noncomputable def lap3 (p : P3) : P3 :=
  pderiv 0 (pderiv 0 p) + pderiv 1 (pderiv 1 p) + pderiv 2 (pderiv 2 p)

lemma finsupp_sum_eq_three (m : Fin 3 →₀ ℕ) :
    (∑ i ∈ m.support, m i) = m 0 + m 1 + m 2 := by
  have h : (∑ i ∈ m.support, m i) = ∑ i : Fin 3, m i := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    exact Finsupp.notMem_support_iff.mp hi
  rw [h, Fin.sum_univ_three]

lemma degree_eq_three (m : Fin 3 →₀ ℕ) :
    Finsupp.degree m = m 0 + m 1 + m 2 := by
  exact finsupp_sum_eq_three m

lemma weight_one_eq_three (m : Fin 3 →₀ ℕ) :
    Finsupp.weight 1 m = m 0 + m 1 + m 2 := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  exact finsupp_sum_eq_three m

noncomputable def multiFact (m : Fin 3 →₀ ℕ) : ℝ :=
  (((m 0).factorial * (m 1).factorial * (m 2).factorial : ℕ) : ℝ)

lemma multiFact_pos (m : Fin 3 →₀ ℕ) : 0 < multiFact m := by
  unfold multiFact; positivity

lemma multiFact_add_single (m : Fin 3 →₀ ℕ) (i : Fin 3) :
    multiFact (m + Finsupp.single i 1) = multiFact m * ((m i : ℝ) + 1) := by
  unfold multiFact
  fin_cases i <;>
  · simp [Nat.factorial_succ]
    ring

noncomputable def fischer (p q : P3) : ℂ :=
  ∑ m ∈ p.support ∩ q.support,
    (multiFact m : ℂ) * conj (MvPolynomial.coeff m p) * MvPolynomial.coeff m q

lemma fischer_eq_sum (p q : P3) (s : Finset (Fin 3 →₀ ℕ))
    (hs : p.support ∩ q.support ⊆ s) :
    fischer p q = ∑ m ∈ s, (multiFact m : ℂ) * conj (MvPolynomial.coeff m p) * MvPolynomial.coeff m q := by
  unfold fischer
  refine Finset.sum_subset hs fun m _ hm => ?_
  simp only [Finset.mem_inter, mem_support_iff, not_and_or, not_not] at hm
  rcases hm with hp | hq
  · simp [hp]
  · simp [hq]

lemma fischer_zero_left (q : P3) : fischer 0 q = 0 := by simp [fischer]
lemma fischer_zero_right (p : P3) : fischer p 0 = 0 := by simp [fischer]

lemma fischer_add_right (p q₁ q₂ : P3) :
    fischer p (q₁ + q₂) = fischer p q₁ + fischer p q₂ := by
  let s := p.support ∩ (q₁ + q₂).support ∪ (p.support ∩ q₁.support) ∪ (p.support ∩ q₂.support)
  rw [fischer_eq_sum p (q₁ + q₂) s (by intro m hm; exact Finset.mem_union_left _ (Finset.mem_union_left _ hm)),
      fischer_eq_sum p q₁ s (by intro m hm; exact Finset.mem_union_left _ (Finset.mem_union_right _ hm)),
      fischer_eq_sum p q₂ s (by intro m hm; exact Finset.mem_union_right _ hm),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_add]; ring

lemma fischer_add_left (p₁ p₂ q : P3) :
    fischer (p₁ + p₂) q = fischer p₁ q + fischer p₂ q := by
  let s := (p₁ + p₂).support ∩ q.support ∪ (p₁.support ∩ q.support) ∪ (p₂.support ∩ q.support)
  rw [fischer_eq_sum (p₁ + p₂) q s (by intro m hm; exact Finset.mem_union_left _ (Finset.mem_union_left _ hm)),
      fischer_eq_sum p₁ q s (by intro m hm; exact Finset.mem_union_left _ (Finset.mem_union_right _ hm)),
      fischer_eq_sum p₂ q s (by intro m hm; exact Finset.mem_union_right _ hm),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_add, map_add]; ring

lemma fischer_smul_right (c : ℂ) (p q : P3) :
    fischer p (c • q) = c * fischer p q := by
  let s := p.support ∩ (c • q).support ∪ (p.support ∩ q.support)
  rw [fischer_eq_sum p (c • q) s Finset.subset_union_left,
      fischer_eq_sum p q s Finset.subset_union_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_smul, smul_eq_mul]; ring

lemma fischer_smul_left (c : ℂ) (p q : P3) :
    fischer (c • p) q = conj c * fischer p q := by
  let s := (c • p).support ∩ q.support ∪ (p.support ∩ q.support)
  rw [fischer_eq_sum (c • p) q s Finset.subset_union_left,
      fischer_eq_sum p q s Finset.subset_union_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_smul, smul_eq_mul, map_mul]; ring

lemma fischer_C_mul_right (c : ℂ) (p q : P3) :
    fischer p (C c * q) = c * fischer p q := by
  rw [← smul_eq_C_mul, fischer_smul_right]

lemma fischer_C_mul_left (c : ℂ) (p q : P3) :
    fischer (C c * p) q = conj c * fischer p q := by
  rw [← smul_eq_C_mul, fischer_smul_left]

lemma fischer_sub_right (p q₁ q₂ : P3) :
    fischer p (q₁ - q₂) = fischer p q₁ - fischer p q₂ := by
  rw [sub_eq_add_neg, fischer_add_right, show -q₂ = (-1 : ℂ) • q₂ by simp, fischer_smul_right]
  ring

lemma fischer_sum_right {ι : Type*} (s : Finset ι) (p : P3) (f : ι → P3) :
    fischer p (∑ i ∈ s, f i) = ∑ i ∈ s, fischer p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischer_zero_right]
  | insert a s ha ih => simp [Finset.sum_insert ha, fischer_add_right, ih]

lemma fischer_sum_left {ι : Type*} (s : Finset ι) (f : ι → P3) (q : P3) :
    fischer (∑ i ∈ s, f i) q = ∑ i ∈ s, fischer (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischer_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, fischer_add_left, ih]

lemma fischer_conj_symm (p q : P3) : conj (fischer p q) = fischer q p := by
  unfold fischer
  rw [map_sum, Finset.inter_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

lemma fischer_self_eq_zero_iff (p : P3) : fischer p p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have hre : (fischer p p).re = 0 := by rw [h]; rfl
    unfold fischer at hre
    rw [Finset.inter_self, Complex.re_sum] at hre
    have hterm : ∀ m ∈ p.support,
        ((multiFact m : ℂ) * conj (MvPolynomial.coeff m p) * MvPolynomial.coeff m p).re =
        multiFact m * Complex.normSq (MvPolynomial.coeff m p) := by
      intro m _
      have hm : conj (MvPolynomial.coeff m p) * MvPolynomial.coeff m p =
          (Complex.normSq (MvPolynomial.coeff m p) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      rw [mul_assoc, hm, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [Finset.sum_congr rfl hterm] at hre
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun m _ =>
      mul_nonneg (multiFact_pos m).le (Complex.normSq_nonneg _)).mp hre
    ext m
    rw [coeff_zero]
    by_contra hne
    have hm : m ∈ p.support := mem_support_iff.mpr hne
    have h0 := hall m hm
    have hpos : 0 < multiFact m * Complex.normSq (MvPolynomial.coeff m p) :=
      mul_pos (multiFact_pos m) (Complex.normSq_pos.mpr hne)
    linarith
  · rintro rfl; exact fischer_zero_left 0

lemma fischer_monomial_left (n : Fin 3 →₀ ℕ) (a : ℂ) (q : P3) :
    fischer (monomial n a) q = (multiFact n : ℂ) * conj a * MvPolynomial.coeff n q := by
  rw [fischer_eq_sum (monomial n a) q {n} (by
    intro m hm
    have hm1 := (Finset.mem_inter.mp hm).1
    exact Finset.mem_singleton.mpr (Finset.mem_singleton.mp (support_monomial_subset hm1)))]
  simp [coeff_monomial]

lemma fischer_X_mul (i : Fin 3) (p q : P3) :
    fischer (MvPolynomial.X i * p) q = fischer p (pderiv i q) := by
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [mul_add, fischer_add_left, fischer_add_left, h₁, h₂]
  | monomial n a =>
    have hX : MvPolynomial.X i * monomial n a = monomial (n + Finsupp.single i 1) a := by
      rw [X, monomial_mul, one_mul, add_comm]
    rw [hX, fischer_monomial_left, fischer_monomial_left, coeff_pderiv, multiFact_add_single]
    push_cast
    ring

lemma fischer_R3_mul (p q : P3) : fischer (R3 * p) q = fischer p (lap3 q) := by
  unfold R3 lap3 X0 X1 X2
  have hsq : ∀ i : Fin 3, fischer (MvPolynomial.X i ^ 2 * p) q = fischer p (pderiv i (pderiv i q)) := by
    intro i
    rw [sq, mul_assoc, fischer_X_mul, fischer_X_mul]
  rw [add_mul, add_mul, fischer_add_left, fischer_add_left,
      fischer_add_right, fischer_add_right, hsq 0, hsq 1, hsq 2]

lemma isHomogeneous_pderiv {p : P3} {l : ℕ} (hp : p.IsHomogeneous l) (i : Fin 3) :
    (pderiv i p).IsHomogeneous (l - 1) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have hne : MvPolynomial.coeff (m + Finsupp.single i 1) p ≠ 0 :=
    left_ne_zero_of_mul hm
  have hdeg := hp hne
  rw [weight_one_eq_three] at hdeg ⊢
  fin_cases i <;> simp at hdeg <;> omega

lemma euler_homogeneous {q : P3} {l : ℕ} (hq : q.IsHomogeneous l) :
    ∑ i : Fin 3, MvPolynomial.X i * pderiv i q = C (l : ℂ) * q := by
  ext m
  rw [coeff_sum, coeff_C_mul]
  have hterm : ∀ i : Fin 3, MvPolynomial.coeff m (MvPolynomial.X i * pderiv i q) =
      (m i : ℂ) * MvPolynomial.coeff m q := by
    intro i
    by_cases h0 : m i = 0
    · rw [h0, Nat.cast_zero, zero_mul, X, coeff_monomial_mul']
      rw [if_neg]
      intro hle
      have hi := hle i
      simp [h0] at hi
    · have hle : Finsupp.single i 1 ≤ m := by
        intro j
        by_cases hij : j = i
        · subst hij; simp; omega
        · simp [hij]
      have hdecomp : Finsupp.single i 1 + (m - Finsupp.single i 1) = m :=
        add_tsub_cancel_of_le hle
      conv_lhs => rw [← hdecomp]
      rw [MvPolynomial.coeff_X_mul, coeff_pderiv, add_comm, hdecomp]
      have hsub : (m - Finsupp.single i 1 : Fin 3 →₀ ℕ) i + 1 = m i := by
        simp; omega
      have hcast : ((((m - Finsupp.single i 1 : Fin 3 →₀ ℕ) i) : ℂ) + 1) = (m i : ℂ) := by
        exact_mod_cast hsub
      rw [hcast, mul_comm]
  simp_rw [hterm, ← Finset.sum_mul]
  by_cases hq0 : MvPolynomial.coeff m q = 0
  · simp [hq0]
  · have hdeg := hq hq0
    rw [weight_one_eq_three] at hdeg
    have hsum : (∑ i : Fin 3, (m i : ℂ)) = (l : ℂ) := by
      rw [Fin.sum_univ_three]
      exact_mod_cast hdeg
    rw [hsum]

noncomputable def linForm (u : Fin 3 → ℂ) : P3 :=
  C (conj (u 0)) * X0 + C (conj (u 1)) * X1 + C (conj (u 2)) * X2

noncomputable def Lu (l : ℕ) (u : Fin 3 → ℂ) : P3 := (linForm u) ^ l

lemma isHomogeneous_X_p3 (i : Fin 3) : (MvPolynomial.X i : P3).IsHomogeneous 1 :=
  MvPolynomial.isHomogeneous_X ℂ i

lemma isHomogeneous_linForm (u : Fin 3 → ℂ) : (linForm u).IsHomogeneous 1 := by
  unfold linForm X0 X1 X2
  exact (((isHomogeneous_X_p3 0).C_mul _).add ((isHomogeneous_X_p3 1).C_mul _)).add
    ((isHomogeneous_X_p3 2).C_mul _)

lemma isHomogeneous_Lu (l : ℕ) (u : Fin 3 → ℂ) : (Lu l u).IsHomogeneous l := by
  simpa [Lu] using (isHomogeneous_linForm u).pow l

lemma fischer_linForm_mul (u : Fin 3 → ℂ) (p q : P3) :
    fischer (linForm u * p) q =
      fischer p (C (u 0) * pderiv 0 q + C (u 1) * pderiv 1 q + C (u 2) * pderiv 2 q) := by
  unfold linForm X0 X1 X2
  simp only [add_mul, mul_assoc, fischer_add_left, fischer_add_right,
    fischer_C_mul_left, fischer_C_mul_right, fischer_X_mul, starRingEnd_self_apply]

lemma fischer_Lu (l : ℕ) (u : Fin 3 → ℂ) (q : P3) (hq : q.IsHomogeneous l) :
    fischer (Lu l u) q = (l.factorial : ℂ) * MvPolynomial.eval u q := by
  induction l generalizing q with
  | zero =>
    have hqC : q = C (MvPolynomial.coeff 0 q) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp
      · rw [coeff_C, if_neg (Ne.symm hm)]
        apply hq.coeff_eq_zero
        intro hdeg
        rw [degree_eq_three] at hdeg
        apply hm
        ext i
        fin_cases i <;> (simp; try omega)
    rw [hqC, Lu, pow_zero, show (1 : P3) = monomial 0 1 by simp, fischer_monomial_left]
    simp [multiFact, eval_C]
  | succ l ih =>
    rw [Lu, pow_succ', fischer_linForm_mul]
    have hhom : (C (u 0) * pderiv 0 q + C (u 1) * pderiv 1 q + C (u 2) * pderiv 2 q).IsHomogeneous l := by
      have h0 : (pderiv 0 q).IsHomogeneous l := by simpa using isHomogeneous_pderiv hq 0
      have h1 : (pderiv 1 q).IsHomogeneous l := by simpa using isHomogeneous_pderiv hq 1
      have h2 : (pderiv 2 q).IsHomogeneous l := by simpa using isHomogeneous_pderiv hq 2
      exact ((h0.C_mul _).add (h1.C_mul _)).add (h2.C_mul _)
    change fischer (Lu l u) _ = _
    rw [ih _ hhom]
    have heul := congrArg (MvPolynomial.eval u) (euler_homogeneous hq)
    simp only [map_mul, eval_C, Fin.sum_univ_three] at heul
    simp only [map_add, map_mul, eval_C]
    rw [show u 0 * (eval u) ((pderiv 0) q) + u 1 * (eval u) ((pderiv 1) q) + u 2 * (eval u) ((pderiv 2) q) =
      ((l + 1 : ℕ) : ℂ) * (eval u) q by
        simpa [add_assoc] using heul]
    rw [Nat.factorial_succ]
    push_cast
    ring

-- Degree-l homogeneous submodule E l and harmonic subspace V l
abbrev E (l : ℕ) : Submodule ℂ P3 := MvPolynomial.homogeneousSubmodule (Fin 3) ℂ l

noncomputable def degFinset (l : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  ((Finset.range (l + 1) ×ˢ Finset.range (l + 1)).filter fun ab => ab.1 + ab.2 ≤ l).image
    fun ab => Finsupp.single 0 ab.1 + Finsupp.single 1 ab.2 + Finsupp.single 2 (l - ab.1 - ab.2)

lemma mem_degFinset (l : ℕ) (m : Fin 3 →₀ ℕ) :
    m ∈ degFinset l ↔ m.degree = l := by
  unfold degFinset
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨_, _⟩, hab⟩, rfl⟩
    rw [degree_eq_three]
    simp
    omega
  · intro hm
    rw [degree_eq_three] at hm
    refine ⟨m 0, m 1, ⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
    ext i
    fin_cases i <;> (simp; try omega)

lemma card_degFinset (l : ℕ) : (degFinset l).card = (l + 2) * (l + 1) / 2 := by
  unfold degFinset
  rw [Finset.card_image_of_injOn]
  · induction l with
    | zero => decide
    | succ l ih =>
      have hsplit : ((Finset.range (l + 2) ×ˢ Finset.range (l + 2)).filter fun ab => ab.1 + ab.2 ≤ l + 1) =
          ((Finset.range (l + 1) ×ˢ Finset.range (l + 1)).filter fun ab => ab.1 + ab.2 ≤ l) ∪
          (Finset.range (l + 2)).image (fun a => (a, l + 1 - a)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, hb⟩, hab⟩
          by_cases hle : a + b ≤ l
          · left; exact ⟨⟨by omega, by omega⟩, hle⟩
          · right; refine ⟨a, ha, rfl, by omega⟩
        · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨a', ha', rfl, rfl⟩)
          · exact ⟨⟨by omega, by omega⟩, by omega⟩
          · exact ⟨⟨by omega, by omega⟩, by omega⟩
      rw [hsplit, Finset.card_union_of_disjoint, ih,
        Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1),
        Finset.card_range]
      · have hev : 2 ∣ (l + 2) * (l + 1) := by
          rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · refine ⟨(k + 1) * (2 * k + 1), by ring⟩
          · refine ⟨(2 * k + 3) * (k + 1), by ring⟩
        have hev2 : 2 ∣ (l + 3) * (l + 2) := by
          rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · refine ⟨(2 * k + 3) * (k + 1), by ring⟩
          · refine ⟨(k + 2) * (2 * k + 3), by ring⟩
        have hmul : (l + 1 + 2) * (l + 1 + 1) = (l + 3) * (l + 2) := by ring
        have hstep : (l + 3) * (l + 2) = (l + 2) * (l + 1) + 2 * (l + 2) := by ring
        rw [hmul, hstep, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      · rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h1 h2
        rcases h2 with ⟨a', ha', rfl, rfl⟩
        omega
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    have h0 := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
    have h1 := congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
    simp at h0 h1
    exact Prod.ext h0 h1

noncomputable def equivE (l : ℕ) : E l ≃ₗ[ℂ] (↥(degFinset l) → ℂ) where
  toFun p m := MvPolynomial.coeff m.1 p.1
  map_add' p q := by ext m; simp
  map_smul' c p := by ext m; simp
  invFun f := ⟨∑ m : ↥(degFinset l), monomial m.1 (f m), by
    rw [mem_homogeneousSubmodule]
    refine IsHomogeneous.sum _ _ l fun m _ => ?_
    exact isHomogeneous_monomial (f m) ((mem_degFinset l m.1).mp m.2)⟩
  left_inv p := by
    apply Subtype.ext
    ext m
    rw [coeff_sum]
    simp_rw [coeff_monomial]
    by_cases hm : m ∈ degFinset l
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro b _ hb
        rw [if_neg]; intro h; exact hb (Subtype.ext h)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · have hdeg : m.degree ≠ l := fun h => hm ((mem_degFinset l m).mpr h)
        exact (((mem_homogeneousSubmodule l p.1).mp p.2).coeff_eq_zero hdeg).symm
      · intro b _
        rw [if_neg]; intro h; exact hm (h ▸ b.2)
  right_inv f := by
    ext ⟨m, hm⟩
    dsimp only
    rw [coeff_sum]
    simp_rw [coeff_monomial]
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro b _ hb
      rw [if_neg]; intro h; exact hb (Subtype.ext h)
    · intro h; exact absurd (Finset.mem_univ _) h

instance instFiniteDimensionalE (l : ℕ) : FiniteDimensional ℂ (E l) :=
  LinearEquiv.finiteDimensional (equivE l).symm

lemma finrank_E (l : ℕ) : Module.finrank ℂ (E l) = (l + 2) * (l + 1) / 2 := by
  rw [(equivE l).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_degFinset]

noncomputable def lap3Lin (l : ℕ) : E l →ₗ[ℂ] P3 where
  toFun p := lap3 p.1
  map_add' p q := by simp [lap3]; abel
  map_smul' c p := by simp [lap3]

noncomputable abbrev V (l : ℕ) : Submodule ℂ (E l) := LinearMap.ker (lap3Lin l)

lemma mem_V_iff {l : ℕ} (p : E l) : p ∈ V l ↔ lap3 p.1 = 0 := Iff.rfl

lemma R3_ne_zero : R3 ≠ 0 := by
  intro h
  have hc := congrArg (MvPolynomial.eval ![1, 0, 0]) h
  simp [R3, X0, X1, X2] at hc

lemma isHomogeneous_R3 : R3.IsHomogeneous 2 := by
  unfold R3 X0 X1 X2
  exact (((isHomogeneous_X_p3 0).pow 2).add ((isHomogeneous_X_p3 1).pow 2)).add
    ((isHomogeneous_X_p3 2).pow 2)

lemma finrank_V_le (l : ℕ) : Module.finrank ℂ (V l) ≤ 2 * l + 1 := by
  match l with
  | 0 =>
    calc Module.finrank ℂ (V 0) ≤ Module.finrank ℂ (E 0) := Submodule.finrank_le _
      _ = 1 := by rw [finrank_E]
  | 1 =>
    calc Module.finrank ℂ (V 1) ≤ Module.finrank ℂ (E 1) := Submodule.finrank_le _
      _ = 3 := by rw [finrank_E]
  | k + 2 =>
    let mulR : E k →ₗ[ℂ] E (k + 2) :=
      { toFun := fun p => ⟨R3 * p.1, by
          rw [mem_homogeneousSubmodule, show k + 2 = 2 + k by omega]
          exact isHomogeneous_R3.mul ((mem_homogeneousSubmodule k p.1).mp p.2)⟩
        map_add' := fun p q => Subtype.ext (mul_add _ _ _)
        map_smul' := fun c p => Subtype.ext (by simp) }
    have hinj : Function.Injective mulR := by
      intro p q hpq
      apply Subtype.ext
      have h := congrArg Subtype.val hpq
      exact mul_left_cancel₀ R3_ne_zero h
    have hdisj : Disjoint (LinearMap.range mulR) (V (k + 2)) := by
      rw [Submodule.disjoint_def]
      rintro q ⟨p, rfl⟩ hqV
      have hlap : lap3 (R3 * p.1) = 0 := hqV
      have hf : fischer (R3 * p.1) (R3 * p.1) = 0 := by
        rw [fischer_R3_mul, hlap, fischer_zero_right]
      exact Subtype.ext ((fischer_self_eq_zero_iff _).mp hf)
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range mulR) (V (k + 2))
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
    have hle : Module.finrank ℂ (↥(LinearMap.range mulR ⊔ V (k + 2))) ≤ Module.finrank ℂ (E (k + 2)) :=
      Submodule.finrank_le _
    have hrange : Module.finrank ℂ (LinearMap.range mulR) = Module.finrank ℂ (E k) :=
      LinearMap.finrank_range_of_inj hinj
    rw [hrange, finrank_E] at hsum
    rw [finrank_E] at hle
    have hstep : (k + 2 + 2) * (k + 2 + 1) = (k + 2) * (k + 1) + 2 * (2 * (k + 2) + 1) := by ring
    rw [hstep, Nat.add_mul_div_left _ _ (by decide : 0 < 2)] at hle
    omega

lemma span_Lu_eq_top (l : ℕ) :
    Submodule.span ℂ (Set.range fun u : Fin 3 → ℂ =>
      (⟨Lu l u, (mem_homogeneousSubmodule l (Lu l u)).mpr (isHomogeneous_Lu l u)⟩ : E l)) = ⊤ := by
  set W : Submodule ℂ (E l) := Submodule.span ℂ (Set.range fun u : Fin 3 → ℂ =>
      (⟨Lu l u, (mem_homogeneousSubmodule l (Lu l u)).mpr (isHomogeneous_Lu l u)⟩ : E l))
  classical
  let _ : Module.Free ℂ W := Module.Free.of_divisionRing ℂ W
  let b := Module.finBasis ℂ W
  let T : E l →ₗ[ℂ] (Fin (Module.finrank ℂ W) → ℂ) :=
    { toFun := fun q j => fischer (b j).1.1 q.1
      map_add' := fun q₁ q₂ => by ext j; exact fischer_add_right _ _ _
      map_smul' := fun c q => by ext j; exact fischer_smul_right _ _ _ }
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro q hTq
    have hW : ∀ w : W, fischer w.1.1 q.1 = 0 := by
      intro w
      have hw : w = ∑ j, b.repr w j • b j := (b.sum_repr w).symm
      have hval : w.1.1 = ∑ j, b.repr w j • (b j).1.1 := by
        have h1 : (w : E l) = ∑ j, b.repr w j • ((b j : E l)) := by
          conv_lhs => rw [hw]
          simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        have h2 := congrArg Subtype.val h1
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using h2
      rw [hval, fischer_sum_left]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [fischer_smul_left]
      have hj := congrFun hTq j
      dsimp [T] at hj
      rw [hj, mul_zero]
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, MvPolynomial.funext_iff]
    intro u
    rw [map_zero]
    have hu : (⟨Lu l u, (mem_homogeneousSubmodule l (Lu l u)).mpr (isHomogeneous_Lu l u)⟩ : E l) ∈ W :=
      Submodule.subset_span ⟨u, rfl⟩
    have hf0 := hW ⟨⟨Lu l u, (mem_homogeneousSubmodule l (Lu l u)).mpr (isHomogeneous_Lu l u)⟩, hu⟩
    dsimp only at hf0
    rw [fischer_Lu l u q.1 ((mem_homogeneousSubmodule l q.1).mp q.2)] at hf0
    have hfac : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
    exact (mul_eq_zero.mp hf0).resolve_left hfac
  have hle : Module.finrank ℂ (E l) ≤ Module.finrank ℂ W := by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fin_fun] at this
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le W) hle)

-- Orthogonal matrix action on P3
noncomputable def rotPoly (A : Matrix (Fin 3) (Fin 3) ℝ) : P3 →ₐ[ℂ] P3 :=
  MvPolynomial.aeval fun i => ∑ j : Fin 3, C (A i j : ℂ) * MvPolynomial.X j

lemma eval_rotPoly (A : Matrix (Fin 3) (Fin 3) ℝ) (p : P3) (x : Fin 3 → ℂ) :
    MvPolynomial.eval x (rotPoly A p) =
      MvPolynomial.eval (fun i => ∑ j : Fin 3, (A i j : ℂ) * x j) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [rotPoly]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp]; simp [rotPoly]

lemma isHomogeneous_rotPoly (A : Matrix (Fin 3) (Fin 3) ℝ) {p : P3} {l : ℕ}
    (hp : p.IsHomogeneous l) : (rotPoly A p).IsHomogeneous l := by
  have hmon : ∀ m ∈ p.support, (rotPoly A (monomial m (MvPolynomial.coeff m p))).IsHomogeneous l := by
    intro m hm
    have hdeg := hp (mem_support_iff.mp hm)
    unfold rotPoly
    rw [aeval_monomial, algebraMap_eq]
    refine IsHomogeneous.C_mul ?_ _
    have hprod : (∏ i ∈ m.support, (∑ j : Fin 3, C (A i j : ℂ) * MvPolynomial.X j) ^ m i).IsHomogeneous
        (∑ i ∈ m.support, m i) := by
      clear hp hm hdeg
      induction m.support using Finset.induction_on with
      | empty => simpa using isHomogeneous_one (Fin 3) ℂ
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have h1 : ((∑ j : Fin 3, C (A a j : ℂ) * MvPolynomial.X j) ^ m a).IsHomogeneous (m a) := by
          simpa using (IsHomogeneous.sum _ _ 1 fun j _ => (isHomogeneous_X_p3 j).C_mul _).pow (m a)
        exact h1.mul ih
    have hdeq : ∑ i ∈ m.support, m i = l := by
      rw [finsupp_sum_eq_three, ← weight_one_eq_three]; exact hdeg
    rwa [hdeq] at hprod
  rw [p.as_sum, map_sum]
  exact IsHomogeneous.sum _ _ l hmon

lemma rotPoly_linForm (A : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → ℂ) :
    rotPoly A (linForm u) = linForm (fun j => ∑ i : Fin 3, (A i j : ℂ) * u i) := by
  unfold linForm rotPoly X0 X1 X2
  simp only [map_add, map_mul, aeval_C, algebraMap_eq, aeval_X, Fin.sum_univ_three,
    Complex.conj_ofReal]
  ring

lemma rotPoly_Lu (A : Matrix (Fin 3) (Fin 3) ℝ) (l : ℕ) (u : Fin 3 → ℂ) :
    rotPoly A (Lu l u) = Lu l (fun j => ∑ i : Fin 3, (A i j : ℂ) * u i) := by
  rw [Lu, map_pow, rotPoly_linForm, Lu]

lemma rotPoly_comp (A B : Matrix (Fin 3) (Fin 3) ℝ) (p : P3) :
    rotPoly A (rotPoly B p) = rotPoly (B * A) p := by
  rw [MvPolynomial.funext_iff]
  intro x
  rw [eval_rotPoly, eval_rotPoly, eval_rotPoly]
  have hf : (fun i => ∑ j : Fin 3, (B i j : ℂ) * ∑ k : Fin 3, (A j k : ℂ) * x k) =
      (fun i => ∑ k : Fin 3, ((B * A) i k : ℂ) * x k) := by
    ext i
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    push_cast
    ring
  rw [hf]

lemma rotPoly_one (p : P3) : rotPoly 1 p = p := by
  rw [MvPolynomial.funext_iff]
  intro x
  rw [eval_rotPoly]
  have hf : (fun i => ∑ j : Fin 3, ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j : ℂ) * x j) = x := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three, Matrix.one_apply]
  rw [hf]

lemma rotPoly_R3 (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.transpose * A = 1) :
    rotPoly A R3 = R3 := by
  rw [MvPolynomial.funext_iff]
  intro x
  rw [eval_rotPoly]
  unfold R3 X0 X1 X2
  simp only [map_add, map_pow, eval_X, Fin.sum_univ_three]
  have hdot : ∀ j k : Fin 3, A 0 j * A 0 k + A 1 j * A 1 k + A 2 j * A 2 k =
      if j = k then 1 else 0 := by
    intro j k
    have h := congrFun (congrFun hA j) k
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three] using h
  have h00 := hdot 0 0; have h11 := hdot 1 1; have h22 := hdot 2 2
  have h01 := hdot 0 1; have h02 := hdot 0 2; have h12 := hdot 1 2
  simp only [↓reduceIte, Fin.reduceEq] at h00 h11 h22 h01 h02 h12
  have hc00 : (A 0 0 : ℂ) * A 0 0 + A 1 0 * A 1 0 + A 2 0 * A 2 0 = 1 := by exact_mod_cast h00
  have hc11 : (A 0 1 : ℂ) * A 0 1 + A 1 1 * A 1 1 + A 2 1 * A 2 1 = 1 := by exact_mod_cast h11
  have hc22 : (A 0 2 : ℂ) * A 0 2 + A 1 2 * A 1 2 + A 2 2 * A 2 2 = 1 := by exact_mod_cast h22
  have hc01 : (A 0 0 : ℂ) * A 0 1 + A 1 0 * A 1 1 + A 2 0 * A 2 1 = 0 := by exact_mod_cast h01
  have hc02 : (A 0 0 : ℂ) * A 0 2 + A 1 0 * A 1 2 + A 2 0 * A 2 2 = 0 := by exact_mod_cast h02
  have hc12 : (A 0 1 : ℂ) * A 0 2 + A 1 1 * A 1 2 + A 2 1 * A 2 2 = 0 := by exact_mod_cast h12
  linear_combination x 0 ^ 2 * hc00 + x 1 ^ 2 * hc11 + x 2 ^ 2 * hc22 +
    2 * x 0 * x 1 * hc01 + 2 * x 0 * x 2 * hc02 + 2 * x 1 * x 2 * hc12

lemma fischer_rotPoly (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A * A.transpose = 1)
    {l : ℕ} {p q : P3} (hp : p.IsHomogeneous l) (hq : q.IsHomogeneous l) :
    fischer (rotPoly A p) (rotPoly A q) = fischer p q := by
  have hLu : ∀ u v : Fin 3 → ℂ,
      fischer (rotPoly A (Lu l u)) (rotPoly A (Lu l v)) = fischer (Lu l u) (Lu l v) := by
    intro u v
    rw [rotPoly_Lu, rotPoly_Lu, fischer_Lu l _ _ (isHomogeneous_Lu l _),
        fischer_Lu l _ _ (isHomogeneous_Lu l _)]
    congr 1
    unfold Lu linForm X0 X1 X2
    simp only [map_pow, map_add, map_mul, eval_C, eval_X, Fin.sum_univ_three,
      Complex.conj_ofReal]
    congr 1
    have hdot : ∀ i k : Fin 3, A i 0 * A k 0 + A i 1 * A k 1 + A i 2 * A k 2 =
        if i = k then 1 else 0 := by
      intro i k
      have h := congrFun (congrFun hA i) k
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three] using h
    have h00 := hdot 0 0; have h11 := hdot 1 1; have h22 := hdot 2 2
    have h01 := hdot 0 1; have h02 := hdot 0 2; have h12 := hdot 1 2
    simp only [↓reduceIte, Fin.reduceEq] at h00 h11 h22 h01 h02 h12
    have hc00 : (A 0 0 : ℂ) * A 0 0 + A 0 1 * A 0 1 + A 0 2 * A 0 2 = 1 := by exact_mod_cast h00
    have hc11 : (A 1 0 : ℂ) * A 1 0 + A 1 1 * A 1 1 + A 1 2 * A 1 2 = 1 := by exact_mod_cast h11
    have hc22 : (A 2 0 : ℂ) * A 2 0 + A 2 1 * A 2 1 + A 2 2 * A 2 2 = 1 := by exact_mod_cast h22
    have hc01 : (A 0 0 : ℂ) * A 1 0 + A 0 1 * A 1 1 + A 0 2 * A 1 2 = 0 := by exact_mod_cast h01
    have hc02 : (A 0 0 : ℂ) * A 2 0 + A 0 1 * A 2 1 + A 0 2 * A 2 2 = 0 := by exact_mod_cast h02
    have hc12 : (A 1 0 : ℂ) * A 2 0 + A 1 1 * A 2 1 + A 1 2 * A 2 2 = 0 := by exact_mod_cast h12
    linear_combination conj (v 0) * u 0 * hc00 + conj (v 1) * u 1 * hc11 + conj (v 2) * u 2 * hc22 +
      (conj (v 0) * u 1 + conj (v 1) * u 0) * hc01 +
      (conj (v 0) * u 2 + conj (v 2) * u 0) * hc02 +
      (conj (v 1) * u 2 + conj (v 2) * u 1) * hc12
  have h1 : ∀ (x : E l) (v : Fin 3 → ℂ),
      fischer (rotPoly A x.1) (rotPoly A (Lu l v)) = fischer x.1 (Lu l v) := by
    intro x v
    have hx : x ∈ Submodule.span ℂ (Set.range fun u : Fin 3 → ℂ =>
        (⟨Lu l u, (mem_homogeneousSubmodule l (Lu l u)).mpr (isHomogeneous_Lu l u)⟩ : E l)) := by
      rw [span_Lu_eq_top]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨u, rfl⟩; exact hLu u v
    · simp [fischer_zero_left]
    · intro a b _ _ ha hb
      change fischer (rotPoly A (a.1 + b.1)) _ = fischer (a.1 + b.1) _
      rw [map_add, fischer_add_left, fischer_add_left, ha, hb]
    · intro c a _ ha
      change fischer (rotPoly A (c • a.1)) _ = fischer (c • a.1) _
      rw [map_smul, fischer_smul_left, fischer_smul_left, ha]
  have h2 : ∀ (x y : E l), fischer (rotPoly A x.1) (rotPoly A y.1) = fischer x.1 y.1 := by
    intro x y
    have hy : y ∈ Submodule.span ℂ (Set.range fun v : Fin 3 → ℂ =>
        (⟨Lu l v, (mem_homogeneousSubmodule l (Lu l v)).mpr (isHomogeneous_Lu l v)⟩ : E l)) := by
      rw [span_Lu_eq_top]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨v, rfl⟩; exact h1 x v
    · simp [fischer_zero_right]
    · intro a b _ _ ha hb
      change fischer _ (rotPoly A (a.1 + b.1)) = fischer _ (a.1 + b.1)
      rw [map_add, fischer_add_right, fischer_add_right, ha, hb]
    · intro c a _ ha
      change fischer _ (rotPoly A (c • a.1)) = fischer _ (c • a.1)
      rw [map_smul, fischer_smul_right, fischer_smul_right, ha]
  exact h2 ⟨p, (mem_homogeneousSubmodule l p).mpr hp⟩ ⟨q, (mem_homogeneousSubmodule l q).mpr hq⟩

lemma lap3_rotPoly_eq_zero (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA1 : A.transpose * A = 1) (hA2 : A * A.transpose = 1)
    {l : ℕ} {p : P3} (hp : p.IsHomogeneous l) (hlap : lap3 p = 0) :
    lap3 (rotPoly A p) = 0 := by
  match l with
  | 0 =>
    have h0 := isHomogeneous_rotPoly A hp
    have hder : ∀ i : Fin 3, pderiv i (rotPoly A p) = 0 := by
      intro i
      ext m
      rw [coeff_pderiv, coeff_zero]
      have hne : (m + Finsupp.single i 1).degree ≠ 0 := by
        rw [degree_eq_three]; fin_cases i <;> simp
      rw [h0.coeff_eq_zero hne, zero_mul]
    simp [lap3, hder]
  | 1 =>
    have h1 := isHomogeneous_rotPoly A hp
    have hder2 : ∀ i : Fin 3, pderiv i (pderiv i (rotPoly A p)) = 0 := by
      intro i
      ext m
      rw [coeff_pderiv, coeff_pderiv, coeff_zero]
      have hne : (m + Finsupp.single i 1 + Finsupp.single i 1).degree ≠ 1 := by
        rw [degree_eq_three]; fin_cases i <;> (simp; omega)
      rw [h1.coeff_eq_zero hne, zero_mul, zero_mul]
    simp [lap3, hder2]
  | k + 2 =>
    have hAp := isHomogeneous_rotPoly A hp
    have hlapH : (lap3 (rotPoly A p)).IsHomogeneous k := by
      unfold lap3
      have hstep : ∀ i : Fin 3, (pderiv i (pderiv i (rotPoly A p))).IsHomogeneous k := fun i => by
        have h1 : (pderiv i (rotPoly A p)).IsHomogeneous (k + 1) := by
          simpa using isHomogeneous_pderiv hAp i
        simpa using isHomogeneous_pderiv h1 i
      exact ((hstep 0).add (hstep 1)).add (hstep 2)
    rw [← fischer_self_eq_zero_iff]
    rw [← fischer_R3_mul]
    have hRmul : (R3 * lap3 (rotPoly A p)).IsHomogeneous (k + 2) := by
      rw [show k + 2 = 2 + k by omega]; exact isHomogeneous_R3.mul hlapH
    rw [← fischer_rotPoly A.transpose (by simpa [Matrix.transpose_transpose] using hA1) hRmul hAp]
    rw [map_mul, rotPoly_R3 A.transpose (by simpa [Matrix.transpose_transpose] using hA2),
        rotPoly_comp, hA2, rotPoly_one, fischer_R3_mul, hlap, fischer_zero_right]


-- ============================================================
-- MODULE 2C: Explicit Harmonic Polynomials & Addition Theorem
-- ============================================================

lemma pderiv_C_mul_p3 (i : Fin 3) (c : ℂ) (p : P3) :
    pderiv i (C c * p) = C c * pderiv i p := by
  rw [pderiv_mul, pderiv_C, zero_mul, zero_add]

lemma lap3_C_mul_p3 (c : ℂ) (p : P3) : lap3 (C c * p) = C c * lap3 p := by
  unfold lap3
  simp only [pderiv_C_mul_p3, mul_add]

lemma lap3_sum_p3 {ι : Type*} (s : Finset ι) (f : ι → P3) :
    lap3 (∑ i ∈ s, f i) = ∑ i ∈ s, lap3 (f i) := by
  unfold lap3
  simp only [map_sum, Finset.sum_add_distrib]

lemma pderiv_comm_p3 (i j : Fin 3) (p : P3) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  ext m
  simp only [coeff_pderiv, add_right_comm]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij]
    ring

lemma eval_zero_eq_coeff_zero_p3 (q : P3) :
    MvPolynomial.eval 0 q = MvPolynomial.coeff 0 q := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]

noncomputable def Uplus : P3 := X0 + C Complex.I * X1
noncomputable def Uminus : P3 := X0 - C Complex.I * X1

lemma Uplus_mul_Uminus : Uplus * Uminus = X0 ^ 2 + X1 ^ 2 := by
  unfold Uplus Uminus
  have hI : (C Complex.I : P3) * C Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  linear_combination -(X1 ^ 2) * hI

lemma R3_eq_U_add_X2 : R3 = Uplus * Uminus + X2 ^ 2 := by
  rw [Uplus_mul_Uminus]; rfl

lemma isHomogeneous_Uplus : Uplus.IsHomogeneous 1 :=
  (isHomogeneous_X_p3 0).add ((isHomogeneous_X_p3 1).C_mul _)

lemma isHomogeneous_Uminus : Uminus.IsHomogeneous 1 := by
  unfold Uminus
  rw [sub_eq_add_neg, show -(C Complex.I * X1) = C (-Complex.I) * X1 by simp]
  exact (isHomogeneous_X_p3 0).add ((isHomogeneous_X_p3 1).C_mul _)

noncomputable def Qpoly (l k : ℕ) : P3 :=
  ∑ j ∈ Finset.range ((l - k) / 2 + 1),
    C (((legendreDeriv l k).coeff (l - k - 2 * j) : ℝ) : ℂ) * X2 ^ (l - k - 2 * j) * R3 ^ j

noncomputable def Umode (m : ℤ) : P3 :=
  if 0 ≤ m then Uplus ^ m.natAbs else Uminus ^ m.natAbs

noncomputable def Htilde (l : ℕ) (m : ℤ) : P3 :=
  Umode m * Qpoly l m.natAbs

noncomputable def cHarm (l k : ℕ) : ℝ :=
  Real.sqrt ((2 * (l : ℝ) + 1) / (4 * Real.pi) *
    (((l - k).factorial : ℝ) / ((l + k).factorial : ℝ)))

noncomputable def Hpoly (l : ℕ) (m : ℤ) : P3 :=
  C (cHarm l m.natAbs : ℂ) * Htilde l m

lemma isHomogeneous_Umode (m : ℤ) : (Umode m).IsHomogeneous m.natAbs := by
  unfold Umode
  split_ifs
  · have h := isHomogeneous_Uplus.pow m.natAbs
    rwa [one_mul] at h
  · have h := isHomogeneous_Uminus.pow m.natAbs
    rwa [one_mul] at h

lemma isHomogeneous_Qpoly (l k : ℕ) : (Qpoly l k).IsHomogeneous (l - k) := by
  unfold Qpoly
  refine IsHomogeneous.sum _ _ (l - k) fun j hj => ?_
  have hjle : 2 * j ≤ l - k := by
    have := Finset.mem_range.mp hj; omega
  have h1 : (X2 ^ (l - k - 2 * j)).IsHomogeneous (l - k - 2 * j) := by
    have h := (isHomogeneous_X_p3 2).pow (l - k - 2 * j)
    rwa [one_mul] at h
  have h2 : (R3 ^ j).IsHomogeneous (2 * j) := isHomogeneous_R3.pow j
  have h3 : (X2 ^ (l - k - 2 * j) * R3 ^ j).IsHomogeneous (l - k) := by
    have h := h1.mul h2
    rwa [Nat.sub_add_cancel hjle] at h
  rw [mul_assoc]
  exact h3.C_mul _

lemma isHomogeneous_Htilde (l : ℕ) (m : ℤ) (hm : m.natAbs ≤ l) :
    (Htilde l m).IsHomogeneous l := by
  unfold Htilde
  have h := (isHomogeneous_Umode m).mul (isHomogeneous_Qpoly l m.natAbs)
  rwa [Nat.add_sub_of_le hm] at h

lemma isHomogeneous_Hpoly (l : ℕ) (m : ℤ) (hm : m.natAbs ≤ l) :
    (Hpoly l m).IsHomogeneous l :=
  (isHomogeneous_Htilde l m hm).C_mul _

-- Evaluation of Qpoly and Hpoly on S^2
lemma legendreDeriv_eval_even_sum (l k : ℕ) (hk : k ≤ l) (x : ℝ) :
    (legendreDeriv l k).eval x =
      ∑ j ∈ Finset.range ((l - k) / 2 + 1),
        (legendreDeriv l k).coeff (l - k - 2 * j) * x ^ (l - k - 2 * j) := by
  rw [Polynomial.eval_eq_sum_range' ((legendreDeriv_natDegree_le l k).trans_lt (Nat.lt_succ_self _))]
  have hfilt : ∑ i ∈ Finset.range (l - k + 1), (legendreDeriv l k).coeff i * x ^ i =
      ∑ i ∈ (Finset.range (l - k + 1)).filter (fun i => (l + k + i) % 2 = 0),
        (legendreDeriv l k).coeff i * x ^ i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · have hodd : (l + k + i) % 2 = 1 := by omega
      rw [legendreDeriv_coeff_eq_zero_of_odd l k i hodd, zero_mul]
  rw [hfilt]
  symm
  refine Finset.sum_nbij (fun j => l - k - 2 * j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    dsimp only at heq
    omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
    refine ⟨(l - k - i) / 2, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_range]; omega
    · dsimp only; omega
  · intro _ _; rfl

lemma eval_Qpoly_unit (l k : ℕ) (hk : k ≤ l) (u : Fin 3 → ℂ)
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (z : ℝ) (hz : u 2 = (z : ℂ)) :
    MvPolynomial.eval u (Qpoly l k) = (((legendreDeriv l k).eval z : ℝ) : ℂ) := by
  unfold Qpoly
  rw [map_sum, legendreDeriv_eval_even_sum l k hk z, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hR : MvPolynomial.eval u R3 = 1 := by
    simpa [R3, X0, X1, X2] using hu
  simp only [map_mul, map_pow, eval_C, X2, eval_X, hR, one_pow, mul_one, hz]
  push_cast
  ring

noncomputable def uSphere (p : ℝ × ℝ) : Fin 3 → ℂ :=
  ![(Real.sin p.1 * Real.cos p.2 : ℂ), (Real.sin p.1 * Real.sin p.2 : ℂ), (Real.cos p.1 : ℂ)]

lemma uSphere_norm_sq (p : ℝ × ℝ) :
    uSphere p 0 ^ 2 + uSphere p 1 ^ 2 + uSphere p 2 ^ 2 = 1 := by
  simp only [uSphere, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 : (Real.sin p.2 : ℂ) ^ 2 + (Real.cos p.2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq p.2
  have h2 : (Real.sin p.1 : ℂ) ^ 2 + (Real.cos p.1 : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq p.1
  linear_combination (Real.sin p.1 : ℂ) ^ 2 * h1 + h2

lemma eval_uSphere_Hpoly (l : ℕ) (m : ℤ) (hm : m.natAbs ≤ l) (p : ℝ × ℝ) :
    MvPolynomial.eval (uSphere p) (Hpoly l m) = OMA.S_mo_360147.Y l m p := by
  unfold Hpoly Htilde OMA.S_mo_360147.Y cHarm
  rw [map_mul, eval_C, map_mul, eval_Qpoly_unit l m.natAbs hm (uSphere p) (uSphere_norm_sq p)
    (Real.cos p.1) rfl]
  have hU : MvPolynomial.eval (uSphere p) (Umode m) =
      (Real.sin p.1 : ℂ) ^ m.natAbs * Complex.exp (Complex.I * (m : ℂ) * p.2) := by
    unfold Umode
    split_ifs with h0
    · have hUp : MvPolynomial.eval (uSphere p) Uplus =
          (Real.sin p.1 : ℂ) * Complex.exp (Complex.I * p.2) := by
        unfold Uplus X0 X1
        simp only [map_add, map_mul, eval_X, eval_C, uSphere, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [show Complex.I * (p.2 : ℂ) = (p.2 : ℂ) * Complex.I by ring, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
      rw [map_pow, hUp, mul_pow, ← Complex.exp_nat_mul]
      congr 2
      have hm_int : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg h0
      have hm_eq : (m.natAbs : ℂ) = (m : ℂ) := by
        rw [← Int.cast_natCast (R := ℂ), hm_int]
      rw [hm_eq]; ring
    · have hUm : MvPolynomial.eval (uSphere p) Uminus =
          (Real.sin p.1 : ℂ) * Complex.exp (-(Complex.I * p.2)) := by
        unfold Uminus X0 X1
        simp only [map_sub, map_mul, eval_X, eval_C, uSphere, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [show -(Complex.I * (p.2 : ℂ)) = ((-p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
        ring
      rw [map_pow, hUm, mul_pow, ← Complex.exp_nat_mul]
      congr 2
      have hm_int : -((m.natAbs : ℤ)) = m := by omega
      have hm_eq : (m : ℂ) = -((m.natAbs : ℂ)) := by
        conv_lhs => rw [← hm_int]
        simp
      rw [hm_eq]; ring
  rw [hU]
  push_cast
  ring

-- Harmonicity: lap3 (Htilde l m) = 0
lemma lap3_mul (f g : P3) :
    lap3 (f * g) = lap3 f * g +
      C 2 * (pderiv 0 f * pderiv 0 g + pderiv 1 f * pderiv 1 g + pderiv 2 f * pderiv 2 g) +
      f * lap3 g := by
  unfold lap3
  simp only [pderiv_mul, map_add]
  have h2 : (C (2 : ℂ) : P3) = 1 + 1 := by rw [← map_one C, ← map_add]; norm_num
  rw [h2]
  ring

lemma pderiv_pow_p3 (i : Fin 3) (f : P3) (n : ℕ) :
    pderiv i (f ^ n) = C (n : ℂ) * f ^ (n - 1) * pderiv i f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pderiv_mul, ih]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      have hC : (C ((n + 1 + 1 : ℕ) : ℂ) : P3) = C ((n + 1 : ℕ) : ℂ) + 1 := by
        rw [← map_one C, ← map_add]; congr 1; push_cast; ring
      rw [hC, pow_succ f n]
      ring

lemma pderiv_R3 (i : Fin 3) : pderiv i R3 = C 2 * MvPolynomial.X i := by
  unfold R3 X0 X1 X2
  have h2 : ∀ j : Fin 3, pderiv i (MvPolynomial.X j ^ 2 : P3) =
      if i = j then C 2 * MvPolynomial.X j else 0 := by
    intro j
    rw [pderiv_pow_p3, pderiv_X]
    fin_cases i <;> fin_cases j <;> simp
  simp only [map_add, h2]
  fin_cases i <;> simp

lemma pderiv_R3_pow (i : Fin 3) (j : ℕ) :
    pderiv i (R3 ^ j) = C (2 * (j : ℂ)) * MvPolynomial.X i * R3 ^ (j - 1) := by
  rw [pderiv_pow_p3, pderiv_R3]
  rw [show (C (2 * (j : ℂ)) : P3) = C (j : ℂ) * C 2 by rw [← map_mul]; ring_nf]
  ring

lemma lap3_R3_pow (j : ℕ) :
    lap3 (R3 ^ j) = C (((2 * j * (2 * j + 1) : ℕ) : ℂ)) * R3 ^ (j - 1) := by
  cases j with
  | zero => simp [lap3]
  | succ j =>
    unfold lap3
    have hstep : ∀ i : Fin 3, pderiv i (pderiv i (R3 ^ (j + 1))) =
        C (2 * ((j + 1 : ℕ) : ℂ)) * R3 ^ j +
        C (4 * ((j + 1 : ℕ) : ℂ) * (j : ℂ)) * MvPolynomial.X i ^ 2 * R3 ^ (j - 1) := by
      intro i
      rw [pderiv_R3_pow, show j + 1 - 1 = j by omega, mul_assoc, pderiv_C_mul_p3,
        pderiv_mul, pderiv_X, Pi.single_eq_same, one_mul, pderiv_R3_pow]
      have h4 : (C (4 * ((j + 1 : ℕ) : ℂ) * (j : ℂ)) : P3) =
          C (2 * ((j + 1 : ℕ) : ℂ)) * C (2 * (j : ℂ)) := by rw [← map_mul]; congr 1; ring
      rw [h4]
      ring
    rw [hstep 0, hstep 1, hstep 2]
    cases j with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, Nat.cast_zero, mul_zero, map_zero, zero_mul,
        add_zero, pow_zero, mul_one]
      rw [← map_add, ← map_add]; norm_num
    | succ j =>
      have hR : (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 : P3) *
          R3 ^ j = R3 ^ (j + 1) := by
        change R3 * R3 ^ j = R3 ^ (j + 1)
        rw [pow_succ']
      have hC : (C (((2 * (j + 1 + 1) * (2 * (j + 1 + 1) + 1) : ℕ) : ℂ)) : P3) =
          C (2 * ((j + 1 + 1 : ℕ) : ℂ)) + C (2 * ((j + 1 + 1 : ℕ) : ℂ)) +
          C (2 * ((j + 1 + 1 : ℕ) : ℂ)) + C (4 * ((j + 1 + 1 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ)) := by
        simp only [← map_add]; congr 1; push_cast; ring
      rw [show j + 1 + 1 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega, hC]
      linear_combination C (4 * ((j + 1 + 1 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ)) * hR

lemma lap3_X2_pow (a : ℕ) :
    lap3 (X2 ^ a) = C (((a * (a - 1) : ℕ) : ℂ)) * X2 ^ (a - 2) := by
  have h0 : pderiv 0 (X2 ^ a) = 0 := by rw [pderiv_pow_p3]; simp [X2, pderiv_X]
  have h1 : pderiv 1 (X2 ^ a) = 0 := by rw [pderiv_pow_p3]; simp [X2, pderiv_X]
  have h2 : ∀ n : ℕ, pderiv 2 (X2 ^ n) = C (n : ℂ) * X2 ^ (n - 1) := fun n => by
    rw [pderiv_pow_p3]; simp [X2, pderiv_X]
  unfold lap3
  rw [h0, h1, map_zero, map_zero, add_zero, zero_add, h2 a, pderiv_C_mul_p3, h2 (a - 1),
    ← mul_assoc, ← C_mul]
  congr 1
  congr 1; push_cast; ring

lemma Umode_props (m : ℤ) :
    lap3 (Umode m) = 0 ∧ pderiv 2 (Umode m) = 0 ∧
    X0 * pderiv 0 (Umode m) + X1 * pderiv 1 (Umode m) = C (m.natAbs : ℂ) * Umode m := by
  have hgen : ∀ (s : ℂ), s ^ 2 = -1 → ∀ (k : ℕ),
      let U : P3 := (X0 + C s * X1) ^ k
      lap3 U = 0 ∧ pderiv 2 U = 0 ∧ X0 * pderiv 0 U + X1 * pderiv 1 U = C (k : ℂ) * U := by
    intro s hs k
    dsimp only
    set L : P3 := X0 + C s * X1
    have hL0 : pderiv 0 L = 1 := by simp [L, X0, X1, pderiv_X]
    have hL1 : pderiv 1 L = C s := by simp [L, X0, X1, pderiv_X]
    have hL2 : pderiv 2 L = 0 := by simp [L, X0, X1, pderiv_X]
    have hd0 : ∀ n : ℕ, pderiv 0 (L ^ n) = C (n : ℂ) * L ^ (n - 1) := fun n => by
      rw [pderiv_pow_p3, hL0, mul_one]
    have hd1 : ∀ n : ℕ, pderiv 1 (L ^ n) = C (n : ℂ) * C s * L ^ (n - 1) := fun n => by
      rw [pderiv_pow_p3, hL1]; ring
    have hd2 : ∀ n : ℕ, pderiv 2 (L ^ n) = 0 := fun n => by
      rw [pderiv_pow_p3, hL2, mul_zero]
    refine ⟨?_, hd2 k, ?_⟩
    · unfold lap3
      rw [hd0 k, hd1 k, hd2 k, map_zero, add_zero, pderiv_C_mul_p3,
        mul_assoc (C (k : ℂ)), pderiv_C_mul_p3, pderiv_C_mul_p3, hd0 (k - 1), hd1 (k - 1)]
      have hsC : (C s : P3) * C s = -1 := by rw [← map_mul, ← sq, hs, map_neg, map_one]
      linear_combination (C (k : ℂ) * C ((k - 1 : ℕ) : ℂ) * L ^ (k - 1 - 1)) * hsC
    · cases k with
      | zero => simp
      | succ k =>
        rw [hd0, hd1, Nat.add_sub_cancel, pow_succ]
        dsimp only [L]
        ring
  unfold Umode
  split_ifs
  · exact hgen Complex.I Complex.I_sq m.natAbs
  · have hEq : Uminus = X0 + C (-Complex.I) * X1 := by
      unfold Uminus; simp [sub_eq_add_neg]
    rw [hEq]
    exact hgen (-Complex.I) (by rw [neg_sq, Complex.I_sq]) m.natAbs

lemma lap3_Umode_monomial (m : ℤ) (a j : ℕ) :
    lap3 (Umode m * (X2 ^ a * R3 ^ j)) =
      Umode m * (C (((a * (a - 1) : ℕ) : ℂ)) * X2 ^ (a - 2) * R3 ^ j +
        C (((2 * j * (2 * j + 1 + 2 * a + 2 * m.natAbs) : ℕ) : ℂ)) * X2 ^ a * R3 ^ (j - 1)) := by
  obtain ⟨hlapU, hU2, hUeul⟩ := Umode_props m
  have hX20 : pderiv 0 (X2 ^ a) = 0 := by rw [pderiv_pow_p3]; simp [X2, pderiv_X]
  have hX21 : pderiv 1 (X2 ^ a) = 0 := by rw [pderiv_pow_p3]; simp [X2, pderiv_X]
  have hX22 : pderiv 2 (X2 ^ a) = C (a : ℂ) * X2 ^ (a - 1) := by
    rw [pderiv_pow_p3]; simp [X2, pderiv_X]
  rw [lap3_mul, hlapU, zero_mul, zero_add]
  have hdot1 : pderiv 0 (Umode m) * pderiv 0 (X2 ^ a * R3 ^ j) +
      pderiv 1 (Umode m) * pderiv 1 (X2 ^ a * R3 ^ j) +
      pderiv 2 (Umode m) * pderiv 2 (X2 ^ a * R3 ^ j) =
      C (2 * (j : ℂ) * (m.natAbs : ℂ)) * Umode m * X2 ^ a * R3 ^ (j - 1) := by
    simp only [hU2, hX20, hX21, pderiv_mul, zero_mul, zero_add, add_zero, pderiv_R3_pow]
    have hC : (C (2 * (j : ℂ) * (m.natAbs : ℂ)) : P3) = C (2 * (j : ℂ)) * C (m.natAbs : ℂ) := by
      rw [← map_mul]
    rw [hC, show MvPolynomial.X (0 : Fin 3) = X0 from rfl, show MvPolynomial.X (1 : Fin 3) = X1 from rfl]
    linear_combination (C (2 * (j : ℂ)) * X2 ^ a * R3 ^ (j - 1)) * hUeul
  have hlap2 : lap3 (X2 ^ a * R3 ^ j) =
      C (((a * (a - 1) : ℕ) : ℂ)) * X2 ^ (a - 2) * R3 ^ j +
      C (((2 * j * (2 * j + 1 + 2 * a) : ℕ) : ℂ)) * X2 ^ a * R3 ^ (j - 1) := by
    rw [lap3_mul, lap3_X2_pow, lap3_R3_pow, hX20, hX21, hX22, zero_mul, zero_mul, zero_add,
      zero_add, pderiv_R3_pow, show MvPolynomial.X (2 : Fin 3) = X2 from rfl]
    cases a with
    | zero =>
      simp only [Nat.cast_zero, map_zero, zero_mul, mul_zero, add_zero]
      ring
    | succ a =>
      have hp : X2 ^ a * X2 = X2 ^ (a + 1) := by rw [pow_succ]
      have hC : (C (((2 * j * (2 * j + 1 + 2 * (a + 1)) : ℕ) : ℂ)) : P3) =
          C 2 * C ((a + 1 : ℕ) : ℂ) * C (2 * (j : ℂ)) + C (((2 * j * (2 * j + 1) : ℕ) : ℂ)) := by
        simp only [← map_mul, ← map_add]; congr 1; push_cast; ring
      rw [Nat.add_sub_cancel, hC]
      linear_combination (C 2 * C ((a + 1 : ℕ) : ℂ) * C (2 * (j : ℂ)) * R3 ^ (j - 1)) * hp
  rw [hdot1, hlap2]
  have hC : (C (((2 * j * (2 * j + 1 + 2 * a + 2 * m.natAbs) : ℕ) : ℂ)) : P3) =
      C 2 * C (2 * (j : ℂ) * (m.natAbs : ℂ)) + C (((2 * j * (2 * j + 1 + 2 * a) : ℕ) : ℂ)) := by
    simp only [← map_mul, ← map_add]; congr 1; push_cast; ring
  rw [hC]
  ring

lemma legendreDeriv_coeff_recurrence (l k j : ℕ) (hk : k ≤ l) (hj : j < (l - k) / 2) :
    (legendreDeriv l k).coeff (l - k - 2 * j) * (((l - k - 2 * j) * (l - k - 2 * j - 1) : ℕ) : ℝ) +
    (legendreDeriv l k).coeff (l - k - 2 * (j + 1)) *
      (((2 * (j + 1) * (2 * l - 2 * j - 1) : ℕ) : ℝ)) = 0 := by
  set m := l - k - 2 * (j + 1) with hm_def
  have hm2 : m + 2 = l - k - 2 * j := by omega
  have hode := congrArg (fun p : Polynomial ℝ => p.coeff m) (legendreDeriv_ode l k hk)
  rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul] at hode
  have hc1 : ((1 - Polynomial.X ^ 2) * legendreDeriv l (k + 2)).coeff m =
      (((m + 2) * (m + 1) : ℕ) : ℝ) * (legendreDeriv l k).coeff (m + 2) -
      ((m * (m - 1) : ℕ) : ℝ) * (legendreDeriv l k).coeff m := by
    rw [sub_mul, one_mul, Polynomial.coeff_sub,
      ← legendreDeriv_succ l (k + 1), ← legendreDeriv_succ l k]
    have hd2 : ∀ (p : Polynomial ℝ) (r : ℕ),
        (Polynomial.derivative (Polynomial.derivative p)).coeff r =
          (((r + 2) * (r + 1) : ℕ) : ℝ) * p.coeff (r + 2) := by
      intro p r
      rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]
      push_cast; ring
    rw [hd2]
    congr 1
    by_cases hmlt : m < 2
    · have h0 : (Polynomial.X ^ 2 * Polynomial.derivative (Polynomial.derivative (legendreDeriv l k))).coeff m = 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        simp [hmlt]
      rw [h0]
      have hzero : m * (m - 1) = 0 := by
        rcases (show m = 0 ∨ m = 1 by omega) with h | h <;> simp [h]
      simp [hzero]
    · have hmeq : (m - 2) + 2 = m := by omega
      conv_lhs => rw [← hmeq]
      rw [Polynomial.coeff_X_pow_mul, hd2, hmeq, show m - 2 + 1 = m - 1 by omega]
  have hc2 : (Polynomial.C (2 * ((k + 1 : ℕ) : ℝ)) * Polynomial.X * legendreDeriv l (k + 1)).coeff m =
      2 * ((k + 1 : ℕ) : ℝ) * (m : ℝ) * (legendreDeriv l k).coeff m := by
    rw [mul_assoc, Polynomial.coeff_C_mul, ← legendreDeriv_succ l k]
    cases m with
    | zero => simp
    | succ r =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
      push_cast; ring
  rw [hc1, hc2] at hode
  have hcomb : (((l - k) * (l + k + 1) : ℕ) : ℝ) - ((m * (m - 1) : ℕ) : ℝ) -
      2 * ((k + 1 : ℕ) : ℝ) * (m : ℝ) = ((2 * (j + 1) * (2 * l - 2 * j - 1) : ℕ) : ℝ) := by
    have hm1 : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := fun n => by
      cases n with
      | zero => simp
      | succ r => push_cast; ring
    have hm_cast : (m : ℝ) = (l : ℝ) - (k : ℝ) - 2 * ((j : ℝ) + 1) := by
      rw [hm_def, Nat.cast_sub (by omega), Nat.cast_sub hk]
      push_cast; ring
    rw [hm1 m, hm_cast, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_mul,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hm2, show m + 1 = l - k - 2 * j - 1 by omega] at hode
  linear_combination hode - (legendreDeriv l k).coeff m * hcomb

lemma lap3_Htilde (l : ℕ) (m : ℤ) (hm : m.natAbs ≤ l) :
    lap3 (Htilde l m) = 0 := by
  unfold Htilde Qpoly
  set k := m.natAbs
  set d := l - k
  rw [Finset.mul_sum, lap3_sum_p3]
  have hterm : ∀ j ∈ Finset.range (d / 2 + 1),
      lap3 (Umode m * (C (((legendreDeriv l k).coeff (d - 2 * j) : ℝ) : ℂ) * X2 ^ (d - 2 * j) * R3 ^ j)) =
      C (((legendreDeriv l k).coeff (d - 2 * j) * (((d - 2 * j) * (d - 2 * j - 1) : ℕ) : ℝ) : ℝ) : ℂ) *
        (Umode m * (X2 ^ (d - 2 * j - 2) * R3 ^ j)) +
      C (((legendreDeriv l k).coeff (d - 2 * j) * (((2 * j * (2 * l - 2 * j + 1) : ℕ) : ℝ)) : ℝ) : ℂ) *
        (Umode m * (X2 ^ (d - 2 * j) * R3 ^ (j - 1))) := by
    intro j hj
    have hjle : 2 * j ≤ d := by have := Finset.mem_range.mp hj; omega
    have hre : Umode m * (C (((legendreDeriv l k).coeff (d - 2 * j) : ℝ) : ℂ) * X2 ^ (d - 2 * j) * R3 ^ j) =
        C (((legendreDeriv l k).coeff (d - 2 * j) : ℝ) : ℂ) * (Umode m * (X2 ^ (d - 2 * j) * R3 ^ j)) := by
      ring
    rw [hre, lap3_C_mul_p3, lap3_Umode_monomial]
    have h2l : 2 * j + 1 + 2 * (d - 2 * j) + 2 * k = 2 * l - 2 * j + 1 := by omega
    rw [h2l]
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast, map_mul]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hs1 : ∑ j ∈ Finset.range (d / 2 + 1),
      C (((legendreDeriv l k).coeff (d - 2 * j) * (((d - 2 * j) * (d - 2 * j - 1) : ℕ) : ℝ) : ℝ) : ℂ) *
        (Umode m * (X2 ^ (d - 2 * j - 2) * R3 ^ j)) =
      ∑ j ∈ Finset.range (d / 2),
      C (((legendreDeriv l k).coeff (d - 2 * j) * (((d - 2 * j) * (d - 2 * j - 1) : ℕ) : ℝ) : ℝ) : ℂ) *
        (Umode m * (X2 ^ (d - 2 * j - 2) * R3 ^ j)) := by
    rw [Finset.sum_range_succ]
    have hzero : (d - 2 * (d / 2)) * (d - 2 * (d / 2) - 1) = 0 := by
      rcases (show d - 2 * (d / 2) = 0 ∨ d - 2 * (d / 2) = 1 by omega) with h | h <;> simp [h]
    simp [hzero]
  have hs2 : ∑ j ∈ Finset.range (d / 2 + 1),
      C (((legendreDeriv l k).coeff (d - 2 * j) * (((2 * j * (2 * l - 2 * j + 1) : ℕ) : ℝ)) : ℝ) : ℂ) *
        (Umode m * (X2 ^ (d - 2 * j) * R3 ^ (j - 1))) =
      ∑ j ∈ Finset.range (d / 2),
      C (((legendreDeriv l k).coeff (d - 2 * (j + 1)) *
        (((2 * (j + 1) * (2 * l - 2 * j - 1) : ℕ) : ℝ)) : ℝ) : ℂ) *
        (Umode m * (X2 ^ (d - 2 * j - 2) * R3 ^ j)) := by
    rw [Finset.sum_range_succ']
    simp only [mul_zero, zero_mul, Nat.cast_zero, Complex.ofReal_zero, map_zero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < d / 2 := Finset.mem_range.mp hj
    have h1 : d - 2 * (j + 1) = d - 2 * j - 2 := by omega
    have h2 : 2 * l - 2 * (j + 1) + 1 = 2 * l - 2 * j - 1 := by omega
    rw [h1, h2, Nat.add_sub_cancel]
  rw [hs1, hs2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [← add_mul, ← map_add, ← Complex.ofReal_add]
  have hrec := legendreDeriv_coeff_recurrence l k j hm (Finset.mem_range.mp hj)
  rw [hrec, Complex.ofReal_zero, map_zero, zero_mul]

lemma lap3_Hpoly (l : ℕ) (m : ℤ) (hm : m.natAbs ≤ l) :
    lap3 (Hpoly l m) = 0 := by
  unfold Hpoly
  rw [lap3_C_mul_p3, lap3_Htilde l m hm, mul_zero]

-- Fischer orthogonality of Hpoly l m
noncomputable def Dplus (p : P3) : P3 := pderiv 0 p - C Complex.I * pderiv 1 p
noncomputable def Dminus (p : P3) : P3 := pderiv 0 p + C Complex.I * pderiv 1 p

lemma fischer_Uplus_mul (p q : P3) : fischer (Uplus * p) q = fischer p (Dplus q) := by
  unfold Uplus Dplus X0 X1
  rw [add_mul, mul_assoc, fischer_add_left, fischer_X_mul, fischer_C_mul_left, fischer_X_mul,
    Complex.conj_I, fischer_sub_right, fischer_C_mul_right]
  ring

lemma fischer_Uminus_mul (p q : P3) : fischer (Uminus * p) q = fischer p (Dminus q) := by
  unfold Uminus Dminus X0 X1
  rw [sub_mul, mul_assoc, sub_eq_add_neg, fischer_add_left,
    show -(C Complex.I * (MvPolynomial.X 1 * p)) = C (-Complex.I) * (MvPolynomial.X 1 * p) by simp,
    fischer_X_mul, fischer_C_mul_left, fischer_X_mul, map_neg, Complex.conj_I, neg_neg,
    fischer_add_right, fischer_C_mul_right]

lemma Dplus_add (p q : P3) : Dplus (p + q) = Dplus p + Dplus q := by
  unfold Dplus; simp only [map_add]; ring

lemma Dminus_add (p q : P3) : Dminus (p + q) = Dminus p + Dminus q := by
  unfold Dminus; simp only [map_add]; ring

lemma Dplus_C_mul (c : ℂ) (p : P3) : Dplus (C c * p) = C c * Dplus p := by
  unfold Dplus; simp only [pderiv_C_mul_p3]; ring

lemma Dminus_C_mul (c : ℂ) (p : P3) : Dminus (C c * p) = C c * Dminus p := by
  unfold Dminus; simp only [pderiv_C_mul_p3]; ring

lemma Dplus_mul (p q : P3) : Dplus (p * q) = Dplus p * q + p * Dplus q := by
  unfold Dplus; simp only [pderiv_mul]; ring

lemma Dminus_mul (p q : P3) : Dminus (p * q) = Dminus p * q + p * Dminus q := by
  unfold Dminus; simp only [pderiv_mul]; ring

lemma Dplus_Uplus : Dplus Uplus = C 2 := by
  unfold Dplus Uplus X0 X1
  simp only [map_add, pderiv_X, pderiv_C_mul_p3]
  norm_num
  rw [← map_mul, Complex.I_mul_I, ← map_one C, ← map_sub]
  norm_num

lemma Dplus_Uminus : Dplus Uminus = 0 := by
  unfold Dplus Uminus X0 X1
  simp only [map_sub, pderiv_X, pderiv_C_mul_p3]
  norm_num
  rw [← map_mul, Complex.I_mul_I, ← map_one C, ← map_add]
  norm_num

lemma Dplus_X2 : Dplus X2 = 0 := by
  unfold Dplus X2; simp [pderiv_X]

lemma Dminus_Uplus : Dminus Uplus = 0 := by
  unfold Dminus Uplus X0 X1
  simp only [map_add, pderiv_X, pderiv_C_mul_p3]
  norm_num
  rw [← map_mul, Complex.I_mul_I, ← map_one C, ← map_add]
  norm_num

lemma Dminus_Uminus : Dminus Uminus = C 2 := by
  unfold Dminus Uminus X0 X1
  simp only [map_sub, pderiv_X, pderiv_C_mul_p3]
  norm_num
  rw [← map_mul, Complex.I_mul_I, ← map_one C, ← map_neg, ← map_add]
  norm_num

lemma Dminus_X2 : Dminus X2 = 0 := by
  unfold Dminus X2; simp [pderiv_X]

lemma fischer_Uplus_pow_X2_pow (a b : ℕ) (q : P3) :
    fischer (Uplus ^ a * X2 ^ b) q = MvPolynomial.eval 0 (Dplus^[a] ((pderiv 2)^[b] q)) := by
  have h1 : ∀ a q, fischer (Uplus ^ a * X2 ^ b) q = fischer (X2 ^ b) (Dplus^[a] q) := by
    intro a
    induction a with
    | zero => intro q; simp
    | succ a ih =>
      intro q
      rw [pow_succ', mul_assoc, fischer_Uplus_mul, ih, Function.iterate_succ_apply]
  have h2 : ∀ b q, fischer (X2 ^ b) q = fischer 1 ((pderiv 2)^[b] q) := by
    intro b
    induction b with
    | zero => intro q; simp
    | succ b ih =>
      intro q
      rw [pow_succ', show X2 * X2 ^ b = MvPolynomial.X 2 * X2 ^ b from rfl, fischer_X_mul, ih,
        Function.iterate_succ_apply]
  have hcomm : Function.Commute Dplus (pderiv 2) := by
    intro p
    unfold Dplus
    rw [map_sub, pderiv_C_mul_p3, pderiv_comm_p3 0 2, pderiv_comm_p3 1 2]
  rw [h1, h2, ← hcomm.iterate_iterate a b q]
  rw [show (1 : P3) = monomial 0 1 by simp, fischer_monomial_left]
  simp only [multiFact, Finsupp.coe_zero, Pi.zero_apply, Nat.factorial_zero, mul_one,
    Nat.cast_one, Complex.ofReal_one, map_one, one_mul]
  rw [← eval_zero_eq_coeff_zero_p3]

lemma fischer_Uminus_pow_X2_pow (a b : ℕ) (q : P3) :
    fischer (Uminus ^ a * X2 ^ b) q = MvPolynomial.eval 0 (Dminus^[a] ((pderiv 2)^[b] q)) := by
  have h1 : ∀ a q, fischer (Uminus ^ a * X2 ^ b) q = fischer (X2 ^ b) (Dminus^[a] q) := by
    intro a
    induction a with
    | zero => intro q; simp
    | succ a ih =>
      intro q
      rw [pow_succ', mul_assoc, fischer_Uminus_mul, ih, Function.iterate_succ_apply]
  have h2 : ∀ b q, fischer (X2 ^ b) q = fischer 1 ((pderiv 2)^[b] q) := by
    intro b
    induction b with
    | zero => intro q; simp
    | succ b ih =>
      intro q
      rw [pow_succ', show X2 * X2 ^ b = MvPolynomial.X 2 * X2 ^ b from rfl, fischer_X_mul, ih,
        Function.iterate_succ_apply]
  have hcomm : Function.Commute Dminus (pderiv 2) := by
    intro p
    unfold Dminus
    rw [map_add, pderiv_C_mul_p3, pderiv_comm_p3 0 2, pderiv_comm_p3 1 2]
  rw [h1, h2, ← hcomm.iterate_iterate a b q]
  rw [show (1 : P3) = monomial 0 1 by simp, fischer_monomial_left]
  simp only [multiFact, Finsupp.coe_zero, Pi.zero_apply, Nat.factorial_zero, mul_one,
    Nat.cast_one, Complex.ofReal_one, map_one, one_mul]
  rw [← eval_zero_eq_coeff_zero_p3]

lemma Dplus_iter_Uminus_mul (n : ℕ) (g : P3) :
    Dplus^[n] (Uminus * g) = Uminus * Dplus^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' Dplus n, ih, Dplus_mul, Dplus_Uminus, zero_mul, zero_add,
      ← Function.iterate_succ_apply' Dplus n]

lemma Dminus_iter_Uplus_mul (n : ℕ) (g : P3) :
    Dminus^[n] (Uplus * g) = Uplus * Dminus^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' Dminus n, ih, Dminus_mul, Dminus_Uplus, zero_mul, zero_add,
      ← Function.iterate_succ_apply' Dminus n]

lemma pderiv2_iter_Uplus_mul (n : ℕ) (g : P3) :
    (pderiv 2)^[n] (Uplus * g) = Uplus * (pderiv 2)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 : pderiv 2 Uplus = 0 := by unfold Uplus X0 X1; simp [pderiv_X]
    rw [Function.iterate_succ_apply' (pderiv 2) n, ih, pderiv_mul, h0, zero_mul, zero_add,
      ← Function.iterate_succ_apply' (pderiv 2) n]

lemma pderiv2_iter_Uminus_mul (n : ℕ) (g : P3) :
    (pderiv 2)^[n] (Uminus * g) = Uminus * (pderiv 2)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 : pderiv 2 Uminus = 0 := by unfold Uminus X0 X1; simp [pderiv_X]
    rw [Function.iterate_succ_apply' (pderiv 2) n, ih, pderiv_mul, h0, zero_mul, zero_add,
      ← Function.iterate_succ_apply' (pderiv 2) n]

lemma eval0_Uplus : MvPolynomial.eval 0 Uplus = 0 := by simp [Uplus, X0, X1]
lemma eval0_Uminus : MvPolynomial.eval 0 Uminus = 0 := by simp [Uminus, X0, X1]

lemma Dplus_iter_Uplus_pow (k a : ℕ) :
    Dplus^[k] (Uplus ^ a) = C ((2 : ℂ) ^ k * (a.descFactorial k : ℂ)) * Uplus ^ (a - k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hd : Dplus (Uplus ^ a) = C (2 * (a : ℂ)) * Uplus ^ (a - 1) := by
      cases a with
      | zero => simp [Dplus]
      | succ a =>
        clear ih
        induction a with
        | zero => simp [Dplus_Uplus]
        | succ a iha =>
          rw [pow_succ, Dplus_mul, iha, Dplus_Uplus, Nat.add_sub_cancel]
          have hC : (C (2 * ((a + 1 + 1 : ℕ) : ℂ)) : P3) = C (2 * ((a + 1 : ℕ) : ℂ)) + C 2 := by
            rw [← map_add]; congr 1; push_cast; ring
          rw [show a + 1 + 1 - 1 = a + 1 by omega, hC, pow_succ]
          ring
    rw [hd]
    have hCiter : ∀ n (c : ℂ) (p : P3), Dplus^[n] (C c * p) = C c * Dplus^[n] p := by
      intro n c p
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply' Dplus n, ihn, Dplus_C_mul, ← Function.iterate_succ_apply' Dplus n]
    rw [hCiter, ih (a - 1), ← mul_assoc, ← C_mul, Nat.sub_sub, add_comm 1 k]
    cases a with
    | zero => simp
    | succ a =>
      simp only [Nat.add_sub_cancel, descFactorial_succ_succ_nat]
      congr 2
      push_cast; ring

lemma Dminus_iter_Uminus_pow (k a : ℕ) :
    Dminus^[k] (Uminus ^ a) = C ((2 : ℂ) ^ k * (a.descFactorial k : ℂ)) * Uminus ^ (a - k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hd : Dminus (Uminus ^ a) = C (2 * (a : ℂ)) * Uminus ^ (a - 1) := by
      cases a with
      | zero => simp [Dminus]
      | succ a =>
        clear ih
        induction a with
        | zero => simp [Dminus_Uminus]
        | succ a iha =>
          rw [pow_succ, Dminus_mul, iha, Dminus_Uminus, Nat.add_sub_cancel]
          have hC : (C (2 * ((a + 1 + 1 : ℕ) : ℂ)) : P3) = C (2 * ((a + 1 : ℕ) : ℂ)) + C 2 := by
            rw [← map_add]; congr 1; push_cast; ring
          rw [show a + 1 + 1 - 1 = a + 1 by omega, hC, pow_succ]
          ring
    rw [hd]
    have hCiter : ∀ n (c : ℂ) (p : P3), Dminus^[n] (C c * p) = C c * Dminus^[n] p := by
      intro n c p
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply' Dminus n, ihn, Dminus_C_mul, ← Function.iterate_succ_apply' Dminus n]
    rw [hCiter, ih (a - 1), ← mul_assoc, ← C_mul, Nat.sub_sub, add_comm 1 k]
    cases a with
    | zero => simp
    | succ a =>
      simp only [Nat.add_sub_cancel, descFactorial_succ_succ_nat]
      congr 2
      push_cast; ring

lemma pderiv2_iter_X2_pow (r b : ℕ) :
    (pderiv 2)^[r] (X2 ^ b) = C (b.descFactorial r : ℂ) * X2 ^ (b - r) := by
  induction r generalizing b with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    have hd : pderiv 2 (X2 ^ b) = C (b : ℂ) * X2 ^ (b - 1) := by
      rw [pderiv_pow_p3]; simp [X2, pderiv_X]
    rw [hd]
    have hCiter : ∀ n (c : ℂ) (p : P3), (pderiv 2)^[n] (C c * p) = C c * (pderiv 2)^[n] p := by
      intro n c p
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply' (pderiv 2) n, ihn, pderiv_C_mul_p3,
          ← Function.iterate_succ_apply' (pderiv 2) n]
    rw [hCiter, ih (b - 1), ← mul_assoc, ← C_mul, Nat.sub_sub, add_comm 1 r]
    cases b with
    | zero => simp
    | succ b =>
      simp only [Nat.add_sub_cancel, descFactorial_succ_succ_nat]
      congr 2
      push_cast; ring

lemma Qpoly_top_decomp (l k : ℕ) :
    ∃ S : P3, Qpoly l k = C (((legendreDeriv l k).coeff (l - k) : ℝ) : ℂ) * X2 ^ (l - k) + R3 * S := by
  unfold Qpoly
  rw [Finset.sum_range_succ']
  simp only [mul_zero, Nat.sub_zero, pow_zero, mul_one]
  refine ⟨∑ j ∈ Finset.range ((l - k) / 2),
    C (((legendreDeriv l k).coeff (l - k - 2 * (j + 1)) : ℝ) : ℂ) * X2 ^ (l - k - 2 * (j + 1)) * R3 ^ j, ?_⟩
  rw [add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ]; ring

lemma R3_pow_decomp (j : ℕ) :
    ∃ T : P3, R3 ^ j = X2 ^ (2 * j) + (Uplus * Uminus) * T := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    rcases ih with ⟨T, hT⟩
    refine ⟨X2 ^ (2 * j) + R3 * T, ?_⟩
    rw [pow_succ, hT, R3_eq_U_add_X2, show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]
    ring

lemma Qpoly_one_decomp (l k : ℕ) (hk : k ≤ l) :
    ∃ T : P3, Qpoly l k =
      C (((legendreDeriv l k).eval 1 : ℝ) : ℂ) * X2 ^ (l - k) + (Uplus * Uminus) * T := by
  have hT : ∀ j : ℕ, ∃ T : P3, R3 ^ j = X2 ^ (2 * j) + (Uplus * Uminus) * T := R3_pow_decomp
  choose T hT using hT
  unfold Qpoly
  have hsum : ∀ j ∈ Finset.range ((l - k) / 2 + 1),
      C (((legendreDeriv l k).coeff (l - k - 2 * j) : ℝ) : ℂ) * X2 ^ (l - k - 2 * j) * R3 ^ j =
      C (((legendreDeriv l k).coeff (l - k - 2 * j) : ℝ) : ℂ) * X2 ^ (l - k) +
      (Uplus * Uminus) *
        (C (((legendreDeriv l k).coeff (l - k - 2 * j) : ℝ) : ℂ) * X2 ^ (l - k - 2 * j) * T j) := by
    intro j hj
    have hjle : 2 * j ≤ l - k := by have := Finset.mem_range.mp hj; omega
    rw [hT j]
    have hpow : X2 ^ (l - k - 2 * j) * X2 ^ (2 * j) = X2 ^ (l - k) := by
      rw [← pow_add, Nat.sub_add_cancel hjle]
    linear_combination C (((legendreDeriv l k).coeff (l - k - 2 * j) : ℝ) : ℂ) * hpow
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  refine ⟨∑ j ∈ Finset.range ((l - k) / 2 + 1),
    C (((legendreDeriv l k).coeff (l - k - 2 * j) : ℝ) : ℂ) * X2 ^ (l - k - 2 * j) * T j, ?_⟩
  congr 1
  rw [← map_sum, ← Complex.ofReal_sum]
  congr 2
  have hev := legendreDeriv_eval_even_sum l k hk 1
  simp only [one_pow, mul_one] at hev
  exact congrArg ((↑) : ℝ → ℂ) hev.symm

lemma fischer_Uplus_X2_Umode_X2 (l k : ℕ) (m' : ℤ) (hk : k ≤ l) (hm' : m'.natAbs ≤ l) :
    fischer (Uplus ^ k * X2 ^ (l - k)) (Umode m' * X2 ^ (l - m'.natAbs)) =
      if m' = (k : ℤ) then (2 : ℂ) ^ k * (k.factorial : ℂ) * ((l - k).factorial : ℂ) else 0 := by
  rw [fischer_Uplus_pow_X2_pow]
  unfold Umode
  split_ifs with h0 heq
  · have hkm : m'.natAbs = k := by omega
    rw [hkm]
    have h1 : ∀ a c (p : P3), (pderiv 2)^[c] (Uplus ^ a * p) = Uplus ^ a * (pderiv 2)^[c] p := by
      intro a c
      induction a with
      | zero => intro p; simp
      | succ a iha =>
        intro p; rw [pow_succ', mul_assoc, pderiv2_iter_Uplus_mul, iha, mul_assoc]
    have hX2 : ∀ c, Dplus (X2 ^ c) = 0 := by
      intro c
      induction c with
      | zero => simp [Dplus]
      | succ c ihc => rw [pow_succ, Dplus_mul, ihc, Dplus_X2, zero_mul, mul_zero, add_zero]
    have h2 : ∀ a c (p : P3), Dplus^[a] (p * X2 ^ c) = Dplus^[a] p * X2 ^ c := by
      intro a c
      induction a with
      | zero => intro p; rfl
      | succ a iha =>
        intro p
        rw [Function.iterate_succ_apply' Dplus a, iha, Dplus_mul, hX2 c, mul_zero, add_zero,
          ← Function.iterate_succ_apply' Dplus a]
    have hCiter : ∀ n (c : ℂ) (p : P3), Dplus^[n] (C c * p) = C c * Dplus^[n] p := by
      intro n c p
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply' Dplus n, ihn, Dplus_C_mul, ← Function.iterate_succ_apply' Dplus n]
    rw [h1, pderiv2_iter_X2_pow, Nat.sub_self, pow_zero, mul_one,
      mul_comm (Uplus ^ k), show C (((l - k).descFactorial (l - k) : ℂ)) * Uplus ^ k =
        C (((l - k).descFactorial (l - k) : ℂ)) * (Uplus ^ k * X2 ^ 0) by simp,
      hCiter, h2, Dplus_iter_Uplus_pow, Nat.sub_self, pow_zero, pow_zero, mul_one, mul_one,
      Nat.descFactorial_self, Nat.descFactorial_self, eval_mul, eval_C, eval_C]
    ring
  · have hne : m'.natAbs ≠ k := by omega
    have h1 : ∀ a c (p : P3), (pderiv 2)^[c] (Uplus ^ a * p) = Uplus ^ a * (pderiv 2)^[c] p := by
      intro a c
      induction a with
      | zero => intro p; simp
      | succ a iha =>
        intro p; rw [pow_succ', mul_assoc, pderiv2_iter_Uplus_mul, iha, mul_assoc]
    have hX2 : ∀ c, Dplus (X2 ^ c) = 0 := by
      intro c
      induction c with
      | zero => simp [Dplus]
      | succ c ihc => rw [pow_succ, Dplus_mul, ihc, Dplus_X2, zero_mul, mul_zero, add_zero]
    have h2 : ∀ a c (p : P3), Dplus^[a] (p * X2 ^ c) = Dplus^[a] p * X2 ^ c := by
      intro a c
      induction a with
      | zero => intro p; rfl
      | succ a iha =>
        intro p
        rw [Function.iterate_succ_apply' Dplus a, iha, Dplus_mul, hX2 c, mul_zero, add_zero,
          ← Function.iterate_succ_apply' Dplus a]
    have hCiter : ∀ n (c : ℂ) (p : P3), Dplus^[n] (C c * p) = C c * Dplus^[n] p := by
      intro n c p
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply' Dplus n, ihn, Dplus_C_mul, ← Function.iterate_succ_apply' Dplus n]
    rw [h1, pderiv2_iter_X2_pow, show Uplus ^ m'.natAbs * (C (((l - m'.natAbs).descFactorial (l - k) : ℂ)) *
        X2 ^ (l - m'.natAbs - (l - k))) =
        C (((l - m'.natAbs).descFactorial (l - k) : ℂ)) * (Uplus ^ m'.natAbs * X2 ^ (l - m'.natAbs - (l - k))) by ring,
      hCiter, h2, Dplus_iter_Uplus_pow]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
    · have hlt2 : l - m'.natAbs < l - k := by omega
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt2]; simp
  · omega
  · have hpos : 1 ≤ m'.natAbs := by omega
    rw [show Uminus ^ m'.natAbs = Uminus * Uminus ^ (m'.natAbs - 1) by
      conv_lhs => rw [show m'.natAbs = (m'.natAbs - 1) + 1 by omega, pow_succ'],
      mul_assoc, pderiv2_iter_Uminus_mul, Dplus_iter_Uminus_mul, map_mul, eval0_Uminus, zero_mul]

lemma fischer_Uminus_X2_Umode_X2 (l k : ℕ) (m' : ℤ) (hk : k ≤ l) (hkpos : 1 ≤ k) (hm' : m'.natAbs ≤ l) :
    fischer (Uminus ^ k * X2 ^ (l - k)) (Umode m' * X2 ^ (l - m'.natAbs)) =
      if m' = -(k : ℤ) then (2 : ℂ) ^ k * (k.factorial : ℂ) * ((l - k).factorial : ℂ) else 0 := by
  rw [fischer_Uminus_pow_X2_pow]
  unfold Umode
  split_ifs with h0 heq
  · omega
  · by_cases hm0 : m'.natAbs = 0
    · have hX2 : ∀ c, Dminus (X2 ^ c) = 0 := by
        intro c
        induction c with
        | zero => simp [Dminus]
        | succ c ihc => rw [pow_succ, Dminus_mul, ihc, Dminus_X2, zero_mul, mul_zero, add_zero]
      have h1 : ∀ a c (p : P3), Dminus^[a] (p * X2 ^ c) = Dminus^[a] p * X2 ^ c := by
        intro a c
        induction a with
        | zero => intro p; rfl
        | succ a iha =>
          intro p
          rw [Function.iterate_succ_apply' Dminus a, iha, Dminus_mul, hX2 c, mul_zero, add_zero,
            ← Function.iterate_succ_apply' Dminus a]
      rw [hm0, pow_zero, one_mul, pderiv2_iter_X2_pow, h1]
      have hDC : ∀ (n : ℕ) (c : ℂ), 1 ≤ n → Dminus^[n] (C c) = 0 := by
        intro n c hn
        cases n with
        | zero => omega
        | succ n =>
          clear hn
          rw [Function.iterate_succ_apply, show Dminus (C c) = 0 by simp [Dminus]]
          induction n with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply' Dminus m, ihm]; simp [Dminus]
      rw [hDC k _ hkpos]
      rw [zero_mul, map_zero]
    · rw [show Uplus ^ m'.natAbs = Uplus * Uplus ^ (m'.natAbs - 1) by
        conv_lhs => rw [show m'.natAbs = (m'.natAbs - 1) + 1 by omega, pow_succ'],
        mul_assoc, pderiv2_iter_Uplus_mul, Dminus_iter_Uplus_mul, map_mul, eval0_Uplus, zero_mul]
  · have hkm : m'.natAbs = k := by omega
    rw [hkm]
    have h1 : ∀ a c (p : P3), (pderiv 2)^[c] (Uminus ^ a * p) = Uminus ^ a * (pderiv 2)^[c] p := by
      intro a c
      induction a with
      | zero => intro p; simp
      | succ a iha =>
        intro p; rw [pow_succ', mul_assoc, pderiv2_iter_Uminus_mul, iha, mul_assoc]
    have hX2 : ∀ c, Dminus (X2 ^ c) = 0 := by
      intro c
      induction c with
      | zero => simp [Dminus]
      | succ c ihc => rw [pow_succ, Dminus_mul, ihc, Dminus_X2, zero_mul, mul_zero, add_zero]
    have h2 : ∀ a c (p : P3), Dminus^[a] (p * X2 ^ c) = Dminus^[a] p * X2 ^ c := by
      intro a c
      induction a with
      | zero => intro p; rfl
      | succ a iha =>
        intro p
        rw [Function.iterate_succ_apply' Dminus a, iha, Dminus_mul, hX2 c, mul_zero, add_zero,
          ← Function.iterate_succ_apply' Dminus a]
    have hCiter : ∀ n (c : ℂ) (p : P3), Dminus^[n] (C c * p) = C c * Dminus^[n] p := by
      intro n c p
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply' Dminus n, ihn, Dminus_C_mul, ← Function.iterate_succ_apply' Dminus n]
    rw [h1, pderiv2_iter_X2_pow, Nat.sub_self, pow_zero, mul_one,
      show Uminus ^ k * C (((l - k).descFactorial (l - k) : ℂ)) =
        C (((l - k).descFactorial (l - k) : ℂ)) * (Uminus ^ k * X2 ^ 0) by simp [mul_comm],
      hCiter, h2, Dminus_iter_Uminus_pow, Nat.sub_self, pow_zero, pow_zero, mul_one, mul_one,
      Nat.descFactorial_self, Nat.descFactorial_self, eval_mul, eval_C, eval_C]
    ring
  · have hne : m'.natAbs ≠ k := by omega
    have h1 : ∀ a c (p : P3), (pderiv 2)^[c] (Uminus ^ a * p) = Uminus ^ a * (pderiv 2)^[c] p := by
      intro a c
      induction a with
      | zero => intro p; simp
      | succ a iha =>
        intro p; rw [pow_succ', mul_assoc, pderiv2_iter_Uminus_mul, iha, mul_assoc]
    have hX2 : ∀ c, Dminus (X2 ^ c) = 0 := by
      intro c
      induction c with
      | zero => simp [Dminus]
      | succ c ihc => rw [pow_succ, Dminus_mul, ihc, Dminus_X2, zero_mul, mul_zero, add_zero]
    have h2 : ∀ a c (p : P3), Dminus^[a] (p * X2 ^ c) = Dminus^[a] p * X2 ^ c := by
      intro a c
      induction a with
      | zero => intro p; rfl
      | succ a iha =>
        intro p
        rw [Function.iterate_succ_apply' Dminus a, iha, Dminus_mul, hX2 c, mul_zero, add_zero,
          ← Function.iterate_succ_apply' Dminus a]
    have hCiter : ∀ n (c : ℂ) (p : P3), Dminus^[n] (C c * p) = C c * Dminus^[n] p := by
      intro n c p
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply' Dminus n, ihn, Dminus_C_mul, ← Function.iterate_succ_apply' Dminus n]
    rw [h1, pderiv2_iter_X2_pow, show Uminus ^ m'.natAbs * (C (((l - m'.natAbs).descFactorial (l - k) : ℂ)) *
        X2 ^ (l - m'.natAbs - (l - k))) =
        C (((l - m'.natAbs).descFactorial (l - k) : ℂ)) * (Uminus ^ m'.natAbs * X2 ^ (l - m'.natAbs - (l - k))) by ring,
      hCiter, h2, Dminus_iter_Uminus_pow]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
    · have hlt2 : l - m'.natAbs < l - k := by omega
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt2]; simp

noncomputable def LambdaL (l : ℕ) : ℝ :=
  (2 * (l : ℝ) + 1) / (4 * Real.pi) * (((2 * l).factorial : ℝ) / ((2 : ℝ) ^ l * (l.factorial : ℝ)))

lemma LambdaL_pos (l : ℕ) : 0 < LambdaL l := by
  unfold LambdaL
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

lemma fischer_Hpoly_orth (l : ℕ) (m m' : ℤ) (hm : m.natAbs ≤ l) (hm' : m'.natAbs ≤ l) :
    fischer (Hpoly l m) (Hpoly l m') = if m = m' then (LambdaL l : ℂ) else 0 := by
  unfold Hpoly Htilde
  rw [fischer_C_mul_left, fischer_C_mul_right, Complex.conj_ofReal]
  obtain ⟨S, hS⟩ := Qpoly_top_decomp l m.natAbs
  rw [hS, mul_add, fischer_add_left]
  have hR0 : fischer (Umode m * (R3 * S)) (Umode m' * Qpoly l m'.natAbs) = 0 := by
    rw [show Umode m * (R3 * S) = R3 * (Umode m * S) by ring, fischer_R3_mul]
    change fischer (Umode m * S) (lap3 (Htilde l m')) = 0
    rw [lap3_Htilde l m' hm', fischer_zero_right]
  rw [hR0, add_zero]
  rw [show Umode m * (C (((legendreDeriv l m.natAbs).coeff (l - m.natAbs) : ℝ) : ℂ) * X2 ^ (l - m.natAbs)) =
      C (((legendreDeriv l m.natAbs).coeff (l - m.natAbs) : ℝ) : ℂ) * (Umode m * X2 ^ (l - m.natAbs)) by ring,
    fischer_C_mul_left, Complex.conj_ofReal]
  obtain ⟨T, hT⟩ := Qpoly_one_decomp l m'.natAbs hm'
  rw [hT, mul_add, fischer_add_right]
  have hUU0 : fischer (Umode m * X2 ^ (l - m.natAbs)) (Umode m' * ((Uplus * Uminus) * T)) = 0 := by
    by_cases h0 : 0 ≤ m
    · rw [show Umode m = Uplus ^ m.natAbs by simp [Umode, h0], fischer_Uplus_pow_X2_pow,
        show Umode m' * ((Uplus * Uminus) * T) = Uminus * (Umode m' * (Uplus * T)) by ring,
        pderiv2_iter_Uminus_mul, Dplus_iter_Uminus_mul, map_mul, eval0_Uminus, zero_mul]
    · rw [show Umode m = Uminus ^ m.natAbs by simp [Umode, h0], fischer_Uminus_pow_X2_pow,
        show Umode m' * ((Uplus * Uminus) * T) = Uplus * (Umode m' * (Uminus * T)) by ring,
        pderiv2_iter_Uplus_mul, Dminus_iter_Uplus_mul, map_mul, eval0_Uplus, zero_mul]
  rw [hUU0, add_zero,
    show Umode m' * (C (((legendreDeriv l m'.natAbs).eval 1 : ℝ) : ℂ) * X2 ^ (l - m'.natAbs)) =
      C (((legendreDeriv l m'.natAbs).eval 1 : ℝ) : ℂ) * (Umode m' * X2 ^ (l - m'.natAbs)) by ring,
    fischer_C_mul_right]
  have hcore : fischer (Umode m * X2 ^ (l - m.natAbs)) (Umode m' * X2 ^ (l - m'.natAbs)) =
      if m = m' then (2 : ℂ) ^ m.natAbs * (m.natAbs.factorial : ℂ) * ((l - m.natAbs).factorial : ℂ) else 0 := by
    by_cases h0 : 0 ≤ m
    · rw [show Umode m = Uplus ^ m.natAbs by simp [Umode, h0],
        fischer_Uplus_X2_Umode_X2 l m.natAbs m' hm hm']
      have hiff : m' = (m.natAbs : ℤ) ↔ m = m' := by omega
      rw [if_congr hiff rfl rfl]
    · have hkpos : 1 ≤ m.natAbs := by omega
      rw [show Umode m = Uminus ^ m.natAbs by simp [Umode, h0],
        fischer_Uminus_X2_Umode_X2 l m.natAbs m' hm hkpos hm']
      have hiff : m' = -(m.natAbs : ℤ) ↔ m = m' := by omega
      rw [if_congr hiff rfl rfl]
  rw [hcore]
  split_ifs with heq
  · subst heq
    set k := m.natAbs
    rw [legendreDeriv_coeff_top l k hm, legendreDeriv_eval_one l k hm]
    unfold cHarm LambdaL
    have hsq : (Real.sqrt ((2 * (l : ℝ) + 1) / (4 * Real.pi) *
        (((l - k).factorial : ℝ) / ((l + k).factorial : ℝ))) : ℂ) *
        (Real.sqrt ((2 * (l : ℝ) + 1) / (4 * Real.pi) *
        (((l - k).factorial : ℝ) / ((l + k).factorial : ℝ))) : ℂ) =
        (((2 * (l : ℝ) + 1) / (4 * Real.pi) *
        (((l - k).factorial : ℝ) / ((l + k).factorial : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    have hcast : (((2 : ℂ) ^ k * (k.factorial : ℂ) * ((l - k).factorial : ℂ))) =
        ((((2 : ℝ) ^ k * (k.factorial : ℝ) * ((l - k).factorial : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast]
    have hlhs : ((Real.sqrt ((2 * ↑l + 1) / (4 * Real.pi) * (↑(l - k).factorial / ↑(l + k).factorial)) : ℂ) *
        ((Real.sqrt ((2 * ↑l + 1) / (4 * Real.pi) * (↑(l - k).factorial / ↑(l + k).factorial)) : ℂ) *
        (((↑(2 * l).factorial / (2 ^ l * ↑l.factorial * ↑(l - k).factorial) : ℝ) : ℂ) *
        (((↑(l + k).factorial / (2 ^ k * ↑k.factorial * ↑(l - k).factorial) : ℝ) : ℂ) *
        (((2 ^ k * ↑k.factorial * ↑(l - k).factorial : ℝ) : ℂ)))))) =
        ((((2 * (l : ℝ) + 1) / (4 * Real.pi) * (((l - k).factorial : ℝ) / ((l + k).factorial : ℝ))) *
          (((2 * l).factorial : ℝ) / ((2 : ℝ) ^ l * (l.factorial : ℝ) * ((l - k).factorial : ℝ))) *
          (((l + k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((l - k).factorial : ℝ))) *
          ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((l - k).factorial : ℝ)) : ℝ) : ℂ) := by
      rw [← mul_assoc (Real.sqrt _ : ℂ), hsq]
      simp only [← Complex.ofReal_mul]
      congr 1; ring
    rw [hlhs]
    congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  · simp

-- Reproducing kernel & Addition Theorem
noncomputable def HpolyV (l : ℕ) (m : ↥(Finset.Icc (-(l : ℤ)) l)) : V l :=
  ⟨⟨Hpoly l m.1, (mem_homogeneousSubmodule l (Hpoly l m.1)).mpr
      (isHomogeneous_Hpoly l m.1 (by have := Finset.mem_Icc.mp m.2; omega))⟩,
   lap3_Hpoly l m.1 (by have := Finset.mem_Icc.mp m.2; omega)⟩

lemma HpolyV_val (l : ℕ) (m : ↥(Finset.Icc (-(l : ℤ)) l)) :
    (HpolyV l m).1.1 = Hpoly l m.1 := rfl

noncomputable def projV (l : ℕ) (q : P3) : P3 :=
  C (1 / (LambdaL l : ℂ)) *
    ∑ m ∈ Finset.Icc (-(l : ℤ)) l, C (fischer (Hpoly l m) q) * Hpoly l m

lemma exists_Hpoly_coords (l : ℕ) (p : P3) (hp : p.IsHomogeneous l) (hlap : lap3 p = 0) :
    ∃ g : Fin (2 * l + 1) → ℂ,
      p = ∑ j : Fin (2 * l + 1), g j • Hpoly l ((j : ℤ) - l) := by
  let emb : Fin (2 * l + 1) → E l := fun j =>
    ⟨Hpoly l ((j : ℤ) - l), (mem_homogeneousSubmodule l _).mpr
        (isHomogeneous_Hpoly l _ (by omega))⟩
  let F : (Fin (2 * l + 1) → ℂ) →ₗ[ℂ] E l :=
    { toFun := fun g => ∑ j : Fin (2 * l + 1), g j • emb j
      map_add' := fun g₁ g₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c g => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  have hemb_val : ∀ j : Fin (2 * l + 1), (emb j).1 = Hpoly l ((j : ℤ) - l) := fun _ => rfl
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have hval : ∑ j : Fin (2 * l + 1), g j • Hpoly l ((j : ℤ) - l) = 0 := by
      have := congrArg Subtype.val hg
      simpa only [F, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum,
        SetLike.val_smul, ZeroMemClass.coe_zero, hemb_val] using this
    ext i
    have hf := congrArg (fischer (Hpoly l ((i : ℤ) - l))) hval
    rw [fischer_zero_right, fischer_sum_right] at hf
    have hterm : ∀ j : Fin (2 * l + 1),
        fischer (Hpoly l ((i : ℤ) - l)) (g j • Hpoly l ((j : ℤ) - l)) =
        if j = i then g i * (LambdaL l : ℂ) else 0 := by
      intro j
      rw [fischer_smul_right, fischer_Hpoly_orth l _ _ (by omega) (by omega)]
      by_cases hji : j = i
      · subst hji; simp
      · have hne : ((i : ℤ) - l) ≠ ((j : ℤ) - l) := by
          intro h; apply hji; ext; omega
        simp [hji, hne]
    simp_rw [hterm] at hf
    rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)] at hf
    have hL : (LambdaL l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (LambdaL_pos l).ne'
    exact (mul_eq_zero.mp hf).resolve_right hL
  have hle : LinearMap.range F ≤ V l := by
    rintro _ ⟨g, rfl⟩
    rw [mem_V_iff]
    have hval : (F g).1 = ∑ j : Fin (2 * l + 1), g j • Hpoly l ((j : ℤ) - l) := by
      simp only [F, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum,
        SetLike.val_smul, hemb_val]
    rw [hval, lap3_sum_p3]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_eq_C_mul, lap3_C_mul_p3, lap3_Hpoly l _ (by omega), mul_zero]
  have hrange_fin : Module.finrank ℂ (LinearMap.range F) = 2 * l + 1 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have hV_fin : Module.finrank ℂ (V l) = 2 * l + 1 :=
    le_antisymm (finrank_V_le l) (hrange_fin ▸ Submodule.finrank_mono hle)
  have heq : LinearMap.range F = V l :=
    Submodule.eq_of_le_of_finrank_eq hle (hrange_fin.trans hV_fin.symm)
  let pE : E l := ⟨p, (mem_homogeneousSubmodule l p).mpr hp⟩
  have hp_mem : pE ∈ LinearMap.range F := by rw [heq]; exact hlap
  obtain ⟨g, hg⟩ := hp_mem
  refine ⟨g, ?_⟩
  have h2 := congrArg Subtype.val hg.symm
  simpa only [pE, F, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum,
    SetLike.val_smul, hemb_val] using h2

lemma projV_eq_self_of_V (l : ℕ) (p : P3) (hp : p.IsHomogeneous l) (hlap : lap3 p = 0) :
    projV l p = p := by
  obtain ⟨g, rfl⟩ := exists_Hpoly_coords l p hp hlap
  unfold projV
  have hbij : ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
      C (fischer (Hpoly l m) (∑ j : Fin (2 * l + 1), g j • Hpoly l ((j : ℤ) - l))) * Hpoly l m =
      ∑ i : Fin (2 * l + 1),
        C (fischer (Hpoly l ((i : ℤ) - l))
          (∑ j : Fin (2 * l + 1), g j • Hpoly l ((j : ℤ) - l))) * Hpoly l ((i : ℤ) - l) := by
    symm
    refine Finset.sum_nbij (fun i : Fin (2 * l + 1) => ((i : ℤ) - l)) ?_ ?_ ?_ ?_
    · intro i _; simp only [Finset.mem_Icc]; omega
    · intro i₁ _ i₂ _ h; ext; dsimp only at h; omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm
      refine ⟨⟨(m + l).toNat, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      dsimp only; omega
    · intro _ _; rfl
  rw [hbij]
  have hsum_eq : ∑ i : Fin (2 * l + 1),
      C (fischer (Hpoly l ((i : ℤ) - l))
        (∑ j : Fin (2 * l + 1), g j • Hpoly l ((j : ℤ) - l))) * Hpoly l ((i : ℤ) - l) =
      C (LambdaL l : ℂ) * ∑ i : Fin (2 * l + 1), g i • Hpoly l ((i : ℤ) - l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fischer_sum_right]
    have hterm : ∀ j : Fin (2 * l + 1),
        fischer (Hpoly l ((i : ℤ) - l)) (g j • Hpoly l ((j : ℤ) - l)) =
        if j = i then g i * (LambdaL l : ℂ) else 0 := by
      intro j
      rw [fischer_smul_right, fischer_Hpoly_orth l _ _ (by omega) (by omega)]
      by_cases hji : j = i
      · subst hji; simp
      · have hne : ((i : ℤ) - l) ≠ ((j : ℤ) - l) := by intro h; apply hji; ext; omega
        simp [hji, hne]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i), map_mul, smul_eq_C_mul]
    ring
  rw [hsum_eq, ← mul_assoc, ← C_mul]
  have hL : (LambdaL l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (LambdaL_pos l).ne'
  rw [one_div_mul_cancel hL, map_one, one_mul]

lemma projV_isHomogeneous (l : ℕ) (q : P3) : (projV l q).IsHomogeneous l := by
  unfold projV
  refine (IsHomogeneous.sum _ _ l fun m hm => ?_).C_mul _
  exact (isHomogeneous_Hpoly l m (by have := Finset.mem_Icc.mp hm; omega)).C_mul _

lemma lap3_projV (l : ℕ) (q : P3) : lap3 (projV l q) = 0 := by
  unfold projV
  rw [lap3_C_mul_p3, lap3_sum_p3]
  have h0 : ∑ m ∈ Finset.Icc (-(l : ℤ)) l, lap3 (C (fischer (Hpoly l m) q) * Hpoly l m) = 0 :=
    Finset.sum_eq_zero fun m hm => by
      rw [lap3_C_mul_p3, lap3_Hpoly l m (by have := Finset.mem_Icc.mp hm; omega), mul_zero]
  rw [h0, mul_zero]

lemma projV_rotPoly (l : ℕ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA1 : A.transpose * A = 1) (hA2 : A * A.transpose = 1)
    (q : P3) (hq : q.IsHomogeneous l) :
    projV l (rotPoly A q) = rotPoly A (projV l q) := by
  set p := projV l q
  set w := q - p
  have hpH : p.IsHomogeneous l := projV_isHomogeneous l q
  have hpL : lap3 p = 0 := lap3_projV l q
  have hwH : w.IsHomogeneous l := by
    rw [show w = q + C (-1 : ℂ) * p by simp [w, sub_eq_add_neg]]
    exact hq.add (hpH.C_mul _)
  have hw_orth : ∀ h : P3, h.IsHomogeneous l → lap3 h = 0 → fischer h w = 0 := by
    intro h hh hlap
    have hh_eq := projV_eq_self_of_V l h hh hlap
    have hm0 : ∀ m ∈ Finset.Icc (-(l : ℤ)) l, fischer (Hpoly l m) w = 0 := by
      intro m hm
      rw [show w = q - p from rfl, fischer_sub_right]
      have hfp : fischer (Hpoly l m) p = fischer (Hpoly l m) q := by
        unfold p projV
        rw [fischer_C_mul_right, fischer_sum_right]
        have hterm : ∀ m' ∈ Finset.Icc (-(l : ℤ)) l,
            fischer (Hpoly l m) (C (fischer (Hpoly l m') q) * Hpoly l m') =
            if m' = m then fischer (Hpoly l m) q * (LambdaL l : ℂ) else 0 := by
          intro m' hm'
          rw [fischer_C_mul_right,
            fischer_Hpoly_orth l m m' (by have := Finset.mem_Icc.mp hm; omega)
              (by have := Finset.mem_Icc.mp hm'; omega)]
          by_cases h : m' = m
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ m, if_pos hm]
        have hL : (LambdaL l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (LambdaL_pos l).ne'
        field_simp
      rw [hfp, sub_self]
    rw [← hh_eq]
    unfold projV
    rw [fischer_C_mul_left, fischer_sum_left]
    have h0 : ∑ m ∈ Finset.Icc (-(l : ℤ)) l, fischer (C (fischer (Hpoly l m) h) * Hpoly l m) w = 0 :=
      Finset.sum_eq_zero fun m hm => by rw [fischer_C_mul_left, hm0 m hm, mul_zero]
    rw [h0, mul_zero]
  have hq_eq : q = p + w := by dsimp [w]; ring
  rw [hq_eq, map_add]
  have hproj_add : ∀ a b : P3, projV l (a + b) = projV l a + projV l b := fun a b => by
    unfold projV; simp only [fischer_add_right, map_add, add_mul, Finset.sum_add_distrib, mul_add]
  rw [hproj_add]
  have h1 : projV l (rotPoly A p) = rotPoly A p :=
    projV_eq_self_of_V l (rotPoly A p) (isHomogeneous_rotPoly A hpH)
      (lap3_rotPoly_eq_zero A hA1 hA2 hpH hpL)
  have h2 : projV l (rotPoly A w) = 0 := by
    unfold projV
    have h0 : ∑ m ∈ Finset.Icc (-(l : ℤ)) l, C (fischer (Hpoly l m) (rotPoly A w)) * Hpoly l m = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm_le : m.natAbs ≤ l := by have := Finset.mem_Icc.mp hm; omega
      have hH_hom := isHomogeneous_Hpoly l m hm_le
      have hH_lap := lap3_Hpoly l m hm_le
      have hf : fischer (Hpoly l m) (rotPoly A w) = 0 := by
        rw [← fischer_rotPoly A.transpose (by simpa [Matrix.transpose_transpose] using hA1)
          hH_hom (isHomogeneous_rotPoly A hwH),
          rotPoly_comp, hA2, rotPoly_one]
        exact hw_orth _ (isHomogeneous_rotPoly A.transpose hH_hom)
          (lap3_rotPoly_eq_zero A.transpose (by simpa using hA2) (by simpa using hA1) hH_hom hH_lap)
      rw [hf, map_zero, zero_mul]
    rw [h0, mul_zero]
  rw [h1, h2, add_zero]

lemma kernel_rot_inv (l : ℕ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA1 : A.transpose * A = 1) (hA2 : A * A.transpose = 1) (u v : Fin 3 → ℂ) :
    ∑ m ∈ Finset.Icc (-(l : ℤ)) l, conj (MvPolynomial.eval v (Hpoly l m)) * MvPolynomial.eval u (Hpoly l m) =
    ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
      conj (MvPolynomial.eval (fun j => ∑ i : Fin 3, (A i j : ℂ) * v i) (Hpoly l m)) *
      MvPolynomial.eval (fun j => ∑ i : Fin 3, (A i j : ℂ) * u i) (Hpoly l m) := by
  have heq := projV_rotPoly l A hA1 hA2 (Lu l v) (isHomogeneous_Lu l v)
  rw [rotPoly_Lu] at heq
  set u' : Fin 3 → ℂ := fun j => ∑ i : Fin 3, (A i j : ℂ) * u i
  set v' : Fin 3 → ℂ := fun j => ∑ i : Fin 3, (A i j : ℂ) * v i
  have hev := congrArg (MvPolynomial.eval u') heq
  rw [eval_rotPoly] at hev
  have hAu' : (fun i => ∑ j : Fin 3, (A i j : ℂ) * u' j) = u := by
    ext i
    dsimp [u']
    have hdot : ∀ k : Fin 3,
        (A i 0 : ℂ) * A k 0 + A i 1 * A k 1 + A i 2 * A k 2 = if i = k then 1 else 0 := by
      intro k
      have h : A i 0 * A k 0 + A i 1 * A k 1 + A i 2 * A k 2 = if i = k then 1 else 0 := by
        have h' := congrFun (congrFun hA2 i) k
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three] using h'
      have hc := congrArg ((↑) : ℝ → ℂ) h
      simpa [apply_ite] using hc
    simp only [Fin.sum_univ_three]
    have h0 := hdot 0; have h1 := hdot 1; have h2 := hdot 2
    fin_cases i <;> simp at h0 h1 h2 ⊢ <;>
      linear_combination u 0 * h0 + u 1 * h1 + u 2 * h2
  rw [hAu'] at hev
  have hproj_eval : ∀ x w : Fin 3 → ℂ,
      MvPolynomial.eval x (projV l (Lu l w)) =
      ((l.factorial : ℂ) / (LambdaL l : ℂ)) *
        ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
          conj (MvPolynomial.eval w (Hpoly l m)) * MvPolynomial.eval x (Hpoly l m) := by
    intro x w
    unfold projV
    simp only [map_mul, eval_C, map_sum]
    have hterm : ∀ m ∈ Finset.Icc (-(l : ℤ)) l,
        fischer (Hpoly l m) (Lu l w) * MvPolynomial.eval x (Hpoly l m) =
        (l.factorial : ℂ) * (conj (MvPolynomial.eval w (Hpoly l m)) * MvPolynomial.eval x (Hpoly l m)) := by
      intro m hm
      rw [← fischer_conj_symm,
        fischer_Lu l w (Hpoly l m) (isHomogeneous_Hpoly l m (by have := Finset.mem_Icc.mp hm; omega)),
        map_mul, Complex.conj_natCast]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    ring
  rw [hproj_eval u' v', hproj_eval u v] at hev
  have hne : (l.factorial : ℂ) / (LambdaL l : ℂ) ≠ 0 := by
    apply div_ne_zero
    · exact_mod_cast Nat.factorial_ne_zero l
    · exact Complex.ofReal_ne_zero.mpr (LambdaL_pos l).ne'
  exact (mul_left_cancel₀ hne hev).symm

-- Explicit 3x3 orthogonal matrix sending e_2 to uSphere y
noncomputable def rotMat (θ φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ * Real.cos φ, -Real.sin φ, Real.sin θ * Real.cos φ;
     Real.cos θ * Real.sin φ,  Real.cos φ, Real.sin θ * Real.sin φ;
     -Real.sin θ,              0,          Real.cos θ]

lemma rotMat_orth_left (θ φ : ℝ) : (rotMat θ φ).transpose * rotMat θ φ = 1 := by
  have hs1 := Real.sin_sq_add_cos_sq θ
  have hs2 := Real.sin_sq_add_cos_sq φ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  · linear_combination Real.cos θ ^ 2 * hs2 + hs1
  · ring
  · linear_combination Real.cos θ * Real.sin θ * hs2
  · ring
  · linear_combination hs2
  · ring
  · linear_combination Real.cos θ * Real.sin θ * hs2
  · ring
  · linear_combination Real.sin θ ^ 2 * hs2 + hs1

lemma rotMat_orth_right (θ φ : ℝ) : rotMat θ φ * (rotMat θ φ).transpose = 1 := by
  have hs1 := Real.sin_sq_add_cos_sq θ
  have hs2 := Real.sin_sq_add_cos_sq φ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  · linear_combination Real.cos φ ^ 2 * hs1 + hs2
  · linear_combination Real.cos φ * Real.sin φ * hs1
  · ring
  · linear_combination Real.cos φ * Real.sin φ * hs1
  · linear_combination Real.sin φ ^ 2 * hs1 + hs2
  · ring
  · ring
  · ring
  · linear_combination hs1

theorem addition_theorem (l : ℕ) (p y : ℝ × ℝ) :
    ∑ m ∈ Finset.Icc (-(l : ℤ)) l, conj (OMA.S_mo_360147.Y l m y) * OMA.S_mo_360147.Y l m p =
      (((2 * (l : ℝ) + 1) / (4 * Real.pi) *
        (legendre l).eval (Real.cos p.1 * Real.cos y.1 +
          Real.sin p.1 * Real.sin y.1 * Real.cos (p.2 - y.2)) : ℝ) : ℂ) := by
  have hlhs : ∑ m ∈ Finset.Icc (-(l : ℤ)) l, conj (OMA.S_mo_360147.Y l m y) * OMA.S_mo_360147.Y l m p =
      ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
        conj (MvPolynomial.eval (uSphere y) (Hpoly l m)) *
        MvPolynomial.eval (uSphere p) (Hpoly l m) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_le : m.natAbs ≤ l := by have := Finset.mem_Icc.mp hm; omega
    rw [eval_uSphere_Hpoly l m hm_le y, eval_uSphere_Hpoly l m hm_le p]
  rw [hlhs, kernel_rot_inv l (rotMat y.1 y.2) (rotMat_orth_left y.1 y.2)
    (rotMat_orth_right y.1 y.2) (uSphere p) (uSphere y)]
  set v' : Fin 3 → ℂ := fun j => ∑ i : Fin 3, (rotMat y.1 y.2 i j : ℂ) * uSphere y i
  set u' : Fin 3 → ℂ := fun j => ∑ i : Fin 3, (rotMat y.1 y.2 i j : ℂ) * uSphere p i
  have hv' : v' = ![(0 : ℂ), (0 : ℂ), (1 : ℂ)] := by
    have hs1 : Complex.sin (y.1 : ℂ) ^ 2 + Complex.cos (y.1 : ℂ) ^ 2 = 1 :=
      Complex.sin_sq_add_cos_sq (y.1 : ℂ)
    have hs2 : Complex.sin (y.2 : ℂ) ^ 2 + Complex.cos (y.2 : ℂ) ^ 2 = 1 :=
      Complex.sin_sq_add_cos_sq (y.2 : ℂ)
    ext j
    fin_cases j <;>
      simp [v', rotMat, uSphere, Fin.sum_univ_three]
    · linear_combination Complex.cos (y.1 : ℂ) * Complex.sin (y.1 : ℂ) * hs2
    · ring
    · linear_combination Complex.sin (y.1 : ℂ) ^ 2 * hs2 + hs1
  have hu'_norm : u' 0 ^ 2 + u' 1 ^ 2 + u' 2 ^ 2 = 1 := by
    have hR := congrArg (MvPolynomial.eval (uSphere p))
      (rotPoly_R3 (rotMat y.1 y.2).transpose
        (by simpa [Matrix.transpose_transpose] using rotMat_orth_right y.1 y.2))
    rw [eval_rotPoly] at hR
    have heq : (fun i => ∑ j : Fin 3, ((rotMat y.1 y.2).transpose i j : ℂ) * uSphere p j) = u' := by
      ext i; simp [u', Matrix.transpose_apply]
    rw [heq] at hR
    have h1 : uSphere p 0 ^ 2 + uSphere p 1 ^ 2 + uSphere p 2 ^ 2 = 1 := uSphere_norm_sq p
    simpa only [R3, X0, X1, X2, map_add, map_pow, eval_X, h1] using hR
  have hu'2 : u' 2 = ((Real.cos p.1 * Real.cos y.1 +
      Real.sin p.1 * Real.sin y.1 * Real.cos (p.2 - y.2) : ℝ) : ℂ) := by
    simp only [u', rotMat, uSphere, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.of_apply, Complex.ofReal_mul,
      Complex.ofReal_add]
    rw [Real.cos_sub]
    simp only [Complex.ofReal_add, Complex.ofReal_mul]
    ring
  have hterm : ∀ m ∈ Finset.Icc (-(l : ℤ)) l,
      conj (MvPolynomial.eval v' (Hpoly l m)) * MvPolynomial.eval u' (Hpoly l m) =
      if m = 0 then
        (((2 * (l : ℝ) + 1) / (4 * Real.pi) *
          (legendre l).eval (Real.cos p.1 * Real.cos y.1 +
            Real.sin p.1 * Real.sin y.1 * Real.cos (p.2 - y.2)) : ℝ) : ℂ)
      else 0 := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      rw [if_pos rfl]
      unfold Hpoly Htilde Umode cHarm
      simp only [le_refl, ↓reduceIte, Int.natAbs_zero, pow_zero, one_mul, Nat.sub_zero,
        add_zero, map_mul, eval_C]
      have hdiv : ((l.factorial : ℝ) / (l.factorial : ℝ)) = 1 :=
        div_self (by positivity)
      rw [hdiv, mul_one, eval_Qpoly_unit l 0 (Nat.zero_le l) v' (by simp [hv']) 1 (by simp [hv']),
        eval_Qpoly_unit l 0 (Nat.zero_le l) u' hu'_norm _ hu'2]
      have h1 : (legendreDeriv l 0).eval 1 = 1 := legendre_eval_one l
      rw [h1, Complex.ofReal_one, map_one, mul_one, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), ← Complex.ofReal_mul]
      rfl
    · rw [if_neg hm0]
      have hpos : 1 ≤ m.natAbs := by omega
      have hUv : MvPolynomial.eval v' (Umode m) = 0 := by
        unfold Umode
        split_ifs
        · rw [map_pow, show MvPolynomial.eval v' Uplus = 0 by simp [Uplus, X0, X1, hv'],
            zero_pow (by omega)]
        · rw [map_pow, show MvPolynomial.eval v' Uminus = 0 by simp [Uminus, X0, X1, hv'],
            zero_pow (by omega)]
      unfold Hpoly Htilde
      simp [map_mul, hUv]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ (0 : ℤ),
    if_pos (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]

lemma legendre_abs_le_one (l : ℕ) (x : ℝ) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    |(legendre l).eval x| ≤ 1 := by
  let p : ℝ × ℝ := (0, 0)
  let y : ℝ × ℝ := (Real.arccos x, 0)
  have hdot : Real.cos p.1 * Real.cos y.1 + Real.sin p.1 * Real.sin y.1 * Real.cos (p.2 - y.2) = x := by
    simp [p, y, Real.cos_arccos hx1 hx2]
  have hadd_py := addition_theorem l p y
  rw [hdot] at hadd_py
  have hadd_pp := addition_theorem l p p
  have hadd_yy := addition_theorem l y y
  have hpp1 : Real.cos p.1 * Real.cos p.1 + Real.sin p.1 * Real.sin p.1 * Real.cos (p.2 - p.2) = 1 := by
    simp [p]
  have hyy1 : Real.cos y.1 * Real.cos y.1 + Real.sin y.1 * Real.sin y.1 * Real.cos (y.2 - y.2) = 1 := by
    simp only [sub_self, Real.cos_zero, mul_one]
    nlinarith [Real.sin_sq_add_cos_sq y.1]
  rw [hpp1, legendre_eval_one, mul_one] at hadd_pp
  rw [hyy1, legendre_eval_one, mul_one] at hadd_yy
  have hnorm_sum : ∀ q : ℝ × ℝ,
      (∑ m ∈ Finset.Icc (-(l : ℤ)) l, conj (OMA.S_mo_360147.Y l m q) * OMA.S_mo_360147.Y l m q) =
      (((∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖OMA.S_mo_360147.Y l m q‖ ^ 2) : ℝ) : ℂ) := by
    intro q
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsum_p : (∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖OMA.S_mo_360147.Y l m p‖ ^ 2) =
      (2 * (l : ℝ) + 1) / (4 * Real.pi) := by
    rw [hnorm_sum p] at hadd_pp
    exact Complex.ofReal_injective hadd_pp
  have hsum_y : (∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖OMA.S_mo_360147.Y l m y‖ ^ 2) =
      (2 * (l : ℝ) + 1) / (4 * Real.pi) := by
    rw [hnorm_sum y] at hadd_yy
    exact Complex.ofReal_injective hadd_yy
  have hcs : ‖∑ m ∈ Finset.Icc (-(l : ℤ)) l, conj (OMA.S_mo_360147.Y l m y) * OMA.S_mo_360147.Y l m p‖ ≤
      (2 * (l : ℝ) + 1) / (4 * Real.pi) := by
    have htri : ‖∑ m ∈ Finset.Icc (-(l : ℤ)) l, conj (OMA.S_mo_360147.Y l m y) * OMA.S_mo_360147.Y l m p‖ ≤
        ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖OMA.S_mo_360147.Y l m y‖ * ‖OMA.S_mo_360147.Y l m p‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [norm_mul, RCLike.norm_conj]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (-(l : ℤ)) l)
      (fun m => ‖OMA.S_mo_360147.Y l m y‖) (fun m => ‖OMA.S_mo_360147.Y l m p‖)
    rw [hsum_y, hsum_p, ← sq] at hsq
    have hnn : 0 ≤ (2 * (l : ℝ) + 1) / (4 * Real.pi) := by positivity
    have hle : ∑ m ∈ Finset.Icc (-(l : ℤ)) l, ‖OMA.S_mo_360147.Y l m y‖ * ‖OMA.S_mo_360147.Y l m p‖ ≤
        (2 * (l : ℝ) + 1) / (4 * Real.pi) := by
      nlinarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.Icc (-(l : ℤ)) l) =>
        mul_nonneg (norm_nonneg (OMA.S_mo_360147.Y l m y)) (norm_nonneg (OMA.S_mo_360147.Y l m p))]
    exact htri.trans hle
  rw [hadd_py, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < (2 * (l : ℝ) + 1) / (4 * Real.pi))] at hcs
  have hpos : 0 < (2 * (l : ℝ) + 1) / (4 * Real.pi) := by positivity
  nlinarith

end AdditionThm

-- ============================================================
-- MODULE 3: Geometry, Smooth Bump Weights & Final Proof of H3
-- ============================================================

section KernelLocalization

open OMA.S_mo_360147 OMA.R_mo_360147_R1
open scoped ComplexConjugate

-- Geometric distance bound: d(p, y)^2 ≤ 1000 * (1 - x)
noncomputable def sphereDot (p y : ℝ × ℝ) : ℝ :=
  Real.cos p.1 * Real.cos y.1 + Real.sin p.1 * Real.sin y.1 * Real.cos (p.2 - y.2)

noncomputable def sphereDist (p y : ℝ × ℝ) : ℝ :=
  |y.1 - p.1| + Real.sin p.1 * min |y.2 - p.2| (2 * Real.pi - |y.2 - p.2|)

lemma one_sub_sphereDot (p y : ℝ × ℝ) :
    1 - sphereDot p y =
      2 * Real.sin ((y.1 - p.1) / 2) ^ 2 +
      2 * Real.sin p.1 * Real.sin y.1 * Real.sin ((y.2 - p.2) / 2) ^ 2 := by
  have h1 : Real.cos (y.1 - p.1) = 1 - 2 * Real.sin ((y.1 - p.1) / 2) ^ 2 := by
    have := Real.cos_two_mul ((y.1 - p.1) / 2)
    rw [show 2 * ((y.1 - p.1) / 2) = y.1 - p.1 by ring] at this
    linarith [Real.sin_sq_add_cos_sq ((y.1 - p.1) / 2)]
  have h2 : Real.cos (p.2 - y.2) = 1 - 2 * Real.sin ((y.2 - p.2) / 2) ^ 2 := by
    have hsym : Real.cos (p.2 - y.2) = Real.cos (y.2 - p.2) := by
      rw [← Real.cos_neg (p.2 - y.2)]; ring_nf
    have := Real.cos_two_mul ((y.2 - p.2) / 2)
    rw [show 2 * ((y.2 - p.2) / 2) = y.2 - p.2 by ring] at this
    linarith [Real.sin_sq_add_cos_sq ((y.2 - p.2) / 2)]
  have h3 : Real.cos (y.1 - p.1) = Real.cos p.1 * Real.cos y.1 + Real.sin p.1 * Real.sin y.1 := by
    rw [Real.cos_sub]; ring
  unfold sphereDot
  linear_combination -h1 + h3 - Real.sin p.1 * Real.sin y.1 * h2

lemma sphere_dot_bounds {p y : ℝ × ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))
    (hy : y ∈ Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) :
    -1 ≤ sphereDot p y ∧ sphereDot p y ≤ 1 ∧
    0 ≤ sphereDist p y ∧ sphereDist p y ≤ 2 * Real.pi ∧
    sphereDist p y ^ 2 ≤ 1000 * (1 - sphereDot p y) := by
  have hp1 : 0 < p.1 ∧ p.1 < Real.pi := hp.1
  have hp2 : 0 < p.2 ∧ p.2 < 2 * Real.pi := hp.2
  have hy1 : 0 < y.1 ∧ y.1 < Real.pi := hy.1
  have hy2 : 0 < y.2 ∧ y.2 < 2 * Real.pi := hy.2
  have hsp : 0 ≤ Real.sin p.1 := Real.sin_nonneg_of_mem_Icc ⟨hp1.1.le, hp1.2.le⟩
  have hsy : 0 ≤ Real.sin y.1 := Real.sin_nonneg_of_mem_Icc ⟨hy1.1.le, hy1.2.le⟩
  have h1mx := one_sub_sphereDot p y
  have hx_ge : -1 ≤ sphereDot p y := by
    have h1 : Real.cos (p.1 + y.1) = Real.cos p.1 * Real.cos y.1 - Real.sin p.1 * Real.sin y.1 :=
      Real.cos_add p.1 y.1
    have h2 : -1 ≤ Real.cos (p.1 + y.1) := Real.neg_one_le_cos _
    have h3 : -(Real.sin p.1 * Real.sin y.1) ≤ Real.sin p.1 * Real.sin y.1 * Real.cos (p.2 - y.2) := by
      have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (p.2 - y.2)) (mul_nonneg hsp hsy)
      linarith
    unfold sphereDot
    linarith
  have h1mx_nn : 0 ≤ 1 - sphereDot p y := by
    rw [h1mx]
    have hprod : 0 ≤ Real.sin p.1 * Real.sin y.1 := mul_nonneg hsp hsy
    have hterm1 : 0 ≤ 2 * Real.sin ((y.1 - p.1) / 2) ^ 2 := by positivity
    have hterm2 : 0 ≤ 2 * Real.sin p.1 * Real.sin y.1 * Real.sin ((y.2 - p.2) / 2) ^ 2 := by
      rw [mul_assoc (2 : ℝ)]
      exact mul_nonneg (mul_nonneg (by norm_num) hprod) (sq_nonneg _)
    linarith
  have hx_le : sphereDot p y ≤ 1 := by linarith
  set Δθ := |y.1 - p.1|
  set Δφ := min |y.2 - p.2| (2 * Real.pi - |y.2 - p.2|)
  have hΔθ_nn : 0 ≤ Δθ := abs_nonneg _
  have hΔθ_le : Δθ ≤ Real.pi := by dsimp [Δθ]; rw [abs_le]; constructor <;> linarith
  have hΔφ_nn : 0 ≤ Δφ := by
    dsimp [Δφ]
    refine le_min (abs_nonneg _) ?_
    have : |y.2 - p.2| ≤ 2 * Real.pi := by rw [abs_le]; constructor <;> linarith
    linarith
  have hΔφ_le : Δφ ≤ Real.pi := by
    dsimp [Δφ]
    by_cases h : |y.2 - p.2| ≤ Real.pi
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hd_eq : sphereDist p y = Δθ + Real.sin p.1 * Δφ := rfl
  have hd_nn : 0 ≤ sphereDist p y := by rw [hd_eq]; exact add_nonneg hΔθ_nn (mul_nonneg hsp hΔφ_nn)
  have hd_le : sphereDist p y ≤ 2 * Real.pi := by
    have : Real.sin p.1 * Δφ ≤ 1 * Real.pi := mul_le_mul (Real.sin_le_one p.1) hΔφ_le hΔφ_nn (by norm_num)
    rw [hd_eq]; linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
  have hpi2 : Real.pi ^ 2 ≤ 16 := by
    calc Real.pi ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ hpi_pos.le hpi_lt4.le 2
      _ = 16 := by norm_num
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi_pos
  have hsin_sq_abs : ∀ t : ℝ, Real.sin (|t| / 2) ^ 2 = Real.sin (t / 2) ^ 2 := fun t => by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, neg_div, Real.sin_neg, neg_sq]
  have hθ_bd : Δθ ^ 2 ≤ 8 * (1 - sphereDot p y) := by
    have hlin : Δθ / Real.pi ≤ Real.sin (Δθ / 2) := by
      have h := Real.mul_le_sin (by linarith) (by linarith : Δθ / 2 ≤ Real.pi / 2)
      have : (2 / Real.pi) * (Δθ / 2) = Δθ / Real.pi := by ring
      linarith
    have hsq : (Δθ / Real.pi) ^ 2 ≤ Real.sin ((y.1 - p.1) / 2) ^ 2 := by
      rw [← hsin_sq_abs (y.1 - p.1)]
      exact pow_le_pow_left₀ (div_nonneg hΔθ_nn hpi_pos.le) hlin 2
    have hterm : 2 * Real.sin ((y.1 - p.1) / 2) ^ 2 ≤ 1 - sphereDot p y := by
      rw [h1mx]
      have hprod : 0 ≤ Real.sin p.1 * Real.sin y.1 := mul_nonneg hsp hsy
      have : 0 ≤ 2 * Real.sin p.1 * Real.sin y.1 * Real.sin ((y.2 - p.2) / 2) ^ 2 := by
        rw [mul_assoc (2 : ℝ)]; exact mul_nonneg (mul_nonneg (by norm_num) hprod) (sq_nonneg _)
      linarith
    have hdiv : Δθ ^ 2 / Real.pi ^ 2 ≤ (1 - sphereDot p y) / 2 := by rw [← div_pow]; linarith
    have hmul : Δθ ^ 2 ≤ (1 - sphereDot p y) / 2 * Real.pi ^ 2 := (div_le_iff₀ hpi2_pos).mp hdiv
    have h4 : (1 - sphereDot p y) / 2 * Real.pi ^ 2 ≤ (1 - sphereDot p y) / 2 * 16 :=
      mul_le_mul_of_nonneg_left hpi2 (by linarith)
    linarith
  have hφ_bd : Real.sin p.1 * Real.sin y.1 * Δφ ^ 2 ≤ 8 * (1 - sphereDot p y) := by
    have hsinφ : Real.sin (Δφ / 2) ^ 2 = Real.sin ((y.2 - p.2) / 2) ^ 2 := by
      rw [← hsin_sq_abs (y.2 - p.2)]
      dsimp [Δφ]
      by_cases h : |y.2 - p.2| ≤ 2 * Real.pi - |y.2 - p.2|
      · rw [min_eq_left h]
      · rw [min_eq_right (le_of_not_ge h),
          show (2 * Real.pi - |y.2 - p.2|) / 2 = Real.pi - |y.2 - p.2| / 2 by ring, Real.sin_pi_sub]
    have hlin : Δφ / Real.pi ≤ Real.sin (Δφ / 2) := by
      have h := Real.mul_le_sin (by linarith) (by linarith : Δφ / 2 ≤ Real.pi / 2)
      have : (2 / Real.pi) * (Δφ / 2) = Δφ / Real.pi := by ring
      linarith
    have hsq : (Δφ / Real.pi) ^ 2 ≤ Real.sin ((y.2 - p.2) / 2) ^ 2 := by
      rw [← hsinφ]; exact pow_le_pow_left₀ (div_nonneg hΔφ_nn hpi_pos.le) hlin 2
    have hterm : 2 * (Real.sin p.1 * Real.sin y.1) * Real.sin ((y.2 - p.2) / 2) ^ 2 ≤ 1 - sphereDot p y := by
      rw [h1mx]
      have : 0 ≤ 2 * Real.sin ((y.1 - p.1) / 2) ^ 2 := by positivity
      linarith
    have h2 : 2 * (Real.sin p.1 * Real.sin y.1) * (Δφ / Real.pi) ^ 2 ≤ 1 - sphereDot p y := by
      have hle := mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hsp hsy))
      linarith
    have hdiv : (Real.sin p.1 * Real.sin y.1 * Δφ ^ 2) / Real.pi ^ 2 ≤ (1 - sphereDot p y) / 2 := by
      rw [div_pow] at h2
      have : 2 * (Real.sin p.1 * Real.sin y.1) * (Δφ ^ 2 / Real.pi ^ 2) =
          2 * ((Real.sin p.1 * Real.sin y.1 * Δφ ^ 2) / Real.pi ^ 2) := by ring
      linarith
    have hmul : Real.sin p.1 * Real.sin y.1 * Δφ ^ 2 ≤ (1 - sphereDot p y) / 2 * Real.pi ^ 2 :=
      (div_le_iff₀ hpi2_pos).mp hdiv
    have h4 : (1 - sphereDot p y) / 2 * Real.pi ^ 2 ≤ (1 - sphereDot p y) / 2 * 16 :=
      mul_le_mul_of_nonneg_left hpi2 (by linarith)
    linarith
  have hd_sq : sphereDist p y ^ 2 ≤ 1000 * (1 - sphereDot p y) := by
    by_cases hsy_ge : Real.sin p.1 / 2 ≤ Real.sin y.1
    · have hφ2 : (Real.sin p.1 * Δφ) ^ 2 ≤ 16 * (1 - sphereDot p y) := by
        have hstep : (Real.sin p.1 * Δφ) ^ 2 ≤ 2 * (Real.sin p.1 * Real.sin y.1 * Δφ ^ 2) := by
          calc (Real.sin p.1 * Δφ) ^ 2 = Real.sin p.1 * (Real.sin p.1 * Δφ ^ 2) := by ring
            _ ≤ (2 * Real.sin y.1) * (Real.sin p.1 * Δφ ^ 2) :=
              mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hsp (sq_nonneg _))
            _ = 2 * (Real.sin p.1 * Real.sin y.1 * Δφ ^ 2) := by ring
        linarith
      have hsq_id : sphereDist p y ^ 2 + (Δθ - Real.sin p.1 * Δφ) ^ 2 =
          2 * Δθ ^ 2 + 2 * (Real.sin p.1 * Δφ) ^ 2 := by rw [hd_eq]; ring
      have hnn_sq : 0 ≤ (Δθ - Real.sin p.1 * Δφ) ^ 2 := sq_nonneg _
      linarith
    · have hlip : |Real.sin p.1 - Real.sin y.1| ≤ |p.1 - y.1| := Real.abs_sin_sub_sin_le p.1 y.1
      have hsym : |p.1 - y.1| = Δθ := by dsimp [Δθ]; rw [abs_sub_comm]
      have hsp_le : Real.sin p.1 ≤ 2 * Δθ := by
        have h1 : Real.sin p.1 - Real.sin y.1 ≤ Δθ := (le_abs_self _).trans (hlip.trans_eq hsym)
        linarith
      have hprod : Real.sin p.1 * Δφ ≤ 8 * Δθ := by
        have h1 : Real.sin p.1 * Δφ ≤ (2 * Δθ) * 4 :=
          mul_le_mul hsp_le (by linarith) hΔφ_nn (by linarith)
        linarith
      have hd_le9 : sphereDist p y ≤ 9 * Δθ := by rw [hd_eq]; linarith
      have hd2 : sphereDist p y ^ 2 ≤ 81 * Δθ ^ 2 := by
        calc sphereDist p y ^ 2 ≤ (9 * Δθ) ^ 2 := pow_le_pow_left₀ hd_nn hd_le9 2
          _ = 81 * Δθ ^ 2 := by ring
      linarith
  exact ⟨hx_ge, hx_le, hd_nn, hd_le, hd_sq⟩

-- Smooth degree-3 polynomial bump weight for M ≥ 8
def rawWeight (M n : ℕ) : ℝ :=
  if M ≤ n ∧ n < 2 * M then (((n : ℝ) - M) ^ 3 * (2 * (M : ℝ) - n) ^ 3) else 0

lemma rawWeight_nonneg (M n : ℕ) : 0 ≤ rawWeight M n := by
  unfold rawWeight
  split_ifs with h
  · have h1 : (0 : ℝ) ≤ (n : ℝ) - M := by
      have : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h.1
      linarith
    have h2 : (0 : ℝ) ≤ 2 * (M : ℝ) - n := by
      have : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast h.2.le
      linarith
    positivity
  · rfl

lemma rawWeight_eq_zero_of_le (M n : ℕ) (h : n ≤ M) : rawWeight M n = 0 := by
  unfold rawWeight
  split_ifs with h'
  · have heq : n = M := by omega
    subst heq; simp
  · rfl

lemma rawWeight_eq_zero_of_ge (M n : ℕ) (h : 2 * M ≤ n) : rawWeight M n = 0 := by
  unfold rawWeight
  rw [if_neg (by omega)]

def weightSum (M : ℕ) : ℝ := ∑ n ∈ Finset.Ico M (2 * M), rawWeight M n

lemma weightSum_lower (k : ℕ) (hk : 3 ≤ k) :
    ((2 : ℝ) ^ k) ^ 7 / 8192 ≤ weightSum (2 ^ k) := by
  set M := 2 ^ k
  set q := 2 ^ (k - 2)
  have hM : M = 4 * q := by
    dsimp [M, q]
    conv_lhs => rw [show k = (k - 2) + 2 by omega]
    rw [pow_add]
    ring
  have hsub : Finset.Ico (M + q) (M + 3 * q) ⊆ Finset.Ico M (2 * M) := by
    intro n hn
    simp only [Finset.mem_Ico] at hn ⊢
    omega
  have hge : ∑ n ∈ Finset.Ico (M + q) (M + 3 * q), rawWeight M n ≤ weightSum M :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => rawWeight_nonneg M n
  have hterm : ∀ n ∈ Finset.Ico (M + q) (M + 3 * q),
      ((q : ℝ) ^ 6) ≤ rawWeight M n := by
    intro n hn
    simp only [Finset.mem_Ico] at hn
    unfold rawWeight
    rw [if_pos (by omega)]
    have h1 : (q : ℝ) ≤ (n : ℝ) - M := by
      have : (M + q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
      linarith
    have h2 : (q : ℝ) ≤ 2 * (M : ℝ) - n := by
      have : (n : ℝ) ≤ (M + 3 * q : ℝ) := by exact_mod_cast hn.2.le
      have hM_r : (M : ℝ) = 4 * (q : ℝ) := by exact_mod_cast hM
      linarith
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hp1 : (q : ℝ) ^ 3 ≤ ((n : ℝ) - M) ^ 3 := pow_le_pow_left₀ hq_nn h1 3
    have hp2 : (q : ℝ) ^ 3 ≤ (2 * (M : ℝ) - n) ^ 3 := pow_le_pow_left₀ hq_nn h2 3
    calc (q : ℝ) ^ 6 = (q : ℝ) ^ 3 * (q : ℝ) ^ 3 := by ring
      _ ≤ ((n : ℝ) - M) ^ 3 * (2 * (M : ℝ) - n) ^ 3 :=
        mul_le_mul hp1 hp2 (pow_nonneg hq_nn 3) (pow_nonneg (by linarith) 3)
  have hsum_ge : ((Finset.Ico (M + q) (M + 3 * q)).card : ℝ) * (q : ℝ) ^ 6 ≤
      ∑ n ∈ Finset.Ico (M + q) (M + 3 * q), rawWeight M n := by
    calc ((Finset.Ico (M + q) (M + 3 * q)).card : ℝ) * (q : ℝ) ^ 6
        = ∑ _n ∈ Finset.Ico (M + q) (M + 3 * q), (q : ℝ) ^ 6 := by simp
      _ ≤ _ := Finset.sum_le_sum hterm
  have hcard : (Finset.Ico (M + q) (M + 3 * q)).card = 2 * q := by
    rw [Nat.card_Ico]; omega
  rw [hcard] at hsum_ge
  have hq_eq : (q : ℝ) = ((2 : ℝ) ^ k) / 4 := by
    have hMr : (M : ℝ) = 4 * (q : ℝ) := by exact_mod_cast hM
    have hM2 : (M : ℝ) = (2 : ℝ) ^ k := by dsimp [M]; push_cast; rfl
    linarith
  have hval : ((2 * q : ℕ) : ℝ) * (q : ℝ) ^ 6 = ((2 : ℝ) ^ k) ^ 7 / 8192 := by
    push_cast
    rw [hq_eq]
    ring
  linarith

def Aseq (M n : ℕ) : ℝ := ((n : ℝ) + 1) * rawWeight M n
def Bseq (M n : ℕ) : ℝ := Aseq M n - Aseq M (n - 1)
noncomputable def Eseq (M m : ℕ) : ℝ :=
  Bseq M m - ((m : ℝ) / (2 * (m : ℝ) - 1)) * Bseq M (m - 1) -
    (((m : ℝ) + 1) / (2 * (m : ℝ) + 3)) * Bseq M (m + 1)

lemma Aseq_eq_zero_of_le (M n : ℕ) (h : n ≤ M) : Aseq M n = 0 := by
  simp [Aseq, rawWeight_eq_zero_of_le M n h]

lemma Aseq_eq_zero_of_ge (M n : ℕ) (h : 2 * M ≤ n) : Aseq M n = 0 := by
  simp [Aseq, rawWeight_eq_zero_of_ge M n h]

lemma Bseq_eq_zero_of_le (M n : ℕ) (h : n ≤ M) : Bseq M n = 0 := by
  simp [Bseq, Aseq_eq_zero_of_le M n h, Aseq_eq_zero_of_le M (n - 1) (by omega)]

lemma Bseq_eq_zero_of_gt (M n : ℕ) (h : 2 * M < n) : Bseq M n = 0 := by
  simp [Bseq, Aseq_eq_zero_of_ge M n (by omega), Aseq_eq_zero_of_ge M (n - 1) (by omega)]

-- Exact twice-multiplied (1 - x)^2 identity for the raw Legendre kernel
lemma kernel_twice_mul (M : ℕ) (hM : 8 ≤ M) (x : ℝ) :
    (1 - x) ^ 2 *
      (∑ n ∈ Finset.Ico M (2 * M), rawWeight M n *
        ∑ l ∈ Finset.range (n + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x) =
    ∑ m ∈ Finset.Ico (M - 1) (2 * M + 2), Eseq M m * (legendre m).eval x := by
  -- Step 1: First multiplication by (1 - x)
  have hstep1 : (1 - x) *
      (∑ n ∈ Finset.Ico M (2 * M), rawWeight M n *
        ∑ l ∈ Finset.range (n + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x) =
      ∑ n ∈ Finset.Ico M (2 * M + 1), Bseq M n * (legendre n).eval x := by
    rw [Finset.mul_sum]
    have htele : ∀ n ∈ Finset.Ico M (2 * M),
        (1 - x) * (rawWeight M n *
          ∑ l ∈ Finset.range (n + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x) =
        Aseq M n * (legendre n).eval x - Aseq M n * (legendre (n + 1)).eval x := by
      intro n _
      rw [mul_left_comm, legendre_telescope]
      unfold Aseq
      push_cast; ring
    rw [Finset.sum_congr rfl htele, Finset.sum_sub_distrib]
    have hs1 : ∑ n ∈ Finset.Ico M (2 * M), Aseq M n * (legendre n).eval x =
        ∑ n ∈ Finset.Ico M (2 * M + 1), Aseq M n * (legendre n).eval x := by
      rw [Finset.sum_Ico_succ_top (by omega), Aseq_eq_zero_of_ge M (2 * M) le_rfl, zero_mul, add_zero]
    have hs2 : ∑ n ∈ Finset.Ico M (2 * M), Aseq M n * (legendre (n + 1)).eval x =
        ∑ n ∈ Finset.Ico M (2 * M + 1), Aseq M (n - 1) * (legendre n).eval x := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : M < 2 * M + 1),
        Aseq_eq_zero_of_le M (M - 1) (by omega), zero_mul, zero_add]
      refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
      · intro a _ b _ h; dsimp only at h; omega
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_Ico] at hn
        refine ⟨n - 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro n _; simp
    rw [hs1, hs2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold Bseq; ring
  -- Step 2: Second multiplication by (1 - x)
  rw [sq, mul_assoc, hstep1, Finset.mul_sum]
  have hbon : ∀ n ∈ Finset.Ico M (2 * M + 1),
      (1 - x) * (Bseq M n * (legendre n).eval x) =
      Bseq M n * (legendre n).eval x -
      (((n : ℝ) + 1) / (2 * (n : ℝ) + 1)) * Bseq M n * (legendre (n + 1)).eval x -
      ((n : ℝ) / (2 * (n : ℝ) + 1)) * Bseq M n * (legendre (n - 1)).eval x := by
    intro n hn
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
    have hb := legendre_bonnet n hn1 x
    have hnz : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have hxP : x * (legendre n).eval x =
        (((n : ℝ) + 1) / (2 * (n : ℝ) + 1)) * (legendre (n + 1)).eval x +
        ((n : ℝ) / (2 * (n : ℝ) + 1)) * (legendre (n - 1)).eval x := by
      field_simp
      push_cast at hb
      linarith
    linear_combination -Bseq M n * hxP
  rw [Finset.sum_congr rfl hbon, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  -- Align all 3 sums onto Finset.Ico (M - 1) (2 * M + 2)
  have ht1 : ∑ n ∈ Finset.Ico M (2 * M + 1), Bseq M n * (legendre n).eval x =
      ∑ m ∈ Finset.Ico (M - 1) (2 * M + 2), Bseq M m * (legendre m).eval x := by
    refine Finset.sum_subset (fun n hn => Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hn; omega)) ?_
    intro m hm hnot
    simp only [Finset.mem_Ico] at hm hnot
    rcases (show m ≤ M ∨ 2 * M < m by omega) with h | h
    · rw [Bseq_eq_zero_of_le M m h, zero_mul]
    · rw [Bseq_eq_zero_of_gt M m h, zero_mul]
  have ht2 : ∑ n ∈ Finset.Ico M (2 * M + 1),
      (((n : ℝ) + 1) / (2 * (n : ℝ) + 1)) * Bseq M n * (legendre (n + 1)).eval x =
      ∑ m ∈ Finset.Ico (M - 1) (2 * M + 2),
        ((m : ℝ) / (2 * (m : ℝ) - 1)) * Bseq M (m - 1) * (legendre m).eval x := by
    have hshift : ∑ n ∈ Finset.Ico M (2 * M + 1),
        (((n : ℝ) + 1) / (2 * (n : ℝ) + 1)) * Bseq M n * (legendre (n + 1)).eval x =
        ∑ m ∈ Finset.Ico (M + 1) (2 * M + 2),
          ((m : ℝ) / (2 * (m : ℝ) - 1)) * Bseq M (m - 1) * (legendre m).eval x := by
      refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
      · intro a _ b _ h; dsimp only at h; omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Ico] at hm
        refine ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro n _
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        ring_nf
    rw [hshift]
    refine Finset.sum_subset (fun m hm => Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hm; omega)) ?_
    intro m hm hnot
    simp only [Finset.mem_Ico] at hm hnot
    have hle : m - 1 ≤ M := by omega
    rw [Bseq_eq_zero_of_le M (m - 1) hle, mul_zero, zero_mul]
  have ht3 : ∑ n ∈ Finset.Ico M (2 * M + 1),
      ((n : ℝ) / (2 * (n : ℝ) + 1)) * Bseq M n * (legendre (n - 1)).eval x =
      ∑ m ∈ Finset.Ico (M - 1) (2 * M + 2),
        (((m : ℝ) + 1) / (2 * (m : ℝ) + 3)) * Bseq M (m + 1) * (legendre m).eval x := by
    have hshift : ∑ n ∈ Finset.Ico M (2 * M + 1),
        ((n : ℝ) / (2 * (n : ℝ) + 1)) * Bseq M n * (legendre (n - 1)).eval x =
        ∑ m ∈ Finset.Ico (M - 1) (2 * M),
          (((m : ℝ) + 1) / (2 * (m : ℝ) + 3)) * Bseq M (m + 1) * (legendre m).eval x := by
      refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
      · intro a ha b hb h
        simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
        dsimp only at h
        omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Ico] at hm
        refine ⟨m + 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro n hn
        simp only [Finset.mem_Ico] at hn
        have h1 : n - 1 + 1 = n := by omega
        have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h1
        rw [h1, hcast, show 2 * ((n - 1 : ℕ) : ℝ) + 3 = 2 * (n : ℝ) + 1 by linarith]
    rw [hshift]
    refine Finset.sum_subset (fun m hm => Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hm; omega)) ?_
    intro m hm hnot
    simp only [Finset.mem_Ico] at hm hnot
    have hgt : 2 * M < m + 1 := by omega
    rw [Bseq_eq_zero_of_gt M (m + 1) hgt, mul_zero, zero_mul]
  rw [ht1, ht2, ht3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold Eseq; ring

-- Smooth polynomial differences bound via discrete Leibniz rule
private def Ppoly (M t : ℝ) : ℝ := (t + 1) * (t - M) ^ 3 * (2 * M - t) ^ 3

lemma Aseq_eq_Ppoly (M n : ℕ) (h1 : M ≤ n) (h2 : n ≤ 2 * M) :
    Aseq M n = Ppoly (M : ℝ) (n : ℝ) := by
  unfold Aseq rawWeight Ppoly
  by_cases hlt : n < 2 * M
  · rw [if_pos ⟨h1, hlt⟩]; ring
  · have heq : n = 2 * M := by omega
    subst heq
    rw [if_neg (by omega), mul_zero]
    push_cast; ring

lemma Ppoly_diffs_bound (M t : ℝ) (hM : 8 ≤ M) (ht1 : M ≤ t) (ht2 : t ≤ 2 * M) :
    |Ppoly M t - Ppoly M (t - 1)| ≤ 500 * M ^ 6 ∧
    |Ppoly M t - 2 * Ppoly M (t - 1) + Ppoly M (t - 2)| ≤ 2000 * M ^ 5 ∧
    |Ppoly M t - 3 * Ppoly M (t - 1) + 3 * Ppoly M (t - 2) - Ppoly M (t - 3)| ≤ 5000 * M ^ 4 := by
  -- Discrete Leibniz on q(s) = (s + 1) * (s - M)^3 and r(s) = (2M - s)^3
  let q : ℝ → ℝ := fun s => (s + 1) * (s - M) ^ 3
  let r : ℝ → ℝ := fun s => (2 * M - s) ^ 3
  have hP : ∀ s, Ppoly M s = q s * r s := fun s => rfl
  -- Bounds on u = s - M and v = 2M - s for s ∈ [t - 3, t]
  have hq0 : ∀ s, M - 3 ≤ s → s ≤ 2 * M → |q s| ≤ 3 * M ^ 4 := by
    intro s hs1 hs2
    dsimp [q]
    rw [abs_mul, abs_pow]
    have h1 : |s + 1| ≤ 3 * M := by rw [abs_le]; constructor <;> linarith
    have h2 : |s - M| ≤ M := by rw [abs_le]; constructor <;> linarith
    have h3 : |s - M| ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h2 3
    have := mul_le_mul h1 h3 (by positivity) (by linarith)
    linarith
  have hq1 : ∀ s, M - 2 ≤ s → s ≤ 2 * M → |q s - q (s - 1)| ≤ 30 * M ^ 3 := by
    intro s hs1 hs2
    have hid : q s - q (s - 1) = (s - M) ^ 3 + s * (3 * (s - M) ^ 2 - 3 * (s - M) + 1) := by
      dsimp [q]; ring
    rw [hid]
    have hu : |s - M| ≤ M := by rw [abs_le]; constructor <;> linarith
    have hs_abs : |s| ≤ 2 * M := by rw [abs_le]; constructor <;> linarith
    have hu2 : (s - M) ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp hu]
    have hu3 : |(s - M) ^ 3| ≤ M ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu 3
    have hmid : |3 * (s - M) ^ 2 - 3 * (s - M) + 1| ≤ 4 * M ^ 2 := by
      have h1 : -(4 * M ^ 2) ≤ 3 * (s - M) ^ 2 - 3 * (s - M) + 1 := by nlinarith [abs_le.mp hu]
      have h2 : 3 * (s - M) ^ 2 - 3 * (s - M) + 1 ≤ 4 * M ^ 2 := by nlinarith [abs_le.mp hu]
      exact abs_le.mpr ⟨h1, h2⟩
    calc |(s - M) ^ 3 + s * (3 * (s - M) ^ 2 - 3 * (s - M) + 1)|
        ≤ |(s - M) ^ 3| + |s * (3 * (s - M) ^ 2 - 3 * (s - M) + 1)| := abs_add_le _ _
      _ = |(s - M) ^ 3| + |s| * |3 * (s - M) ^ 2 - 3 * (s - M) + 1| := by rw [abs_mul]
      _ ≤ M ^ 3 + (2 * M) * (4 * M ^ 2) := by
        have := mul_le_mul hs_abs hmid (abs_nonneg _) (by linarith)
        linarith
      _ ≤ 30 * M ^ 3 := by nlinarith
  have hq2 : ∀ s, M - 1 ≤ s → s ≤ 2 * M → |q s - 2 * q (s - 1) + q (s - 2)| ≤ 30 * M ^ 2 := by
    intro s hs1 hs2
    have hid : q s - 2 * q (s - 1) + q (s - 2) =
        6 * (s - M) ^ 2 - 6 * (s - M) + 2 + (s - 1) * (6 * (s - M) - 6) := by
      dsimp [q]; ring
    rw [hid]
    have hu : |s - M| ≤ M := by rw [abs_le]; constructor <;> linarith
    have h1 : -(30 * M ^ 2) ≤ 6 * (s - M) ^ 2 - 6 * (s - M) + 2 + (s - 1) * (6 * (s - M) - 6) := by
      nlinarith [abs_le.mp hu]
    have h2 : 6 * (s - M) ^ 2 - 6 * (s - M) + 2 + (s - 1) * (6 * (s - M) - 6) ≤ 30 * M ^ 2 := by
      nlinarith [abs_le.mp hu]
    exact abs_le.mpr ⟨h1, h2⟩
  have hq3 : |q t - 3 * q (t - 1) + 3 * q (t - 2) - q (t - 3)| ≤ 60 * M := by
    have hid : q t - 3 * q (t - 1) + 3 * q (t - 2) - q (t - 3) = 24 * t - 18 * M - 30 := by
      dsimp [q]; ring
    rw [hid, abs_le]
    constructor <;> linarith
  have hr0 : ∀ s, M - 3 ≤ s → s ≤ 2 * M → |r s| ≤ 8 * M ^ 3 := by
    intro s hs1 hs2
    dsimp [r]
    rw [abs_pow]
    have hv : |2 * M - s| ≤ 2 * M := by rw [abs_le]; constructor <;> linarith
    calc |2 * M - s| ^ 3 ≤ (2 * M) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hv 3
      _ = 8 * M ^ 3 := by ring
  have hr1 : ∀ s, M - 2 ≤ s → s ≤ 2 * M → |r s - r (s - 1)| ≤ 20 * M ^ 2 := by
    intro s hs1 hs2
    have hid : r s - r (s - 1) = -(3 * (2 * M - s) ^ 2 + 3 * (2 * M - s) + 1) := by
      dsimp [r]; ring
    rw [hid, abs_neg]
    have hv : 0 ≤ 2 * M - s ∧ 2 * M - s ≤ 2 * M := ⟨by linarith, by linarith⟩
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith
  have hr2 : ∀ s, M - 1 ≤ s → s ≤ 2 * M → |r s - 2 * r (s - 1) + r (s - 2)| ≤ 20 * M := by
    intro s hs1 hs2
    have hid : r s - 2 * r (s - 1) + r (s - 2) = 6 * (2 * M - s) + 6 := by
      dsimp [r]; ring
    rw [hid, abs_le]
    constructor <;> linarith
  have hr3 : |r t - 3 * r (t - 1) + 3 * r (t - 2) - r (t - 3)| = 6 := by
    have hid : r t - 3 * r (t - 1) + 3 * r (t - 2) - r (t - 3) = -6 := by
      dsimp [r]; ring
    rw [hid]; norm_num
  have hMnn : 0 ≤ M := by linarith
  refine ⟨?_, ?_, ?_⟩
  · -- 1st diff
    have hid : Ppoly M t - Ppoly M (t - 1) =
        (q t - q (t - 1)) * r t + q (t - 1) * (r t - r (t - 1)) := by
      rw [hP, hP]; ring
    rw [hid]
    calc |(q t - q (t - 1)) * r t + q (t - 1) * (r t - r (t - 1))|
        ≤ |q t - q (t - 1)| * |r t| + |q (t - 1)| * |r t - r (t - 1)| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ (30 * M ^ 3) * (8 * M ^ 3) + (3 * M ^ 4) * (20 * M ^ 2) := by
        have h1 := mul_le_mul (hq1 t (by linarith) ht2) (hr0 t (by linarith) ht2) (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul (hq0 (t - 1) (by linarith) (by linarith)) (hr1 t (by linarith) ht2) (abs_nonneg _) (by positivity)
        linarith
      _ = 300 * M ^ 6 := by ring
      _ ≤ 500 * M ^ 6 := by linarith [pow_nonneg hMnn 6]
  · -- 2nd diff
    have hid : Ppoly M t - 2 * Ppoly M (t - 1) + Ppoly M (t - 2) =
        (q t - 2 * q (t - 1) + q (t - 2)) * r t +
        2 * (q (t - 1) - q (t - 2)) * (r t - r (t - 1)) +
        q (t - 2) * (r t - 2 * r (t - 1) + r (t - 2)) := by
      rw [hP, hP, hP]; ring
    rw [hid]
    have htri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c =>
      (abs_add_le _ _).trans (by linarith [abs_add_le a b])
    refine (htri _ _ _).trans ?_
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |q t - 2 * q (t - 1) + q (t - 2)| * |r t| ≤ 240 * M ^ 5 := by
      calc _ ≤ (30 * M ^ 2) * (8 * M ^ 3) :=
            mul_le_mul (hq2 t (by linarith) ht2) (hr0 t (by linarith) ht2) (abs_nonneg _) (by positivity)
        _ = 240 * M ^ 5 := by ring
    have hq1' : |q (t - 1) - q (t - 2)| ≤ 30 * M ^ 3 := by
      have h := hq1 (t - 1) (by linarith) (by linarith)
      rwa [show t - 1 - 1 = t - 2 by ring] at h
    have h2 : |q (t - 1) - q (t - 2)| * |r t - r (t - 1)| ≤ 600 * M ^ 5 := by
      calc _ ≤ (30 * M ^ 3) * (20 * M ^ 2) :=
            mul_le_mul hq1' (hr1 t (by linarith) ht2) (abs_nonneg _) (by positivity)
        _ = 600 * M ^ 5 := by ring
    have h3 : |q (t - 2)| * |r t - 2 * r (t - 1) + r (t - 2)| ≤ 60 * M ^ 5 := by
      calc _ ≤ (3 * M ^ 4) * (20 * M) :=
            mul_le_mul (hq0 (t - 2) (by linarith) (by linarith)) (hr2 t (by linarith) ht2) (abs_nonneg _) (by positivity)
        _ = 60 * M ^ 5 := by ring
    linarith [pow_nonneg hMnn 5]
  · -- 3rd diff
    have hid : Ppoly M t - 3 * Ppoly M (t - 1) + 3 * Ppoly M (t - 2) - Ppoly M (t - 3) =
        (q t - 3 * q (t - 1) + 3 * q (t - 2) - q (t - 3)) * r t +
        3 * (q (t - 1) - 2 * q (t - 2) + q (t - 3)) * (r t - r (t - 1)) +
        3 * (q (t - 2) - q (t - 3)) * (r t - 2 * r (t - 1) + r (t - 2)) +
        q (t - 3) * (r t - 3 * r (t - 1) + 3 * r (t - 2) - r (t - 3)) := by
      rw [hP, hP, hP, hP]; ring
    rw [hid]
    have htri4 : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d =>
      (abs_add_le _ _).trans (by linarith [abs_add_le (a + b) c, abs_add_le a b])
    refine (htri4 _ _ _ _).trans ?_
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), hr3]
    have h1 : |q t - 3 * q (t - 1) + 3 * q (t - 2) - q (t - 3)| * |r t| ≤ 480 * M ^ 4 := by
      calc _ ≤ (60 * M) * (8 * M ^ 3) :=
            mul_le_mul hq3 (hr0 t (by linarith) ht2) (abs_nonneg _) (by positivity)
        _ = 480 * M ^ 4 := by ring
    have hq2' : |q (t - 1) - 2 * q (t - 2) + q (t - 3)| ≤ 30 * M ^ 2 := by
      have h := hq2 (t - 1) (by linarith) (by linarith)
      rwa [show t - 1 - 1 = t - 2 by ring, show t - 1 - 2 = t - 3 by ring] at h
    have hq1'' : |q (t - 2) - q (t - 3)| ≤ 30 * M ^ 3 := by
      have h := hq1 (t - 2) (by linarith) (by linarith)
      rwa [show t - 2 - 1 = t - 3 by ring] at h
    have h2 : |q (t - 1) - 2 * q (t - 2) + q (t - 3)| * |r t - r (t - 1)| ≤ 600 * M ^ 4 := by
      calc _ ≤ (30 * M ^ 2) * (20 * M ^ 2) :=
            mul_le_mul hq2' (hr1 t (by linarith) ht2) (abs_nonneg _) (by positivity)
        _ = 600 * M ^ 4 := by ring
    have h3 : |q (t - 2) - q (t - 3)| * |r t - 2 * r (t - 1) + r (t - 2)| ≤ 600 * M ^ 4 := by
      calc _ ≤ (30 * M ^ 3) * (20 * M) :=
            mul_le_mul hq1'' (hr2 t (by linarith) ht2) (abs_nonneg _) (by positivity)
        _ = 600 * M ^ 4 := by ring
    have h4 := hq0 (t - 3) (by linarith) (by linarith)
    linarith [pow_nonneg hMnn 4]

lemma Eseq_bound (M m : ℕ) (hM : 8 ≤ M) (hm1 : M - 1 ≤ m) (hm2 : m < 2 * M + 2) :
    |Eseq M m| ≤ 10000 * (M : ℝ) ^ 4 := by
  have hMr : (8 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMnn : (0 : ℝ) ≤ (M : ℝ) := by linarith
  by_cases hint : M + 2 ≤ m ∧ m ≤ 2 * M - 1
  · -- Interior: all 4 values Aseq(m-2..m+1) equal Ppoly
    have hA_m1 : Aseq M (m + 1) = Ppoly (M : ℝ) ((m : ℝ) + 1) := by
      rw [Aseq_eq_Ppoly M (m + 1) (by omega) (by omega)]; push_cast; rfl
    have hA_m0 : Aseq M m = Ppoly (M : ℝ) (m : ℝ) :=
      Aseq_eq_Ppoly M m (by omega) (by omega)
    have hA_mm1 : Aseq M (m - 1) = Ppoly (M : ℝ) ((m : ℝ) - 1) := by
      rw [Aseq_eq_Ppoly M (m - 1) (by omega) (by omega), Nat.cast_sub (by omega)]; push_cast; rfl
    have hA_mm2 : Aseq M (m - 2) = Ppoly (M : ℝ) ((m : ℝ) - 2) := by
      rw [Aseq_eq_Ppoly M (m - 2) (by omega) (by omega), Nat.cast_sub (by omega)]; push_cast; rfl
    have hden1 : (M : ℝ) ≤ 2 * (m : ℝ) - 1 := by
      have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show M ≤ m by omega)
      linarith
    have hden2 : (M : ℝ) ≤ 2 * (m : ℝ) + 3 := by
      have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show M ≤ m by omega)
      linarith
    have hE_id : Eseq M m =
        -(1 / 2) * (Bseq M (m + 1) - 2 * Bseq M m + Bseq M (m - 1)) +
        (1 / (2 * (2 * (m : ℝ) + 3))) * (Bseq M (m + 1) - Bseq M (m - 1)) -
        (2 / ((2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3))) * Bseq M (m - 1) := by
      unfold Eseq
      have hnz1 : (2 * (m : ℝ) - 1) ≠ 0 := by linarith
      have hnz2 : (2 * (m : ℝ) + 3) ≠ 0 := by linarith
      have hc_prev : -((m : ℝ) / (2 * (m : ℝ) - 1)) =
          -(1 / 2) - 1 / (2 * (2 * (m : ℝ) + 3)) - 2 / ((2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3)) := by
        have hne : (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3) ≠ 0 := mul_ne_zero hnz1 hnz2
        apply mul_right_cancel₀ hne
        have h0 : -((m : ℝ) / (2 * (m : ℝ) - 1)) * ((2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3)) =
            -(m : ℝ) * (2 * (m : ℝ) + 3) := by
          rw [neg_mul, ← mul_assoc, div_mul_cancel₀ _ hnz1]; ring
        have h1 : 1 / (2 * (2 * (m : ℝ) + 3)) * ((2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3)) =
            (2 * (m : ℝ) - 1) / 2 := by
          have h2a : 2 * (2 * (m : ℝ) + 3) ≠ 0 := by linarith
          have : (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3) =
              (2 * (2 * (m : ℝ) + 3)) * ((2 * (m : ℝ) - 1) / 2) := by ring
          rw [this, ← mul_assoc, one_div_mul_cancel h2a, one_mul]
        have h2 : 2 / ((2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3)) *
            ((2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3)) = 2 := div_mul_cancel₀ _ hne
        rw [h0, sub_mul, sub_mul, h1, h2]
        ring
      have hc_next : -(((m : ℝ) + 1) / (2 * (m : ℝ) + 3)) =
          -(1 / 2) + 1 / (2 * (2 * (m : ℝ) + 3)) := by
        field_simp
        ring
      linear_combination Bseq M (m - 1) * hc_prev + Bseq M (m + 1) * hc_next
    rw [hE_id]
    have hB1 : Bseq M (m - 1) = Ppoly (M : ℝ) ((m : ℝ) - 1) - Ppoly (M : ℝ) (((m : ℝ) - 1) - 1) := by
      unfold Bseq
      rw [show m - 1 - 1 = m - 2 by omega, hA_mm1, hA_mm2]
      ring_nf
    have hB2a : Bseq M (m + 1) - Bseq M m =
        Ppoly (M : ℝ) ((m : ℝ) + 1) - 2 * Ppoly (M : ℝ) (((m : ℝ) + 1) - 1) +
          Ppoly (M : ℝ) (((m : ℝ) + 1) - 2) := by
      unfold Bseq
      rw [Nat.add_sub_cancel, hA_m1, hA_m0, hA_mm1]
      ring_nf
    have hB2b : Bseq M m - Bseq M (m - 1) =
        Ppoly (M : ℝ) (m : ℝ) - 2 * Ppoly (M : ℝ) ((m : ℝ) - 1) +
          Ppoly (M : ℝ) ((m : ℝ) - 2) := by
      unfold Bseq
      rw [show m - 1 - 1 = m - 2 by omega, hA_m0, hA_mm1, hA_mm2]
      ring
    have hB3 : Bseq M (m + 1) - 2 * Bseq M m + Bseq M (m - 1) =
        Ppoly (M : ℝ) ((m : ℝ) + 1) - 3 * Ppoly (M : ℝ) (((m : ℝ) + 1) - 1) +
          3 * Ppoly (M : ℝ) (((m : ℝ) + 1) - 2) - Ppoly (M : ℝ) (((m : ℝ) + 1) - 3) := by
      unfold Bseq
      rw [Nat.add_sub_cancel, show m - 1 - 1 = m - 2 by omega, hA_m1, hA_m0, hA_mm1, hA_mm2]
      ring_nf
    have hM_le_m : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
    have hMp1_le_m : (M : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show M + 1 ≤ m by omega)
    have hm1_le_2M : (m : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast (show m + 1 ≤ 2 * M by omega)
    have hm_le_2M : (m : ℝ) ≤ 2 * (M : ℝ) := by linarith
    have hd_m1 := Ppoly_diffs_bound (M : ℝ) ((m : ℝ) + 1) hMr (by linarith) hm1_le_2M
    have hd_m0 := Ppoly_diffs_bound (M : ℝ) (m : ℝ) hMr hM_le_m hm_le_2M
    have hd_mm1 := Ppoly_diffs_bound (M : ℝ) ((m : ℝ) - 1) hMr (by linarith) (by linarith)
    have hbd3 : |Bseq M (m + 1) - 2 * Bseq M m + Bseq M (m - 1)| ≤ 5000 * (M : ℝ) ^ 4 := by
      rw [hB3]; exact hd_m1.2.2
    have hbd2 : |Bseq M (m + 1) - Bseq M (m - 1)| ≤ 4000 * (M : ℝ) ^ 5 := by
      rw [show Bseq M (m + 1) - Bseq M (m - 1) =
        (Bseq M (m + 1) - Bseq M m) + (Bseq M m - Bseq M (m - 1)) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [hB2a, hB2b]
      linarith [hd_m1.2.1, hd_m0.2.1]
    have hbd1 : |Bseq M (m - 1)| ≤ 500 * (M : ℝ) ^ 6 := by
      rw [hB1]; exact hd_mm1.1
    have hterm1 : |-(1 / 2 : ℝ) * (Bseq M (m + 1) - 2 * Bseq M m + Bseq M (m - 1))| ≤ 2500 * (M : ℝ) ^ 4 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    have hterm2 : |(1 / (2 * (2 * (m : ℝ) + 3))) * (Bseq M (m + 1) - Bseq M (m - 1))| ≤ 2000 * (M : ℝ) ^ 4 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * (2 * (m : ℝ) + 3)))]
      have hinv : 1 / (2 * (2 * (m : ℝ) + 3)) ≤ 1 / (2 * (M : ℝ)) := by
        rw [one_div_le_one_div (by linarith) (by linarith)]
        linarith
      calc (1 / (2 * (2 * (m : ℝ) + 3))) * |Bseq M (m + 1) - Bseq M (m - 1)|
          ≤ (1 / (2 * (M : ℝ))) * (4000 * (M : ℝ) ^ 5) :=
            mul_le_mul hinv hbd2 (abs_nonneg _) (by positivity)
        _ = 2000 * (M : ℝ) ^ 4 := by field_simp; ring
    have hterm3 : |(2 / ((2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3))) * Bseq M (m - 1)| ≤ 1000 * (M : ℝ) ^ 4 := by
      have hpos_den : 0 < (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3) :=
        mul_pos (by linarith) (by linarith)
      rw [abs_mul, abs_of_pos (div_pos (by norm_num) hpos_den)]
      have hprod : (M : ℝ) ^ 2 ≤ (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3) := by
        rw [sq]
        exact mul_le_mul hden1 hden2 (by linarith) (by linarith)
      have hinv : 2 / ((2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3)) ≤ 2 / ((M : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ hpos_den (by positivity)]
        linarith
      calc (2 / ((2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3))) * |Bseq M (m - 1)|
          ≤ (2 / ((M : ℝ) ^ 2)) * (500 * (M : ℝ) ^ 6) :=
            mul_le_mul hinv hbd1 (abs_nonneg _) (by positivity)
        _ = 1000 * (M : ℝ) ^ 4 := by field_simp; ring
    have htri3 : ∀ a b c : ℝ, |a + b - c| ≤ |a| + |b| + |c| := fun a b c => by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by linarith [abs_add_le a b, abs_neg c])
    linarith [pow_nonneg hMnn 4,
      htri3 (-(1 / 2) * (Bseq M (m + 1) - 2 * Bseq M m + Bseq M (m - 1)))
        ((1 / (2 * (2 * (m : ℝ) + 3))) * (Bseq M (m + 1) - Bseq M (m - 1)))
        ((2 / ((2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 3))) * Bseq M (m - 1))]
  · -- Boundary: m ∈ {M-1, M, M+1, 2M, 2M+1}, every Aseq involved is ≤ 16 * M^4!
    have hA_bdry : ∀ n : ℕ, (n ≤ M + 2 ∨ 2 * M - 2 ≤ n) → 0 ≤ Aseq M n ∧ Aseq M n ≤ 16 * (M : ℝ) ^ 4 := by
      intro n hn
      have hnn : 0 ≤ Aseq M n := mul_nonneg (by positivity) (rawWeight_nonneg M n)
      refine ⟨hnn, ?_⟩
      unfold Aseq rawWeight
      split_ifs with hrange
      · have hnp1 : (n : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast (show n + 1 ≤ 2 * M by omega)
        have h1_nn : (0 : ℝ) ≤ (n : ℝ) - M := by
          have : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrange.1
          linarith
        have h2_nn : (0 : ℝ) ≤ 2 * (M : ℝ) - n := by
          have : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hrange.2.le
          linarith
        rcases hn with hlow | hhi
        · have h1_le : (n : ℝ) - M ≤ 2 := by
            have : (n : ℝ) ≤ (M : ℝ) + 2 := by exact_mod_cast hlow
            linarith
          have h2_le : 2 * (M : ℝ) - n ≤ (M : ℝ) := by
            have : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrange.1
            linarith
          have hp1 : ((n : ℝ) - M) ^ 3 ≤ 8 := by
            calc ((n : ℝ) - M) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ h1_nn h1_le 3
              _ = 8 := by norm_num
          have hp2 : (2 * (M : ℝ) - n) ^ 3 ≤ (M : ℝ) ^ 3 := pow_le_pow_left₀ h2_nn h2_le 3
          have hprod : ((n : ℝ) - M) ^ 3 * (2 * (M : ℝ) - n) ^ 3 ≤ 8 * (M : ℝ) ^ 3 :=
            mul_le_mul hp1 hp2 (by positivity) (by norm_num)
          calc ((n : ℝ) + 1) * (((n : ℝ) - M) ^ 3 * (2 * (M : ℝ) - n) ^ 3)
              ≤ (2 * (M : ℝ)) * (8 * (M : ℝ) ^ 3) :=
                mul_le_mul hnp1 hprod (by positivity) (by linarith)
            _ = 16 * (M : ℝ) ^ 4 := by ring
        · have h1_le : (n : ℝ) - M ≤ (M : ℝ) := by
            have : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hrange.2.le
            linarith
          have h2_le : 2 * (M : ℝ) - n ≤ 2 := by
            have : (2 * M - 2 : ℝ) ≤ (n : ℝ) := by
              have hle : 2 * M - 2 ≤ n := hhi
              have : ((2 * M - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
              rw [Nat.cast_sub (by omega)] at this
              push_cast at this; linarith
            linarith
          have hp1 : ((n : ℝ) - M) ^ 3 ≤ (M : ℝ) ^ 3 := pow_le_pow_left₀ h1_nn h1_le 3
          have hp2 : (2 * (M : ℝ) - n) ^ 3 ≤ 8 := by
            calc (2 * (M : ℝ) - n) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ h2_nn h2_le 3
              _ = 8 := by norm_num
          have hprod : ((n : ℝ) - M) ^ 3 * (2 * (M : ℝ) - n) ^ 3 ≤ (M : ℝ) ^ 3 * 8 :=
            mul_le_mul hp1 hp2 (by positivity) (by positivity)
          calc ((n : ℝ) + 1) * (((n : ℝ) - M) ^ 3 * (2 * (M : ℝ) - n) ^ 3)
              ≤ (2 * (M : ℝ)) * ((M : ℝ) ^ 3 * 8) :=
                mul_le_mul hnp1 hprod (by positivity) (by linarith)
            _ = 16 * (M : ℝ) ^ 4 := by ring
      · rw [mul_zero]; positivity
    have hB_bdry : ∀ n : ℕ, (n ≤ M + 2 ∨ 2 * M - 1 ≤ n) → |Bseq M n| ≤ 16 * (M : ℝ) ^ 4 := by
      intro n hn
      unfold Bseq
      have h1 := hA_bdry n (by omega)
      have h2 := hA_bdry (n - 1) (by omega)
      rw [abs_le]; constructor <;> linarith
    have hcase : m ≤ M + 1 ∨ 2 * M ≤ m := by omega
    have hb0 : |Bseq M m| ≤ 16 * (M : ℝ) ^ 4 := hB_bdry m (by omega)
    have hbm : |Bseq M (m - 1)| ≤ 16 * (M : ℝ) ^ 4 := hB_bdry (m - 1) (by omega)
    have hbp : |Bseq M (m + 1)| ≤ 16 * (M : ℝ) ^ 4 := hB_bdry (m + 1) (by omega)
    have hmr : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 7 ≤ m by omega)
    have hc1 : |(m : ℝ) / (2 * (m : ℝ) - 1)| ≤ 1 := by
      rw [abs_of_pos (div_pos (by linarith) (by linarith)),
        div_le_one (by linarith)]
      linarith
    have hc2 : |((m : ℝ) + 1) / (2 * (m : ℝ) + 3)| ≤ 1 := by
      rw [abs_of_pos (by positivity : 0 < ((m : ℝ) + 1) / (2 * (m : ℝ) + 3)),
        div_le_one (by linarith)]
      linarith
    unfold Eseq
    have htri : ∀ a b c : ℝ, |a - b - c| ≤ |a| + |b| + |c| := fun a b c => by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by linarith [abs_add_le a (-b), abs_neg b, abs_neg c])
    refine (htri _ _ _).trans ?_
    rw [abs_mul, abs_mul]
    have ht1 : |(m : ℝ) / (2 * (m : ℝ) - 1)| * |Bseq M (m - 1)| ≤ 16 * (M : ℝ) ^ 4 := by
      have := mul_le_mul hc1 hbm (abs_nonneg _) (by norm_num)
      linarith
    have ht2 : |((m : ℝ) + 1) / (2 * (m : ℝ) + 3)| * |Bseq M (m + 1)| ≤ 16 * (M : ℝ) ^ 4 := by
      have := mul_le_mul hc2 hbp (abs_nonneg _) (by norm_num)
      linarith
    nlinarith [pow_nonneg hMnn 4]

-- Helper: express inner sum in H3 via legendre
lemma inner_kernel_eq (k : ℕ) (w : ℕ → ℝ) (p y : ℝ × ℝ) :
    (∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), (w n : ℂ) *
      (∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
        conj (Y l m y) * Y l m p)) =
    (((1 / (4 * Real.pi)) *
      (∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), w n *
        ∑ l ∈ Finset.range (n + 1), ((2 * l + 1 : ℕ) : ℝ) *
          (legendre l).eval (Real.cos p.1 * Real.cos y.1 +
            Real.sin p.1 * Real.sin y.1 * Real.cos (p.2 - y.2))) : ℝ) : ℂ) := by
  set x := Real.cos p.1 * Real.cos y.1 + Real.sin p.1 * Real.sin y.1 * Real.cos (p.2 - y.2)
  have hinner : ∀ n : ℕ,
      (∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.Icc (-(l : ℤ)) l,
        conj (Y l m y) * Y l m p) =
      (((1 / (4 * Real.pi)) *
        ∑ l ∈ Finset.range (n + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x : ℝ) : ℂ) := by
    intro n
    have hadd : ∀ l ∈ Finset.range (n + 1),
        (∑ m ∈ Finset.Icc (-(l : ℤ)) l, conj (Y l m y) * Y l m p) =
        (((1 / (4 * Real.pi)) * (((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x) : ℝ) : ℂ) := by
      intro l _
      rw [addition_theorem l p y]
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hadd, ← Complex.ofReal_sum, ← Finset.mul_sum]
  simp_rw [hinner]
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Complex.ofReal_mul]
  ring

end KernelLocalization

-- Final theorem: OMA.solution : OMA.R_mo_360147_R1.H3
theorem OMA.solution : OMA.R_mo_360147_R1.H3 := by
  unfold OMA.R_mo_360147_R1.H3
  -- Universal constant C = 33^3 * 10^9 (generous and clean)
  refine ⟨(33 : ℝ) ^ 3 * 10 ^ 9, by positivity, fun k => ?_⟩
  by_cases hk : k < 3
  · -- Small k ∈ {0, 1, 2}: point mass at 2^k
    refine ⟨fun n => if n = 2 ^ k then 1 else 0, ?_, ?_, ?_⟩
    · intro n; dsimp only; split_ifs <;> norm_num
    · rw [Finset.sum_ite_eq', if_pos (Finset.mem_Ico.mpr ⟨le_rfl, by
        have : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
        rw [pow_succ]; omega⟩)]
    · intro p hp y hy
      rw [inner_kernel_eq, Complex.norm_real, Real.norm_eq_abs]
      change |1 / (4 * Real.pi) * ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
          (if n = 2 ^ k then (1 : ℝ) else 0) *
            ∑ l ∈ Finset.range (n + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval (sphereDot p y)| *
          (1 + (2 : ℝ) ^ k * sphereDist p y) ^ 3 ≤ _
      set x := sphereDot p y
      set d := sphereDist p y
      obtain ⟨hx1, hx2, hd_nn, hd_le, _⟩ := sphere_dot_bounds hp hy
      have hsum_one : ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
          (if n = 2 ^ k then (1 : ℝ) else 0) *
            ∑ l ∈ Finset.range (n + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x =
          ∑ l ∈ Finset.range (2 ^ k + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x := by
        have hterm : ∀ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
            (if n = 2 ^ k then (1 : ℝ) else 0) *
              ∑ l ∈ Finset.range (n + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x =
            if n = 2 ^ k then ∑ l ∈ Finset.range (2 ^ k + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x else 0 := by
          intro n _; split_ifs with h; · subst h; ring
          · ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
          if_pos (Finset.mem_Ico.mpr ⟨le_rfl, by have := @Nat.one_le_two_pow k; rw [pow_succ]; omega⟩)]
      rw [hsum_one, abs_mul, abs_of_pos (by positivity : 0 < 1 / (4 * Real.pi))]
      have hker : |∑ l ∈ Finset.range (2 ^ k + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x| ≤
          ((2 ^ k + 1 : ℕ) : ℝ) ^ 2 := by
        calc |∑ l ∈ Finset.range (2 ^ k + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x|
            ≤ ∑ l ∈ Finset.range (2 ^ k + 1), |((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ l ∈ Finset.range (2 ^ k + 1), ((2 * l + 1 : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            calc ((2 * l + 1 : ℕ) : ℝ) * |(legendre l).eval x|
                ≤ ((2 * l + 1 : ℕ) : ℝ) * 1 :=
                  mul_le_mul_of_nonneg_left (legendre_abs_le_one l x hx1 hx2) (Nat.cast_nonneg _)
              _ = _ := mul_one _
          _ = ((2 ^ k + 1 : ℕ) : ℝ) ^ 2 := by
            have hnat : ∀ N : ℕ, ∑ l ∈ Finset.range N, (2 * l + 1) = N ^ 2 := by
              intro N
              induction N with
              | zero => simp
              | succ N ih => rw [Finset.sum_range_succ, ih]; ring
            exact_mod_cast hnat (2 ^ k + 1)
      have hpi_ge : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
      have hK_le : 1 / (4 * Real.pi) * |∑ l ∈ Finset.range (2 ^ k + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x| ≤
          4 * (4 : ℝ) ^ k := by
        have h1 : 1 / (4 * Real.pi) ≤ 1 := by rw [div_le_one (by linarith)]; exact hpi_ge
        have h2 : ((2 ^ k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (4 : ℝ) ^ k := by
          push_cast
          have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          have h4k : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [h4k]
          nlinarith
        calc 1 / (4 * Real.pi) * |∑ l ∈ Finset.range (2 ^ k + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x|
            ≤ 1 * ((2 ^ k + 1 : ℕ) : ℝ) ^ 2 := mul_le_mul h1 hker (abs_nonneg _) (by norm_num)
          _ ≤ 4 * (4 : ℝ) ^ k := by linarith
      have hd3 : (1 + (2 : ℝ) ^ k * d) ^ 3 ≤ (33 : ℝ) ^ 3 := by
        have h2k : (2 : ℝ) ^ k ≤ 4 := by
          have : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hprod : (2 : ℝ) ^ k * d ≤ 32 := by
          have : (2 : ℝ) ^ k * d ≤ 4 * 8 := mul_le_mul h2k (by linarith) hd_nn (by norm_num)
          linarith
        exact pow_le_pow_left₀ (by positivity) (by linarith) 3
      calc 1 / (4 * Real.pi) * |∑ l ∈ Finset.range (2 ^ k + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x| *
            (1 + (2 : ℝ) ^ k * d) ^ 3
          ≤ (4 * (4 : ℝ) ^ k) * (33 : ℝ) ^ 3 :=
            mul_le_mul hK_le hd3 (by positivity) (by positivity)
        _ ≤ (33 : ℝ) ^ 3 * 10 ^ 9 * (4 : ℝ) ^ k := by
          have : (0 : ℝ) ≤ (4 : ℝ) ^ k := by positivity
          nlinarith
  · -- Large k ≥ 3: smooth polynomial bump weights!
    have hk3 : 3 ≤ k := by omega
    set M := 2 ^ k
    have hM8 : 8 ≤ M := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
    have h2pow : 2 ^ (k + 1) = 2 * M := by dsimp [M]; rw [pow_succ]; ring
    have hS_lb : ((2 : ℝ) ^ k) ^ 7 / 8192 ≤ weightSum M := weightSum_lower k hk3
    have hS_pos : 0 < weightSum M := lt_of_lt_of_le (by positivity) hS_lb
    refine ⟨fun n => rawWeight M n / weightSum M, ?_, ?_, ?_⟩
    · intro n; exact div_nonneg (rawWeight_nonneg M n) hS_pos.le
    · rw [h2pow, ← Finset.sum_div]
      exact div_self hS_pos.ne'
    · intro p hp y hy
      rw [inner_kernel_eq, Complex.norm_real, Real.norm_eq_abs, h2pow]
      change |1 / (4 * Real.pi) * ∑ n ∈ Finset.Ico M (2 * M),
          (rawWeight M n / weightSum M) *
            ∑ l ∈ Finset.range (n + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval (sphereDot p y)| *
          (1 + (2 : ℝ) ^ k * sphereDist p y) ^ 3 ≤ _
      set x := sphereDot p y
      set d := sphereDist p y
      obtain ⟨hx1, hx2, hd_nn, _, hd_sq⟩ := sphere_dot_bounds hp hy
      set K := (1 / (4 * Real.pi)) *
          (∑ n ∈ Finset.Ico M (2 * M), (rawWeight M n / weightSum M) *
            ∑ l ∈ Finset.range (n + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x)
      have hMr : (M : ℝ) = (2 : ℝ) ^ k := by dsimp [M]; push_cast; rfl
      have h4k : (4 : ℝ) ^ k = (M : ℝ) ^ 2 := by
        rw [hMr, ← pow_mul, mul_comm, pow_mul]; norm_num
      have hpi_ge : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
      -- Bound 1: |K| ≤ 4 * M^2
      have hK_diag : |K| ≤ 4 * (M : ℝ) ^ 2 := by
        dsimp [K]
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (4 * Real.pi))]
        have h1 : 1 / (4 * Real.pi) ≤ 1 := by rw [div_le_one (by linarith)]; exact hpi_ge
        have hsum_bd : |∑ n ∈ Finset.Ico M (2 * M), (rawWeight M n / weightSum M) *
            ∑ l ∈ Finset.range (n + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x| ≤
            4 * (M : ℝ) ^ 2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hterm : ∀ n ∈ Finset.Ico M (2 * M),
              |(rawWeight M n / weightSum M) *
                ∑ l ∈ Finset.range (n + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x| ≤
              (rawWeight M n / weightSum M) * (4 * (M : ℝ) ^ 2) := by
            intro n hn
            have hn_lt : n < 2 * M := (Finset.mem_Ico.mp hn).2
            rw [abs_mul, abs_of_nonneg (div_nonneg (rawWeight_nonneg M n) hS_pos.le)]
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (rawWeight_nonneg M n) hS_pos.le)
            have hker : |∑ l ∈ Finset.range (n + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x| ≤
                ((n + 1 : ℕ) : ℝ) ^ 2 := by
              calc |∑ l ∈ Finset.range (n + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x|
                  ≤ ∑ l ∈ Finset.range (n + 1), |((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ l ∈ Finset.range (n + 1), ((2 * l + 1 : ℕ) : ℝ) := by
                  refine Finset.sum_le_sum fun l _ => ?_
                  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                  calc ((2 * l + 1 : ℕ) : ℝ) * |(legendre l).eval x|
                      ≤ ((2 * l + 1 : ℕ) : ℝ) * 1 :=
                        mul_le_mul_of_nonneg_left (legendre_abs_le_one l x hx1 hx2) (Nat.cast_nonneg _)
                    _ = _ := mul_one _
                _ = ((n + 1 : ℕ) : ℝ) ^ 2 := by
                  have hnat : ∀ N : ℕ, ∑ l ∈ Finset.range N, (2 * l + 1) = N ^ 2 := by
                    intro N; induction N with
                    | zero => simp
                    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
                  exact_mod_cast hnat (n + 1)
            have hle : ((n + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (show n + 1 ≤ 2 * M by omega)
            calc |∑ l ∈ Finset.range (n + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x|
                ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := hker
              _ ≤ (2 * (M : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
              _ = 4 * (M : ℝ) ^ 2 := by ring
          refine (Finset.sum_le_sum hterm).trans ?_
          rw [← Finset.sum_mul, ← Finset.sum_div]; change weightSum M / weightSum M * (4 * (M : ℝ) ^ 2) ≤ _; rw [div_self hS_pos.ne', one_mul]
        calc 1 / (4 * Real.pi) * |∑ n ∈ Finset.Ico M (2 * M), (rawWeight M n / weightSum M) *
              ∑ l ∈ Finset.range (n + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x|
            ≤ 1 * (4 * (M : ℝ) ^ 2) := mul_le_mul h1 hsum_bd (abs_nonneg _) (by norm_num)
          _ = 4 * (M : ℝ) ^ 2 := one_mul _
      -- Bound 2: (1 - x)^2 * |K| ≤ 10^9 * M^(-2)
      have hK_off : (1 - x) ^ 2 * |K| ≤ 10 ^ 9 / (M : ℝ) ^ 2 := by
        have hK_raw : K = (1 / (4 * Real.pi * weightSum M)) *
            (∑ n ∈ Finset.Ico M (2 * M), rawWeight M n *
              ∑ l ∈ Finset.range (n + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x) := by
          dsimp [K]
          have hpull : ∑ n ∈ Finset.Ico M (2 * M), (rawWeight M n / weightSum M) *
              ∑ l ∈ Finset.range (n + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x =
              (1 / weightSum M) * ∑ n ∈ Finset.Ico M (2 * M), rawWeight M n *
                ∑ l ∈ Finset.range (n + 1), ((2 * l + 1 : ℕ) : ℝ) * (legendre l).eval x := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            ring
          rw [hpull]
          ring
        rw [hK_raw, abs_mul, abs_of_pos (by positivity : 0 < 1 / (4 * Real.pi * weightSum M)),
          ← mul_assoc, mul_comm ((1 - x) ^ 2), mul_assoc,
          ← abs_of_nonneg (sq_nonneg (1 - x)), ← abs_mul, kernel_twice_mul M hM8 x]
        have hsumE : |∑ m ∈ Finset.Ico (M - 1) (2 * M + 2), Eseq M m * (legendre m).eval x| ≤
            20000 * (M : ℝ) ^ 5 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hterm : ∀ m ∈ Finset.Ico (M - 1) (2 * M + 2),
              |Eseq M m * (legendre m).eval x| ≤ 10000 * (M : ℝ) ^ 4 := by
            intro m hm
            rw [abs_mul]
            have h1 := Eseq_bound M m hM8 (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2
            have h2 := legendre_abs_le_one m x hx1 hx2
            calc |Eseq M m| * |(legendre m).eval x|
                ≤ (10000 * (M : ℝ) ^ 4) * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
              _ = 10000 * (M : ℝ) ^ 4 := mul_one _
          refine (Finset.sum_le_sum hterm).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
          have hcard : ((2 * M + 2 - (M - 1) : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
            exact_mod_cast (show 2 * M + 2 - (M - 1) ≤ 2 * M by omega)
          calc ((2 * M + 2 - (M - 1) : ℕ) : ℝ) * (10000 * (M : ℝ) ^ 4)
              ≤ (2 * (M : ℝ)) * (10000 * (M : ℝ) ^ 4) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = 20000 * (M : ℝ) ^ 5 := by ring
        have hden : (M : ℝ) ^ 7 / 8192 ≤ 4 * Real.pi * weightSum M := by
          rw [hMr]
          have : 1 * (((2 : ℝ) ^ k) ^ 7 / 8192) ≤ (4 * Real.pi) * weightSum M :=
            mul_le_mul hpi_ge hS_lb (by positivity) (by linarith)
          linarith
        have hinv : 1 / (4 * Real.pi * weightSum M) ≤ 8192 / (M : ℝ) ^ 7 := by
          have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        calc 1 / (4 * Real.pi * weightSum M) *
              |∑ m ∈ Finset.Ico (M - 1) (2 * M + 2), Eseq M m * (legendre m).eval x|
            ≤ (8192 / (M : ℝ) ^ 7) * (20000 * (M : ℝ) ^ 5) :=
              mul_le_mul hinv hsumE (abs_nonneg _) (by positivity)
          _ = 163840000 / (M : ℝ) ^ 2 := by
            have hMne : (M : ℝ) ≠ 0 := by positivity
            field_simp
            ring
          _ ≤ 10 ^ 9 / (M : ℝ) ^ 2 := by
            gcongr; norm_num
      -- Combine Bound 1 & Bound 2 via case split on M^2 * (1 - x) ≤ 1!
      rw [← hMr, h4k]
      by_cases hnear : (M : ℝ) ^ 2 * (1 - x) ≤ 1
      · have hMd_sq : ((M : ℝ) * d) ^ 2 ≤ 32 ^ 2 := by
          calc ((M : ℝ) * d) ^ 2 = (M : ℝ) ^ 2 * d ^ 2 := by ring
            _ ≤ (M : ℝ) ^ 2 * (1000 * (1 - x)) := mul_le_mul_of_nonneg_left hd_sq (sq_nonneg _)
            _ = 1000 * ((M : ℝ) ^ 2 * (1 - x)) := by ring
            _ ≤ 1000 * 1 := by linarith
            _ ≤ 32 ^ 2 := by norm_num
        have hMd : (M : ℝ) * d ≤ 32 := by nlinarith [mul_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M) hd_nn]
        have hd3 : (1 + (M : ℝ) * d) ^ 3 ≤ 33 ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 3
        calc |K| * (1 + (M : ℝ) * d) ^ 3
            ≤ (4 * (M : ℝ) ^ 2) * 33 ^ 3 := mul_le_mul hK_diag hd3 (by positivity) (by positivity)
          _ ≤ (33 : ℝ) ^ 3 * 10 ^ 9 * (M : ℝ) ^ 2 := by
            have : (0 : ℝ) ≤ (M : ℝ) ^ 2 := sq_nonneg _
            nlinarith
      · push Not at hnear
        set t := (M : ℝ) * Real.sqrt (1 - x)
        have h1mx_nn : 0 ≤ 1 - x := by linarith
        have ht_sq : t ^ 2 = (M : ℝ) ^ 2 * (1 - x) := by
          dsimp [t]; rw [mul_pow, Real.sq_sqrt h1mx_nn]
        have ht_nn : 0 ≤ t := by positivity
        have ht_gt1 : 1 < t := by nlinarith
        have hMd_le : (M : ℝ) * d ≤ 32 * t := by
          have hsq : ((M : ℝ) * d) ^ 2 ≤ (32 * t) ^ 2 := by
            rw [mul_pow, mul_pow, ht_sq]
            calc (M : ℝ) ^ 2 * d ^ 2 ≤ (M : ℝ) ^ 2 * (1000 * (1 - x)) :=
                  mul_le_mul_of_nonneg_left hd_sq (sq_nonneg _)
              _ ≤ 32 ^ 2 * ((M : ℝ) ^ 2 * (1 - x)) := by nlinarith
          nlinarith [mul_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M) hd_nn]
        have hd3 : (1 + (M : ℝ) * d) ^ 3 ≤ 33 ^ 3 * (M : ℝ) ^ 4 * (1 - x) ^ 2 := by
          have h1 : 1 + (M : ℝ) * d ≤ 33 * t := by linarith
          have h2 : (1 + (M : ℝ) * d) ^ 3 ≤ (33 * t) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
          have h3 : t ^ 3 ≤ t ^ 4 := by calc t ^ 3 = t ^ 3 * 1 := (mul_one _).symm
            _ ≤ t ^ 3 * t := mul_le_mul_of_nonneg_left ht_gt1.le (pow_nonneg ht_nn 3)
            _ = t ^ 4 := by ring
          have ht4 : t ^ 4 = (M : ℝ) ^ 4 * (1 - x) ^ 2 := by
            calc t ^ 4 = (t ^ 2) ^ 2 := by ring
              _ = ((M : ℝ) ^ 2 * (1 - x)) ^ 2 := by rw [ht_sq]
              _ = (M : ℝ) ^ 4 * (1 - x) ^ 2 := by ring
          calc (1 + (M : ℝ) * d) ^ 3 ≤ (33 * t) ^ 3 := h2
            _ = 33 ^ 3 * t ^ 3 := by ring
            _ ≤ 33 ^ 3 * t ^ 4 := by linarith
            _ = 33 ^ 3 * (M : ℝ) ^ 4 * (1 - x) ^ 2 := by rw [ht4]; ring
        calc |K| * (1 + (M : ℝ) * d) ^ 3
            ≤ |K| * (33 ^ 3 * (M : ℝ) ^ 4 * (1 - x) ^ 2) :=
              mul_le_mul_of_nonneg_left hd3 (abs_nonneg _)
          _ = 33 ^ 3 * (M : ℝ) ^ 4 * ((1 - x) ^ 2 * |K|) := by ring
          _ ≤ 33 ^ 3 * (M : ℝ) ^ 4 * (10 ^ 9 / (M : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hK_off (by positivity)
          _ = (33 : ℝ) ^ 3 * 10 ^ 9 * (M : ℝ) ^ 2 := by
            have hMne : (M : ℝ) ≠ 0 := by positivity
            field_simp
