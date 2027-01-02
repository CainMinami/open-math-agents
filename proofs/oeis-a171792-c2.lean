import OMAStatements.S_oeis_a171792_c2
import Mathlib

/-!
Substitution acts by a triangular binomial matrix with diagonal one.
Construct its solution recursively. Modulo two only the doubled index
survives. For convergence bound the partial sums by the same recurrence.
-/

open PowerSeries Finset OMA.S_oeis_a171792_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a171792_c2.main := by
  classical
  let P : ℚ⟦X⟧ := X + X ^ 2
  have hp : HasSubst P := HasSubst.of_constantCoeff_zero' (by simp [P])
  have sub (A : ℚ⟦X⟧) (n : ℕ) :
      coeff n (A.subst P) = (∑ r ∈ range n, (r.choose (n-r) : ℚ) * coeff r A) + coeff n A := by
    have e (r : ℕ) : coeff n (P ^ r) =
        if r ≤ n then (r.choose (n-r) : ℚ) else 0 := by
      have h : (1 + X : ℚ⟦X⟧) ^ r =
          (((1 : Polynomial ℚ) + Polynomial.X) ^ r).toPowerSeries := by simp
      rw [show P = X * (1 + X) by unfold P; ring, mul_pow, coeff_X_pow_mul', h,
        Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
    rw [coeff_subst' hp, finsum_eq_sum_of_support_subset _ (s := range (n+1))]
    · rw [sum_range_succ]
      simp only [e, le_refl, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
        smul_eq_mul, mul_one]
      congr 1
      apply sum_congr rfl
      intro r hr
      rw [if_pos (mem_range.mp hr).le, mul_comm]
    · intro r hr
      apply mem_range.mpr
      by_contra! h
      exact hr (by dsimp only; rw [e, if_neg (by omega), smul_zero])
  let D (n : ℕ) := if n = 1 then 1 else 0
  let R (n : ℕ) (u : ∀ i : ℕ, i < n → ℕ) : ℕ :=
    D n + ∑ r ∈ (range n).attach, r.val.choose (n-r.val) * u r.val (mem_range.mp r.property)
  let b : ℕ → ℕ := Nat.lt_wfRel.wf.fix (C := fun _ => ℕ) R
  have recb (n : ℕ) : b n = D n + ∑ r ∈ range n, r.choose (n-r) * b r := by
    have be : b n = R n (fun i _ => b i) := WellFounded.fix_eq _ _ _
    rw [be]
    unfold R
    rw [← sum_attach (range n) (fun r => r.choose (n-r) * b r)]
  have b0 : b 0 = 0 := by rw [recb]; simp [D]
  have b1 : b 1 = 1 := by rw [recb]; simp [D, b0]
  have rq (n : ℕ) : (b n : ℚ) = coeff n X + ∑ r ∈ range n, (r.choose (n-r) : ℚ) * b r := by
    conv => lhs; rw [recb]
    simp [D, coeff_X, apply_ite Nat.cast]
  have eqn (A : ℚ⟦X⟧) (ha : A = (1/2 : ℚ) • (X + A.subst P)) (n : ℕ) :
      coeff n A = (b n : ℚ) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have t := congrArg (coeff n) ha
      rw [map_smul, smul_eq_mul, map_add, sub, sum_congr rfl
        (fun r (hr : r ∈ range n) => congrArg ((r.choose (n-r) : ℚ) * ·) (ih r (mem_range.mp hr)))] at t
      rw [rq]
      linarith
  constructor
  · refine ⟨mk fun n => (b n : ℚ), ⟨?_, ?_⟩, ?_⟩
    · rw [← coeff_zero_eq_constantCoeff, coeff_mk, b0, Nat.cast_zero]
    · ext n
      rw [map_smul, smul_eq_mul, map_add, sub]
      simp only [coeff_mk]
      linarith [rq n]
    · intro A h
      ext n
      rw [coeff_mk, eqn A h.2]
  intro A _ ha
  have E := eqn A ha
  refine ⟨by rw [E, b1, Nat.cast_one], ?_, ?_, ?_⟩
  · intro n hn
    simp only [E]
    rw [rq, coeff_X, if_neg (by omega), zero_add]
    symm
    apply sum_subset
    · intro r hr
      simp only [mem_Icc, mem_range] at *
      omega
    · intro r hr h
      simp only [mem_Icc, mem_range] at hr h
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  · have parity (n : ℕ) : Odd (b n) ↔ ∃ j : ℕ, n = 2 ^ j := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases hn : n = 1
        · subst n
          exact iff_of_true (by rw [b1]; decide) ⟨0, rfl⟩
        rw [recb, show D n = 0 by simp [D, hn], zero_add, odd_sum_iff_odd_card_odd]
        let T := (range n).filter fun r => Odd (r.choose (n-r) * b r)
        have key (r : ℕ) (hr : r ∈ T) : n = r * 2 ∧ ∃ j : ℕ, r = 2 ^ j := by
          obtain ⟨lt, odd⟩ := mem_filter.mp hr
          have l := mem_range.mp lt
          obtain ⟨o, u⟩ := Nat.odd_mul.mp odd
          obtain ⟨j, rfl⟩ := (ih r l).mp u
          refine ⟨?_, j, rfl⟩
          by_contra h
          exact (Nat.not_even_iff_odd.mpr o) (even_iff_two_dvd.mpr
            (Nat.prime_two.dvd_choose_pow (by omega) (by omega)))
        change Odd T.card ↔ _
        constructor
        · intro o
          obtain ⟨r, hr⟩ := card_pos.mp (Nat.pos_of_ne_zero (by intro h; rw [h] at o; exact (by decide : ¬ Odd 0) o))
          obtain ⟨h, j, e⟩ := key r hr
          exact ⟨j+1, by rw [pow_succ, ← e, h]⟩
        · rintro ⟨j, hj⟩
          cases j with
          | zero => exact (hn hj).elim
          | succ j =>
            rw [pow_succ] at hj
            have p : 0 < 2 ^ j := by positivity
            have ht : T = {2 ^ j} := by
              ext r
              rw [mem_singleton]
              constructor
              · intro hr
                have := (key r hr).1
                omega
              · rintro rfl
                apply mem_filter.mpr
                refine ⟨mem_range.mpr (by omega), ?_⟩
                rw [show n - 2 ^ j = 2 ^ j by omega, Nat.choose_self, one_mul]
                exact (ih _ (by omega)).mpr ⟨j, rfl⟩
            rw [ht, card_singleton]
            decide
    exact fun k => ⟨b k, E k, parity k⟩
  · let f (k m : ℕ) : ℝ := ((coeff k (G m) : ℚ) : ℝ) / 2 ^ (m+1)
    have pos (m k : ℕ) : 0 ≤ coeff k (G m) := by
      induction m generalizing k with
      | zero => simp [G, coeff_X]; split <;> norm_num
      | succ m ih =>
        rw [show G (m+1) = (G m).subst P by simp [G, Function.iterate_succ_apply', P], sub]
        exact add_nonneg (sum_nonneg fun r _ => mul_nonneg (by positivity) (ih r)) (ih k)
    intro k
    simp only [E]
    change HasSum (f k) ((b k : ℚ) : ℝ)
    rw [Rat.cast_natCast]
    induction k using Nat.strong_induction_on with
    | h k ih =>
      let g (m : ℕ) := ∑ r ∈ range k, (r.choose (k-r) : ℝ) * f r m
      let c : ℝ := ∑ r ∈ range k, (r.choose (k-r) : ℝ) * b r
      have hg : HasSum g c := hasSum_sum fun r hr =>
        (ih r (mem_range.mp hr)).mul_left (r.choose (k-r) : ℝ)
      have pf (i m : ℕ) : 0 ≤ f i m :=
        div_nonneg (by exact_mod_cast pos m i) (by positivity)
      have pg (m : ℕ) : 0 ≤ g m :=
        sum_nonneg fun i _ => mul_nonneg (by positivity) (pf i m)
      have step (m : ℕ) : 2 * f k (m+1) = f k m + g m := by
        dsimp [f, g]
        rw [show G (m+1) = (G m).subst P by simp [G, Function.iterate_succ_apply', P], sub]
        push_cast
        simp_rw [← mul_div_assoc]
        rw [← sum_div, pow_succ _ (m+1)]
        ring
      have init : 2 * f k 0 + c = b k := by
        have gz : G 0 = X := rfl
        unfold f c
        rw [gz, coeff_X, recb k]
        simp [D, apply_ite Nat.cast]
        split <;> ring
      have hs : Summable (f k) := by
        apply summable_of_sum_range_le (pf k) (c := (b k : ℝ))
        intro N
        induction N with
        | zero => simp
        | succ N h =>
          rw [sum_range_succ']
          have u := sum_le_hasSum (range N) (fun m _ => pg m) hg
          have v := sum_congr rfl (fun m (_ : m ∈ range N) => step m)
          rw [← mul_sum, sum_add_distrib] at v
          linarith
      have h := (hasSum_nat_add_iff' 1).mpr hs.hasSum
      have t := (h.mul_left (2 : ℝ)).unique
        (show HasSum (fun m => 2 * f k (m+1)) ((∑' m, f k m) + c) by
          simp_rw [step]
          exact hs.hasSum.add hg)
      rw [sum_range_one] at t
      have eq : (b k : ℝ) = ∑' m, f k m := by linarith
      rw [eq]
      exact hs.hasSum
