import OMAStatements.S_mo_405899_c2

open scoped BigOperators
open Polynomial

namespace OMA.P_mo_405899_c2

open OMA.S_mo_405899_c2

/-! ### Part 1: Parent discrepancy and corrected Gamma / Pochhammer identity -/

lemma part1_parent : Complex.Gamma ((3 : ℂ) + 1) / Complex.Gamma (1 : ℂ) ≠ (3 : ℂ) := by
  have h4 : Complex.Gamma ((3 : ℂ) + 1) = (3 : ℂ) * Complex.Gamma (3 : ℂ) :=
    Complex.Gamma_add_one 3 (by norm_num)
  have h3 : Complex.Gamma (3 : ℂ) = (2 : ℂ) * Complex.Gamma (2 : ℂ) := by
    rw [show (3 : ℂ) = 2 + 1 by norm_num]; exact Complex.Gamma_add_one 2 (by norm_num)
  have h2 : Complex.Gamma (2 : ℂ) = (1 : ℂ) * Complex.Gamma (1 : ℂ) := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num]; exact Complex.Gamma_add_one 1 (by norm_num)
  rw [h4, h3, h2, Complex.Gamma_one]
  norm_num

lemma part1_poch (x : ℂ) (n : ℕ) (hx : ∀ r : ℕ, x ≠ -(r : ℂ)) :
    pochhammerVal x n ≠ 0 ∧
    Complex.Gamma (x + (n : ℂ)) / Complex.Gamma x = pochhammerVal x n ∧
    (ascPochhammer ℂ n).eval x = pochhammerVal x n := by
  have hne : ∀ m : ℕ, pochhammerVal x m ≠ 0 := fun m => by
    unfold pochhammerVal
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    intro h; exact hx i (eq_neg_of_add_eq_zero_left h)
  have hgam : ∀ m : ℕ, Complex.Gamma (x + (m : ℂ)) / Complex.Gamma x = pochhammerVal x m := fun m => by
    induction m with
    | zero =>
      simp only [Nat.cast_zero, add_zero, pochhammerVal, Finset.range_zero, Finset.prod_empty]
      exact div_self (Complex.Gamma_ne_zero hx)
    | succ m ih =>
      have hxn : x + (m : ℂ) ≠ 0 := fun h => hx m (eq_neg_of_add_eq_zero_left h)
      have hstep : Complex.Gamma (x + ((m + 1 : ℕ) : ℂ)) = (x + (m : ℂ)) * Complex.Gamma (x + (m : ℂ)) := by
        rw [show x + ((m + 1 : ℕ) : ℂ) = (x + (m : ℂ)) + 1 by push_cast; ring]
        exact Complex.Gamma_add_one _ hxn
      rw [hstep, mul_div_assoc, ih]; unfold pochhammerVal; rw [Finset.prod_range_succ, mul_comm]
  have hasc : ∀ m : ℕ, (ascPochhammer ℂ m).eval x = pochhammerVal x m := fun m => by
    induction m with
    | zero => simp [pochhammerVal]
    | succ m ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast, ih]; unfold pochhammerVal; rw [Finset.prod_range_succ]
  exact ⟨hne n, hgam n, hasc n⟩

/-! ### Part 2: Field membership, integral-element arithmetic, and optimal `m₀` -/

lemma pochhammerVal_mem_adjoin (α : ℂ) (r : ℕ) :
    pochhammerVal α r ∈ IntermediateField.adjoin ℚ ({α} : Set ℂ) := by
  unfold pochhammerVal
  refine Subfield.prod_mem _ fun i _ => ?_
  exact Subfield.add_mem _ (IntermediateField.subset_adjoin ℚ ({α} : Set ℂ) rfl) (natCast_mem _ i)

lemma denom_mem_adjoin (α : ℂ) (n j m : ℕ) :
    (m : ℂ) / (pochhammerVal α (n - j)) ^ j ∈ IntermediateField.adjoin ℚ ({α} : Set ℂ) :=
  div_mem (natCast_mem _ m) (pow_mem (pochhammerVal_mem_adjoin α (n - j)) j)

lemma monic_X_pow_add_sum {d : ℕ} (c : ℕ → ℤ) :
    (X ^ d + ∑ i ∈ Finset.range d, C (c i) * X ^ i).Monic := by
  refine Polynomial.monic_X_pow_add ?_
  have h : ∀ k ≤ d, (∑ i ∈ Finset.range k, C (c i) * X ^ i).degree < (d : WithBot ℕ) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
        (max_lt (ih (by omega))
          (lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le k _)
            (by exact_mod_cast (by omega : k < d))))
  exact h d le_rfl

lemma exists_clearing_nat (α : ℂ) (hα : IsAlgebraic ℚ α) :
    ∃ c : ℕ, 0 < c ∧ IsIntegral ℤ ((c : ℂ) * α) := by
  let f : Polynomial ℚ := minpoly ℚ α
  have hmon : f.Monic := minpoly.monic hα.isIntegral
  have hroot : Polynomial.aeval α f = 0 := minpoly.aeval ℚ α
  let c : ℕ := (Finset.range (f.natDegree + 1)).lcm fun i => (f.coeff i).den
  have hc_pos : 0 < c := by
    refine Nat.pos_of_ne_zero fun h => ?_
    obtain ⟨i, _, hi⟩ := Finset.lcm_eq_zero_iff.mp h
    exact (f.coeff i).den_ne_zero hi
  refine ⟨c, hc_pos, ?_⟩
  let q : Polynomial ℤ :=
    X ^ f.natDegree + ∑ i ∈ Finset.range f.natDegree,
      C (((c : ℤ) ^ (f.natDegree - 1 - i)) * ((c / (f.coeff i).den : ℕ) : ℤ) * (f.coeff i).num) * X ^ i
  have hq_mon : q.Monic := monic_X_pow_add_sum _
  have hf_sum : f.eval₂ (algebraMap ℚ ℂ) α = 0 := by
    simpa [Polynomial.aeval_def] using hroot
  have hval : q.eval₂ (Int.castRingHom ℂ) ((c : ℂ) * α) = 0 := by
    have hsum_eq : ∑ i ∈ Finset.range f.natDegree,
        ((c : ℂ) ^ (f.natDegree - 1 - i)) * ((c / (f.coeff i).den : ℕ) : ℂ) * ((f.coeff i).num : ℂ) *
          ((c : ℂ) * α) ^ i =
        (c : ℂ) ^ f.natDegree * ∑ i ∈ Finset.range f.natDegree, (f.coeff i : ℂ) * α ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hdvd : (f.coeff i).den ∣ c := Finset.dvd_lcm (Finset.mem_range.mpr (by omega))
      have hden_ne : ((f.coeff i).den : ℂ) ≠ 0 := by exact_mod_cast (f.coeff i).den_ne_zero
      have hdiv : ((c / (f.coeff i).den : ℕ) : ℂ) * ((f.coeff i).den : ℂ) = (c : ℂ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hrat : ((f.coeff i : ℚ) : ℂ) = ((f.coeff i).num : ℂ) / ((f.coeff i).den : ℂ) := by
        rw [Rat.cast_def]
      have hq' : ((c / (f.coeff i).den : ℕ) : ℂ) * ((f.coeff i).num : ℂ) = (c : ℂ) * (f.coeff i : ℂ) := by
        rw [hrat]; field_simp [hden_ne]
        calc ((c / (f.coeff i).den : ℕ) : ℂ) * ((f.coeff i).num : ℂ) * ((f.coeff i).den : ℂ)
            = (((c / (f.coeff i).den : ℕ) : ℂ) * ((f.coeff i).den : ℂ)) * ((f.coeff i).num : ℂ) := by ring
          _ = ((f.coeff i).num : ℂ) * (c : ℂ) := by rw [hdiv]; ring
      rw [mul_pow]
      have hexp : f.natDegree - 1 - i + 1 + i = f.natDegree := by omega
      calc (c : ℂ) ^ (f.natDegree - 1 - i) * ((c / (f.coeff i).den : ℕ) : ℂ) * ((f.coeff i).num : ℂ) *
              ((c : ℂ) ^ i * α ^ i)
          = (c : ℂ) ^ (f.natDegree - 1 - i) * (((c / (f.coeff i).den : ℕ) : ℂ) * ((f.coeff i).num : ℂ)) *
              (c : ℂ) ^ i * α ^ i := by ring
        _ = (c : ℂ) ^ (f.natDegree - 1 - i) * ((c : ℂ) * (f.coeff i : ℂ)) * (c : ℂ) ^ i * α ^ i := by rw [hq']
        _ = (c : ℂ) ^ (f.natDegree - 1 - i + 1 + i) * ((f.coeff i : ℂ) * α ^ i) := by
              rw [pow_add, pow_succ]; ring
        _ = (c : ℂ) ^ f.natDegree * ((f.coeff i : ℂ) * α ^ i) := by rw [hexp]
    have hf_split : ((c : ℂ) * α) ^ f.natDegree +
        (c : ℂ) ^ f.natDegree * ∑ i ∈ Finset.range f.natDegree, (f.coeff i : ℂ) * α ^ i = 0 := by
      have := congrArg (fun z : ℂ => (c : ℂ) ^ f.natDegree * z) hf_sum
      rw [mul_zero, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree,
        map_one, one_mul, mul_add, ← mul_pow, add_comm] at this
      simpa only [Finset.mul_sum, mul_assoc, eq_ratCast] using this
    dsimp only [q]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    have hsum_eq' : ∑ x ∈ Finset.range f.natDegree,
        (Int.castRingHom ℂ) ((c : ℤ) ^ (f.natDegree - 1 - x) * ((c / (f.coeff x).den : ℕ) : ℤ) * (f.coeff x).num) *
          ((c : ℂ) * α) ^ x =
        (c : ℂ) ^ f.natDegree * ∑ i ∈ Finset.range f.natDegree, (f.coeff i : ℂ) * α ^ i := by
      simpa only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using hsum_eq
    rw [hsum_eq']; exact hf_split
  exact ⟨q, hq_mon, hval⟩

lemma poly_div_isIntegral (α : ℂ) (g : Polynomial ℤ) (t : ℕ) (hg : Polynomial.aeval α g = 0)
    (ht : g.eval (-(t : ℤ)) ≠ 0) :
    IsIntegral ℤ ((g.leadingCoeff.natAbs ^ (g.natDegree - 1) * (g.eval (-(t : ℤ))).natAbs : ℕ) /
      (α + (t : ℂ))) := by
  have hg_ne : g ≠ 0 := fun h => by subst h; simp at ht
  have hd_pos : 1 ≤ g.natDegree := by
    by_contra h
    push Not at h
    have hd0 : g.natDegree = 0 := by omega
    have hconst : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    rw [hconst, Polynomial.eval_C] at ht
    rw [hconst, Polynomial.aeval_C, eq_intCast] at hg
    exact ht (by exact_mod_cast hg)
  set d := g.natDegree
  set a : ℤ := g.leadingCoeff
  have ha_ne : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  -- Step 1: `a * α` is integral over `ℤ`
  have ha_int : IsIntegral ℤ ((a : ℂ) * α) := by
    let p : Polynomial ℤ :=
      X ^ d + ∑ i ∈ Finset.range d, C (g.coeff i * a ^ (d - 1 - i)) * X ^ i
    have hp_mon : p.Monic := monic_X_pow_add_sum _
    refine ⟨p, hp_mon, ?_⟩
    have h0 : g.eval₂ (Int.castRingHom ℂ) α = 0 := by simpa [Polynomial.aeval_def] using hg
    have hmul : (a : ℂ) ^ (d - 1) * g.eval₂ (Int.castRingHom ℂ) α = 0 := by rw [h0, mul_zero]
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, mul_add, Finset.mul_sum] at hmul
    dsimp only [p]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    have hlead : (a : ℂ) ^ (d - 1) * ((Int.castRingHom ℂ) (g.coeff d) * α ^ d) = ((a : ℂ) * α) ^ d := by
      change (a : ℂ) ^ (d - 1) * ((a : ℂ) * α ^ d) = ((a : ℂ) * α) ^ d
      rw [mul_pow, ← mul_assoc, ← pow_succ, show d - 1 + 1 = d by omega]
    have hrest : ∑ i ∈ Finset.range d, (algebraMap ℤ ℂ) (g.coeff i * a ^ (d - 1 - i)) * ((a : ℂ) * α) ^ i =
        ∑ i ∈ Finset.range d, (a : ℂ) ^ (d - 1) * ((Int.castRingHom ℂ) (g.coeff i) * α ^ i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      simp only [eq_intCast, Int.cast_mul, Int.cast_pow, mul_pow]
      have hexp : d - 1 - i + i = d - 1 := by omega
      calc (g.coeff i : ℂ) * (a : ℂ) ^ (d - 1 - i) * ((a : ℂ) ^ i * α ^ i)
          = ((a : ℂ) ^ (d - 1 - i) * (a : ℂ) ^ i) * ((g.coeff i : ℂ) * α ^ i) := by ring
        _ = (a : ℂ) ^ (d - 1) * ((g.coeff i : ℂ) * α ^ i) := by rw [← pow_add, hexp]
    change ∑ i ∈ Finset.range d, (a : ℂ) ^ (d - 1) * ((Int.castRingHom ℂ) (g.coeff i) * α ^ i) +
        (a : ℂ) ^ (d - 1) * ((Int.castRingHom ℂ) (g.coeff d) * α ^ d) = 0 at hmul
    rw [hrest, add_comm, ← hlead]; exact hmul
  -- Step 2: `α + t ≠ 0`
  have hαt_ne : α + (t : ℂ) ≠ 0 := by
    intro h
    have hα_eq : α = -((t : ℤ) : ℂ) := by push_cast; exact eq_neg_of_add_eq_zero_left h
    rw [hα_eq] at hg
    have hhom : ((g.eval (-(t : ℤ)) : ℤ) : ℂ) = 0 := by
      have hh := Polynomial.hom_eval₂ g (RingHom.id ℤ) (Int.castRingHom ℂ) (-(t : ℤ))
      change ((g.eval (-(t : ℤ)) : ℤ) : ℂ) = g.eval₂ (Int.castRingHom ℂ) (Int.castRingHom ℂ (-(t : ℤ))) at hh
      rw [hh]; simpa [Polynomial.aeval_def] using hg
    exact ht (Int.cast_eq_zero.mp hhom)
  -- Step 3: `(a^(d-1) * g(-t)) / (α + t)` is a `ℤ`-polynomial in `a * α`
  have hgeom : ∀ m : ℕ, (α ^ m - (-(t : ℂ)) ^ m) =
      (α + (t : ℂ)) * ∑ i ∈ Finset.range m, α ^ i * (-(t : ℂ)) ^ (m - 1 - i) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, show m + 1 - 1 - m = 0 by omega, pow_zero, mul_one, mul_add]
      have hsub : ∑ i ∈ Finset.range m, α ^ i * (-(t : ℂ)) ^ (m + 1 - 1 - i) =
          (-(t : ℂ)) * ∑ i ∈ Finset.range m, α ^ i * (-(t : ℂ)) ^ (m - 1 - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        have : m + 1 - 1 - i = (m - 1 - i) + 1 := by omega
        rw [this, pow_succ]; ring
      rw [hsub, show (α + (t : ℂ)) * (-(t : ℂ) * ∑ i ∈ Finset.range m, α ^ i * (-(t : ℂ)) ^ (m - 1 - i)) =
          (-(t : ℂ)) * ((α + (t : ℂ)) * ∑ i ∈ Finset.range m, α ^ i * (-(t : ℂ)) ^ (m - 1 - i)) by ring, ← ih]
      ring
  have hdiff : ((a : ℂ) ^ (d - 1) * ((g.eval (-(t : ℤ)) : ℤ) : ℂ)) / (α + (t : ℂ)) =
      -(∑ m ∈ Finset.range (d + 1), ∑ i ∈ Finset.range m,
        ((g.coeff m : ℂ) * (a : ℂ) ^ (d - 1 - i) * (-(t : ℂ)) ^ (m - 1 - i)) * ((a : ℂ) * α) ^ i) := by
    have h0 : g.eval₂ (Int.castRingHom ℂ) α = 0 := by simpa [Polynomial.aeval_def] using hg
    have hg_eq : ((g.eval (-(t : ℤ)) : ℤ) : ℂ) =
        -(g.eval₂ (Int.castRingHom ℂ) α - ((g.eval (-(t : ℤ)) : ℤ) : ℂ)) := by rw [h0]; ring
    have hsub_sum : g.eval₂ (Int.castRingHom ℂ) α - ((g.eval (-(t : ℤ)) : ℤ) : ℂ) =
        (α + (t : ℂ)) * ∑ m ∈ Finset.range (d + 1), ∑ i ∈ Finset.range m,
          (g.coeff m : ℂ) * (α ^ i * (-(t : ℂ)) ^ (m - 1 - i)) := by
      rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
      push_cast; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Int.coe_castRingHom]
      rw [← mul_sub, hgeom m, show (g.coeff m : ℂ) * ((α + (t : ℂ)) * ∑ i ∈ Finset.range m, α ^ i * (-(t : ℂ)) ^ (m - 1 - i)) =
          (α + (t : ℂ)) * ((g.coeff m : ℂ) * ∑ i ∈ Finset.range m, α ^ i * (-(t : ℂ)) ^ (m - 1 - i)) by ring]
      congr 1; rw [Finset.mul_sum]
    rw [hg_eq, hsub_sum]
    have hcancel : ((a : ℂ) ^ (d - 1) * -((α + (t : ℂ)) *
        ∑ m ∈ Finset.range (d + 1), ∑ i ∈ Finset.range m,
          (g.coeff m : ℂ) * (α ^ i * (-(t : ℂ)) ^ (m - 1 - i)))) / (α + (t : ℂ)) =
        -((a : ℂ) ^ (d - 1) * ∑ m ∈ Finset.range (d + 1), ∑ i ∈ Finset.range m,
          (g.coeff m : ℂ) * (α ^ i * (-(t : ℂ)) ^ (m - 1 - i))) := by
      field_simp [hαt_ne]
    rw [hcancel]; congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.mp hm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hexp : d - 1 - i + i = d - 1 := by omega
    rw [mul_pow]
    calc (a : ℂ) ^ (d - 1) * ((g.coeff m : ℂ) * (α ^ i * (-(t : ℂ)) ^ (m - 1 - i)))
        = ((a : ℂ) ^ (d - 1 - i) * (a : ℂ) ^ i) *
            ((g.coeff m : ℂ) * (α ^ i * (-(t : ℂ)) ^ (m - 1 - i))) := by rw [← pow_add, hexp]
      _ = (g.coeff m : ℂ) * (a : ℂ) ^ (d - 1 - i) * (-(t : ℂ)) ^ (m - 1 - i) *
            ((a : ℂ) ^ i * α ^ i) := by ring
  have hint_signed : IsIntegral ℤ (((a : ℂ) ^ (d - 1) * ((g.eval (-(t : ℤ)) : ℤ) : ℂ)) / (α + (t : ℂ))) := by
    rw [hdiff]
    refine IsIntegral.neg (IsIntegral.sum _ fun m _ => IsIntegral.sum _ fun i _ => ?_)
    have hc : IsIntegral ℤ ((g.coeff m : ℂ) * (a : ℂ) ^ (d - 1 - i) * (-(t : ℂ)) ^ (m - 1 - i)) :=
      ((isIntegral_algebraMap (x := g.coeff m)).mul
        ((isIntegral_algebraMap (x := a)).pow _)).mul
        (((isIntegral_algebraMap (x := (t : ℤ))).neg).pow _)
    exact hc.mul (ha_int.pow i)
  -- Adjust sign to match `natAbs`
  have hsign : ((a.natAbs ^ (d - 1) * (g.eval (-(t : ℤ))).natAbs : ℕ) : ℂ) =
      ((a : ℂ) ^ (d - 1) * ((g.eval (-(t : ℤ)) : ℤ) : ℂ)) ∨
    ((a.natAbs ^ (d - 1) * (g.eval (-(t : ℤ))).natAbs : ℕ) : ℂ) =
      -((a : ℂ) ^ (d - 1) * ((g.eval (-(t : ℤ)) : ℤ) : ℂ)) := by
    have h1 : ∀ z : ℤ, (z.natAbs : ℂ) = (z : ℂ) ∨ (z.natAbs : ℂ) = -(z : ℂ) := fun z => by
      rcases le_or_gt 0 z with hz | hz
      · left; rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hz]
      · right; rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg hz, Int.cast_neg]
    rcases h1 a with ha_s | ha_s <;> rcases h1 (g.eval (-(t : ℤ))) with hg_s | hg_s
    · left; push_cast; rw [ha_s, hg_s]
    · right; push_cast; rw [ha_s, hg_s]; ring
    · push_cast; rw [ha_s, hg_s]
      by_cases he : Even (d - 1)
      · left; obtain ⟨r, hr⟩ := he; rw [hr, show r + r = 2 * r by omega, neg_eq_neg_one_mul, mul_pow, pow_mul]; norm_num
      · right; obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp he; rw [hr, neg_eq_neg_one_mul, mul_pow, pow_succ, pow_mul]; norm_num
    · push_cast; rw [ha_s, hg_s]
      by_cases he : Even (d - 1)
      · right; obtain ⟨r, hr⟩ := he; rw [hr, show r + r = 2 * r by omega, neg_eq_neg_one_mul, mul_pow, pow_mul]; norm_num
      · left; obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp he; rw [hr, neg_eq_neg_one_mul, mul_pow, pow_succ, pow_mul]; norm_num
  rcases hsign with h | h
  · rw [h]; exact hint_signed
  · rw [h, neg_div]; exact hint_signed.neg

lemma minPoly_eval_neg_ne_zero (α : ℂ) (c t : ℕ) (hc : 0 < c)
    (hint : IsIntegral ℤ ((c : ℂ) * α)) (hα : ∀ r : ℕ, α ≠ -(r : ℂ)) :
    (minpoly ℤ ((c : ℂ) * α)).eval (-((c * t : ℕ) : ℤ)) ≠ 0 := by
  intro hev
  let f := minpoly ℤ ((c : ℂ) * α)
  let fQ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hint_q : IsIntegral ℚ ((c : ℂ) * α) := hint.tower_top
  have hfQ_eq : fQ = minpoly ℚ ((c : ℂ) * α) :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint).symm
  have hfQ_irr : Irreducible fQ := hfQ_eq ▸ minpoly.irreducible hint_q
  have hroot_q : fQ.IsRoot (-((c * t : ℕ) : ℚ)) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    have hh := (Polynomial.hom_eval₂ f (RingHom.id ℤ) (Int.castRingHom ℚ) (-((c * t : ℕ) : ℤ))).symm
    have : f.eval₂ (Int.castRingHom ℚ) (-((c * t : ℕ) : ℚ)) = ((f.eval (-((c * t : ℕ) : ℤ)) : ℤ) : ℚ) := by
      simpa [Polynomial.eval₂_id] using hh
    rw [this, hev]; simp
  have hdvd : (X - C (-((c * t : ℕ) : ℚ))) ∣ fQ := Polynomial.dvd_iff_isRoot.mpr hroot_q
  have hmon_lin : (X - C (-((c * t : ℕ) : ℚ))).Monic := Polynomial.monic_X_sub_C _
  have hdeg1 : fQ.natDegree = 1 := by
    obtain ⟨q, hq⟩ := hdvd
    rcases hfQ_irr.isUnit_or_isUnit hq with hu | hu
    · exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by rw [Polynomial.natDegree_X_sub_C]; omega)
    · have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [hq, Polynomial.natDegree_mul hmon_lin.ne_zero hu.ne_zero, hq0, add_zero, Polynomial.natDegree_X_sub_C]
  have hfQ_eq_lin : fQ = X - C (-((c * t : ℕ) : ℚ)) := by
    obtain ⟨q, hq⟩ := hdvd
    have hmon_fQ : fQ.Monic := hfQ_eq ▸ minpoly.monic hint_q
    have hmon_q : q.Monic := hmon_lin.of_mul_monic_left (hq ▸ hmon_fQ)
    have hq0 : q.natDegree = 0 := by
      have := Polynomial.natDegree_mul hmon_lin.ne_zero hmon_q.ne_zero
      rw [← hq, hdeg1, Polynomial.natDegree_X_sub_C] at this; omega
    have hq1 : q = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, show q.coeff 0 = 1 by
        have := hmon_q.leadingCoeff; rwa [Polynomial.leadingCoeff, hq0] at this, map_one]
    rw [hq, hq1, mul_one]
  have hroot_c : Polynomial.aeval ((c : ℂ) * α) fQ = 0 := hfQ_eq ▸ minpoly.aeval ℚ _
  rw [hfQ_eq_lin, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hroot_c
  push_cast at hroot_c
  have hzero : (c : ℂ) * (α + (t : ℂ)) = 0 := by linear_combination hroot_c
  have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  exact hα t (eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hzero).resolve_left hc_ne))

lemma minPoly_step_isIntegral (α : ℂ) (c t : ℕ) (_hc : 0 < c)
    (hint : IsIntegral ℤ ((c : ℂ) * α)) (hα : ∀ r : ℕ, α ≠ -(r : ℂ)) :
    IsIntegral ℤ ((((minpoly ℤ ((c : ℂ) * α)).eval (-((c * t : ℕ) : ℤ))).natAbs : ℕ) /
      (α + (t : ℂ))) := by
  let f := minpoly ℤ ((c : ℂ) * α)
  have hf_root : f.eval₂ (Int.castRingHom ℂ) ((c : ℂ) * α) = 0 := by
    simpa [Polynomial.aeval_def] using minpoly.aeval ℤ ((c : ℂ) * α)
  have hαt_ne : α + (t : ℂ) ≠ 0 := fun h => hα t (eq_neg_of_add_eq_zero_left h)
  have hgeom : ∀ m : ℕ, (((c : ℂ) * α) ^ m - (-((c * t : ℕ) : ℂ)) ^ m) =
      (c : ℂ) * (α + (t : ℂ)) * ∑ i ∈ Finset.range m, ((c : ℂ) * α) ^ i * (-((c * t : ℕ) : ℂ)) ^ (m - 1 - i) :=
    fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, show m + 1 - 1 - m = 0 by omega, pow_zero, mul_one, mul_add]
        have hsub : ∑ i ∈ Finset.range m, ((c : ℂ) * α) ^ i * (-((c * t : ℕ) : ℂ)) ^ (m + 1 - 1 - i) =
            (-((c * t : ℕ) : ℂ)) * ∑ i ∈ Finset.range m, ((c : ℂ) * α) ^ i * (-((c * t : ℕ) : ℂ)) ^ (m - 1 - i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have : m + 1 - 1 - i = (m - 1 - i) + 1 := by have := Finset.mem_range.mp hi; omega
          rw [this, pow_succ]; ring
        rw [hsub, show (c : ℂ) * (α + (t : ℂ)) *
              (-((c * t : ℕ) : ℂ) * ∑ i ∈ Finset.range m, ((c : ℂ) * α) ^ i * (-((c * t : ℕ) : ℂ)) ^ (m - 1 - i)) =
            (-((c * t : ℕ) : ℂ)) * ((c : ℂ) * (α + (t : ℂ)) *
              ∑ i ∈ Finset.range m, ((c : ℂ) * α) ^ i * (-((c * t : ℕ) : ℂ)) ^ (m - 1 - i)) by ring, ← ih]
        push_cast; ring
  have hval : ((f.eval (-((c * t : ℕ) : ℤ)) : ℤ) : ℂ) / (α + (t : ℂ)) =
      -(∑ m ∈ Finset.range (f.natDegree + 1), ∑ i ∈ Finset.range m,
        ((c : ℂ) * (f.coeff m : ℂ) * (-((c * t : ℕ) : ℂ)) ^ (m - 1 - i)) * ((c : ℂ) * α) ^ i) := by
    have hdiff : ((f.eval (-((c * t : ℕ) : ℤ)) : ℤ) : ℂ) =
        -(f.eval₂ (Int.castRingHom ℂ) ((c : ℂ) * α) - ((f.eval (-((c * t : ℕ) : ℤ)) : ℤ) : ℂ)) := by
      rw [hf_root]; ring
    have hsub_s : f.eval₂ (Int.castRingHom ℂ) ((c : ℂ) * α) - ((f.eval (-((c * t : ℕ) : ℤ)) : ℤ) : ℂ) =
        (α + (t : ℂ)) * ∑ m ∈ Finset.range (f.natDegree + 1), ∑ i ∈ Finset.range m,
          ((c : ℂ) * (f.coeff m : ℂ) * (-((c * t : ℕ) : ℂ)) ^ (m - 1 - i)) * ((c : ℂ) * α) ^ i := by
      rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
      push_cast; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Int.coe_castRingHom]
      rw [← mul_sub, show (-((c : ℂ) * (t : ℂ))) = -((c * t : ℕ) : ℂ) by push_cast; ring, hgeom m]
      rw [show (f.coeff m : ℂ) * ((c : ℂ) * (α + (t : ℂ)) *
          ∑ i ∈ Finset.range m, ((c : ℂ) * α) ^ i * (-((c * t : ℕ) : ℂ)) ^ (m - 1 - i)) =
          (α + (t : ℂ)) * ((c : ℂ) * (f.coeff m : ℂ) *
          ∑ i ∈ Finset.range m, ((c : ℂ) * α) ^ i * (-((c * t : ℕ) : ℂ)) ^ (m - 1 - i)) by ring]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [hdiff, hsub_s]; field_simp [hαt_ne]
  have hint_s : IsIntegral ℤ (((f.eval (-((c * t : ℕ) : ℤ)) : ℤ) : ℂ) / (α + (t : ℂ))) := by
    rw [hval]
    refine IsIntegral.neg (IsIntegral.sum _ fun m _ => IsIntegral.sum _ fun i _ => ?_)
    have hc_i : IsIntegral ℤ ((c : ℂ) * (f.coeff m : ℂ) * (-((c * t : ℕ) : ℂ)) ^ (m - 1 - i)) :=
      (((isIntegral_algebraMap (x := (c : ℤ))).mul
        (isIntegral_algebraMap (x := f.coeff m))).mul
        (((isIntegral_algebraMap (x := ((c * t : ℕ) : ℤ))).neg).pow _))
    exact hc_i.mul (hint.pow i)
  rcases le_or_gt 0 (f.eval (-((c * t : ℕ) : ℤ))) with h | h
  · have : ((f.eval (-((c * t : ℕ) : ℤ))).natAbs : ℂ) = ((f.eval (-((c * t : ℕ) : ℤ)) : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg h]
    rw [this]; exact hint_s
  · have : ((f.eval (-((c * t : ℕ) : ℤ))).natAbs : ℂ) = -((f.eval (-((c * t : ℕ) : ℤ)) : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg h, Int.cast_neg]
    rw [this, neg_div]; exact hint_s.neg

lemma part3_bound (α : ℂ) (c n k : ℕ) (_hα_alg : IsAlgebraic ℚ α) (hα : ∀ r : ℕ, α ≠ -(r : ℂ))
    (hc : 0 < c) (hint : IsIntegral ℤ ((c : ℂ) * α)) :
    0 < minPolyBound α c n k ∧ IsPochhammerDenom α n k (minPolyBound α c n k) ∧
    (∀ m₀ : ℕ, (∀ m : ℕ, IsPochhammerDenom α n k m ↔ 0 < m ∧ m₀ ∣ m) →
      m₀ ∣ minPolyBound α c n k ∧ m₀ ≤ minPolyBound α c n k) := by
  let d : ℕ → ℕ := fun t => ((minpoly ℤ ((c : ℂ) * α)).eval (-((c * t : ℕ) : ℤ))).natAbs
  have hd_pos : ∀ t : ℕ, 0 < d t := fun t =>
    Int.natAbs_pos.mpr (minPoly_eval_neg_ne_zero α c t hc hint hα)
  have hM_pos : 0 < minPolyBound α c n k := by
    refine Nat.pos_of_ne_zero fun h => ?_
    obtain ⟨j, _, hj⟩ := Finset.lcm_eq_zero_iff.mp h
    have : 0 < (∏ t ∈ Finset.range (n - j), d t) ^ j :=
      pow_pos (Finset.prod_pos fun t _ => hd_pos t) j
    exact this.ne' hj
  have hvalid : IsPochhammerDenom α n k (minPolyBound α c n k) := by
    refine ⟨hM_pos, fun j hj => ⟨denom_mem_adjoin α n j _, ?_⟩⟩
    have hdvd : (∏ t ∈ Finset.range (n - j), d t) ^ j ∣ minPolyBound α c n k := Finset.dvd_lcm hj
    obtain ⟨q, hq⟩ := hdvd
    have hprod_int : IsIntegral ℤ
        (((∏ t ∈ Finset.range (n - j), d t : ℕ) : ℂ) / pochhammerVal α (n - j)) := by
      have heq : ((∏ t ∈ Finset.range (n - j), d t : ℕ) : ℂ) / pochhammerVal α (n - j) =
          ∏ t ∈ Finset.range (n - j), ((d t : ℂ) / (α + (t : ℂ))) := by
        unfold pochhammerVal; push_cast; rw [Finset.prod_div_distrib]
      rw [heq]
      exact IsIntegral.prod _ fun t _ => minPoly_step_isIntegral α c t hc hint hα
    have hpow_int : IsIntegral ℤ
        ((((∏ t ∈ Finset.range (n - j), d t) ^ j : ℕ) : ℂ) / (pochhammerVal α (n - j)) ^ j) := by
      rw [Nat.cast_pow, ← div_pow]; exact hprod_int.pow j
    rw [hq, Nat.cast_mul, mul_div_right_comm]
    exact hpow_int.mul (isIntegral_algebraMap (x := (q : ℤ)))
  refine ⟨hM_pos, hvalid, fun m₀ hm₀ => ?_⟩
  have hdvd : m₀ ∣ minPolyBound α c n k := ((hm₀ _).mp hvalid).2
  exact ⟨hdvd, Nat.le_of_dvd hM_pos hdvd⟩

lemma part4_poly_bound (α : ℂ) (g : Polynomial ℤ) (n k : ℕ)
    (_hα_alg : IsAlgebraic ℚ α) (_hα : ∀ r : ℕ, α ≠ -(r : ℂ))
    (hg_ne : g ≠ 0) (hg_root : Polynomial.aeval α g = 0)
    (hg_nz : ∀ t ∈ Finset.range n, g.eval (-(t : ℤ)) ≠ 0) :
    0 < polyBound g n k ∧ IsPochhammerDenom α n k (polyBound g n k) ∧
    (∀ m₀ : ℕ, (∀ m : ℕ, IsPochhammerDenom α n k m ↔ 0 < m ∧ m₀ ∣ m) →
      m₀ ∣ polyBound g n k ∧ m₀ ≤ polyBound g n k) := by
  let d : ℕ → ℕ := fun t => g.leadingCoeff.natAbs ^ (g.natDegree - 1) * (g.eval (-(t : ℤ))).natAbs
  have ha_pos : 0 < g.leadingCoeff.natAbs :=
    Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hg_ne)
  have hd_pos : ∀ t ∈ Finset.range n, 0 < d t := fun t ht =>
    mul_pos (pow_pos ha_pos _) (Int.natAbs_pos.mpr (hg_nz t ht))
  have hM_pos : 0 < polyBound g n k := by
    refine Nat.pos_of_ne_zero fun h => ?_
    obtain ⟨j, _, hj⟩ := Finset.lcm_eq_zero_iff.mp h
    have : 0 < (∏ t ∈ Finset.range (n - j), d t) ^ j :=
      pow_pos (Finset.prod_pos fun t ht => hd_pos t (Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega))) j
    exact this.ne' hj
  have hvalid : IsPochhammerDenom α n k (polyBound g n k) := by
    refine ⟨hM_pos, fun j hj => ⟨denom_mem_adjoin α n j _, ?_⟩⟩
    have hdvd : (∏ t ∈ Finset.range (n - j), d t) ^ j ∣ polyBound g n k := Finset.dvd_lcm hj
    obtain ⟨q, hq⟩ := hdvd
    have hprod_int : IsIntegral ℤ
        (((∏ t ∈ Finset.range (n - j), d t : ℕ) : ℂ) / pochhammerVal α (n - j)) := by
      have heq : ((∏ t ∈ Finset.range (n - j), d t : ℕ) : ℂ) / pochhammerVal α (n - j) =
          ∏ t ∈ Finset.range (n - j), ((d t : ℂ) / (α + (t : ℂ))) := by
        unfold pochhammerVal; push_cast; rw [Finset.prod_div_distrib]
      rw [heq]
      exact IsIntegral.prod _ fun t ht =>
        poly_div_isIntegral α g t hg_root (hg_nz t (Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega)))
    have hpow_int : IsIntegral ℤ
        ((((∏ t ∈ Finset.range (n - j), d t) ^ j : ℕ) : ℂ) / (pochhammerVal α (n - j)) ^ j) := by
      rw [Nat.cast_pow, ← div_pow]; exact hprod_int.pow j
    rw [hq, Nat.cast_mul, mul_div_right_comm]
    exact hpow_int.mul (isIntegral_algebraMap (x := (q : ℤ)))
  refine ⟨hM_pos, hvalid, fun m₀ hm₀ => ?_⟩
  have hdvd : m₀ ∣ polyBound g n k := ((hm₀ _).mp hvalid).2
  exact ⟨hdvd, Nat.le_of_dvd hM_pos hdvd⟩

lemma part2_optimal (α : ℂ) (n k : ℕ) (hα_alg : IsAlgebraic ℚ α) (hα : ∀ r : ℕ, α ≠ -(r : ℂ)) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m : ℕ, IsPochhammerDenom α n k m ↔ 0 < m ∧ m₀ ∣ m := by
  classical
  have hex : ∃ m : ℕ, IsPochhammerDenom α n k m := by
    obtain ⟨c, hc, hint⟩ := exists_clearing_nat α hα_alg
    exact ⟨minPolyBound α c n k, (part3_bound α c n k hα_alg hα hc hint).2.1⟩
  let m₀ := Nat.find hex
  have hm₀_spec : IsPochhammerDenom α n k m₀ := Nat.find_spec hex
  have hm₀_pos : 0 < m₀ := hm₀_spec.1
  refine ⟨m₀, hm₀_pos, fun m => ?_⟩
  constructor
  · intro hm
    refine ⟨hm.1, ?_⟩
    have hgcd_pos : 0 < Nat.gcd m₀ m := Nat.gcd_pos_of_pos_left m hm₀_pos
    have hgcd_valid : IsPochhammerDenom α n k (Nat.gcd m₀ m) := by
      refine ⟨hgcd_pos, fun j hj => ⟨denom_mem_adjoin α n j _, ?_⟩⟩
      have hz := (Nat.gcd_eq_gcd_ab m₀ m : (Nat.gcd m₀ m : ℤ) =
        (m₀ : ℤ) * Nat.gcdA m₀ m + (m : ℤ) * Nat.gcdB m₀ m)
      have hcast : ((Nat.gcd m₀ m : ℕ) : ℂ) =
          (Nat.gcdA m₀ m : ℂ) * (m₀ : ℂ) + (Nat.gcdB m₀ m : ℂ) * (m : ℂ) := by
        have : ((Nat.gcd m₀ m : ℤ) : ℂ) = ((m₀ : ℤ) * Nat.gcdA m₀ m + (m : ℤ) * Nat.gcdB m₀ m : ℤ) := by
          exact_mod_cast hz
        push_cast at this; linear_combination this
      rw [hcast, add_div, mul_div_assoc, mul_div_assoc]
      exact ((isIntegral_algebraMap (x := Nat.gcdA m₀ m)).mul (hm₀_spec.2 j hj).2).add
        ((isIntegral_algebraMap (x := Nat.gcdB m₀ m)).mul (hm.2 j hj).2)
    have hle : m₀ ≤ Nat.gcd m₀ m := Nat.find_min' hex hgcd_valid
    have hle' : Nat.gcd m₀ m ≤ m₀ := Nat.gcd_le_left m hm₀_pos
    have heq : Nat.gcd m₀ m = m₀ := le_antisymm hle' hle
    exact heq ▸ Nat.gcd_dvd_right m₀ m
  · rintro ⟨hm_pos, q, rfl⟩
    refine ⟨hm_pos, fun j hj => ⟨denom_mem_adjoin α n j _, ?_⟩⟩
    push_cast; rw [mul_div_right_comm]
    exact (hm₀_spec.2 j hj).2.mul (isIntegral_algebraMap (x := (q : ℤ)))

/-! ### Part 5 & 6: Exact rational formula and `alpha = 1` valuation theory -/

lemma isIntegral_rat_cast_iff (r : ℚ) : IsIntegral ℤ (r : ℂ) ↔ ∃ z : ℤ, (z : ℚ) = r := by
  have hiff : IsIntegral ℤ (r : ℂ) ↔ IsIntegral ℤ r := by
    have hinj : Function.Injective (algebraMap ℚ ℂ) := (algebraMap ℚ ℂ).injective
    have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ :=
      Subsingleton.elim _ _
    constructor
    · intro ⟨p, hp_mon, hp_eval⟩
      refine ⟨p, hp_mon, hinj ?_⟩
      rw [map_zero, Polynomial.hom_eval₂, hcomp]
      exact hp_eval
    · intro ⟨p, hp_mon, hp_eval⟩
      refine ⟨p, hp_mon, ?_⟩
      have := congrArg (algebraMap ℚ ℂ) hp_eval
      rw [map_zero, Polynomial.hom_eval₂, hcomp] at this
      exact this
  rw [hiff]
  exact IsIntegrallyClosed.isIntegral_iff

lemma int_natAbs_prod (s : Finset ℕ) (f : ℕ → ℤ) :
    (∏ t ∈ s, f t).natAbs = ∏ t ∈ s, (f t).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.prod_insert ha, Int.natAbs_mul, ih]

lemma part5_rat (p : ℤ) (q n k : ℕ) (hq : 0 < q) (hcop : Int.gcd p (q : ℤ) = 1)
    (hα : ∀ r : ℕ, (p : ℂ) / (q : ℂ) ≠ -(r : ℂ)) :
    0 < ratDenom p q n k ∧
    ∀ m : ℕ, IsPochhammerDenom ((p : ℂ) / (q : ℂ)) n k m ↔ 0 < m ∧ ratDenom p q n k ∣ m := by
  have hne : ∀ t : ℕ, p + (q : ℤ) * (t : ℤ) ≠ 0 := fun t h => by
    have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have hc : (p : ℂ) + (q : ℂ) * (t : ℂ) = 0 := by exact_mod_cast h
    apply hα t; field_simp [hq_ne]; linear_combination hc
  have hpos : 0 < ratDenom p q n k := by
    refine Nat.pos_of_ne_zero fun h => ?_
    obtain ⟨j, _, hj⟩ := Finset.lcm_eq_zero_iff.mp h
    have : 0 < (∏ t ∈ Finset.range (n - j), (p + (q : ℤ) * (t : ℤ)).natAbs) ^ j :=
      pow_pos (Finset.prod_pos fun t _ => Int.natAbs_pos.mpr (hne t)) j
    exact this.ne' hj
  refine ⟨hpos, fun m => ?_⟩
  have hterm : ∀ j : ℕ,
      IsIntegral ℤ ((m : ℂ) / (pochhammerVal ((p : ℂ) / (q : ℂ)) (n - j)) ^ j) ↔
        (∏ t ∈ Finset.range (n - j), (p + (q : ℤ) * (t : ℤ)).natAbs) ^ j ∣ m := by
    intro j
    set P_z : ℤ := ∏ t ∈ Finset.range (n - j), (p + (q : ℤ) * (t : ℤ))
    set P_n : ℕ := ∏ t ∈ Finset.range (n - j), (p + (q : ℤ) * (t : ℤ)).natAbs
    have hP_abs : P_z.natAbs = P_n := int_natAbs_prod _ _
    have hP_ne : P_z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ => hne t
    have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have hpval : pochhammerVal ((p : ℂ) / (q : ℂ)) (n - j) = (P_z : ℂ) / (q : ℂ) ^ (n - j) := by
      unfold pochhammerVal; dsimp only [P_z]; push_cast
      have heq1 : (∏ i ∈ Finset.range (n - j), ((p : ℂ) / (q : ℂ) + (i : ℂ))) =
          ∏ i ∈ Finset.range (n - j), (((p : ℂ) + (q : ℂ) * (i : ℂ)) / (q : ℂ)) :=
        Finset.prod_congr rfl fun t _ => by field_simp [hq_ne]
      rw [heq1, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    have hrat_eq : (m : ℂ) / (pochhammerVal ((p : ℂ) / (q : ℂ)) (n - j)) ^ j =
        ((((m : ℚ) * (q : ℚ) ^ ((n - j) * j)) / ((P_z : ℚ) ^ j) : ℚ) : ℂ) := by
      rw [hpval, div_pow, ← pow_mul]
      have hPz_ne : (P_z : ℂ) ≠ 0 := by exact_mod_cast hP_ne
      push_cast; field_simp [hq_ne, hPz_ne]
    rw [hrat_eq, isIntegral_rat_cast_iff]
    have hcop_P : Nat.Coprime (P_n ^ j) (q ^ ((n - j) * j)) := by
      refine Nat.Coprime.pow j ((n - j) * j) ?_
      refine Nat.Coprime.prod_left fun t _ => ?_
      have hc1 : Int.gcd (p + (q : ℤ) * (t : ℤ)) (q : ℤ) = 1 := by
        rw [Int.gcd_comm, show p + (q : ℤ) * (t : ℤ) = p + (t : ℤ) * (q : ℤ) by ring,
          Int.gcd_add_mul_right_right, Int.gcd_comm]
        exact hcop
      simpa [Int.gcd] using hc1
    constructor
    · rintro ⟨z, hz⟩
      have hPzq_ne : (P_z : ℚ) ^ j ≠ 0 := by exact_mod_cast pow_ne_zero j hP_ne
      have hmul : z * P_z ^ j = (m : ℤ) * (q : ℤ) ^ ((n - j) * j) := by
        have : (z : ℚ) * (P_z : ℚ) ^ j = (m : ℚ) * (q : ℚ) ^ ((n - j) * j) := by
          field_simp [hPzq_ne] at hz; linarith
        exact_mod_cast this
      have hdvd_i : P_z ^ j ∣ (m : ℤ) * (q : ℤ) ^ ((n - j) * j) := ⟨z, by linarith⟩
      have hdvd_n : P_n ^ j ∣ m * q ^ ((n - j) * j) := by
        rw [← hP_abs]
        have := Int.natAbs_dvd_natAbs.mpr hdvd_i
        simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] using this
      exact hcop_P.dvd_of_dvd_mul_right hdvd_n
    · rintro ⟨w, hw⟩
      have hPzq_ne : (P_z : ℚ) ^ j ≠ 0 := by exact_mod_cast pow_ne_zero j hP_ne
      have hsign : (P_z : ℤ) ^ j = (P_n : ℤ) ^ j ∨ (P_z : ℤ) ^ j = -((P_n : ℤ) ^ j) := by
        rcases Int.natAbs_eq P_z with h | h
        · left; rw [hP_abs.symm, ← h]
        · rw [hP_abs.symm]
          by_cases he : Even j
          · left; obtain ⟨r, hr⟩ := he; rw [h, hr, show r + r = 2 * r by omega, neg_eq_neg_one_mul, mul_pow, pow_mul]; norm_num
          · right; obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp he; rw [h, hr, neg_eq_neg_one_mul, mul_pow, pow_succ, pow_mul]; norm_num
      rcases hsign with hs | hs
      · refine ⟨(w : ℤ) * (q : ℤ) ^ ((n - j) * j), ?_⟩
        field_simp [hPzq_ne]
        have : (w : ℤ) * (q : ℤ) ^ ((n - j) * j) * P_z ^ j = (m : ℤ) * (q : ℤ) ^ ((n - j) * j) := by
          rw [hs, hw]; push_cast; ring
        exact_mod_cast this
      · refine ⟨-((w : ℤ) * (q : ℤ) ^ ((n - j) * j)), ?_⟩
        field_simp [hPzq_ne]
        have : -((w : ℤ) * (q : ℤ) ^ ((n - j) * j)) * P_z ^ j = (m : ℤ) * (q : ℤ) ^ ((n - j) * j) := by
          rw [hs, hw]; push_cast; ring
        exact_mod_cast this
  constructor
  · intro hm
    refine ⟨hm.1, ?_⟩
    rw [ratDenom, Finset.lcm_dvd_iff]
    intro j hj
    exact (hterm j).mp (hm.2 j hj).2
  · rintro ⟨hm_pos, hdvd⟩
    refine ⟨hm_pos, fun j hj => ⟨denom_mem_adjoin _ n j m, (hterm j).mpr ?_⟩⟩
    unfold ratDenom at hdvd
    exact dvd_trans (Finset.dvd_lcm (f := fun j => (∏ t ∈ Finset.range (n - j), (p + (q : ℤ) * (t : ℤ)).natAbs) ^ j) hj) hdvd

lemma finset_lcm_factorization (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ s, f x ≠ 0) (p : ℕ) :
    (s.lcm f).factorization p = s.sup (fun x => (f x).factorization p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_ne : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs_ne : s.lcm f ≠ 0 := fun h => by
      obtain ⟨x, hx, hfx⟩ := Finset.lcm_eq_zero_iff.mp h
      exact hf x (Finset.mem_insert_of_mem hx) hfx
    rw [Finset.lcm_insert, Finset.sup_insert]
    change (Nat.lcm (f a) (s.lcm f)).factorization p = _
    rw [Nat.factorization_lcm ha_ne hs_ne,
      Finsupp.sup_apply, ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

lemma nat_mul_sup_le (s : Finset ℕ) (f : ℕ → ℕ) (a b : ℕ) (h : ∀ j ∈ s, a * f j ≤ b) :
    a * s.sup f ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s _ ih =>
    rw [Finset.sup_insert, mul_max_of_nonneg _ _ (Nat.zero_le a)]
    exact max_le (h x (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma part6_one (n k : ℕ) :
    0 < oneDenom n k ∧
    (∀ m : ℕ, IsPochhammerDenom (1 : ℂ) n k m ↔ 0 < m ∧ oneDenom n k ∣ m) ∧
    oneDenom n k ∣ (n.factorial) ^ k ∧
    (∀ p : ℕ, p.Prime →
      (oneDenom n k).factorization p =
        (Finset.range (k + 1)).sup (fun j => j * (n - j).factorial.factorization p) ∧
      4 * (p - 1) * (oneDenom n k).factorization p ≤ n ^ 2 ∧
      (∀ r : ℕ, r.factorial.factorization p =
        ∑ e ∈ Finset.Ico 1 (Nat.log p r + 1), r / p ^ e)) ∧
    (k = 1 → 1 ≤ n → oneDenom n k = (n - 1).factorial) := by
  have heq_rat : oneDenom n k = ratDenom 1 1 n k := by
    unfold oneDenom ratDenom
    refine Finset.lcm_congr rfl fun j _ => ?_
    congr 1
    have heq_p : (∏ t ∈ Finset.range (n - j), ((1 : ℤ) + ((1 : ℕ) : ℤ) * (t : ℤ)).natAbs) =
        ∏ t ∈ Finset.range (n - j), (t + 1) :=
      Finset.prod_congr rfl fun t _ => by simp only [Nat.cast_one, one_mul]; omega
    rw [heq_p]
    exact (Finset.prod_range_add_one_eq_factorial (n - j)).symm
  have h5 := part5_rat 1 1 n k one_pos (by decide) (fun r h => by
    simp only [Int.cast_one, Nat.cast_one, div_one] at h
    have : (1 : ℝ) = -(r : ℝ) := by exact_mod_cast h
    linarith [Nat.cast_nonneg (α := ℝ) r])
  have hpos : 0 < oneDenom n k := heq_rat ▸ h5.1
  have hiff : ∀ m : ℕ, IsPochhammerDenom (1 : ℂ) n k m ↔ 0 < m ∧ oneDenom n k ∣ m := fun m => by
    rw [heq_rat]; simpa using h5.2 m
  have hdvd_fac : oneDenom n k ∣ (n.factorial) ^ k := by
    rw [oneDenom, Finset.lcm_dvd_iff]
    intro j hj
    have hj' : j ≤ k := by have := Finset.mem_range.mp hj; omega
    exact dvd_trans (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial (Nat.sub_le n j)) j)
      (pow_dvd_pow n.factorial hj')
  have hprimes : ∀ p : ℕ, p.Prime →
      (oneDenom n k).factorization p =
        (Finset.range (k + 1)).sup (fun j => j * (n - j).factorial.factorization p) ∧
      4 * (p - 1) * (oneDenom n k).factorization p ≤ n ^ 2 ∧
      (∀ r : ℕ, r.factorial.factorization p =
        ∑ e ∈ Finset.Ico 1 (Nat.log p r + 1), r / p ^ e) := by
    intro p hp
    have hval : (oneDenom n k).factorization p =
        (Finset.range (k + 1)).sup (fun j => j * (n - j).factorial.factorization p) := by
      rw [oneDenom, finset_lcm_factorization _ _ (fun j _ => pow_ne_zero j (Nat.factorial_ne_zero _))]
      refine Finset.sup_congr rfl fun j _ => ?_
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hleg : ∀ r : ℕ, r.factorial.factorization p =
        ∑ e ∈ Finset.Ico 1 (Nat.log p r + 1), r / p ^ e := fun r => by
      have : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_def _ hp, padicValNat_factorial (b := Nat.log p r + 1) (by omega)]
    have hquad : 4 * (p - 1) * (oneDenom n k).factorization p ≤ n ^ 2 := by
      rw [hval]
      refine nat_mul_sup_le _ _ _ _ fun j _ => ?_
      have hsub : (p - 1) * (n - j).factorial.factorization p ≤ n - j := by
        set r := n - j
        rw [hleg r]
        have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have hgeom : (p - 1 : ℝ) * ∑ e ∈ Finset.Ico 1 (Nat.log p r + 1), ((r / p ^ e : ℕ) : ℝ) ≤ (r : ℝ) := by
          have hle1 : ∑ e ∈ Finset.Ico 1 (Nat.log p r + 1), ((r / p ^ e : ℕ) : ℝ) ≤
              ∑ e ∈ Finset.Ico 1 (Nat.log p r + 1), (r : ℝ) * ((p : ℝ)⁻¹) ^ e := by
            refine Finset.sum_le_sum fun e _ => ?_
            have hmul_le : ((r / p ^ e : ℕ) : ℝ) * (p : ℝ) ^ e ≤ (r : ℝ) := by
              exact_mod_cast Nat.div_mul_le_self r (p ^ e)
            rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp0 e)]
            exact hmul_le
          have hsum_eq : ∑ e ∈ Finset.Ico 1 (Nat.log p r + 1), ((p : ℝ)⁻¹) ^ e =
              (p : ℝ)⁻¹ * ∑ e ∈ Finset.range (Nat.log p r), ((p : ℝ)⁻¹) ^ e := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun e _ => e - 1)
              (fun e he => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp he; omega))
              (fun a ha b hb h => by have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
              (fun i hi => ⟨i + 1, Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hi; omega), by omega⟩)
              (fun e he => by
                have := Finset.mem_Ico.mp he
                conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ'])
          have hgs : ((p : ℝ) - 1) * ((p : ℝ)⁻¹ * ∑ e ∈ Finset.range (Nat.log p r), ((p : ℝ)⁻¹) ^ e) =
              1 - ((p : ℝ)⁻¹) ^ (Nat.log p r) := by
            rw [geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ hp_gt))]
            field_simp [hp0.ne', (show (1 : ℝ) - (p : ℝ) ≠ 0 by linarith)]
            ring
          calc ((p : ℝ) - 1) * ∑ e ∈ Finset.Ico 1 (Nat.log p r + 1), ((r / p ^ e : ℕ) : ℝ)
              ≤ ((p : ℝ) - 1) * ∑ e ∈ Finset.Ico 1 (Nat.log p r + 1), (r : ℝ) * ((p : ℝ)⁻¹) ^ e :=
                mul_le_mul_of_nonneg_left hle1 hp1.le
            _ = (r : ℝ) * (((p : ℝ) - 1) * ((p : ℝ)⁻¹ * ∑ e ∈ Finset.range (Nat.log p r), ((p : ℝ)⁻¹) ^ e)) := by
                rw [← Finset.mul_sum, hsum_eq]; ring
            _ = (r : ℝ) * (1 - ((p : ℝ)⁻¹) ^ (Nat.log p r)) := by rw [hgs]
            _ ≤ (r : ℝ) * 1 := by
                refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r)
                linarith [pow_nonneg (inv_nonneg.mpr hp0.le) (Nat.log p r)]
            _ = (r : ℝ) := mul_one _
        have hcast : (((p - 1) * ∑ e ∈ Finset.Ico 1 (Nat.log p r + 1), r / p ^ e : ℕ) : ℝ) ≤ (r : ℝ) := by
          push_cast [Nat.cast_sub hp.one_lt.le]; exact hgeom
        exact_mod_cast hcast
      have hamgm : 4 * j * (n - j) ≤ n ^ 2 := by
        by_cases hj : j ≤ n
        · have : 0 ≤ ((n : ℤ) - 2 * (j : ℤ)) ^ 2 := sq_nonneg _
          zify [hj] at this ⊢; linarith
        · simp [Nat.sub_eq_zero_of_le (by omega : n ≤ j)]
      calc 4 * (p - 1) * (j * (n - j).factorial.factorization p)
          = 4 * j * ((p - 1) * (n - j).factorial.factorization p) := by ring
        _ ≤ 4 * j * (n - j) := Nat.mul_le_mul_left _ hsub
        _ ≤ n ^ 2 := hamgm
    exact ⟨hval, hquad, hleg⟩
  have hk1 : k = 1 → 1 ≤ n → oneDenom n k = (n - 1).factorial := by
    intro hk _; subst hk
    unfold oneDenom
    rw [show Finset.range (1 + 1) = {0, 1} by decide]
    simp
  exact ⟨hpos, hiff, hdvd_fac, hprimes, hk1⟩

/-! ### Part 7: Sharpness and strictness witnesses -/

lemma part7_witnesses :
    oneDenom 4 2 = 12 ∧ 12 < (Nat.factorial 4) ^ 2 ∧
    (∀ m : ℕ, IsPochhammerDenom ((Real.sqrt 2 : ℝ) : ℂ) 3 2 m ↔ 0 < m ∧ 2 ∣ m) ∧
    minPolyBound ((Real.sqrt 2 : ℝ) : ℂ) 1 3 2 = 4 ∧ 2 < 4 := by
  have h1 : oneDenom 4 2 = 12 := by decide
  have h2 : 12 < (Nat.factorial 4) ^ 2 := by decide
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hs_sq : s ^ 2 = 2 := by
    dsimp only [s]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hs_int : IsIntegral ℤ s :=
    ⟨X ^ 2 - C 2, by monicity!, by simp [hs_sq]⟩
  have hs_irr : Irrational (Real.sqrt 2) := irrational_sqrt_two
  have hs_minpoly : minpoly ℤ s = X ^ 2 - C 2 := by
    have hmon : (X ^ 2 - C (2 : ℤ)).Monic := by monicity!
    have hev : Polynomial.aeval s (X ^ 2 - C (2 : ℤ)) = 0 := by simp [hs_sq, map_ofNat]
    have hdvd : minpoly ℤ s ∣ X ^ 2 - C 2 := minpoly.isIntegrallyClosed_dvd hs_int hev
    have hdeg_ge : 2 ≤ (minpoly ℤ s).natDegree := by
      by_contra hlt
      push Not at hlt
      have hmin_mon : (minpoly ℤ s).Monic := minpoly.monic hs_int
      have hmin_ev : Polynomial.aeval s (minpoly ℤ s) = 0 := minpoly.aeval ℤ s
      interval_cases hd : (minpoly ℤ s).natDegree
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hd, show (minpoly ℤ s).coeff 0 = 1 by
          have := hmin_mon.leadingCoeff; rwa [Polynomial.leadingCoeff, hd] at this] at hmin_ev
        simp at hmin_ev
      · have hlin : minpoly ℤ s = X + C ((minpoly ℤ s).coeff 0) := by
          ext i
          cases i with
          | zero => simp
          | succ i =>
            cases i with
            | zero =>
              have := hmin_mon.leadingCoeff
              rw [Polynomial.leadingCoeff, hd] at this
              rw [this, Polynomial.coeff_add, Polynomial.coeff_X_one,
                Polynomial.coeff_C_of_ne_zero (by omega : 1 ≠ 0), add_zero]
            | succ i =>
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (minpoly ℤ s).natDegree < i + 2),
                Polynomial.coeff_add, Polynomial.coeff_X_of_ne_one (by omega : i + 2 ≠ 1),
                Polynomial.coeff_C_of_ne_zero (by omega : i + 2 ≠ 0), add_zero]
        rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C, eq_intCast] at hmin_ev
        have hr : Real.sqrt 2 = ((-(minpoly ℤ s).coeff 0 : ℤ) : ℝ) := by
          have : (Real.sqrt 2 : ℂ) = ((-(minpoly ℤ s).coeff 0 : ℤ) : ℂ) := by
            push_cast; linear_combination hmin_ev
          exact_mod_cast this
        exact hs_irr ⟨(-(minpoly ℤ s).coeff 0 : ℚ), by exact_mod_cast hr.symm⟩
    obtain ⟨q, hq⟩ := hdvd
    have hq_mon : q.Monic := (minpoly.monic hs_int).of_mul_monic_left (hq ▸ hmon)
    have hdeg_sum : (minpoly ℤ s).natDegree + q.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul (minpoly.monic hs_int).ne_zero hq_mon.ne_zero, ← hq]
      compute_degree!
    have hq0 : q.natDegree = 0 := by omega
    have hq1 : q = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq0, show q.coeff 0 = 1 by
        have := hq_mon.leadingCoeff; rwa [Polynomial.leadingCoeff, hq0] at this, map_one]
    rw [hq, hq1, mul_one]
  have hs_bound : minPolyBound s 1 3 2 = 4 := by
    unfold minPolyBound
    simp only [Nat.cast_one, one_mul, hs_minpoly, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    decide
  have hs_iff : ∀ m : ℕ, IsPochhammerDenom s 3 2 m ↔ 0 < m ∧ 2 ∣ m := by
    intro m
    constructor
    · intro hm
      refine ⟨hm.1, ?_⟩
      have h2 := (hm.2 2 (by decide)).2
      have hval : (m : ℂ) / (pochhammerVal s (3 - 2)) ^ 2 = ((((m : ℚ) / 2) : ℚ) : ℂ) := by
        unfold pochhammerVal; norm_num [Finset.range, hs_sq]
      rw [hval, isIntegral_rat_cast_iff] at h2
      obtain ⟨z, hz⟩ := h2
      have hm_eq : (m : ℤ) = 2 * z := by
        have : (m : ℚ) = 2 * (z : ℚ) := by linarith
        exact_mod_cast this
      exact ⟨z.natAbs, by omega⟩
    · rintro ⟨hm_pos, r, rfl⟩
      refine ⟨hm_pos, fun j hj => ⟨denom_mem_adjoin s 3 j _, ?_⟩⟩
      have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by
        have := Finset.mem_range.mp hj; omega
      rcases hj_cases with rfl | rfl | rfl
      · simp only [pow_zero, div_one]; exact isIntegral_algebraMap (x := ((2 * r : ℕ) : ℤ))
      · have hne : s * (s + 1) ≠ 0 := by
          intro h; rcases mul_eq_zero.mp h with h0 | h1
          · have : s ^ 2 = 0 := by rw [h0]; norm_num
            rw [hs_sq] at this; norm_num at this
          · have : s = -1 := by linear_combination h1
            have : s ^ 2 = 1 := by rw [this]; norm_num
            rw [hs_sq] at this; norm_num at this
        have hval : ((2 * r : ℕ) : ℂ) / (pochhammerVal s (3 - 1)) ^ 1 = (r : ℂ) * (2 - s) := by
          have hps : pochhammerVal s (3 - 1) = s * (s + 1) := by
            unfold pochhammerVal; simp [Finset.prod_range_succ]
          have hprod : s * (s + 1) * (2 - s) = 2 := by linear_combination (1 - s) * hs_sq
          rw [hps, pow_one, Nat.cast_mul, Nat.cast_ofNat, div_eq_iff hne]
          linear_combination (r : ℂ) * hprod.symm
        rw [hval]
        exact (isIntegral_algebraMap (x := (r : ℤ))).mul
          ((isIntegral_algebraMap (x := (2 : ℤ))).sub hs_int)
      · have hval : ((2 * r : ℕ) : ℂ) / (pochhammerVal s (3 - 2)) ^ 2 = (r : ℂ) := by
          unfold pochhammerVal; norm_num [Finset.range, hs_sq]
        rw [hval]; exact isIntegral_algebraMap (x := (r : ℤ))
  exact ⟨h1, h2, hs_iff, hs_bound, by decide⟩

end OMA.P_mo_405899_c2

theorem OMA.solution : type_of% @OMA.S_mo_405899_c2.main :=
  ⟨OMA.P_mo_405899_c2.part1_parent,
   OMA.P_mo_405899_c2.part1_poch,
   OMA.P_mo_405899_c2.part2_optimal,
   OMA.P_mo_405899_c2.exists_clearing_nat,
   OMA.P_mo_405899_c2.part3_bound,
   OMA.P_mo_405899_c2.part4_poly_bound,
   OMA.P_mo_405899_c2.part5_rat,
   OMA.P_mo_405899_c2.part6_one,
   OMA.P_mo_405899_c2.part7_witnesses⟩
