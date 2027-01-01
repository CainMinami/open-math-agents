import OMAStatements.S_mo_379712_c2

open Polynomial

namespace OMA.S_mo_379712_c2.Proof

/-! ### Helper lemmas for `fGen` and `G` -/

private lemma mem_ad {i j n : ℕ} : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal n ↔ i + j = n :=
  Finset.HasAntidiagonal.mem_antidiagonal

private lemma coeff_X_mul_ite {R : Type*} [CommRing R] (p : R[X]) (n : ℕ) :
    (X * p).coeff n = if n = 0 then 0 else p.coeff (n - 1) := by
  cases n <;> simp [coeff_X_mul]

private lemma natDegree_C_sub_X (z : ℂ) : (C z - X : ℂ[X]).natDegree = 1 :=
  le_antisymm ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))
    (le_natDegree_of_ne_zero (by simp))

private lemma fGen_eq_f (b c k α z : ℂ) : fGen (P b c k) α z = f b c k α z := rfl

private lemma fGen_natDegree_and_lc {Q : ℂ[X]} (hQ : Q.Monic) (hd : 2 ≤ Q.natDegree)
    {α : ℂ} (hα : α ≠ (Q.natDegree : ℂ)) (z : ℂ) :
    (fGen Q α z).natDegree = Q.natDegree ∧
    (fGen Q α z).leadingCoeff = α - (Q.natDegree : ℂ) := by
  set d := Q.natDegree
  have hderiv_deg : (derivative Q).natDegree = d - 1 := natDegree_derivative Q
  have hle : (fGen Q α z).natDegree ≤ d := by
    unfold fGen
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le α Q)
    · refine (natDegree_mul_le).trans ?_
      have h1 : (C z - X : ℂ[X]).natDegree ≤ 1 := (natDegree_C_sub_X z).le
      omega
  have hcoeff : (fGen Q α z).coeff d = α - (d : ℂ) := by
    unfold fGen
    rw [coeff_add, coeff_C_mul, hQ.coeff_natDegree, mul_one,
      sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul_ite]
    have hd1 : (derivative Q).coeff d = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hd_pos : d ≠ 0 := by omega
    simp only [hd1, mul_zero, zero_sub, hd_pos, ↓reduceIte, coeff_derivative]
    have hq : Q.coeff (d - 1 + 1) = 1 := by
      have : d - 1 + 1 = d := by omega
      rw [this, hQ.coeff_natDegree]
    rw [hq, one_mul, show ((d - 1 : ℕ) : ℂ) + 1 = (d : ℂ) by
      have : d - 1 + 1 = d := by omega
      exact_mod_cast this]
    ring
  have hne : (fGen Q α z).coeff d ≠ 0 := by
    rw [hcoeff]; exact sub_ne_zero.mpr hα
  have hdeg : (fGen Q α z).natDegree = d :=
    le_antisymm hle (le_natDegree_of_ne_zero hne)
  exact ⟨hdeg, by rw [leadingCoeff, hdeg, hcoeff]⟩

private lemma deriv_fGen (Q : ℂ[X]) (α z : ℂ) :
    derivative (fGen Q α z) = C (α - 1) * derivative Q + (C z - X) * derivative (derivative Q) := by
  unfold fGen
  simp only [derivative_add, derivative_mul,
    derivative_C, derivative_X, zero_sub, neg_mul, one_mul, map_sub, map_one]
  ring

private lemma G_eq_comb (Q : ℂ[X]) (α z : ℂ) :
    G Q α = derivative (derivative Q) * fGen Q α z - derivative Q * derivative (fGen Q α z) := by
  unfold G
  rw [deriv_fGen]
  unfold fGen
  ring

private lemma G_natDegree_le {Q : ℂ[X]} (_hQ : Q.Monic) (hd : 2 ≤ Q.natDegree) (α : ℂ) :
    (G Q α).natDegree ≤ 2 * Q.natDegree - 2 := by
  set d := Q.natDegree
  have h1 : (C α * Q * derivative (derivative Q)).natDegree ≤ 2 * d - 2 := by
    refine (natDegree_mul_le).trans ?_
    have ha : (C α * Q).natDegree ≤ d := natDegree_C_mul_le α Q
    have hb : (derivative (derivative Q)).natDegree ≤ d - 2 := by
      rw [natDegree_derivative, natDegree_derivative]; dsimp [d]; omega
    omega
  have h2 : (C (α - 1) * (derivative Q) ^ 2).natDegree ≤ 2 * d - 2 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [sq]
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_derivative]
    omega
  unfold G
  exact (natDegree_sub_le _ _).trans (max_le h1 h2)

private lemma G_coeff_top {Q : ℂ[X]} (hQ : Q.Monic) (hd : 2 ≤ Q.natDegree) (α : ℂ) :
    (G Q α).coeff (2 * Q.natDegree - 2) = (Q.natDegree : ℂ) * ((Q.natDegree : ℂ) - α) := by
  set d := Q.natDegree
  have hQ_d : Q.coeff d = 1 := hQ.coeff_natDegree
  have hd_gt : ∀ k > d, Q.coeff k = 0 := fun k hk => coeff_eq_zero_of_natDegree_lt hk
  have hderiv_top : (derivative Q).coeff (d - 1) = (d : ℂ) := by
    rw [coeff_derivative, show d - 1 + 1 = d by omega, hQ_d, one_mul]
    have : ((d - 1 : ℕ) : ℂ) + 1 = (d : ℂ) := by exact_mod_cast (by omega : d - 1 + 1 = d)
    exact this
  have hderiv_gt : ∀ k > d - 1, (derivative Q).coeff k = 0 := fun k hk =>
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_derivative]; omega)
  have hderiv2_top : (derivative (derivative Q)).coeff (d - 2) = (d : ℂ) * ((d : ℂ) - 1) := by
    rw [coeff_derivative, show d - 2 + 1 = d - 1 by omega, hderiv_top]
    have : ((d - 2 : ℕ) : ℂ) + 1 = (d : ℂ) - 1 := by
      have h : (d - 2 + 1 : ℕ) + 1 = d := by omega
      have hc : (((d - 2 : ℕ) : ℂ) + 1) + 1 = (d : ℂ) := by exact_mod_cast h
      linear_combination hc
    rw [this]
  have hderiv2_gt : ∀ k > d - 2, (derivative (derivative Q)).coeff k = 0 := fun k hk =>
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_derivative, natDegree_derivative]; omega)
  have hc1 : (Q * derivative (derivative Q)).coeff (2 * d - 2) = (d : ℂ) * ((d : ℂ) - 1) := by
    rw [coeff_mul]
    rw [Finset.sum_eq_single (d, d - 2)]
    · rw [hQ_d, one_mul, hderiv2_top]
    · rintro ⟨i, j⟩ hij hne
      have hsum : i + j = 2 * d - 2 := mem_ad.mp hij
      by_cases hi : i > d
      · rw [hd_gt i hi, zero_mul]
      · have hj : j > d - 2 := by
          by_contra hle; push Not at hle
          apply hne; ext <;> dsimp <;> omega
        rw [hderiv2_gt j hj, mul_zero]
    · intro h; exact absurd (mem_ad.mpr (by omega)) h
  have hc2 : ((derivative Q) ^ 2).coeff (2 * d - 2) = (d : ℂ) ^ 2 := by
    rw [sq, coeff_mul]
    rw [Finset.sum_eq_single (d - 1, d - 1)]
    · rw [hderiv_top, sq]
    · rintro ⟨i, j⟩ hij hne
      have hsum : i + j = 2 * d - 2 := mem_ad.mp hij
      by_cases hi : i > d - 1
      · rw [hderiv_gt i hi, zero_mul]
      · have hj : j > d - 1 := by
          by_contra hle; push Not at hle
          apply hne; ext <;> dsimp <;> omega
        rw [hderiv_gt j hj, mul_zero]
    · intro h; exact absurd (mem_ad.mpr (by omega)) h
  unfold G
  rw [coeff_sub, mul_assoc, coeff_C_mul, hc1, coeff_C_mul, hc2]
  ring

private lemma G_polar_natDegree_le {Q : ℂ[X]} (hQ : Q.Monic) (hd : 2 ≤ Q.natDegree) :
    (G Q (Q.natDegree : ℂ)).natDegree ≤ 2 * Q.natDegree - 4 := by
  set d := Q.natDegree
  have hle : (G Q (d : ℂ)).natDegree ≤ 2 * d - 2 := G_natDegree_le hQ hd (d : ℂ)
  have hc_top : (G Q (d : ℂ)).coeff (2 * d - 2) = 0 := by
    rw [G_coeff_top hQ hd (d : ℂ)]; ring
  have hc_sub : (G Q (d : ℂ)).coeff (2 * d - 3) = 0 := by
    have hQ_d : Q.coeff d = 1 := hQ.coeff_natDegree
    have hQ_gt : ∀ k > d, Q.coeff k = 0 := fun k hk => coeff_eq_zero_of_natDegree_lt hk
    set a : ℂ := Q.coeff (d - 1)
    have hderiv_top : (derivative Q).coeff (d - 1) = (d : ℂ) := by
      rw [coeff_derivative, show d - 1 + 1 = d by omega, hQ_d, one_mul]
      exact_mod_cast (by omega : d - 1 + 1 = d)
    have hderiv_sub : (derivative Q).coeff (d - 2) = ((d : ℂ) - 1) * a := by
      rw [coeff_derivative, show d - 2 + 1 = d - 1 by omega]
      have : ((d - 2 : ℕ) : ℂ) + 1 = (d : ℂ) - 1 := by
        have hc : (((d - 2 : ℕ) : ℂ) + 1) + 1 = (d : ℂ) := by
          exact_mod_cast (by omega : (d - 2 + 1) + 1 = d)
        linear_combination hc
      rw [this, mul_comm]
    have hderiv_gt : ∀ k > d - 1, (derivative Q).coeff k = 0 := fun k hk =>
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_derivative]; omega)
    have hderiv2_top : (derivative (derivative Q)).coeff (d - 2) = (d : ℂ) * ((d : ℂ) - 1) := by
      rw [coeff_derivative, show d - 2 + 1 = d - 1 by omega, hderiv_top]
      have hc : (((d - 2 : ℕ) : ℂ) + 1) + 1 = (d : ℂ) := by
        exact_mod_cast (by omega : (d - 2 + 1) + 1 = d)
      rw [show ((d - 2 : ℕ) : ℂ) + 1 = (d : ℂ) - 1 by linear_combination hc]
    have hderiv2_gt : ∀ k > d - 2, (derivative (derivative Q)).coeff k = 0 := fun k hk =>
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_derivative, natDegree_derivative]; omega)
    have hc1 : (Q * derivative (derivative Q)).coeff (2 * d - 3) =
        2 * ((d : ℂ) - 1) ^ 2 * a := by
      rw [coeff_mul]
      by_cases h3 : 3 ≤ d
      · have hsub_eq : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (2 * d - 3),
            Q.coeff x.1 * (derivative (derivative Q)).coeff x.2 =
            Q.coeff (d - 1) * (derivative (derivative Q)).coeff (d - 2) +
            Q.coeff d * (derivative (derivative Q)).coeff (d - 3) := by
          rw [Finset.sum_eq_add (d - 1, d - 2) (d, d - 3)]
          · intro h; have := congrArg Prod.fst h; dsimp at this; omega
          · rintro ⟨i, j⟩ hij ⟨hne1, hne2⟩
            have hsum : i + j = 2 * d - 3 := mem_ad.mp hij
            by_cases hi : i > d
            · rw [hQ_gt i hi, zero_mul]
            · by_cases hj : j > d - 2
              · rw [hderiv2_gt j hj, mul_zero]
              · have : (i, j) = (d - 1, d - 2) ∨ (i, j) = (d, d - 3) := by
                  by_cases hdi : i = d
                  · right; ext <;> dsimp <;> omega
                  · left; ext <;> dsimp <;> omega
                rcases this with h | h <;> contradiction
          · intro h; exact absurd (mem_ad.mpr (by omega)) h
          · intro h; exact absurd (mem_ad.mpr (by omega)) h
        have hderiv2_sub : (derivative (derivative Q)).coeff (d - 3) =
            ((d : ℂ) - 1) * ((d : ℂ) - 2) * a := by
          rw [coeff_derivative, show d - 3 + 1 = d - 2 by omega, hderiv_sub]
          have hc : (((d - 3 : ℕ) : ℂ) + 1) + 2 = (d : ℂ) := by
            exact_mod_cast (by omega : (d - 3 + 1) + 2 = d)
          rw [show ((d - 3 : ℕ) : ℂ) + 1 = (d : ℂ) - 2 by linear_combination hc]
          ring
        rw [hsub_eq, hderiv2_top, hQ_d, one_mul, hderiv2_sub]
        ring
      · have hd2 : d = 2 := by omega
        have hsub_eq : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (2 * d - 3),
            Q.coeff x.1 * (derivative (derivative Q)).coeff x.2 =
            Q.coeff 1 * (derivative (derivative Q)).coeff 0 := by
          rw [hd2, show 2 * 2 - 3 = 1 by norm_num, Finset.sum_eq_single (1, 0)]
          · rintro ⟨i, j⟩ hij hne
            have hsum : i + j = 1 := mem_ad.mp hij
            have hj : j = 1 := by
              by_contra h
              apply hne; ext <;> dsimp <;> omega
            rw [hj, hderiv2_gt 1 (by omega), mul_zero]
          · intro h; exact absurd (mem_ad.mpr (by norm_num)) h
        rw [hsub_eq]
        have hdt0 : (derivative (derivative Q)).coeff 0 = 2 := by
          have := hderiv2_top; rw [hd2] at this; norm_num at this; exact this
        have ha1 : Q.coeff 1 = a := by dsimp [a]; rw [hd2]
        rw [hdt0, ha1, hd2]; norm_num; ring
    have hc2 : ((derivative Q) ^ 2).coeff (2 * d - 3) = 2 * (d : ℂ) * ((d : ℂ) - 1) * a := by
      rw [sq, coeff_mul]
      rw [Finset.sum_eq_add (d - 1, d - 2) (d - 2, d - 1)]
      · rw [hderiv_top, hderiv_sub]; ring
      · intro h; have := congrArg Prod.fst h; dsimp at this; omega
      · rintro ⟨i, j⟩ hij ⟨hne1, hne2⟩
        have hsum : i + j = 2 * d - 3 := mem_ad.mp hij
        by_cases hi : i > d - 1
        · rw [hderiv_gt i hi, zero_mul]
        · by_cases hj : j > d - 1
          · rw [hderiv_gt j hj, mul_zero]
          · have : (i, j) = (d - 1, d - 2) ∨ (i, j) = (d - 2, d - 1) := by
              by_cases hdi : i = d - 1
              · left; ext <;> dsimp <;> omega
              · right; ext <;> dsimp <;> omega
            rcases this with h | h <;> contradiction
      · intro h; exact absurd (mem_ad.mpr (by omega)) h
      · intro h; exact absurd (mem_ad.mpr (by omega)) h
    unfold G
    rw [coeff_sub, mul_assoc, coeff_C_mul, hc1, coeff_C_mul, hc2]
    ring
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_cases h1 : k = 2 * d - 2
  · rw [h1, hc_top]
  · by_cases h2 : k = 2 * d - 3
    · rw [h2, hc_sub]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

private lemma derivative_natDegree_and_lc {Q : ℂ[X]} (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree) :
    (derivative Q).natDegree = Q.natDegree - 1 ∧
    (derivative Q).leadingCoeff = (Q.natDegree : ℂ) := by
  set d := Q.natDegree
  have hle : (derivative Q).natDegree ≤ d - 1 := (natDegree_derivative Q).le
  have hc : (derivative Q).coeff (d - 1) = (d : ℂ) := by
    rw [coeff_derivative, show d - 1 + 1 = d by omega, hQ.coeff_natDegree, one_mul]
    exact_mod_cast (by omega : d - 1 + 1 = d)
  have hne : (derivative Q).coeff (d - 1) ≠ 0 := by
    rw [hc]; exact Nat.cast_ne_zero.mpr (by omega)
  have hdeg : (derivative Q).natDegree = d - 1 :=
    le_antisymm hle (le_natDegree_of_ne_zero hne)
  exact ⟨hdeg, by rw [leadingCoeff, hdeg, hc]⟩

private lemma deriv2_natDegree_and_lc {Q : ℂ[X]} (hQ : Q.Monic) (hd : 2 ≤ Q.natDegree) :
    (derivative (derivative Q)).natDegree = Q.natDegree - 2 ∧
    (derivative (derivative Q)).leadingCoeff = (Q.natDegree : ℂ) * ((Q.natDegree : ℂ) - 1) := by
  set d := Q.natDegree
  have h1 := derivative_natDegree_and_lc hQ (by omega)
  have hle : (derivative (derivative Q)).natDegree ≤ d - 2 := by
    rw [natDegree_derivative, h1.1]; dsimp [d]; omega
  have hc : (derivative (derivative Q)).coeff (d - 2) = (d : ℂ) * ((d : ℂ) - 1) := by
    rw [coeff_derivative, show d - 2 + 1 = d - 1 by omega]
    have hd1 : (derivative Q).coeff (d - 1) = (d : ℂ) := by rw [← h1.1, ← leadingCoeff, h1.2]
    rw [hd1]
    have hc' : (((d - 2 : ℕ) : ℂ) + 1) + 1 = (d : ℂ) := by
      exact_mod_cast (by omega : (d - 2 + 1) + 1 = d)
    rw [show ((d - 2 : ℕ) : ℂ) + 1 = (d : ℂ) - 1 by linear_combination hc']
  have hne : (derivative (derivative Q)).coeff (d - 2) ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (sub_ne_zero.mpr (by exact_mod_cast (by omega : d ≠ 1)))
  have hdeg : (derivative (derivative Q)).natDegree = d - 2 :=
    le_antisymm hle (le_natDegree_of_ne_zero hne)
  exact ⟨hdeg, by rw [leadingCoeff, hdeg, hc]⟩

private lemma resultant_fGen_deriv {Q : ℂ[X]} (hQ : Q.Monic) (hd : 2 ≤ Q.natDegree)
    (α z : ℂ) :
    resultant (fGen Q α z) (derivative Q) Q.natDegree (Q.natDegree - 1) =
      (-1 : ℂ) ^ (Q.natDegree * (Q.natDegree - 1) / 2) * α ^ (Q.natDegree - 1) * Q.discr := by
  set d := Q.natDegree
  have hdp := derivative_natDegree_and_lc hQ (by omega)
  have h1 : resultant (fGen Q α z) (derivative Q) d (d - 1) =
      resultant (C α * Q) (derivative Q) d (d - 1) := by
    rw [show fGen Q α z = C α * Q + derivative Q * (C z - X) by unfold fGen; ring]
    exact resultant_add_mul_left (C α * Q) (derivative Q) (C z - X) d (d - 1)
      (by have := (natDegree_C_sub_X z).le; omega)
      (by rw [hdp.1])
  rw [h1, resultant_C_mul_left]
  have hres := resultant_deriv (f := Q) (by
    rw [← natDegree_pos_iff_degree_pos]; omega)
  rw [hQ.leadingCoeff, mul_one] at hres
  dsimp only [d]
  rw [hres]
  ring

private lemma resultant_deriv_deriv2 {Q : ℂ[X]} (hQ : Q.Monic) (hd : 2 ≤ Q.natDegree) :
    resultant (derivative Q) (derivative (derivative Q)) (Q.natDegree - 1) (Q.natDegree - 2) =
      (-1 : ℂ) ^ ((Q.natDegree - 1) * (Q.natDegree - 2) / 2) * (Q.natDegree : ℂ) *
        (derivative Q).discr := by
  set d := Q.natDegree
  have hdp := derivative_natDegree_and_lc hQ (by omega)
  have hres := resultant_deriv (f := derivative Q) (by
    rw [← natDegree_pos_iff_degree_pos, hdp.1]; omega)
  rw [hdp.1, hdp.2] at hres
  have hsub : Q.natDegree - 1 - 1 = Q.natDegree - 2 := by omega
  dsimp only [d]
  rw [hsub] at hres
  exact hres

private lemma neg_one_pow_tri (d : ℕ) :
    (-1 : ℂ) ^ (d * (d - 1) / 2) * (-1 : ℂ) ^ (d * (d - 1) / 2) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-! ### Clause 1: Parent cubic identity & polar derivative -/

private lemma f_eq_explicit (b c k α z : ℂ) :
    f b c k α z =
      C (α - 3) * X ^ 3 + C ((α - 2) * b + 3 * z) * X ^ 2 +
      C ((α - 1) * c + 2 * b * z) * X + C (α * k + z * c) := by
  unfold f P
  simp only [derivative_C_mul, derivative_pow, derivative_X, derivative_C,
    map_add, map_sub, map_mul, map_ofNat, map_one, Nat.cast_ofNat]
  ring

private lemma clause1 (b c k α z : ℂ) (hα : α ≠ 3) :
    (f b c k α z).discr =
      36 * (b ^ 2 - 3 * c) * z ^ 4
      + (48 * b * (b ^ 2 - 3 * c) - 4 * (2 * b ^ 3 - 9 * b * c + 27 * k) * α) * z ^ 3
      + (8 * (b ^ 2 - 3 * c) * (2 * b ^ 2 + 3 * c)
          - 4 * (4 * b ^ 4 - 21 * b ^ 2 * c + 18 * c ^ 2 + 27 * b * k) * α
          + 4 * (b ^ 2 - 3 * c) ^ 2 * α ^ 2) * z ^ 2
      + (16 * b * c * (b ^ 2 - 3 * c)
          + 4 * (-4 * b ^ 3 * c + 15 * b * c ^ 2 + 18 * b ^ 2 * k - 81 * c * k) * α
          + 4 * (b ^ 2 - 3 * c) * (b * c - 9 * k) * α ^ 2) * z
      + 4 * c ^ 2 * (b ^ 2 - 3 * c)
      + 4 * (-3 * b ^ 2 * c ^ 2 + 10 * c ^ 3 + 8 * b ^ 3 * k - 27 * b * c * k) * α
      + (13 * b ^ 2 * c ^ 2 - 48 * c ^ 3 - 48 * b ^ 3 * k + 198 * b * c * k - 243 * k ^ 2) * α ^ 2
      + 6 * R b c k * α ^ 3 - R b c k * α ^ 4 := by
  have hP_mon : (P b c k).Monic := by
    unfold P; monicity!
  have hP_deg : (P b c k).natDegree = 3 := by
    unfold P; compute_degree!
  have hf_deg : (f b c k α z).degree = 3 := by
    have h := (fGen_natDegree_and_lc hP_mon (by omega)
      (by rw [hP_deg]; exact_mod_cast hα) z).1
    rw [fGen_eq_f, hP_deg] at h
    exact (degree_eq_iff_natDegree_eq_of_pos (by norm_num)).mpr h
  rw [discr_of_degree_eq_three hf_deg]
  have hc0 : (f b c k α z).coeff 0 = α * k + z * c := by
    rw [f_eq_explicit]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hc1 : (f b c k α z).coeff 1 = (α - 1) * c + 2 * b * z := by
    rw [f_eq_explicit]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hc2 : (f b c k α z).coeff 2 = (α - 2) * b + 3 * z := by
    rw [f_eq_explicit]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hc3 : (f b c k α z).coeff 3 = α - 3 := by
    rw [f_eq_explicit]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  rw [hc0, hc1, hc2, hc3]; unfold R; ring

private lemma clause2 (b c k z : ℂ) (hz : 3 * z + b ≠ 0) :
    (f b c k 3 z).discr =
      4 * (b ^ 2 - 3 * c) * z ^ 2 + 4 * (b * c - 9 * k) * z + 4 * (c ^ 2 - 3 * b * k) := by
  have hf_eq : f b c k 3 z =
      C (3 * z + b) * X ^ 2 + C (2 * b * z + 2 * c) * X + C (c * z + 3 * k) := by
    ext n
    rw [f_eq_explicit]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    split_ifs <;> norm_num <;> ring
  have hf_deg : (f b c k 3 z).degree = 2 := by
    rw [hf_eq]
    have hnd : (C (3 * z + b) * X ^ 2 + C (2 * b * z + 2 * c) * X + C (c * z + 3 * k)).natDegree = 2 := by
      compute_degree!
    exact (degree_eq_iff_natDegree_eq_of_pos (by norm_num)).mpr hnd
  rw [discr_of_degree_eq_two hf_deg, hf_eq]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num; ring

/-! ### Clause 3: Universal `z`-free elimination identity -/

private lemma clause3 (Q : ℂ[X]) (hQ : Q.Monic) (hd : 2 ≤ Q.natDegree)
    (α z : ℂ) (hα : α ≠ (Q.natDegree : ℂ)) :
    let d := Q.natDegree
    resultant (fGen Q α z) (G Q α) d (2 * d - 2) =
      (-1 : ℂ) ^ d * α ^ (d - 1) * (α - (d : ℂ)) * Q.discr * (fGen Q α z).discr := by
  intro d
  have hf := fGen_natDegree_and_lc hQ hd hα z
  have hdp := derivative_natDegree_and_lc hQ (by omega)
  have hfp_deg : (derivative (fGen Q α z)).natDegree = d - 1 := by
    have hle : (derivative (fGen Q α z)).natDegree ≤ d - 1 := by
      rw [natDegree_derivative, hf.1]
    have hc : (derivative (fGen Q α z)).coeff (d - 1) = (d : ℂ) * (α - (d : ℂ)) := by
      rw [coeff_derivative, show d - 1 + 1 = d by omega,
        show (fGen Q α z).coeff d = α - (d : ℂ) by
          have := hf.2; rw [leadingCoeff, hf.1] at this; exact this,
        show ((d - 1 : ℕ) : ℂ) + 1 = (d : ℂ) by exact_mod_cast (by omega : d - 1 + 1 = d)]
      ring
    exact le_antisymm hle (le_natDegree_of_ne_zero (by
      rw [hc]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (sub_ne_zero.mpr hα)))
  have hG_comb : G Q α = -(derivative Q * derivative (fGen Q α z)) +
      fGen Q α z * derivative (derivative Q) := by
    rw [G_eq_comb Q α z]; ring
  have h1 : resultant (fGen Q α z) (G Q α) d (2 * d - 2) =
      resultant (fGen Q α z) (C (-1 : ℂ) * (derivative Q * derivative (fGen Q α z))) d (2 * d - 2) := by
    rw [hG_comb]
    have hadd := resultant_add_mul_right (fGen Q α z) (-(derivative Q * derivative (fGen Q α z)))
      (derivative (derivative Q)) d (2 * d - 2)
      (by rw [natDegree_derivative, natDegree_derivative]; omega)
      (by rw [hf.1])
    rw [hadd]
    congr 1; simp
  rw [h1, resultant_C_mul_right]
  have hmul := resultant_mul_right (fGen Q α z) (derivative Q) (derivative (fGen Q α z)) d
    (by rw [hf.1])
  rw [hdp.1, hfp_deg, show d - 1 + (d - 1) = 2 * d - 2 by omega] at hmul
  rw [hmul, resultant_fGen_deriv hQ hd α z]
  have hff' := resultant_deriv (f := fGen Q α z) (by
    rw [← natDegree_pos_iff_degree_pos, hf.1]; omega)
  rw [hf.1, hf.2] at hff'
  rw [hff']
  calc (-1 : ℂ) ^ d * (((-1 : ℂ) ^ (d * (d - 1) / 2) * α ^ (d - 1) * Q.discr) *
        ((-1 : ℂ) ^ (d * (d - 1) / 2) * (α - (d : ℂ)) * (fGen Q α z).discr))
      = (-1 : ℂ) ^ d * ((-1 : ℂ) ^ (d * (d - 1) / 2) * (-1 : ℂ) ^ (d * (d - 1) / 2)) *
        α ^ (d - 1) * (α - (d : ℂ)) * Q.discr * (fGen Q α z).discr := by ring
    _ = (-1 : ℂ) ^ d * α ^ (d - 1) * (α - (d : ℂ)) * Q.discr * (fGen Q α z).discr := by
        rw [neg_one_pow_tri, mul_one]

/-! ### Clause 4: Damped-Newton critical-value factorization -/

private lemma clause4 (Q : ℂ[X]) (hQ : Q.Monic) (hd : 2 ≤ Q.natDegree)
    (hdQ : Q.discr ≠ 0) (hdQp : (derivative Q).discr ≠ 0)
    (α z : ℂ) (hα0 : α ≠ 0) (hαd : α ≠ (Q.natDegree : ℂ)) :
    let d := Q.natDegree
    (G Q α).roots.card = 2 * d - 2 ∧
    (∀ u ∈ (G Q α).roots,
      (derivative Q).eval u ≠ 0 ∧
      HasDerivAt (fun x : ℂ => x - α * Q.eval x / (derivative Q).eval x) 0 u) ∧
    (fGen Q α z).discr =
      (d : ℂ) ^ 2 * (derivative Q).discr *
        ((G Q α).roots.map (fun u =>
          z - (u - α * Q.eval u / (derivative Q).eval u))).prod := by
  intro d
  have hdp := derivative_natDegree_and_lc hQ (by omega)
  have hd2p := deriv2_natDegree_and_lc hQ hd
  have hG_lc_ne : (d : ℂ) * ((d : ℂ) - α) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (sub_ne_zero.mpr hαd.symm)
  have hG_deg : (G Q α).natDegree = 2 * d - 2 :=
    le_antisymm (G_natDegree_le hQ hd α)
      (le_natDegree_of_ne_zero (by rw [G_coeff_top hQ hd α]; exact hG_lc_ne))
  have hG_lc : (G Q α).leadingCoeff = (d : ℂ) * ((d : ℂ) - α) := by
    rw [leadingCoeff, hG_deg, G_coeff_top hQ hd α]
  have hG_ne : G Q α ≠ 0 := fun h0 => hG_lc_ne (by rw [← hG_lc, h0, leadingCoeff_zero])
  have hG_splits : (G Q α).Splits := IsAlgClosed.splits (G Q α)
  have hcard : (G Q α).roots.card = 2 * d - 2 := by
    rw [← hG_splits.natDegree_eq_card_roots, hG_deg]
  have hroot_Q'_ne : ∀ u ∈ (G Q α).roots, (derivative Q).eval u ≠ 0 := by
    intro u hu hQ'0
    have hG0 : (G Q α).eval u = 0 := (mem_roots hG_ne).mp hu
    unfold G at hG0
    simp only [eval_sub, eval_mul, eval_C, eval_pow, hQ'0, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_zero] at hG0
    have hPQ'' : Q.eval u = 0 ∨ (derivative (derivative Q)).eval u = 0 := by
      rcases mul_eq_zero.mp hG0 with h | h
      · exact Or.inl ((mul_eq_zero.mp h).resolve_left hα0)
      · exact Or.inr h
    rcases hPQ'' with hQ0 | hQ''0
    · have hr0 : resultant Q (derivative Q) d (d - 1) = 0 := by
        rw [show d = Q.natDegree from rfl, show d - 1 = (derivative Q).natDegree from hdp.1.symm,
          resultant_eq_zero_iff]
        refine ⟨Or.inl hQ.ne_zero, fun ⟨a, b, hab⟩ => ?_⟩
        have hev := congrArg (eval u) hab
        simp [hQ0, hQ'0] at hev
      exact hdQ (by
        have h := resultant_deriv (f := Q) (by rw [← natDegree_pos_iff_degree_pos]; omega)
        rw [hQ.leadingCoeff, mul_one] at h
        rw [h] at hr0
        exact (mul_eq_zero.mp hr0).resolve_left (pow_ne_zero _ (by norm_num)))
    · have hr0 : resultant (derivative Q) (derivative (derivative Q)) (d - 1) (d - 2) = 0 := by
        have hQp_ne : derivative Q ≠ 0 := fun h0 =>
          (Nat.cast_ne_zero.mpr (by omega : d ≠ 0)) (by rw [← hdp.2, h0, leadingCoeff_zero])
        rw [show d - 1 = (derivative Q).natDegree from hdp.1.symm,
          show d - 2 = (derivative (derivative Q)).natDegree from hd2p.1.symm,
          resultant_eq_zero_iff]
        refine ⟨Or.inl hQp_ne, fun ⟨a, b, hab⟩ => ?_⟩
        have hev := congrArg (eval u) hab
        simp [hQ'0, hQ''0] at hev
      have h := resultant_deriv_deriv2 hQ hd
      rw [h] at hr0
      exact hdQp ((mul_eq_zero.mp hr0).resolve_left
        (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (by omega))))
  have hcrit : ∀ u ∈ (G Q α).roots,
      (derivative Q).eval u ≠ 0 ∧
      HasDerivAt (fun x : ℂ => x - α * Q.eval x / (derivative Q).eval x) 0 u := by
    intro u hu
    have hne : (derivative Q).eval u ≠ 0 := hroot_Q'_ne u hu
    refine ⟨hne, ?_⟩
    have hQ_d : HasDerivAt (fun x : ℂ => Q.eval x) ((derivative Q).eval u) u := Q.hasDerivAt u
    have hQp_d : HasDerivAt (fun x : ℂ => (derivative Q).eval x)
        ((derivative (derivative Q)).eval u) u := (derivative Q).hasDerivAt u
    have hquot := ((hasDerivAt_const u α).mul hQ_d).div hQp_d hne
    have hsub := (hasDerivAt_id u).sub hquot
    have hG0 : (G Q α).eval u = 0 := (mem_roots hG_ne).mp hu
    unfold G at hG0
    simp only [eval_sub, eval_mul, eval_C, eval_pow] at hG0
    have hd0 : (1 : ℂ) - ((0 * Q.eval u + α * (derivative Q).eval u) * (derivative Q).eval u -
        α * Q.eval u * (derivative (derivative Q)).eval u) / (derivative Q).eval u ^ 2 = 0 := by
      have hne2 : (derivative Q).eval u ^ 2 ≠ 0 := pow_ne_zero 2 hne
      rw [sub_eq_zero, eq_div_iff hne2]
      linear_combination hG0
    refine hsub.congr_deriv ?_
    simpa only [Pi.mul_apply] using hd0
  refine ⟨hcard, hcrit, ?_⟩
  -- Factor G(u) = lc_G * ∏ (u - u_j)
  have hG_fac : G Q α = C ((d : ℂ) * ((d : ℂ) - α)) *
      ((G Q α).roots.map (fun u => X - C u)).prod := by
    rw [← hG_lc]
    exact hG_splits.eq_prod_roots
  -- Compute resultant (G Q α) (fGen Q α z) (2d - 2) d via evaluation at roots of G
  have hf := fGen_natDegree_and_lc hQ hd hαd z
  have hres_G_f : resultant (G Q α) (fGen Q α z) (2 * d - 2) d =
      ((d : ℂ) * ((d : ℂ) - α)) ^ d *
      ((G Q α).roots.map (fun u => (fGen Q α z).eval u)).prod := by
    have he := resultant_eq_prod_eval (G Q α) (fGen Q α z) d (by rw [hf.1]) hG_splits
    simpa [hG_deg, hG_lc] using he
  have hres_G_Qp : resultant (G Q α) (derivative Q) (2 * d - 2) (d - 1) =
      ((d : ℂ) * ((d : ℂ) - α)) ^ (d - 1) *
      ((G Q α).roots.map (fun u => (derivative Q).eval u)).prod := by
    have he := resultant_eq_prod_eval (G Q α) (derivative Q) (d - 1) (by rw [hdp.1]) hG_splits
    simpa [hG_deg, hG_lc] using he
  -- Also compute resultant (G Q α) (derivative Q) algebraically via G = α P P'' - (α-1) (P')^2
  have hres_G_Qp_alg : resultant (G Q α) (derivative Q) (2 * d - 2) (d - 1) =
      (-1 : ℂ) ^ (d - 1) * α ^ (d - 1) * Q.discr * (d : ℂ) * (derivative Q).discr := by
    have hG_rew : G Q α = C α * (Q * derivative (derivative Q)) +
        derivative Q * (-(C (α - 1) * derivative Q)) := by unfold G; ring
    rw [hG_rew, resultant_add_mul_left _ _ _ (2 * d - 2) (d - 1)
      (by
        rw [natDegree_neg]
        have hcle : (C (α - 1) * derivative Q).natDegree ≤ d - 1 :=
          (natDegree_C_mul_le _ _).trans hdp.1.le
        omega)
      (by rw [hdp.1])]
    rw [resultant_C_mul_left]
    have hmul := resultant_mul_left Q (derivative (derivative Q)) (derivative Q) (d - 1)
      (by rw [hdp.1])
    rw [hd2p.1, show d + (d - 2) = 2 * d - 2 by omega] at hmul
    rw [hmul]
    have h1 := resultant_deriv (f := Q) (by rw [← natDegree_pos_iff_degree_pos]; omega)
    rw [hQ.leadingCoeff, mul_one] at h1
    rw [h1, resultant_comm (derivative (derivative Q)) (derivative Q) (d - 2) (d - 1),
      show (-1 : ℂ) ^ ((d - 2) * (d - 1)) = 1 from Even.neg_one_pow (by
        have := Nat.even_mul_pred_self (d - 1)
        rwa [show d - 1 - 1 = d - 2 by omega, mul_comm] at this),
      one_mul, resultant_deriv_deriv2 hQ hd]
    have hsgn : (-1 : ℂ) ^ (d * (d - 1) / 2) * (-1 : ℂ) ^ ((d - 1) * (d - 2) / 2) =
        (-1 : ℂ) ^ (d - 1) := by
      rw [← pow_add]
      have hpar : d * (d - 1) / 2 + (d - 1) * (d - 2) / 2 = (d - 1) * (d - 1) := by
        have hd1 : 2 ∣ d * (d - 1) := (Nat.even_mul_pred_self d).two_dvd
        have hd2 : 2 ∣ (d - 1) * (d - 2) := by
          have := (Nat.even_mul_pred_self (d - 1)).two_dvd
          rwa [show d - 1 - 1 = d - 2 by omega] at this
        have hsum : 2 * (d * (d - 1) / 2 + (d - 1) * (d - 2) / 2) = 2 * ((d - 1) * (d - 1)) := by
          rw [mul_add, Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
          zify [show 1 ≤ d by omega, show 2 ≤ d by omega]; ring
        omega
      rw [hpar]
      by_cases he : Even (d - 1)
      · rw [he.neg_one_pow, (he.mul_right (d - 1)).neg_one_pow]
      · rw [Nat.not_even_iff_odd] at he
        rw [he.neg_one_pow, (he.mul he).neg_one_pow]
    calc α ^ (d - 1) *
          (((-1 : ℂ) ^ (d * (d - 1) / 2) * Q.discr) *
            ((-1 : ℂ) ^ ((d - 1) * (d - 2) / 2) * (d : ℂ) * (derivative Q).discr))
        = ((-1 : ℂ) ^ (d * (d - 1) / 2) * (-1 : ℂ) ^ ((d - 1) * (d - 2) / 2)) *
          α ^ (d - 1) * Q.discr * (d : ℂ) * (derivative Q).discr := by ring
      _ = (-1 : ℂ) ^ (d - 1) * α ^ (d - 1) * Q.discr * (d : ℂ) * (derivative Q).discr := by
          rw [hsgn]
  -- Relate the two products over G.roots
  have hprod_rel :
      ((G Q α).roots.map (fun u => (fGen Q α z).eval u)).prod =
      ((G Q α).roots.map (fun u => (derivative Q).eval u)).prod *
      ((G Q α).roots.map (fun u => z - (u - α * Q.eval u / (derivative Q).eval u))).prod := by
    rw [← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun u hu => ?_
    have hne := hroot_Q'_ne u hu
    unfold fGen
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]
    field_simp [hne]; ring
  -- Combine with clause 3!
  have hc3 := clause3 Q hQ hd α z hαd
  dsimp only at hc3
  rw [resultant_comm (fGen Q α z) (G Q α) d (2 * d - 2)] at hc3
  have heven : (-1 : ℂ) ^ (d * (2 * d - 2)) = 1 :=
    Even.neg_one_pow ⟨d * (d - 1), by zify [show 1 ≤ d by omega, show 2 ≤ 2 * d by omega]; ring⟩
  rw [heven, one_mul, hres_G_f, hprod_rel,
    show ((d : ℂ) * ((d : ℂ) - α)) ^ d =
      (d : ℂ) * ((d : ℂ) - α) * ((d : ℂ) * ((d : ℂ) - α)) ^ (d - 1) by
      rw [← pow_succ', show d - 1 + 1 = d by omega],
    mul_assoc ((d : ℂ) * ((d : ℂ) - α)), ← mul_assoc _ ((G Q α).roots.map _).prod,
    ← hres_G_Qp, hres_G_Qp_alg] at hc3
  have hcancel :
      (-1 : ℂ) ^ d * α ^ (d - 1) * (α - (d : ℂ)) * Q.discr ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ hα0)) (sub_ne_zero.mpr hαd)) hdQ
  apply mul_left_cancel₀ hcancel
  rw [← hc3]
  have hs : (-1 : ℂ) ^ (d - 1) = -(-1 : ℂ) ^ d := by
    have hd_pow : (-1 : ℂ) ^ d = (-1 : ℂ) ^ (d - 1) * (-1 : ℂ) := by
      rw [← pow_succ, show d - 1 + 1 = d by omega]
    rw [hd_pow]; ring
  rw [hs]; ring

/-! ### Clause 5: Specializations `α = 0` and `α = 1` -/

private lemma clause5 (Q : ℂ[X]) (hQ : Q.Monic) (hd : 2 ≤ Q.natDegree) (z : ℂ) :
    let d := Q.natDegree
    (fGen Q 0 z).discr = ((derivative Q).eval z) ^ 2 * (derivative Q).discr ∧
    (fGen Q 1 z).discr =
      (-1 : ℂ) ^ (d * (d - 1) / 2 + 1) / ((d : ℂ) - 1) * Q.eval z *
        resultant (fGen Q 1 z) (derivative (derivative Q)) d (d - 2) := by
  intro d
  have hdp := derivative_natDegree_and_lc hQ (by omega)
  have hd2p := deriv2_natDegree_and_lc hQ hd
  constructor
  · have hα0 : (0 : ℂ) ≠ (d : ℂ) := (Nat.cast_ne_zero.mpr (by omega)).symm
    have hf0 := fGen_natDegree_and_lc hQ hd hα0 z
    have hff' := resultant_deriv (f := fGen Q 0 z) (by rw [← natDegree_pos_iff_degree_pos, hf0.1]; omega)
    rw [hf0.1, hf0.2, zero_sub] at hff'
    have hf0_eq : fGen Q 0 z = (C z - X) * derivative Q := by unfold fGen; simp
    have hderiv0 : derivative (fGen Q 0 z) = -derivative Q + (C z - X) * derivative (derivative Q) := by
      rw [deriv_fGen]; simp
    have hres_eq : resultant (fGen Q 0 z) (derivative (fGen Q 0 z)) d (d - 1) =
        resultant (C z - X) (derivative (fGen Q 0 z)) 1 (d - 1) *
        resultant (derivative Q) (derivative (fGen Q 0 z)) (d - 1) (d - 1) := by
      have h := resultant_mul_left (C z - X) (derivative Q) (derivative (fGen Q 0 z)) (d - 1)
        (by rw [natDegree_derivative, hf0.1])
      rw [natDegree_C_sub_X z, hdp.1] at h
      have hd_sum : 1 + (Q.natDegree - 1) = d := by dsimp [d]; omega
      rw [hd_sum, ← hf0_eq] at h
      exact h
    have hpart1 : resultant (C z - X) (derivative (fGen Q 0 z)) 1 (d - 1) =
        (-1 : ℂ) ^ d * (derivative Q).eval z := by
      have hcz : (C z - X : ℂ[X]) = C (-1 : ℂ) * (X - C z) := by simp
      rw [hcz, resultant_C_mul_left]
      have hxr := resultant_X_sub_C_left (derivative (fGen Q 0 z)) (d - 1) z
        (by rw [natDegree_derivative, hf0.1])
      rw [hxr, hderiv0]
      simp only [eval_add, eval_neg, eval_mul, eval_sub, eval_C, eval_X, sub_self, zero_mul, add_zero]
      rw [show (-1 : ℂ) ^ d = (-1 : ℂ) ^ (d - 1) * (-1 : ℂ) by
        rw [← pow_succ, show d - 1 + 1 = d by omega]]; ring
    have hpart2 : resultant (derivative Q) (derivative (fGen Q 0 z)) (d - 1) (d - 1) =
        ((derivative Q).eval z) * (-1 : ℂ) ^ ((d - 1) * (d - 2) / 2) * (d : ℂ) *
          (derivative Q).discr := by
      rw [hderiv0]
      have hadd := resultant_add_mul_right (derivative Q)
        ((C z - X) * derivative (derivative Q)) (-1 : ℂ[X]) (d - 1) (d - 1)
        (by simp) (by rw [hdp.1])
      rw [show -derivative Q + (C z - X) * derivative (derivative Q) =
          (C z - X) * derivative (derivative Q) + derivative Q * (-1 : ℂ[X]) by ring]
      rw [hadd]
      have hmul := resultant_mul_right (derivative Q) (C z - X) (derivative (derivative Q))
        (d - 1) (by rw [hdp.1])
      rw [natDegree_C_sub_X z, hd2p.1, show 1 + (d - 2) = d - 1 by omega] at hmul
      rw [hmul]
      have hcz_ev : resultant (derivative Q) (C z - X) (d - 1) 1 = (derivative Q).eval z := by
        rw [resultant_comm, show (C z - X : ℂ[X]) = C (-1 : ℂ) * (X - C z) by simp,
          resultant_C_mul_left, resultant_X_sub_C_left (derivative Q) (d - 1) z (by rw [hdp.1])]
        rw [show (-1 : ℂ) ^ ((d - 1) * 1) * ((-1 : ℂ) ^ (d - 1) * (derivative Q).eval z) =
            ((-1 : ℂ) ^ ((d - 1) * 1) * (-1 : ℂ) ^ (d - 1)) * (derivative Q).eval z by ring,
          show (-1 : ℂ) ^ ((d - 1) * 1) * (-1 : ℂ) ^ (d - 1) = 1 by
          rw [mul_one, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]]
        ring
      rw [hcz_ev, resultant_deriv_deriv2 hQ hd]; ring
    rw [hres_eq, hpart1, hpart2] at hff'
    have hsgn : (-1 : ℂ) ^ d * (-1 : ℂ) ^ ((d - 1) * (d - 2) / 2) =
        -(-1 : ℂ) ^ (d * (d - 1) / 2) := by
      have hpar : d * (d - 1) / 2 = (d - 1) * (d - 2) / 2 + (d - 1) := by
        have hd1 : 2 ∣ d * (d - 1) := (Nat.even_mul_pred_self d).two_dvd
        have hd2 : 2 ∣ (d - 1) * (d - 2) := by
          have := (Nat.even_mul_pred_self (d - 1)).two_dvd
          rwa [show d - 1 - 1 = d - 2 by omega] at this
        have h2 : 2 * (d * (d - 1) / 2) = 2 * ((d - 1) * (d - 2) / 2 + (d - 1)) := by
          rw [mul_add, Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
          zify [show 1 ≤ d by omega, show 2 ≤ d by omega]; ring
        omega
      rw [hpar, pow_add, show (-1 : ℂ) ^ d = (-1 : ℂ) ^ (d - 1) * (-1 : ℂ) by
        rw [← pow_succ, show d - 1 + 1 = d by omega]]; ring
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0))
      (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega : d ≠ 0))))
    rw [← hff']
    calc (-1 : ℂ) ^ d * (derivative Q).eval z *
          ((derivative Q).eval z * (-1 : ℂ) ^ ((d - 1) * (d - 2) / 2) * (d : ℂ) *
            (derivative Q).discr)
        = ((-1 : ℂ) ^ d * (-1 : ℂ) ^ ((d - 1) * (d - 2) / 2)) * (d : ℂ) *
          (((derivative Q).eval z) ^ 2 * (derivative Q).discr) := by ring
      _ = (-1 : ℂ) ^ (d * (d - 1) / 2) * -(d : ℂ) *
          (((derivative Q).eval z) ^ 2 * (derivative Q).discr) := by rw [hsgn]; ring
  · have hα1 : (1 : ℂ) ≠ (d : ℂ) := by exact_mod_cast (by omega : 1 ≠ d)
    have hf1 := fGen_natDegree_and_lc hQ hd hα1 z
    have hff' := resultant_deriv (f := fGen Q 1 z) (by rw [← natDegree_pos_iff_degree_pos, hf1.1]; omega)
    rw [hf1.1, hf1.2] at hff'
    have hderiv1 : derivative (fGen Q 1 z) = (C z - X) * derivative (derivative Q) := by
      rw [deriv_fGen]; simp
    have hmul := resultant_mul_right (fGen Q 1 z) (C z - X) (derivative (derivative Q)) d
      (by rw [hf1.1])
    have hcz : (C z - X : ℂ[X]).natDegree = 1 := by compute_degree!
    rw [hcz, hd2p.1, show 1 + (d - 2) = d - 1 by omega] at hmul
    rw [hderiv1, hmul] at hff'
    have hcz_ev : resultant (fGen Q 1 z) (C z - X) d 1 = Q.eval z := by
      rw [resultant_comm, show (C z - X : ℂ[X]) = C (-1 : ℂ) * (X - C z) by simp,
        resultant_C_mul_left, resultant_X_sub_C_left (fGen Q 1 z) d z (by rw [hf1.1])]
      have hs : (-1 : ℂ) ^ (d * 1) * (-1 : ℂ) ^ d = 1 := by
        rw [mul_one, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hev : (fGen Q 1 z).eval z = Q.eval z := by unfold fGen; simp
      rw [hev]
      calc (-1 : ℂ) ^ (d * 1) * ((-1 : ℂ) ^ d * Q.eval z)
          = ((-1 : ℂ) ^ (d * 1) * (-1 : ℂ) ^ d) * Q.eval z := by ring
        _ = Q.eval z := by rw [hs, one_mul]
    rw [hcz_ev] at hff'
    have hd1_ne : (d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hα1.symm
    have hsgn : (-1 : ℂ) ^ (d * (d - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    apply mul_left_cancel₀ (mul_ne_zero hsgn (sub_ne_zero.mpr hα1))
    rw [← hff']
    rw [pow_succ, show (1 : ℂ) - (d : ℂ) = -((d : ℂ) - 1) by ring]
    field_simp [hd1_ne]
    rw [sq, neg_one_pow_tri]; ring

/-! ### Clause 6: Polar derivative `α = d` elimination identity -/

private lemma clause6 (Q : ℂ[X]) (hQ : Q.Monic) (hd : 2 ≤ Q.natDegree)
    (z : ℂ) (hz : (Q.natDegree : ℂ) * z + Q.coeff (Q.natDegree - 1) ≠ 0) :
    let d := Q.natDegree
    resultant (fGen Q d z) (G Q d) (d - 1) (2 * d - 4) =
      (-1 : ℂ) ^ (d - 1) * (d : ℂ) ^ (d - 2) * Q.discr * (fGen Q d z).discr := by
  intro d
  have hdp := derivative_natDegree_and_lc hQ (by omega)
  have hfd_le : (fGen Q d z).natDegree ≤ d - 1 := by
    have hle : (fGen Q d z).natDegree ≤ d := by
      unfold fGen
      refine (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_le _ _) ?_)
      refine natDegree_mul_le.trans ?_
      have : (C z - X : ℂ[X]).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      omega
    have hc : (fGen Q d z).coeff d = 0 := by
      unfold fGen
      rw [coeff_add, coeff_C_mul, hQ.coeff_natDegree, mul_one,
        sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul_ite]
      have hd1 : (derivative Q).coeff d = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hd_pos : d ≠ 0 := by omega
      simp only [hd1, mul_zero, zero_sub, hd_pos, ↓reduceIte, coeff_derivative]
      rw [show d - 1 + 1 = d by omega, hQ.coeff_natDegree, one_mul,
        show ((d - 1 : ℕ) : ℂ) + 1 = (d : ℂ) by exact_mod_cast (by omega : d - 1 + 1 = d)]
      ring
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    by_cases h : k = d
    · rw [h, hc]
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hfd_c : (fGen Q d z).coeff (d - 1) = (d : ℂ) * z + Q.coeff (d - 1) := by
    unfold fGen
    rw [coeff_add, coeff_C_mul, sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul_ite]
    have hdt : (derivative Q).coeff (d - 1) = (d : ℂ) := by rw [← hdp.1, ← leadingCoeff, hdp.2]
    rw [hdt]
    by_cases h2 : d - 1 = 0
    · omega
    · simp only [h2, ↓reduceIte, coeff_derivative]
      have hdm : d - 1 - 1 + 1 = d - 1 := by omega
      rw [hdm, show ((d - 1 - 1 : ℕ) : ℂ) + 1 = (d : ℂ) - 1 by
        have hc : (((d - 1 - 1 : ℕ) : ℂ) + 1) + 1 = (d : ℂ) := by
          exact_mod_cast (by omega : (d - 1 - 1 + 1) + 1 = d)
        linear_combination hc]
      ring
  have hfd_deg : (fGen Q d z).natDegree = d - 1 :=
    le_antisymm hfd_le (le_natDegree_of_ne_zero (by rw [hfd_c]; exact hz))
  have hfd_lc : (fGen Q d z).leadingCoeff = (d : ℂ) * z + Q.coeff (d - 1) := by
    rw [leadingCoeff, hfd_deg, hfd_c]
  have hG_le : (G Q d).natDegree ≤ 2 * d - 4 := G_polar_natDegree_le hQ hd
  -- Upgrade right degree from 2d - 4 to 2d - 3!
  have hup : resultant (fGen Q d z) (G Q d) (d - 1) (2 * d - 3) =
      (fGen Q d z).leadingCoeff * resultant (fGen Q d z) (G Q d) (d - 1) (2 * d - 4) := by
    have h := resultant_add_right_deg (fGen Q d z) (G Q d) (d - 1) (2 * d - 4) 1 hG_le
    rw [show 2 * d - 4 + 1 = 2 * d - 3 by omega, pow_one,
      show (fGen Q d z).coeff (d - 1) = (fGen Q d z).leadingCoeff by rw [← hfd_deg, ← leadingCoeff]] at h
    exact h
  -- Rewrite G = -(P' * f_d') + f_d * P''
  have hG_comb : G Q d = -(derivative Q * derivative (fGen Q d z)) +
      fGen Q d z * derivative (derivative Q) := by
    rw [G_eq_comb Q d z]; ring
  have h1 : resultant (fGen Q d z) (G Q d) (d - 1) (2 * d - 3) =
      resultant (fGen Q d z) (C (-1 : ℂ) * (derivative Q * derivative (fGen Q d z))) (d - 1) (2 * d - 3) := by
    rw [hG_comb]
    rw [resultant_add_mul_right (fGen Q d z) (-(derivative Q * derivative (fGen Q d z)))
      (derivative (derivative Q)) (d - 1) (2 * d - 3)
      (by rw [natDegree_derivative, natDegree_derivative]; omega)
      (by rw [hfd_deg])]
    congr 1; simp
  rw [h1, resultant_C_mul_right] at hup
  have hmul := resultant_mul_right (fGen Q d z) (derivative Q) (derivative (fGen Q d z)) (d - 1)
    (by rw [hfd_deg])
  have hf'_deg : (derivative (fGen Q d z)).natDegree = d - 2 := by
    have hinv_ne : ((fGen Q d z).leadingCoeff)⁻¹ ≠ 0 := inv_ne_zero (by rw [hfd_lc]; exact hz)
    have hmon : (C ((fGen Q d z).leadingCoeff)⁻¹ * fGen Q d z).Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (by rw [hfd_lc]; exact hz)]
    have hd1 := derivative_natDegree_and_lc hmon
      (by rw [natDegree_C_mul hinv_ne, hfd_deg]; omega)
    rw [natDegree_C_mul hinv_ne, hfd_deg, derivative_C_mul, natDegree_C_mul hinv_ne] at hd1
    exact hd1.1
  rw [hdp.1, hf'_deg, show d - 1 + (d - 2) = 2 * d - 3 by omega] at hmul
  rw [hmul] at hup
  -- Compute resultant f_d P' (d - 1) (d - 1) by upgrading left degree to d!
  have hfd_P' : resultant (fGen Q d z) (derivative Q) (d - 1) (d - 1) =
      (-1 : ℂ) ^ (d - 1) * (d : ℂ) ^ (d - 2) * (-1 : ℂ) ^ (d * (d - 1) / 2) * Q.discr := by
    have hupL := resultant_succ_left_deg (fGen Q d z) (derivative Q) (d - 1) (d - 1) hfd_le
    rw [show d - 1 + 1 = d by omega,
      show (derivative Q).coeff (d - 1) = (d : ℂ) by rw [← hdp.1, ← leadingCoeff, hdp.2]] at hupL
    have hres_d := resultant_fGen_deriv hQ hd (d : ℂ) z
    rw [hupL] at hres_d
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : d ≠ 0))
    have hmul_eq : (-1 : ℂ) ^ (d - 1) * ((d : ℂ) * (fGen Q d z).resultant (derivative Q) (d - 1) (d - 1)) =
        (-1 : ℂ) ^ (d - 1) * ((d : ℂ) * ((-1 : ℂ) ^ (d - 1) * (d : ℂ) ^ (d - 2) *
          (-1 : ℂ) ^ (d * (d - 1) / 2) * Q.discr)) := by
      have hp : (d : ℂ) ^ (d - 1) = (d : ℂ) * (d : ℂ) ^ (d - 2) := by
        rw [← pow_succ', show d - 2 + 1 = d - 1 by omega]
      have hsq : (-1 : ℂ) ^ (d - 1) * (-1 : ℂ) ^ (d - 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc (-1 : ℂ) ^ (d - 1) * ((d : ℂ) * (fGen Q d z).resultant (derivative Q) (d - 1) (d - 1))
          = (-1 : ℂ) ^ (d - 1) * (d : ℂ) * (fGen Q d z).resultant (derivative Q) (d - 1) (d - 1) := by ring
        _ = (-1 : ℂ) ^ (d * (d - 1) / 2) * (d : ℂ) ^ (d - 1) * Q.discr := hres_d
        _ = ((-1 : ℂ) ^ (d - 1) * (-1 : ℂ) ^ (d - 1)) * (d : ℂ) * (d : ℂ) ^ (d - 2) *
              (-1 : ℂ) ^ (d * (d - 1) / 2) * Q.discr := by rw [hsq, hp]; ring
        _ = _ := by ring
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) hmul_eq
  have hff' := resultant_deriv (f := fGen Q d z) (by
    rw [← natDegree_pos_iff_degree_pos, hfd_deg]; omega)
  rw [hfd_deg, show d - 1 - 1 = d - 2 by omega] at hff'
  rw [hfd_P', hff'] at hup
  apply mul_left_cancel₀ (a := (fGen Q d z).leadingCoeff) (by rw [hfd_lc]; exact hz)
  have hsgn : (-1 : ℂ) ^ (d - 1) * (-1 : ℂ) ^ (d - 1) *
      (-1 : ℂ) ^ (d * (d - 1) / 2) * (-1 : ℂ) ^ ((d - 1) * (d - 2) / 2) =
      (-1 : ℂ) ^ (d - 1) := by
    have he1 : (-1 : ℂ) ^ (d - 1) * (-1 : ℂ) ^ (d - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [he1, one_mul, ← pow_add]
    have hpar : d * (d - 1) / 2 + (d - 1) * (d - 2) / 2 = (d - 1) * (d - 1) := by
      have hd1 : 2 ∣ d * (d - 1) := (Nat.even_mul_pred_self d).two_dvd
      have hd2 : 2 ∣ (d - 1) * (d - 2) := by
        have := (Nat.even_mul_pred_self (d - 1)).two_dvd
        rwa [show d - 1 - 1 = d - 2 by omega] at this
      have h2 : 2 * (d * (d - 1) / 2 + (d - 1) * (d - 2) / 2) = 2 * ((d - 1) * (d - 1)) := by
        rw [mul_add, Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
        zify [show 1 ≤ d by omega, show 2 ≤ d by omega]; ring
      omega
    rw [hpar]
    by_cases he : Even (d - 1)
    · rw [he.neg_one_pow, (he.mul_right (d - 1)).neg_one_pow]
    · rw [Nat.not_even_iff_odd] at he
      rw [he.neg_one_pow, (he.mul he).neg_one_pow]
  rw [← hup]
  calc (-1 : ℂ) ^ (d - 1) *
        ((-1 : ℂ) ^ (d - 1) * (d : ℂ) ^ (d - 2) * (-1 : ℂ) ^ (d * (d - 1) / 2) * Q.discr *
          ((-1 : ℂ) ^ ((d - 1) * (d - 2) / 2) * (fGen Q d z).leadingCoeff * (fGen Q d z).discr))
      = ((-1 : ℂ) ^ (d - 1) * (-1 : ℂ) ^ (d - 1) *
          (-1 : ℂ) ^ (d * (d - 1) / 2) * (-1 : ℂ) ^ ((d - 1) * (d - 2) / 2)) *
        (d : ℂ) ^ (d - 2) * Q.discr * (fGen Q d z).leadingCoeff * (fGen Q d z).discr := by ring
    _ = (fGen Q d z).leadingCoeff *
        ((-1 : ℂ) ^ (d - 1) * (d : ℂ) ^ (d - 2) * Q.discr * (fGen Q d z).discr) := by
        rw [hsgn]; ring

/-! ### Clause 7: Linear-quotient remainder identity (2) -/

private lemma clause7 (Q : ℂ[X]) (hQ : Q.Monic) (hd : 2 ≤ Q.natDegree)
    (α z : ℂ) (hα : α ≠ (Q.natDegree : ℂ)) :
    let d := Q.natDegree
    let q : ℂ[X] :=
      C (Q.coeff (d - 1) + (Q.coeff (d - 1) + (d : ℂ) * z) / (α - (d : ℂ))) + C (d : ℂ) * X
    let r : ℂ[X] := fGen Q α z - C (1 / (d : ℂ) ^ 2) * (derivative (fGen Q α z) * q)
    r.natDegree ≤ d - 2 ∧
    (fGen Q α z).discr =
      (-1 : ℂ) ^ (d * (d - 1) / 2) * (α - (d : ℂ)) * (d : ℂ) ^ 2 *
        resultant (derivative (fGen Q α z)) r (d - 1) (d - 2) := by
  intro d q r
  have hf := fGen_natDegree_and_lc hQ hd hα z
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hαd_ne : α - (d : ℂ) ≠ 0 := sub_ne_zero.mpr hα
  have hfp_deg : (derivative (fGen Q α z)).natDegree = d - 1 := by
    have hle : (derivative (fGen Q α z)).natDegree ≤ d - 1 := by rw [natDegree_derivative, hf.1]
    have hc : (derivative (fGen Q α z)).coeff (d - 1) = (d : ℂ) * (α - (d : ℂ)) := by
      rw [coeff_derivative, show d - 1 + 1 = d by omega,
        show (fGen Q α z).coeff d = α - (d : ℂ) by
          have := hf.2; rw [leadingCoeff, hf.1] at this; exact this,
        show ((d - 1 : ℕ) : ℂ) + 1 = (d : ℂ) by exact_mod_cast (by omega : d - 1 + 1 = d)]
      ring
    exact le_antisymm hle (le_natDegree_of_ne_zero (by rw [hc]; exact mul_ne_zero hd_ne hαd_ne))
  have hf_sub : (fGen Q α z).coeff (d - 1) = (α - (d : ℂ) + 1) * Q.coeff (d - 1) + (d : ℂ) * z := by
    unfold fGen
    have hdp := derivative_natDegree_and_lc hQ (by omega)
    rw [coeff_add, coeff_C_mul, sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul_ite,
      show (derivative Q).coeff (d - 1) = (d : ℂ) by
        have := hdp.2; rw [leadingCoeff, hdp.1] at this; exact this]
    simp only [show d - 1 ≠ 0 by omega, ↓reduceIte, coeff_derivative]
    rw [show d - 1 - 1 + 1 = d - 1 by omega,
      show ((d - 1 - 1 : ℕ) : ℂ) + 1 = (d : ℂ) - 1 by
        have hc : (((d - 1 - 1 : ℕ) : ℂ) + 1) + 1 = (d : ℂ) := by
          exact_mod_cast (by omega : (d - 1 - 1 + 1) + 1 = d)
        linear_combination hc]
    ring
  have hf_top : (fGen Q α z).coeff d = α - (d : ℂ) := by
    have := hf.2; rw [leadingCoeff, hf.1] at this; exact this
  have hfp_top : (derivative (fGen Q α z)).coeff (d - 1) = (d : ℂ) * (α - (d : ℂ)) := by
    rw [coeff_derivative, show d - 1 + 1 = d by omega, hf_top,
      show ((d - 1 : ℕ) : ℂ) + 1 = (d : ℂ) by exact_mod_cast (by omega : d - 1 + 1 = d)]
    ring
  have hfp_sub : (derivative (fGen Q α z)).coeff (d - 2) =
      ((d : ℂ) - 1) * ((α - (d : ℂ) + 1) * Q.coeff (d - 1) + (d : ℂ) * z) := by
    rw [coeff_derivative, show d - 2 + 1 = d - 1 by omega, hf_sub,
      show ((d - 2 : ℕ) : ℂ) + 1 = (d : ℂ) - 1 by
        have hc : (((d - 2 : ℕ) : ℂ) + 1) + 1 = (d : ℂ) := by
          exact_mod_cast (by omega : (d - 2 + 1) + 1 = d)
        linear_combination hc]
    ring
  have hq_deg : q.natDegree ≤ 1 := by
    dsimp only [q]
    exact (natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le (d : ℂ) X).trans (by simp)))
  have hr_le_d : r.natDegree ≤ d := by
    dsimp only [r]
    refine (natDegree_sub_le _ _).trans (max_le (by rw [hf.1]) ?_)
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    omega
  set c0 : ℂ := Q.coeff (d - 1) + (Q.coeff (d - 1) + (d : ℂ) * z) / (α - (d : ℂ))
  have hprod_d : (derivative (fGen Q α z) * q).coeff d = (d : ℂ) ^ 2 * (α - (d : ℂ)) := by
    rw [coeff_mul]
    rw [Finset.sum_eq_single (d - 1, 1)]
    · rw [hfp_top]; dsimp only [q]; simp; ring
    · rintro ⟨i, j⟩ hij hne
      have hsum : i + j = d := mem_ad.mp hij
      by_cases hi : i > d - 1
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : (derivative (fGen Q α z)).natDegree < i), zero_mul]
      · have hj : j > 1 := by by_contra hle; push Not at hle; apply hne; ext <;> dsimp <;> omega
        rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < j), mul_zero]
    · intro h; exact absurd (mem_ad.mpr (by omega)) h
  have hprod_sub : (derivative (fGen Q α z) * q).coeff (d - 1) =
      (d : ℂ) ^ 2 * ((α - (d : ℂ) + 1) * Q.coeff (d - 1) + (d : ℂ) * z) := by
    rw [coeff_mul]
    rw [Finset.sum_eq_add (d - 1, 0) (d - 2, 1)]
    · rw [hfp_top, hfp_sub]
      dsimp only [q]; simp only [coeff_add, coeff_C_mul, coeff_X_zero, coeff_X_one,
        coeff_C_zero, coeff_C_succ, mul_zero, add_zero, zero_add, mul_one]
      change (d : ℂ) * (α - (d : ℂ)) * c0 +
        ((d : ℂ) - 1) * ((α - (d : ℂ) + 1) * Q.coeff (d - 1) + (d : ℂ) * z) * (d : ℂ) = _
      dsimp only [c0]; field_simp [hαd_ne]; ring
    · intro h; have := congrArg Prod.snd h; dsimp at this; omega
    · rintro ⟨i, j⟩ hij ⟨hne1, hne2⟩
      have hsum : i + j = d - 1 := mem_ad.mp hij
      by_cases hi : i > d - 1
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : (derivative (fGen Q α z)).natDegree < i), zero_mul]
      · by_cases hj : j > 1
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < j), mul_zero]
        · have : (i, j) = (d - 1, 0) ∨ (i, j) = (d - 2, 1) := by
            by_cases h0 : j = 0
            · left; ext <;> dsimp <;> omega
            · right; ext <;> dsimp <;> omega
          rcases this with h | h <;> contradiction
    · intro h; exact absurd (mem_ad.mpr (by omega)) h
    · intro h; exact absurd (mem_ad.mpr (by omega)) h
  have hr_deg : r.natDegree ≤ d - 2 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    by_cases h1 : k = d
    · rw [h1]; dsimp only [r]; rw [coeff_sub, hf_top, coeff_C_mul, hprod_d]; field_simp [hd_ne]; ring
    · by_cases h2 : k = d - 1
      · rw [h2]; dsimp only [r]; rw [coeff_sub, hf_sub, coeff_C_mul, hprod_sub]; field_simp [hd_ne]; ring
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨hr_deg, ?_⟩
  have hff' := resultant_deriv (f := fGen Q α z) (by rw [← natDegree_pos_iff_degree_pos, hf.1]; omega)
  rw [hf.1, hf.2, resultant_comm] at hff'
  have hadd : resultant (derivative (fGen Q α z)) (fGen Q α z) (d - 1) d =
      resultant (derivative (fGen Q α z)) r (d - 1) d := by
    have h := resultant_add_mul_right (f := derivative (fGen Q α z)) (g := r)
      (p := C (1 / (d : ℂ) ^ 2) * q) (m := d - 1) (n := d)
      (by have : (C (1 / (d : ℂ) ^ 2) * q).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans hq_deg
          omega)
      (by rw [hfp_deg])
    rwa [show r + derivative (fGen Q α z) * (C (1 / (d : ℂ) ^ 2) * q) = fGen Q α z by
      dsimp only [r]; ring] at h
  have hup := resultant_add_right_deg (derivative (fGen Q α z)) r (d - 1) (d - 2) 2 hr_deg
  rw [show d - 2 + 2 = d by omega,
    show (derivative (fGen Q α z)).coeff (d - 1) = (d : ℂ) * (α - (d : ℂ)) from hfp_top] at hup
  rw [hadd, hup] at hff'
  have hev : (-1 : ℂ) ^ (d * (d - 1)) = 1 :=
    Even.neg_one_pow (Nat.even_mul_pred_self d)
  rw [hev, one_mul] at hff'
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) hαd_ne)
  rw [← hff']
  rw [show ((d : ℂ) * (α - (d : ℂ))) ^ 2 = (d : ℂ) ^ 2 * (α - (d : ℂ)) ^ 2 by ring]
  symm
  calc (-1 : ℂ) ^ (d * (d - 1) / 2) * (α - (d : ℂ)) *
        ((-1 : ℂ) ^ (d * (d - 1) / 2) * (α - (d : ℂ)) * (d : ℂ) ^ 2 *
          resultant (derivative (fGen Q α z)) r (d - 1) (d - 2))
      = ((-1 : ℂ) ^ (d * (d - 1) / 2) * (-1 : ℂ) ^ (d * (d - 1) / 2)) *
        (d : ℂ) ^ 2 * (α - (d : ℂ)) ^ 2 *
        resultant (derivative (fGen Q α z)) r (d - 1) (d - 2) := by ring
    _ = _ := by rw [neg_one_pow_tri, one_mul]

/-! ### Clause 8: Polynomial dependence, degree bounds & leading coefficients in `z` and `α` -/

private lemma coeff_prod_of_natDegree_le_fn {ι : Type*} (s : Finset ι)
    (g : ι → ℂ[X]) (b : ι → ℕ) (h : ∀ i ∈ s, (g i).natDegree ≤ b i) :
    (∏ i ∈ s, g i).coeff (∑ i ∈ s, b i) = ∏ i ∈ s, (g i).coeff (b i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has IH =>
    rw [Finset.prod_cons, Finset.sum_cons, Finset.prod_cons]
    have ha : (g a).natDegree ≤ b a := h a (Finset.mem_cons_self a s)
    have hs : (∏ i ∈ s, g i).natDegree ≤ ∑ i ∈ s, b i :=
      (natDegree_prod_le s g).trans (Finset.sum_le_sum fun i hi => h i (Finset.mem_cons_of_mem hi))
    have hc := coeff_mul_add_eq_of_natDegree_le ha hs
    rw [hc, IH fun i hi => h i (Finset.mem_cons_of_mem hi)]

private lemma det_poly_natDegree_and_coeff {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ[X])
    (b : Fin m → ℕ) (hbound : ∀ i j, (M i j).natDegree ≤ b i) :
    M.det.natDegree ≤ ∑ i, b i ∧
    M.det.coeff (∑ i, b i) = (Matrix.of fun i j => (M i j).coeff (b i)).det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign σ : ℤ) • ∏ i, M (σ i) i).natDegree ≤ ∑ i, b i ∧
      ((Equiv.Perm.sign σ : ℤ) • ∏ i, M (σ i) i).coeff (∑ i, b i) =
      (Equiv.Perm.sign σ : ℤ) • ∏ i, (M (σ i) i).coeff (b (σ i)) := by
    intro σ
    have hprod_le : (∏ i, M (σ i) i).natDegree ≤ ∑ i, b i := by
      have h1 := natDegree_prod_le Finset.univ (fun i => M (σ i) i)
      refine h1.trans ?_
      calc ∑ i, (M (σ i) i).natDegree
          ≤ ∑ i, b (σ i) := Finset.sum_le_sum fun i _ => hbound (σ i) i
        _ = ∑ i, b i := Equiv.sum_comp σ b
    have hprod_c : (∏ i, M (σ i) i).coeff (∑ i, b i) = ∏ i, (M (σ i) i).coeff (b (σ i)) := by
      have hsum_eq : ∑ i, b i = ∑ i, b (σ i) := (Equiv.sum_comp σ b).symm
      rw [hsum_eq]
      exact coeff_prod_of_natDegree_le_fn Finset.univ (fun i => M (σ i) i) (fun i => b (σ i))
        (fun i _ => hbound (σ i) i)
    constructor
    · by_cases hs : Equiv.Perm.sign σ = 1
      · simp [hs, hprod_le]
      · have hs' : Equiv.Perm.sign σ = -1 := Int.units_eq_one_or (Equiv.Perm.sign σ) |>.resolve_left hs
        simp [hs', hprod_le]
    · simp only [zsmul_eq_mul, coeff_intCast_mul, hprod_c]
  constructor
  · exact (natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ => (hterm σ).1)
  · rw [finsetSum_coeff]
    exact Finset.sum_congr rfl fun σ _ => (hterm σ).2

private lemma succAbove_val_of_lt {n : ℕ} (p : Fin (n + 1)) (x : Fin n) (h : x.1 < p.1) :
    (p.succAbove x).1 = x.1 := by
  rw [Fin.succAbove_of_castSucc_lt p x (by simpa [Fin.lt_def] using h)]; rfl

private lemma succAbove_val_of_le {n : ℕ} (p : Fin (n + 1)) (x : Fin n) (h : p.1 ≤ x.1) :
    (p.succAbove x).1 = x.1 + 1 := by
  rw [Fin.succAbove_of_le_castSucc p x (by simpa [Fin.le_def] using h)]; rfl

private lemma clause8 (Q : ℂ[X]) (hQ : Q.Monic) (hd : 2 ≤ Q.natDegree) :
    let d := Q.natDegree
    (∀ α : ℂ, α ≠ (d : ℂ) →
      ∃ Dz : ℂ[X], Dz.natDegree ≤ 2 * d - 2 ∧
        Dz.coeff (2 * d - 2) = (d : ℂ) ^ 2 * (derivative Q).discr ∧
        ∀ z : ℂ, Dz.eval z = (fGen Q α z).discr) ∧
    (∀ z : ℂ,
      ∃ Da : ℂ[X], Da.natDegree ≤ 2 * d - 2 ∧
        Da.coeff (2 * d - 2) = Q.discr ∧
        ∀ α : ℂ, α ≠ (d : ℂ) → Da.eval α = (fGen Q α z).discr) := by
  intro d
  have hdp := derivative_natDegree_and_lc hQ (by omega)
  have hd2p := deriv2_natDegree_and_lc hQ hd
  set N := (d - 1) + d
  have hN_eq : N = 2 * d - 1 := by omega
  let rowDeg : Fin N → ℕ := fun i => if i.1 = 2 * d - 2 then 0 else 1
  have hsum_deg : ∑ i : Fin N, rowDeg i = 2 * d - 2 := by
    have hcard : (Finset.univ.filter fun i : Fin N => ¬ i.1 = 2 * d - 2).card = 2 * d - 2 := by
      have hfilt : (Finset.univ.filter fun i : Fin N => i.1 = 2 * d - 2) =
          {⟨2 * d - 2, by omega⟩} := by
        ext i; simp [Fin.ext_iff]
      have hcompl := Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (p := fun i : Fin N => i.1 = 2 * d - 2)
      rw [hfilt, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcompl
      have hN : N = 2 * d - 1 := hN_eq
      omega
    calc ∑ i : Fin N, rowDeg i
        = ∑ i : Fin N, if ¬ i.1 = 2 * d - 2 then (1 : ℕ) else 0 :=
          Finset.sum_congr rfl fun i _ => by dsimp only [rowDeg]; split_ifs <;> omega
      _ = (Finset.univ.filter fun i : Fin N => ¬ i.1 = 2 * d - 2).card := by
          rw [Finset.sum_boole, Nat.cast_id]
      _ = 2 * d - 2 := hcard
  have hcoeff_ev : ∀ (F : ℂ[X][X]) (t : ℂ) (k : ℕ),
      evalRingHom t (F.coeff k) = (F.map (evalRingHom t)).coeff k := fun F t k => by
    simp [coeff_map]
  constructor
  · -- Polynomial in z for fixed α ≠ d
    intro α hα
    let Fz : ℂ[X][X] := C (C α) * Q.map C + (C X - X) * (derivative Q).map C
    let Mz : Matrix (Fin N) (Fin N) ℂ[X] :=
      ((derivative Fz).sylvester Fz (d - 1) d).updateRow ⟨2 * d - 2, by omega⟩
        (fun j => if j.1 = d - 2 then 1 else if j.1 = 2 * d - 2 then C (d : ℂ) else 0)
    let Dz : ℂ[X] := (-1 : ℂ[X]) ^ (d * (d - 1) / 2) * Mz.det
    have hFz_ev : ∀ z : ℂ, Fz.map (evalRingHom z) = fGen Q α z := by
      intro z; dsimp only [Fz, fGen]
      simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_map,
        show (evalRingHom z).comp C = RingHom.id ℂ by ext; simp]
    have hMz_bd : ∀ i j : Fin N, (Mz i j).natDegree ≤ rowDeg i := by
      intro i j
      dsimp only [Mz, rowDeg]
      by_cases hi : i.1 = 2 * d - 2
      · have hif : i = ⟨2 * d - 2, by omega⟩ := Fin.ext hi
        rw [if_pos hi, hif, Matrix.updateRow_self]
        split_ifs <;> simp
      · rw [if_neg hi, Matrix.updateRow_ne (fun h => hi (congrArg Fin.val h))]
        have hF_bd : ∀ k : ℕ, (Fz.coeff k).natDegree ≤ 1 := by
          intro k; dsimp only [Fz]
          rw [coeff_add, coeff_C_mul, sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul_ite]
          refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · rw [coeff_map]; exact (natDegree_C_mul_le _ _).trans (by simp)
          · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
            · rw [coeff_map]; exact (natDegree_mul_le).trans (by simp)
            · split_ifs
              · simp
              · rw [coeff_map]; simp
        have hdF_bd : ∀ k : ℕ, ((derivative Fz).coeff k).natDegree ≤ 1 := fun k => by
          rw [coeff_derivative, show ((k : ℂ[X]) + 1) = C ((k : ℂ) + 1) by simp, mul_comm]
          exact (natDegree_C_mul_le _ _).trans (hF_bd (k + 1))
        simp only [sylvester, Matrix.of_apply]
        cases j using Fin.addCases with
        | left j =>
          simp only [Fin.addCases_left]
          split_ifs
          · exact hF_bd _
          · simp
        | right j =>
          simp only [Fin.addCases_right]
          split_ifs
          · exact hdF_bd _
          · simp
    have hdet_info := det_poly_natDegree_and_coeff Mz rowDeg hMz_bd
    rw [hsum_deg] at hdet_info
    refine ⟨Dz, ?_, ?_, ?_⟩
    · dsimp only [Dz]
      refine (natDegree_mul_le).trans ?_
      have : ((-1 : ℂ[X]) ^ (d * (d - 1) / 2)).natDegree = 0 := by simp
      rw [this, zero_add]; exact hdet_info.1
    · -- Leading coeff of z^(2d-2) equals d^2 * (derivative Q).discr
      dsimp only [Dz]
      have hsgn_eq : (-1 : ℂ[X]) ^ (d * (d - 1) / 2) = C ((-1 : ℂ) ^ (d * (d - 1) / 2)) := by
        simp [map_pow]
      rw [hsgn_eq, coeff_C_mul, hdet_info.2]
      let Mtop : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => (Mz i j).coeff (rowDeg i)
      have hFz_c1 : ∀ k : ℕ, (Fz.coeff k).coeff 1 = (derivative Q).coeff k := by
        intro k; dsimp only [Fz]
        rw [coeff_add, coeff_C_mul, coeff_map, sub_mul, coeff_sub, coeff_C_mul, coeff_map, coeff_X_mul_ite,
          coeff_add, coeff_sub, coeff_C_mul, show (C (Q.coeff k)).coeff 1 = 0 by simp,
          mul_zero, zero_add, mul_comm X, coeff_C_mul, coeff_X_one, mul_one]
        split_ifs
        · simp
        · rw [coeff_map]; simp
      have hdFz_c1 : ∀ k : ℕ, ((derivative Fz).coeff k).coeff 1 =
          (derivative (derivative Q)).coeff k := by
        intro k
        rw [coeff_derivative, coeff_derivative,
          show ((k : ℂ[X]) + 1) = C ((k : ℂ) + 1) by simp,
          mul_comm, coeff_C_mul, hFz_c1 (k + 1), mul_comm]
      have hMtop_eq : Mtop =
          ((derivative (derivative Q)).sylvester (derivative Q) (d - 1) d).updateRow
            ⟨2 * d - 2, by omega⟩
            (fun j => if j.1 = d - 2 then 1 else if j.1 = 2 * d - 2 then (d : ℂ) else 0) := by
        ext i j
        dsimp only [Mtop, Mz, rowDeg, Matrix.of_apply]
        by_cases hi : i.1 = 2 * d - 2
        · have hif : i = ⟨2 * d - 2, by omega⟩ := Fin.ext hi
          rw [if_pos hi, hif, Matrix.updateRow_self, Matrix.updateRow_self]
          split_ifs <;> simp
        · rw [if_neg hi, Matrix.updateRow_ne (fun h => hi (congrArg Fin.val h)),
            Matrix.updateRow_ne (fun h => hi (congrArg Fin.val h))]
          simp only [sylvester, Matrix.of_apply]
          cases j using Fin.addCases with
          | left j =>
            simp only [Fin.addCases_left]
            split_ifs
            · exact hFz_c1 _
            · simp
          | right j =>
            simp only [Fin.addCases_right]
            split_ifs
            · exact hdFz_c1 _
            · simp
      change (-1 : ℂ) ^ (d * (d - 1) / 2) * Mtop.det = (d : ℂ) ^ 2 * (derivative Q).discr
      rw [hMtop_eq]
      -- Subtract d * row (2d - 2) from row (2d - 3) to isolate -d at (2d - 3, 2d - 2)
      let iLast : Fin N := ⟨2 * d - 2, by omega⟩
      let iPrev : Fin N := ⟨2 * d - 3, by omega⟩
      let jLast : Fin N := ⟨2 * d - 2, by omega⟩
      let jMid : Fin N := ⟨d - 2, by omega⟩
      let A := ((derivative (derivative Q)).sylvester (derivative Q) (d - 1) d).updateRow iLast
        (fun j => if j.1 = d - 2 then 1 else if j.1 = 2 * d - 2 then (d : ℂ) else 0)
      let B := A.updateRow iPrev (A iPrev + (-(d : ℂ)) • A iLast)
      have hdet_AB : B.det = A.det :=
        Matrix.det_updateRow_add_smul_self A (by intro h; have := congrArg Fin.val h; dsimp [iPrev, iLast] at this; omega) (-(d : ℂ))
      rw [← hdet_AB]
      have hrow_prev : ∀ j : Fin N, B iPrev j = if j = jLast then -(d : ℂ) else 0 := by
        intro j
        dsimp only [B, A]
        rw [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.updateRow_self, Matrix.updateRow_ne (by intro h; have := congrArg Fin.val h; dsimp [iPrev, iLast] at this; omega)]
        simp only [sylvester, Matrix.of_apply, iPrev, jLast]
        cases j using Fin.addCases with
        | left j =>
          simp only [Fin.addCases_left]
          have hne_l : (j.castAdd d : Fin N) ≠ ⟨2 * d - 2, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          rw [if_neg hne_l, if_neg (by simp; omega : ¬ ((j.castAdd d : Fin N).1 = 2 * d - 2))]
          by_cases hjm : j.1 = d - 2
          · have hin : (2 * d - 3 : ℕ) ∈ Set.Icc j.1 (j.1 + d) := ⟨by omega, by omega⟩
            rw [if_pos hin, if_pos (by simp [hjm] : (j.castAdd d : Fin N).1 = d - 2),
              show 2 * d - 3 - j.1 = d - 1 by omega,
              show (derivative Q).coeff (d - 1) = (d : ℂ) by rw [← hdp.1, ← leadingCoeff, hdp.2]]
            ring
          · rw [if_neg (by simp [hjm] : ¬ ((j.castAdd d : Fin N).1 = d - 2))]
            split_ifs with hin
            · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdp.1]; omega)]; ring
            · ring
        | right j =>
          simp only [Fin.addCases_right]
          rw [if_neg (by simp; omega : ¬ ((Fin.natAdd (d - 1) j : Fin N).1 = d - 2))]
          by_cases hjl : j.1 = d - 1
          · have hin : (2 * d - 3 : ℕ) ∈ Set.Icc j.1 (j.1 + (d - 1)) := ⟨by omega, by omega⟩
            have hje : Fin.natAdd (d - 1) j = ⟨2 * d - 2, by omega⟩ := Fin.ext (by simp; omega)
            rw [if_pos hin, hje, if_pos rfl, if_pos (by simp),
              show 2 * d - 3 - j.1 = d - 2 by omega,
              show (derivative (derivative Q)).coeff (d - 2) = (d : ℂ) * ((d : ℂ) - 1) by
                rw [← hd2p.1, ← leadingCoeff, hd2p.2]]
            ring
          · have hne_l : Fin.natAdd (d - 1) j ≠ ⟨2 * d - 2, by omega⟩ := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            rw [if_neg hne_l, if_neg (by simp; omega : ¬ ((Fin.natAdd (d - 1) j : Fin N).1 = 2 * d - 2))]
            split_ifs with hin
            · rw [coeff_eq_zero_of_natDegree_lt (by rw [hd2p.1]; omega)]; ring
            · ring
      -- Expand B.det along row iPrev, then along the last row iLast' of the minor
      let eB : Fin N ≃ Fin ((2 * d - 2) + 1) := finCongr (by omega)
      let B' : Matrix (Fin ((2 * d - 2) + 1)) (Fin ((2 * d - 2) + 1)) ℂ := B.reindex eB eB
      let iPrev' : Fin ((2 * d - 2) + 1) := eB iPrev
      let jLast' : Fin ((2 * d - 2) + 1) := eB jLast
      have hdet_BB' : B.det = B'.det := (Matrix.det_reindex_self eB B).symm
      have hrow_prev' : ∀ j : Fin ((2 * d - 2) + 1), B' iPrev' j = if j = jLast' then -(d : ℂ) else 0 := by
        intro j
        dsimp only [B', iPrev', jLast', Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [Equiv.symm_apply_apply, hrow_prev]
        simp [Equiv.symm_apply_eq]
      rw [hdet_BB', Matrix.det_succ_row B' iPrev', Finset.sum_eq_single jLast']
      · rw [hrow_prev' jLast', if_pos rfl]
        let C : Matrix (Fin (2 * d - 2)) (Fin (2 * d - 2)) ℂ :=
          B'.submatrix iPrev'.succAbove jLast'.succAbove
        let iLast' : Fin (2 * d - 2) := ⟨2 * d - 3, by omega⟩
        let jMid' : Fin (2 * d - 2) := ⟨d - 2, by omega⟩
        have hrow_last' : ∀ j : Fin (2 * d - 2), C iLast' j = if j = jMid' then 1 else 0 := by
          intro j
          dsimp only [C, B', Matrix.reindex_apply, Matrix.submatrix_apply]
          have hi_val : (eB.symm (iPrev'.succAbove iLast')).1 = 2 * d - 2 := by
            have h1 : (iPrev'.succAbove iLast').1 = 2 * d - 2 := by
              rw [succAbove_val_of_le iPrev' iLast' (by change 2 * d - 3 ≤ 2 * d - 3; omega)]
              change (2 * d - 3) + 1 = 2 * d - 2; omega
            simpa [eB] using h1
          have hi_eq : eB.symm (iPrev'.succAbove iLast') = iLast := Fin.ext hi_val
          rw [hi_eq]
          dsimp only [B, A]
          rw [Matrix.updateRow_ne (by intro h; have := congrArg Fin.val h; dsimp [iLast, iPrev] at this; omega),
            Matrix.updateRow_self]
          have hj_lt : j.1 < 2 * d - 2 := j.2
          have hj_eq : (eB.symm (jLast'.succAbove j)).1 = j.1 := by
            have h1 : (jLast'.succAbove j).1 = j.1 := by
              simp [Fin.succAbove, jLast', jLast, eB, Fin.lt_def]
            simpa [eB] using h1
          rw [hj_eq, if_neg (by omega : j.1 ≠ 2 * d - 2)]
          by_cases hjm : j.1 = d - 2
          · rw [if_pos hjm, if_pos (Fin.ext hjm)]
          · rw [if_neg hjm, if_neg (fun h => hjm (congrArg Fin.val h))]
        let eC : Fin (2 * d - 2) ≃ Fin ((2 * d - 3) + 1) := finCongr (by dsimp [d]; omega)
        let C' : Matrix (Fin ((2 * d - 3) + 1)) (Fin ((2 * d - 3) + 1)) ℂ := C.reindex eC eC
        let iLast'' : Fin ((2 * d - 3) + 1) := eC iLast'
        let jMid'' : Fin ((2 * d - 3) + 1) := eC jMid'
        have hdet_CC' : C.det = C'.det := (Matrix.det_reindex_self eC C).symm
        have hrow_last'' : ∀ j : Fin ((2 * d - 3) + 1), C' iLast'' j = if j = jMid'' then 1 else 0 := by
          intro j
          dsimp only [C', iLast'', jMid'', Matrix.reindex_apply, Matrix.submatrix_apply]
          rw [Equiv.symm_apply_apply, hrow_last']
          simp [Equiv.symm_apply_eq]
        rw [show (B'.submatrix iPrev'.succAbove jLast'.succAbove).det = C.det from rfl,
          hdet_CC', Matrix.det_succ_row C' iLast'', Finset.sum_eq_single jMid'']
        · rw [hrow_last'' jMid'', if_pos rfl, mul_one]
          let D : Matrix (Fin ((d - 2) + (d - 1))) (Fin ((d - 2) + (d - 1))) ℂ :=
            (C'.submatrix iLast''.succAbove jMid''.succAbove).reindex
              (finCongr (by omega)) (finCongr (by omega))
          have hdet_D : (C'.submatrix iLast''.succAbove jMid''.succAbove).det = D.det :=
            (Matrix.det_reindex_self (finCongr (by omega)) _).symm
          rw [hdet_D]
          have hD_eq : D = (derivative (derivative Q)).sylvester (derivative Q) (d - 2) (d - 1) := by
            ext i j
            dsimp only [D, C', C, B', Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm,
              finCongr_apply]
            have hi_val : (eB.symm (iPrev'.succAbove (eC.symm (iLast''.succAbove ⟨i.1, by omega⟩)))).1 = i.1 := by
              have hi_lt : i.1 < 2 * d - 3 := by dsimp [d]; omega
              have h1 : (iLast''.succAbove ⟨i.1, by omega⟩).1 = i.1 :=
                succAbove_val_of_lt iLast'' ⟨i.1, by omega⟩
                  (by change i.1 < 2 * d - 3; exact hi_lt)
              have h2 : (eC.symm (iLast''.succAbove ⟨i.1, by omega⟩)).1 = i.1 := by
                change (iLast''.succAbove ⟨i.1, by omega⟩).1 = i.1; exact h1
              have h3 : (iPrev'.succAbove (eC.symm (iLast''.succAbove ⟨i.1, by omega⟩))).1 = i.1 := by
                rw [succAbove_val_of_lt iPrev' _ (by rw [h2]; change i.1 < 2 * d - 3; exact hi_lt), h2]
              exact h3
            have hi_ne_prev : eB.symm (iPrev'.succAbove (eC.symm (iLast''.succAbove ⟨i.1, by omega⟩))) ≠ iPrev := by
              intro h; have := congrArg Fin.val h; rw [hi_val] at this; dsimp [iPrev] at this; omega
            have hi_ne_last : eB.symm (iPrev'.succAbove (eC.symm (iLast''.succAbove ⟨i.1, by omega⟩))) ≠ iLast := by
              intro h; have := congrArg Fin.val h; rw [hi_val] at this; dsimp [iLast] at this; omega
            have hfin_i : (finCongr (by omega : (d - 2) + (d - 1) = 2 * d - 3)) i =
                (⟨i.1, by omega⟩ : Fin (2 * d - 3)) := Fin.ext rfl
            rw [hfin_i]
            change B (eB.symm (iPrev'.succAbove (eC.symm (iLast''.succAbove ⟨i.1, by omega⟩))))
              (eB.symm (jLast'.succAbove (eC.symm (jMid''.succAbove ((finCongr _) j))))) = _
            dsimp only [B, A]
            rw [Matrix.updateRow_ne hi_ne_prev, Matrix.updateRow_ne hi_ne_last]
            simp only [sylvester, Matrix.of_apply]
            cases j using Fin.addCases with
            | left j =>
              have hfin_j : (finCongr (by omega : (d - 2) + (d - 1) = 2 * d - 3)) (Fin.castAdd (d - 1) j) =
                  (⟨j.1, by omega⟩ : Fin (2 * d - 3)) := Fin.ext (by simp)
              rw [hfin_j]
              have hj_val : (eB.symm (jLast'.succAbove (eC.symm (jMid''.succAbove ⟨j.1, by omega⟩)))).1 = j.1 := by
                have hj_lt : j.1 < d - 2 := j.2
                have h1 : (jMid''.succAbove ⟨j.1, by omega⟩).1 = j.1 :=
                  succAbove_val_of_lt jMid'' ⟨j.1, by omega⟩
                    (by change j.1 < d - 2; exact hj_lt)
                have h2 : (eC.symm (jMid''.succAbove ⟨j.1, by omega⟩)).1 = j.1 := by
                  change (jMid''.succAbove ⟨j.1, by omega⟩).1 = j.1; exact h1
                have h3 : (jLast'.succAbove (eC.symm (jMid''.succAbove ⟨j.1, by omega⟩))).1 = j.1 := by
                  rw [succAbove_val_of_lt jLast' _ (by rw [h2]; change j.1 < 2 * d - 2; omega), h2]
                exact h3
              have hje : eB.symm (jLast'.succAbove (eC.symm (jMid''.succAbove ⟨j.1, by omega⟩))) =
                  (⟨j.1, by omega⟩ : Fin (d - 1)).castAdd d :=
                Fin.ext (by rw [hj_val]; simp)
              rw [hje]
              simp only [Fin.addCases_left, hi_val, Set.mem_Icc]
              by_cases hin1 : j.1 ≤ i.1 ∧ i.1 ≤ j.1 + (d - 1)
              · rw [if_pos hin1, if_pos ⟨hin1.1, by omega⟩]
              · rw [if_neg hin1]
                by_cases hin2 : j.1 ≤ i.1 ∧ i.1 ≤ j.1 + d
                · rw [if_pos hin2]
                  exact coeff_eq_zero_of_natDegree_lt (by rw [hdp.1]; omega)
                · rw [if_neg hin2]
            | right j =>
              have hfin_j : (finCongr (by omega : (d - 2) + (d - 1) = 2 * d - 3)) (Fin.natAdd (d - 2) j) =
                  (⟨(d - 2) + j.1, by omega⟩ : Fin (2 * d - 3)) := Fin.ext (by simp)
              rw [hfin_j]
              have hj_val : (eB.symm (jLast'.succAbove (eC.symm (jMid''.succAbove ⟨(d - 2) + j.1, by omega⟩)))).1 =
                  (d - 1) + j.1 := by
                have h1 : (jMid''.succAbove ⟨(d - 2) + j.1, by omega⟩).1 = (d - 2) + j.1 + 1 :=
                  succAbove_val_of_le jMid'' ⟨(d - 2) + j.1, by omega⟩
                    (by change d - 2 ≤ (d - 2) + j.1; omega)
                have h2 : (eC.symm (jMid''.succAbove ⟨(d - 2) + j.1, by omega⟩)).1 = (d - 2) + j.1 + 1 := by
                  change (jMid''.succAbove ⟨(d - 2) + j.1, by omega⟩).1 = (d - 2) + j.1 + 1; exact h1
                have h3 : (jLast'.succAbove (eC.symm (jMid''.succAbove ⟨(d - 2) + j.1, by omega⟩))).1 =
                    (d - 2) + j.1 + 1 := by
                  rw [succAbove_val_of_lt jLast' _ (by rw [h2]; change (d - 2) + j.1 + 1 < 2 * d - 2; omega), h2]
                change (jLast'.succAbove (eC.symm (jMid''.succAbove ⟨(d - 2) + j.1, by omega⟩))).1 = (d - 1) + j.1
                omega
              have hje : eB.symm (jLast'.succAbove (eC.symm (jMid''.succAbove ⟨(d - 2) + j.1, by omega⟩))) =
                  Fin.natAdd (d - 1) (⟨j.1, by omega⟩ : Fin d) :=
                Fin.ext (by rw [hj_val]; simp)
              rw [hje]
              simp only [Fin.addCases_right, hi_val, Set.mem_Icc]
              by_cases hin1 : j.1 ≤ i.1 ∧ i.1 ≤ j.1 + (d - 2)
              · rw [if_pos hin1, if_pos ⟨hin1.1, by omega⟩]
              · rw [if_neg hin1]
                by_cases hin2 : j.1 ≤ i.1 ∧ i.1 ≤ j.1 + (d - 1)
                · rw [if_pos hin2]
                  exact coeff_eq_zero_of_natDegree_lt (by rw [hd2p.1]; omega)
                · rw [if_neg hin2]
          rw [hD_eq, show ((derivative (derivative Q)).sylvester (derivative Q) (d - 2) (d - 1)).det =
              resultant (derivative (derivative Q)) (derivative Q) (d - 2) (d - 1) from rfl,
            resultant_comm,
            show (-1 : ℂ) ^ ((d - 2) * (d - 1)) = 1 from Even.neg_one_pow (by
              have := Nat.even_mul_pred_self (d - 1)
              rwa [show d - 1 - 1 = d - 2 by omega, mul_comm] at this),
            one_mul, resultant_deriv_deriv2 hQ hd]
          have hsgn_prev : (-1 : ℂ) ^ (iPrev'.1 + jLast'.1) = -1 := by
            have : iPrev'.1 + jLast'.1 = (2 * d - 3) + (2 * d - 2) := by
              simp [iPrev', jLast', iPrev, jLast, eB]
            rw [this]
            exact Odd.neg_one_pow ⟨2 * d - 3, by omega⟩
          have hsgn_mid : (-1 : ℂ) ^ (iLast''.1 + jMid''.1) = (-1 : ℂ) ^ (d - 1) := by
            have : iLast''.1 + jMid''.1 = (2 * d - 3) + (d - 2) := by
              simp [iLast'', jMid'', iLast', jMid', eC]
            rw [this, show (2 * d - 3) + (d - 2) = 2 * (d - 2) + (d - 1) by omega,
              pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
          rw [hsgn_prev, hsgn_mid]
          have htri : (-1 : ℂ) ^ (d * (d - 1) / 2) * (-1 : ℂ) ^ (d - 1) *
              (-1 : ℂ) ^ ((d - 1) * (d - 2) / 2) = 1 := by
            rw [← pow_add, ← pow_add]
            have hpar : d * (d - 1) / 2 + (d - 1) + (d - 1) * (d - 2) / 2 = d * (d - 1) := by
              have hd1 : 2 ∣ d * (d - 1) := (Nat.even_mul_pred_self d).two_dvd
              have hd2 : 2 ∣ (d - 1) * (d - 2) := by
                have := (Nat.even_mul_pred_self (d - 1)).two_dvd
                rwa [show d - 1 - 1 = d - 2 by omega] at this
              have h2 : 2 * (d * (d - 1) / 2 + (d - 1) + (d - 1) * (d - 2) / 2) =
                  2 * (d * (d - 1)) := by
                rw [mul_add, mul_add, Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
                zify [show 1 ≤ d by omega, show 2 ≤ d by omega]; ring
              omega
            rw [hpar]
            exact Even.neg_one_pow (Nat.even_mul_pred_self d)
          calc (-1 : ℂ) ^ (d * (d - 1) / 2) *
                (-1 * -(d : ℂ) * ((-1 : ℂ) ^ (d - 1) *
                  ((-1 : ℂ) ^ ((d - 1) * (d - 2) / 2) * (d : ℂ) * (derivative Q).discr)))
              = ((-1 : ℂ) ^ (d * (d - 1) / 2) * (-1 : ℂ) ^ (d - 1) *
                  (-1 : ℂ) ^ ((d - 1) * (d - 2) / 2)) * ((d : ℂ) ^ 2 * (derivative Q).discr) := by
                ring
            _ = (d : ℂ) ^ 2 * (derivative Q).discr := by rw [htri, one_mul]
        · intro j _ hne; rw [hrow_last'' j, if_neg hne, mul_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hne; rw [hrow_prev' j, if_neg hne, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro z
      dsimp only [Dz]
      rw [eval_mul, eval_pow, eval_neg, eval_one,
        show Mz.det.eval z = evalRingHom z Mz.det from rfl, RingHom.map_det]
      have hf := fGen_natDegree_and_lc hQ hd hα z
      let eZ : Fin ((fGen Q α z).natDegree - 1 + (fGen Q α z).natDegree) ≃ Fin N :=
        finCongr (by rw [hf.1])
      have hmap : (evalRingHom z).mapMatrix Mz = (fGen Q α z).sylvesterDeriv.reindex eZ eZ := by
        ext i j
        dsimp only [Mz, sylvesterDeriv, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [dif_neg (by rw [hf.1]; omega)]
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
        by_cases hi : i.1 = 2 * d - 2
        · have hif : i = ⟨2 * d - 2, by omega⟩ := Fin.ext hi
          have hif' : eZ.symm i = ⟨2 * (fGen Q α z).natDegree - 2, by rw [hf.1]; omega⟩ :=
            Fin.ext (by simp [eZ, hi, hf.1, d])
          rw [hif', Matrix.updateRow_self, hif, Matrix.updateRow_self]
          simp only [eZ, finCongr_symm, finCongr_apply, Fin.val_cast, hf.1, d]
          split_ifs <;> simp
        · rw [Matrix.updateRow_ne (fun h => hi (congrArg Fin.val h)),
            Matrix.updateRow_ne (fun h => hi (by have := congrArg Fin.val h; simp [eZ, hf.1] at this; exact this))]
          simp only [sylvester, Matrix.of_apply]
          cases j using Fin.addCases with
          | left j =>
            have hj_eq : eZ.symm (j.castAdd d) =
                Fin.castAdd (fGen Q α z).natDegree ⟨j.1, by rw [hf.1]; exact j.2⟩ :=
              Fin.ext (by simp [eZ])
            rw [hj_eq]
            simp only [Fin.addCases_left, hf.1, eZ, finCongr_symm, finCongr_apply, Fin.val_cast]
            split_ifs
            · rw [hcoeff_ev, hFz_ev]
            · simp
          | right j =>
            have hj_eq : eZ.symm (Fin.natAdd (d - 1) j) =
                Fin.natAdd ((fGen Q α z).natDegree - 1) ⟨j.1, by rw [hf.1]; exact j.2⟩ :=
              Fin.ext (by simp [eZ, d, hf.1])
            rw [hj_eq]
            simp only [Fin.addCases_right, hf.1, eZ, finCongr_symm, finCongr_apply, Fin.val_cast]
            split_ifs
            · rw [hcoeff_ev, ← derivative_map, hFz_ev]
            · simp
      rw [hmap, Matrix.det_reindex_self, mul_comm, show d = (fGen Q α z).natDegree from hf.1.symm, ← discr]
  · -- Polynomial in α for fixed z
    intro z
    let Fa : ℂ[X][X] := C X * Q.map C + (C (C z) - X) * (derivative Q).map C
    let Ma : Matrix (Fin N) (Fin N) ℂ[X] :=
      ((derivative Fa).sylvester Fa (d - 1) d).updateRow ⟨2 * d - 2, by omega⟩
        (fun j => if j.1 = d - 2 then 1 else if j.1 = 2 * d - 2 then C (d : ℂ) else 0)
    let Da : ℂ[X] := (-1 : ℂ[X]) ^ (d * (d - 1) / 2) * Ma.det
    have hFa_ev : ∀ α : ℂ, Fa.map (evalRingHom α) = fGen Q α z := by
      intro α; dsimp only [Fa, fGen]
      simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_map,
        show (evalRingHom α).comp C = RingHom.id ℂ by ext; simp]
    have hMa_bd : ∀ i j : Fin N, (Ma i j).natDegree ≤ rowDeg i := by
      intro i j
      dsimp only [Ma, rowDeg]
      by_cases hi : i.1 = 2 * d - 2
      · have hif : i = ⟨2 * d - 2, by omega⟩ := Fin.ext hi
        rw [if_pos hi, hif, Matrix.updateRow_self]
        split_ifs <;> simp
      · rw [if_neg hi, Matrix.updateRow_ne (fun h => hi (congrArg Fin.val h))]
        have hF_bd : ∀ k : ℕ, (Fa.coeff k).natDegree ≤ 1 := by
          intro k; dsimp only [Fa]
          rw [coeff_add, coeff_C_mul, coeff_map, sub_mul, coeff_sub, coeff_C_mul, coeff_map, coeff_X_mul_ite]
          refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact (natDegree_mul_le).trans (by simp)
          · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
            · exact (natDegree_C_mul_le _ _).trans (by simp)
            · split_ifs
              · simp
              · rw [coeff_map]; simp
        have hdF_bd : ∀ k : ℕ, ((derivative Fa).coeff k).natDegree ≤ 1 := fun k => by
          rw [coeff_derivative, show ((k : ℂ[X]) + 1) = C ((k : ℂ) + 1) by simp, mul_comm]
          exact (natDegree_C_mul_le _ _).trans (hF_bd (k + 1))
        simp only [sylvester, Matrix.of_apply]
        cases j using Fin.addCases with
        | left j =>
          simp only [Fin.addCases_left]
          split_ifs
          · exact hF_bd _
          · simp
        | right j =>
          simp only [Fin.addCases_right]
          split_ifs
          · exact hdF_bd _
          · simp
    have hdet_info := det_poly_natDegree_and_coeff Ma rowDeg hMa_bd
    rw [hsum_deg] at hdet_info
    refine ⟨Da, ?_, ?_, ?_⟩
    · dsimp only [Da]
      refine (natDegree_mul_le).trans ?_
      have : ((-1 : ℂ[X]) ^ (d * (d - 1) / 2)).natDegree = 0 := by simp
      rw [this, zero_add]; exact hdet_info.1
    · dsimp only [Da]
      have hsgn_eq : (-1 : ℂ[X]) ^ (d * (d - 1) / 2) = C ((-1 : ℂ) ^ (d * (d - 1) / 2)) := by
        simp [map_pow]
      rw [hsgn_eq, coeff_C_mul, hdet_info.2]
      have hFa_c1 : ∀ k : ℕ, (Fa.coeff k).coeff 1 = Q.coeff k := by
        intro k; dsimp only [Fa]
        rw [coeff_add, coeff_C_mul, coeff_map, sub_mul, coeff_sub, coeff_C_mul, coeff_map, coeff_X_mul_ite,
          coeff_add, coeff_sub, mul_comm X, coeff_C_mul, coeff_X_one, mul_one,
          coeff_C_mul, show (C ((derivative Q).coeff k)).coeff 1 = 0 by simp,
          mul_zero, zero_sub]
        split_ifs
        · simp
        · rw [coeff_map]; simp
      have hdFa_c1 : ∀ k : ℕ, ((derivative Fa).coeff k).coeff 1 = (derivative Q).coeff k := by
        intro k
        rw [coeff_derivative, coeff_derivative,
          show ((k : ℂ[X]) + 1) = C ((k : ℂ) + 1) by simp,
          mul_comm, coeff_C_mul, hFa_c1 (k + 1), mul_comm]
      have hMtop_eq : (Matrix.of fun i j => (Ma i j).coeff (rowDeg i)) = Q.sylvesterDeriv := by
        ext i j
        dsimp only [Ma, rowDeg, sylvesterDeriv, Matrix.of_apply]
        rw [dif_neg (by omega : d ≠ 0)]
        by_cases hi : i.1 = 2 * d - 2
        · have hif : i = ⟨2 * d - 2, by omega⟩ := Fin.ext hi
          rw [if_pos hi, hif, Matrix.updateRow_self, Matrix.updateRow_self]
          split_ifs <;> simp [d]
        · rw [if_neg hi, Matrix.updateRow_ne (fun h => hi (congrArg Fin.val h)),
            Matrix.updateRow_ne (fun h => hi (congrArg Fin.val h))]
          simp only [sylvester, Matrix.of_apply]
          cases j using Fin.addCases with
          | left j =>
            simp only [Fin.addCases_left]
            have hdef : Fin.addCases
                (fun j₁ : Fin (Q.natDegree - 1) => if i.1 ∈ Set.Icc j₁.1 (j₁.1 + Q.natDegree) then Q.coeff (i.1 - j₁.1) else 0)
                (fun j₁ : Fin Q.natDegree => if i.1 ∈ Set.Icc j₁.1 (j₁.1 + (Q.natDegree - 1)) then (derivative Q).coeff (i.1 - j₁.1) else 0)
                (Fin.castAdd Q.natDegree ⟨j.1, j.2⟩) =
                if i.1 ∈ Set.Icc j.1 (j.1 + Q.natDegree) then Q.coeff (i.1 - j.1) else 0 := by
              rw [Fin.addCases_left]
            rw [show (Fin.castAdd d j : Fin (Q.natDegree - 1 + Q.natDegree)) =
              Fin.castAdd Q.natDegree ⟨j.1, j.2⟩ from rfl, hdef]
            split_ifs
            · exact hFa_c1 _
            · simp
          | right j =>
            simp only [Fin.addCases_right]
            have hdef : Fin.addCases
                (fun j₁ : Fin (Q.natDegree - 1) => if i.1 ∈ Set.Icc j₁.1 (j₁.1 + Q.natDegree) then Q.coeff (i.1 - j₁.1) else 0)
                (fun j₁ : Fin Q.natDegree => if i.1 ∈ Set.Icc j₁.1 (j₁.1 + (Q.natDegree - 1)) then (derivative Q).coeff (i.1 - j₁.1) else 0)
                (Fin.natAdd (Q.natDegree - 1) ⟨j.1, j.2⟩) =
                if i.1 ∈ Set.Icc j.1 (j.1 + (Q.natDegree - 1)) then (derivative Q).coeff (i.1 - j.1) else 0 := by
              rw [Fin.addCases_right]
            rw [show (Fin.natAdd (d - 1) j : Fin (Q.natDegree - 1 + Q.natDegree)) =
              Fin.natAdd (Q.natDegree - 1) ⟨j.1, j.2⟩ from rfl, hdef]
            split_ifs
            · exact hdFa_c1 _
            · simp
      rw [hMtop_eq, mul_comm, ← discr]
    · intro α hα
      dsimp only [Da]
      rw [eval_mul, eval_pow, eval_neg, eval_one,
        show Ma.det.eval α = evalRingHom α Ma.det from rfl, RingHom.map_det]
      have hf := fGen_natDegree_and_lc hQ hd hα z
      let eA : Fin ((fGen Q α z).natDegree - 1 + (fGen Q α z).natDegree) ≃ Fin N :=
        finCongr (by rw [hf.1])
      have hmap : (evalRingHom α).mapMatrix Ma = (fGen Q α z).sylvesterDeriv.reindex eA eA := by
        ext i j
        dsimp only [Ma, sylvesterDeriv, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [dif_neg (by rw [hf.1]; omega)]
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
        by_cases hi : i.1 = 2 * d - 2
        · have hif : i = ⟨2 * d - 2, by omega⟩ := Fin.ext hi
          have hif' : eA.symm i = ⟨2 * (fGen Q α z).natDegree - 2, by rw [hf.1]; omega⟩ :=
            Fin.ext (by simp [eA, hi, hf.1, d])
          rw [hif', Matrix.updateRow_self, hif, Matrix.updateRow_self]
          simp only [eA, finCongr_symm, finCongr_apply, Fin.val_cast, hf.1, d]
          split_ifs <;> simp
        · rw [Matrix.updateRow_ne (fun h => hi (congrArg Fin.val h)),
            Matrix.updateRow_ne (fun h => hi (by have := congrArg Fin.val h; simp [hf.1] at this; exact this))]
          simp only [sylvester, Matrix.of_apply]
          cases j using Fin.addCases with
          | left j =>
            have hj_eq : eA.symm (j.castAdd d) =
                Fin.castAdd (fGen Q α z).natDegree ⟨j.1, by rw [hf.1]; exact j.2⟩ :=
              Fin.ext (by simp [eA])
            rw [hj_eq]
            simp only [Fin.addCases_left, hf.1, eA, finCongr_symm, finCongr_apply, Fin.val_cast]
            split_ifs
            · rw [hcoeff_ev, hFa_ev]
            · simp
          | right j =>
            have hj_eq : eA.symm (Fin.natAdd (d - 1) j) =
                Fin.natAdd ((fGen Q α z).natDegree - 1) ⟨j.1, by rw [hf.1]; exact j.2⟩ :=
              Fin.ext (by simp [eA, d, hf.1])
            rw [hj_eq]
            simp only [Fin.addCases_right, hf.1, eA, finCongr_symm, finCongr_apply, Fin.val_cast]
            split_ifs
            · rw [hcoeff_ev, ← derivative_map, hFa_ev]
            · simp
      rw [hmap, Matrix.det_reindex_self, mul_comm, show d = (fGen Q α z).natDegree from hf.1.symm, ← discr]

end OMA.S_mo_379712_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_379712_c2.main :=
  ⟨OMA.S_mo_379712_c2.Proof.clause1,
   OMA.S_mo_379712_c2.Proof.clause2,
   OMA.S_mo_379712_c2.Proof.clause3,
   OMA.S_mo_379712_c2.Proof.clause4,
   OMA.S_mo_379712_c2.Proof.clause5,
   OMA.S_mo_379712_c2.Proof.clause6,
   OMA.S_mo_379712_c2.Proof.clause7,
   OMA.S_mo_379712_c2.Proof.clause8⟩
