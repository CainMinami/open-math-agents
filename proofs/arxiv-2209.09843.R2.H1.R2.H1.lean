import OMAReductions.R_arxiv_2209_09843_R2_H1_R2
import Mathlib

-- Step arxiv-2209.09843.R2.H1.R2.H1: hypothesis H1 of reduction arxiv-2209.09843.R2.H1.R2
-- Credit: @CainMinami
-- Proof method: Alessandro Baravelli (https://hexagonmath.org/2611.00674v3)
-- and M. Filaseta (On the factorization of polynomials with small Euclidean norm, 1999).

namespace OMA_Trinomial

open Polynomial Finset

/-! ### Section 1: Signed-index coefficients, polynomial reversal, and Filaseta's lemma -/

def cAt (P : ℤ[X]) (z : ℤ) : ℤ :=
  if 0 ≤ z then P.coeff z.toNat else 0

lemma cAt_nat (P : ℤ[X]) (n : ℕ) : cAt P (n : ℤ) = P.coeff n := by
  simp [cAt]

lemma cAt_of_neg (P : ℤ[X]) {z : ℤ} (hz : z < 0) : cAt P z = 0 := by
  simp [cAt, not_le.mpr hz]

lemma cAt_add (P Q : ℤ[X]) (z : ℤ) : cAt (P + Q) z = cAt P z + cAt Q z := by
  unfold cAt; split_ifs <;> simp

lemma cAt_sub (P Q : ℤ[X]) (z : ℤ) : cAt (P - Q) z = cAt P z - cAt Q z := by
  unfold cAt; split_ifs <;> simp

lemma cAt_X_pow_mul (P : ℤ[X]) (k : ℕ) (z : ℤ) :
    cAt (X ^ k * P) z = cAt P (z - k) := by
  unfold cAt
  by_cases hz : 0 ≤ z
  · rw [if_pos hz]
    by_cases hzk : (k : ℤ) ≤ z
    · have h1 : 0 ≤ z - k := by omega
      rw [if_pos h1, Polynomial.coeff_X_pow_mul']
      have hk : k ≤ z.toNat := by omega
      rw [if_pos hk]
      congr 1
      omega
    · have h1 : ¬ 0 ≤ z - k := by omega
      rw [if_neg h1, Polynomial.coeff_X_pow_mul']
      have hk : ¬ k ≤ z.toNat := by omega
      rw [if_neg hk]
  · have h1 : ¬ 0 ≤ z - k := by omega
    rw [if_neg hz, if_neg h1]

lemma cAt_bin {P : ℤ[X]} (hP : ∀ n, P.coeff n = 0 ∨ P.coeff n = 1) (z : ℤ) :
    cAt P z = 0 ∨ cAt P z = 1 := by
  unfold cAt
  split_ifs
  · exact hP z.toNat
  · exact Or.inl rfl

lemma cAt_nonneg {P : ℤ[X]} (hP : ∀ n, P.coeff n = 0 ∨ P.coeff n = 1) (z : ℤ) :
    0 ≤ cAt P z := by
  rcases cAt_bin hP z with h | h <;> omega

lemma cAt_le_one {P : ℤ[X]} (hP : ∀ n, P.coeff n = 0 ∨ P.coeff n = 1) (z : ℤ) :
    cAt P z ≤ 1 := by
  rcases cAt_bin hP z with h | h <;> omega

lemma natDegree_reverse_le {R : Type*} [Semiring R] (P : R[X]) :
    P.reverse.natDegree ≤ P.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt hn]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hn

lemma natDegree_reverse_eq {R : Type*} [Semiring R] {P : R[X]} (h0 : P.coeff 0 ≠ 0) :
    P.reverse.natDegree = P.natDegree := by
  apply le_antisymm (natDegree_reverse_le P)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [Polynomial.coeff_reverse, Polynomial.revAt_le (le_refl _), Nat.sub_self]
  exact h0

lemma reverse_reverse_eq {R : Type*} [Semiring R] {P : R[X]} (h0 : P.coeff 0 ≠ 0) :
    P.reverse.reverse = P := by
  change Polynomial.reflect P.reverse.natDegree P.reverse = P
  rw [natDegree_reverse_eq h0]
  exact Polynomial.reflect_reflect

lemma eval_one_reverse {R : Type*} [CommSemiring R] (P : R[X]) :
    P.reverse.eval 1 = P.eval 1 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_reverse_le P)),
      Polynomial.eval_eq_sum_range]
  simp only [one_pow, mul_one]
  refine Finset.sum_bij (fun k _ => P.natDegree - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_range] at hk₁ hk₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨P.natDegree - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by omega)]

lemma coeff_mul_reverse_natDegree {R : Type*} [CommSemiring R] (P : R[X]) :
    (P * P.reverse).coeff P.natDegree = ∑ k ∈ range (P.natDegree + 1), P.coeff k ^ 2 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * P.reverse.coeff j)]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [Finset.mem_range] at hk
  rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by omega)]
  have hsub : P.natDegree - (P.natDegree - k) = k := by omega
  rw [hsub, sq]

lemma filaseta_binary {C N H : ℤ[X]}
    (hCNH : C = N * H)
    (hCbin : ∀ n, C.coeff n = 0 ∨ C.coeff n = 1)
    (hC0 : C.coeff 0 = 1)
    (hN0 : N.coeff 0 = 1) :
    let J := N.reverse * H
    (∀ n, J.coeff n = 0 ∨ J.coeff n = 1) ∧ J.coeff 0 = 1 := by
  intro J
  have hCne : C ≠ 0 := by intro h; rw [h, Polynomial.coeff_zero] at hC0; norm_num at hC0
  have hNne : N ≠ 0 := by intro h; rw [h, Polynomial.coeff_zero] at hN0; norm_num at hN0
  have hHne : H ≠ 0 := by intro h; rw [h, mul_zero] at hCNH; exact hCne hCNH
  have hH0 : H.coeff 0 = 1 := by
    have := congrArg (fun p : ℤ[X] => p.coeff 0) hCNH
    rw [Polynomial.mul_coeff_zero, hC0, hN0, one_mul] at this
    exact this.symm
  have hNrev_deg : N.reverse.natDegree = N.natDegree := natDegree_reverse_eq (by omega)
  have hNrev_ne : N.reverse ≠ 0 := by
    intro h
    have := congrArg (fun p : ℤ[X] => p.coeff N.natDegree) h
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le (le_refl _), Nat.sub_self, hN0,
        Polynomial.coeff_zero] at this
    norm_num at this
  have hJdeg : J.natDegree = C.natDegree := by
    rw [hCNH, Polynomial.natDegree_mul hNrev_ne hHne, Polynomial.natDegree_mul hNne hHne, hNrev_deg]
  have hJrev : J.reverse = N * H.reverse := by
    dsimp [J]
    rw [Polynomial.reverse_mul_of_domain, reverse_reverse_eq (by omega)]
  have hJJ : J * J.reverse = C * C.reverse := by
    rw [hJrev, hCNH, Polynomial.reverse_mul_of_domain]
    dsimp [J]
    ring
  have hsum_sq : ∑ k ∈ range (C.natDegree + 1), J.coeff k ^ 2 =
      ∑ k ∈ range (C.natDegree + 1), C.coeff k ^ 2 := by
    rw [← coeff_mul_reverse_natDegree C, ← hJJ, ← hJdeg, coeff_mul_reverse_natDegree J]
  have hJ1 : J.eval 1 = C.eval 1 := by
    dsimp [J]
    rw [hCNH, Polynomial.eval_mul, Polynomial.eval_mul, eval_one_reverse]
  have hsum_lin : ∑ k ∈ range (C.natDegree + 1), J.coeff k =
      ∑ k ∈ range (C.natDegree + 1), C.coeff k := by
    have h1 : J.eval 1 = ∑ k ∈ range (C.natDegree + 1), J.coeff k := by
      rw [← hJdeg, Polynomial.eval_eq_sum_range]
      simp
    have h2 : C.eval 1 = ∑ k ∈ range (C.natDegree + 1), C.coeff k := by
      rw [Polynomial.eval_eq_sum_range]
      simp
    linarith
  have hCsq : ∑ k ∈ range (C.natDegree + 1), C.coeff k ^ 2 =
      ∑ k ∈ range (C.natDegree + 1), C.coeff k := by
    refine Finset.sum_congr rfl ?_
    intro k _
    rcases hCbin k with h | h <;> simp [h]
  have hdiff : ∑ k ∈ range (C.natDegree + 1), J.coeff k * (J.coeff k - 1) = 0 := by
    have hrew : ∀ k, J.coeff k * (J.coeff k - 1) = J.coeff k ^ 2 - J.coeff k := fun k => by ring
    simp_rw [hrew, Finset.sum_sub_distrib]
    linarith
  have hnonneg : ∀ k ∈ range (C.natDegree + 1), 0 ≤ J.coeff k * (J.coeff k - 1) := by
    intro k _
    rcases le_or_gt (J.coeff k) 0 with h | h
    · nlinarith
    · nlinarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff
  have hJbin : ∀ n, J.coeff n = 0 ∨ J.coeff n = 1 := by
    intro n
    by_cases hn : n ≤ C.natDegree
    · have := hzero n (Finset.mem_range.mpr (by omega))
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    · left
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      omega
  have hClead : C.leadingCoeff = 1 := by
    rcases hCbin C.natDegree with h | h
    · exact absurd h (Polynomial.leadingCoeff_ne_zero.mpr hCne)
    · exact h
  have hNlead : N.leadingCoeff = 1 := by
    have hmul := congrArg Polynomial.leadingCoeff hCNH
    rw [Polynomial.leadingCoeff_mul, hClead] at hmul
    have hNrev_bin : N.reverse.coeff 0 = N.leadingCoeff := by
      rw [Polynomial.coeff_reverse, Polynomial.revAt_zero, Polynomial.leadingCoeff]
    have hJ0_eq : J.coeff 0 = N.leadingCoeff := by
      dsimp [J]
      rw [Polynomial.mul_coeff_zero, hNrev_bin, hH0, mul_one]
    rcases hJbin 0 with h0 | h1
    · rw [h0] at hJ0_eq
      rw [← hJ0_eq, zero_mul] at hmul
      norm_num at hmul
    · linarith
  refine ⟨hJbin, ?_⟩
  dsimp [J]
  rw [Polynomial.mul_coeff_zero, Polynomial.coeff_reverse, Polynomial.revAt_zero, ← Polynomial.leadingCoeff, hNlead, hH0, mul_one]

/-! ### Section 2: PowerSeries helpers for u_ps = 1 + X^m and substitution -/

noncomputable def uPS (m : ℕ) : PowerSeries ℤ := 1 + PowerSeries.X ^ m

lemma constantCoeff_uPS {m : ℕ} (hm : 0 < m) :
    PowerSeries.constantCoeff (uPS m) = 1 := by
  simp [uPS, hm.ne']

lemma isUnit_uPS {m : ℕ} (hm : 0 < m) : IsUnit (uPS m) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_uPS hm]
  exact isUnit_one

noncomputable def uInv {m : ℕ} (hm : 0 < m) : PowerSeries ℤ :=
  ((isUnit_uPS hm).unit⁻¹ : (PowerSeries ℤ)ˣ)

lemma uPS_mul_uInv {m : ℕ} (hm : 0 < m) : uPS m * uInv hm = 1 :=
  (isUnit_uPS hm).unit.mul_inv

lemma uInv_mul_uPS {m : ℕ} (hm : 0 < m) : uInv hm * uPS m = 1 :=
  (isUnit_uPS hm).unit.inv_mul

lemma coeff_uInv_zero {m : ℕ} (hm : 0 < m) : PowerSeries.coeff 0 (uInv hm) = 1 := by
  have h := congrArg (PowerSeries.coeff 0) (uPS_mul_uInv hm)
  rw [PowerSeries.coeff_mul, Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton] at h
  have hu0 : PowerSeries.coeff 0 (uPS m) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact constantCoeff_uPS hm
  rw [hu0, one_mul, PowerSeries.coeff_one, if_pos rfl] at h
  exact h

lemma coeff_uPS {m : ℕ} (_hm : 0 < m) (n : ℕ) :
    PowerSeries.coeff n (uPS m) = (if n = 0 then 1 else 0) + (if n = m then 1 else 0) := by
  simp [uPS, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]

lemma coeff_uInv_lt {m : ℕ} (hm : 0 < m) {t : ℕ} (ht0 : 0 < t) (htm : t < m) :
    PowerSeries.coeff t (uInv hm) = 0 := by
  have h := congrArg (PowerSeries.coeff t) (uPS_mul_uInv hm)
  rw [PowerSeries.coeff_one, if_neg ht0.ne', PowerSeries.coeff_mul] at h
  have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal t,
      PowerSeries.coeff p.1 (uPS m) * PowerSeries.coeff p.2 (uInv hm) =
      PowerSeries.coeff t (uInv hm) := by
    rw [Finset.sum_eq_single (0, t)]
    · simp [coeff_uPS hm, hm.ne]
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hp1 : p.1 ≠ 0 := by
        intro h0
        apply hne
        ext
        · exact h0
        · omega
      have hp2 : p.1 ≠ m := by omega
      simp [coeff_uPS hm, hp1, hp2]
    · intro habs
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add t)) habs
  linarith

lemma coeff_uInv_eq {m : ℕ} (hm : 0 < m) :
    PowerSeries.coeff m (uInv hm) = -1 := by
  have h := congrArg (PowerSeries.coeff m) (uPS_mul_uInv hm)
  rw [PowerSeries.coeff_one, if_neg hm.ne', PowerSeries.coeff_mul] at h
  have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      PowerSeries.coeff p.1 (uPS m) * PowerSeries.coeff p.2 (uInv hm) =
      PowerSeries.coeff m (uInv hm) + PowerSeries.coeff 0 (uInv hm) := by
    have h0m : (0, m) ∈ Finset.HasAntidiagonal.antidiagonal m := Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add m)
    have hm0 : (m, 0) ∈ Finset.HasAntidiagonal.antidiagonal m := Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero m)
    have hne : (0, m) ≠ (m, 0) := by intro heq; exact hm.ne' (congrArg Prod.fst heq).symm
    rw [← Finset.add_sum_erase _ _ h0m, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, hm0⟩)]
    have hrest : ∑ p ∈ ((Finset.HasAntidiagonal.antidiagonal m).erase (0, m)).erase (m, 0),
        PowerSeries.coeff p.1 (uPS m) * PowerSeries.coeff p.2 (uInv hm) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hp
      obtain ⟨h3, h4⟩ := Finset.mem_erase.mp h2
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at h4
      have hp1 : p.1 ≠ 0 := by intro he; apply h3; ext; exact he; omega
      have hp2 : p.1 ≠ m := by intro he; apply h1; ext; exact he; omega
      simp [coeff_uPS hm, hp1, hp2]
    rw [hrest, add_zero]
    simp [coeff_uPS hm, hm.ne, hm.ne']
  rw [hsum, coeff_uInv_zero hm] at h
  linarith

lemma coeff_uInv_pow {m : ℕ} (hm : 0 < m) (q : ℕ) :
    PowerSeries.coeff 0 (uInv hm ^ q) = 1 ∧
    (∀ t, 0 < t → t < m → PowerSeries.coeff t (uInv hm ^ q) = 0) ∧
    PowerSeries.coeff m (uInv hm ^ q) = -(q : ℤ) := by
  induction q with
  | zero =>
    refine ⟨by simp, fun t ht _ => by simp [PowerSeries.coeff_one, ht.ne'], by simp [PowerSeries.coeff_one, hm.ne']⟩
  | succ q ih =>
    obtain ⟨ih0, ihlt, ihmeq⟩ := ih
    rw [pow_succ]
    refine ⟨?_, ?_, ?_⟩
    · rw [PowerSeries.coeff_mul, Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton, ih0, coeff_uInv_zero hm, mul_one]
    · intro t ht0 htm
      rw [PowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases hp1 : p.1 = 0
      · have hp2 : 0 < p.2 := by omega
        have hp2m : p.2 < m := by omega
        rw [coeff_uInv_lt hm hp2 hp2m, mul_zero]
      · have hp1pos : 0 < p.1 := Nat.pos_of_ne_zero hp1
        have hp1m : p.1 < m := by omega
        rw [ihlt p.1 hp1pos hp1m, zero_mul]
    · rw [PowerSeries.coeff_mul]
      have h0m : (0, m) ∈ Finset.HasAntidiagonal.antidiagonal m := Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add m)
      have hm0 : (m, 0) ∈ Finset.HasAntidiagonal.antidiagonal m := Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero m)
      have hne : (0, m) ≠ (m, 0) := by intro heq; exact hm.ne' (congrArg Prod.fst heq).symm
      rw [← Finset.add_sum_erase _ _ h0m, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, hm0⟩)]
      have hrest : ∑ p ∈ ((Finset.HasAntidiagonal.antidiagonal m).erase (0, m)).erase (m, 0),
          PowerSeries.coeff p.1 (uInv hm ^ q) * PowerSeries.coeff p.2 (uInv hm) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hp
        obtain ⟨h3, h4⟩ := Finset.mem_erase.mp h2
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at h4
        have hp1 : 0 < p.1 := by
          by_contra h0; apply h3; ext; omega; omega
        have hp1m : p.1 < m := by
          by_contra hge; apply h1; ext; omega; omega
        rw [ihlt p.1 hp1 hp1m, zero_mul]
      rw [hrest, add_zero, ih0, coeff_uInv_eq hm, ihmeq, coeff_uInv_zero hm]
      push_cast
      ring

lemma coeff_uInv_pow_mul_lt {m : ℕ} (hm : 0 < m) (q : ℕ) (P : ℤ[X]) {t : ℕ} (htm : t < m) :
    PowerSeries.coeff t (uInv hm ^ q * (P : PowerSeries ℤ)) = P.coeff t := by
  obtain ⟨h0, hlt, _⟩ := coeff_uInv_pow hm q
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, t)]
  · rw [h0, one_mul, Polynomial.coeff_coe]
  · intro p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hp1 : 0 < p.1 := by
      by_contra hz; apply hne; ext; omega; omega
    rw [hlt p.1 hp1 (by omega), zero_mul]
  · intro habs
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add t)) habs

lemma coeff_uInv_pow_mul_eq {m : ℕ} (hm : 0 < m) (q : ℕ) (P : ℤ[X]) :
    PowerSeries.coeff m (uInv hm ^ q * (P : PowerSeries ℤ)) = P.coeff m - (q : ℤ) * P.coeff 0 := by
  obtain ⟨h0, hlt, heq⟩ := coeff_uInv_pow hm q
  rw [PowerSeries.coeff_mul]
  have h0m : (0, m) ∈ Finset.HasAntidiagonal.antidiagonal m := Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add m)
  have hm0 : (m, 0) ∈ Finset.HasAntidiagonal.antidiagonal m := Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero m)
  have hne : (0, m) ≠ (m, 0) := by intro h; exact hm.ne' (congrArg Prod.fst h).symm
  rw [← Finset.add_sum_erase _ _ h0m, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, hm0⟩)]
  have hrest : ∑ p ∈ ((Finset.HasAntidiagonal.antidiagonal m).erase (0, m)).erase (m, 0),
      PowerSeries.coeff p.1 (uInv hm ^ q) * PowerSeries.coeff p.2 (P : PowerSeries ℤ) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hp
    obtain ⟨h3, h4⟩ := Finset.mem_erase.mp h2
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at h4
    have hp1 : 0 < p.1 := by by_contra hz; apply h3; ext; omega; omega
    have hp1m : p.1 < m := by by_contra hge; apply h1; ext; omega; omega
    rw [hlt p.1 hp1 hp1m, zero_mul]
  rw [hrest, add_zero, h0, heq, Polynomial.coeff_coe, Polynomial.coeff_coe]
  ring

lemma coeff_X_pow_mul_ps (k : ℕ) (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ k * f) = if k ≤ n then PowerSeries.coeff (n - k) f else 0 := by
  rw [PowerSeries.coeff_mul]
  by_cases hkn : k ≤ n
  · rw [if_pos hkn, Finset.sum_eq_single (k, n - k)]
    · rw [PowerSeries.coeff_X_pow, if_pos rfl, one_mul]
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hp1 : p.1 ≠ k := by intro he; apply hne; ext; exact he; omega
      rw [PowerSeries.coeff_X_pow, if_neg hp1, zero_mul]
    · intro habs
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (show k + (n - k) = n by omega)) habs
  · rw [if_neg hkn]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hp1 : p.1 ≠ k := by omega
    rw [PowerSeries.coeff_X_pow, if_neg hp1, zero_mul]

lemma powerSeries_trunc_decomp (F : PowerSeries ℤ) (N : ℕ) :
    ∃ Q : PowerSeries ℤ,
      F = (∑ i ∈ range (N + 1), PowerSeries.C (PowerSeries.coeff i F) * PowerSeries.X ^ i) +
          PowerSeries.X ^ (N + 1) * Q := by
  let Q : PowerSeries ℤ := PowerSeries.mk (fun n => PowerSeries.coeff (n + (N + 1)) F)
  refine ⟨Q, ?_⟩
  ext n
  rw [map_add, map_sum, coeff_X_pow_mul_ps]
  have hsum : ∑ i ∈ range (N + 1),
      PowerSeries.coeff n (PowerSeries.C (PowerSeries.coeff i F) * PowerSeries.X ^ i) =
      if n ≤ N then PowerSeries.coeff n F else 0 := by
    by_cases hn : n ≤ N
    · rw [if_pos hn, Finset.sum_eq_single n]
      · rw [mul_comm, coeff_X_pow_mul_ps, if_pos (le_refl _), Nat.sub_self, PowerSeries.coeff_C, if_pos rfl]
      · intro i hi hne
        rw [mul_comm, coeff_X_pow_mul_ps]
        split_ifs with hle
        · rw [PowerSeries.coeff_C, if_neg (by omega)]
        · rfl
      · intro habs
        exact absurd (Finset.mem_range.mpr (by omega)) habs
    · rw [if_neg hn]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [mul_comm, coeff_X_pow_mul_ps, if_pos (by omega), PowerSeries.coeff_C, if_neg (by omega)]
  rw [hsum]
  by_cases hn : n ≤ N
  · rw [if_pos hn, if_neg (by omega), add_zero]
  · rw [if_neg hn, if_pos (by omega), zero_add, PowerSeries.coeff_mk, show n - (N + 1) + (N + 1) = n by omega]

lemma hasSubst_X_pow_mul_uInv {a m : ℕ} (ha : 0 < a) (hm : 0 < m) :
    PowerSeries.HasSubst (PowerSeries.X ^ a * uInv hm) := by
  apply PowerSeries.HasSubst.of_constantCoeff_zero
  change PowerSeries.constantCoeff (PowerSeries.X ^ a * uInv hm) = 0
  rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow ha.ne', zero_mul]

/-! ### Section 3: Coefficient rigidity lemma -/

lemma cAt_sub_mul_zero {C : ℤ[X]} {r s : ℕ} (hr : 0 < r)
    (hcs : C.coeff s = 0)
    (hCbin : ∀ n, C.coeff n = 0 ∨ C.coeff n = 1)
    (hsupp : ∀ n : ℤ, cAt C (n - r) ≤ cAt C n + cAt C (n - (r + s))) :
    ∀ l : ℕ, 1 ≤ l → cAt C ((r + s : ℤ) - (l : ℤ) * r) = 0 := by
  intro l hl
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases hl0 : l = 0
    · subst hl0
      have harg : (r + s : ℤ) - (1 : ℤ) * r = (s : ℤ) := by ring
      rw [Nat.cast_one, harg, cAt_nat, hcs]
    · have hih := ih (by omega)
      have hstep := hsupp ((r + s : ℤ) - (l : ℤ) * r)
      have hneg : (r + s : ℤ) - (l : ℤ) * r - (r + s : ℤ) < 0 := by
        have : (1 : ℤ) ≤ l := by omega
        have : (1 : ℤ) ≤ r := by omega
        nlinarith
      rw [cAt_of_neg C hneg, hih, add_zero] at hstep
      have harg : (r + s : ℤ) - ((l + 1 : ℕ) : ℤ) * r = (r + s : ℤ) - (l : ℤ) * r - r := by
        push_cast; ring
      rw [harg]
      have hnn := cAt_nonneg hCbin ((r + s : ℤ) - (l : ℤ) * r - r)
      omega

set_option maxHeartbeats 800000 in
theorem rigidity_lemma
    {r s d : ℕ} (hr : 0 < r) (hrs : r < s) (hd : 2 ≤ d)
    {C J : ℤ[X]}
    (hCbin : ∀ n, C.coeff n = 0 ∨ C.coeff n = 1)
    (hJbin : ∀ n, J.coeff n = 0 ∨ J.coeff n = 1)
    (hC0 : C.coeff 0 = 1)
    (hones1 : ∀ h ≤ d, C.coeff (h * r) = 1)
    (hones2 : ∀ h < d, C.coeff (r + s + h * r) = 1)
    (hcs : C.coeff s = 0)
    (hsupp : ∀ n : ℤ, cAt C (n - r) ≤ cAt C n + cAt C (n - (r + s)))
    {F : PowerSeries ℤ}
    (hF0 : PowerSeries.coeff 0 F = 1)
    (hF1 : PowerSeries.coeff 1 F = -(1 - J.coeff r))
    (hrel : (C : PowerSeries ℤ) * PowerSeries.substAlgHom (R := ℤ) (hasSubst_X_pow_mul_uInv hr (by omega : 0 < r + s)) F =
            (J : PowerSeries ℤ) * PowerSeries.substAlgHom (R := ℤ) (hasSubst_X_pow_mul_uInv (by omega : 0 < s) (by omega : 0 < r + s)) F) :
    ∀ i, 2 ≤ i → i < d → PowerSeries.coeff i F = 0 := by
  classical
  let m := r + s
  have hm : 0 < m := by omega
  have hs : 0 < s := by omega
  by_contra hnot
  push Not at hnot
  let S := (Finset.Ico 2 d).filter (fun i => PowerSeries.coeff i F ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨i, hi2, hid, hne⟩ := hnot
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi2, hid⟩, hne⟩⟩
  let k := S.min' hSne
  have hkmem : k ∈ S := Finset.min'_mem S hSne
  have hk2 : 2 ≤ k := (Finset.mem_Ico.mp (Finset.mem_filter.mp hkmem).1).1
  have hkd : k < d := (Finset.mem_Ico.mp (Finset.mem_filter.mp hkmem).1).2
  have hk_ne : PowerSeries.coeff k F ≠ 0 := (Finset.mem_filter.mp hkmem).2
  have hk_min : ∀ i, 2 ≤ i → i < k → PowerSeries.coeff i F = 0 := by
    intro i hi2 hik
    by_contra hne
    have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi2, by omega⟩, hne⟩
    have := Finset.min'_le S i this
    omega
  let ε : ℕ := if J.coeff r = 0 then 1 else 0
  have hε01 : ε = 0 ∨ ε = 1 := by dsimp [ε]; split_ifs <;> simp
  have hε_eq : (ε : ℤ) = 1 - J.coeff r := by
    dsimp [ε]
    rcases hJbin r with h0 | h1
    · simp [h0]
    · simp [h1]
  have hJr : J.coeff r = 1 - (ε : ℤ) := by omega
  let u := k * r
  let N₀ := u + m
  let lam : ℕ → ℤ := fun i => -PowerSeries.coeff i F
  have hlamk_ne : lam k ≠ 0 := neg_ne_zero.mpr hk_ne
  let U : ℤ[X] := 1 + X ^ m
  let Ct : ℤ[X] := (U - X ^ r) ^ ε * C
  let Jt : ℤ[X] := (U - X ^ s) ^ ε * J
  let D : ℤ[X] := Jt - Ct
  have hCt_cAt : ∀ n : ℤ, cAt Ct n = cAt C n + (ε : ℤ) * (cAt C (n - m) - cAt C (n - r)) := by
    intro n
    rcases hε01 with h0 | h1
    · simp [Ct, h0]
    · have hexp : Ct = C + X ^ m * C - X ^ r * C := by
        dsimp [Ct, U]; rw [h1, pow_one]; ring
      rw [hexp, cAt_sub, cAt_add, cAt_X_pow_mul, cAt_X_pow_mul, h1]
      push_cast; ring
  have hJt_cAt : ∀ n : ℤ, cAt Jt n = cAt J n + (ε : ℤ) * (cAt J (n - m) - cAt J (n - s)) := by
    intro n
    rcases hε01 with h0 | h1
    · simp [Jt, h0]
    · have hexp : Jt = J + X ^ m * J - X ^ s * J := by
        dsimp [Jt, U]; rw [h1, pow_one]; ring
      rw [hexp, cAt_sub, cAt_add, cAt_X_pow_mul, cAt_X_pow_mul, h1]
      push_cast; ring
  have hCt_nonneg : ∀ n : ℤ, 0 ≤ cAt Ct n := by
    intro n
    rw [hCt_cAt]
    rcases hε01 with h0 | h1
    · simp [h0, cAt_nonneg hCbin]
    · rw [h1]; push_cast
      have := hsupp n
      dsimp [m]; omega
  -- Main coefficient expansion of D for all n ≤ N₀
  have hD_expand : ∀ n ≤ N₀, D.coeff n =
      ∑ i ∈ Finset.Icc k N₀, lam i *
        (PowerSeries.coeff n (uInv hm ^ (i - ε) * (J : PowerSeries ℤ) * PowerSeries.X ^ (i * s)) -
         PowerSeries.coeff n (uInv hm ^ (i - ε) * (C : PowerSeries ℤ) * PowerSeries.X ^ (i * r))) := by
    intro n hnN
    obtain ⟨Q, hFdec⟩ := powerSeries_trunc_decomp F N₀
    let pr := PowerSeries.X ^ r * uInv hm
    let ps := PowerSeries.X ^ s * uInv hm
    have hpr := hasSubst_X_pow_mul_uInv hr hm
    have hps := hasSubst_X_pow_mul_uInv hs hm
    let φr := PowerSeries.substAlgHom (R := ℤ) hpr
    let φs := PowerSeries.substAlgHom (R := ℤ) hps
    have hmul := congrArg (fun x => uPS m ^ ε * x) hrel
    have hφr_F : φr F =
        (1 - PowerSeries.C (ε : ℤ) * pr) -
        (∑ i ∈ Finset.Icc k N₀, PowerSeries.C (lam i) * pr ^ i) +
        pr ^ (N₀ + 1) * φr Q := by
      conv_lhs => rw [hFdec]
      rw [map_add, map_sum, map_mul, map_pow, PowerSeries.substAlgHom_X]
      have hsub1 : ∑ i ∈ range (N₀ + 1), φr (PowerSeries.C (PowerSeries.coeff i F) * PowerSeries.X ^ i) =
          (1 - PowerSeries.C (ε : ℤ) * pr) - ∑ i ∈ Finset.Icc k N₀, PowerSeries.C (lam i) * pr ^ i := by
        have hterm : ∀ i, φr (PowerSeries.C (PowerSeries.coeff i F) * PowerSeries.X ^ i) =
            PowerSeries.C (PowerSeries.coeff i F) * pr ^ i := by
          intro i
          rw [map_mul, map_pow, PowerSeries.substAlgHom_X]
          congr 1
          exact AlgHom.commutes φr (PowerSeries.coeff i F)
        simp_rw [hterm]
        have hkN : k ≤ N₀ := by have := Nat.le_mul_of_pos_right k hr; dsimp [N₀, u, m]; omega
        have hsplit : range (N₀ + 1) = range k ∪ Finset.Icc k N₀ := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (range k) (Finset.Icc k N₀) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rw [Finset.mem_range] at hx1; rw [Finset.mem_Icc] at hx2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hlow : ∑ i ∈ range k, PowerSeries.C (PowerSeries.coeff i F) * pr ^ i =
            1 - PowerSeries.C (ε : ℤ) * pr := by
          have h0k : 0 ∈ range k := Finset.mem_range.mpr (by omega)
          have h1k : 1 ∈ (range k).erase 0 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
          rw [← Finset.add_sum_erase _ _ h0k, ← Finset.add_sum_erase _ _ h1k]
          have hrest : ∑ i ∈ ((range k).erase 0).erase 1, PowerSeries.C (PowerSeries.coeff i F) * pr ^ i = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            obtain ⟨hi1, hi'⟩ := Finset.mem_erase.mp hi
            obtain ⟨hi0, hir⟩ := Finset.mem_erase.mp hi'
            rw [Finset.mem_range] at hir
            rw [hk_min i (by omega) hir, map_zero, zero_mul]
          rw [hrest, add_zero, hF0, hF1, ← hε_eq, map_one, pow_zero, mul_one, pow_one, map_neg]
          ring
        rw [hlow]
        conv_rhs => rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro i _
        dsimp [lam]
        rw [map_neg]
        ring
      rw [hsub1]
    have hφs_F : φs F =
        (1 - PowerSeries.C (ε : ℤ) * ps) -
        (∑ i ∈ Finset.Icc k N₀, PowerSeries.C (lam i) * ps ^ i) +
        ps ^ (N₀ + 1) * φs Q := by
      conv_lhs => rw [hFdec]
      rw [map_add, map_sum, map_mul, map_pow, PowerSeries.substAlgHom_X]
      have hsub1 : ∑ i ∈ range (N₀ + 1), φs (PowerSeries.C (PowerSeries.coeff i F) * PowerSeries.X ^ i) =
          (1 - PowerSeries.C (ε : ℤ) * ps) - ∑ i ∈ Finset.Icc k N₀, PowerSeries.C (lam i) * ps ^ i := by
        have hterm : ∀ i, φs (PowerSeries.C (PowerSeries.coeff i F) * PowerSeries.X ^ i) =
            PowerSeries.C (PowerSeries.coeff i F) * ps ^ i := by
          intro i
          rw [map_mul, map_pow, PowerSeries.substAlgHom_X]
          congr 1
          exact AlgHom.commutes φs (PowerSeries.coeff i F)
        simp_rw [hterm]
        have hkN : k ≤ N₀ := by have := Nat.le_mul_of_pos_right k hr; dsimp [N₀, u, m]; omega
        have hsplit : range (N₀ + 1) = range k ∪ Finset.Icc k N₀ := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (range k) (Finset.Icc k N₀) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rw [Finset.mem_range] at hx1; rw [Finset.mem_Icc] at hx2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hlow : ∑ i ∈ range k, PowerSeries.C (PowerSeries.coeff i F) * ps ^ i =
            1 - PowerSeries.C (ε : ℤ) * ps := by
          have h0k : 0 ∈ range k := Finset.mem_range.mpr (by omega)
          have h1k : 1 ∈ (range k).erase 0 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
          rw [← Finset.add_sum_erase _ _ h0k, ← Finset.add_sum_erase _ _ h1k]
          have hrest : ∑ i ∈ ((range k).erase 0).erase 1, PowerSeries.C (PowerSeries.coeff i F) * ps ^ i = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            obtain ⟨hi1, hi'⟩ := Finset.mem_erase.mp hi
            obtain ⟨hi0, hir⟩ := Finset.mem_erase.mp hi'
            rw [Finset.mem_range] at hir
            rw [hk_min i (by omega) hir, map_zero, zero_mul]
          rw [hrest, add_zero, hF0, hF1, ← hε_eq, map_one, pow_zero, mul_one, pow_one, map_neg]
          ring
        rw [hlow]
        conv_rhs => rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro i _
        dsimp [lam]
        rw [map_neg]
        ring
      rw [hsub1]
    have hlin_r : uPS m ^ ε * (1 - PowerSeries.C (ε : ℤ) * pr) = (((U - X ^ r) ^ ε : ℤ[X]) : PowerSeries ℤ) := by
      rcases hε01 with h0 | h1
      · simp [h0]
      · rw [h1, pow_one, pow_one, Nat.cast_one, map_one, one_mul]
        have hUcoe : ((U - X ^ r : ℤ[X]) : PowerSeries ℤ) = uPS m - PowerSeries.X ^ r := by
          ext t; simp [U, uPS]
        rw [hUcoe, mul_sub, mul_one]
        dsimp [pr]
        rw [show uPS m * (PowerSeries.X ^ r * uInv hm) = PowerSeries.X ^ r * (uPS m * uInv hm) by ring,
            uPS_mul_uInv hm, mul_one]
    have hlin_s : uPS m ^ ε * (1 - PowerSeries.C (ε : ℤ) * ps) = (((U - X ^ s) ^ ε : ℤ[X]) : PowerSeries ℤ) := by
      rcases hε01 with h0 | h1
      · simp [h0]
      · rw [h1, pow_one, pow_one, Nat.cast_one, map_one, one_mul]
        have hUcoe : ((U - X ^ s : ℤ[X]) : PowerSeries ℤ) = uPS m - PowerSeries.X ^ s := by
          ext t; simp [U, uPS]
        rw [hUcoe, mul_sub, mul_one]
        dsimp [ps]
        rw [show uPS m * (PowerSeries.X ^ s * uInv hm) = PowerSeries.X ^ s * (uPS m * uInv hm) by ring,
            uPS_mul_uInv hm, mul_one]
    have hpow_cancel : ∀ i, ε ≤ i → uPS m ^ ε * uInv hm ^ i = uInv hm ^ (i - ε) := by
      intro i hi
      have hdecomp : i = ε + (i - ε) := by omega
      conv_lhs => rw [hdecomp, pow_add]
      rw [← mul_assoc, ← mul_pow, uPS_mul_uInv hm, one_pow, one_mul]
    have hD_ps : (D : PowerSeries ℤ) =
        (∑ i ∈ Finset.Icc k N₀, PowerSeries.C (lam i) *
          (uInv hm ^ (i - ε) * (J : PowerSeries ℤ) * PowerSeries.X ^ (i * s) -
           uInv hm ^ (i - ε) * (C : PowerSeries ℤ) * PowerSeries.X ^ (i * r))) +
        (uPS m ^ ε * (C : PowerSeries ℤ) * pr ^ (N₀ + 1) * φr Q -
         uPS m ^ ε * (J : PowerSeries ℤ) * ps ^ (N₀ + 1) * φs Q) := by
      have hL : uPS m ^ ε * ((C : PowerSeries ℤ) * φr F) =
          (Ct : PowerSeries ℤ) -
          (∑ i ∈ Finset.Icc k N₀, PowerSeries.C (lam i) * (uInv hm ^ (i - ε) * (C : PowerSeries ℤ) * PowerSeries.X ^ (i * r))) +
          uPS m ^ ε * (C : PowerSeries ℤ) * pr ^ (N₀ + 1) * φr Q := by
        rw [hφr_F]
        have h1 : uPS m ^ ε * ((C : PowerSeries ℤ) * (1 - PowerSeries.C (ε : ℤ) * pr)) = (Ct : PowerSeries ℤ) := by
          have : (Ct : PowerSeries ℤ) = (((U - X ^ r) ^ ε : ℤ[X]) : PowerSeries ℤ) * (C : PowerSeries ℤ) := by
            dsimp [Ct]; push_cast; rfl
          rw [this, ← hlin_r]; ring
        have h2 : uPS m ^ ε * ((C : PowerSeries ℤ) * ∑ i ∈ Finset.Icc k N₀, PowerSeries.C (lam i) * pr ^ i) =
            ∑ i ∈ Finset.Icc k N₀, PowerSeries.C (lam i) * (uInv hm ^ (i - ε) * (C : PowerSeries ℤ) * PowerSeries.X ^ (i * r)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i hi
          have hiε : ε ≤ i := by
            have := (Finset.mem_Icc.mp hi).1
            omega
          dsimp [pr]
          rw [mul_pow, ← pow_mul, mul_comm r i]
          calc uPS m ^ ε * ((C : PowerSeries ℤ) * (PowerSeries.C (lam i) * (PowerSeries.X ^ (i * r) * uInv hm ^ i)))
              = PowerSeries.C (lam i) * ((uPS m ^ ε * uInv hm ^ i) * (C : PowerSeries ℤ) * PowerSeries.X ^ (i * r)) := by ring
            _ = PowerSeries.C (lam i) * (uInv hm ^ (i - ε) * (C : PowerSeries ℤ) * PowerSeries.X ^ (i * r)) := by
                rw [hpow_cancel i hiε]
        calc uPS m ^ ε * ((C : PowerSeries ℤ) *
                ((1 - PowerSeries.C (ε : ℤ) * pr) - (∑ i ∈ Finset.Icc k N₀, PowerSeries.C (lam i) * pr ^ i) + pr ^ (N₀ + 1) * φr Q))
            = uPS m ^ ε * ((C : PowerSeries ℤ) * (1 - PowerSeries.C (ε : ℤ) * pr)) -
              uPS m ^ ε * ((C : PowerSeries ℤ) * ∑ i ∈ Finset.Icc k N₀, PowerSeries.C (lam i) * pr ^ i) +
              uPS m ^ ε * (C : PowerSeries ℤ) * pr ^ (N₀ + 1) * φr Q := by ring
          _ = _ := by rw [h1, h2]
      have hR : uPS m ^ ε * ((J : PowerSeries ℤ) * φs F) =
          (Jt : PowerSeries ℤ) -
          (∑ i ∈ Finset.Icc k N₀, PowerSeries.C (lam i) * (uInv hm ^ (i - ε) * (J : PowerSeries ℤ) * PowerSeries.X ^ (i * s))) +
          uPS m ^ ε * (J : PowerSeries ℤ) * ps ^ (N₀ + 1) * φs Q := by
        rw [hφs_F]
        have h1 : uPS m ^ ε * ((J : PowerSeries ℤ) * (1 - PowerSeries.C (ε : ℤ) * ps)) = (Jt : PowerSeries ℤ) := by
          have : (Jt : PowerSeries ℤ) = (((U - X ^ s) ^ ε : ℤ[X]) : PowerSeries ℤ) * (J : PowerSeries ℤ) := by
            dsimp [Jt]; push_cast; rfl
          rw [this, ← hlin_s]; ring
        have h2 : uPS m ^ ε * ((J : PowerSeries ℤ) * ∑ i ∈ Finset.Icc k N₀, PowerSeries.C (lam i) * ps ^ i) =
            ∑ i ∈ Finset.Icc k N₀, PowerSeries.C (lam i) * (uInv hm ^ (i - ε) * (J : PowerSeries ℤ) * PowerSeries.X ^ (i * s)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i hi
          have hiε : ε ≤ i := by
            have := (Finset.mem_Icc.mp hi).1
            omega
          dsimp [ps]
          rw [mul_pow, ← pow_mul, mul_comm s i]
          calc uPS m ^ ε * ((J : PowerSeries ℤ) * (PowerSeries.C (lam i) * (PowerSeries.X ^ (i * s) * uInv hm ^ i)))
              = PowerSeries.C (lam i) * ((uPS m ^ ε * uInv hm ^ i) * (J : PowerSeries ℤ) * PowerSeries.X ^ (i * s)) := by ring
            _ = PowerSeries.C (lam i) * (uInv hm ^ (i - ε) * (J : PowerSeries ℤ) * PowerSeries.X ^ (i * s)) := by
                rw [hpow_cancel i hiε]
        calc uPS m ^ ε * ((J : PowerSeries ℤ) *
                ((1 - PowerSeries.C (ε : ℤ) * ps) - (∑ i ∈ Finset.Icc k N₀, PowerSeries.C (lam i) * ps ^ i) + ps ^ (N₀ + 1) * φs Q))
            = uPS m ^ ε * ((J : PowerSeries ℤ) * (1 - PowerSeries.C (ε : ℤ) * ps)) -
              uPS m ^ ε * ((J : PowerSeries ℤ) * ∑ i ∈ Finset.Icc k N₀, PowerSeries.C (lam i) * ps ^ i) +
              uPS m ^ ε * (J : PowerSeries ℤ) * ps ^ (N₀ + 1) * φs Q := by ring
          _ = _ := by rw [h1, h2]
      have hDcoe : (D : PowerSeries ℤ) = (Jt : PowerSeries ℤ) - (Ct : PowerSeries ℤ) := by
        dsimp [D]; push_cast; rfl
      have hLR : uPS m ^ ε * ((C : PowerSeries ℤ) * φr F) = uPS m ^ ε * ((J : PowerSeries ℤ) * φs F) := hmul
      rw [hL, hR] at hLR
      have hsum_sub :
          (∑ i ∈ Finset.Icc k N₀, PowerSeries.C (lam i) *
            (uInv hm ^ (i - ε) * (J : PowerSeries ℤ) * PowerSeries.X ^ (i * s) -
             uInv hm ^ (i - ε) * (C : PowerSeries ℤ) * PowerSeries.X ^ (i * r))) =
          (∑ i ∈ Finset.Icc k N₀, PowerSeries.C (lam i) * (uInv hm ^ (i - ε) * (J : PowerSeries ℤ) * PowerSeries.X ^ (i * s))) -
          (∑ i ∈ Finset.Icc k N₀, PowerSeries.C (lam i) * (uInv hm ^ (i - ε) * (C : PowerSeries ℤ) * PowerSeries.X ^ (i * r))) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hDcoe, hsum_sub]
      linear_combination -hLR
    have hcoeff := congrArg (PowerSeries.coeff n) hD_ps
    rw [Polynomial.coeff_coe, map_add, map_sub, map_sum] at hcoeff
    have htail_r : PowerSeries.coeff n (uPS m ^ ε * (C : PowerSeries ℤ) * pr ^ (N₀ + 1) * φr Q) = 0 := by
      dsimp [pr]
      rw [mul_pow, ← pow_mul]
      rw [show uPS m ^ ε * (C : PowerSeries ℤ) * (PowerSeries.X ^ (r * (N₀ + 1)) * uInv hm ^ (N₀ + 1)) * φr Q =
          PowerSeries.X ^ (r * (N₀ + 1)) * (uPS m ^ ε * (C : PowerSeries ℤ) * uInv hm ^ (N₀ + 1) * φr Q) by ring]
      rw [coeff_X_pow_mul_ps, if_neg]
      have : N₀ + 1 ≤ r * (N₀ + 1) := Nat.le_mul_of_pos_left _ hr
      omega
    have htail_s : PowerSeries.coeff n (uPS m ^ ε * (J : PowerSeries ℤ) * ps ^ (N₀ + 1) * φs Q) = 0 := by
      dsimp [ps]
      rw [mul_pow, ← pow_mul]
      rw [show uPS m ^ ε * (J : PowerSeries ℤ) * (PowerSeries.X ^ (s * (N₀ + 1)) * uInv hm ^ (N₀ + 1)) * φs Q =
          PowerSeries.X ^ (s * (N₀ + 1)) * (uPS m ^ ε * (J : PowerSeries ℤ) * uInv hm ^ (N₀ + 1) * φs Q) by ring]
      rw [coeff_X_pow_mul_ps, if_neg]
      have : N₀ + 1 ≤ s * (N₀ + 1) := Nat.le_mul_of_pos_left _ hs
      omega
    rw [htail_r, htail_s, sub_zero, add_zero] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [PowerSeries.coeff_C_mul, map_sub]
  -- Helper to evaluate shifted uInv^q * P terms when shift difference < m or = m
  have hshift_lt : ∀ (q shift n : ℕ) (P : ℤ[X]), (n : ℤ) - (shift : ℤ) < m →
      PowerSeries.coeff n (uInv hm ^ q * (P : PowerSeries ℤ) * PowerSeries.X ^ shift) =
      cAt P ((n : ℤ) - (shift : ℤ)) := by
    intro q shift n P hlt
    rw [mul_comm _ (PowerSeries.X ^ shift), coeff_X_pow_mul_ps]
    by_cases hle : shift ≤ n
    · rw [if_pos hle, coeff_uInv_pow_mul_lt hm q P (by omega)]
      have harg : (n : ℤ) - (shift : ℤ) = ((n - shift : ℕ) : ℤ) := by omega
      rw [harg, cAt_nat]
    · rw [if_neg hle, cAt_of_neg P (by omega)]
  have hshift_eq : ∀ (q shift n : ℕ) (P : ℤ[X]), n = shift + m →
      PowerSeries.coeff n (uInv hm ^ q * (P : PowerSeries ℤ) * PowerSeries.X ^ shift) =
      P.coeff m - (q : ℤ) * P.coeff 0 := by
    intro q shift n P heq
    rw [mul_comm _ (PowerSeries.X ^ shift), coeff_X_pow_mul_ps, if_pos (by omega)]
    have hsub : n - shift = m := by omega
    rw [hsub, coeff_uInv_pow_mul_eq hm q P]
  have hCzero_prog : ∀ l : ℕ, 1 ≤ l → cAt C ((m : ℤ) - (l : ℤ) * r) = 0 :=
    cAt_sub_mul_zero hr hcs hCbin hsupp
  -- 1. D.coeff n = 0 for all n < u, hence cAt Jt n ≥ 0 for all n < u
  have hD_lt_u : ∀ n < u, D.coeff n = 0 := by
    intro n hnu
    rw [hD_expand n (by dsimp [N₀]; omega)]
    apply Finset.sum_eq_zero
    intro i hi
    have hik : k ≤ i := (Finset.mem_Icc.mp hi).1
    have hir : u ≤ i * r := Nat.mul_le_mul_right r hik
    have his : u < i * s := lt_of_le_of_lt hir (Nat.mul_lt_mul_of_pos_left hrs (by omega))
    rw [mul_comm _ (PowerSeries.X ^ (i * s)), coeff_X_pow_mul_ps, if_neg (by omega)]
    rw [mul_comm _ (PowerSeries.X ^ (i * r)), coeff_X_pow_mul_ps, if_neg (by omega)]
    ring
  have hJt_nonneg_lt_u : ∀ n : ℤ, n < u → 0 ≤ cAt Jt n := by
    intro n hnu
    by_cases hn0 : 0 ≤ n
    · have hDn : cAt D n = 0 := by
        have : n = (n.toNat : ℤ) := by omega
        rw [this, cAt_nat]
        exact hD_lt_u n.toNat (by omega)
      have hDc : cAt D n = cAt Jt n - cAt Ct n := cAt_sub Jt Ct n
      have hCn := hCt_nonneg n
      omega
    · rw [cAt_of_neg Jt (by omega)]
  -- 2. Vanishing of D at h*r + s for 1 ≤ h < k
  have hD_col_low : ∀ h, 1 ≤ h → h < k → D.coeff (h * r + s) = 0 := by
    intro h hh1 hhk
    have hnN : h * r + s ≤ N₀ := by
      have : h * r ≤ u := Nat.mul_le_mul_right r (le_of_lt hhk)
      dsimp [N₀, m]; omega
    rw [hD_expand (h * r + s) hnN]
    apply Finset.sum_eq_zero
    intro i hi
    have hik : k ≤ i := (Finset.mem_Icc.mp hi).1
    have his : h * r + s < i * s := by
      have h1 : h * r + s < h * s + s := by nlinarith
      have h2 : (h + 1) * s ≤ i * s := Nat.mul_le_mul_right s (by omega)
      linarith
    rw [mul_comm _ (PowerSeries.X ^ (i * s)), coeff_X_pow_mul_ps, if_neg (by omega)]
    have hlt_m : ((h * r + s : ℕ) : ℤ) - ((i * r : ℕ) : ℤ) < m := by
      push_cast
      have h1 : (h + 1 : ℤ) ≤ i := by omega
      dsimp [m]; nlinarith
    rw [hshift_lt (i - ε) (i * r) (h * r + s) C hlt_m]
    have harg : ((h * r + s : ℕ) : ℤ) - ((i * r : ℕ) : ℤ) = (m : ℤ) - ((i - h + 1 : ℕ) : ℤ) * r := by
      have hih : h ≤ i := by omega
      push_cast [Nat.cast_sub hih]
      dsimp [m]; ring
    rw [harg, hCzero_prog (i - h + 1) (by omega), sub_zero, mul_zero]
  -- 3. Inequality (lower): for 2 ≤ h ≤ k + 1, D.coeff (h*r + s) ≤ ε * (cAt J ((h-1)*r) - cAt J (h*r))
  have hlower : ∀ h, 2 ≤ h → h ≤ k + 1 →
      D.coeff (h * r + s) ≤ (ε : ℤ) * (cAt J (((h - 1) * r : ℕ) : ℤ) - cAt J ((h * r : ℕ) : ℤ)) := by
    intro h hh2 hhk
    have hC1 : cAt C ((h * r + s : ℕ) : ℤ) = 1 := by
      rw [cAt_nat]
      have : h * r + s = r + s + (h - 1) * r := by
        have : h * r = (h - 1) * r + r := by
          cases h with
          | zero => omega
          | succ h' => simp [Nat.succ_mul]
        omega
      rw [this]
      exact hones2 (h - 1) (by omega)
    have hC2 : cAt C (((h * r + s : ℕ) : ℤ) - m) = 1 := by
      have harg : ((h * r + s : ℕ) : ℤ) - m = (((h - 1) * r : ℕ) : ℤ) := by
        have : h * r = (h - 1) * r + r := by
          cases h with
          | zero => omega
          | succ h' => simp [Nat.succ_mul]
        dsimp [m]; push_cast; omega
      rw [harg, cAt_nat]
      exact hones1 (h - 1) (by omega)
    have hC3 : cAt C (((h * r + s : ℕ) : ℤ) - r) = 1 := by
      have harg : ((h * r + s : ℕ) : ℤ) - r = ((r + s + (h - 2) * r : ℕ) : ℤ) := by
        have : h * r = (h - 2) * r + 2 * r := by
          have h2 : h = (h - 2) + 2 := by omega
          conv_lhs => rw [h2, add_mul]
        push_cast; omega
      rw [harg, cAt_nat]
      exact hones2 (h - 2) (by omega)
    have hCt1 : cAt Ct ((h * r + s : ℕ) : ℤ) = 1 := by
      rw [hCt_cAt, hC1, hC2, hC3]; ring
    have hJm : ((h * r + s : ℕ) : ℤ) - m = (((h - 1) * r : ℕ) : ℤ) := by
      have : h * r = (h - 1) * r + r := by
        cases h with
        | zero => omega
        | succ h' => simp [Nat.succ_mul]
      dsimp [m]; push_cast; omega
    have hJs : ((h * r + s : ℕ) : ℤ) - s = ((h * r : ℕ) : ℤ) := by push_cast; ring
    have hDc : D.coeff (h * r + s) = cAt Jt ((h * r + s : ℕ) : ℤ) - cAt Ct ((h * r + s : ℕ) : ℤ) := by
      rw [← cAt_nat, cAt_sub]
    rw [hDc, hCt1, hJt_cAt, hJm, hJs]
    have hJle := cAt_le_one hJbin ((h * r + s : ℕ) : ℤ)
    omega
  -- 4. Four entries of the 2x2 matrix (four)
  let v : ℤ := (u : ℤ) + s - (k : ℤ) * s
  let w : ℤ := (u : ℤ) + r - (k : ℤ) * s
  have hDu : D.coeff u = -lam k := by
    rw [hD_expand u (by dsimp [N₀]; omega)]
    rw [Finset.sum_eq_single k]
    · have hks : u < k * s := Nat.mul_lt_mul_of_pos_left hrs (by omega)
      rw [mul_comm _ (PowerSeries.X ^ (k * s)), coeff_X_pow_mul_ps, if_neg (by omega)]
      rw [hshift_lt (k - ε) (k * r) u C (by dsimp [u]; omega)]
      have harg : (u : ℤ) - ((k * r : ℕ) : ℤ) = ((0 : ℕ) : ℤ) := by dsimp [u]; push_cast; ring
      rw [harg, cAt_nat, hC0]; ring
    · intro i hi hne
      have hki : k < i := lt_of_le_of_ne (Finset.mem_Icc.mp hi).1 hne.symm
      have hir : u < i * r := Nat.mul_lt_mul_of_pos_right hki hr
      have his : u < i * s := lt_of_lt_of_le hir (Nat.mul_le_mul_left i (le_of_lt hrs))
      rw [mul_comm _ (PowerSeries.X ^ (i * s)), coeff_X_pow_mul_ps, if_neg (by omega)]
      rw [mul_comm _ (PowerSeries.X ^ (i * r)), coeff_X_pow_mul_ps, if_neg (by omega)]
      ring
    · intro habs
      have hkN : k ≤ N₀ := by
        have : 1 ≤ r := hr
        dsimp [N₀, u, m]; nlinarith
      exact absurd (Finset.mem_Icc.mpr ⟨le_refl _, hkN⟩) habs
  have hDus : D.coeff (u + s) = lam k * cAt J v := by
    rw [hD_expand (u + s) (by dsimp [N₀, m]; omega)]
    rw [Finset.sum_eq_single k]
    · have hvm : ((u + s : ℕ) : ℤ) - ((k * s : ℕ) : ℤ) < m := by
        push_cast; dsimp [u, m]; nlinarith
      rw [hshift_lt (k - ε) (k * s) (u + s) J hvm]
      have hcm : ((u + s : ℕ) : ℤ) - ((k * r : ℕ) : ℤ) < m := by
        push_cast; dsimp [u, m]; omega
      rw [hshift_lt (k - ε) (k * r) (u + s) C hcm]
      have hv_eq : ((u + s : ℕ) : ℤ) - ((k * s : ℕ) : ℤ) = v := by simp [v]
      have hs_eq : ((u + s : ℕ) : ℤ) - ((k * r : ℕ) : ℤ) = (s : ℤ) := by dsimp [u]; push_cast; ring
      rw [hv_eq, hs_eq, cAt_nat, hcs, sub_zero]
    · intro i hi hne
      have hki : k < i := lt_of_le_of_ne (Finset.mem_Icc.mp hi).1 hne.symm
      have his : u + s < i * s := by
        have h1 : (k + 1) * s ≤ i * s := Nat.mul_le_mul_right s hki
        dsimp [u]; nlinarith
      rw [mul_comm _ (PowerSeries.X ^ (i * s)), coeff_X_pow_mul_ps, if_neg (by omega)]
      have hcm : ((u + s : ℕ) : ℤ) - ((i * r : ℕ) : ℤ) < m := by
        push_cast; dsimp [u, m]; nlinarith
      rw [hshift_lt (i - ε) (i * r) (u + s) C hcm]
      have harg : ((u + s : ℕ) : ℤ) - ((i * r : ℕ) : ℤ) = (m : ℤ) - ((i - k + 1 : ℕ) : ℤ) * r := by
        have hle : k ≤ i := le_of_lt hki
        dsimp [u, m]; push_cast [Nat.cast_sub hle]; ring
      rw [harg, hCzero_prog (i - k + 1) (by omega), sub_zero, mul_zero]
    · intro habs
      have hkN : k ≤ N₀ := by have := Nat.le_mul_of_pos_right k hr; dsimp [N₀, u, m]; omega
      exact absurd (Finset.mem_Icc.mpr ⟨le_refl _, hkN⟩) habs
  have hDur : D.coeff (u + r) = lam k * (cAt J w - 1) - lam (k + 1) := by
    rw [hD_expand (u + r) (by dsimp [N₀, m]; omega)]
    have hkN : k ≤ N₀ := by have := Nat.le_mul_of_pos_right k hr; dsimp [N₀, u, m]; omega
    have hk1N : k + 1 ≤ N₀ := by have := Nat.le_mul_of_pos_right k hr; dsimp [N₀, u, m]; omega
    have hkmem' : k ∈ Finset.Icc k N₀ := Finset.mem_Icc.mpr ⟨le_refl _, hkN⟩
    have hk1mem' : k + 1 ∈ (Finset.Icc k N₀).erase k :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hk1N⟩⟩
    rw [← Finset.add_sum_erase _ _ hkmem', ← Finset.add_sum_erase _ _ hk1mem']
    have hrest : ∑ i ∈ ((Finset.Icc k N₀).erase k).erase (k + 1), lam i *
        (PowerSeries.coeff (u + r) (uInv hm ^ (i - ε) * (J : PowerSeries ℤ) * PowerSeries.X ^ (i * s)) -
         PowerSeries.coeff (u + r) (uInv hm ^ (i - ε) * (C : PowerSeries ℤ) * PowerSeries.X ^ (i * r))) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hi
      obtain ⟨h3, h4⟩ := Finset.mem_erase.mp h2
      have hi2 : k + 2 ≤ i := by have := (Finset.mem_Icc.mp h4).1; omega
      have hir : u + r < i * r := by
        have hle : (k + 2) * r ≤ i * r := Nat.mul_le_mul_right r hi2
        dsimp [u]; nlinarith
      have his : u + r < i * s := lt_of_lt_of_le hir (Nat.mul_le_mul_left i (le_of_lt hrs))
      rw [mul_comm _ (PowerSeries.X ^ (i * s)), coeff_X_pow_mul_ps, if_neg (by omega)]
      rw [mul_comm _ (PowerSeries.X ^ (i * r)), coeff_X_pow_mul_ps, if_neg (by omega)]
      ring
    rw [hrest, add_zero]
    have hwm : ((u + r : ℕ) : ℤ) - ((k * s : ℕ) : ℤ) < m := by
      push_cast; dsimp [u, m]; nlinarith
    rw [hshift_lt (k - ε) (k * s) (u + r) J hwm]
    have hcm1 : ((u + r : ℕ) : ℤ) - ((k * r : ℕ) : ℤ) < m := by
      push_cast; dsimp [u, m]; omega
    rw [hshift_lt (k - ε) (k * r) (u + r) C hcm1]
    have hks1 : u + r < (k + 1) * s := by dsimp [u]; nlinarith
    rw [mul_comm _ (PowerSeries.X ^ ((k + 1) * s)), coeff_X_pow_mul_ps, if_neg (by omega)]
    have hcm2 : ((u + r : ℕ) : ℤ) - (((k + 1) * r : ℕ) : ℤ) < m := by
      have h1 : (k + 1) * r = u + r := by dsimp [u]; ring
      rw [h1]; omega
    rw [hshift_lt (k + 1 - ε) ((k + 1) * r) (u + r) C hcm2]
    have hw_eq : ((u + r : ℕ) : ℤ) - ((k * s : ℕ) : ℤ) = w := by simp [w]
    have hr_eq : ((u + r : ℕ) : ℤ) - ((k * r : ℕ) : ℤ) = (r : ℤ) := by dsimp [u]; push_cast; ring
    have h0_eq : ((u + r : ℕ) : ℤ) - (((k + 1) * r : ℕ) : ℤ) = ((0 : ℕ) : ℤ) := by dsimp [u]; push_cast; ring
    have hCr : C.coeff r = 1 := by simpa using hones1 1 (by omega)
    rw [hw_eq, hr_eq, h0_eq, cAt_nat, cAt_nat, hCr, hC0]
    ring
  have hDum : D.coeff (u + m) =
      lam k * ((k : ℤ) - 1 - (ε : ℤ) + cAt J (w + s)) + lam (k + 1) * cAt J w := by
    rw [hD_expand (u + m) (le_refl _)]
    have hkN : k ≤ N₀ := by have := Nat.le_mul_of_pos_right k hr; dsimp [N₀, u, m]; omega
    have hk1N : k + 1 ≤ N₀ := by have := Nat.le_mul_of_pos_right k hr; dsimp [N₀, u, m]; omega
    have hkmem' : k ∈ Finset.Icc k N₀ := Finset.mem_Icc.mpr ⟨le_refl _, hkN⟩
    have hk1mem' : k + 1 ∈ (Finset.Icc k N₀).erase k :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hk1N⟩⟩
    rw [← Finset.add_sum_erase _ _ hkmem', ← Finset.add_sum_erase _ _ hk1mem']
    have hrest : ∑ i ∈ ((Finset.Icc k N₀).erase k).erase (k + 1), lam i *
        (PowerSeries.coeff (u + m) (uInv hm ^ (i - ε) * (J : PowerSeries ℤ) * PowerSeries.X ^ (i * s)) -
         PowerSeries.coeff (u + m) (uInv hm ^ (i - ε) * (C : PowerSeries ℤ) * PowerSeries.X ^ (i * r))) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hi
      obtain ⟨h3, h4⟩ := Finset.mem_erase.mp h2
      have hi2 : k + 2 ≤ i := by have := (Finset.mem_Icc.mp h4).1; omega
      have his : u + m < i * s := by
        have hle : (k + 2) * s ≤ i * s := Nat.mul_le_mul_right s hi2
        dsimp [u, m]; nlinarith
      rw [mul_comm _ (PowerSeries.X ^ (i * s)), coeff_X_pow_mul_ps, if_neg (by omega)]
      have hcm : ((u + m : ℕ) : ℤ) - ((i * r : ℕ) : ℤ) < m := by
        push_cast; dsimp [u, m]; nlinarith
      rw [hshift_lt (i - ε) (i * r) (u + m) C hcm]
      have harg : ((u + m : ℕ) : ℤ) - ((i * r : ℕ) : ℤ) = (m : ℤ) - ((i - k : ℕ) : ℤ) * r := by
        have hle : k ≤ i := by omega
        dsimp [u]; push_cast [Nat.cast_sub hle]; ring
      rw [harg, hCzero_prog (i - k) (by omega), sub_zero, mul_zero]
    rw [hrest, add_zero]
    have hws_lt : ((u + m : ℕ) : ℤ) - ((k * s : ℕ) : ℤ) < m := by
      push_cast; dsimp [u, m]; nlinarith
    rw [hshift_lt (k - ε) (k * s) (u + m) J hws_lt]
    rw [hshift_eq (k - ε) (k * r) (u + m) C (by dsimp [u])]
    have hw_lt : ((u + m : ℕ) : ℤ) - (((k + 1) * s : ℕ) : ℤ) < m := by
      push_cast; dsimp [u, m]; nlinarith
    rw [hshift_lt (k + 1 - ε) ((k + 1) * s) (u + m) J hw_lt]
    have hcs_lt : ((u + m : ℕ) : ℤ) - (((k + 1) * r : ℕ) : ℤ) < m := by
      have h1 : (k + 1) * r = u + r := by dsimp [u]; ring
      rw [h1]; push_cast; dsimp [m]; omega
    rw [hshift_lt (k + 1 - ε) ((k + 1) * r) (u + m) C hcs_lt]
    have hws_eq : ((u + m : ℕ) : ℤ) - ((k * s : ℕ) : ℤ) = w + s := by dsimp [w, m]; push_cast; ring
    have hw_eq : ((u + m : ℕ) : ℤ) - (((k + 1) * s : ℕ) : ℤ) = w := by dsimp [w, m]; push_cast; ring
    have hs_eq : ((u + m : ℕ) : ℤ) - (((k + 1) * r : ℕ) : ℤ) = (s : ℤ) := by dsimp [u, m]; push_cast; ring
    have hCm : C.coeff m = 1 := by simpa [m] using hones2 0 (by omega)
    have hke : ε ≤ k := by omega
    rw [hws_eq, hw_eq, hs_eq, cAt_nat, hcs, hCm, hC0, Nat.cast_sub hke]
    ring
  -- 5. Sign of lam k: cAt J u = 0, 1 ≤ lam k, 1 + ε < k
  have hsign : cAt J (u : ℤ) = 0 ∧ 1 ≤ lam k ∧ 1 + ε < k := by
    rcases hε01 with hε0 | hε1
    · have hDu_dir : D.coeff u = cAt J (u : ℤ) - 1 := by
        have hDc : D.coeff u = cAt Jt (u : ℤ) - cAt Ct (u : ℤ) := by rw [← cAt_nat, cAt_sub]
        rw [hDc, hJt_cAt, hCt_cAt, hε0]
        simp only [Nat.cast_zero, zero_mul, add_zero, cAt_nat]
        have hCu : C.coeff u = 1 := hones1 k (le_of_lt hkd)
        rw [hCu]
      have hJu_bin := cAt_bin hJbin (u : ℤ)
      omega
    · -- Case ε = 1
      have hJhr_zero : ∀ h, 1 ≤ h → h < k → cAt J ((h * r : ℕ) : ℤ) = 0 := by
        intro h hh1 hhk
        induction h with
        | zero => omega
        | succ h' ih =>
          by_cases hh'0 : h' = 0
          · subst hh'0
            simp only [zero_add, one_mul, cAt_nat]
            omega
          · have hih := ih (by omega) (by omega)
            have hlow := hlower (h' + 1) (by omega) (by omega)
            rw [hD_col_low (h' + 1) (by omega) hhk, hε1] at hlow
            simp only [Nat.cast_one, one_mul, Nat.add_sub_cancel] at hlow
            have hnn := cAt_nonneg hJbin (((h' + 1) * r : ℕ) : ℤ)
            omega
      have hJ_step : ∀ n : ℤ, n + s < u → cAt J n ≤ cAt J (n + s) + cAt J (n - r) := by
        intro n hns
        have h0 := hJt_nonneg_lt_u (n + s) hns
        rw [hJt_cAt, hε1] at h0
        simp only [Nat.cast_one, one_mul] at h0
        have hm_arg : n + s - m = n - r := by dsimp [m]; push_cast; ring
        have hs_arg : n + s - s = n := by ring
        rw [hm_arg, hs_arg] at h0
        omega
      have hJ_grid : ∀ h, 1 ≤ h → h < k → ∀ l : ℕ, cAt J ((h : ℤ) * r - (l : ℤ) * s) = 0 := by
        intro h
        induction h with
        | zero => intro h0; omega
        | succ h' ih_h =>
          intro _ hhk l
          induction l with
          | zero =>
            simp only [Nat.cast_zero, zero_mul, sub_zero]
            have := hJhr_zero (h' + 1) (by omega) hhk
            simpa [Nat.cast_mul] using this
          | succ l' ih_l =>
            let n : ℤ := ((h' + 1 : ℕ) : ℤ) * r - ((l' + 1 : ℕ) : ℤ) * s
            have hns_eq : n + s = ((h' + 1 : ℕ) : ℤ) * r - (l' : ℤ) * s := by
              dsimp [n]; push_cast; ring
            have hns_lt : n + s < u := by
              rw [hns_eq]
              have h1 : ((h' + 1 : ℕ) : ℤ) * r < (k : ℤ) * r := by
                have : ((h' + 1 : ℕ) : ℤ) < k := by exact_mod_cast hhk
                nlinarith
              have h2 : (0 : ℤ) ≤ (l' : ℤ) * s := by positivity
              have hu_cast : (u : ℤ) = (k : ℤ) * r := by simp [u]
              rw [hu_cast]; linarith
            have hst := hJ_step n hns_lt
            rw [hns_eq, ih_l, zero_add] at hst
            have hnr_zero : cAt J (n - r) = 0 := by
              by_cases hh'0 : h' = 0
              · subst hh'0
                apply cAt_of_neg
                dsimp [n]; push_cast
                have : (1 : ℤ) ≤ s := by omega
                nlinarith
              · have hnr_eq : n - r = (h' : ℤ) * r - ((l' + 1 : ℕ) : ℤ) * s := by
                  dsimp [n]; push_cast; ring
                rw [hnr_eq]
                exact ih_h (by omega) (by omega) (l' + 1)
            rw [hnr_zero] at hst
            have hnn := cAt_nonneg hJbin n
            linarith
      have hJum : cAt J ((u : ℤ) - m) = 0 := by
        have harg : (u : ℤ) - m = ((k - 1 : ℕ) : ℤ) * r - ((1 : ℕ) : ℤ) * s := by
          dsimp [u, m]; push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
        rw [harg]
        exact hJ_grid (k - 1) (by omega) (by omega) 1
      have hdesc : ∀ l : ℕ, 1 ≤ l → cAt J ((u : ℤ) - (l : ℤ) * s) ≤ cAt J ((u : ℤ) - s) := by
        intro l hl
        induction l with
        | zero => omega
        | succ l' ih =>
          by_cases hl'0 : l' = 0
          · subst hl'0; simp
          · have hih := ih (by omega)
            let n : ℤ := (u : ℤ) - ((l' + 1 : ℕ) : ℤ) * s
            have hns_eq : n + s = (u : ℤ) - (l' : ℤ) * s := by dsimp [n]; push_cast; ring
            have hns_lt : n + s < u := by
              rw [hns_eq]
              have : (1 : ℤ) ≤ (l' : ℤ) := by omega
              have : (1 : ℤ) ≤ (s : ℤ) := by omega
              nlinarith
            have hst := hJ_step n hns_lt
            have hnr_eq : n - r = ((k - 1 : ℕ) : ℤ) * r - ((l' + 1 : ℕ) : ℤ) * s := by
              dsimp [n, u]; push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
            rw [hns_eq, hnr_eq, hJ_grid (k - 1) (by omega) (by omega) (l' + 1), add_zero] at hst
            linarith
      have hJv_le : cAt J v ≤ cAt J ((u : ℤ) - s) := by
        have hv_eq : v = (u : ℤ) - ((k - 1 : ℕ) : ℤ) * s := by
          dsimp [v]; push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
        rw [hv_eq]
        exact hdesc (k - 1) (by omega)
      have hCtu : cAt Ct (u : ℤ) = cAt C ((u : ℤ) - m) := by
        rw [hCt_cAt, hε1]
        simp only [Nat.cast_one, one_mul, cAt_nat]
        have hCu : C.coeff u = 1 := hones1 k (le_of_lt hkd)
        have hCur : cAt C ((u : ℤ) - r) = 1 := by
          have harg : (u : ℤ) - r = (((k - 1) * r : ℕ) : ℤ) := by
            dsimp [u]; push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
          rw [harg, cAt_nat]
          exact hones1 (k - 1) (by omega)
        rw [hCu, hCur]; ring
      have hJtu : cAt Jt (u : ℤ) = cAt J (u : ℤ) - cAt J ((u : ℤ) - s) := by
        rw [hJt_cAt, hε1, hJum]; push_cast; ring
      have heq1 : cAt J (u : ℤ) + lam k = cAt J ((u : ℤ) - s) + cAt C ((u : ℤ) - m) := by
        have hDc : D.coeff u = cAt Jt (u : ℤ) - cAt Ct (u : ℤ) := by rw [← cAt_nat, cAt_sub]
        rw [hDu, hJtu, hCtu] at hDc
        linarith
      have hineq1 : cAt J v ≤ cAt J (u : ℤ) + lam k := by
        have hnn := cAt_nonneg hCbin ((u : ℤ) - m)
        linarith
      have hineq2 : cAt J (u : ℤ) + cAt J v * lam k ≤ 0 := by
        have hlow := hlower k hk2 (by omega)
        rw [hDus, hε1] at hlow
        simp only [Nat.cast_one, one_mul] at hlow
        rw [hJhr_zero (k - 1) (by omega) (by omega)] at hlow
        dsimp [u] at hlow ⊢
        linarith
      have hJv0 : cAt J v = 0 := by
        rcases cAt_bin hJbin v with h0 | h1
        · exact h0
        · rw [h1, one_mul] at hineq2
          rw [h1] at hineq1
          omega
      have hJu0 : cAt J (u : ℤ) = 0 := by
        rw [hJv0, zero_mul, add_zero] at hineq2
        have hnn := cAt_nonneg hJbin (u : ℤ)
        omega
      have hlam_pos : 1 ≤ lam k := by
        rw [hJu0, zero_add] at heq1
        have hnn1 := cAt_nonneg hJbin ((u : ℤ) - s)
        have hnn2 := cAt_nonneg hCbin ((u : ℤ) - m)
        omega
      have hk_gt : 1 + ε < k := by
        rw [hε1]
        by_contra hle
        have hk_eq : k = 2 := by omega
        have hus_v : (u : ℤ) - s = v := by dsimp [v]; rw [hk_eq]; push_cast; ring
        have hum_neg : (u : ℤ) - m < 0 := by dsimp [u, m]; rw [hk_eq]; push_cast; omega
        rw [hJu0, zero_add, hus_v, hJv0, cAt_of_neg C hum_neg, add_zero] at heq1
        omega
      exact ⟨hJu0, hlam_pos, hk_gt⟩
  obtain ⟨hJu0, hlam_pos, hk_gt⟩ := hsign
  -- 6. Eliminate lam (k + 1) and derive final contradiction
  have hJw_bin := cAt_bin hJbin w
  have hJw_quad : cAt J w * (cAt J w - 1) = 0 := by
    rcases hJw_bin with h0 | h1
    · simp [h0]
    · simp [h1]
  have hcomb_eq : D.coeff (u + m) + cAt J w * D.coeff (u + r) =
      lam k * ((k : ℤ) - 1 - (ε : ℤ) + cAt J (w + s)) := by
    rw [hDum, hDur]
    linear_combination lam k * hJw_quad
  have hcomb_gt : cAt J (w + s) < D.coeff (u + m) + cAt J w * D.coeff (u + r) := by
    rw [hcomb_eq]
    have h1 : (1 : ℤ) ≤ (k : ℤ) - 1 - (ε : ℤ) := by omega
    have hnn := cAt_nonneg hJbin (w + s)
    nlinarith
  have hDum_le : D.coeff (u + m) ≤ -(ε : ℤ) * cAt J ((u + r : ℕ) : ℤ) := by
    have hlow := hlower (k + 1) (by omega) (le_refl _)
    have harg1 : (k + 1) * r + s = u + m := by dsimp [u, m]; ring
    have harg2 : (k + 1 - 1) * r = u := by simp [u]
    have harg3 : (k + 1) * r = u + r := by dsimp [u]; ring
    rw [harg1, harg2, harg3, hJu0] at hlow
    linarith
  have hDur_le : D.coeff (u + r) ≤ cAt J ((u + r : ℕ) : ℤ) + (ε : ℤ) - (1 - (ε : ℤ)) := by
    have hDc : D.coeff (u + r) = cAt Jt ((u + r : ℕ) : ℤ) - cAt Ct ((u + r : ℕ) : ℤ) := by
      rw [← cAt_nat, cAt_sub]
    rw [hDc, hJt_cAt, hCt_cAt]
    have hCur1 : cAt C ((u + r : ℕ) : ℤ) = 1 := by
      rw [cAt_nat]
      have : u + r = (k + 1) * r := by dsimp [u]; ring
      rw [this]
      exact hones1 (k + 1) (by omega)
    have hCu1 : cAt C (((u + r : ℕ) : ℤ) - r) = 1 := by
      have harg : ((u + r : ℕ) : ℤ) - r = (u : ℤ) := by push_cast; ring
      rw [harg, cAt_nat]
      exact hones1 k (le_of_lt hkd)
    have hJ1 := cAt_le_one hJbin (((u + r : ℕ) : ℤ) - m)
    have hJ2 := cAt_nonneg hJbin (((u + r : ℕ) : ℤ) - s)
    have hC3 := cAt_nonneg hCbin (((u + r : ℕ) : ℤ) - m)
    rw [hCur1, hCu1]
    rcases hε01 with h0 | h1
    · rw [h0]; simp only [Nat.cast_zero]; linarith
    · rw [h1]; simp only [Nat.cast_one]; linarith
  have hcomb_le : D.coeff (u + m) + cAt J w * D.coeff (u + r) ≤ (ε : ℤ) * cAt J w := by
    have hJur_le := cAt_le_one hJbin ((u + r : ℕ) : ℤ)
    have hJur_nn := cAt_nonneg hJbin ((u + r : ℕ) : ℤ)
    rcases hJw_bin with h0 | h1
    · rw [h0, zero_mul, add_zero, mul_zero]
      rcases hε01 with he0 | he1
      · rw [he0] at hDum_le; simp only [Nat.cast_zero] at hDum_le; linarith
      · rw [he1] at hDum_le; simp only [Nat.cast_one] at hDum_le; linarith
    · rw [h1, one_mul, mul_one]
      rcases hε01 with he0 | he1
      · rw [he0] at hDum_le hDur_le ⊢; simp only [Nat.cast_zero] at hDum_le hDur_le ⊢; linarith
      · rw [he1] at hDum_le hDur_le ⊢; simp only [Nat.cast_one] at hDum_le hDur_le ⊢; linarith
  have hws_lt_u : w + s < u := by
    dsimp [w, u, m]; push_cast; nlinarith
  have hws_lt_m : w + s < m := by
    dsimp [w, u, m]; push_cast; nlinarith
  have hεJw_le : (ε : ℤ) * cAt J w ≤ cAt J (w + s) := by
    have h0 := hJt_nonneg_lt_u (w + s) hws_lt_u
    rw [hJt_cAt] at h0
    have hneg : w + s - m < 0 := by omega
    rw [cAt_of_neg J hneg] at h0
    have hs_cancel : w + s - s = w := by ring
    rw [hs_cancel] at h0
    linarith
  linarith

/-! ### Section 4: Algebraic integrality, projection L, and no unfair trinomials -/

lemma isIntegral_neg_of_trinomial
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {a : ℝ} {B : ℝ[X]} {C : ℤ[X]}
    (hCmon : C.Monic) (hC0 : C.coeff 0 = 1)
    (hCAB : C.map (Int.castRingHom ℝ) = (1 + Polynomial.C a * X ^ r + X ^ (r + s)) * B) :
    IsIntegral ℤ (-a) := by
  let A_R : ℝ[X] := 1 + Polynomial.C a * X ^ r + X ^ (r + s)
  let A_C : ℂ[X] := A_R.map (algebraMap ℝ ℂ)
  have hdeg : 0 < A_C.degree := by
    have hA_mon : A_R.Monic := by
      dsimp [A_R]
      rw [add_comm _ (X ^ (r + s))]
      apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow (r + s))
      calc (1 + Polynomial.C a * X ^ r).degree
          ≤ max (1 : ℝ[X]).degree (Polynomial.C a * X ^ r).degree := Polynomial.degree_add_le _ _
        _ < (X ^ (r + s) : ℝ[X]).degree := by
            rw [Polynomial.degree_X_pow]
            apply max_lt
            · exact lt_of_le_of_lt Polynomial.degree_one_le (by exact_mod_cast (by omega : 0 < r + s))
            · calc (Polynomial.C a * X ^ r).degree
                  ≤ (Polynomial.C a).degree + (X ^ r : ℝ[X]).degree := Polynomial.degree_mul_le _ _
                _ ≤ 0 + (r : WithBot ℕ) := by
                    gcongr
                    · exact Polynomial.degree_C_le
                    · rw [Polynomial.degree_X_pow]
                _ < ((r + s : ℕ) : WithBot ℕ) := by rw [zero_add]; exact_mod_cast (by omega : r < r + s)
    have hAC_mon : A_C.Monic := hA_mon.map _
    have hAC_nat : A_C.natDegree = r + s := by
      have h1 : A_R.natDegree = r + s := by
        dsimp [A_R]
        rw [add_comm _ (X ^ (r + s))]
        rw [Polynomial.natDegree_add_eq_left_of_degree_lt]
        · exact Polynomial.natDegree_X_pow (r + s)
        · calc (1 + Polynomial.C a * X ^ r).degree
              ≤ max (1 : ℝ[X]).degree (Polynomial.C a * X ^ r).degree := Polynomial.degree_add_le _ _
            _ < (X ^ (r + s) : ℝ[X]).degree := by
                rw [Polynomial.degree_X_pow]
                apply max_lt
                · exact lt_of_le_of_lt Polynomial.degree_one_le (by exact_mod_cast (by omega : 0 < r + s))
                · calc (Polynomial.C a * X ^ r).degree
                      ≤ (Polynomial.C a).degree + (X ^ r : ℝ[X]).degree := Polynomial.degree_mul_le _ _
                    _ ≤ 0 + (r : WithBot ℕ) := by
                        gcongr
                        · exact Polynomial.degree_C_le
                        · rw [Polynomial.degree_X_pow]
                    _ < ((r + s : ℕ) : WithBot ℕ) := by rw [zero_add]; exact_mod_cast (by omega : r < r + s)
      rw [hA_mon.natDegree_map, h1]
    rw [Polynomial.degree_eq_natDegree hAC_mon.ne_zero, hAC_nat]
    exact_mod_cast (by omega : 0 < r + s)
  obtain ⟨α, hα⟩ := Complex.exists_root hdeg
  have hα_eq : 1 + (a : ℂ) * α ^ r + α ^ (r + s) = 0 := by
    have h1 : A_C.eval α = 0 := hα
    dsimp [A_C, A_R] at h1
    simpa [Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
           Polynomial.eval₂_X, Polynomial.eval₂_C] using h1
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow hr.ne', zero_pow (by omega : r + s ≠ 0), mul_zero, add_zero, add_zero] at hα_eq
    exact one_ne_zero hα_eq
  have hC_eval : Polynomial.aeval α C = 0 := by
    have hmap : C.map (algebraMap ℤ ℂ) = A_C * B.map (algebraMap ℝ ℂ) := by
      have := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hCAB
      rw [Polynomial.map_map, Polynomial.map_mul] at this
      have hcomp : (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) = algebraMap ℤ ℂ := by
        ext; simp
      rw [hcomp] at this
      exact this
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap, Polynomial.eval_mul, hα, zero_mul]
  have hα_int : IsIntegral ℤ α := ⟨C, hCmon, hC_eval⟩
  have hCrev_mon : C.reverse.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_reverse_eq (by omega),
        Polynomial.coeff_reverse, Polynomial.revAt_le (le_refl _), Nat.sub_self, hC0]
  have hCrev_eval : Polynomial.aeval α⁻¹ C.reverse = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℂ) (Nat.lt_succ_of_le (natDegree_reverse_le C))]
    have hmul : α ^ C.natDegree * ∑ i ∈ range (C.natDegree + 1),
        (C.reverse.coeff i : ℂ) * (α⁻¹) ^ i = Polynomial.aeval α C := by
      rw [Finset.mul_sum, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      refine Finset.sum_bij (fun i _ => C.natDegree - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_range] at hi₁ hi₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨C.natDegree - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi
        rw [Finset.mem_range] at hi
        rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by omega)]
        simp only [eq_intCast]
        have hpow : α ^ C.natDegree * (α⁻¹) ^ i = α ^ (C.natDegree - i) := by
          rw [inv_pow]
          have hadd : C.natDegree = (C.natDegree - i) + i := by omega
          conv_lhs => rw [hadd, pow_add]
          field_simp [pow_ne_zero i hα_ne]
        linear_combination (C.coeff (C.natDegree - i) : ℂ) * hpow
    rw [hC_eval] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero C.natDegree hα_ne)
  have hαinv_int : IsIntegral ℤ α⁻¹ := ⟨C.reverse, hCrev_mon, hCrev_eval⟩
  have hnega_eq : ((-a : ℝ) : ℂ) = α ^ s + (α⁻¹) ^ r := by
    have hr_ne : α ^ r ≠ 0 := pow_ne_zero r hα_ne
    apply mul_left_cancel₀ hr_ne
    rw [mul_add, ← pow_add, inv_pow, mul_inv_cancel₀ hr_ne]
    push_cast
    linear_combination -hα_eq
  have hnega_C : IsIntegral ℤ ((-a : ℝ) : ℂ) := by
    rw [hnega_eq]
    exact (hα_int.pow s).add (hαinv_int.pow r)
  obtain ⟨p, hp_mon, hp_ev⟩ := hnega_C
  refine ⟨p, hp_mon, ?_⟩
  apply Complex.ofReal_injective
  have hmap : Complex.ofRealHom (Polynomial.aeval (-a) p) = Polynomial.aeval ((-a : ℝ) : ℂ) p := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
    congr 1
  exact (by simpa [Complex.ofRealHom] using hmap.trans hp_ev : Complex.ofReal (Polynomial.aeval (-a) p) = Complex.ofReal 0)

noncomputable def homog (d r m : ℕ) (f : ℤ[X]) : ℤ[X] :=
  ∑ j ∈ range (d + 1), Polynomial.C (f.coeff j) * (1 + X ^ m) ^ j * X ^ (r * (d - j))

lemma homog_natDegree_le (d r m : ℕ) (hrm : r < m) (f : ℤ[X]) :
    (homog d r m f).natDegree ≤ m * d := by
  dsimp [homog]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, ?_⟩
  intro j hj
  rw [Finset.mem_range] at hj
  calc (Polynomial.C (f.coeff j) * (1 + X ^ m) ^ j * X ^ (r * (d - j))).natDegree
      ≤ (Polynomial.C (f.coeff j) * (1 + X ^ m) ^ j).natDegree + (X ^ (r * (d - j)) : ℤ[X]).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ ((Polynomial.C (f.coeff j)).natDegree + ((1 + X ^ m : ℤ[X]) ^ j).natDegree) + r * (d - j) := by
        gcongr
        · exact Polynomial.natDegree_mul_le
        · exact Polynomial.natDegree_X_pow_le _
    _ ≤ (0 + j * (1 + X ^ m : ℤ[X]).natDegree) + r * (d - j) := by
        gcongr
        · simp
        · exact Polynomial.natDegree_pow_le
    _ ≤ j * m + r * (d - j) := by
        rw [zero_add]
        have hUm : (1 + X ^ m : ℤ[X]).natDegree ≤ m := by
          refine le_trans (Polynomial.natDegree_add_le _ _) ?_
          simp
        gcongr
    _ ≤ m * d := by
        have h1 : r * (d - j) ≤ m * (d - j) := Nat.mul_le_mul_right _ (le_of_lt hrm)
        have h2 : j * m + m * (d - j) = m * d := by
          rw [mul_comm j m, ← mul_add, Nat.add_sub_of_le (by omega : j ≤ d)]
        omega

lemma homog_coeff_zero {d r m : ℕ} (hr : 0 < r) (hm : 0 < m) {f : ℤ[X]} (hf : f.coeff d = 1) :
    (homog d r m f).coeff 0 = 1 := by
  dsimp [homog]
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
  · rw [Nat.sub_self, mul_zero, pow_zero, mul_one, hf, map_one, one_mul]
    simp [Polynomial.coeff_zero_eq_eval_zero, hm.ne']
  · intro j hj hne
    rw [Finset.mem_range] at hj
    have hpos : 0 < r * (d - j) := Nat.mul_pos hr (by omega)
    rw [mul_comm _ (X ^ (r * (d - j))), Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  · intro habs
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) habs

lemma homog_monic_natDegree {d r m : ℕ} (hrm : r < m) {f : ℤ[X]} (hf : f.coeff d = 1) :
    (homog d r m f).natDegree = m * d ∧ (homog d r m f).Monic := by
  have hle := homog_natDegree_le d r m hrm f
  have hcoeff : (homog d r m f).coeff (m * d) = 1 := by
    dsimp [homog]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
    · rw [Nat.sub_self, mul_zero, pow_zero, mul_one, hf, map_one, one_mul]
      have hU : (1 + X ^ m : ℤ[X]).Monic ∧ (1 + X ^ m : ℤ[X]).natDegree = m := by
        rw [add_comm]
        have hlt : (1 : ℤ[X]).degree < (X ^ m : ℤ[X]).degree := by
          rw [Polynomial.degree_X_pow]
          exact lt_of_le_of_lt Polynomial.degree_one_le (by exact_mod_cast (by omega : 0 < m))
        exact ⟨Polynomial.Monic.add_of_left (Polynomial.monic_X_pow m) hlt,
               by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]⟩
      have hpow : ((1 + X ^ m : ℤ[X]) ^ d).Monic := hU.1.pow d
      have hdeg : ((1 + X ^ m : ℤ[X]) ^ d).natDegree = m * d := by
        rw [hU.1.natDegree_pow, hU.2, mul_comm]
      rw [← hdeg]
      exact hpow.leadingCoeff
    · intro j hj hne
      rw [Finset.mem_range] at hj
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      calc (Polynomial.C (f.coeff j) * (1 + X ^ m) ^ j * X ^ (r * (d - j))).natDegree
          ≤ (Polynomial.C (f.coeff j) * (1 + X ^ m) ^ j).natDegree + (X ^ (r * (d - j)) : ℤ[X]).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ ((Polynomial.C (f.coeff j)).natDegree + ((1 + X ^ m : ℤ[X]) ^ j).natDegree) + r * (d - j) := by
            gcongr
            · exact Polynomial.natDegree_mul_le
            · exact Polynomial.natDegree_X_pow_le _
        _ ≤ (0 + j * (1 + X ^ m : ℤ[X]).natDegree) + r * (d - j) := by
            gcongr
            · simp
            · exact Polynomial.natDegree_pow_le
        _ ≤ j * m + r * (d - j) := by
            rw [zero_add]
            have hUm : (1 + X ^ m : ℤ[X]).natDegree ≤ m := by
              refine le_trans (Polynomial.natDegree_add_le _ _) ?_
              simp
            gcongr
        _ < m * d := by
            have h1 : r * (d - j) < m * (d - j) := Nat.mul_lt_mul_of_pos_right hrm (by omega)
            have h2 : j * m + m * (d - j) = m * d := by
              rw [mul_comm j m, ← mul_add, Nat.add_sub_of_le (by omega : j ≤ d)]
            omega
    · intro habs
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) habs
  have hdeg : (homog d r m f).natDegree = m * d := by
    apply le_antisymm hle
    apply Polynomial.le_natDegree_of_ne_zero
    rw [hcoeff]; exact one_ne_zero
  exact ⟨hdeg, by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff]⟩

lemma reflect_one_add_X_pow (m : ℕ) :
    Polynomial.reflect m (1 + X ^ m : ℤ[X]) = 1 + X ^ m := by
  ext n
  rw [Polynomial.coeff_reflect]
  by_cases hn : n ≤ m
  · rw [Polynomial.revAt_le hn]
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    by_cases h0 : n = 0
    · subst h0; split_ifs <;> omega
    · by_cases hm : n = m
      · subst hm; split_ifs <;> omega
      · have h1 : m - n ≠ 0 := by omega
        have h2 : m - n ≠ m := by omega
        simp [h0, hm, h1, h2]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]

lemma homog_reverse {d r s : ℕ} (hr : 0 < r) (hs : 0 < s) {f : ℤ[X]} (hf : f.coeff d = 1) :
    (homog d r (r + s) f).reverse = homog d s (r + s) f := by
  let m := r + s
  have hdeg := (homog_monic_natDegree (by omega : r < m) hf).1
  unfold Polynomial.reverse
  rw [hdeg]
  have hterm : ∀ j ∈ range (d + 1),
      Polynomial.reflect (m * d) (Polynomial.C (f.coeff j) * (1 + X ^ m) ^ j * X ^ (r * (d - j))) =
      Polynomial.C (f.coeff j) * (1 + X ^ m) ^ j * X ^ (s * (d - j)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hUm_deg : (1 + X ^ m : ℤ[X]).natDegree ≤ m := by
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_
      simp
    have hUj_deg : ((1 + X ^ m : ℤ[X]) ^ j).natDegree ≤ m * j := by
      calc ((1 + X ^ m : ℤ[X]) ^ j).natDegree ≤ j * (1 + X ^ m : ℤ[X]).natDegree := Polynomial.natDegree_pow_le
        _ ≤ j * m := Nat.mul_le_mul_left j hUm_deg
        _ = m * j := mul_comm j m
    have hCU_deg : (Polynomial.C (f.coeff j) * (1 + X ^ m) ^ j).natDegree ≤ m * j := by
      calc (Polynomial.C (f.coeff j) * (1 + X ^ m) ^ j).natDegree
          ≤ (Polynomial.C (f.coeff j)).natDegree + ((1 + X ^ m : ℤ[X]) ^ j).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + m * j := by gcongr; simp
        _ = m * j := zero_add _
    have hX_deg : (X ^ (r * (d - j)) : ℤ[X]).natDegree ≤ m * (d - j) := by
      calc (X ^ (r * (d - j)) : ℤ[X]).natDegree ≤ r * (d - j) := Polynomial.natDegree_X_pow_le _
        _ ≤ m * (d - j) := Nat.mul_le_mul_right _ (by omega)
    have hsplit : m * d = m * j + m * (d - j) := by
      rw [← mul_add, Nat.add_sub_of_le (by omega : j ≤ d)]
    rw [hsplit, Polynomial.reflect_mul _ _ hCU_deg hX_deg]
    have href1 : Polynomial.reflect (m * j) (Polynomial.C (f.coeff j) * (1 + X ^ m) ^ j) =
        Polynomial.C (f.coeff j) * (1 + X ^ m) ^ j := by
      rw [show m * j = 0 + m * j from (zero_add _).symm,
          Polynomial.reflect_mul _ _ (by simp) hUj_deg]
      have hCref : Polynomial.reflect 0 (Polynomial.C (f.coeff j)) = Polynomial.C (f.coeff j) := by
        ext k; rw [Polynomial.coeff_reflect]
        by_cases hk : k = 0
        · subst hk; simp
        · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
      have hUref : ∀ n, Polynomial.reflect (m * n) ((1 + X ^ m : ℤ[X]) ^ n) = (1 + X ^ m) ^ n := by
        intro n
        induction n with
        | zero =>
          simp only [mul_zero, pow_zero]
          ext k; rw [Polynomial.coeff_reflect]
          by_cases hk : k = 0
          · subst hk; simp
          · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
        | succ n ih =>
          rw [pow_succ, mul_add, mul_one, Polynomial.reflect_mul _ _ _ hUm_deg, ih, reflect_one_add_X_pow]
          calc ((1 + X ^ m : ℤ[X]) ^ n).natDegree ≤ n * (1 + X ^ m : ℤ[X]).natDegree := Polynomial.natDegree_pow_le
            _ ≤ n * m := Nat.mul_le_mul_left n hUm_deg
            _ = m * n := mul_comm n m
      rw [hCref, hUref j]
    have href2 : Polynomial.reflect (m * (d - j)) (X ^ (r * (d - j)) : ℤ[X]) = X ^ (s * (d - j)) := by
      ext k
      rw [Polynomial.coeff_reflect, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
      by_cases hk : k ≤ m * (d - j)
      · rw [Polynomial.revAt_le hk]
        have heq : m * (d - j) - k = r * (d - j) ↔ k = s * (d - j) := by
          have : m * (d - j) = r * (d - j) + s * (d - j) := by dsimp [m]; ring
          omega
        by_cases hks : k = s * (d - j)
        · rw [if_pos (heq.mpr hks), if_pos hks]
        · rw [if_neg (mt heq.mp hks), if_neg hks]
      · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
        have h1 : k ≠ r * (d - j) := by
          have : r * (d - j) ≤ m * (d - j) := Nat.mul_le_mul_right _ (by omega)
          omega
        have h2 : k ≠ s * (d - j) := by
          have : s * (d - j) ≤ m * (d - j) := Nat.mul_le_mul_right _ (by omega)
          omega
        rw [if_neg h1, if_neg h2]
    rw [href1, href2]
  dsimp [homog]
  ext k
  rw [Polynomial.coeff_reflect, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [← Polynomial.coeff_reflect, hterm j hj]

lemma homog_toPowerSeries {d r m : ℕ} (hr : 0 < r) (hm : 0 < m) {M : ℤ[X]} (hMdeg : M.natDegree = d) :
    ((homog d r m M : ℤ[X]) : PowerSeries ℤ) =
    uPS m ^ d * PowerSeries.substAlgHom (R := ℤ) (hasSubst_X_pow_mul_uInv hr hm) ((M.reverse : ℤ[X]) : PowerSeries ℤ) := by
  let pr := PowerSeries.X ^ r * uInv hm
  let φ := PowerSeries.substAlgHom (R := ℤ) (hasSubst_X_pow_mul_uInv hr hm)
  have hMrev_coe : ((M.reverse : ℤ[X]) : PowerSeries ℤ) =
      ∑ k ∈ range (d + 1), PowerSeries.C (M.coeff (d - k)) * PowerSeries.X ^ k := by
    ext n
    rw [Polynomial.coeff_coe, Polynomial.coeff_reverse, hMdeg, map_sum]
    by_cases hn : n ≤ d
    · rw [Polynomial.revAt_le hn, Finset.sum_eq_single n]
      · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_pos rfl, mul_one]
      · intro k _ hne
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hne.symm, mul_zero]
      · intro habs
        exact absurd (Finset.mem_range.mpr (by omega)) habs
    · rw [Polynomial.revAt_eq_self_of_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      symm
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero]
  rw [hMrev_coe, map_sum, Finset.mul_sum]
  dsimp [homog]
  rw [show ((∑ j ∈ range (d + 1), Polynomial.C (M.coeff j) * (1 + X ^ m) ^ j * X ^ (r * (d - j)) : ℤ[X]) : PowerSeries ℤ) =
      ∑ j ∈ range (d + 1), ((Polynomial.C (M.coeff j) * (1 + X ^ m) ^ j * X ^ (r * (d - j)) : ℤ[X]) : PowerSeries ℤ) by
    ext n; rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff, map_sum]
    exact Finset.sum_congr rfl fun j _ => (Polynomial.coeff_coe _ _).symm]
  refine Finset.sum_bij (fun j _ => d - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
  · intro k hk; rw [Finset.mem_range] at hk
    exact ⟨d - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    have hjd : j ≤ d := by omega
    rw [map_mul, map_pow, PowerSeries.substAlgHom_X]
    have hφC : PowerSeries.substAlgHom (R := ℤ) (hasSubst_X_pow_mul_uInv hr hm) (PowerSeries.C (M.coeff (d - (d - j)))) = PowerSeries.C (M.coeff (d - (d - j))) := AlgHom.commutes φ _
    rw [hφC]
    have hddj : d - (d - j) = j := by omega
    rw [hddj]
    have hprod_coe : ((Polynomial.C (M.coeff j) * (1 + X ^ m) ^ j * X ^ (r * (d - j)) : ℤ[X]) : PowerSeries ℤ) =
        PowerSeries.C (M.coeff j) * uPS m ^ j * PowerSeries.X ^ (r * (d - j)) := by
      have hUcoe : ((1 + X ^ m : ℤ[X]) : PowerSeries ℤ) = uPS m := by
        ext n; simp [uPS]
      have hCcoe : ((Polynomial.C (M.coeff j) : ℤ[X]) : PowerSeries ℤ) = PowerSeries.C (M.coeff j) := by
        ext n; rw [Polynomial.coeff_coe, Polynomial.coeff_C, PowerSeries.coeff_C]
      have hXcoe : ((X ^ (r * (d - j)) : ℤ[X]) : PowerSeries ℤ) = PowerSeries.X ^ (r * (d - j)) := by
        ext n; simp [Polynomial.coeff_X_pow, PowerSeries.coeff_X_pow]
      rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow, hUcoe, hCcoe, hXcoe]
    rw [hprod_coe]
    rw [mul_pow, ← pow_mul]
    have hpow : uPS m ^ d * uInv hm ^ (d - j) = uPS m ^ j := by
      have hd_eq : uPS m ^ d = uPS m ^ j * uPS m ^ (d - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjd]
      rw [hd_eq, mul_assoc, ← mul_pow, uPS_mul_uInv hm, one_pow, mul_one]
    calc PowerSeries.C (M.coeff j) * uPS m ^ j * PowerSeries.X ^ (r * (d - j))
        = PowerSeries.C (M.coeff j) * (uPS m ^ d * uInv hm ^ (d - j)) * PowerSeries.X ^ (r * (d - j)) := by
          rw [hpow]
      _ = uPS m ^ d * (PowerSeries.C (M.coeff j) * (PowerSeries.X ^ (r * (d - j)) * uInv hm ^ (d - j))) := by
          ring

lemma coeff_homog_le_r {d r m : ℕ} (hr : 0 < r) (hrm : r < m) (hd : 2 ≤ d)
    {M : ℤ[X]} (_hMd : M.coeff d = 1) :
    (∀ k, 0 < k → k < r → (homog d r m M).coeff k = 0) ∧
    (homog d r m M).coeff r = M.coeff (d - 1) := by
  have hUm_coeff : ∀ j k, 0 < k → k < m → ((1 + X ^ m : ℤ[X]) ^ j).coeff k = 0 := by
    intro j
    induction j with
    | zero => intro k hk _; simp [Polynomial.coeff_one, hk.ne']
    | succ j ih =>
      intro k hk hkm
      rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add, ih k hk hkm, zero_add]
      rw [mul_comm _ (X ^ m), Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  have hUm_zero : ∀ j, ((1 + X ^ m : ℤ[X]) ^ j).coeff 0 = 1 := by
    intro j
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega : m ≠ 0),
        add_zero, one_pow]
  constructor
  · intro k hk0 hkr
    dsimp [homog]
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hjd : j = d
    · rw [hjd, Nat.sub_self, mul_zero, pow_zero, mul_one, Polynomial.coeff_C_mul,
          hUm_coeff d k hk0 (by omega), mul_zero]
    · have hlt : k < r * (d - j) := by
        have : 1 ≤ d - j := by omega
        nlinarith
      rw [mul_comm _ (X ^ (r * (d - j))), Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  · dsimp [homog]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (d - 1)]
    · have hsub : d - (d - 1) = 1 := by omega
      rw [hsub, mul_one, mul_comm _ (X ^ r), Polynomial.coeff_X_pow_mul', if_pos (le_refl _),
          Nat.sub_self, Polynomial.coeff_C_mul, hUm_zero (d - 1), mul_one]
    · intro j hj hne
      rw [Finset.mem_range] at hj
      by_cases hjd : j = d
      · rw [hjd, Nat.sub_self, mul_zero, pow_zero, mul_one, Polynomial.coeff_C_mul,
            hUm_coeff d r hr hrm, mul_zero]
      · have hlt : r < r * (d - j) := by
          have : 2 ≤ d - j := by omega
          nlinarith
        rw [mul_comm _ (X ^ (r * (d - j))), Polynomial.coeff_X_pow_mul', if_neg (by omega)]
    · intro habs
      exact absurd (Finset.mem_range.mpr (by omega)) habs

lemma coeff_homog_s_le_r {d r s : ℕ} (hr : 0 < r) (hrs : r < s)
    {M : ℤ[X]} :
    ∀ k, 0 < k → k ≤ r → (homog d s (r + s) M).coeff k = 0 := by
  let m := r + s
  have hUm_coeff : ∀ j k, 0 < k → k < m → ((1 + X ^ m : ℤ[X]) ^ j).coeff k = 0 := by
    intro j
    induction j with
    | zero => intro k hk _; simp [Polynomial.coeff_one, hk.ne']
    | succ j ih =>
      intro k hk hkm
      rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add, ih k hk hkm, zero_add]
      rw [mul_comm _ (X ^ m), Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  intro k hk0 hkr
  dsimp [homog]
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  by_cases hjd : j = d
  · rw [hjd, Nat.sub_self, mul_zero, pow_zero, mul_one, Polynomial.coeff_C_mul,
        hUm_coeff d k hk0 (by omega), mul_zero]
  · have hlt : k < s * (d - j) := by
      have : 1 ≤ d - j := by omega
      nlinarith
    rw [mul_comm _ (X ^ (s * (d - j))), Polynomial.coeff_X_pow_mul', if_neg (by omega)]

set_option maxHeartbeats 1200000 in
theorem no_unfair_trinomial
    {r s : ℕ} (hr : 0 < r) (hrs : r < s)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {B : ℝ[X]} (hB_nn : ∀ n, 0 ≤ B.coeff n) (hB0 : B.coeff 0 = 1)
    (hC_bin : ∀ n, ((1 + Polynomial.C a * X ^ r + X ^ (r + s)) * B).coeff n = 0 ∨
                   ((1 + Polynomial.C a * X ^ r + X ^ (r + s)) * B).coeff n = 1) : False := by
  classical
  let m := r + s
  have hs : 0 < s := by omega
  have hm : 0 < m := by omega
  let A : ℝ[X] := 1 + Polynomial.C a * X ^ r + X ^ m
  let C_R : ℝ[X] := A * B
  -- Lift C_R to C : ℤ[X]
  let C : ℤ[X] := ∑ n ∈ C_R.support, Polynomial.C (if C_R.coeff n = 0 then 0 else 1) * X ^ n
  have hC_coeff : ∀ n, C.coeff n = if C_R.coeff n = 0 then 0 else 1 := by
    intro n
    dsimp [C]
    rw [Polynomial.finsetSum_coeff]
    by_cases hn : n ∈ C_R.support
    · rw [Finset.sum_eq_single n]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
      · intro k _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
      · intro habs; exact absurd hn habs
    · have h0 : C_R.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      rw [if_pos h0]
      apply Finset.sum_eq_zero
      intro k hk
      have hne : k ≠ n := fun he => hn (he ▸ hk)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
  have hCbin : ∀ n, C.coeff n = 0 ∨ C.coeff n = 1 := by
    intro n; rw [hC_coeff]; split_ifs <;> simp
  have hCmap : C.map (Int.castRingHom ℝ) = C_R := by
    ext n
    rw [Polynomial.coeff_map, Int.coe_castRingHom, hC_coeff]
    dsimp [C_R, A]
    rcases hC_bin n with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  have hCR_coeff : ∀ n, C_R.coeff n =
      B.coeff n + (if r ≤ n then a * B.coeff (n - r) else 0) + (if m ≤ n then B.coeff (n - m) else 0) := by
    intro n
    dsimp [C_R]
    have hmul : A * B = B + Polynomial.C a * (X ^ r * B) + X ^ m * B := by dsimp [A]; ring
    rw [hmul, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
    split_ifs <;> ring
  have hC0 : C.coeff 0 = 1 := by
    rw [hC_coeff, hCR_coeff 0, if_neg (by omega : ¬ r ≤ 0), if_neg (by omega : ¬ m ≤ 0), hB0, add_zero, add_zero]
    simp
  have hCne : C ≠ 0 := by
    intro h; rw [h, Polynomial.coeff_zero] at hC0; norm_num at hC0
  have hCmon : C.Monic := by
    rcases hCbin C.natDegree with h0 | h1
    · exact absurd h0 (Polynomial.leadingCoeff_ne_zero.mpr hCne)
    · exact h1
  have hB_le_one : ∀ n, B.coeff n ≤ 1 := by
    intro n
    have hcr := hCR_coeff n
    have h1 : 0 ≤ (if r ≤ n then a * B.coeff (n - r) else 0) := by
      split_ifs
      · exact mul_nonneg ha0.le (hB_nn _)
      · exact le_refl _
    have h2 : 0 ≤ (if m ≤ n then B.coeff (n - m) else 0) := by
      split_ifs
      · exact hB_nn _
      · exact le_refl _
    rcases hC_bin n with h0 | h1' <;> linarith
  -- Support conditions (hcs and hsupp)
  have hcs : C.coeff s = 0 := by
    have hCm := hCR_coeff m
    rw [if_pos (by omega : r ≤ m), if_pos (le_refl m), Nat.sub_self, hB0] at hCm
    have hmr : m - r = s := by dsimp [m]; omega
    rw [hmr] at hCm
    have hCm_le : C_R.coeff m ≤ 1 := by rcases hC_bin m with h | h <;> linarith
    have hBs : B.coeff s = 0 := by
      have hBm := hB_nn m
      have hBsn := hB_nn s
      nlinarith
    have hCs := hCR_coeff s
    rw [if_pos (le_of_lt hrs), if_neg (by omega : ¬ m ≤ s), hBs, zero_add, add_zero] at hCs
    have hCs_lt : C_R.coeff s < 1 := by
      have := hB_le_one (s - r)
      nlinarith
    have hCs0 : C_R.coeff s = 0 := by
      rcases hC_bin s with h | h
      · exact h
      · linarith
    rw [hC_coeff, if_pos hCs0]
  have hsupp : ∀ n : ℤ, cAt C (n - r) ≤ cAt C n + cAt C (n - m) := by
    intro n
    by_cases hnr : n - r < 0
    · rw [cAt_of_neg C hnr]
      exact add_nonneg (cAt_nonneg hCbin _) (cAt_nonneg hCbin _)
    · let t := (n - r).toNat
      have ht_eq : n - r = (t : ℤ) := by omega
      have hn_eq : n = ((t + r : ℕ) : ℤ) := by omega
      rw [ht_eq, cAt_nat]
      rcases hCbin t with h0 | h1
      · rw [h0]; exact add_nonneg (cAt_nonneg hCbin _) (cAt_nonneg hCbin _)
      · rw [h1]
        have hCRt : C_R.coeff t = 1 := by
          rw [hC_coeff] at h1
          dsimp [C_R, A] at h1 ⊢
          rcases hC_bin t with h | h
          · rw [h] at h1; simp at h1
          · exact h
        have ht_exp := hCR_coeff t
        rw [hCRt] at ht_exp
        have hmid_lt : (if r ≤ t then a * B.coeff (t - r) else 0) < 1 := by
          split_ifs
          · have := hB_le_one (t - r); nlinarith
          · norm_num
        have hpos_sum : 0 < B.coeff t + (if m ≤ t then B.coeff (t - m) else 0) := by linarith
        by_cases hBt : 0 < B.coeff t
        · have hCRn_pos : 0 < C_R.coeff (t + r) := by
            rw [hCR_coeff (t + r), if_pos (by omega : r ≤ t + r)]
            have hsub : t + r - r = t := by omega
            rw [hsub]
            have h1' := hB_nn (t + r)
            have h2' : 0 ≤ (if m ≤ t + r then B.coeff (t + r - m) else 0) := by
              split_ifs; exact hB_nn _; exact le_refl _
            nlinarith
          have hCn : C.coeff (t + r) = 1 := by rw [hC_coeff, if_neg hCRn_pos.ne']
          have hnn := cAt_nonneg hCbin (n - m)
          have hc1 : cAt C n = 1 := by rw [hn_eq, cAt_nat, hCn]
          linarith
        · have hmt : m ≤ t := by
            by_contra hlt
            rw [if_neg hlt, add_zero] at hpos_sum
            linarith
          have hBtm : 0 < B.coeff (t - m) := by
            rw [if_pos hmt] at hpos_sum
            have := hB_nn t
            linarith
          have hCRnm_pos : 0 < C_R.coeff (t - m + r) := by
            rw [hCR_coeff (t - m + r), if_pos (by omega : r ≤ t - m + r)]
            have hsub : t - m + r - r = t - m := by omega
            rw [hsub]
            have h1' := hB_nn (t - m + r)
            have h2' : 0 ≤ (if m ≤ t - m + r then B.coeff (t - m + r - m) else 0) := by
              split_ifs; exact hB_nn _; exact le_refl _
            nlinarith
          have hCnm : C.coeff (t - m + r) = 1 := by rw [hC_coeff, if_neg hCRnm_pos.ne']
          have hnm_eq : n - m = ((t - m + r : ℕ) : ℤ) := by omega
          rw [hnm_eq, cAt_nat, hCnm]
          linarith [cAt_nonneg hCbin n]
  -- Algebraic integrality of t_val = -a and minimal polynomial M
  have ht_int : IsIntegral ℤ (-a) := isIntegral_neg_of_trinomial hr hs hCmon hC0 hCmap
  let M : ℤ[X] := minpoly ℤ (-a)
  have hM_mon : M.Monic := minpoly.monic ht_int
  have hM_ev : Polynomial.aeval (-a) M = 0 := minpoly.aeval ℤ (-a)
  let d := M.natDegree
  have hd_pos : 0 < d := minpoly.natDegree_pos ht_int
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    have hM_eq : M = X + Polynomial.C (M.coeff 0) := by
      ext k
      rcases k with _ | _ | k
      · simp
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero]
        change M.coeff 1 = X.coeff 1
        have hdeg1 : M.natDegree = 1 := hd1
        have : M.coeff 1 = M.leadingCoeff := by rw [Polynomial.leadingCoeff, hdeg1]
        rw [Polynomial.coeff_X_one, this, hM_mon.leadingCoeff]
      · simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C_succ, add_zero]
        rw [if_neg (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    rw [hM_eq] at hM_ev
    rw [Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C] at hM_ev
    simp only [eq_intCast] at hM_ev
    have h1 : (M.coeff 0 : ℝ) = a := by linarith
    have hlt0 : (0 : ℤ) < M.coeff 0 := by exact_mod_cast (h1.symm ▸ ha0)
    have hlt1 : M.coeff 0 < (1 : ℤ) := by exact_mod_cast (h1.symm ▸ ha1)
    omega
  -- Work in R = AdjoinRoot M
  let R := AdjoinRoot M
  let τ : R := AdjoinRoot.root M
  have hM_ev2 : Polynomial.eval₂ (Int.castRingHom ℝ) (-a) M = 0 := by
    simpa [Polynomial.aeval_def] using hM_ev
  let φ : R →+* ℝ := AdjoinRoot.lift (Int.castRingHom ℝ) (-a) hM_ev2
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    have hp_ev : Polynomial.aeval (-a) p = 0 := by
      rw [Polynomial.aeval_def]
      have hmk : φ (AdjoinRoot.mk M p) = Polynomial.eval₂ (Int.castRingHom ℝ) (-a) p :=
        AdjoinRoot.lift_mk (h := hM_ev2) (g := p)
      rw [hmk] at hx
      exact hx
    have hdvd : M ∣ p := minpoly.isIntegrallyClosed_dvd ht_int hp_ev
    exact AdjoinRoot.mk_eq_zero.mpr hdvd
  have hφ_τ : φ τ = -a := AdjoinRoot.lift_root hM_ev2
  have h01_R : (0 : ℝ) ≠ 1 := zero_ne_one
  have : Nontrivial R := ⟨⟨(0 : R), (1 : R), fun h => h01_R (by simpa using congrArg φ h)⟩⟩
  let A_alg : R[X] := 1 - Polynomial.C τ * X ^ r + X ^ m
  have hA_alg_map : A_alg.map φ = A := by
    dsimp [A_alg, A]
    simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_C, hφ_τ, sub_neg_eq_add]
  have hA_alg_mon : A_alg.Monic := by
    dsimp [A_alg]
    rw [add_comm _ (X ^ m)]
    apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow m)
    calc (1 - Polynomial.C τ * X ^ r).degree
        ≤ max (1 : R[X]).degree (Polynomial.C τ * X ^ r).degree := Polynomial.degree_sub_le _ _
      _ < (X ^ m : R[X]).degree := by
          rw [Polynomial.degree_X_pow]
          apply max_lt
          · exact lt_of_le_of_lt Polynomial.degree_one_le (by exact_mod_cast hm)
          · calc (Polynomial.C τ * X ^ r).degree
                ≤ (Polynomial.C τ).degree + (X ^ r : R[X]).degree := Polynomial.degree_mul_le _ _
              _ ≤ 0 + (r : WithBot ℕ) := by
                  gcongr
                  · exact Polynomial.degree_C_le
                  · rw [Polynomial.degree_X_pow]
              _ < (m : WithBot ℕ) := by rw [zero_add]; exact_mod_cast (by omega : r < m)
  let C_alg : R[X] := C.map (Int.castRingHom R)
  let B_alg : R[X] := C_alg /ₘ A_alg
  let Rem : R[X] := C_alg %ₘ A_alg
  have hdiv : Rem + A_alg * B_alg = C_alg := Polynomial.modByMonic_add_div C_alg A_alg
  have hRem_deg : Rem.degree < A_alg.degree := Polynomial.degree_modByMonic_lt C_alg hA_alg_mon
  have hC_alg_map : C_alg.map φ = C_R := by
    dsimp [C_alg]
    rw [Polynomial.map_map, ← hCmap]
    congr 1
    ext; simp
  have hA_mon : A.Monic := by
    rw [← hA_alg_map]; exact hA_alg_mon.map φ
  have hRem_zero : Rem = 0 := by
    have hmap_div := congrArg (Polynomial.map φ) hdiv
    rw [Polynomial.map_add, Polynomial.map_mul, hA_alg_map, hC_alg_map] at hmap_div
    have hRem_map : Rem.map φ = 0 := by
      have hdeg_lt : (Rem.map φ).degree < A.degree := by
        calc (Rem.map φ).degree ≤ Rem.degree := Polynomial.degree_map_le
          _ < A_alg.degree := hRem_deg
          _ = A.degree := by
              rw [Polynomial.degree_eq_natDegree hA_alg_mon.ne_zero,
                  Polynomial.degree_eq_natDegree hA_mon.ne_zero,
                  ← hA_alg_map, hA_alg_mon.natDegree_map]
      have hdvd_rem : A ∣ Rem.map φ := by
        refine ⟨B - B_alg.map φ, ?_⟩
        dsimp [C_R] at hmap_div
        linear_combination hmap_div
      by_contra hne
      have hle : A.degree ≤ (Rem.map φ).degree := Polynomial.degree_le_of_dvd hdvd_rem hne
      exact not_lt_of_ge hle hdeg_lt
    ext k
    apply hφ_inj
    have := congrArg (fun p : ℝ[X] => p.coeff k) hRem_map
    simpa [Polynomial.coeff_map] using this
  have hAB_alg : A_alg * B_alg = C_alg := by
    rw [hRem_zero, zero_add] at hdiv
    exact hdiv
  have hB_alg_map : B_alg.map φ = B := by
    have h1 := congrArg (Polynomial.map φ) hAB_alg
    rw [Polynomial.map_mul, hA_alg_map, hC_alg_map] at h1
    dsimp [C_R] at h1
    exact mul_left_cancel₀ hA_mon.ne_zero h1
  -- PowerBasis and top-coordinate projection L₀ : R →ₗ[ℤ] ℤ
  let pb := AdjoinRoot.powerBasis' hM_mon
  have hpb_dim : pb.dim = d := AdjoinRoot.powerBasis'_dim hM_mon
  have hpb_gen : pb.gen = τ := AdjoinRoot.powerBasis'_gen hM_mon
  let L₀ : R →ₗ[ℤ] ℤ := pb.basis.coord ⟨d - 1, by omega⟩
  have hL0_pow : ∀ k < d, L₀ (τ ^ k) = if k = d - 1 then 1 else 0 := by
    intro k hk
    have hk' : k < pb.dim := by omega
    have hpow : τ ^ k = pb.basis ⟨k, hk'⟩ := by
      rw [pb.basis_eq_pow, hpb_gen]
    rw [hpow]
    dsimp [L₀]
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases heq : k = d - 1
    · rw [if_pos heq, if_pos (by ext; exact heq)]
    · rw [if_neg heq, if_neg (fun h => heq (congrArg Fin.val h))]
  let Lfun : R[X] → ℤ[X] := fun P => ∑ n ∈ P.support, Polynomial.C (L₀ (P.coeff n)) * X ^ n
  have hLfun_coeff : ∀ (P : R[X]) (n : ℕ), (Lfun P).coeff n = L₀ (P.coeff n) := by
    intro P n
    dsimp [Lfun]
    rw [Polynomial.finsetSum_coeff]
    by_cases hn : n ∈ P.support
    · rw [Finset.sum_eq_single n]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
      · intro k _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
      · intro habs; exact absurd hn habs
    · have h0 : P.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      rw [h0, map_zero]
      apply Finset.sum_eq_zero
      intro k hk
      have hne : k ≠ n := fun he => hn (he ▸ hk)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
  let L : R[X] →ₗ[ℤ] ℤ[X] :=
    { toFun := Lfun
      map_add' := fun P Q => by
        ext n
        rw [Polynomial.coeff_add, hLfun_coeff, hLfun_coeff, hLfun_coeff, Polynomial.coeff_add, map_add]
      map_smul' := fun c P => by
        ext n
        simp only [RingHom.id_apply, Polynomial.coeff_smul, hLfun_coeff, map_smul] }
  have hL_coeff : ∀ (P : R[X]) (n : ℕ), (L P).coeff n = L₀ (P.coeff n) := hLfun_coeff
  have hL_smul_poly : ∀ (p : ℤ[X]) (q : R[X]), L (p.map (Int.castRingHom R) * q) = p * L q := by
    intro p q
    ext n
    rw [hL_coeff, Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [Polynomial.coeff_map, Int.coe_castRingHom, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, Int.cast_id, hL_coeff]
  have hL_C_mul : ∀ (p : ℤ[X]) (c : R), L (p.map (Int.castRingHom R) * Polynomial.C c) = p * Polynomial.C (L₀ c) := by
    intro p c
    rw [hL_smul_poly]
    congr 1
    ext n
    rw [hL_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
    split_ifs <;> simp
  -- Core projection identity in ℤ[X]
  have hproj : ∀ f : ℤ[X], f.natDegree ≤ d →
      homog d r m f * L B_alg - X ^ (r * d) * L (Polynomial.C (Polynomial.aeval τ f) * B_alg) =
      Polynomial.C (f.coeff d) * X ^ (r * (d - 1)) * C := by
    intro f hfd
    let U_R : R[X] := 1 + X ^ m
    have hgeom : ∀ j ≤ d,
        U_R ^ j * X ^ (r * (d - j)) - Polynomial.C (τ ^ j) * X ^ (r * d) =
        A_alg * ∑ k ∈ range j, U_R ^ (j - 1 - k) * X ^ (r * (d - j + k)) * Polynomial.C (τ ^ k) := by
      intro j hj
      have h1 : U_R ^ j - (Polynomial.C τ * X ^ r) ^ j =
          (U_R - Polynomial.C τ * X ^ r) * ∑ k ∈ range j, U_R ^ (j - 1 - k) * (Polynomial.C τ * X ^ r) ^ k := by
        have := Commute.geom_sum₂_mul (Commute.all U_R (Polynomial.C τ * X ^ r)) j
        rw [mul_comm (U_R - Polynomial.C τ * X ^ r), ← this]
        congr 1
        refine Finset.sum_bij (fun k _ => j - 1 - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_range] at hk₁ hk₂; omega
        · intro i hi; rw [Finset.mem_range] at hi
          exact ⟨j - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk
          rw [Finset.mem_range] at hk
          have : j - 1 - (j - 1 - k) = k := by omega
          rw [this]
      have hA_eq : A_alg = U_R - Polynomial.C τ * X ^ r := by dsimp [A_alg, U_R]; ring
      have hmul := congrArg (fun p : R[X] => p * X ^ (r * (d - j))) h1
      rw [sub_mul, ← hA_eq, mul_assoc, Finset.sum_mul] at hmul
      have hL_eq : (Polynomial.C τ * X ^ r) ^ j * X ^ (r * (d - j)) = Polynomial.C (τ ^ j) * X ^ (r * d) := by
        rw [mul_pow, ← map_pow, ← pow_mul, mul_assoc, ← pow_add, ← mul_add, Nat.add_sub_of_le hj]
      rw [hL_eq] at hmul
      rw [hmul]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [Finset.mem_range] at hk
      rw [mul_pow, ← map_pow, ← pow_mul]
      have hexp : r * k + r * (d - j) = r * (d - j + k) := by ring
      calc U_R ^ (j - 1 - k) * (Polynomial.C (τ ^ k) * X ^ (r * k)) * X ^ (r * (d - j))
          = U_R ^ (j - 1 - k) * (X ^ (r * k) * X ^ (r * (d - j))) * Polynomial.C (τ ^ k) := by ring
        _ = U_R ^ (j - 1 - k) * X ^ (r * (d - j + k)) * Polynomial.C (τ ^ k) := by rw [← pow_add, hexp]
    have hpoly_id :
        (homog d r m f).map (Int.castRingHom R) - Polynomial.C (Polynomial.aeval τ f) * X ^ (r * d) =
        A_alg * ∑ j ∈ range (d + 1), Polynomial.C ((f.coeff j : ℤ) : R) *
          ∑ k ∈ range j, U_R ^ (j - 1 - k) * X ^ (r * (d - j + k)) * Polynomial.C (τ ^ k) := by
      have haev : Polynomial.aeval τ f = ∑ j ∈ range (d + 1), (f.coeff j : R) * τ ^ j := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (algebraMap ℤ R) (Nat.lt_succ_of_le hfd)]
        simp
      rw [haev, map_sum, Finset.sum_mul, Finset.mul_sum]
      dsimp [homog]
      rw [Polynomial.map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [Finset.mem_range] at hj
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_add,
                 Polynomial.map_one, Polynomial.map_X, Int.coe_castRingHom]
      rw [map_mul, mul_assoc (Polynomial.C ((f.coeff j : ℤ) : R)), mul_assoc (Polynomial.C ((f.coeff j : ℤ) : R)), ← mul_sub]
      rw [show (1 + X ^ m : R[X]) = U_R from rfl]
      rw [hgeom j (by omega)]
      ring
    have hmulB := congrArg (fun p : R[X] => p * B_alg) hpoly_id
    rw [sub_mul] at hmulB
    have hRHS_eq :
        A_alg * (∑ j ∈ range (d + 1), Polynomial.C ((f.coeff j : ℤ) : R) *
          ∑ k ∈ range j, U_R ^ (j - 1 - k) * X ^ (r * (d - j + k)) * Polynomial.C (τ ^ k)) * B_alg =
        ∑ j ∈ range (d + 1), ∑ k ∈ range j,
          ((Polynomial.C (f.coeff j) * (1 + X ^ m) ^ (j - 1 - k) * X ^ (r * (d - j + k)) * C).map (Int.castRingHom R)) *
          Polynomial.C (τ ^ k) := by
      rw [show A_alg * (∑ j ∈ range (d + 1), Polynomial.C ((f.coeff j : ℤ) : R) *
            ∑ k ∈ range j, U_R ^ (j - 1 - k) * X ^ (r * (d - j + k)) * Polynomial.C (τ ^ k)) * B_alg =
          (A_alg * B_alg) * ∑ j ∈ range (d + 1), Polynomial.C ((f.coeff j : ℤ) : R) *
            ∑ k ∈ range j, U_R ^ (j - 1 - k) * X ^ (r * (d - j + k)) * Polynomial.C (τ ^ k) by ring]
      rw [hAB_alg, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_add,
                 Polynomial.map_one, Polynomial.map_X, Int.coe_castRingHom]
      dsimp [C_alg, U_R]
      ring
    rw [hRHS_eq] at hmulB
    have hLapp := congrArg L hmulB
    rw [map_sub, hL_smul_poly, map_sum] at hLapp
    have hL2 : L (Polynomial.C (Polynomial.aeval τ f) * X ^ (r * d) * B_alg) =
        X ^ (r * d) * L (Polynomial.C (Polynomial.aeval τ f) * B_alg) := by
      rw [show Polynomial.C (Polynomial.aeval τ f) * X ^ (r * d) * B_alg =
          (X ^ (r * d) : ℤ[X]).map (Int.castRingHom R) * (Polynomial.C (Polynomial.aeval τ f) * B_alg) by
          simp; ring]
      exact hL_smul_poly (X ^ (r * d)) _
    rw [hL2] at hLapp
    rw [hLapp]
    rw [Finset.sum_eq_single d]
    · rw [map_sum, Finset.sum_eq_single (d - 1)]
      · rw [hL_C_mul, hL0_pow (d - 1) (by omega), if_pos rfl, map_one, mul_one]
        have h1 : d - 1 - (d - 1) = 0 := by omega
        have h2 : d - d + (d - 1) = d - 1 := by omega
        rw [h1, h2, pow_zero, mul_one]
      · intro k hk hne
        rw [Finset.mem_range] at hk
        rw [hL_C_mul, hL0_pow k hk, if_neg hne, map_zero, mul_zero]
      · intro habs
        exact absurd (Finset.mem_range.mpr (by omega)) habs
    · intro j hj hne
      rw [Finset.mem_range] at hj
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      rw [hL_C_mul, hL0_pow k (by omega), if_neg (by omega), map_zero, mul_zero]
    · intro habs
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) habs
  -- Choice 1: f = M gives N * L B_alg = X^(r*(d-1)) * C
  let N : ℤ[X] := homog d r m M
  have hN0 : N.coeff 0 = 1 := homog_coeff_zero hr hm hM_mon.leadingCoeff
  have hNLB : N * L B_alg = X ^ (r * (d - 1)) * C := by
    have h1 := hproj M (le_refl d)
    have hMaev : Polynomial.aeval τ M = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [hMaev, map_zero, zero_mul, map_zero, mul_zero, sub_zero,
        show M.coeff d = 1 from hM_mon.leadingCoeff, map_one, one_mul] at h1
    exact h1
  -- Extract H such that L B_alg = X^(r*(d-1)) * H
  have hLB_low : ∀ n < r * (d - 1), (L B_alg).coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have h1 := congrArg (fun p : ℤ[X] => p.coeff n) hNLB
      rw [Polynomial.coeff_X_pow_mul', if_neg (by omega), Polynomial.coeff_mul] at h1
      rw [Finset.sum_eq_single (0, n)] at h1
      · rw [hN0, one_mul] at h1; exact h1
      · intro p hp hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hp2 : p.2 < n := by
          by_contra hge
          apply hne; ext <;> omega
        rw [ih p.2 hp2 (by omega), mul_zero]
      · intro habs
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n)) habs
  let H : ℤ[X] := ∑ k ∈ range ((L B_alg).natDegree + 1), Polynomial.C ((L B_alg).coeff (k + r * (d - 1))) * X ^ k
  have hH_coeff : ∀ k, H.coeff k = (L B_alg).coeff (k + r * (d - 1)) := by
    intro k
    dsimp [H]
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k ≤ (L B_alg).natDegree
    · rw [Finset.sum_eq_single k]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
      · intro j _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
      · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
    · symm
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  have hLB_eq : L B_alg = X ^ (r * (d - 1)) * H := by
    ext n
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hn : r * (d - 1) ≤ n
    · rw [if_pos hn, hH_coeff, Nat.sub_add_cancel hn]
    · rw [if_neg hn, hLB_low n (by omega)]
  have hNH : N * H = C := by
    have h1 : X ^ (r * (d - 1)) * (N * H) = X ^ (r * (d - 1)) * C := by
      calc X ^ (r * (d - 1)) * (N * H) = N * (X ^ (r * (d - 1)) * H) := by ring
        _ = N * L B_alg := by rw [← hLB_eq]
        _ = X ^ (r * (d - 1)) * C := hNLB
    exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) h1
  have hH0 : H.coeff 0 = 1 := by
    have := congrArg (fun p : ℤ[X] => p.coeff 0) hNH
    rw [Polynomial.mul_coeff_zero, hN0, one_mul, hC0] at this
    exact this
  -- Choice 2: f = X^(d-1-h) for 0 ≤ h < d gives 0 < B.coeff (h * r), hence hones1 and hones2
  have hB_pos : ∀ h < d, 0 < B.coeff (h * r) := by
    intro h hhd
    let f : ℤ[X] := X ^ (d - 1 - h)
    have hfd : f.natDegree ≤ d := le_trans (Polynomial.natDegree_X_pow_le _) (by omega)
    have hf_d : f.coeff d = 0 := by
      dsimp [f]; rw [Polynomial.coeff_X_pow, if_neg (by omega)]
    have hhom_f : homog d r m f = (1 + X ^ m) ^ (d - 1 - h) * X ^ (r * (h + 1)) := by
      dsimp [homog, f]
      rw [Finset.sum_eq_single (d - 1 - h)]
      · rw [Polynomial.coeff_X_pow, if_pos rfl, map_one, one_mul, show d - (d - 1 - h) = h + 1 by omega]
      · intro j _ hne
        rw [Polynomial.coeff_X_pow, if_neg hne, map_zero, zero_mul, zero_mul]
      · intro habs
        exact absurd (Finset.mem_range.mpr (by omega)) habs
    have h1 := hproj f hfd
    rw [hf_d, map_zero, zero_mul, zero_mul, hhom_f, hLB_eq] at h1
    have h2 : X ^ (r * d) * L (Polynomial.C (Polynomial.aeval τ f) * B_alg) =
        X ^ (r * d) * (X ^ (h * r) * (1 + X ^ m) ^ (d - 1 - h) * H) := by
      have hexp : r * (h + 1) + r * (d - 1) = r * d + h * r := by
        have : (h + 1) + (d - 1) = d + h := by omega
        calc r * (h + 1) + r * (d - 1) = r * ((h + 1) + (d - 1)) := by ring
          _ = r * (d + h) := by rw [this]
          _ = r * d + h * r := by ring
      have hlhs : (1 + X ^ m) ^ (d - 1 - h) * X ^ (r * (h + 1)) * (X ^ (r * (d - 1)) * H) =
          X ^ (r * d) * (X ^ (h * r) * (1 + X ^ m) ^ (d - 1 - h) * H) := by
        calc (1 + X ^ m) ^ (d - 1 - h) * X ^ (r * (h + 1)) * (X ^ (r * (d - 1)) * H)
            = (1 + X ^ m) ^ (d - 1 - h) * (X ^ (r * (h + 1)) * X ^ (r * (d - 1))) * H := by ring
          _ = (1 + X ^ m) ^ (d - 1 - h) * X ^ (r * d + h * r) * H := by rw [← pow_add, hexp]
          _ = X ^ (r * d) * (X ^ (h * r) * (1 + X ^ m) ^ (d - 1 - h) * H) := by rw [pow_add]; ring
      rw [hlhs] at h1
      exact (sub_eq_zero.mp h1).symm
    have h3 := mul_left_cancel₀ (pow_ne_zero (r * d) Polynomial.X_ne_zero) h2
    have hcoeff := congrArg (fun p : ℤ[X] => p.coeff (h * r)) h3
    rw [hL_coeff, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_X_pow_mul', if_pos (le_refl _),
        Nat.sub_self, Polynomial.mul_coeff_zero, hH0, mul_one] at hcoeff
    have hU0 : ((1 + X ^ m : ℤ[X]) ^ (d - 1 - h)).coeff 0 = 1 := by
      simp [Polynomial.coeff_zero_eq_eval_zero, hm.ne']
    rw [hU0] at hcoeff
    have hBalg_ne : B_alg.coeff (h * r) ≠ 0 := by
      intro hz
      rw [hz, mul_zero, map_zero] at hcoeff
      exact zero_ne_one hcoeff
    have hB_ne : B.coeff (h * r) ≠ 0 := by
      rw [← hB_alg_map, Polynomial.coeff_map]
      intro hz
      exact hBalg_ne (hφ_inj (by rw [hz, map_zero]))
    exact lt_of_le_of_ne (hB_nn (h * r)) hB_ne.symm
  have hones1 : ∀ h ≤ d, C.coeff (h * r) = 1 := by
    intro h hhd
    by_cases hlt : h < d
    · have hpos := hB_pos h hlt
      have hCR_pos : 0 < C_R.coeff (h * r) := by
        rw [hCR_coeff (h * r)]
        have h1 : 0 ≤ (if r ≤ h * r then a * B.coeff (h * r - r) else 0) := by
          split_ifs; exact mul_nonneg ha0.le (hB_nn _); exact le_refl _
        have h2 : 0 ≤ (if m ≤ h * r then B.coeff (h * r - m) else 0) := by
          split_ifs; exact hB_nn _; exact le_refl _
        linarith
      rw [hC_coeff, if_neg hCR_pos.ne']
    · have hheq : h = d := by omega
      subst hheq
      have hpos := hB_pos (d - 1) (by omega)
      have hCR_pos : 0 < C_R.coeff (d * r) := by
        rw [hCR_coeff (d * r), if_pos (by nlinarith : r ≤ d * r)]
        have hsub : d * r - r = (d - 1) * r := by
          cases d with
          | zero => omega
          | succ d' => simp [Nat.succ_mul]
        rw [hsub]
        have h1 := hB_nn (d * r)
        have h2 : 0 ≤ (if m ≤ d * r then B.coeff (d * r - m) else 0) := by
          split_ifs; exact hB_nn _; exact le_refl _
        nlinarith
      rw [hC_coeff, if_neg hCR_pos.ne']
  have hones2 : ∀ h < d, C.coeff (m + h * r) = 1 := by
    intro h hhd
    have hpos := hB_pos h hhd
    have hCR_pos : 0 < C_R.coeff (m + h * r) := by
      rw [hCR_coeff (m + h * r), if_pos (by omega : m ≤ m + h * r)]
      have hsub : m + h * r - m = h * r := by omega
      rw [hsub]
      have h1 := hB_nn (m + h * r)
      have h2 : 0 ≤ (if r ≤ m + h * r then a * B.coeff (m + h * r - r) else 0) := by
        split_ifs; exact mul_nonneg ha0.le (hB_nn _); exact le_refl _
      linarith
    rw [hC_coeff, if_neg hCR_pos.ne']
  -- Filaseta reversal J = N.reverse * H
  let J : ℤ[X] := N.reverse * H
  obtain ⟨hJbin, _⟩ := filaseta_binary hNH.symm hCbin hC0 hN0
  have hNrev_eq : N.reverse = homog d s m M := homog_reverse hr hs hM_mon.leadingCoeff
  -- Construct G = M.reverse and F = G⁻¹ in PowerSeries ℤ
  let G : ℤ[X] := M.reverse
  have hG0 : G.coeff 0 = 1 := by
    dsimp [G]; rw [Polynomial.coeff_reverse, Polynomial.revAt_zero, ← Polynomial.leadingCoeff, hM_mon.leadingCoeff]
  have hG_unit : IsUnit ((G : ℤ[X]) : PowerSeries ℤ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        Polynomial.coeff_coe, hG0]
    exact isUnit_one
  let F : PowerSeries ℤ := (hG_unit.unit⁻¹ : (PowerSeries ℤ)ˣ)
  have hFG : F * (G : PowerSeries ℤ) = 1 := hG_unit.unit.inv_mul
  have hGF : (G : PowerSeries ℤ) * F = 1 := hG_unit.unit.mul_inv
  have hF0 : PowerSeries.coeff 0 F = 1 := by
    have h := congrArg (PowerSeries.coeff 0) hFG
    rw [PowerSeries.coeff_mul, Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton,
        Polynomial.coeff_coe, hG0, mul_one, PowerSeries.coeff_one, if_pos rfl] at h
    exact h
  -- Compute G.coeff 1 = 1 - J.coeff r and F.coeff 1 = -(1 - J.coeff r)
  have hG1 : G.coeff 1 = 1 - J.coeff r := by
    have hG1_M : G.coeff 1 = M.coeff (d - 1) := by
      dsimp [G]; rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by omega)]
    obtain ⟨hNlt, hNr⟩ := coeff_homog_le_r hr (by omega : r < m) hd2 hM_mon.leadingCoeff
    have hCr_eq : C.coeff r = H.coeff r + M.coeff (d - 1) := by
      rw [← hNH, Polynomial.coeff_mul]
      have h0r : (0, r) ∈ Finset.HasAntidiagonal.antidiagonal r := Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add r)
      have hr0 : (r, 0) ∈ Finset.HasAntidiagonal.antidiagonal r := Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero r)
      have hne : (0, r) ≠ (r, 0) := by intro h; exact hr.ne' (congrArg Prod.fst h).symm
      rw [← Finset.add_sum_erase _ _ h0r, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, hr0⟩)]
      have hrest : ∑ p ∈ ((Finset.HasAntidiagonal.antidiagonal r).erase (0, r)).erase (r, 0),
          N.coeff p.1 * H.coeff p.2 = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hp
        obtain ⟨h3, h4⟩ := Finset.mem_erase.mp h2
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at h4
        have hp1 : 0 < p.1 := by by_contra hz; apply h3; ext; omega; omega
        have hp1r : p.1 < r := by by_contra hge; apply h1; ext; omega; omega
        rw [hNlt p.1 hp1 hp1r, zero_mul]
      rw [hrest, add_zero, hN0, one_mul, hNr, hH0, mul_one]
    have hJr_eq : J.coeff r = H.coeff r := by
      dsimp [J]
      rw [hNrev_eq, Polynomial.coeff_mul, Finset.sum_eq_single (0, r)]
      · rw [homog_coeff_zero hs hm hM_mon.leadingCoeff, one_mul]
      · intro p hp hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hp1 : 0 < p.1 := by by_contra hz; apply hne; ext; omega; omega
        rw [coeff_homog_s_le_r hr hrs p.1 hp1 (by omega), zero_mul]
      · intro habs
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add r)) habs
    have hCr1 : C.coeff r = 1 := by simpa using hones1 1 (by omega)
    omega
  have hF1 : PowerSeries.coeff 1 F = -(1 - J.coeff r) := by
    have h := congrArg (PowerSeries.coeff 1) hFG
    rw [PowerSeries.coeff_one, if_neg one_ne_zero, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i F * PowerSeries.coeff j (G : PowerSeries ℤ)),
        Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.sub_zero, Nat.sub_self, hF0, one_mul, Polynomial.coeff_coe, hG0, mul_one, hG1] at h
    linarith
  -- PowerSeries relation C * F(p_r) = J * F(p_s)
  have hpr := hasSubst_X_pow_mul_uInv hr hm
  have hps := hasSubst_X_pow_mul_uInv hs hm
  have hrel : (C : PowerSeries ℤ) * PowerSeries.substAlgHom (R := ℤ) hpr F =
      (J : PowerSeries ℤ) * PowerSeries.substAlgHom (R := ℤ) hps F := by
    have hC_ps : (C : PowerSeries ℤ) =
        uPS m ^ d * (H : PowerSeries ℤ) * PowerSeries.substAlgHom (R := ℤ) hpr (G : PowerSeries ℤ) := by
      rw [← hNH]
      push_cast
      rw [homog_toPowerSeries hr hm rfl]
      ring
    have hJ_ps : (J : PowerSeries ℤ) =
        uPS m ^ d * (H : PowerSeries ℤ) * PowerSeries.substAlgHom (R := ℤ) hps (G : PowerSeries ℤ) := by
      dsimp [J]
      rw [hNrev_eq]
      push_cast
      rw [homog_toPowerSeries hs hm rfl]
      ring
    have hGF_r : PowerSeries.substAlgHom (R := ℤ) hpr (G : PowerSeries ℤ) * PowerSeries.substAlgHom (R := ℤ) hpr F = 1 := by
      rw [← map_mul, hGF, map_one]
    have hGF_s : PowerSeries.substAlgHom (R := ℤ) hps (G : PowerSeries ℤ) * PowerSeries.substAlgHom (R := ℤ) hps F = 1 := by
      rw [← map_mul, hGF, map_one]
    rw [hC_ps, hJ_ps, mul_assoc, hGF_r, mul_one, mul_assoc, hGF_s, mul_one]
  -- Apply rigidity lemma!
  have hF_vanish : ∀ i, 2 ≤ i → i < d → PowerSeries.coeff i F = 0 :=
    rigidity_lemma hr hrs hd2 hCbin hJbin hC0 hones1 hones2 hcs hsupp hF0 hF1 hrel
  -- Deduce all intermediate coefficients of G (hence M) equal ε = 1 - J.coeff r ∈ {0, 1}
  let ε : ℤ := 1 - J.coeff r
  have hε_bin : ε = 0 ∨ ε = 1 := by
    dsimp [ε]
    rcases hJbin r with h0 | h1
    · right; rw [h0]; norm_num
    · left; rw [h1]; norm_num
  have hG_mid : ∀ h, 1 ≤ h → h < d → G.coeff h = ε := by
    intro h hh1 hhd
    induction h with
    | zero => omega
    | succ h' ih =>
      by_cases hh'0 : h' = 0
      · subst hh'0; exact hG1
      · have hih := ih (by omega) (by omega)
        have hmul := congrArg (PowerSeries.coeff (h' + 1)) hFG
        rw [PowerSeries.coeff_one, if_neg (by omega), PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i F * PowerSeries.coeff j (G : PowerSeries ℤ))] at hmul
        have h0in : 0 ∈ range (h' + 2) := Finset.mem_range.mpr (by omega)
        have h1in : 1 ∈ (range (h' + 2)).erase 0 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
        rw [← Finset.add_sum_erase _ _ h0in, ← Finset.add_sum_erase _ _ h1in] at hmul
        have hrest : ∑ i ∈ ((range (h' + 2)).erase 0).erase 1,
            PowerSeries.coeff i F * PowerSeries.coeff (h' + 1 - i) (G : PowerSeries ℤ) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          obtain ⟨hi1, hi'⟩ := Finset.mem_erase.mp hi
          obtain ⟨hi0, hir⟩ := Finset.mem_erase.mp hi'
          rw [Finset.mem_range] at hir
          rw [hF_vanish i (by omega) (by omega), zero_mul]
        rw [hrest, add_zero, Nat.sub_zero, hF0, one_mul, hF1, Polynomial.coeff_coe, Polynomial.coeff_coe,
            show h' + 1 - 1 = h' by omega, hih] at hmul
        dsimp [ε] at hmul ⊢
        rcases hε_bin with he0 | he1
        · dsimp [ε] at he0; rw [he0] at hmul ⊢; linarith
        · dsimp [ε] at he1; rw [he1] at hmul ⊢; linarith
  have hM_mid : ∀ j, 1 ≤ j → j < d → M.coeff j = ε := by
    intro j hj1 hjd
    have h1 := hG_mid (d - j) (by omega) (by omega)
    dsimp [G] at h1
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by omega), show d - (d - j) = j by omega] at h1
    exact h1
  -- Evaluate M at -a to get 0 < |M.coeff 0| < 1, contradicting M.coeff 0 : ℤ
  have hM_sum : (M.coeff 0 : ℝ) + (ε : ℝ) * (∑ j ∈ Finset.Ico 1 d, (-a) ^ j) + (-a) ^ d = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at hM_ev
    have h0in : 0 ∈ range (d + 1) := Finset.mem_range.mpr (by omega)
    have hdin : d ∈ (range (d + 1)).erase 0 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (Nat.lt_succ_self d)⟩
    rw [← Finset.add_sum_erase _ _ h0in, ← Finset.add_sum_erase _ _ hdin] at hM_ev
    have hset : ((range (d + 1)).erase 0).erase d = Finset.Ico 1 d := by
      ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hset] at hM_ev
    have hmid : ∑ j ∈ Finset.Ico 1 d, (algebraMap ℤ ℝ) (M.coeff j) * (-a) ^ j =
        (ε : ℝ) * ∑ j ∈ Finset.Ico 1 d, (-a) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      obtain ⟨hj1, hjd⟩ := Finset.mem_Ico.mp hj
      rw [eq_intCast, hM_mid j hj1 hjd]
    rw [hmid, pow_zero, mul_one, eq_intCast, eq_intCast,
        show M.coeff d = 1 from hM_mon.leadingCoeff, Int.cast_one, one_mul] at hM_ev
    linarith
  let q : ℤ := M.coeff 0
  have hq_abs : 0 < |(q : ℝ)| ∧ |(q : ℝ)| < 1 := by
    rcases hε_bin with he0 | he1
    · rw [he0, Int.cast_zero, zero_mul, add_zero] at hM_sum
      have hq_eq : (q : ℝ) = -((-a) ^ d) := by dsimp [q]; linarith
      rw [hq_eq, abs_neg, abs_pow, abs_neg, abs_of_pos ha0]
      exact ⟨pow_pos ha0 d, pow_lt_one₀ ha0.le ha1 (by omega)⟩
    · rw [he1, Int.cast_one, one_mul] at hM_sum
      have hsum_eq : (∑ j ∈ Finset.Ico 1 d, (-a) ^ j) + (-a) ^ d =
          (-a) * ∑ j ∈ range d, (-a) ^ j := by
        rw [Finset.mul_sum]
        have h1 : (∑ j ∈ Finset.Ico 1 d, (-a) ^ j) + (-a) ^ d = ∑ j ∈ Finset.Ico 1 (d + 1), (-a) ^ j := by
          rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ d)]
        rw [h1]
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Ico] at hj₁ hj₂; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          rw [Finset.mem_Ico] at hj
          have : j = (j - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
      have hgeom : (1 + a) * ∑ j ∈ range d, (-a) ^ j = 1 - (-a) ^ d := by
        have h := mul_geom_sum (-a) d
        linarith
      have hq_mul : (1 + a) * (q : ℝ) = a * (1 - (-a) ^ d) := by
        dsimp [q]
        have h1 : (q : ℝ) = -((-a) * ∑ j ∈ range d, (-a) ^ j) := by linarith
        calc (1 + a) * (q : ℝ) = a * ((1 + a) * ∑ j ∈ range d, (-a) ^ j) := by rw [h1]; ring
          _ = a * (1 - (-a) ^ d) := by rw [hgeom]
      have hapow_lt : a ^ d < 1 := pow_lt_one₀ ha0.le ha1 (by omega)
      have habs_pow : |(-a) ^ d| = a ^ d := by rw [abs_pow, abs_neg, abs_of_pos ha0]
      have hlow : -a ^ d ≤ (-a) ^ d := by
        have := neg_abs_le ((-a) ^ d); linarith
      have hhi : (-a) ^ d ≤ a ^ d := by
        have := le_abs_self ((-a) ^ d); linarith
      have hpos_num : 0 < a * (1 - (-a) ^ d) := mul_pos ha0 (by linarith)
      have hlt_den : a * (1 - (-a) ^ d) < 1 + a := by
        have h1 : a * (1 - (-a) ^ d) ≤ a * (1 + a ^ d) :=
          mul_le_mul_of_nonneg_left (by linarith) ha0.le
        have h2 : a * a ^ d < 1 := by
          have : a * a ^ d = a ^ (d + 1) := by rw [pow_succ']
          rw [this]
          exact pow_lt_one₀ ha0.le ha1 (by omega)
        linarith
      have h1a_pos : (0 : ℝ) < 1 + a := by linarith
      have hq_pos : 0 < (q : ℝ) :=
        pos_of_mul_pos_right (hq_mul.symm ▸ hpos_num) h1a_pos.le
      have hq_lt : (q : ℝ) < 1 :=
        lt_of_mul_lt_mul_left (by rw [hq_mul, mul_one]; exact hlt_den) h1a_pos.le
      rw [abs_of_pos hq_pos]
      exact ⟨hq_pos, hq_lt⟩
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, Int.cast_zero, abs_zero] at hq_abs; linarith
  have h1_le : (1 : ℝ) ≤ |(q : ℝ)| := by
    have : (1 : ℤ) ≤ |q| := Int.one_le_abs hq_ne
    exact_mod_cast this
  linarith

end OMA_Trinomial

theorem OMA.solution : OMA.R_arxiv_2209_09843_R2_H1_R2.H1 := by
  classical
  intro left right holes i hi hsub hholes huniq l u hl hu hli hiu hbounds havoid _ htri t ht0 ht1 weight hw hsum
  have hright_ne : right.Nonempty := (Finset.card_pos.mp (by omega : 0 < holes.card)).mono hsub
  let bmin := right.min' hright_ne
  have hbmin_mem : bmin ∈ right := Finset.min'_mem right hright_ne
  have hbmin_le : ∀ b ∈ right, bmin ≤ b := fun b hb => Finset.min'_le right b hb
  let r₀ := i - l
  let s₀ := u - i
  let m := u - l
  have hr₀ : 0 < r₀ := by omega
  have hs₀ : 0 < s₀ := by omega
  have hm_eq : m = r₀ + s₀ := by omega
  have hneq : r₀ ≠ s₀ := by
    have hbad := (havoid i hi l hl (ne_of_lt hli)).2
    omega
  let A₀ : Polynomial ℝ := 1 + Polynomial.C t * Polynomial.X ^ r₀ + Polynomial.X ^ (r₀ + s₀)
  let B₀ : Polynomial ℝ := ∑ b ∈ right, Polynomial.C (weight b) * Polynomial.X ^ (b - bmin)
  have hB₀_coeff : ∀ k, B₀.coeff k = if k + bmin ∈ right then weight (k + bmin) else 0 := by
    intro k
    dsimp [B₀]
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k + bmin ∈ right
    · rw [if_pos hk, Finset.sum_eq_single (k + bmin)]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos (by omega), mul_one]
      · intro b hb hne
        have hble := hbmin_le b hb
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
      · intro habs; exact absurd hk habs
    · rw [if_neg hk]
      apply Finset.sum_eq_zero
      intro b hb
      have hble := hbmin_le b hb
      have hne : k ≠ b - bmin := by
        intro he; apply hk; have hkb : k + bmin = b := by omega
        exact hkb ▸ hb
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]
  have hw_pos : ∀ b ∈ right, 0 < weight b := by
    intro b hb
    by_cases hbh : b ∈ holes
    · exact ((hw b hb).1 hbh).1
    · rw [(hw b hb).2 hbh]; norm_num
  have hB₀_nn : ∀ k, 0 ≤ B₀.coeff k := by
    intro k
    rw [hB₀_coeff]
    split_ifs with hk
    · exact (hw_pos _ hk).le
    · exact le_refl _
  have hA₀_coeff : ∀ k, A₀.coeff k = if k + l ∈ left then (if k + l = i then t else 1) else 0 := by
    intro k
    dsimp [A₀]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl, if_neg hr₀.ne, if_neg (by omega : 0 ≠ r₀ + s₀), mul_zero, add_zero, add_zero,
          zero_add, if_pos hl, if_neg hli.ne]
    · by_cases hkr : k = r₀
      · subst hkr
        rw [if_neg hk0, if_pos rfl, if_neg (by omega : r₀ ≠ r₀ + s₀), mul_one, zero_add, add_zero]
        have hkl : r₀ + l = i := by omega
        rw [hkl, if_pos hi, if_pos rfl]
      · by_cases hkm : k = r₀ + s₀
        · subst hkm
          rw [if_neg hk0, if_neg hkr, if_pos rfl, mul_zero, add_zero, zero_add]
          have hkl : r₀ + s₀ + l = u := by omega
          rw [hkl, if_pos hu, if_neg hiu.ne']
        · rw [if_neg hk0, if_neg hkr, if_neg hkm, mul_zero, add_zero, add_zero]
          rw [if_neg]
          intro hmem
          rcases htri (k + l) hmem with h1 | h2 | h3 <;> omega
  have hC₀_bin : ∀ n, (A₀ * B₀).coeff n = 0 ∨ (A₀ * B₀).coeff n = 1 := by
    intro n
    let F := (Finset.HasAntidiagonal.antidiagonal (n + l + bmin)).filter (fun z : ℕ × ℕ => z.1 ∈ left ∧ z.2 ∈ right)
    have hEq : (A₀ * B₀).coeff n = ∑ z ∈ F, (if z.1 = i then t else 1) * weight z.2 := by
      rw [Polynomial.coeff_mul]
      let G := (Finset.HasAntidiagonal.antidiagonal n).filter (fun p : ℕ × ℕ => p.1 + l ∈ left ∧ p.2 + bmin ∈ right)
      have hfilt : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, A₀.coeff p.1 * B₀.coeff p.2 =
          ∑ p ∈ G, (if p.1 + l = i then t else 1) * weight (p.2 + bmin) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro p _
        rw [hA₀_coeff p.1, hB₀_coeff p.2]
        by_cases h1 : p.1 + l ∈ left <;> by_cases h2 : p.2 + bmin ∈ right <;> simp [h1, h2]
      rw [hfilt]
      refine Finset.sum_bij (fun p _ => (p.1 + l, p.2 + bmin)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp1, hp2, hp3⟩ := Finset.mem_filter.mp hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp1
        exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), hp2, hp3⟩
      · intro p₁ _ p₂ _ heq
        simp only [Prod.mk.injEq] at heq
        ext <;> omega
      · intro z hz
        obtain ⟨hz1, hz2, hz3⟩ := Finset.mem_filter.mp hz
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz1
        have hzl := (hbounds z.1 hz2).1
        have hzb := hbmin_le z.2 hz3
        refine ⟨(z.1 - l, z.2 - bmin), ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega),
            by rwa [Nat.sub_add_cancel hzl], by rwa [Nat.sub_add_cancel hzb]⟩
        · ext <;> [exact Nat.sub_add_cancel hzl; exact Nat.sub_add_cancel hzb]
      · intro p _; rfl
    rw [hEq]
    by_cases hne : F.Nonempty
    · obtain ⟨⟨a, b⟩, hab⟩ := hne
      obtain ⟨hadd, ha, hb⟩ := Finset.mem_filter.mp hab
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hadd
      right
      have hF_eq : F = (Finset.HasAntidiagonal.antidiagonal (a + b)).filter (fun z : ℕ × ℕ => z.1 ∈ left ∧ z.2 ∈ right) := by
        dsimp [F]; rw [hadd]
      rw [hF_eq]
      exact hsum a ha b hb
    · left
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
  have hB₀0 : B₀.coeff 0 = 1 := by
    have h0 : (A₀ * B₀).coeff 0 = B₀.coeff 0 := by
      rw [Polynomial.mul_coeff_zero, hA₀_coeff 0, zero_add, if_pos hl, if_neg hli.ne, one_mul]
    have hpos : 0 < B₀.coeff 0 := by
      rw [hB₀_coeff 0, zero_add, if_pos hbmin_mem]
      exact hw_pos bmin hbmin_mem
    rcases hC₀_bin 0 with h | h <;> linarith
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · exact OMA_Trinomial.no_unfair_trinomial hr₀ hlt ht0 ht1 hB₀_nn hB₀0 hC₀_bin
  · have hA₀_mon : A₀.Monic ∧ A₀.natDegree = r₀ + s₀ := by
      dsimp [A₀]
      rw [add_comm _ (Polynomial.X ^ (r₀ + s₀))]
      have hlt_deg : (1 + Polynomial.C t * Polynomial.X ^ r₀).degree < (Polynomial.X ^ (r₀ + s₀) : Polynomial ℝ).degree := by
        rw [Polynomial.degree_X_pow]
        calc (1 + Polynomial.C t * Polynomial.X ^ r₀).degree
            ≤ max (1 : Polynomial ℝ).degree (Polynomial.C t * Polynomial.X ^ r₀).degree := Polynomial.degree_add_le _ _
          _ < ((r₀ + s₀ : ℕ) : WithBot ℕ) := by
              apply max_lt
              · exact lt_of_le_of_lt Polynomial.degree_one_le (by exact_mod_cast (by omega : 0 < r₀ + s₀))
              · calc (Polynomial.C t * Polynomial.X ^ r₀).degree
                    ≤ (Polynomial.C t).degree + (Polynomial.X ^ r₀ : Polynomial ℝ).degree := Polynomial.degree_mul_le _ _
                  _ ≤ 0 + (r₀ : WithBot ℕ) := by
                      gcongr
                      · exact Polynomial.degree_C_le
                      · rw [Polynomial.degree_X_pow]
                  _ < ((r₀ + s₀ : ℕ) : WithBot ℕ) := by rw [zero_add]; exact_mod_cast (by omega : r₀ < r₀ + s₀)
      exact ⟨Polynomial.Monic.add_of_left (Polynomial.monic_X_pow _) hlt_deg,
             by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt_deg, Polynomial.natDegree_X_pow]⟩
    have hA₀_rev : A₀.reverse = 1 + Polynomial.C t * Polynomial.X ^ s₀ + Polynomial.X ^ (s₀ + r₀) := by
      ext k
      rw [Polynomial.coeff_reverse, hA₀_mon.2]
      have hRHS : (1 + Polynomial.C t * Polynomial.X ^ s₀ + Polynomial.X ^ (s₀ + r₀)).coeff k =
          (if k = 0 then 1 else 0) + (if k = s₀ then t else 0) + (if k = s₀ + r₀ then 1 else 0) := by
        simp [Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [hRHS]
      by_cases hk : k ≤ r₀ + s₀
      · rw [Polynomial.revAt_le hk]
        dsimp [A₀]
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs <;> first | omega | ring
      · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hA₀_mon.2]; omega)]
        split_ifs <;> first | omega | ring
    have hB₀_rev_nn : ∀ n, 0 ≤ B₀.reverse.coeff n := by
      intro n; rw [Polynomial.coeff_reverse]; exact hB₀_nn _
    have hB₀_ne : B₀ ≠ 0 := by
      intro h; rw [h, Polynomial.coeff_zero] at hB₀0; norm_num at hB₀0
    have hC₀_ne : A₀ * B₀ ≠ 0 := mul_ne_zero hA₀_mon.1.ne_zero hB₀_ne
    have hC₀_mon : (A₀ * B₀).Monic := by
      rcases hC₀_bin (A₀ * B₀).natDegree with h0 | h1
      · exact absurd h0 (Polynomial.leadingCoeff_ne_zero.mpr hC₀_ne)
      · exact h1
    have hB₀_mon : B₀.Monic := by
      have h := hC₀_mon.leadingCoeff
      rw [Polynomial.leadingCoeff_mul, hA₀_mon.1.leadingCoeff, one_mul] at h
      exact h
    have hB₀_rev_0 : B₀.reverse.coeff 0 = 1 := by
      rw [Polynomial.coeff_reverse, Polynomial.revAt_zero, ← Polynomial.leadingCoeff, hB₀_mon.leadingCoeff]
    have hC₀_rev_bin : ∀ n,
        ((1 + Polynomial.C t * Polynomial.X ^ s₀ + Polynomial.X ^ (s₀ + r₀)) * B₀.reverse).coeff n = 0 ∨
        ((1 + Polynomial.C t * Polynomial.X ^ s₀ + Polynomial.X ^ (s₀ + r₀)) * B₀.reverse).coeff n = 1 := by
      intro n
      rw [← hA₀_rev, ← Polynomial.reverse_mul_of_domain, Polynomial.coeff_reverse]
      exact hC₀_bin _
    exact OMA_Trinomial.no_unfair_trinomial hs₀ hgt ht0 ht1 hB₀_rev_nn hB₀_rev_0 hC₀_rev_bin
