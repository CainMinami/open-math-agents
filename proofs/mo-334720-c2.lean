import OMAStatements.S_mo_334720_c2
import Mathlib

/-!
Proof of mo-334720-c2. The statement is the question of https://mathoverflow.net/questions/334720 (the thread has no
answer); the argument below was written for this edition.

Notation: R = C[t, 1/t], K = C((t)), D = t d/dt.
1. (Puiseux) every monic polynomial over K splits after a substitution t -> t^N: Tschirnhaus shift, rescaling by the
   least slope, and a factorization from the Weierstrass preparation theorem over C[[t]].
2. D extends uniquely to every finite etale R-algebra A, and every ring map from A to K over t -> t^N carries D to
   (1/N) D. Step 1 at the two ends 0 and infinity bounds the coordinates of an element and of all its derivatives in a
   basis of A over R, so every element of A is killed by a nonzero polynomial in D.
3. An element of K killed by a nonzero polynomial in D is a Laurent polynomial. With the separability idempotent of A
   this shows that every K-algebra map between base changes comes from R: the base change functor is fully faithful.
4. By step 1 a finite extension of K of degree N is K[y]/(y^N - t), the base change of the etale R-algebra
   R[y]/(y^N - t): the functor is essentially surjective.
5. An equivalence of the categories of covers compatible with the fibre functors gives a continuous bijective
   homomorphism of fundamental groups, which is a homeomorphism by compactness.
-/

section
open scoped LaurentPolynomial LaurentSeries
open Polynomial

namespace PF

/-- substitution t -> t^N -/
noncomputable def ph (N : ℕ) (hN : 0 < N) : ℂ⸨X⸩ →+* ℂ⸨X⸩ :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (N : ℤ))
    (fun a b h => by
      have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
      exact mul_left_cancel₀ hN' h)
    (fun a b => by
      have hN' : (0 : ℤ) < N := by exact_mod_cast hN
      exact mul_le_mul_iff_right₀ hN')

theorem ph_coeff_mul (N : ℕ) (hN : 0 < N) (f : ℂ⸨X⸩) (k : ℤ) :
    (ph N hN f).coeff (N * k) = f.coeff k :=
  HahnSeries.embDomain_coeff (f := ⟨⟨(AddMonoidHom.mulLeft (N : ℤ)), _⟩, _⟩)

theorem ph_coeff_not (N : ℕ) (hN : 0 < N) (f : ℂ⸨X⸩) (n : ℤ) (h : ¬ (N : ℤ) ∣ n) :
    (ph N hN f).coeff n = 0 := by
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨k, rfl⟩
  exact h ⟨k, rfl⟩

theorem ph_coeff (N : ℕ) (hN : 0 < N) (f : ℂ⸨X⸩) (n : ℤ) :
    (ph N hN f).coeff n = if (N : ℤ) ∣ n then f.coeff (n / N) else 0 := by
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [ph_coeff_mul, Int.mul_ediv_cancel_left _ hN']
  · exact ph_coeff_not N hN f n h

theorem ph_single (N : ℕ) (hN : 0 < N) (k : ℤ) (c : ℂ) :
    ph N hN (HahnSeries.single k c) = HahnSeries.single (N * k) c :=
  HahnSeries.embDomain_single

theorem ph_ph (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (f : ℂ⸨X⸩) :
    ph N hN (ph M hM f) = ph (N * M) (Nat.mul_pos hN hM) f := by
  ext n
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  by_cases h : (N : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [ph_coeff_mul]
    by_cases h2 : (M : ℤ) ∣ k
    · obtain ⟨l, rfl⟩ := h2
      rw [ph_coeff_mul, ← mul_assoc]
      have := ph_coeff_mul (N * M) (Nat.mul_pos hN hM) f l
      push_cast at this
      exact this.symm
    · rw [ph_coeff_not _ _ _ _ h2, ph_coeff_not]
      push_cast
      intro h3
      exact h2 ((mul_dvd_mul_iff_left hN').1 h3)
  · rw [ph_coeff_not _ _ _ _ h, ph_coeff_not]
    intro h3
    apply h
    push_cast at h3
    exact (dvd_mul_right _ _).trans h3

theorem ph_ph' (N M P : ℕ) (hN : 0 < N) (hM : 0 < M) (hP : 0 < P) (h : P = N * M) :
    (ph N hN).comp (ph M hM) = ph P hP := by
  subst h
  ext1 f
  exact ph_ph N M hN hM f

/-- a series supported on multiples of d is a series in t^d -/
theorem exists_ph (d : ℕ) (hd : 0 < d) (f : ℂ⸨X⸩) (h : ∀ n, f.coeff n ≠ 0 → (d : ℤ) ∣ n) :
    ∃ g, ph d hd g = f := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  let e : ℤ ↪o ℤ := ⟨⟨fun k => d * k, fun a b h => mul_left_cancel₀ hd'.ne' h⟩, by
    intro a b; exact mul_le_mul_iff_right₀ hd'⟩
  refine ⟨⟨fun k => f.coeff (d * k), ?_⟩, ?_⟩
  · intro u
    obtain ⟨m, n, hmn, hle⟩ := f.isPWO_support (fun i => ⟨e (u i).1, (u i).2⟩)
    exact ⟨m, n, hmn, e.le_iff_le.1 hle⟩
  · ext n
    by_cases hn : (d : ℤ) ∣ n
    · obtain ⟨k, rfl⟩ := hn
      rw [ph_coeff_mul]
    · rw [ph_coeff_not _ _ _ _ hn]
      by_contra h3
      exact hn (h n (Ne.symm h3))

/-- rotation as a function -/
noncomputable def rotF (z : ℂ) (f : ℂ⸨X⸩) : ℂ⸨X⸩ :=
  ⟨fun n => z ^ n * f.coeff n, f.isPWO_support.mono (fun n hn h => hn (by
    simp only [h, mul_zero]))⟩

theorem rotF_coeff (z : ℂ) (f : ℂ⸨X⸩) (n : ℤ) : (rotF z f).coeff n = z ^ n * f.coeff n := rfl

/-- rotation t -> z t -/
noncomputable def rot (z : ℂ) (hz : z ≠ 0) : ℂ⸨X⸩ →+* ℂ⸨X⸩ where
  toFun := rotF z
  map_one' := by
    ext n
    rw [rotF_coeff]
    simp only [HahnSeries.coeff_one]
    split_ifs with h
    · simp [h]
    · simp
  map_zero' := by ext n; rw [rotF_coeff]; simp
  map_add' f g := by ext n; rw [rotF_coeff]; simp [mul_add, rotF_coeff]
  map_mul' f g := by
    ext n
    have hs : (rotF z g).support ⊆ g.support :=
      fun n hn h => hn (by rw [rotF_coeff, h, mul_zero])
    have hs' : (rotF z f).support ⊆ f.support :=
      fun n hn h => hn (by rw [rotF_coeff, h, mul_zero])
    rw [rotF_coeff, HahnSeries.coeff_mul, HahnSeries.coeff_mul]
    rw [Finset.mul_sum]
    symm
    refine (Finset.sum_subset (fun ij hij => ?_) (fun ij hij hn => ?_)).trans
      (Finset.sum_congr rfl fun ij hij => ?_)
    · rw [Finset.mem_antidiagonal] at hij ⊢
      exact ⟨hs' hij.1, hs hij.2.1, hij.2.2⟩
    · by_contra h0
      apply hn
      rw [Finset.mem_antidiagonal] at hij ⊢
      exact ⟨left_ne_zero_of_mul h0, right_ne_zero_of_mul h0, hij.2.2⟩
    · have h : ij.1 + ij.2 = n := (Finset.mem_antidiagonal.1 hij).2.2
      rw [rotF_coeff, rotF_coeff, ← h, zpow_add₀ hz]
      ring

theorem rot_coeff (z : ℂ) (hz : z ≠ 0) (f : ℂ⸨X⸩) (n : ℤ) :
    (rot z hz f).coeff n = z ^ n * f.coeff n := rfl

/-- t d/dt as a linear map -/
noncomputable def th : ℂ⸨X⸩ →ₗ[ℂ] ℂ⸨X⸩ where
  toFun f := ⟨fun n => (n : ℂ) * f.coeff n, f.isPWO_support.mono (fun n hn h => hn (by
    simp only [h, mul_zero]))⟩
  map_add' f g := by ext n; simp [mul_add]
  map_smul' c f := by ext n; simp; ring

theorem th_coeff (f : ℂ⸨X⸩) (n : ℤ) : (th f).coeff n = n * f.coeff n := rfl

theorem th_mul (f g : ℂ⸨X⸩) : th (f * g) = f * th g + g * th f := by
  ext n
  rw [mul_comm g, HahnSeries.coeff_add, th_coeff, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_left' (x := th f) f.isPWO_support
      (fun n hn h => hn (by rw [th_coeff, h, mul_zero])),
    HahnSeries.coeff_mul_right' (y := th g) g.isPWO_support
      (fun n hn h => hn (by rw [th_coeff, h, mul_zero])),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have h : ij.1 + ij.2 = n := (Finset.mem_antidiagonal.1 hij).2.2
  rw [th_coeff, th_coeff, ← h]
  push_cast
  ring

end PF

end

section
open scoped LaurentPolynomial LaurentSeries PowerSeries
open Polynomial

namespace PF

instance : CharZero ℂ⸨X⸩ :=
  charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective

theorem dvd_of_fact {A : Type} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (h f : A[X]) (u : PowerSeries A)
    (H : (h : PowerSeries A).IsWeierstrassFactorization f u) : f ∣ h := by
  have h1 : H.algEquivQuotient (Ideal.Quotient.mk _ h) = 0 := by
    have : H.algEquivQuotient (Ideal.Quotient.mk _ h)
        = Ideal.Quotient.mk (Ideal.span {(h : PowerSeries A)}) (h : PowerSeries A) := by
      simp [PowerSeries.IsWeierstrassFactorizationAt.algEquivQuotient]
    rw [this, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have h2 := (map_eq_zero_iff _ H.algEquivQuotient.injective).1 h1
  rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h2

/-- splits after a substitution t -> t^N -/
def Good (P : ℂ⸨X⸩[X]) : Prop := ∃ N, ∃ hN : 0 < N, (P.map (ph N hN)).Splits

theorem good_of_ph (M : ℕ) (hM : 0 < M) (P : ℂ⸨X⸩[X]) (h : Good (P.map (ph M hM))) : Good P := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨N * M, Nat.mul_pos hN hM, ?_⟩
  rwa [Polynomial.map_map, ph_ph' N M _ hN hM _ rfl] at h

theorem good_mul {P Q : ℂ⸨X⸩[X]} (hP : Good P) (hQ : Good Q) : Good (P * Q) := by
  obtain ⟨N, hN, h⟩ := hP
  obtain ⟨M, hM, h'⟩ := hQ
  refine ⟨N * M, Nat.mul_pos hN hM, ?_⟩
  rw [Polynomial.map_mul]
  refine Splits.mul ?_ ?_
  · rw [← ph_ph' M N _ hM hN _ (Nat.mul_comm N M), ← Polynomial.map_map]
    exact h.map _
  · rw [← ph_ph' N M _ hN hM _ rfl, ← Polynomial.map_map]
    exact h'.map _

theorem splits_shift {F : Type} [Field F] {P : F[X]} (b : F) (h : (P.comp (X + C b)).Splits) :
    P.Splits := by
  have h1 := h.comp_X_sub_C b
  rw [comp_assoc] at h1
  simpa using h1

theorem good_comp {P : ℂ⸨X⸩[X]} (b : ℂ⸨X⸩) (h : Good (P.comp (X + C b))) : Good P := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨N, hN, ?_⟩
  rw [Polynomial.map_comp] at h
  refine splits_shift (ph N hN b) ?_
  simpa using h

theorem good_scale {P : ℂ⸨X⸩[X]} (hP : P.Monic) (s : ℂ⸨X⸩) (hs : s ≠ 0)
    (h : Good (P.scaleRoots s)) : Good P := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨N, hN, ?_⟩
  rw [map_scaleRoots _ _ _ (by rw [hP.leadingCoeff]; simp)] at h
  have h2 := h.scaleRoots (ph N hN s)⁻¹
  rwa [← scaleRoots_mul, mul_inv_cancel₀ ((_root_.map_ne_zero _).2 hs), scaleRoots_one] at h2

theorem factor (q : ℂ⟦X⟧[X]) (hq : q.Monic) (n : ℕ) (hn : q.natDegree = n) (hn2 : 2 ≤ n)
    (h0 : q.coeff (n - 1) = 0) (i : ℕ) (hi : i < n)
    (hci : PowerSeries.constantCoeff (q.coeff i) ≠ 0) :
    ∃ f g : ℂ⟦X⟧[X], f.Monic ∧ g.Monic ∧ q = f * g ∧ f.natDegree < n ∧ g.natDegree < n := by
  set cc : ℂ⟦X⟧ →+* ℂ := PowerSeries.constantCoeff with hcc
  have hqb : (q.map cc).Monic := hq.map _
  have hqbn : (q.map cc).natDegree = n := by rw [hq.natDegree_map, hn]
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (q.map cc) (by
    rw [degree_eq_natDegree hqb.ne_zero, hqbn]
    exact_mod_cast (by omega : n ≠ 0))
  set h : ℂ⟦X⟧[X] := q.comp (X + C (PowerSeries.C c)) with hh
  have hhm : h.Monic := hq.comp_X_add_C _
  have hhn : h.natDegree = n := by
    rw [hh, natDegree_comp, natDegree_X_add_C, mul_one, hn]
  have hhb : h.map cc = (q.map cc).comp (X + C c) := by
    rw [hh, Polynomial.map_comp]
    simp [hcc]
  have hh0 : cc (h.coeff 0) = 0 := by
    rw [← coeff_map, hhb, coeff_zero_eq_eval_zero, eval_comp]
    simpa using hc
  have hback : q = h.comp (X - C (PowerSeries.C c)) := by
    rw [hh, comp_assoc]; simp
  have : IsAdicComplete (IsLocalRing.maximalIdeal ℂ⟦X⟧) ℂ⟦X⟧ := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance
  have hres : (h : ℂ⟦X⟧⟦X⟧).map (IsLocalRing.residue ℂ⟦X⟧) ≠ 0 := by
    rw [← Polynomial.polynomial_map_coe]
    have := (hhm.map (IsLocalRing.residue ℂ⟦X⟧)).ne_zero
    intro h3
    exact this (Polynomial.coe_injective _ (by simpa using h3))
  obtain ⟨f, u, H⟩ := PowerSeries.exists_isWeierstrassFactorization hres
  have hfm : f.Monic := H.isDistinguishedAt.monic
  have hfd : f ∣ h := dvd_of_fact h f u H
  obtain ⟨g, hg⟩ := hfd
  have hgm : g.Monic := hfm.of_mul_monic_left (hg ▸ hhm)
  have hdeg : f.natDegree + g.natDegree = n := by
    rw [← hfm.natDegree_mul hgm, ← hg, hhn]
  have hf0 : f.natDegree ≠ 0 := by
    intro h3
    have h4 : f = 1 := eq_one_of_monic_natDegree_zero hfm h3
    have h5 := H.eq_mul
    rw [h4, Polynomial.coe_one, one_mul] at h5
    have h6 := H.isUnit
    rw [← h5, PowerSeries.isUnit_iff_constantCoeff] at h6
    rw [Polynomial.constantCoeff_coe] at h6
    have h7 := h6.map cc
    rw [hh0] at h7
    exact not_isUnit_zero h7
  have hfn : g.natDegree ≠ 0 := by
    intro h3
    have h4 : g = 1 := eq_one_of_monic_natDegree_zero hgm h3
    rw [h4, mul_one] at hg
    have h5 : h.map cc = X ^ n := by
      ext k
      rw [coeff_map, coeff_X_pow]
      rcases lt_trichotomy k n with hk | hk | hk
      · rw [if_neg hk.ne]
        have := H.isDistinguishedAt.mem (n := k) (by omega)
        rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton,
          PowerSeries.X_dvd_iff] at this
        rw [hg]; exact this
      · subst hk
        rw [if_pos rfl]
        have := hhm.coeff_natDegree
        rw [hhn] at this
        rw [this, map_one]
      · rw [if_neg hk.ne', coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    have h6 : q.map cc = (X - C c) ^ n := by
      have : q.map cc = (h.map cc).comp (X - C c) := by
        rw [hhb, comp_assoc]; simp
      rw [this, h5]; simp
    have h7 : c = 0 := by
      have h8 : (q.map cc).coeff (n - 1) = 0 := by rw [coeff_map, h0, map_zero]
      rw [h6, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow] at h8
      have e1 : n - (n - 1) = 1 := by omega
      have e2 : n.choose (n - 1) = n := by
        rw [Nat.choose_symm_of_eq_add (by omega : n = (n - 1) + 1), Nat.choose_one_right]
      rw [e1, e2, pow_one] at h8
      have : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      simpa [this] using h8
    have h9 : cc (q.coeff i) = 0 := by
      rw [← coeff_map, h6, h7]
      simp [coeff_X_pow, hi.ne]
    exact hci h9
  refine ⟨f.comp (X - C (PowerSeries.C c)), g.comp (X - C (PowerSeries.C c)), ?_, ?_, ?_, ?_, ?_⟩
  · exact hfm.comp_X_sub_C _
  · exact hgm.comp_X_sub_C _
  · rw [hback, hg, mul_comp]
  · rw [natDegree_comp, natDegree_X_sub_C, mul_one]; omega
  · rw [natDegree_comp, natDegree_X_sub_C, mul_one]; omega

theorem exists_coe (f : ℂ⸨X⸩) (h : ∀ m < 0, f.coeff m = 0) :
    ∃ g : ℂ⟦X⟧, algebraMap ℂ⟦X⟧ ℂ⸨X⸩ g = f := by
  refine ⟨PowerSeries.mk fun n => f.coeff n, ?_⟩
  ext m
  rw [LaurentSeries.coe_algebraMap]
  have := PowerSeries.coeff_coe (PowerSeries.mk fun n => f.coeff (n : ℤ)) m
  refine this.trans ?_
  split_ifs with hm
  · exact (h m hm).symm
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.1 hm)]

theorem coe_const (g : ℂ⟦X⟧) :
    PowerSeries.constantCoeff g = (algebraMap ℂ⟦X⟧ ℂ⸨X⸩ g).coeff 0 := by
  rw [LaurentSeries.coe_algebraMap]
  have := PowerSeries.coeff_coe g 0
  rw [this]; simp

theorem good_all : ∀ (n : ℕ) (P : ℂ⸨X⸩[X]), P.Monic → P.natDegree = n → Good P := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hP hPn
  by_cases hn2 : n < 2
  · exact ⟨1, one_pos, Splits.of_natDegree_le_one (by rw [natDegree_map]; omega)⟩
  push Not at hn2
  have hn0 : (n : ℂ⸨X⸩) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set b : ℂ⸨X⸩ := -(P.coeff (n - 1)) / n with hb
  apply good_comp b
  set P' := P.comp (X + C b) with hP'
  have hm' : P'.Monic := hP.comp_X_add_C _
  have hn' : P'.natDegree = n := by rw [hP', natDegree_comp, natDegree_X_add_C, mul_one, hPn]
  have hc' : P'.coeff (n - 1) = 0 := by
    have h1 : P' = taylor b P := by rw [taylor_apply]
    rw [h1, taylor_coeff, eval_eq_sum_range' (n := 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one, hasseDeriv_coeff, hasseDeriv_coeff]
      have e1 : 1 + (n - 1) = n := by omega
      have e2 : n.choose (n - 1) = n := by
        rw [Nat.choose_symm_of_eq_add (by omega : n = (n - 1) + 1), Nat.choose_one_right]
      have e3 : P.coeff n = 1 := by rw [← hPn]; exact hP.coeff_natDegree
      rw [e1, e2, e3, zero_add, Nat.choose_self, hb]
      field_simp
      simp
    · have := natDegree_hasseDeriv_le P (n - 1)
      omega
  clear_value P'
  by_cases hall : ∀ i < n, P'.coeff i = 0
  · have : P' = X ^ n := by
      ext1 k
      rw [coeff_X_pow]
      rcases lt_trichotomy k n with hk | hk | hk
      · rw [if_neg hk.ne, hall k hk]
      · subst hk; rw [if_pos rfl]; rw [← hn']; exact hm'.coeff_natDegree
      · rw [if_neg hk.ne', coeff_eq_zero_of_natDegree_lt (by omega)]
    rw [this]
    exact ⟨1, one_pos, by rw [Polynomial.map_pow, map_X]; exact Splits.X_pow n⟩
  push Not at hall
  obtain ⟨i1, hi1, hi1'⟩ := hall
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image
    ((Finset.range n).filter fun i => P'.coeff i ≠ 0)
    (fun i => ((P'.coeff i).order : ℚ) / ((n : ℚ) - i)) ⟨i1, by simp [hi1, hi1']⟩
  rw [Finset.mem_filter, Finset.mem_range] at hi0
  obtain ⟨hi0, hi0'⟩ := hi0
  have hN : 0 < n - i0 := by omega
  set p := (P'.coeff i0).order with hp
  apply good_of_ph (n - i0) hN
  have hm'' : (P'.map (ph (n - i0) hN)).Monic := hm'.map _
  have hn'' : (P'.map (ph (n - i0) hN)).natDegree = n := by rw [hm'.natDegree_map, hn']
  have hs : (HahnSeries.single (-p) (1 : ℂ) : ℂ⸨X⸩) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  apply good_scale hm'' _ hs
  set Q := (P'.map (ph (n - i0) hN)).scaleRoots (HahnSeries.single (-p) (1 : ℂ)) with hQ
  have hQm : Q.Monic := (monic_scaleRoots_iff _).2 hm''
  have hQn : Q.natDegree = n := by rw [hQ, natDegree_scaleRoots, hn'']
  have hQc : ∀ i m, (Q.coeff i).coeff m
      = (ph (n - i0) hN (P'.coeff i)).coeff (m + p * ((n - i : ℕ) : ℤ)) := by
    intro i m
    rw [hQ, coeff_scaleRoots, hn'', coeff_map, HahnSeries.single_pow, one_pow]
    have := HahnSeries.coeff_mul_single_add (r := (1 : ℂ)) (x := ph (n - i0) hN (P'.coeff i))
      (a := m + p * ((n - i : ℕ) : ℤ)) (b := (n - i) • (-p))
    rw [mul_one] at this
    rw [← this]
    congr 1
    simp
    ring
  have hQl : Q ∈ lifts (algebraMap ℂ⟦X⟧ ℂ⸨X⸩) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    apply exists_coe
    intro m hm
    rw [hQc]
    by_cases hdi : ((n - i0 : ℕ) : ℤ) ∣ (m + p * ((n - i : ℕ) : ℤ))
    · obtain ⟨k, hk⟩ := hdi
      rw [hk, ph_coeff_mul]
      rcases lt_or_ge i n with hin | hin
      · by_cases ha : P'.coeff i = 0
        · rw [ha]; rfl
        · have h1 := hmin i (by simp [hin, ha])
          have h2 : (0 : ℚ) < (n : ℚ) - i0 := by
            rw [sub_pos]; exact_mod_cast hi0
          have h3 : (0 : ℚ) < (n : ℚ) - i := by
            rw [sub_pos]; exact_mod_cast hin
          rw [div_le_div_iff₀ h2 h3] at h1
          have h4 : p * ((n : ℤ) - i) ≤ (P'.coeff i).order * ((n : ℤ) - i0) := by exact_mod_cast h1
          apply HahnSeries.coeff_eq_zero_of_lt_order
          have h5 : ((n - i0 : ℕ) : ℤ) = (n : ℤ) - i0 := by omega
          have h6 : ((n - i : ℕ) : ℤ) = (n : ℤ) - i := by omega
          have h7 : (0 : ℤ) < (n : ℤ) - i0 := by omega
          rw [h5, h6] at hk
          by_contra h8
          push Not at h8
          nlinarith
      · rcases hin.eq_or_lt with hin | hin
        · subst hin
          have h3 : P'.coeff n = 1 := by
            rw [← hn']; exact hm'.coeff_natDegree
          rw [h3, HahnSeries.coeff_one, if_neg]
          rintro rfl
          simp at hk
          omega
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; rfl
    · exact ph_coeff_not _ _ _ _ hdi
  obtain ⟨q, hq1, hq2, hq3⟩ := lifts_and_natDegree_eq_and_monic hQl hQm
  rw [hQn] at hq2
  have hinj : Function.Injective (algebraMap ℂ⟦X⟧ ℂ⸨X⸩) := IsFractionRing.injective _ _
  obtain ⟨f, g, hf, hg, hfg, hfn, hgn⟩ := factor q hq3 n hq2 hn2 (by
    apply hinj
    rw [← coeff_map, hq1, map_zero]
    ext m
    rw [hQc, hc', map_zero]; rfl) i0 hi0 (by
    rw [coe_const, ← coeff_map, hq1, hQc, zero_add, mul_comm, ph_coeff_mul]
    exact HahnSeries.coeff_order_eq_zero.not.2 hi0')
  rw [← hq1, hfg, Polynomial.map_mul]
  exact good_mul (ih _ hfn _ (hf.map _) (hf.natDegree_map _))
    (ih _ hgn _ (hg.map _) (hg.natDegree_map _))

theorem good_family {κ : Type} [Fintype κ] (P : κ → ℂ⸨X⸩[X]) (hP : ∀ k, (P k).Monic) :
    ∃ N, ∃ hN : 0 < N, ∀ k, ((P k).map (ph N hN)).Splits := by
  obtain ⟨N, hN, h⟩ := good_all _ (∏ k, P k) (monic_prod_of_monic _ _ fun k _ => hP k) rfl
  refine ⟨N, hN, fun k => ?_⟩
  rw [Polynomial.map_prod] at h
  exact h.of_dvd (Finset.prod_ne_zero_iff.2 fun k _ => ((hP k).map _).ne_zero)
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))

end PF

end

section
open TensorProduct Polynomial

namespace PF

/-- derivations out of an unramified algebra are determined on the base -/
theorem unram_unique {R A M : Type} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FormallyUnramified R A] [CommRing M] (χ : A →+* M) (d₁ d₂ : A →+ M)
    (h₁ : ∀ a b, d₁ (a * b) = χ a * d₁ b + χ b * d₁ a)
    (h₂ : ∀ a b, d₂ (a * b) = χ a * d₂ b + χ b * d₂ a)
    (h : ∀ r, d₁ (algebraMap R A r) = d₂ (algebraMap R A r)) (a : A) : d₁ a = d₂ a := by
  let _ := χ.toAlgebra
  let _ := (χ.comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A M := .of_algebraMap_eq' rfl
  have hs : ∀ (r : A) (m : M), r • m = χ r * m := fun r m => rfl
  have hs' : ∀ (r : R) (m : M), r • m = χ (algebraMap R A r) * m := fun r m => rfl
  let D : Derivation R A M := Derivation.mk'
    { toFun := fun a => d₁ a - d₂ a
      map_add' := fun x y => by rw [map_add, map_add]; ring
      map_smul' := fun r x => by
        rw [Algebra.smul_def, h₁, h₂, h, RingHom.id_apply, hs']; ring }
    (fun x y => by
      change d₁ (x * y) - d₂ (x * y) = x • (d₁ y - d₂ y) + y • (d₁ x - d₂ x)
      rw [hs, hs, h₁, h₂]; ring)
  have h0 : D a = 0 := by
    have h1 : KaehlerDifferential.D R A a = 0 := Subsingleton.elim _ _
    rw [← D.liftKaehlerDifferential_comp_D, h1, map_zero]
  exact sub_eq_zero.1 h0

/-- a derivation of the base extends to an etale algebra -/
theorem exists_D {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra R A] [Algebra ℂ A]
    [IsScalarTower ℂ R A] [Algebra.FormallyEtale R A] (δ : Derivation ℂ R R) :
    ∃ D : Derivation ℂ A A, ∀ r, D (algebraMap R A r) = algebraMap R A (δ r) := by
  let δ' : Derivation ℂ R A := (Algebra.linearMap R A).compDer δ
  let l : A ⊗[R] Ω[R⁄ℂ] →ₗ[A] A := δ'.liftKaehlerDifferential.liftBaseChange A
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ R A
  refine ⟨(l ∘ₗ e.symm.toLinearMap).compDer (KaehlerDifferential.D ℂ A), fun r => ?_⟩
  have h1 : e.symm (KaehlerDifferential.D ℂ A (algebraMap R A r))
      = 1 ⊗ₜ KaehlerDifferential.D ℂ R r :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap ℂ R A r
  change l (e.symm (KaehlerDifferential.D ℂ A (algebraMap R A r))) = _
  rw [h1]
  simp [l, δ']

theorem intertw {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (T : U →ₗ[ℂ] V) (D' : U →ₗ[ℂ] U) (D : V →ₗ[ℂ] V) (h : ∀ u, T (D' u) = D (T u))
    (P : ℂ[X]) (u : U) : T (aeval D' P u) = aeval D P (T u) := by
  have hp : ∀ (n : ℕ) (u : U), T ((D' ^ n) u) = (D ^ n) (T u) := by
    intro n
    induction n with
    | zero => intro u; simp
    | succ n ih => intro u; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp [aeval_monomial, hp]

theorem split {R F A κ : Type} [CommRing R] [Field F] [Algebra R F] [CommRing A] [Algebra R A]
    [Algebra.Etale R A] [Fintype κ] (e : Module.Basis κ R A) (Q : κ → R[X])
    (hQ : ∀ k, (Q k).Monic) (hQe : ∀ k, aeval (e k) (Q k) = 0)
    (hs : ∀ k, ((Q k).map (algebraMap R F)).Splits) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (F ⊗[R] A ≃ₐ[F] (ι → F)) := by
  obtain ⟨I, _, L, _, _, w, _⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod F (F ⊗[R] A)).1 inferInstance
  have hsurj : ∀ i, Function.Surjective (algebraMap F (L i)) := by
    intro i
    let pr : F ⊗[R] A →ₐ[F] L i := (Pi.evalAlgHom F L i).comp w.toAlgHom
    have hpr : Function.Surjective pr := (Function.surjective_eval i).comp w.surjective
    let ρ : A →+* L i := pr.toRingHom.comp
      (Algebra.TensorProduct.includeRight : A →ₐ[R] F ⊗[R] A).toRingHom
    have hρ : ρ.comp (algebraMap R A) = (algebraMap F (L i)).comp (algebraMap R F) := by
      ext r
      change pr (1 ⊗ₜ algebraMap R A r) = algebraMap F (L i) (algebraMap R F r)
      have h1 : (1 : F) ⊗ₜ[R] algebraMap R A r = algebraMap F (F ⊗[R] A) (algebraMap R F r) :=
        (Algebra.TensorProduct.includeRight : A →ₐ[R] F ⊗[R] A).commutes r
      rw [h1, pr.commutes]
    have hk : ∀ k, ρ (e k) ∈ (algebraMap F (L i)).range := fun k =>
      (hs k).mem_range_of_isRoot ((hQ k).map _).ne_zero (by
        rw [IsRoot, Polynomial.map_map, ← hρ, eval_map, ← Polynomial.hom_eval₂]
        have := hQe k
        rw [aeval_def] at this
        rw [this, map_zero])
    intro y
    obtain ⟨x, rfl⟩ := hpr y
    have hx := (Algebra.TensorProduct.basis F e).sum_repr x
    rw [← hx, map_sum]
    change _ ∈ (algebraMap F (L i)).range
    refine sum_mem fun k _ => ?_
    rw [map_smul, Algebra.smul_def, Algebra.TensorProduct.basis_apply]
    exact mul_mem ⟨_, rfl⟩ (hk k)
  let u : ∀ i, F ≃ₐ[F] L i := fun i =>
    AlgEquiv.ofBijective (Algebra.ofId F (L i)) ⟨(algebraMap F (L i)).injective, hsurj i⟩
  exact ⟨I, Fintype.ofFinite I, ⟨w.trans (AlgEquiv.piCongrRight fun i => (u i).symm)⟩⟩

theorem split2 {R F A κ : Type} [CommRing R] [Field F] [Algebra R F] [CommRing A] [Algebra R A]
    [Algebra.Etale R A] [Fintype κ] (e : Module.Basis κ R A) (Q : κ → R[X])
    (hQ : ∀ k, (Q k).Monic) (hQe : ∀ k, aeval (e k) (Q k) = 0)
    (hs : ∀ k, ((Q k).map (algebraMap R F)).Splits) :
    ∃ (ι : Type) (_ : Fintype ι) (ψ : ι → (A →ₐ[R] F)) (q : κ → ι → F),
      (∀ a k, algebraMap R F (e.repr a k) = ∑ i, q k i * ψ i a) ∧
      ∀ S : Subring F, (∀ r, algebraMap R F r ∈ S) → (∀ i a, ψ i a ∈ S) → ∀ k i, q k i ∈ S := by
  classical
  obtain ⟨ι, _, ⟨w⟩⟩ := split e Q hQ hQe hs
  let B := Algebra.TensorProduct.basis F e
  let ψ : ι → (A →ₐ[R] F) := fun i =>
    (((Pi.evalAlgHom F (fun _ => F) i).comp w.toAlgHom).restrictScalars R).comp
      Algebra.TensorProduct.includeRight
  have hψ : ∀ i a, ψ i a = w (1 ⊗ₜ a) i := fun i a => rfl
  let q : κ → ι → F := fun k i => B.repr (w.symm (Pi.single i 1)) k
  have hq : ∀ x k, B.repr x k = ∑ i, q k i * w x i := by
    intro x k
    have h1 : x = ∑ i, (w x i) • w.symm (Pi.single i 1) := by
      apply w.injective
      rw [map_sum]
      simp only [map_smul, AlgEquiv.apply_symm_apply]
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h1]
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  have h1 : ∀ a k, algebraMap R F (e.repr a k) = ∑ i, q k i * ψ i a := by
    intro a k
    simp only [hψ]
    rw [← hq (1 ⊗ₜ a) k]
    simp [B]
  refine ⟨ι, inferInstance, ψ, q, h1, fun S hS hS' k i' => ?_⟩
  let T : ι → ι → (A ⊗[R] A →ₐ[R] F) := fun i i' => Algebra.TensorProduct.productMap (ψ i) (ψ i')
  set ε := Algebra.FormallyUnramified.elem R A with hε
  have hne : ∀ i i', i ≠ i' → ∃ s, ψ i s ≠ ψ i' s := by
    intro i i' hi
    by_contra hcon
    push Not at hcon
    have h3 : ∀ x, w x i = w x i' := by
      intro x
      have hx := B.sum_repr x
      rw [← hx, map_sum, Finset.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, Pi.smul_apply, Pi.smul_apply]
      congr 1
      have := hcon (e k)
      rw [hψ, hψ] at this
      simpa [B] using this
    have h4 := h3 (w.symm (Pi.single i 1))
    rw [AlgEquiv.apply_symm_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hi)] at h4
    exact one_ne_zero h4
  have hT : ∀ i, T i i' ε = if i = i' then 1 else 0 := by
    intro i
    split_ifs with hi
    · subst hi
      have h5 : T i i = (ψ i).comp (Algebra.TensorProduct.lmul' R) := by
        ext <;> simp [T]
      rw [h5, AlgHom.comp_apply, hε, Algebra.FormallyUnramified.lmul_elem, map_one]
    · obtain ⟨s, hs⟩ := hne i i' hi
      have h6 := congrArg (T i i') (Algebra.FormallyUnramified.one_tmul_sub_tmul_one_mul_elem
        (R := R) s)
      rw [map_mul, map_zero, map_sub] at h6
      rcases mul_eq_zero.1 h6 with h7 | h7
      · exfalso
        apply hs
        simp only [T, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul, mul_one] at h7
        exact (sub_eq_zero.1 h7).symm
      · exact h7
  have hz : ∀ z : A ⊗[R] A, ∑ i, q k i * T i i' z ∈ S := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, Finset.sum_add_distrib]; exact add_mem hx hy
    | tmul a b =>
      have : ∑ i, q k i * T i i' (a ⊗ₜ b) = algebraMap R F (e.repr a k) * ψ i' b := by
        rw [h1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [T, Algebra.TensorProduct.productMap_apply_tmul]
        ring
      rw [this]
      exact mul_mem (hS _) (hS' _ _)
  have := hz ε
  simpa [hT] using this

theorem descend {R K F A κ ι : Type} [CommRing R] [Field F] [Algebra R F] [CommRing K]
    [Algebra R K] [CommRing A] [Algebra R A]
    [Fintype κ] [Fintype ι] (e : Module.Basis κ R A) (ψ : ι → (A →ₐ[R] F)) (q : κ → ι → F)
    (h : ∀ a k, algebraMap R F (e.repr a k) = ∑ i, q k i * ψ i a) (g : K →ₐ[R] F)
    (y : K ⊗[R] A) (k : κ) : g ((Algebra.TensorProduct.basis K e).repr y k)
      = ∑ i, q k i * Algebra.TensorProduct.productMap g (ψ i) y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, mul_add, Finset.sum_add_distrib, Finsupp.add_apply, hx, hy]
  | tmul c a =>
    simp only [Algebra.TensorProduct.productMap_apply_tmul]
    rw [Algebra.TensorProduct.basis_repr_tmul]
    simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, map_mul, AlgHom.commutes, h,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

end PF

end

section
open TensorProduct Polynomial
open scoped LaurentPolynomial LaurentSeries
open OMA.S_mo_334720_c2

namespace PF

theorem expansion_CT (c : ℂ) (n : ℤ) :
    expansion (LaurentPolynomial.C c * LaurentPolynomial.T n) = HahnSeries.single n c := by
  have h1 : ∀ n : ℤ, (HahnSeries.single (1 : ℤ) (1 : ℂ)) ^ n = HahnSeries.single n (1 : ℂ) := by
    intro n
    exact (RatFunc.single_zpow n).symm
  rw [expansion, LaurentPolynomial.eval₂_C_mul_T]
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, h1, LaurentSeries.algebraMap_apply]
  simp

theorem expansion_coeff (r : ℂ[T;T⁻¹]) (n : ℤ) : (expansion r).coeff n = r.coeff n := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, HahnSeries.coeff_add, hp, hq]; rfl
  | C_mul_T m c =>
    rw [expansion_CT, HahnSeries.coeff_single, ← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm]
    split_ifs <;> rfl

theorem expansion_inj : Function.Injective expansion := by
  intro p q h
  ext n
  rw [← expansion_coeff, ← expansion_coeff, h]

theorem mem_range (f : ℂ⸨X⸩) : f ∈ expansion.range ↔ f.support.Finite := by
  constructor
  · rintro ⟨r, rfl⟩
    refine r.coeff.support.finite_toSet.subset fun n hn => ?_
    rw [HahnSeries.mem_support, expansion_coeff] at hn
    simpa using hn
  · intro h
    refine ⟨∑ n ∈ h.toFinset, LaurentPolynomial.C (f.coeff n) * LaurentPolynomial.T n, ?_⟩
    rw [map_sum]
    ext m
    rw [HahnSeries.coeff_sum]
    simp only [expansion_CT, HahnSeries.coeff_single]
    by_cases h1 : m ∈ h.toFinset
    · refine (Finset.sum_eq_single m (fun b _ hb => ?_) (fun h2 => absurd h1 h2)).trans ?_
      · rw [if_neg hb.symm]
      · rw [if_pos rfl]
    · refine (Finset.sum_eq_zero (fun b hb => ?_)).trans ?_
      · rw [if_neg]
        rintro rfl
        exact h1 hb
      rw [Set.Finite.mem_toFinset, HahnSeries.mem_support, not_not] at h1
      exact h1.symm

theorem exists_euler : ∃ δ : Derivation ℂ ℂ[T;T⁻¹] ℂ[T;T⁻¹],
    ∀ n : ℤ, δ (LaurentPolynomial.T n) = (n : ℂ) • LaurentPolynomial.T n := by
  have : Algebra.FormallyEtale ℂ[X] ℂ[T;T⁻¹] :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (X : ℂ[X]))
  have : IsScalarTower ℂ ℂ[X] ℂ[T;T⁻¹] := .of_algebraMap_eq' (by
    ext1 c
    change algebraMap ℂ ℂ[T;T⁻¹] c = toLaurent (C c)
    rw [Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap])
  obtain ⟨δ, hδ⟩ := exists_D (R := ℂ[X]) (A := ℂ[T;T⁻¹]) (mkDerivation ℂ (X : ℂ[X]))
  have h1 : ∀ n : ℕ, δ (LaurentPolynomial.T n) = (n : ℂ) • LaurentPolynomial.T n := by
    intro n
    have := hδ (X ^ n)
    rw [LaurentPolynomial.algebraMap_X_pow] at this
    rw [this, Derivation.leibniz_pow, mkDerivation_X]
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, smul_eq_mul, ← pow_succ, map_nsmul,
        LaurentPolynomial.algebraMap_X_pow, Nat.cast_smul_eq_nsmul]
  refine ⟨δ, fun n => ?_⟩
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact h1 k
  · have h2 : LaurentPolynomial.T (-(k : ℤ)) * LaurentPolynomial.T (k : ℤ) = (1 : ℂ[T;T⁻¹]) := by
      rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
    have h3 := congrArg δ h2
    rw [Derivation.leibniz, h1, Derivation.map_one_eq_zero] at h3
    have h4 := congrArg (LaurentPolynomial.T (-(k : ℤ)) * ·) h3
    simp only [smul_eq_mul, mul_zero, mul_add] at h4
    have h5 : LaurentPolynomial.T (-(k : ℤ)) * (LaurentPolynomial.T (k : ℤ) *
        δ (LaurentPolynomial.T (-(k : ℤ)))) = δ (LaurentPolynomial.T (-(k : ℤ))) := by
      rw [← mul_assoc, h2, one_mul]
    rw [h5, mul_smul_comm, h2] at h4
    rw [eq_neg_of_add_eq_zero_right h4]
    simp [Algebra.smul_def]

/-- `t d/dt` on Laurent polynomials -/
noncomputable def eu : Derivation ℂ ℂ[T;T⁻¹] ℂ[T;T⁻¹] := exists_euler.choose

theorem eu_T (n : ℤ) : eu (LaurentPolynomial.T n) = (n : ℂ) • LaurentPolynomial.T n :=
  exists_euler.choose_spec n

theorem eu_CT (c : ℂ) (n : ℤ) : eu (LaurentPolynomial.C c * LaurentPolynomial.T n)
    = LaurentPolynomial.C ((n : ℂ) * c) * LaurentPolynomial.T n := by
  rw [← LaurentPolynomial.smul_eq_C_mul, Derivation.map_smul, eu_T, smul_smul,
    LaurentPolynomial.smul_eq_C_mul, mul_comm c]

theorem th_single (n : ℤ) (c : ℂ) : th (HahnSeries.single n c) = HahnSeries.single n (n * c) := by
  ext m
  rw [th_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs with h
  · rw [h]
  · simp

theorem expansion_eu (r : ℂ[T;T⁻¹]) : expansion (eu r) = th (expansion r) := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T m c => rw [eu_CT, expansion_CT, expansion_CT, th_single]

/-- expansion at infinity -/
noncomputable def expinf : ℂ[T;T⁻¹] →+* ℂ⸨X⸩ :=
  expansion.comp (LaurentPolynomial.invert (R := ℂ)).toRingEquiv.toRingHom

theorem expinf_apply (r : ℂ[T;T⁻¹]) : expinf r = expansion (LaurentPolynomial.invert r) := rfl

theorem expinf_CT (c : ℂ) (n : ℤ) :
    expinf (LaurentPolynomial.C c * LaurentPolynomial.T n) = HahnSeries.single (-n) c := by
  rw [expinf_apply, map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, expansion_CT]

theorem expinf_coeff (r : ℂ[T;T⁻¹]) (n : ℤ) : (expinf r).coeff n = r.coeff (-n) := by
  rw [expinf_apply, expansion_coeff, LaurentPolynomial.invert_apply]

theorem expinf_eu (r : ℂ[T;T⁻¹]) : expinf (eu r) = (-1 : ℂ) • th (expinf r) := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, smul_add]
  | C_mul_T m c =>
    rw [eu_CT, expinf_CT, expinf_CT, th_single]
    ext k
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp

theorem mul_smul'' (c : ℂ) (f g : ℂ⸨X⸩) : f * (c • g) = c • (f * g) := by
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul]; ring

theorem th_ph (N : ℕ) (hN : 0 < N) (f : ℂ⸨X⸩) : th (ph N hN f) = (N : ℂ) • ph N hN (th f) := by
  ext n
  rw [th_coeff, HahnSeries.coeff_smul]
  by_cases h : (N : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [ph_coeff_mul, ph_coeff_mul, th_coeff]
    push_cast
    simp only [smul_eq_mul]
    ring
  · rw [ph_coeff_not _ _ _ _ h, ph_coeff_not _ _ _ _ h]; simp

theorem ph_C (N : ℕ) (hN : 0 < N) (c : ℂ) : ph N hN (HahnSeries.C c) = HahnSeries.C c := by
  rw [HahnSeries.C_apply, ph_single, mul_zero]

theorem ph_smul (N : ℕ) (hN : 0 < N) (c : ℂ) (f : ℂ⸨X⸩) : ph N hN (c • f) = c • ph N hN f := by
  rw [← HahnSeries.C_mul_eq_smul, map_mul, ph_C, HahnSeries.C_mul_eq_smul]

/-- the field of Laurent series as an algebra through a chosen map -/
def FF (_j : ℂ[T;T⁻¹] →+* ℂ⸨X⸩) : Type := ℂ⸨X⸩

noncomputable instance (j : ℂ[T;T⁻¹] →+* ℂ⸨X⸩) : Field (FF j) := inferInstanceAs (Field ℂ⸨X⸩)
noncomputable instance (j : ℂ[T;T⁻¹] →+* ℂ⸨X⸩) : Algebra ℂ[T;T⁻¹] (FF j) :=
  RingHom.toAlgebra (S := FF j) j

theorem pid : IsPrincipalIdealRing ℂ[T;T⁻¹] := by
  refine ⟨fun I => ?_⟩
  rw [← IsLocalization.map_under (Submonoid.powers (Polynomial.X : Polynomial ℂ)) ℂ[T;T⁻¹] I]
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal (I.under (Polynomial ℂ))
  rw [ha]
  exact ⟨algebraMap (Polynomial ℂ) ℂ[T;T⁻¹] a, by
    rw [Ideal.submodule_span_eq, Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton]⟩

theorem free (A : Type) [CommRing A] [Algebra ℂ[T;T⁻¹] A] [Module.Finite ℂ[T;T⁻¹] A]
    [Algebra.Etale ℂ[T;T⁻¹] A] : Module.Free ℂ[T;T⁻¹] A := by
  have := pid
  have : Module.IsTorsionFree ℂ[T;T⁻¹] A := Module.Flat.isTorsionFree
  exact Module.free_of_finite_type_torsion_free'

section local_analysis

variable {A : Type} [CommRing A] [Algebra ℂ[T;T⁻¹] A] [Module.Finite ℂ[T;T⁻¹] A]
  [Algebra.Etale ℂ[T;T⁻¹] A] [Algebra ℂ A] [IsScalarTower ℂ ℂ[T;T⁻¹] A]

/-- the splitting of a finite etale algebra after `t -> t^N` -/
theorem splitK {κ : Type} [Fintype κ] (e : Module.Basis κ ℂ[T;T⁻¹] A)
    (j : ℂ[T;T⁻¹] →+* ℂ⸨X⸩) :
    ∃ (N : ℕ) (hN : 0 < N) (ι : Type) (_ : Fintype ι)
      (ψ : ι → (A →ₐ[ℂ[T;T⁻¹]] FF ((ph N hN).comp j))) (q : κ → ι → FF ((ph N hN).comp j)),
      (∀ a k, algebraMap ℂ[T;T⁻¹] (FF ((ph N hN).comp j)) (e.repr a k) = ∑ i, q k i * ψ i a) ∧
      ∀ S : Subring (FF ((ph N hN).comp j)),
        (∀ r, algebraMap ℂ[T;T⁻¹] (FF ((ph N hN).comp j)) r ∈ S) →
        (∀ i a, ψ i a ∈ S) → ∀ k i, q k i ∈ S := by
  have hint : ∀ k, IsIntegral ℂ[T;T⁻¹] (e k) := fun k => Algebra.IsIntegral.isIntegral _
  obtain ⟨N, hN, h⟩ := good_family (fun k => (minpoly ℂ[T;T⁻¹] (e k)).map j)
    (fun k => (minpoly.monic (hint k)).map _)
  refine ⟨N, hN, split2 (F := FF ((ph N hN).comp j)) e (fun k => minpoly ℂ[T;T⁻¹] (e k))
    (fun k => minpoly.monic (hint k)) (fun k => minpoly.aeval _ _) (fun k => ?_)⟩
  have := h k
  rw [Polynomial.map_map] at this
  exact this

theorem deriv_compat (D : Derivation ℂ A A)
    (hD : ∀ r, D (algebraMap ℂ[T;T⁻¹] A r) = algebraMap ℂ[T;T⁻¹] A (eu r))
    (j : ℂ[T;T⁻¹] →+* ℂ⸨X⸩) (ε : ℂ) (hj : ∀ r, j (eu r) = ε • th (j r)) (N : ℕ) (hN : 0 < N)
    (χ : A →+* ℂ⸨X⸩) (hχ : ∀ r, χ (algebraMap ℂ[T;T⁻¹] A r) = ph N hN (j r)) (a : A) :
    χ (D a) = ((ε / N) • th) (χ a) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  refine unram_unique (R := ℂ[T;T⁻¹]) χ (χ.toAddMonoidHom.comp D.toLinearMap.toAddMonoidHom)
    (((ε / N) • th).toAddMonoidHom.comp χ.toAddMonoidHom) ?_ ?_ ?_ a
  · intro a b
    change χ (D (a * b)) = χ a * χ (D b) + χ b * χ (D a)
    rw [D.leibniz]
    simp
  · intro a b
    change (ε / N) • th (χ (a * b)) = χ a * ((ε / N) • th (χ b)) + χ b * ((ε / N) • th (χ a))
    rw [map_mul, th_mul, smul_add, mul_smul'', mul_smul'']
  · intro r
    change χ (D (algebraMap ℂ[T;T⁻¹] A r)) = (ε / N) • th (χ (algebraMap ℂ[T;T⁻¹] A r))
    rw [hD, hχ, hχ, hj, th_ph, ph_smul, smul_smul, div_mul_cancel₀ _ hN0]

theorem exists_bound (f : ℂ⸨X⸩) : ∃ m : ℕ, ∀ n : ℤ, n < -(m : ℤ) → f.coeff n = 0 :=
  ⟨f.order.natAbs, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

theorem vanish_mul (f g : ℂ⸨X⸩) (a b : ℤ) (hf : ∀ n < a, f.coeff n = 0)
    (hg : ∀ n < b, g.coeff n = 0) (n : ℤ) (hn : n < a + b) : (f * g).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  have h : ij.1 + ij.2 = n := (Finset.mem_antidiagonal.1 hij).2.2
  rcases lt_or_ge ij.1 a with h1 | h1
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem bd {κ : Type} [Fintype κ] (e : Module.Basis κ ℂ[T;T⁻¹] A) (D : Derivation ℂ A A)
    (hD : ∀ r, D (algebraMap ℂ[T;T⁻¹] A r) = algebraMap ℂ[T;T⁻¹] A (eu r))
    (j : ℂ[T;T⁻¹] →+* ℂ⸨X⸩) (ε : ℂ) (hj : ∀ r, j (eu r) = ε • th (j r))
    (hjC : ∀ c, j (LaurentPolynomial.C c) = HahnSeries.C c) :
    ∃ V : ℕ → Submodule ℂ A, (∀ m, ∀ a ∈ V m, D a ∈ V m) ∧ (∀ a, ∃ m, a ∈ V m) ∧
      ∀ m, ∃ M : ℕ, ∀ a ∈ V m, ∀ k, ∀ n : ℤ, n < -(M : ℤ) → (j (e.repr a k)).coeff n = 0 := by
  classical
  obtain ⟨N, hN, ι, _, ψ, q, h1, -⟩ := splitK e j
  let χ : ι → (A →+* ℂ⸨X⸩) := fun i => (ψ i : A →+* FF ((ph N hN).comp j))
  have hχ : ∀ i r, χ i (algebraMap ℂ[T;T⁻¹] A r) = ph N hN (j r) := fun i r => (ψ i).commutes r
  have hχD : ∀ i a, χ i (D a) = ((ε / N) • th) (χ i a) := fun i a =>
    deriv_compat D hD j ε hj N hN (χ i) (hχ i) a
  let q' : κ → ι → ℂ⸨X⸩ := q
  have h1' : ∀ a k, ph N hN (j (e.repr a k)) = ∑ i, q' k i * χ i a := h1
  have hχs : ∀ i (c : ℂ) a, χ i (c • a) = c • χ i a := by
    intro i c a
    rw [← algebraMap_smul ℂ[T;T⁻¹] c a, Algebra.smul_def, map_mul, hχ,
      ← LaurentPolynomial.C_eq_algebraMap, hjC, ph_C, HahnSeries.C_mul_eq_smul]
  let V : ℕ → Submodule ℂ A := fun m =>
    { carrier := {a | ∀ i, ∀ n : ℤ, n < -(m : ℤ) → (χ i a).coeff n = 0}
      add_mem' := fun {a b} ha hb i n hn => by
        rw [map_add, HahnSeries.coeff_add, ha i n hn, hb i n hn, add_zero]
      zero_mem' := fun i n hn => by rw [map_zero]; rfl
      smul_mem' := fun c a ha i n hn => by
        rw [hχs, HahnSeries.coeff_smul, ha i n hn, smul_zero] }
  refine ⟨V, ?_, ?_, ?_⟩
  · intro m a ha i n hn
    rw [hχD]
    change ((ε / N) • th (χ i a)).coeff n = 0
    rw [HahnSeries.coeff_smul, th_coeff, ha i n hn, mul_zero, smul_zero]
  · intro a
    choose b hb using fun i => exists_bound (χ i a)
    refine ⟨∑ i, b i, fun i n hn => hb i n ?_⟩
    have := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · intro m
    choose b hb using fun (p : κ × ι) => exists_bound (q' p.1 p.2)
    refine ⟨∑ p, b p + m, fun a ha k n hn => ?_⟩
    rw [← ph_coeff_mul N hN, h1', HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (k, i))
    refine vanish_mul _ _ (-(b (k, i) : ℤ)) (-(m : ℤ)) (hb (k, i)) (ha i) _ ?_
    have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast hN
    push_cast at hn
    have h3 : (b (k, i) : ℤ) ≤ ∑ p, (b p : ℤ) := by exact_mod_cast this
    nlinarith

theorem locfin (D : Derivation ℂ A A)
    (hD : ∀ r, D (algebraMap ℂ[T;T⁻¹] A r) = algebraMap ℂ[T;T⁻¹] A (eu r)) (a : A) :
    ∃ P : ℂ[X], P ≠ 0 ∧ aeval (D : A →ₗ[ℂ] A) P a = 0 := by
  have := free A
  let e := Module.Free.chooseBasis ℂ[T;T⁻¹] A
  obtain ⟨V, hV1, hV2, hV3⟩ := bd e D hD expansion 1 (fun r => by rw [expansion_eu, one_smul])
    (fun c => by
      have := expansion_CT c 0
      rwa [LaurentPolynomial.T_zero, mul_one] at this)
  obtain ⟨V', hV1', hV2', hV3'⟩ := bd e D hD expinf (-1) expinf_eu
    (fun c => by
      have := expinf_CT c 0
      rwa [LaurentPolynomial.T_zero, mul_one] at this)
  obtain ⟨m, hm⟩ := hV2 a
  obtain ⟨m', hm'⟩ := hV2' a
  obtain ⟨M, hM⟩ := hV3 m
  obtain ⟨M', hM'⟩ := hV3' m'
  let W : Submodule ℂ A := V m ⊓ V' m'
  let f : W →ₗ[ℂ] (Module.Free.ChooseBasisIndex ℂ[T;T⁻¹] A → Finset.Icc (-(M : ℤ)) M' → ℂ) :=
    { toFun := fun a k n => (e.repr a.1 k).coeff n
      map_add' := fun x y => by ext k n; simp
      map_smul' := fun c x => by
        ext k n
        have : e.repr (c • x.1) = c • e.repr x.1 := by
          rw [← algebraMap_smul ℂ[T;T⁻¹] c x.1, map_smul, algebraMap_smul]
        simp [this] }
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply e.repr.injective
    ext k n
    by_cases h1 : n < -(M : ℤ)
    · rw [← expansion_coeff, ← expansion_coeff, hM _ x.2.1 k n h1, hM _ y.2.1 k n h1]
    · by_cases h2 : (M' : ℤ) < n
      · have h3 := hM' _ x.2.2 k (-n) (by omega)
        have h4 := hM' _ y.2.2 k (-n) (by omega)
        rw [expinf_coeff, neg_neg] at h3 h4
        rw [h3, h4]
      · exact congrFun (congrFun hxy k) ⟨n, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  have : FiniteDimensional ℂ W := FiniteDimensional.of_injective f hf
  let D' : W →ₗ[ℂ] W := (D : A →ₗ[ℂ] A).restrict
    (fun x hx => ⟨hV1 m x hx.1, hV1' m' x hx.2⟩)
  refine ⟨D'.charpoly, D'.charpoly_monic.ne_zero, ?_⟩
  have h := intertw W.subtype D' (D : A →ₗ[ℂ] A) (fun u => rfl) D'.charpoly ⟨a, hm, hm'⟩
  rw [D'.aeval_self_charpoly] at h
  simpa using h.symm

theorem aeval_coeff (c : ℂ) (P : ℂ[X]) (f : ℂ⸨X⸩) (n : ℤ) :
    (aeval (c • th) P f).coeff n = P.eval (c * n) * f.coeff n := by
  have hp : ∀ (k : ℕ), (((c • th) ^ k) f).coeff n = (c * n) ^ k * f.coeff n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, LinearMap.smul_apply, HahnSeries.coeff_smul, th_coeff,
        ih, smul_eq_mul]
      ring
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_mul]
  | monomial k b => simp [aeval_monomial, hp, mul_assoc]

theorem laurent_of (N : ℕ) (hN : 0 < N) (χ : A →+* ℂ⸨X⸩)
    (hχ : ∀ r, χ (algebraMap ℂ[T;T⁻¹] A r) = ph N hN (expansion r)) (a : A) :
    χ a ∈ expansion.range := by
  obtain ⟨D, hD⟩ := exists_D (A := A) eu
  obtain ⟨P, hP, hPa⟩ := locfin D hD a
  have hN0 : (1 / N : ℂ) ≠ 0 := by
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    exact one_div_ne_zero this
  have hc := deriv_compat D hD expansion 1 (fun r => by rw [expansion_eu, one_smul]) N hN χ hχ
  let T : A →ₗ[ℂ] ℂ⸨X⸩ :=
    { toFun := χ
      map_add' := map_add χ
      map_smul' := fun c a => by
        have h1 := expansion_CT c 0
        rw [LaurentPolynomial.T_zero, mul_one] at h1
        rw [← algebraMap_smul ℂ[T;T⁻¹] c a, Algebra.smul_def, map_mul, hχ,
          ← LaurentPolynomial.C_eq_algebraMap, h1, ph_single, mul_zero]
        exact HahnSeries.C_mul_eq_smul }
  have h := intertw T (D : A →ₗ[ℂ] A) ((1 / N : ℂ) • th) hc P a
  rw [hPa, map_zero] at h
  rw [mem_range]
  have hfin : ((fun n : ℤ => (1 / N : ℂ) * n) ⁻¹' (P.roots.toFinset : Set ℂ)).Finite := by
    refine Set.Finite.preimage ?_ (Finset.finite_toSet _)
    intro x _ y _ hxy
    have := mul_left_cancel₀ hN0 hxy
    exact_mod_cast this
  refine hfin.subset fun n hn => ?_
  have h2 := aeval_coeff (1 / N) P (T a) n
  rw [← h] at h2
  have h3 : P.eval ((1 / N : ℂ) * n) = 0 := by
    rcases mul_eq_zero.1 h2.symm with h3 | h3
    · exact h3
    · exact absurd h3 hn
  simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
  exact (mem_roots hP).2 h3

end local_analysis

end PF

end

section
open TensorProduct Polynomial
open scoped LaurentPolynomial LaurentSeries
open OMA.S_mo_334720_c2

namespace PF

theorem incl_inj (A : Type) [CommRing A] [Algebra ℂ[T;T⁻¹] A] [Module.Finite ℂ[T;T⁻¹] A]
    [Algebra.Etale ℂ[T;T⁻¹] A] :
    Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[ℂ[T;T⁻¹]] ℂ⸨X⸩ ⊗[ℂ[T;T⁻¹]] A) := by
  have := free A
  exact Algebra.TensorProduct.includeRight_injective (R := ℂ[T;T⁻¹]) (A := ℂ⸨X⸩) (B := A)
    expansion_inj

theorem full_aux {A B : Type} [CommRing A] [Algebra ℂ[T;T⁻¹] A] [Module.Finite ℂ[T;T⁻¹] A]
    [Algebra.Etale ℂ[T;T⁻¹] A] [CommRing B] [Algebra ℂ[T;T⁻¹] B] [Module.Finite ℂ[T;T⁻¹] B]
    [Algebra.Etale ℂ[T;T⁻¹] B]
    (φ : A →ₐ[ℂ[T;T⁻¹]] ℂ⸨X⸩ ⊗[ℂ[T;T⁻¹]] B) (a : A) :
    ∃ b : B, φ a = 1 ⊗ₜ b := by
  let _ : Algebra ℂ A := ((algebraMap ℂ[T;T⁻¹] A).comp (algebraMap ℂ ℂ[T;T⁻¹])).toAlgebra
  have : IsScalarTower ℂ ℂ[T;T⁻¹] A := .of_algebraMap_eq' rfl
  let _ : Algebra ℂ B := ((algebraMap ℂ[T;T⁻¹] B).comp (algebraMap ℂ ℂ[T;T⁻¹])).toAlgebra
  have : IsScalarTower ℂ ℂ[T;T⁻¹] B := .of_algebraMap_eq' rfl
  have := free B
  let e := Module.Free.chooseBasis ℂ[T;T⁻¹] B
  obtain ⟨N, hN, ι, _, ψ, q, h1, h2⟩ := splitK e expansion
  let g : ℂ⸨X⸩ →ₐ[ℂ[T;T⁻¹]] FF ((ph N hN).comp expansion) :=
    { (ph N hN : ℂ⸨X⸩ →+* FF ((ph N hN).comp expansion)) with commutes' := fun r => rfl }
  have hg : ∀ f, g f = ph N hN f := fun f => rfl
  let S : Subring (FF ((ph N hN).comp expansion)) := expansion.range
  have hSmem : ∀ f : ℂ⸨X⸩, (show FF ((ph N hN).comp expansion) from f) ∈ S ↔ f.support.Finite :=
    mem_range
  have hinj : Function.Injective (fun n : ℤ => (N : ℤ) * n) := by
    intro x y hxy
    exact mul_left_cancel₀ (by exact_mod_cast hN.ne') hxy
  have hS1 : ∀ r, algebraMap ℂ[T;T⁻¹] (FF ((ph N hN).comp expansion)) r ∈ S := by
    intro r
    refine (hSmem (ph N hN (expansion r))).2 ?_
    have h3 := (mem_range (expansion r)).1 ⟨r, rfl⟩
    refine (h3.image (fun n : ℤ => (N : ℤ) * n)).subset fun n hn => ?_
    by_cases h4 : (N : ℤ) ∣ n
    · obtain ⟨k, rfl⟩ := h4
      rw [HahnSeries.mem_support, ph_coeff_mul] at hn
      exact ⟨k, hn, rfl⟩
    · exact absurd (ph_coeff_not _ _ _ _ h4) hn
  have hS2 : ∀ i b, ψ i b ∈ S := fun i b =>
    laurent_of N hN (ψ i : B →+* FF ((ph N hN).comp expansion)) (fun r => (ψ i).commutes r) b
  have h3 := h2 S hS1 hS2
  have h4 : ∀ i, Algebra.TensorProduct.productMap g (ψ i) (φ a) ∈ S := by
    intro i
    let χ := (Algebra.TensorProduct.productMap g (ψ i)).comp φ
    exact laurent_of N hN (χ : A →+* FF ((ph N hN).comp expansion)) (fun r => χ.commutes r) a
  have h5 : ∀ k, (Algebra.TensorProduct.basis ℂ⸨X⸩ e).repr (φ a) k ∈ expansion.range := by
    intro k
    have h6 : g ((Algebra.TensorProduct.basis ℂ⸨X⸩ e).repr (φ a) k) ∈ S := by
      rw [descend e ψ q h1 g (φ a) k]
      exact sum_mem fun i _ => mul_mem (h3 k i) (h4 i)
    have h7 := (hSmem (ph N hN ((Algebra.TensorProduct.basis ℂ⸨X⸩ e).repr (φ a) k))).1 h6
    rw [mem_range]
    refine (h7.preimage (hinj.injOn)).subset fun n hn => ?_
    rw [Set.mem_preimage, HahnSeries.mem_support, ph_coeff_mul]
    exact hn
  choose r hr using h5
  refine ⟨∑ k, r k • e k, ?_⟩
  rw [← (Algebra.TensorProduct.basis ℂ⸨X⸩ e).sum_repr (φ a), TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hr k, Algebra.TensorProduct.basis_apply, TensorProduct.tmul_smul]
  exact algebraMap_smul ℂ⸨X⸩ (r k) _

theorem lift_through {R A B C : Type} [CommSemiring R] [Semiring A] [Semiring B] [Semiring C]
    [Algebra R A] [Algebra R B] [Algebra R C] (i : B →ₐ[R] C) (hi : Function.Injective i)
    (φ : A →ₐ[R] C) (h : ∀ a, ∃ b, φ a = i b) : ∃ ψ : A →ₐ[R] B, ∀ a, i (ψ a) = φ a := by
  choose f hf using h
  exact ⟨
    { toFun := f
      map_one' := hi (by rw [← hf, map_one, map_one])
      map_zero' := hi (by rw [← hf, map_zero, map_zero])
      map_add' := fun x y => hi (by rw [← hf, map_add, map_add, hf, hf])
      map_mul' := fun x y => hi (by rw [← hf, map_mul, map_mul, hf, hf])
      commutes' := fun r => hi (by rw [← hf, AlgHom.commutes, AlgHom.commutes]) },
    fun a => (hf a).symm⟩

theorem full {A B : Type} [CommRing A] [Algebra ℂ[T;T⁻¹] A] [Module.Finite ℂ[T;T⁻¹] A]
    [Algebra.Etale ℂ[T;T⁻¹] A] [CommRing B] [Algebra ℂ[T;T⁻¹] B] [Module.Finite ℂ[T;T⁻¹] B]
    [Algebra.Etale ℂ[T;T⁻¹] B]
    (φ : ℂ⸨X⸩ ⊗[ℂ[T;T⁻¹]] A →ₐ[ℂ⸨X⸩] ℂ⸨X⸩ ⊗[ℂ[T;T⁻¹]] B) :
    ∃ ψ : A →ₐ[ℂ[T;T⁻¹]] B, Algebra.TensorProduct.map (.id _ _) ψ = φ := by
  let φ' : A →ₐ[ℂ[T;T⁻¹]] ℂ⸨X⸩ ⊗[ℂ[T;T⁻¹]] B :=
    (φ.restrictScalars ℂ[T;T⁻¹]).comp Algebra.TensorProduct.includeRight
  obtain ⟨ψ, hψ⟩ := lift_through (Algebra.TensorProduct.includeRight :
    B →ₐ[ℂ[T;T⁻¹]] ℂ⸨X⸩ ⊗[ℂ[T;T⁻¹]] B) (incl_inj B) φ' (full_aux φ')
  refine ⟨ψ, ?_⟩
  apply Algebra.TensorProduct.ext
  · ext
  · ext a
    exact hψ a

/-! ### Kummer covers -/

theorem rot_ph (N : ℕ) (hN : 0 < N) (z : ℂ) (hz : z ≠ 0) (h : z ^ N = 1) (f : ℂ⸨X⸩) :
    rot z hz (ph N hN f) = ph N hN f := by
  ext n
  rw [rot_coeff]
  by_cases h4 : (N : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := h4
    rw [zpow_mul, zpow_natCast, h, one_zpow, one_mul]
  · rw [ph_coeff_not _ _ _ _ h4, mul_zero]

theorem rot_zpow_coeff (z : ℂ) (hz : z ≠ 0) (i : ℕ) (f : ℂ⸨X⸩) (n : ℤ) :
    (rot (z ^ i) (pow_ne_zero i hz) f).coeff n = z ^ ((i : ℤ) * n) * f.coeff n := by
  rw [rot_coeff, zpow_mul, zpow_natCast]

/-- splitting a Laurent series by the residues of the exponents mod N -/
theorem exists_components (N : ℕ) (hN : 0 < N) (f : ℂ⸨X⸩) :
    ∃ c : Fin N → ℂ⸨X⸩, f = ∑ i : Fin N, ph N hN (c i) *
      (HahnSeries.single (1 : ℤ) (1 : ℂ) : ℂ⸨X⸩) ^ (i : ℕ) := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  refine ⟨fun i => HahnSeries.ofSuppBddBelow (fun k => f.coeff (N * k + i)) ?_, ?_⟩
  · refine ⟨-|f.order| - 1, fun k hk => ?_⟩
    by_contra h
    push Not at h
    apply hk
    apply HahnSeries.coeff_eq_zero_of_lt_order
    have h1 : (i : ℤ) < N := by exact_mod_cast i.2
    have h2 := neg_abs_le f.order
    have h3 := abs_nonneg f.order
    have h4 : k ≤ -|f.order| - 2 := by omega
    have h5 : (N : ℤ) * k ≤ N * (-|f.order| - 2) := mul_le_mul_of_nonneg_left h4 hN'.le
    nlinarith
  · ext n
    rw [HahnSeries.coeff_sum]
    have hr0 := Int.emod_nonneg n hN'.ne'
    have hr1 := Int.emod_lt_of_pos n hN'
    have hdm := Int.mul_ediv_add_emod n N
    have key : ∀ (i : Fin N) (g : ℂ⸨X⸩), (ph N hN g *
        (HahnSeries.single (1 : ℤ) (1 : ℂ) : ℂ⸨X⸩) ^ (i : ℕ)).coeff n
          = (ph N hN g).coeff (n - i) := by
      intro i g
      rw [HahnSeries.single_pow, one_pow]
      have := HahnSeries.coeff_mul_single_add (r := (1 : ℂ)) (x := ph N hN g)
        (a := n - i) (b := (i : ℕ) • (1 : ℤ))
      rw [mul_one] at this
      rw [← this]
      congr 1
      simp
    simp only [key]
    rw [Finset.sum_eq_single (⟨(n % N).toNat, by omega⟩ : Fin N)]
    · have h1 : n - (((⟨(n % N).toNat, by omega⟩ : Fin N) : ℕ) : ℤ) = N * (n / N) := by
        simp only [Int.toNat_of_nonneg hr0]
        omega
      rw [h1, ph_coeff_mul]
      change f.coeff n = f.coeff _
      congr 1
      simp only [Int.toNat_of_nonneg hr0]
      exact hdm.symm
    · intro i _ hi
      apply ph_coeff_not
      rintro ⟨k, hk⟩
      apply hi
      apply Fin.ext
      have h1 : n % N = i := by
        have h2 : n = i + N * k := by omega
        rw [h2, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.2)
      simp only
      omega
    · intro h; exact absurd (Finset.mem_univ _) h

theorem kummer (L : Type) [Field L] [Algebra ℂ⸨X⸩ L] [FiniteDimensional ℂ⸨X⸩ L] :
    ∃ (N : ℕ) (_ : 0 < N) (y : L), y ^ N = algebraMap ℂ⸨X⸩ L (HahnSeries.single 1 1) ∧
      Module.finrank ℂ⸨X⸩ L = N ∧ Algebra.adjoin ℂ⸨X⸩ {y} = ⊤ := by
  classical
  obtain ⟨x, hx⟩ := Field.exists_primitive_element ℂ⸨X⸩ L
  have hxint : IsIntegral ℂ⸨X⸩ x := Algebra.IsIntegral.isIntegral x
  have hadj : Algebra.adjoin ℂ⸨X⸩ {x} = ⊤ := by
    have := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hxint.isAlgebraic
    rw [← this, hx]; rfl
  have hex : ∃ N : ℕ, ∃ hN : 0 < N, ∃ ψ : L →+* ℂ⸨X⸩, ψ.comp (algebraMap ℂ⸨X⸩ L) = ph N hN := by
    obtain ⟨N, hN, h⟩ := good_all _ (minpoly ℂ⸨X⸩ x) (minpoly.monic hxint) rfl
    obtain ⟨ρ, hρ⟩ := h.exists_eval_eq_zero (by
      rw [degree_map]
      exact (minpoly.degree_pos hxint).ne')
    rw [eval_map] at hρ
    let u : AdjoinRoot (minpoly ℂ⸨X⸩ x) →+* ℂ⸨X⸩ := AdjoinRoot.lift (ph N hN) ρ hρ
    let w := IntermediateField.adjoinRootEquivAdjoin ℂ⸨X⸩ hxint
    let w' : L ≃ₐ[ℂ⸨X⸩] AdjoinRoot (minpoly ℂ⸨X⸩ x) :=
      (IntermediateField.topEquiv.symm.trans
        (IntermediateField.equivOfEq hx.symm)).trans w.symm
    refine ⟨N, hN, u.comp (w' : L →+* AdjoinRoot (minpoly ℂ⸨X⸩ x)), ?_⟩
    ext1 f
    simp only [RingHom.comp_apply]
    have : (w' : L →+* AdjoinRoot (minpoly ℂ⸨X⸩ x)) (algebraMap ℂ⸨X⸩ L f)
        = AdjoinRoot.of (minpoly ℂ⸨X⸩ x) f := w'.commutes f
    rw [this]
    exact AdjoinRoot.lift_of hρ
  obtain ⟨N, ⟨hN, ψ, hψ⟩, hmin⟩ : ∃ N : ℕ, (∃ hN : 0 < N, ∃ ψ : L →+* ℂ⸨X⸩,
      ψ.comp (algebraMap ℂ⸨X⸩ L) = ph N hN) ∧ ∀ m < N, ¬ (∃ hN : 0 < m, ∃ ψ : L →+* ℂ⸨X⸩,
      ψ.comp (algebraMap ℂ⸨X⸩ L) = ph m hN) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hψ' : ∀ f, ψ (algebraMap ℂ⸨X⸩ L f) = ph N hN f := fun f => by rw [← hψ]; rfl
  -- the conjugates of x
  obtain ⟨z, hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z N := ⟨_, Complex.isPrimitiveRoot_exp N hN.ne'⟩
  have hz0 : z ≠ 0 := hz.ne_zero hN.ne'
  have hsupp : ∀ d : ℕ, 0 < d → d ∣ N → (∀ n, (ψ x).coeff n ≠ 0 → (d : ℤ) ∣ n) → d = 1 := by
    intro d hd hdN hdx
    by_contra hd1
    obtain ⟨M, hM⟩ := hdN
    have hM0 : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hMN : M < N := by
      rw [hM]
      have : 2 ≤ d := by omega
      nlinarith
    apply hmin M hMN
    have hrange : ∀ l, ∃ f, ph d hd f = ψ l := by
      intro l
      have hl : l ∈ Algebra.adjoin ℂ⸨X⸩ {x} := by rw [hadj]; trivial
      induction hl using Algebra.adjoin_induction with
      | mem y hy => rw [Set.mem_singleton_iff.1 hy]; exact exists_ph d hd _ hdx
      | algebraMap r =>
        refine ⟨ph M hM0 r, ?_⟩
        rw [hψ', ← ph_ph' d M N hd hM0 hN hM]; rfl
      | add a b _ _ ha hb =>
        obtain ⟨f, hf⟩ := ha; obtain ⟨f', hf'⟩ := hb
        exact ⟨f + f', by rw [map_add, map_add, hf, hf']⟩
      | mul a b _ _ ha hb =>
        obtain ⟨f, hf⟩ := ha; obtain ⟨f', hf'⟩ := hb
        exact ⟨f * f', by rw [map_mul, map_mul, hf, hf']⟩
    choose v hv using hrange
    have hi : Function.Injective (ph d hd) := (ph d hd).injective
    refine ⟨hM0, { toFun := v, map_one' := ?_, map_zero' := ?_, map_add' := ?_, map_mul' := ?_ }, ?_⟩
    · exact hi (by rw [hv, map_one, map_one])
    · intro a b; exact hi (by rw [hv, map_mul, map_mul, hv, hv])
    · exact hi (by rw [hv, map_zero, map_zero])
    · intro a b; exact hi (by rw [hv, map_add, map_add, hv, hv])
    · ext1 f
      apply hi
      change ph d hd (v (algebraMap ℂ⸨X⸩ L f)) = _
      rw [hv, hψ', ← ph_ph' d M N hd hM0 hN hM]; rfl
  have hdist : ∀ i j : ℕ, i < j → j < N →
      rot (z ^ i) (pow_ne_zero i hz0) (ψ x) ≠ rot (z ^ j) (pow_ne_zero j hz0) (ψ x) := by
    intro i j hij hj heq
    have hk0 : 0 < j - i := by omega
    have hg : N / Nat.gcd N (j - i) = 1 := by
      have hgN := Nat.gcd_dvd_left N (j - i)
      have hgpos : 0 < Nat.gcd N (j - i) := Nat.gcd_pos_of_pos_left _ hN
      refine hsupp _ (Nat.div_pos (Nat.le_of_dvd hN hgN) hgpos) (Nat.div_dvd_of_dvd hgN) ?_
      intro n hn
      have h1 : (rot (z ^ i) (pow_ne_zero i hz0) (ψ x)).coeff n
          = (rot (z ^ j) (pow_ne_zero j hz0) (ψ x)).coeff n := by rw [heq]
      rw [rot_zpow_coeff z hz0, rot_zpow_coeff z hz0] at h1
      have h2 := mul_right_cancel₀ hn h1
      have h3 : z ^ (((j - i : ℕ) : ℤ) * n) = 1 := by
        rw [Nat.cast_sub hij.le, sub_mul, zpow_sub₀ hz0, h2, div_self (zpow_ne_zero _ hz0)]
      rw [hz.zpow_eq_one_iff_dvd] at h3
      have h4 : N ∣ (j - i) * n.natAbs := by
        have := Int.natAbs_dvd_natAbs.2 h3
        simpa [Int.natAbs_mul] using this
      have h5 : (N / Nat.gcd N (j - i)) ∣ n.natAbs := by
        have hco := Nat.coprime_div_gcd_div_gcd hgpos
        refine hco.dvd_of_dvd_mul_left ?_
        have h6 : (Nat.gcd N (j - i)) * (N / Nat.gcd N (j - i)) ∣
            (Nat.gcd N (j - i)) * (((j - i) / Nat.gcd N (j - i)) * n.natAbs) := by
          rw [Nat.mul_div_cancel' hgN, ← mul_assoc,
            Nat.mul_div_cancel' (Nat.gcd_dvd_right N (j - i))]
          exact h4
        exact Nat.dvd_of_mul_dvd_mul_left hgpos h6
      exact Int.natCast_dvd.2 h5
    have hgN := Nat.gcd_dvd_left N (j - i)
    have h7 : Nat.gcd N (j - i) = N := by
      have := Nat.div_mul_cancel hgN
      rw [hg, one_mul] at this
      exact this
    have h8 := Nat.le_of_dvd hk0 (h7 ▸ Nat.gcd_dvd_right N (j - i))
    omega
  have hdeg : N ≤ Module.finrank ℂ⸨X⸩ L := by
    have hP : ((minpoly ℂ⸨X⸩ x).map (ph N hN)) ≠ 0 := ((minpoly.monic hxint).map _).ne_zero
    have h1 : (Finset.image (fun i : ℕ => rot (z ^ i) (pow_ne_zero i hz0) (ψ x))
        (Finset.range N)) ⊆ ((minpoly ℂ⸨X⸩ x).map (ph N hN)).roots.toFinset := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
      rw [Multiset.mem_toFinset, mem_roots hP, IsRoot, eval_map]
      have h2 : ph N hN = ((rot (z ^ i) (pow_ne_zero i hz0)).comp ψ).comp (algebraMap ℂ⸨X⸩ L) := by
        ext1 f
        rw [RingHom.comp_apply, RingHom.comp_apply, hψ', rot_ph]
        rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
      rw [h2]
      have h3 := hom_eval₂ (minpoly ℂ⸨X⸩ x) (algebraMap ℂ⸨X⸩ L)
        ((rot (z ^ i) (pow_ne_zero i hz0)).comp ψ) x
      have h4 : eval₂ (algebraMap ℂ⸨X⸩ L) x (minpoly ℂ⸨X⸩ x) = 0 := minpoly.aeval _ _
      rw [h4, map_zero] at h3
      exact h3.symm
    have h2 := Finset.card_le_card h1
    rw [Finset.card_image_of_injOn, Finset.card_range] at h2
    · calc N ≤ _ := h2
        _ ≤ _ := Multiset.toFinset_card_le _
        _ ≤ _ := card_roots' _
        _ = _ := natDegree_map _
        _ ≤ _ := minpoly.natDegree_le x
    · intro i hi j hj hij
      rw [Finset.coe_range, Set.mem_Iio] at hi hj
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (hdist i j h hj)
      · exact h
      · exact absurd hij.symm (hdist j i h hi)
  -- K_N is spanned by 1, t, ..., t^(N-1)
  let _ : Algebra ℂ⸨X⸩ (FF expansion) := RingHom.toAlgebra (S := FF expansion) (ph N hN)
  let Ψ : L →ₐ[ℂ⸨X⸩] FF expansion :=
    { (ψ : L →+* FF expansion) with commutes' := fun f => hψ' f }
  have hspan : Submodule.span ℂ⸨X⸩ (Set.range fun i : Fin N =>
      (show FF expansion from (HahnSeries.single (1 : ℤ) (1 : ℂ) : ℂ⸨X⸩) ^ (i : ℕ))) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hf := exists_components N hN f
    obtain ⟨c, hc⟩ := hf
    have : f = ∑ i : Fin N, c i •
        (show FF expansion from (HahnSeries.single (1 : ℤ) (1 : ℂ) : ℂ⸨X⸩) ^ (i : ℕ)) := by
      exact hc
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfin : FiniteDimensional ℂ⸨X⸩ (FF expansion) :=
    ⟨(Submodule.fg_def).2 ⟨_, Set.finite_range _, hspan⟩⟩
  have hle : Module.finrank ℂ⸨X⸩ (FF expansion) ≤ N := by
    simpa using finrank_le_of_span_eq_top hspan
  have hinj : Function.Injective Ψ.toLinearMap := ψ.injective
  have hle2 := LinearMap.finrank_le_finrank_of_injective hinj
  have hNeq : Module.finrank ℂ⸨X⸩ L = N := by omega
  have hsurj : Function.Surjective Ψ.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).1 hinj
  obtain ⟨y, hy⟩ := hsurj (show FF expansion from (HahnSeries.single (1 : ℤ) (1 : ℂ) : ℂ⸨X⸩))
  have hy' : ψ y = HahnSeries.single (1 : ℤ) (1 : ℂ) := hy
  refine ⟨N, hN, y, ?_, hNeq, ?_⟩
  · apply ψ.injective
    rw [map_pow, hy', hψ', ph_single, HahnSeries.single_pow]
    simp
  · rw [eq_top_iff]
    intro l _
    obtain ⟨c, hc⟩ := exists_components N hN (ψ l)
    have : l = ∑ i : Fin N, algebraMap ℂ⸨X⸩ L (c i) * y ^ (i : ℕ) := by
      apply ψ.injective
      rw [hc, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hy', hψ']
    rw [this]
    exact sum_mem fun i _ => mul_mem (Subalgebra.algebraMap_mem _ _)
      (pow_mem (Algebra.self_mem_adjoin_singleton _ _) _)

end PF

end

section
open TensorProduct Polynomial
open scoped LaurentPolynomial LaurentSeries
open OMA.S_mo_334720_c2

namespace PF

/-- the Kummer polynomial Y^N - T -/
noncomputable def kp (N : ℕ) : ℂ[T;T⁻¹][X] := X ^ N - C (LaurentPolynomial.T 1)

theorem kp_monic (N : ℕ) (hN : 0 < N) : (kp N).Monic := monic_X_pow_sub_C _ hN.ne'

theorem kp_cond (N : ℕ) (hN : 0 < N) : ∃ p₁ p₂ : ℂ[T;T⁻¹][X], ∃ n : ℕ,
    derivative (kp N) * p₁ + kp N * p₂ = (1 : ℂ[T;T⁻¹][X]) ^ n := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  refine ⟨C (LaurentPolynomial.C ((M + 1 : ℕ) : ℂ)⁻¹ * LaurentPolynomial.T (-1)) * X,
    -C (LaurentPolynomial.T (-1) : ℂ[T;T⁻¹]), 0, ?_⟩
  have h1 : (C (LaurentPolynomial.T (-1)) : ℂ[T;T⁻¹][X]) * C (LaurentPolynomial.T 1) = 1 := by
    rw [← C_mul, ← LaurentPolynomial.T_add]; simp
  have h2 : (C (LaurentPolynomial.C ((M + 1 : ℕ) : ℂ)⁻¹) : ℂ[T;T⁻¹][X])
      * ((M + 1 : ℕ) : ℂ[T;T⁻¹][X]) = 1 := by
    have : ((M + 1 : ℕ) : ℂ[T;T⁻¹][X]) = C (LaurentPolynomial.C ((M + 1 : ℕ) : ℂ)) := by
      rw [map_natCast, map_natCast]
    rw [this, ← C_mul, ← map_mul, inv_mul_cancel₀ hN0, map_one, map_one]
  rw [kp, derivative_sub, derivative_C, derivative_X_pow, pow_zero, C_mul]
  rw [map_natCast, Nat.add_sub_cancel, sub_zero]
  linear_combination (C (LaurentPolynomial.T (-1)) * X ^ (M + 1)) * h2 + h1

theorem kp_etale (N : ℕ) (hN : 0 < N) : Algebra.Etale ℂ[T;T⁻¹] (AdjoinRoot (kp N)) := by
  let P : StandardEtalePair ℂ[T;T⁻¹] := ⟨kp N, kp_monic N hN, 1, kp_cond N hN⟩
  have h1 : Algebra.Etale ℂ[T;T⁻¹] (Localization.Away (AdjoinRoot.mk P.f P.g)) :=
    Algebra.Etale.of_equiv P.equivAwayAdjoinRoot
  have hu : IsUnit (AdjoinRoot.mk P.f P.g) := by
    change IsUnit (AdjoinRoot.mk (kp N) 1)
    rw [map_one]; exact isUnit_one
  let e := IsLocalization.atUnit (AdjoinRoot P.f) (Localization.Away (AdjoinRoot.mk P.f P.g)) _ hu
  exact Algebra.Etale.of_equiv (e.symm.restrictScalars ℂ[T;T⁻¹])

theorem inj_of_surj {K V W : Type} [Field K] [Semiring V] [Algebra K V] [Semiring W] [Algebra K W]
    [Module.Finite K V] [Module.Finite K W] (f : V →ₐ[K] W) (hf : Function.Surjective f)
    (h : Module.finrank K V = Module.finrank K W) : Function.Injective f := by
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup K
  let _ : AddCommGroup W := Module.addCommMonoidToAddCommGroup K
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) h).2 hf

theorem descent_field (L : Type) [Field L] [Algebra ℂ⸨X⸩ L] [FiniteDimensional ℂ⸨X⸩ L] :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ[T;T⁻¹] A) (_ : Module.Finite ℂ[T;T⁻¹] A)
      (_ : Algebra.Etale ℂ[T;T⁻¹] A), Nonempty (ℂ⸨X⸩ ⊗[ℂ[T;T⁻¹]] A ≃ₐ[ℂ⸨X⸩] L) := by
  obtain ⟨N, hN, y, hy, hfr, hadj⟩ := kummer L
  let _ : Algebra ℂ[T;T⁻¹] L := ((algebraMap ℂ⸨X⸩ L).comp (algebraMap ℂ[T;T⁻¹] ℂ⸨X⸩)).toAlgebra
  have : IsScalarTower ℂ[T;T⁻¹] ℂ⸨X⸩ L := .of_algebraMap_eq' rfl
  have hfin : Module.Finite ℂ[T;T⁻¹] (AdjoinRoot (kp N)) := (kp_monic N hN).finite_adjoinRoot
  have hfree : Module.Free ℂ[T;T⁻¹] (AdjoinRoot (kp N)) := (kp_monic N hN).free_adjoinRoot
  refine ⟨AdjoinRoot (kp N), inferInstance, inferInstance, hfin, kp_etale N hN, ?_⟩
  have hroot : eval₂ (Algebra.ofId ℂ[T;T⁻¹] L : ℂ[T;T⁻¹] →+* L) y (kp N) = 0 := by
    rw [kp, eval₂_sub, eval₂_X_pow, eval₂_C, hy, sub_eq_zero]
    change _ = algebraMap ℂ⸨X⸩ L (expansion (LaurentPolynomial.T 1))
    have := expansion_CT 1 1
    rw [map_one, one_mul] at this
    rw [this]
  let f : ℂ⸨X⸩ ⊗[ℂ[T;T⁻¹]] AdjoinRoot (kp N) →ₐ[ℂ⸨X⸩] L :=
    Algebra.TensorProduct.lift (Algebra.ofId ℂ⸨X⸩ L)
      (AdjoinRoot.liftAlgHom (kp N) (Algebra.ofId ℂ[T;T⁻¹] L) y hroot) (fun _ _ => .all _ _)
  have hsurj : Function.Surjective f := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← hadj, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨1 ⊗ₜ AdjoinRoot.root (kp N), by simp [f]⟩
  have hr : Module.finrank ℂ⸨X⸩ (ℂ⸨X⸩ ⊗[ℂ[T;T⁻¹]] AdjoinRoot (kp N)) = Module.finrank ℂ⸨X⸩ L := by
    rw [Module.finrank_baseChange, hfr, (AdjoinRoot.powerBasis' (kp_monic N hN)).finrank,
      AdjoinRoot.powerBasis'_dim, kp, natDegree_X_pow_sub_C]
  have hinj : Function.Injective f := inj_of_surj f hsurj hr
  exact ⟨AlgEquiv.ofBijective f ⟨hinj, hsurj⟩⟩

theorem descent (E : Type) [CommRing E] [Algebra ℂ⸨X⸩ E] [Algebra.Etale ℂ⸨X⸩ E] :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ[T;T⁻¹] A) (_ : Module.Finite ℂ[T;T⁻¹] A)
      (_ : Algebra.Etale ℂ[T;T⁻¹] A), Nonempty (ℂ⸨X⸩ ⊗[ℂ[T;T⁻¹]] A ≃ₐ[ℂ⸨X⸩] E) := by
  classical
  obtain ⟨I, _, L, _, _, w, hL⟩ := (Algebra.Etale.iff_exists_algEquiv_prod ℂ⸨X⸩ E).1 inferInstance
  have := Fintype.ofFinite I
  have hL' := fun i => (hL i).1
  choose A h1 h2 h3 h4 h5 using fun i => descent_field (L i)
  refine ⟨∀ i, A i, inferInstance, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
  exact ((Algebra.TensorProduct.piRight ℂ[T;T⁻¹] ℂ⸨X⸩ ℂ⸨X⸩ A).trans
    (AlgEquiv.piCongrRight fun i => (h5 i).some)).trans w.symm

open CategoryTheory CommAlgCat
open scoped CategoryTheory.PreGaloisCategory

theorem isEquiv : (FiniteEtale.baseChange.{0} ℂ[T;T⁻¹] ℂ⸨X⸩).IsEquivalence where
  faithful := ⟨fun {A B f g} h => by
    have h1 : Algebra.TensorProduct.map (.id ℂ⸨X⸩ ℂ⸨X⸩) f.hom.hom
        = Algebra.TensorProduct.map (.id ℂ⸨X⸩ ℂ⸨X⸩) g.hom.hom :=
      congrArg (fun m => m.hom.hom) h
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    ext a
    apply incl_inj B.obj
    exact DFunLike.congr_fun h1 (1 ⊗ₜ a)⟩
  full := ⟨fun {A B} φ => by
    obtain ⟨ψ, hψ⟩ := full (A := A.obj) (B := B.obj) φ.hom.hom
    refine ⟨ObjectProperty.homMk (CommAlgCat.ofHom ψ), ?_⟩
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    exact hψ⟩
  essSurj := ⟨fun E => by
    obtain ⟨A, _, _, _, _, ⟨e⟩⟩ := descent E.obj
    exact ⟨FiniteEtale.of ℂ[T;T⁻¹] A, ⟨FiniteEtale.isoMk e⟩⟩⟩

theorem homeo (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (O : Type) [Field O]
    [IsAlgClosed O]
    [Algebra R O] [Algebra S O] [IsScalarTower R S O]
    (h : (FiniteEtale.baseChange.{0} R S).IsEquivalence) : IsHomeomorph (piOneMap R S O) := by
  rw [isHomeomorph_iff_continuous_bijective]
  constructor
  · refine continuous_induced_rng.2 (continuous_pi fun A => ?_)
    let α := FiniteEtale.fiberIsoBaseChangeFiber.{0} R O S
    let u : Aut ((FiniteEtale.fiber.{0} S O).obj ((FiniteEtale.baseChange.{0} R S).op.obj A)) →
        Aut ((FiniteEtale.fiber.{0} R O).obj A) := fun τ => α.app A ≪≫ τ ≪≫ (α.app A).symm
    have h1 : (fun σ : PiOne S O => PreGaloisCategory.autEmbedding _ (piOneMap R S O σ) A)
        = u ∘ (fun σ => PreGaloisCategory.autEmbedding _ σ
          ((FiniteEtale.baseChange.{0} R S).op.obj A)) := by
      funext σ
      apply Iso.ext
      simp only [PreGaloisCategory.autEmbedding_apply, piOneMap, u, α]
      rfl
    change Continuous (fun σ : PiOne S O => PreGaloisCategory.autEmbedding _ (piOneMap R S O σ) A)
    rw [h1]
    exact (continuous_of_discreteTopology (f := u)).comp
      ((continuous_apply _).comp continuous_induced_dom)
  · rw [piOneMap, MonoidHom.coe_comp]
    refine (MulEquiv.bijective _).comp ?_
    have hff := Functor.FullyFaithful.ofFullyFaithful
      ((Functor.whiskeringLeft _ _ FintypeCat.{0}).obj (FiniteEtale.baseChange.{0} R S).op)
    exact (hff.autMulEquivOfFullyFaithful (FiniteEtale.fiber.{0} S O)).bijective

end PF

end

theorem OMA.solution : type_of% @OMA.S_mo_334720_c2.main := by
  refine ⟨PF.isEquiv, ?_⟩
  intro O _ _ _ _ _
  exact PF.homeo _ _ O PF.isEquiv
