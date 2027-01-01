import OMAReductions.R_prime_graph_question_integral_group_rings_R1

/-!
# Reduction of the prime graph question to almost simple groups

Counting cyclic words of prime power length gives vanishing of coefficient sums
on elements whose order has a prime factor absent from the order of the unit.
In a minimal counterexample both primes must then divide the order of every
nontrivial normal subgroup. We use characteristic subgroups to show that a
minimal normal subgroup is simple and has trivial centralizer.
-/

-- Credit: @Qwert-ly

namespace OMA.AlmostSimplePrimeGraph

open OMA.S_prime_graph_question_integral_group_rings (augmentation normalizedUnits)

-- The regular representation and Berman–Higman argument are private in R1.
-- We reproduce the needed lemmas here, following @para1lel.

private lemma augmentation_one {G : Type*} [Group G] [Fintype G] :
    augmentation (1 : MonoidAlgebra ℤ G) = 1 := by
  classical
  unfold augmentation
  rw [Finset.sum_eq_single (1 : G)]
  · simp [MonoidAlgebra.one_def]
  · intro g _ hg
    simp [MonoidAlgebra.one_def, Ne.symm hg]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma coeff_mul_eq_sum {G : Type*} [Group G] [Fintype G]
    (x y : MonoidAlgebra ℤ G) (k : G) :
    (x * y).coeff k = ∑ h : G, x.coeff h * y.coeff (h⁻¹ * k) := by
  classical
  induction x using MonoidAlgebra.induction_on with
  | of a =>
    induction y using MonoidAlgebra.induction_on with
    | of b =>
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul]
      rw [Finset.sum_eq_single a]
      · simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, ↓reduceIte, one_mul]
        have hiff : a * b = k ↔ b = a⁻¹ * k :=
          ⟨fun h => by rw [← h, inv_mul_cancel_left], fun h => by rw [h, mul_inv_cancel_left]⟩
        by_cases hab : a * b = k
        · rw [if_pos hab, if_pos (hiff.mp hab)]
        · rw [if_neg hab, if_neg (fun h => hab (hiff.mpr h))]
      · intro h _ hha
        simp [MonoidAlgebra.coeff_single, hha]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    | add y1 y2 ih1 ih2 =>
      rw [mul_add]
      change (MonoidAlgebra.of ℤ G a * y1).coeff k + (MonoidAlgebra.of ℤ G a * y2).coeff k = _
      rw [ih1, ih2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
    | smul r y ih =>
      rw [mul_smul_comm]
      change r * (MonoidAlgebra.of ℤ G a * y).coeff k = _
      rw [ih, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      change r * ((MonoidAlgebra.of ℤ G a).coeff h * y.coeff (h⁻¹ * k)) =
        (MonoidAlgebra.of ℤ G a).coeff h * (r * y.coeff (h⁻¹ * k))
      ring
  | add x1 x2 ih1 ih2 =>
    rw [add_mul]
    change (x1 * y).coeff k + (x2 * y).coeff k = _
    rw [ih1, ih2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
  | smul r x ih =>
    rw [smul_mul_assoc]
    change r * (x * y).coeff k = _
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    change r * (x.coeff h * y.coeff (h⁻¹ * k)) = (r * x.coeff h) * y.coeff (h⁻¹ * k)
    ring

private lemma augmentation_mul {G : Type*} [Group G] [Fintype G]
    (x y : MonoidAlgebra ℤ G) :
    augmentation (x * y) = augmentation x * augmentation y := by
  classical
  unfold augmentation
  simp_rw [coeff_mul_eq_sum]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ (fun _ => rfl)

private lemma augmentation_pow {G : Type*} [Group G] [Fintype G]
    (x : MonoidAlgebra ℤ G) (k : ℕ) :
    augmentation (x ^ k) = (augmentation x) ^ k := by
  induction k with
  | zero => simp [augmentation_one]
  | succ k ih => rw [pow_succ, pow_succ, augmentation_mul, ih]

private noncomputable def regL {G : Type} [Group G] [Fintype G]
    (x : MonoidAlgebra ℤ G) : Module.End ℂ (G → ℂ) where
  toFun f g := ∑ h : G, (x.coeff h : ℂ) * f (h⁻¹ * g)
  map_add' f1 f2 := by
    funext g
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext g
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring

private lemma regL_one {G : Type} [Group G] [Fintype G] :
    regL (1 : MonoidAlgebra ℤ G) = 1 := by
  classical
  apply LinearMap.ext
  intro f
  funext g
  change (∑ h : G, ((1 : MonoidAlgebra ℤ G).coeff h : ℂ) * f (h⁻¹ * g)) = f g
  rw [Finset.sum_eq_single (1 : G)]
  · simp [MonoidAlgebra.one_def]
  · intro h _ hh
    simp [MonoidAlgebra.one_def, Ne.symm hh]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma regL_mul {G : Type} [Group G] [Fintype G]
    (x y : MonoidAlgebra ℤ G) :
    regL (x * y) = regL x * regL y := by
  classical
  apply LinearMap.ext
  intro f
  funext g
  change (∑ k : G, ((x * y).coeff k : ℂ) * f (k⁻¹ * g)) =
    ∑ h1 : G, (x.coeff h1 : ℂ) * ∑ h2 : G, (y.coeff h2 : ℂ) * f (h2⁻¹ * (h1⁻¹ * g))
  have hmul : ∀ k : G, ((x * y).coeff k : ℂ) =
      ∑ h1 : G, (x.coeff h1 : ℂ) * (y.coeff (h1⁻¹ * k) : ℂ) := by
    intro k
    rw [coeff_mul_eq_sum]
    push_cast; rfl
  simp_rw [hmul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun h1 _ => ?_)
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h1⁻¹) _ _ (fun k => ?_)
  rw [mul_assoc]
  congr 1
  change (y.coeff (h1⁻¹ * k) : ℂ) * f (k⁻¹ * g) =
    (y.coeff (h1⁻¹ * k) : ℂ) * f ((h1⁻¹ * k)⁻¹ * (h1⁻¹ * g))
  congr 2
  rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

private lemma regL_pow {G : Type} [Group G] [Fintype G]
    (x : MonoidAlgebra ℤ G) (k : ℕ) :
    regL (x ^ k) = (regL x) ^ k := by
  induction k with
  | zero => simp [regL_one]
  | succ k ih => rw [pow_succ, pow_succ, regL_mul, ih]

private lemma trace_regL {G : Type} [Group G] [Fintype G]
    (x : MonoidAlgebra ℤ G) :
    LinearMap.trace ℂ (G → ℂ) (regL x) = (Fintype.card G : ℂ) * (x.coeff 1 : ℂ) := by
  classical
  let b := Pi.basisFun ℂ G
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply]
  have hdiag : ∀ g : G, (LinearMap.toMatrix b b (regL x)) g g = (x.coeff 1 : ℂ) := by
    intro g
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    change (∑ h : G, (x.coeff h : ℂ) * (Pi.single g (1 : ℂ) : G → ℂ) (h⁻¹ * g)) = (x.coeff 1 : ℂ)
    rw [Finset.sum_eq_single (1 : G)]
    · simp
    · intro h _ hh
      have hne : h⁻¹ * g ≠ g := by
        intro heq
        have : h⁻¹ = 1 := mul_right_cancel (heq.trans (one_mul g).symm)
        exact hh (inv_eq_one.mp this)
      simp [Pi.single_eq_of_ne hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  simp_rw [hdiag]
  simp

private lemma trace_idempotent {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P : Module.End ℂ V) (hP : P * P = P) :
    LinearMap.trace ℂ V P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  classical
  have hcompl : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
    constructor
    · rw [disjoint_iff]
      ext v
      simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · rintro ⟨⟨w, rfl⟩, hPw⟩
        have hPw' : P (P w) = P w := LinearMap.congr_fun hP w
        rw [← hPw', hPw]
      · rintro rfl
        exact ⟨⟨0, map_zero P⟩, map_zero P⟩
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hv : v = P v + (v - P v) := by abel
      rw [hv]
      refine Submodule.add_mem_sup ⟨v, rfl⟩ ?_
      rw [LinearMap.mem_ker, map_sub]
      have hPv : P (P v) = P v := LinearMap.congr_fun hP v
      rw [hPv, sub_self]
  let e : (↥(LinearMap.range P) × ↥(LinearMap.ker P)) ≃ₗ[ℂ] V :=
    Submodule.prodEquivOfIsCompl (LinearMap.range P) (LinearMap.ker P) hcompl
  let b1 := Module.Basis.ofVectorSpace ℂ (LinearMap.range P)
  let b2 := Module.Basis.ofVectorSpace ℂ (LinearMap.ker P)
  let b := (b1.prod b2).map e
  have : Fintype (Module.Basis.ofVectorSpaceIndex ℂ (LinearMap.range P)) :=
    FiniteDimensional.fintypeBasisIndex b1
  have : Fintype (Module.Basis.ofVectorSpaceIndex ℂ (LinearMap.ker P)) :=
    FiniteDimensional.fintypeBasisIndex b2
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_sum_type]
  have h1 : ∀ i, (LinearMap.toMatrix b b P) (Sum.inl i) (Sum.inl i) = 1 := by
    intro i
    rw [LinearMap.toMatrix_apply]
    have hb : b (Sum.inl i) = (b1 i : V) := by
      simp [b, e, Module.Basis.prod_apply]
    have hPb : P (b (Sum.inl i)) = b (Sum.inl i) := by
      rw [hb]
      obtain ⟨w, hw⟩ := (b1 i).property
      rw [← hw]
      exact LinearMap.congr_fun hP w
    rw [hPb, b.repr_self, Finsupp.single_eq_same]
  have h2 : ∀ j, (LinearMap.toMatrix b b P) (Sum.inr j) (Sum.inr j) = 0 := by
    intro j
    rw [LinearMap.toMatrix_apply]
    have hb : b (Sum.inr j) = (b2 j : V) := by
      simp [b, e, Module.Basis.prod_apply]
    have hPb : P (b (Sum.inr j)) = 0 := by
      rw [hb]
      exact (b2 j).property
    rw [hPb, map_zero, Finsupp.zero_apply]
  simp_rw [h1, h2]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_zero, add_zero]
  rw [Module.finrank_eq_card_basis b1]

private lemma rootOfUnity_sum {m k : ℕ} (hm : 0 < m) (hk : k < m) :
    (∑ j : Fin m, Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (m : ℂ)))) =
      if k = 0 then (m : ℂ) else 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · rw [if_neg hk0]
    let ζ : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)))
    have hterm : ∀ j : Fin m,
        Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (m : ℂ))) = ζ ^ (j : ℕ) := by
      intro j
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun j => ζ ^ j)]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hne0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
      have hrat : -((k : ℂ) / (m : ℂ)) = (n : ℂ) := by
        apply mul_right_cancel₀ hne0
        have : -((k : ℂ) / (m : ℂ)) * (2 * Real.pi * Complex.I) =
            -(2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) := by ring
        rw [this, hn]
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul : -(k : ℂ) = (n : ℂ) * (m : ℂ) := by
        have := congrArg (· * (m : ℂ)) hrat
        field_simp [hm_ne] at this
        rw [mul_comm] at this
        exact this
      have hre := congrArg Complex.re hmul
      simp only [Complex.neg_re, Complex.natCast_re, Complex.mul_re, Complex.intCast_re,
        Complex.intCast_im, Complex.natCast_im, mul_zero, sub_zero] at hre
      have hint : -(k : ℤ) = n * (m : ℤ) := by
        have : ((-(k : ℤ) : ℤ) : ℝ) = ((n * (m : ℤ) : ℤ) : ℝ) := by push_cast; exact hre
        exact_mod_cast this
      have hdvd : (m : ℤ) ∣ (k : ℤ) := ⟨-n, by linarith⟩
      have hdvdN : m ∣ k := Int.ofNat_dvd.mp hdvd
      have hk_ge : m ≤ k := Nat.le_of_dvd (by omega) hdvdN
      omega
    rw [geom_sum_eq hζ_ne]
    have hζm : ζ ^ m = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : (m : ℂ) * -(2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) =
          ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hm_ne]
      rw [heq, Complex.exp_int_mul_two_pi_mul_I]
    rw [hζm, sub_self, zero_div]

private lemma berman_higman {G : Type} [Group G] [Fintype G]
    {u : (MonoidAlgebra ℤ G)ˣ} (hu : u ∈ normalizedUnits G) (hord : 1 < orderOf u) :
    (u : MonoidAlgebra ℤ G).coeff 1 = 0 := by
  classical
  set m := orderOf u
  have hm_pos : 0 < m := by omega
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let T : Module.End ℂ (G → ℂ) := regL (u : MonoidAlgebra ℤ G)
  have hTm : T ^ m = 1 := by
    rw [← regL_pow]
    have hum : (u : MonoidAlgebra ℤ G) ^ m = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    rw [hum, regL_one]
  let ω : Fin m → ℂ := fun j => Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ))
  have hω_pow_m : ∀ j : Fin m, (ω j) ^ m = 1 := by
    intro j
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have heq : (m : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ)) =
        (j : ℕ) * (2 * Real.pi * Complex.I) := by field_simp [hm_ne]
    rw [heq, Complex.exp_nat_mul_two_pi_mul_I]
  have hω_inv_pow : ∀ (j : Fin m) (k : ℕ),
      (ω j)⁻¹ ^ k = Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (m : ℂ))) := by
    intro j k
    dsimp only [ω]
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1; ring
  have hω_ne : ∀ j : Fin m, ω j ≠ 0 := fun j => Complex.exp_ne_zero _
  let P : Fin m → Module.End ℂ (G → ℂ) := fun j =>
    (m : ℂ)⁻¹ • ∑ k ∈ Finset.range m, ((ω j)⁻¹ ^ k) • (T ^ k)
  have hsum_P : ∑ j : Fin m, P j = 1 := by
    dsimp only [P]
    rw [← Finset.smul_sum, Finset.sum_comm]
    have hinner : ∀ k ∈ Finset.range m,
        (∑ j : Fin m, ((ω j)⁻¹ ^ k) • (T ^ k)) =
          (if k = 0 then (m : ℂ) else 0) • (T ^ k) := by
      intro k hk
      rw [← Finset.sum_smul]
      congr 1
      simp_rw [hω_inv_pow]
      exact rootOfUnity_sum hm_pos (Finset.mem_range.mp hk)
    rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single 0]
    · simp [hm_ne]
    · intro k _ hk0; simp [hk0]
    · intro hnot; exact absurd (Finset.mem_range.mpr hm_pos) hnot
  have hT_mul_P : ∀ j : Fin m, T * P j = (ω j) • P j := by
    intro j
    dsimp only [P]
    rw [mul_smul_comm, smul_comm]
    congr 1
    rw [Finset.mul_sum, Finset.smul_sum]
    have hshift : ∑ k ∈ Finset.range m, T * (((ω j)⁻¹ ^ k) • T ^ k) =
        ∑ k ∈ Finset.range m, ((ω j)⁻¹ ^ k) • T ^ (k + 1) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [mul_smul_comm, ← pow_succ']
    rw [hshift]
    have hsplit : ∑ k ∈ Finset.range m, ((ω j)⁻¹ ^ k) • T ^ (k + 1) =
        (∑ k ∈ Finset.range (m - 1), ((ω j)⁻¹ ^ k) • T ^ (k + 1)) +
        ((ω j)⁻¹ ^ (m - 1)) • T ^ m := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ]
      rw [show m - 1 + 1 = m by omega]
    have hrhs : ∑ k ∈ Finset.range m, ω j • (((ω j)⁻¹ ^ k) • T ^ k) =
        (ω j) • (1 : Module.End ℂ (G → ℂ)) +
        ∑ k ∈ Finset.range (m - 1), ω j • (((ω j)⁻¹ ^ (k + 1)) • T ^ (k + 1)) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ']
      simp [add_comm]
    rw [hsplit, hrhs, hTm, add_comm]
    congr 1
    · congr 1
      rw [inv_pow, inv_eq_iff_eq_inv]
      have hmul : (ω j) ^ (m - 1) * ω j = 1 := by
        rw [← pow_succ, show m - 1 + 1 = m by omega, hω_pow_m]
      exact eq_inv_of_mul_eq_one_left hmul
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [smul_smul]
      congr 1
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ (hω_ne j), one_mul]
  have hT_pow_mul_P : ∀ (j : Fin m) (k : ℕ), T ^ k * P j = (ω j ^ k) • P j := by
    intro j k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, hT_mul_P, smul_smul, ← pow_succ]
  have hP_idem : ∀ j : Fin m, P j * P j = P j := by
    intro j
    conv_lhs => unfold P
    rw [smul_mul_assoc, Finset.sum_mul]
    have hterm : ∀ k ∈ Finset.range m, (((ω j)⁻¹ ^ k) • T ^ k) * P j = P j := by
      intro k _
      rw [smul_mul_assoc, hT_pow_mul_P, smul_smul, ← mul_pow,
        inv_mul_cancel₀ (hω_ne j), one_pow, one_smul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℂ m (P j), smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
  -- Decompose T = ∑ j, ω j • P j and take trace
  have hT_decomp : T = ∑ j : Fin m, (ω j) • P j := by
    calc T = T * 1 := (mul_one T).symm
      _ = T * ∑ j : Fin m, P j := by rw [hsum_P]
      _ = ∑ j : Fin m, T * P j := Finset.mul_sum _ _ _
      _ = ∑ j : Fin m, (ω j) • P j := Finset.sum_congr rfl (fun j _ => hT_mul_P j)
  let d : Fin m → ℕ := fun j => Module.finrank ℂ (LinearMap.range (P j))
  have hsum_d : ∑ j : Fin m, d j = Fintype.card G := by
    have htr := congrArg (LinearMap.trace ℂ (G → ℂ)) hsum_P
    rw [map_sum, LinearMap.trace_one, Module.finrank_pi] at htr
    simp_rw [trace_idempotent _ (hP_idem _)] at htr
    exact_mod_cast htr
  have htr_T : (Fintype.card G : ℂ) * ((u : MonoidAlgebra ℤ G).coeff 1 : ℂ) =
      ∑ j : Fin m, (d j : ℂ) * ω j := by
    have h1 := trace_regL (u : MonoidAlgebra ℤ G)
    change LinearMap.trace ℂ (G → ℂ) T = _ at h1
    rw [← h1, hT_decomp, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul, trace_idempotent _ (hP_idem j), smul_eq_mul, mul_comm]
  have hre_T : (Fintype.card G : ℝ) * ((u : MonoidAlgebra ℤ G).coeff 1 : ℝ) =
      ∑ j : Fin m, (d j : ℝ) * (ω j).re := by
    have := congrArg Complex.re htr_T
    simpa [Complex.mul_re] using this
  have hω_re : ∀ j : Fin m, (ω j).re = Real.cos (2 * Real.pi * (j : ℝ) / (m : ℝ)) := by
    intro j
    dsimp only [ω]
    have heq : 2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ) =
        ((2 * Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.exp_ofReal_mul_I_re]
  have hcard_pos : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Bound |u.coeff 1| ≤ 1
  have habs_le : |((u : MonoidAlgebra ℤ G).coeff 1 : ℝ)| ≤ 1 := by
    have h1 : |(Fintype.card G : ℝ) * ((u : MonoidAlgebra ℤ G).coeff 1 : ℝ)| ≤
        (Fintype.card G : ℝ) := by
      rw [hre_T]
      calc |∑ j : Fin m, (d j : ℝ) * (ω j).re|
          ≤ ∑ j : Fin m, |(d j : ℝ) * (ω j).re| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin m, (d j : ℝ) * 1 := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hω_re]
              exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Nat.cast_nonneg _)
        _ = (Fintype.card G : ℝ) := by
              simp only [mul_one]
              exact_mod_cast hsum_d
    rw [abs_mul, abs_of_pos hcard_pos] at h1
    nlinarith
  have hc_cases : (u : MonoidAlgebra ℤ G).coeff 1 = -1 ∨
      (u : MonoidAlgebra ℤ G).coeff 1 = 0 ∨
      (u : MonoidAlgebra ℤ G).coeff 1 = 1 := by
    have hle1 : |(u : MonoidAlgebra ℤ G).coeff 1| ≤ 1 := by exact_mod_cast habs_le
    rw [abs_le] at hle1
    omega
  rcases hc_cases with hc_neg | hc_zero | hc_pos
  · -- Case u.coeff 1 = -1: forces T = -1, so u = -1, contradicting augmentation u = 1
    exfalso
    have hsum0 : ∑ j : Fin m, (d j : ℝ) * (1 + (ω j).re) = 0 := by
      have hd_real : ∑ j : Fin m, (d j : ℝ) = (Fintype.card G : ℝ) := by exact_mod_cast hsum_d
      calc ∑ j : Fin m, (d j : ℝ) * (1 + (ω j).re)
          = (∑ j : Fin m, (d j : ℝ)) + ∑ j : Fin m, (d j : ℝ) * (ω j).re := by
              simp only [mul_add, mul_one, Finset.sum_add_distrib]
        _ = (Fintype.card G : ℝ) + (Fintype.card G : ℝ) *
            ((u : MonoidAlgebra ℤ G).coeff 1 : ℝ) := by
              rw [hd_real, ← hre_T]
        _ = 0 := by rw [hc_neg]; push_cast; ring
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ (d j : ℝ) * (1 + (ω j).re) := by
      intro j _
      apply mul_nonneg (Nat.cast_nonneg _)
      rw [hω_re]; linarith [Real.neg_one_le_cos (2 * Real.pi * (j : ℝ) / (m : ℝ))]
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0
    have hT_neg : T = -1 := by
      have hPj : ∀ j : Fin m, (ω j) • P j = -P j := by
        intro j
        by_cases hdj : d j = 0
        · have hbot : LinearMap.range (P j) = ⊥ :=
            Submodule.finrank_eq_zero.mp hdj
          have hP0 : P j = 0 := LinearMap.range_eq_bot.mp hbot
          simp [hP0]
        · have hzero := hall0 j (Finset.mem_univ j)
          have hre_neg : (ω j).re = -1 := by
            have hdj_pos : (0 : ℝ) < (d j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdj)
            nlinarith
          have hnorm : ‖ω j‖ = 1 := by
            dsimp only [ω]
            have heq : 2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ) =
                ((2 * Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [heq, Complex.norm_exp_ofReal_mul_I]
          have him0 : (ω j).im = 0 := by
            have hsq := Complex.normSq_eq_norm_sq (ω j)
            rw [Complex.normSq_apply, hnorm, hre_neg] at hsq
            nlinarith
          have hω_neg : ω j = -1 := Complex.ext hre_neg (by simpa using him0)
          rw [hω_neg]
          module
      rw [hT_decomp]
      simp_rw [hPj]
      rw [Finset.sum_neg_distrib, hsum_P]
    have hu_coeff : ∀ g : G, (u : MonoidAlgebra ℤ G).coeff g = if g = 1 then -1 else 0 := by
      intro g
      have hfun := congrArg
        (fun L : Module.End ℂ (G → ℂ) => L (Pi.single 1 (1 : ℂ) : G → ℂ) g) hT_neg
      have hlhs : T (Pi.single 1 (1 : ℂ) : G → ℂ) g = ((u : MonoidAlgebra ℤ G).coeff g : ℂ) := by
        change (∑ h : G, ((u : MonoidAlgebra ℤ G).coeff h : ℂ) *
          (Pi.single 1 (1 : ℂ) : G → ℂ) (h⁻¹ * g)) = _
        rw [Finset.sum_eq_single g]
        · simp
        · intro h _ hhg
          have hne : h⁻¹ * g ≠ 1 := by
            intro heq
            exact hhg (inv_mul_eq_one.mp heq)
          simp [Pi.single_eq_of_ne hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hlhs] at hfun
      change ((u : MonoidAlgebra ℤ G).coeff g : ℂ) = -((Pi.single 1 (1 : ℂ) : G → ℂ) g) at hfun
      by_cases hg1 : g = 1
      · subst hg1; simp at hfun; rw [if_pos rfl]; exact_mod_cast hfun
      · simp [hg1] at hfun; rw [if_neg hg1]; exact_mod_cast hfun
    have haug : augmentation (u : MonoidAlgebra ℤ G) = -1 := by
      unfold augmentation
      simp_rw [hu_coeff]
      rw [Finset.sum_eq_single (1 : G)]
      · simp
      · intro g _ hg; simp [hg]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have haug1 : augmentation (u : MonoidAlgebra ℤ G) = 1 := hu
    omega
  · exact hc_zero
  · -- Case u.coeff 1 = 1: forces T = 1, so u = 1, contradicting 1 < orderOf u
    exfalso
    have hsum0 : ∑ j : Fin m, (d j : ℝ) * (1 - (ω j).re) = 0 := by
      have hd_real : ∑ j : Fin m, (d j : ℝ) = (Fintype.card G : ℝ) := by exact_mod_cast hsum_d
      calc ∑ j : Fin m, (d j : ℝ) * (1 - (ω j).re)
          = (∑ j : Fin m, (d j : ℝ)) - ∑ j : Fin m, (d j : ℝ) * (ω j).re := by
              simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
        _ = (Fintype.card G : ℝ) - (Fintype.card G : ℝ) *
            ((u : MonoidAlgebra ℤ G).coeff 1 : ℝ) := by
              rw [hd_real, ← hre_T]
        _ = 0 := by rw [hc_pos]; push_cast; ring
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ (d j : ℝ) * (1 - (ω j).re) := by
      intro j _
      apply mul_nonneg (Nat.cast_nonneg _)
      rw [hω_re]; linarith [Real.cos_le_one (2 * Real.pi * (j : ℝ) / (m : ℝ))]
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0
    have hT_one : T = 1 := by
      have hPj : ∀ j : Fin m, (ω j) • P j = P j := by
        intro j
        by_cases hdj : d j = 0
        · have hbot : LinearMap.range (P j) = ⊥ := Submodule.finrank_eq_zero.mp hdj
          have hP0 : P j = 0 := LinearMap.range_eq_bot.mp hbot
          simp [hP0]
        · have hzero := hall0 j (Finset.mem_univ j)
          have hre_one : (ω j).re = 1 := by
            have hdj_pos : (0 : ℝ) < (d j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdj)
            nlinarith
          have hnorm : ‖ω j‖ = 1 := by
            dsimp only [ω]
            have heq : 2 * Real.pi * Complex.I * (j : ℂ) / (m : ℂ) =
                ((2 * Real.pi * (j : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [heq, Complex.norm_exp_ofReal_mul_I]
          have him0 : (ω j).im = 0 := by
            have hsq := Complex.normSq_eq_norm_sq (ω j)
            rw [Complex.normSq_apply, hnorm, hre_one] at hsq
            nlinarith
          have hω_one : ω j = 1 := Complex.ext hre_one him0
          rw [hω_one, one_smul]
      rw [hT_decomp]
      simp_rw [hPj]
      exact hsum_P
    have hu_one : (u : MonoidAlgebra ℤ G) = 1 := by
      ext g
      have hfun := congrArg
        (fun L : Module.End ℂ (G → ℂ) => L (Pi.single 1 (1 : ℂ) : G → ℂ) g) hT_one
      have hlhs : T (Pi.single 1 (1 : ℂ) : G → ℂ) g = ((u : MonoidAlgebra ℤ G).coeff g : ℂ) := by
        change (∑ h : G, ((u : MonoidAlgebra ℤ G).coeff h : ℂ) *
          (Pi.single 1 (1 : ℂ) : G → ℂ) (h⁻¹ * g)) = _
        rw [Finset.sum_eq_single g]
        · simp
        · intro h _ hhg
          have hne : h⁻¹ * g ≠ 1 := fun heq => hhg (inv_mul_eq_one.mp heq)
          simp [Pi.single_eq_of_ne hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hlhs] at hfun
      change ((u : MonoidAlgebra ℤ G).coeff g : ℂ) = (Pi.single 1 (1 : ℂ) : G → ℂ) g at hfun
      by_cases hg1 : g = 1
      · subst hg1
        simp only [Pi.single_eq_same] at hfun
        have h1 : (u : MonoidAlgebra ℤ G).coeff 1 = 1 := by exact_mod_cast hfun
        simpa [MonoidAlgebra.one_def] using h1
      · simp only [Pi.single_eq_of_ne hg1] at hfun
        have h0 : (u : MonoidAlgebra ℤ G).coeff g = 0 := by exact_mod_cast hfun
        simpa [MonoidAlgebra.one_def, Ne.symm hg1] using h0
    have hu_eq1 : u = 1 := Units.ext hu_one
    have hm1 : m = 1 := by
      change orderOf u = 1
      rw [hu_eq1, orderOf_one]
    omega

private lemma higman_order_dvd_card {G : Type} [Group G] [Fintype G]
    {u : (MonoidAlgebra ℤ G)ˣ} (hu : u ∈ normalizedUnits G) (hord : 0 < orderOf u) :
    orderOf u ∣ Fintype.card G := by
  classical
  set m := orderOf u
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let T : Module.End ℂ (G → ℂ) := regL (u : MonoidAlgebra ℤ G)
  have hTm : T ^ m = 1 := by
    rw [← regL_pow]
    have hum : (u : MonoidAlgebra ℤ G) ^ m = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    rw [hum, regL_one]
  let P0 : Module.End ℂ (G → ℂ) := (m : ℂ)⁻¹ • ∑ k ∈ Finset.range m, T ^ k
  have hT_P0 : T * P0 = P0 := by
    dsimp only [P0]
    rw [mul_smul_comm, Finset.mul_sum]
    congr 1
    have hshift : ∑ k ∈ Finset.range m, T * T ^ k = ∑ k ∈ Finset.range m, T ^ (k + 1) :=
      Finset.sum_congr rfl (fun k _ => (pow_succ' T k).symm)
    rw [hshift]
    conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ, show m - 1 + 1 = m by omega, hTm]
    conv_rhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ']
    simp [add_comm]
  have hTk_P0 : ∀ k : ℕ, T ^ k * P0 = P0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, ih, hT_P0]
  have hP0_idem : P0 * P0 = P0 := by
    change ((m : ℂ)⁻¹ • ∑ k ∈ Finset.range m, T ^ k) * P0 = P0
    rw [smul_mul_assoc, Finset.sum_mul]
    simp_rw [hTk_P0]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ m P0,
        smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
  have htr1 : LinearMap.trace ℂ (G → ℂ) P0 = (Module.finrank ℂ (LinearMap.range P0) : ℂ) :=
    trace_idempotent P0 hP0_idem
  have htr2 : LinearMap.trace ℂ (G → ℂ) P0 = (m : ℂ)⁻¹ * (Fintype.card G : ℂ) := by
    dsimp only [P0]
    rw [map_smul, map_sum, smul_eq_mul]
    congr 1
    rw [Finset.sum_eq_single 0]
    · simp only [pow_zero, LinearMap.trace_one, Module.finrank_pi]
    · intro k hk hk0
      have hk_lt : k < m := Finset.mem_range.mp hk
      rw [← regL_pow, trace_regL]
      have huk_mem : u ^ k ∈ normalizedUnits G := by
        change augmentation ((u ^ k : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) = 1
        have hval : ((u ^ k : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) =
            (u : MonoidAlgebra ℤ G) ^ k := Units.val_pow_eq_pow_val u k
        rw [hval, augmentation_pow, hu, one_pow]
      have huk_ord : 1 < orderOf (u ^ k) := by
        have hne1 : u ^ k ≠ 1 := by
          intro h1
          have hdvd : m ∣ k := orderOf_dvd_iff_pow_eq_one.mpr h1
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        have hpos : 0 < orderOf (u ^ k) := by
          rw [orderOf_pos_iff]
          exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hord, by rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]⟩
        have hne_ord1 : orderOf (u ^ k) ≠ 1 := fun h1 => hne1 (orderOf_eq_one_iff.mp h1)
        omega
      have hbh := berman_higman huk_mem huk_ord
      have hval : ((u ^ k : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) =
          (u : MonoidAlgebra ℤ G) ^ k := Units.val_pow_eq_pow_val u k
      rw [hval] at hbh
      simp [hbh]
    · intro hnot; exact absurd (Finset.mem_range.mpr hord) hnot
  have heqC : (m : ℂ) * (Module.finrank ℂ (LinearMap.range P0) : ℂ) = (Fintype.card G : ℂ) := by
    rw [← htr1, htr2, ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
  have heqN : m * Module.finrank ℂ (LinearMap.range P0) = Fintype.card G := by
    exact_mod_cast heqC
  exact ⟨Module.finrank ℂ (LinearMap.range P0), heqN.symm⟩

/-! ### Cyclic words of prime power length -/

open scoped Classical

-- Count fixed points separately on each fiber of the weight.
private lemma weighted_fixed {X Y : Type} [Fintype X] [Fintype Y]
    {p : ℕ} [Fact p.Prime] (k : ℕ) (f : X → X) (hf : ∀ x, f^[p ^ k] x = x)
    (e : Y → X) (he : Function.Injective e)
    (fixed : ∀ x, f x = x ↔ ∃ y, e y = x)
    (w : X → ZMod p) (hw : ∀ x, w (f x) = w x) :
    ∑ x, w x = ∑ y, w (e y) := by
  let v : Y → ZMod p := fun y => w (e y)
  have splitSum {A : Type} [Fintype A] (a : A → ZMod p) :
      ∑ i, a i = ∑ z : ZMod p, ∑ _i : {i // a i = z}, z :=
    (Fintype.sum_fiberwise' a id).symm
  change ∑ x, w x = ∑ y, v y
  rw [splitSum w, splitSum v]
  refine Finset.sum_congr rfl fun z _ => ?_
  let F : Function.End {x // w x = z} :=
    fun x => ⟨f x.val, (hw x.val).trans x.property⟩
  have hF : F ^ p ^ k = 1 := by
    have step (n : ℕ) (x : {x // w x = z}) : (F^[n] x).val = f^[n] x.val := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact congrArg f ih
    change F^[p ^ k] = id
    funext x
    exact Subtype.ext ((step _ x).trans (hf x.val))
  let b : {y // v y = z} → Function.fixedPoints F := fun y =>
    ⟨⟨e y.val, y.property⟩, Subtype.ext ((fixed _).mpr ⟨y.val, rfl⟩)⟩
  have hb : Function.Bijective b := by
    constructor
    · intro y y' h
      exact Subtype.ext (he (congrArg (fun t : Function.fixedPoints F => t.val.val) h))
    · intro x
      have hx : f x.val.val = x.val.val :=
        congrArg Subtype.val (Function.mem_fixedPoints_iff.mp x.property)
      obtain ⟨y, hy⟩ := (fixed _).mp hx
      exact ⟨⟨y, (congrArg w hy).trans x.val.property⟩, Subtype.ext (Subtype.ext hy)⟩
  have hc := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    (Equiv.Perm.card_fixedPoints_modEq hF)
  rw [← Fintype.card_congr (Equiv.ofBijective b hb)] at hc
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]

section Rotation

variable {G : Type}

private def turn {n : ℕ} (a : Fin n → G) (i : Fin n) : G := a (finRotate n i)

private lemma list_turn {n : ℕ} (a : Fin n → G) :
    List.ofFn (turn a) = (List.ofFn a).rotate 1 := by
  cases n with
  | zero => simp
  | succ n =>
    have h (i : Fin n) : turn a i.castSucc = a i.succ :=
      congrArg a (finRotate_of_lt i.isLt)
    rw [List.ofFn_succ' (turn a), List.ofFn_succ, List.rotate_cons_succ,
      List.rotate_zero, List.concat_eq_append]
    rw [show (fun i : Fin n => turn a i.castSucc) = (fun i => a i.succ) from funext h]
    simp only [turn, finRotate_last]

private lemma turn_period {n : ℕ} (a : Fin n → G) : turn^[n] a = a := by
  have h (m : ℕ) : List.ofFn (turn^[m] a) = (List.ofFn a).rotate m := by
    induction m with
    | zero => exact (List.rotate_zero _).symm
    | succ m ih => rw [Function.iterate_succ_apply', list_turn, ih, List.rotate_rotate]
  apply List.ofFn_injective
  rw [h]
  simpa only [List.length_ofFn] using List.rotate_length (List.ofFn a)

private lemma turn_fixed [Nonempty G] {n : ℕ} (a : Fin n → G) :
    turn a = a ↔ ∃ g : G, (fun _ : Fin n => g) = a := by
  constructor
  · intro ha
    have h := list_turn a
    rw [ha] at h
    obtain ⟨g, hg⟩ := List.rotate_one_eq_self_iff_eq_replicate.mp h.symm
    refine ⟨g, List.ofFn_injective ?_⟩
    rw [List.length_ofFn] at hg
    rw [List.ofFn_const, hg]
  · rintro ⟨g, rfl⟩
    rfl

end Rotation

variable {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]

private lemma coeff_words (x : MonoidAlgebra ℤ G) (n : ℕ) (g : G) :
    (x ^ n).coeff g = ∑ a : Fin n → G,
      if (List.ofFn a).prod = g then ∏ i, x.coeff (a i) else 0 := by
  induction n generalizing g with
  | zero =>
    rw [pow_zero, Fintype.sum_unique]
    simp [MonoidAlgebra.one_def, Finsupp.single_apply]
  | succ n ih =>
    rw [pow_succ', coeff_mul_eq_sum]
    simp_rw [ih, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => G) _ _ ?_
    rintro ⟨b, a⟩
    change x.coeff b * (if (List.ofFn a).prod = b⁻¹ * g then
        ∏ i, x.coeff (a i) else 0) =
      if (List.ofFn (Fin.cons b a)).prod = g then
        ∏ i : Fin (n + 1), x.coeff (Fin.cons (α := fun _ => G) b a i) else 0
    have h (w : G) : b * w = g ↔ w = b⁻¹ * g :=
      ⟨fun e => by rw [← e, inv_mul_cancel_left], fun e => by rw [e, mul_inv_cancel_left]⟩
    simp only [List.ofFn_cons, List.prod_cons, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, h, mul_ite, mul_zero]

omit [Fintype G] in
private lemma turn_prod {n : ℕ} (a : Fin n → G) :
    (List.ofFn (turn a)).prod = 1 ↔ (List.ofFn a).prod = 1 := by
  rw [list_turn]
  cases n with
  | zero => simp
  | succ n =>
    rw [List.ofFn_succ, List.rotate_cons_succ, List.rotate_zero, List.prod_append,
      List.prod_singleton, List.prod_cons, mul_eq_one_comm]

-- This identity only requires the coefficient of the group identity.
private lemma coeff_power (x : MonoidAlgebra ℤ G) {p : ℕ} [Fact p.Prime] (k : ℕ) :
    ((x ^ (p ^ k)).coeff 1 : ZMod p) =
      ((∑ g : G, if g ^ (p ^ k) = 1 then x.coeff g else 0 : ℤ) : ZMod p) := by
  let n := p ^ k
  have hn : 0 < n := pow_pos (Fact.out : p.Prime).pos k
  let e : G → Fin n → G := fun g _ => g
  have he : Function.Injective e := fun _ _ h => congrFun h ⟨0, hn⟩
  let w : (Fin n → G) → ZMod p := fun a =>
    if (List.ofFn a).prod = 1 then ∏ i, (x.coeff (a i) : ZMod p) else 0
  have hw (a : Fin n → G) : w (turn a) = w a := by
    dsimp only [w]
    exact if_congr (turn_prod a) (Fintype.prod_equiv (finRotate n)
      (fun i => (x.coeff (turn a i) : ZMod p))
      (fun i => (x.coeff (a i) : ZMod p)) (fun _ => rfl)) rfl
  have hw' (g : G) : w (e g) =
      if g ^ (p ^ k) = 1 then (x.coeff g : ZMod p) else 0 := by
    simp only [w, e, n, List.ofFn_const, List.prod_replicate, Fin.prod_const,
      ZMod.pow_card_pow]
  have h := weighted_fixed (X := Fin n → G) (p := p) k turn turn_period e he turn_fixed w hw
  simp_rw [hw'] at h
  rw [coeff_words]
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_zero, Int.cast_prod]
  exact h

/-! ### Projection of coefficients and detection of a lost prime -/

private lemma sum_project (φ : G →* H) (x : MonoidAlgebra ℤ G)
    (P : H → Prop) [DecidablePred P] :
    (∑ y : H, if P y then (MonoidAlgebra.mapDomainRingHom ℤ φ x).coeff y else 0) =
      ∑ g : G, if P (φ g) then x.coeff g else 0 := by
  let w : H → ℤ → ℤ := fun y c => if P y then c else 0
  have hz (y : H) : w y 0 = 0 := by simp [w]
  have ha (y : H) (a b : ℤ) : w y (a + b) = w y a + w y b := by
    by_cases h : P y <;> simp [w, h]
  change (∑ y : H, w y (Finsupp.mapDomain φ x.coeff y)) =
    ∑ g : G, w (φ g) (x.coeff g)
  rw [← Finsupp.sum_fintype _ w hz, Finsupp.sum_mapDomain_index hz ha]
  exact Finsupp.sum_fintype _ _ (fun g => hz (φ g))

private noncomputable def project (φ : G →* H) :
    (MonoidAlgebra ℤ G)ˣ →* (MonoidAlgebra ℤ H)ˣ :=
  Units.map (MonoidAlgebra.mapDomainRingHom ℤ φ).toMonoidHom

private lemma normalized_project (φ : G →* H) {u : (MonoidAlgebra ℤ G)ˣ}
    (hu : u ∈ normalizedUnits G) : project φ u ∈ normalizedUnits H := by
  change augmentation (MonoidAlgebra.mapDomainRingHom ℤ φ (u : MonoidAlgebra ℤ G)) = 1
  have h := sum_project φ (u : MonoidAlgebra ℤ G) (fun _ => True)
  simp only [if_true] at h
  exact h.trans hu

private lemma normalized_pow {u : (MonoidAlgebra ℤ G)ˣ} (hu : u ∈ normalizedUnits G)
    (m : ℕ) : u ^ m ∈ normalizedUnits G := by
  change augmentation ((u ^ m : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) = 1
  rw [Units.val_pow_eq_pow_val, augmentation_pow, hu, one_pow]

private lemma projected_power (φ : G →* H) (u : (MonoidAlgebra ℤ G)ˣ)
    {p : ℕ} [Fact p.Prime] (k : ℕ) :
    (((project φ u : MonoidAlgebra ℤ H) ^ (p ^ k)).coeff 1 : ZMod p) =
      ((∑ g : G, if φ g ^ (p ^ k) = 1 then (u : MonoidAlgebra ℤ G).coeff g
        else 0 : ℤ) : ZMod p) := by
  rw [coeff_power]
  exact congrArg (fun z : ℤ => (z : ZMod p))
    (sum_project φ (u : MonoidAlgebra ℤ G) (fun y => y ^ (p ^ k) = 1))

private lemma divisor_cases {d s t : ℕ} (hs : s.Prime) (ht : t.Prime)
    (hd : d ∣ s * t) : d = s * t ∨ d ∣ s ∨ d ∣ t := by
  obtain ⟨c, hc⟩ := hd
  have h : s ∣ d * c := by rw [← hc]; exact dvd_mul_right _ _
  rcases hs.dvd_mul.mp h with hsd | hsc
  · obtain ⟨b, rfl⟩ := hsd
    rw [mul_assoc] at hc
    have ht' : t = b * c := Nat.mul_left_cancel hs.pos hc
    rcases (Nat.dvd_prime ht).mp (show b ∣ t from ⟨c, ht'⟩) with hb | hb
    · exact Or.inr (Or.inl (by rw [hb, mul_one]))
    · exact Or.inl (by rw [hb])
  · obtain ⟨b, rfl⟩ := hsc
    rw [mul_left_comm] at hc
    exact Or.inr (Or.inr ⟨b, Nat.mul_left_cancel hs.pos hc⟩)

private lemma order_other {A : Type} [Group A] {x : A} {s t : ℕ}
    (ht : t.Prime) (ho : orderOf x = s * t) : orderOf (x ^ t) = s := by
  have hd : t ∣ orderOf x := by rw [ho]; exact dvd_mul_left _ _
  rw [orderOf_pow_of_dvd ht.ne_zero hd, ho, Nat.mul_div_cancel _ ht.pos]

/-! ### Divisibility by higher powers via the minimal period -/

open Function in
private lemma orbit_dvd {X : Type} [Fintype X] (f : X → X)
    (hf : ∀ x, x ∈ periodicPts f) (w : X → ℤ) (hw : ∀ x, w (f x) = w x)
    (m : ℕ) (hm : ∀ x, w x ≠ 0 → m ∣ minimalPeriod f x) :
    (m : ℤ) ∣ ∑ x, w x := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := periodicOrbit f)
    (t := Finset.univ.image (periodicOrbit f)) (fun _ h => Finset.mem_image_of_mem _ h)]
  apply Finset.dvd_sum
  intro c hc
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
  have he : (∑ _i ∈ Finset.range (minimalPeriod f x), w x) =
      ∑ y : X with periodicOrbit f y = periodicOrbit f x, w y := by
    refine Finset.sum_bij (fun i _ => f^[i] x) ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, periodicOrbit_apply_iterate_eq (hf x) i⟩
    · intro i hi j hj hij
      exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (Finset.mem_range.mp hi)
        (Finset.mem_range.mp hj)).mp hij
    · intro y hy
      have hmem := self_mem_periodicOrbit (hf y)
      rw [(Finset.mem_filter.mp hy).2] at hmem
      obtain ⟨i, rfl⟩ := (mem_periodicOrbit_iff (hf x)).mp hmem
      exact ⟨i % minimalPeriod f x,
        Finset.mem_range.mpr (Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts (hf x))),
        iterate_mod_minimalPeriod_eq⟩
    · intro i hi
      clear hi
      induction i with
      | zero => rfl
      | succ i ih => rw [iterate_succ_apply', hw, ih]
  rw [← he, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  by_cases hz : w x = 0
  · simp [hz]
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (hm x hz)) _

-- Each successive block is the initial block, since it commutes with the
-- entire word under concatenation.
omit [Fintype G] in
private lemma prod_period (l : List G) (d k : ℕ) (hlen : l.length = d * k)
    (hrot : l.rotate d = l) : l.prod = (l.take d).prod ^ k := by
  by_cases hk : k = 0
  · simp [hk] at hlen
    simp [hlen, hk]
  have hd : d ≤ l.length := by
    rw [hlen]
    exact Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero hk)
  let a := l.take d
  have ha : a.length = d := by simp [a, Nat.min_eq_left hd]
  have hc : l ++ a = a ++ l := by
    rw [List.rotate_eq_drop_append_take hd] at hrot
    calc
      l ++ a = (a ++ l.drop d) ++ a := by rw [show a ++ l.drop d = l from List.take_append_drop _ _]
      _ = a ++ l := by rw [List.append_assoc, show l.drop d ++ a = l from hrot]
  have step (i : ℕ) (hi : d * i ≤ l.length) : (l.take (d * i)).prod = a.prod ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ] at hi
      have he := congrArg (List.take (d * i + d)) hc
      rw [List.take_append_of_le_length hi] at he
      have hright : (a ++ l).take (d * i + d) = a ++ l.take (d * i) := by
        rw [show d * i + d = a.length + d * i by rw [ha, Nat.add_comm],
          List.take_length_add_append]
      rw [hright] at he
      rw [Nat.mul_succ, he, List.prod_append, ih (by omega), pow_succ']
  have h := step k hlen.ge
  rw [← hlen, List.take_length] at h
  exact h

private lemma order_bound {r : ℕ} (hr : r.Prime) (k : ℕ) (x : G)
    (hd : r ∣ orderOf (x ^ (r ^ k))) : k < orderOf x := by
  induction k generalizing x with
  | zero => exact orderOf_pos x
  | succ k ih =>
    rw [pow_succ', pow_mul] at hd
    have h := ih (x ^ r) hd
    have hx : r ∣ orderOf x := hd.trans
      ((orderOf_pow_dvd (x := x ^ r) (r ^ k)).trans (orderOf_pow_dvd r))
    rw [orderOf_pow_of_dvd hr.ne_zero hx] at h
    exact lt_of_le_of_lt (Nat.succ_le_of_lt h) (Nat.div_lt_self (orderOf_pos x) hr.one_lt)

private lemma long_period {r k b : ℕ} (hr : r.Prime) (hk : Fintype.card G + b ≤ k)
    (a : Fin (r ^ k) → G) (ha : r ∣ orderOf (List.ofFn a).prod) :
    r ^ b ∣ Function.minimalPeriod turn a := by
  have hp : Function.IsPeriodicPt turn (r ^ k) a := turn_period a
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow hr).mp hp.minimalPeriod_dvd
  rw [he]
  apply pow_dvd_pow
  by_contra! hlt
  have hturn : turn^[r ^ j] a = a := by rw [← he, Function.iterate_minimalPeriod]
  have h (m : ℕ) : List.ofFn (turn^[m] a) = (List.ofFn a).rotate m := by
    induction m with
    | zero => exact (List.rotate_zero _).symm
    | succ m ih => rw [Function.iterate_succ_apply', list_turn, ih, List.rotate_rotate]
  have hrot := (h (r ^ j)).symm
  rw [hturn] at hrot
  have hlen : (List.ofFn a).length = r ^ j * r ^ (k - j) := by
    rw [List.length_ofFn, ← pow_add, Nat.add_sub_of_le hj]
  rw [prod_period _ _ _ hlen hrot] at ha
  have hsmall : k - j < Fintype.card G :=
    lt_of_lt_of_le (order_bound hr _ _ ha) orderOf_le_card_univ
  omega

private lemma mass_words (P : G → Prop) [DecidablePred P] (x : MonoidAlgebra ℤ G)
    (n : ℕ) :
    (∑ g : G with P g, (x ^ n).coeff g) =
      ∑ a : Fin n → G, if P (List.ofFn a).prod then ∏ i, x.coeff (a i) else 0 := by
  simp_rw [coeff_words]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq _ _ (fun _ : G => ∏ i, x.coeff (a i))]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fintype G] in
private lemma turn_stable (P : G → Prop) (hP : ∀ x y, P (x * y) ↔ P (y * x))
    {n : ℕ} (a : Fin n → G) : P (List.ofFn (turn a)).prod ↔ P (List.ofFn a).prod := by
  rw [list_turn]
  cases n with
  | zero => simp
  | succ n =>
    rw [List.ofFn_succ, List.rotate_cons_succ, List.rotate_zero, List.prod_append,
      List.prod_singleton, List.prod_cons]
    exact hP _ _

private lemma mass_power_dvd (P : G → Prop) [DecidablePred P]
    (hP : ∀ x y, P (x * y) ↔ P (y * x)) {r : ℕ} (hr : r.Prime)
    (hd : ∀ g, P g → r ∣ orderOf g) (x : MonoidAlgebra ℤ G)
    {k b : ℕ} (hk : Fintype.card G + b ≤ k) :
    ((r ^ b : ℕ) : ℤ) ∣ ∑ g : G with P g, (x ^ (r ^ k)).coeff g := by
  rw [mass_words]
  refine orbit_dvd (X := Fin (r ^ k) → G) turn
    (fun a => ⟨r ^ k, pow_pos hr.pos k, turn_period a⟩) _ ?_ (r ^ b) ?_
  · intro a
    exact if_congr (turn_stable P hP a) (Fintype.prod_equiv (finRotate (r ^ k))
      (fun i => x.coeff (turn a i)) (fun i => x.coeff (a i)) (fun _ => rfl)) rfl
  · intro a ha
    apply long_period hr hk
    apply hd
    by_contra h
    exact ha (if_neg h)

private lemma mass_zero_prime (P : G → Prop) [DecidablePred P]
    (hP : ∀ x y, P (x * y) ↔ P (y * x)) {r : ℕ} (hr : r.Prime)
    (hd : ∀ g, P g → r ∣ orderOf g)
    (u : (MonoidAlgebra ℤ G)ˣ) (ho : 0 < orderOf u) (hc : Nat.Coprime r (orderOf u)) :
    (∑ g : G with P g, (u : MonoidAlgebra ℤ G).coeff g) = 0 := by
  let z : ℤ := ∑ g : G with P g, (u : MonoidAlgebra ℤ G).coeff g
  let b := z.natAbs
  let n := Fintype.card G + b
  let k := Nat.totient (orderOf u) * n
  have hk : Fintype.card G + b ≤ k := Nat.le_mul_of_pos_left n (Nat.totient_pos.mpr ho)
  have he : r ^ k ≡ 1 [MOD orderOf u] := by
    dsimp only [k]
    rw [pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient hc).pow n
  have hu : u ^ (r ^ k) = u := (pow_eq_pow_of_modEq he (pow_orderOf_eq_one u)).trans (pow_one u)
  have h := mass_power_dvd P hP hr hd (u : MonoidAlgebra ℤ G) hk
  rw [← Units.val_pow_eq_pow_val, hu] at h
  have hdvd : r ^ b ∣ z.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
  change z = 0
  by_contra hz
  have hlt : b < r ^ b := Nat.lt_pow_self hr.one_lt
  exact hlt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hdvd)

omit [Fintype G] in
private lemma order_swap (x y : G) : orderOf (x * y) = orderOf (y * x) :=
  SemiconjBy.orderOf_eq y (x := x * y) (y := y * x) (mul_assoc y x y).symm

omit [Fintype G] in
private lemma power_swap (x y : G) (n : ℕ) : (x * y) ^ n = 1 ↔ (y * x) ^ n = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one, order_swap x y]

private lemma mass_zero (P : G → Prop) [DecidablePred P]
    (hP : ∀ x y, P (x * y) ↔ P (y * x))
    (u : (MonoidAlgebra ℤ G)ˣ) (ho : 0 < orderOf u)
    (hd : ∀ g, P g → ∃ r : ℕ, r.Prime ∧ r ∣ orderOf g ∧ Nat.Coprime r (orderOf u)) :
    (∑ g : G, if P g then (u : MonoidAlgebra ℤ G).coeff g else 0) = 0 := by
  let s := Finset.univ.filter P
  rw [← Finset.sum_filter]
  change (∑ g ∈ s, (u : MonoidAlgebra ℤ G).coeff g) = 0
  rw [← Finset.sum_fiberwise_of_maps_to (s := s) (g := fun g : G => orderOf g)
    (t := s.image orderOf) (fun _ h => Finset.mem_image_of_mem _ h)]
  apply Finset.sum_eq_zero
  intro d h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨r, hr, hrd, hc⟩ := hd x (Finset.mem_filter.mp hx).2
  dsimp only [s]
  rw [Finset.filter_filter]
  refine mass_zero_prime (fun g => P g ∧ orderOf g = orderOf x) ?_ hr ?_ u ho hc
  · intro y z
    rw [hP y z, order_swap y z]
  · intro g hg
    rw [hg.2]
    exact hrd

/-! ### Which primes can be absent from the kernel? -/

private lemma kernel_prime (φ : G →* H) {s : ℕ} (hs : s.Prime)
    {v : (MonoidAlgebra ℤ G)ˣ} (hv : v ∈ normalizedUnits G)
    (ho : orderOf v = s) (hφ : project φ v = 1) :
    ∃ g : G, φ g = 1 ∧ s ∣ orderOf g := by
  by_contra h
  have hz := mass_zero (fun g => φ g = 1 ∧ g ≠ 1)
    (by
      intro x y
      simp only [map_mul]
      exact and_congr mul_eq_one_comm (not_congr mul_eq_one_comm))
    v (by rw [ho]; exact hs.pos) (by
      intro g hg
      obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd
        (show orderOf g ≠ 1 from fun he => hg.2 (orderOf_eq_one_iff.mp he))
      refine ⟨r, hr, hd, ?_⟩
      rw [ho]
      exact (Nat.coprime_primes hr hs).mpr (fun he => h ⟨g, hg.1, he.symm.dvd.trans hd⟩))
  have hb := berman_higman hv (by rw [ho]; exact hs.one_lt)
  have he := sum_project φ (v : MonoidAlgebra ℤ G) (fun y => y = 1)
  rw [Fintype.sum_ite_eq'] at he
  change (project φ v : MonoidAlgebra ℤ H).coeff 1 = _ at he
  rw [hφ, Units.val_one, MonoidAlgebra.coeff_one_one] at he
  apply one_ne_zero (α := ℤ)
  refine he.trans (Eq.trans ?_ hz)
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : g = 1 <;> simp [hg, hb]

-- An element mapping to an element of order t either has order t itself,
-- or its t-th power supplies a prime absent from the order of the unit.
private lemma excess_zero (φ : G →* H) {s t : ℕ} (hs : s.Prime) (ht : t.Prime)
    (hne : s ≠ t) (hker : ∀ g, φ g = 1 → ¬ t ∣ orderOf g)
    (hno : ¬ ∃ g : G, orderOf g = s * t)
    {u : (MonoidAlgebra ℤ G)ˣ} (ho : orderOf u = s * t) :
    (∑ g : G, if φ g ^ t = 1 ∧ φ g ≠ 1 ∧ g ^ t ≠ 1 then
      (u : MonoidAlgebra ℤ G).coeff g else 0) = 0 := by
  refine mass_zero (fun g => φ g ^ t = 1 ∧ φ g ≠ 1 ∧ g ^ t ≠ 1) ?_ u
    (by rw [ho]; exact Nat.mul_pos hs.pos ht.pos) ?_
  · intro x y
    simp only [map_mul]
    exact and_congr (power_swap (φ x) (φ y) t)
      (and_congr (not_congr mul_eq_one_comm) (not_congr (power_swap x y t)))
  · intro g hg
    have : Fact t.Prime := ⟨ht⟩
    have hgt : t ∣ orderOf g := by
      have hd := orderOf_map_dvd φ g
      rwa [orderOf_eq_prime hg.1 hg.2.1] at hd
    obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd
      (show orderOf (g ^ t) ≠ 1 from fun he => hg.2.2 (orderOf_eq_one_iff.mp he))
    have hrd : r ∣ orderOf g := hd.trans (orderOf_pow_dvd t)
    refine ⟨r, hr, hrd, hr.coprime_iff_not_dvd.mpr ?_⟩
    rw [ho]
    intro h
    rcases hr.dvd_mul.mp h with hrs | hrt
    · have he := (Nat.prime_dvd_prime_iff_eq hr hs).mp hrs
      have hst := ((Nat.coprime_primes hs ht).mpr hne).mul_dvd_of_dvd_of_dvd
        (show s ∣ orderOf g by rw [← he]; exact hrd) hgt
      exact hno ⟨_, orderOf_pow_orderOf_div (orderOf_pos g).ne' hst⟩
    · apply hker (g ^ t) (by rw [map_pow]; exact hg.1)
      rwa [(Nat.prime_dvd_prime_iff_eq hr ht).mp hrt] at hd

private lemma preimage_sum (φ : G →* H) {s t : ℕ} (hs : s.Prime) (ht : t.Prime)
    (hne : s ≠ t) (hker : ∀ g, φ g = 1 → ¬ t ∣ orderOf g)
    (hno : ¬ ∃ g : G, orderOf g = s * t)
    {u : (MonoidAlgebra ℤ G)ˣ} (ho : orderOf u = s * t) :
    (∑ g : G, if φ g ^ t = 1 then (u : MonoidAlgebra ℤ G).coeff g else 0) +
      (u : MonoidAlgebra ℤ G).coeff 1 =
    (∑ g : G, if g ^ t = 1 then (u : MonoidAlgebra ℤ G).coeff g else 0) +
      (MonoidAlgebra.mapDomainRingHom ℤ φ (u : MonoidAlgebra ℤ G)).coeff 1 := by
  let x : MonoidAlgebra ℤ G := u
  have : Fact t.Prime := ⟨ht⟩
  have h₁ := sum_project φ x (fun y => y = 1)
  rw [Fintype.sum_ite_eq'] at h₁
  have hid : (∑ g : G, if g = 1 then x.coeff g else 0) = x.coeff 1 :=
    Fintype.sum_ite_eq' _ _
  have hz := excess_zero φ hs ht hne hker hno ho
  change (∑ g : G, if φ g ^ t = 1 then x.coeff g else 0) + x.coeff 1 =
    (∑ g : G, if g ^ t = 1 then x.coeff g else 0) +
      (MonoidAlgebra.mapDomainRingHom ℤ φ x).coeff 1
  rw [h₁, ← hid, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have cancel {a b c : ℤ} (hc : c = 0) (he : a = b + c) : a = b := by
    rwa [hc, add_zero] at he
  refine cancel hz ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : g = 1
  · simp [hg]
  by_cases hφ : φ g = 1
  · have hnt : g ^ t ≠ 1 := fun he => hker g hφ (orderOf_eq_prime he hg).symm.dvd
    simp [hg, hφ, hnt, x]
  by_cases ht' : g ^ t = 1
  · have hh : φ g ^ t = 1 := by rw [← map_pow, ht', map_one]
    simp [hg, hφ, ht', hh, x]
  by_cases hh : φ g ^ t = 1 <;> simp [hg, hφ, ht', hh, x]

private lemma dropped_factor (φ : G →* H) {s t : ℕ}
    (hker : ∀ g, φ g = 1 → ¬ t ∣ orderOf g) (hs : s.Prime) (ht : t.Prime)
    (hne : s ≠ t) {u : (MonoidAlgebra ℤ G)ˣ} (hu : u ∈ normalizedUnits G)
    (ho : orderOf u = s * t) (hd : orderOf (project φ u) ∣ t) :
    ∃ g : G, orderOf g = s * t := by
  have hpow : project φ u ^ t = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
  have hφ : project φ u ≠ 1 := by
    intro he
    obtain ⟨g, hg, hgt⟩ := kernel_prime φ ht (normalized_pow hu s)
      (order_other hs (ho.trans (mul_comm s t))) (by rw [map_pow, he, one_pow])
    exact hker g hg hgt
  have : Fact t.Prime := ⟨ht⟩
  have hdown : orderOf (project φ u) = t := orderOf_eq_prime hpow hφ
  have hzero := berman_higman hu (by rw [ho]; exact one_lt_mul_of_lt_of_le hs.one_lt ht.one_lt.le)
  have hzero' := berman_higman (normalized_project φ hu) (by rw [hdown]; exact ht.one_lt)
  have hzeroPow := berman_higman (normalized_pow hu t)
    (by rw [order_other ht ho]; exact hs.one_lt)
  rw [Units.val_pow_eq_pow_val] at hzeroPow
  have honePow : (project φ u : MonoidAlgebra ℤ H) ^ t = 1 := by
    rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  by_contra hno
  have he := preimage_sum φ hs ht hne hker hno ho
  change (MonoidAlgebra.mapDomainRingHom ℤ φ (u : MonoidAlgebra ℤ G)).coeff 1 = 0 at hzero'
  rw [hzero, hzero', add_zero, add_zero] at he
  have h := projected_power φ u (p := t) 1
  rw [pow_one, honePow, MonoidAlgebra.coeff_one_one, he] at h
  have h' := coeff_power (u : MonoidAlgebra ℤ G) (p := t) 1
  rw [pow_one, hzeroPow] at h'
  rw [← h', Int.cast_one, Int.cast_zero] at h
  exact one_ne_zero h

private lemma both_primes (N : Subgroup G) [N.Normal] {s t : ℕ}
    (hs : s.Prime) (ht : t.Prime) (hne : s ≠ t)
    {u : (MonoidAlgebra ℤ G)ˣ} (hu : u ∈ normalizedUnits G) (ho : orderOf u = s * t)
    (hd : orderOf (project (QuotientGroup.mk' N) u) ∣ t)
    (hno : ¬ ∃ g : G, orderOf g = s * t) : s ∣ Nat.card N ∧ t ∣ Nat.card N := by
  let φ := QuotientGroup.mk' N
  have hmem (g : G) (hg : φ g = 1) : orderOf g ∣ Nat.card N :=
    N.orderOf_dvd_natCard ((QuotientGroup.eq_one_iff g).mp hg)
  constructor
  · obtain ⟨g, hg, hgs⟩ := kernel_prime φ hs (normalized_pow hu t)
      (order_other ht ho) (by rw [map_pow]; exact orderOf_dvd_iff_pow_eq_one.mp hd)
    exact hgs.trans (hmem g hg)
  · by_contra hn
    exact hno (dropped_factor φ (fun g hg ht' => hn (ht'.trans (hmem g hg))) hs ht hne hu ho hd)

/-! ### Minimal normal subgroups -/

private lemma minimal_normal (K : Type) [Group K] [Fintype K] [Nontrivial K] :
    ∃ N : Subgroup K, N.Normal ∧ N ≠ ⊥ ∧
      ∀ A : Subgroup K, A.Normal → A ≠ ⊥ → A ≤ N → N ≤ A := by
  obtain ⟨N, ⟨hn, hb⟩, hmin⟩ := exists_minimal_of_wellFoundedLT
    (fun A : Subgroup K => A.Normal ∧ A ≠ ⊥) ⟨⊤, inferInstance, top_ne_bot⟩
  exact ⟨N, hn, hb, fun _ h h' => hmin ⟨h, h'⟩⟩

omit [Fintype G] in
private lemma characteristic_cases (N : Subgroup G) [N.Normal]
    (hmin : ∀ A : Subgroup G, A.Normal → A ≠ ⊥ → A ≤ N → N ≤ A)
    (K : Subgroup N) (hK : K.Characteristic) (hne : K ≠ ⊥) : K = ⊤ := by
  have hb : K.map N.subtype ≠ ⊥ := by
    intro he
    exact hne (Subgroup.map_subtype_inj.mp (he.trans (Subgroup.map_bot N.subtype).symm))
  have he : K.map N.subtype = N :=
    le_antisymm (Subgroup.map_subtype_le K)
      (hmin (K.map N.subtype) inferInstance hb (Subgroup.map_subtype_le K))
  apply Subgroup.map_subtype_inj.mp
  rw [he, ← MonoidHom.range_eq_map, N.range_subtype]

-- The join of two normal subgroups of order prime to r also has order
-- prime to r, by multiplicativity of relative indices in a tower.
omit [Fintype G] in
private lemma prime_free_sup {r : ℕ} (hr : r.Prime)
    (A B : Subgroup G) [A.Normal] (ha : ¬ r ∣ Nat.card A) (hb : ¬ r ∣ Nat.card B) :
    ¬ r ∣ Nat.card (A ⊔ B : Subgroup G) := by
  have he := Subgroup.relIndex_mul_relIndex ⊥ A (A ⊔ B) bot_le le_sup_left
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, Subgroup.relIndex_sup_left] at he
  rw [← he]
  intro hd
  exact (hr.dvd_mul.mp hd).elim ha (fun h => hb (h.trans (Subgroup.relIndex_dvd_card A B)))

private lemma prime_in_normals
    (hchar : ∀ K : Subgroup G, K.Characteristic → K ≠ ⊥ → K = ⊤)
    {r : ℕ} (hr : r.Prime) (hd : r ∣ Nat.card G)
    (A : Subgroup G) (hA : A.Normal) (ha : A ≠ ⊥) : r ∣ Nat.card A := by
  by_contra h
  let S : Set (Subgroup G) := {B | B.Normal ∧ ¬ r ∣ Nat.card B}
  obtain ⟨B, hB, hmax⟩ := (Set.toFinite S).exists_maximal ⟨A, hA, h⟩
  have hn : B.Normal := hB.1
  have hle (C : Subgroup G) (hC : C.Normal) (hc : ¬ r ∣ Nat.card C) : C ≤ B := by
    have hjoin : B ⊔ C ∈ S := ⟨inferInstance, prime_free_sup hr B C hB.2 hc⟩
    exact le_trans le_sup_right (hmax hjoin le_sup_left)
  have hbc : B.Characteristic := by
    apply Subgroup.characteristic_iff_map_le.mpr
    intro e
    apply hle _ (hn.map e.toMonoidHom e.surjective)
    rw [Subgroup.card_map_of_injective (f := e.toMonoidHom) e.injective]
    exact hB.2
  have hb : B ≠ ⊥ := fun he => ha (le_bot_iff.mp ((hle A hA h).trans he.le))
  apply hB.2
  rw [hchar B hbc hb, Subgroup.card_top]
  exact hd

private lemma commuting_order {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (A B : Subgroup G) (ha : p ∣ Nat.card A) (hb : q ∣ Nat.card B)
    (hc : B ≤ Subgroup.centralizer (A : Set G)) : ∃ g : G, orderOf g = p * q := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p ha
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' q hb
  have hx' : orderOf (x : G) = p := (Subgroup.orderOf_coe x).trans hx
  have hy' : orderOf (y : G) = q := (Subgroup.orderOf_coe y).trans hy
  have hxy : Commute (x : G) (y : G) :=
    Subgroup.mem_centralizer_iff.mp (hc y.property) x x.property
  have hcop : Nat.Coprime (orderOf (x : G)) (orderOf (y : G)) := by
    rw [hx', hy']
    exact (Nat.coprime_primes hp hq).mpr hne
  exact ⟨(x : G) * (y : G), by rw [hxy.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hx', hy']⟩

-- Every nontrivial normal subgroup meets a fixed minimal one nontrivially.
-- Thus the latter is contained in all of them and is characteristic.
private lemma simple_of_characteristic [Nontrivial G]
    (hchar : ∀ K : Subgroup G, K.Characteristic → K ≠ ⊥ → K = ⊤)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hpG : p ∣ Nat.card G) (hqG : q ∣ Nat.card G)
    (hno : ¬ ∃ g : G, orderOf g = p * q) : IsSimpleGroup G := by
  obtain ⟨A, hA, ha, hmin⟩ := minimal_normal G
  have hle (B : Subgroup G) (hB : B.Normal) (hb : B ≠ ⊥) : A ≤ B := by
    have hi : B ⊓ A ≠ ⊥ := by
      intro he
      have hc : B ≤ Subgroup.centralizer (A : Set G) :=
        Subgroup.commutator_eq_bot_iff_le_centralizer.mp
          (Subgroup.commutator_eq_bot_of_disjoint (disjoint_iff.mpr he))
      exact hno (commuting_order hp hq hne A B (prime_in_normals hchar hp hpG A hA ha)
        (prime_in_normals hchar hq hqG B hB hb) hc)
    exact le_trans (hmin (B ⊓ A) inferInstance hi inf_le_right) inf_le_left
  have hac : A.Characteristic := by
    apply Subgroup.characteristic_iff_le_map.mpr
    intro e
    apply hle _ (hA.map e.toMonoidHom e.surjective)
    intro he
    apply ha
    exact Subgroup.map_injective (f := e.toMonoidHom) e.injective
      (he.trans (Subgroup.map_bot e.toMonoidHom).symm)
  refine { toNontrivial := inferInstance, eq_bot_or_eq_top_of_normal := ?_ }
  intro B hB
  by_cases hb : B = ⊥
  · exact Or.inl hb
  · exact Or.inr (top_unique ((hchar A hac ha).ge.trans (hle B hB hb)))

private lemma almost_simple [Nontrivial G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hno : ¬ ∃ g : G, orderOf g = p * q)
    (hd : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → p ∣ Nat.card N ∧ q ∣ Nat.card N) :
    ∃ N : Subgroup G, N.Normal ∧ IsSimpleGroup N ∧ (∃ a b : N, a * b ≠ b * a) ∧
      Subgroup.centralizer (N : Set G) = ⊥ := by
  obtain ⟨N, hN, hn, hmin⟩ := minimal_normal G
  have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hn
  obtain ⟨hpN, hqN⟩ := hd N hN hn
  have hc : Subgroup.centralizer (N : Set G) = ⊥ := by
    by_contra h
    exact hno (commuting_order hp hq hne N (Subgroup.centralizer (N : Set G)) hpN
      (hd (Subgroup.centralizer (N : Set G)) inferInstance h).2 le_rfl)
  refine ⟨N, hN, ?_, ?_, hc⟩
  · apply simple_of_characteristic (characteristic_cases N hmin) hp hq hne hpN hqN
    rintro ⟨g, hg⟩
    exact hno ⟨(g : G), (Subgroup.orderOf_coe g).trans hg⟩
  · by_contra h
    apply hn
    have hle : N ≤ Subgroup.centralizer (N : Set G) := by
      intro x hx
      apply Subgroup.mem_centralizer_iff.mpr
      intro y hy
      have he : (⟨y, hy⟩ : N) * ⟨x, hx⟩ = (⟨x, hx⟩ : N) * ⟨y, hy⟩ :=
        Classical.byContradiction fun hne' => h ⟨⟨y, hy⟩, ⟨x, hx⟩, hne'⟩
      exact congrArg Subtype.val he
    exact le_bot_iff.mp (hle.trans hc.le)

/-! ### Descent through all proper quotients -/

private theorem descent (core : OMA.R_prime_graph_question_integral_group_rings_R1.H3)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (n : ℕ) : ∀ (K : Type) [Group K] [Fintype K],
      Fintype.card K = n → ∀ u ∈ normalizedUnits K, orderOf u = p * q →
        ∃ g : K, orderOf g = p * q := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro K _ _ hcard u hu ho
    have hdvd : p * q ∣ Fintype.card K := by
      have hpos : 0 < orderOf u := by rw [ho]; exact Nat.mul_pos hp.pos hq.pos
      simpa only [ho] using higman_order_dvd_card hu hpos
    have : Nontrivial K := Fintype.one_lt_card_iff_nontrivial.mp
      (lt_of_lt_of_le (one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le)
        (Nat.le_of_dvd Fintype.card_pos hdvd))
    by_contra hno
    apply hno
    refine core K p q (almost_simple hp hq hpq.ne hno ?_) hp hq hpq hdvd ⟨u, hu, ho⟩
    intro N hN hneN
    let φ := QuotientGroup.mk' N
    have hd := orderOf_map_dvd (project φ) u
    rw [ho] at hd
    rcases divisor_cases hp hq hd with he | hd' | hd'
    · have hsurj : Function.Surjective φ := QuotientGroup.mk'_surjective N
      have hlt : Fintype.card (K ⧸ N) < n := by
        rw [← hcard]
        apply Fintype.card_lt_of_surjective_not_injective φ hsurj
        intro hinj
        apply hneN
        refine (Subgroup.eq_bot_iff_forall N).mpr fun g hg => hinj ?_
        rw [map_one]
        exact (QuotientGroup.eq_one_iff g).mpr hg
      obtain ⟨y, hy⟩ := ih _ hlt (K ⧸ N) rfl (project φ u) (normalized_project φ hu) he
      obtain ⟨g, rfl⟩ := hsurj y
      have hdg := orderOf_map_dvd φ g
      rw [hy] at hdg
      exact (hno ⟨_, orderOf_pow_orderOf_div (orderOf_pos g).ne' hdg⟩).elim
    · rw [mul_comm p q] at ho hno
      exact (both_primes N hq hp hpq.ne.symm hu ho hd' hno).symm
    · exact both_primes N hp hq hpq.ne hu ho hd' hno

end OMA.AlmostSimplePrimeGraph

theorem OMA.solution : OMA.R_prime_graph_question_integral_group_rings_R1.H2 := by
  rintro core G _ _ p q _ hp hq hpq _ ⟨u, hu, ho⟩
  exact OMA.AlmostSimplePrimeGraph.descent core hp hq hpq _ G rfl u hu ho
