import OMAStatements.S_mo_239063_c2

-- Problem: mo-239063-c2
-- Upstream: open-math-agents statements/mo-239063-c2.lean (declaration OMA.S_mo_239063_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
We prove all four conjuncts of mo-239063-c2 over an algebraically closed field `K` of prime
characteristic `p`:
1. `HypersurfaceCriterion K` via Hilbert Nullstellensatz (`vanishingIdeal_zeroLocus_eq_radical`)
   and `Ideal.IsPrime.radical`, giving `Vanishes (patch H F) f ↔ F ∣ f`, plus explicit
   Hamiltonian matching and boundary-obstruction maximality.
2. `PoissonLaws (ham a)` from commutativity of `weight a` and `pderiv 2`.
3. On `xy ≠ 0`, `IntegralSet (ham a) S` forces `a ^ p = a` by minimizing support of a vanishing
   polynomial with nonzero `pderiv 1` at `q` under the diagonal operator `weight a = ham a (X 2)`.
   Conversely, `a ^ p = a` yields `a = (n : K)` via root counting for `X^p - X`, and
   `surface n c = patch (ham a) (X 1 - C c * X 0 ^ n)` is a maximal integral set by (1).
4. A root `a` of `X^p - X - 1` in `K` satisfies `a ^ p ≠ a`, giving a parameter with no integral
   set through any point with `xy ≠ 0`.
-/

namespace OMA.P1

open MvPolynomial OMA.S_mo_239063_c2

variable {K : Type} [Field K]

-- ==================== PROOF ====================

private lemma pderiv_X_apply (i j : Fin 3) :
    (pderiv i (X j : OMA.S_mo_239063_c2.Poly K) : OMA.S_mo_239063_c2.Poly K) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp
  · simp [h, pderiv_X_of_ne (Ne.symm h)]

private lemma pderiv_X_pow (i j : Fin 3) (k : ℕ) :
    pderiv i ((X j : OMA.S_mo_239063_c2.Poly K) ^ k) =
      if i = j then (k : OMA.S_mo_239063_c2.Poly K) * (X j : OMA.S_mo_239063_c2.Poly K) ^ (k - 1) else 0 := by
  induction k with
  | zero => simp
  | succ k' ihk =>
    rw [pow_succ, (pderiv i).leibniz, smul_eq_mul, smul_eq_mul, ihk, pderiv_X_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      cases k' with
      | zero => simp
      | succ k'' =>
        simp only [Nat.add_sub_cancel]
        have : (X i : OMA.S_mo_239063_c2.Poly K) ^ (k'' + 1) = (X i : OMA.S_mo_239063_c2.Poly K) ^ k'' * X i := pow_succ _ _
        rw [this]; ring
    · simp [hij]

private lemma weight_apply (a : K) (f : OMA.S_mo_239063_c2.Poly K) :
    weight a f = X 0 * pderiv (0 : Fin 3) f + (C a * X 1) * pderiv (1 : Fin 3) f := by
  simp only [weight, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]

private lemma vf_chain_rule (V : VF K) (f : OMA.S_mo_239063_c2.Poly K) :
    V f = ∑ i : Fin 3, V (X i) * pderiv i f := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    change V (algebraMap K (OMA.S_mo_239063_c2.Poly K) r) = _
    rw [V.map_algebraMap]
    simp
  | add f g ihf ihg =>
    rw [map_add, ihf, ihg, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_add, mul_add]
  | mul_X f j ih =>
    rw [V.leibniz, smul_eq_mul, smul_eq_mul, ih]
    have hsum : ∑ i : Fin 3, V (X i) * pderiv i (f * X j) =
        (∑ i : Fin 3, V (X i) * (f * pderiv i (X j))) +
        (∑ i : Fin 3, V (X i) * (X j * pderiv i f)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [(pderiv i).leibniz, smul_eq_mul, smul_eq_mul, mul_add]
    rw [hsum]
    have h1 : ∑ i : Fin 3, V (X i) * (f * pderiv i (X j)) = f * V (X j) := by
      rw [Finset.sum_eq_single j]
      · rw [pderiv_X_self, mul_one, mul_comm]
      · intro i _ hij; rw [pderiv_X_of_ne hij.symm, mul_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have h2 : ∑ i : Fin 3, V (X i) * (X j * pderiv i f) =
        X j * ∑ i : Fin 3, V (X i) * pderiv i f := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [h1, h2]

private lemma eval_vf_eq_of_X (q : Point K) (V W : VF K)
    (hX : ∀ i : Fin 3, eval q (V (X i)) = eval q (W (X i))) (f : OMA.S_mo_239063_c2.Poly K) :
    eval q (V f) = eval q (W f) := by
  rw [vf_chain_rule V f, vf_chain_rule W f, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_mul, hX i]

private lemma pderiv_comm_local (i j : Fin 3) (f : OMA.S_mo_239063_c2.Poly K) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g ihf ihg => simp [map_add, ihf, ihg]
  | mul_X f k ih =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, pderiv_X_apply]
    split_ifs <;> simp [ih] <;> ring

private lemma ham_add_left {H : OMA.S_mo_239063_c2.Poly K → VF K} (hP : PoissonLaws H) (g₁ g₂ f : OMA.S_mo_239063_c2.Poly K) :
    H (g₁ + g₂) f = H g₁ f + H g₂ f := by
  rw [hP.2.1 (g₁ + g₂) f, map_add, neg_add, ← hP.2.1 g₁ f, ← hP.2.1 g₂ f]

private lemma ham_smul_left {H : OMA.S_mo_239063_c2.Poly K → VF K} (hP : PoissonLaws H) (c : K) (g f : OMA.S_mo_239063_c2.Poly K) :
    H (C c * g) f = C c * H g f := by
  have h1 : C c * g = c • g := by rw [Algebra.smul_def]; rfl
  rw [h1, hP.2.1 (c • g) f, (H f).map_smul, ← smul_neg, ← hP.2.1 g f, Algebra.smul_def]
  rfl

-- ==================== CONJUNCT 1: HYPERSURFACE CRITERION ====================

private lemma dvd_of_vanishes_zeroLocus [IsAlgClosed K] {F h : OMA.S_mo_239063_c2.Poly K}
    (hF : Prime F) (hvan : ∀ q : Point K, eval q F = 0 → eval q h = 0) : F ∣ h := by
  have hprimeI : (Ideal.span ({F} : Set (OMA.S_mo_239063_c2.Poly K))).IsPrime :=
    (Ideal.span_singleton_prime hF.ne_zero).mpr hF
  have hmem : h ∈ MvPolynomial.vanishingIdeal K
      (MvPolynomial.zeroLocus K (Ideal.span ({F} : Set (OMA.S_mo_239063_c2.Poly K)))) := by
    intro q hq
    have hqF : eval q F = 0 := by
      have := hq F (Ideal.subset_span (Set.mem_singleton F))
      simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using this
    have hqh := hvan q hqF
    simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using hqh
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hprimeI.radical] at hmem
  exact Ideal.mem_span_singleton.mp hmem

private lemma vanishes_patch_iff_dvd [IsAlgClosed K] {H : OMA.S_mo_239063_c2.Poly K → VF K} {F : OMA.S_mo_239063_c2.Poly K}
    (hF : Prime F) (hne : (patch H F).Nonempty) (f : OMA.S_mo_239063_c2.Poly K) :
    Vanishes (patch H F) f ↔ F ∣ f := by
  constructor
  · intro hvan
    have hmul : F ∣ f * H (X 2) (X 0) := by
      apply dvd_of_vanishes_zeroLocus hF
      intro q hqF
      rw [map_mul]
      by_cases hD : eval q (H (X 2) (X 0)) = 0
      · rw [hD, mul_zero]
      · rw [hvan q ⟨hqF, hD⟩, zero_mul]
    rcases hF.dvd_or_dvd hmul with h1 | h2
    · exact h1
    · exfalso
      rcases hne with ⟨q₀, hq₀F, hq₀D⟩
      rcases h2 with ⟨k, hk⟩
      have : eval q₀ (H (X 2) (X 0)) = 0 := by rw [hk, map_mul, hq₀F, zero_mul]
      exact hq₀D this
  · rintro ⟨k, rfl⟩ q ⟨hqF, _⟩
    rw [map_mul, hqF, zero_mul]

private lemma hypersurface_criterion [IsAlgClosed K] : HypersurfaceCriterion K := by
  intro H F hP hF hF_inv hne hpd1 hbdry
  set U := patch H F
  have hvan_iff : ∀ f, Vanishes U f ↔ F ∣ f := vanishes_patch_iff_dvd hF hne
  have hIrred : Irred U := by
    refine ⟨hne, fun f g hfg => ?_⟩
    simp only [hvan_iff] at hfg ⊢
    exact hF.dvd_or_dvd hfg
  have hInt : IntegralSet H U := by
    intro q hq V
    constructor
    · intro hV
      have hVF : eval q (V F) = 0 := hV F ((hvan_iff F).mpr dvd_rfl)
      set d := eval q (H (X 2) (X 0))
      have hd : d ≠ 0 := hq.2
      set v0 := eval q (V (X 0))
      set v2 := eval q (V (X 2))
      let g : OMA.S_mo_239063_c2.Poly K := C (v0 / d) * X 2 + C (-v2 / d) * X 0
      refine ⟨g, fun i => ?_⟩
      have hHg_eval : ∀ j : Fin 3, eval q (H g (X j)) =
          (v0 / d) * eval q (H (X 2) (X j)) + (-v2 / d) * eval q (H (X 0) (X j)) := by
        intro j
        dsimp only [g]
        rw [ham_add_left hP, ham_smul_left hP, ham_smul_left hP,
          map_add, map_mul, map_mul, eval_C, eval_C]
      have h0 : eval q (H g (X 0)) = v0 := by
        rw [hHg_eval 0, hP.1 (X 0), map_zero, mul_zero, add_zero]
        change (v0 / d) * d = v0
        exact div_mul_cancel₀ v0 hd
      have h2 : eval q (H g (X 2)) = v2 := by
        rw [hHg_eval 2, hP.1 (X 2), map_zero, mul_zero, zero_add, hP.2.1 (X 0) (X 2), map_neg]
        change (-v2 / d) * -d = v2
        field_simp [hd]
      have hHgF : eval q (H g F) = 0 := by
        rcases hF_inv g with ⟨k, hk⟩
        rw [hk, map_mul, hq.1, zero_mul]
      have hchainV : eval q (V F) =
          eval q (V (X 0)) * eval q (pderiv 0 F) +
          eval q (V (X 1)) * eval q (pderiv 1 F) +
          eval q (V (X 2)) * eval q (pderiv 2 F) := by
        rw [vf_chain_rule V F, Fin.sum_univ_three]
        simp [map_add, map_mul]
      have hchainH : eval q (H g F) =
          eval q (H g (X 0)) * eval q (pderiv 0 F) +
          eval q (H g (X 1)) * eval q (pderiv 1 F) +
          eval q (H g (X 2)) * eval q (pderiv 2 F) := by
        rw [vf_chain_rule (H g) F, Fin.sum_univ_three]
        simp [map_add, map_mul]
      have h1 : eval q (V (X 1)) = eval q (H g (X 1)) := by
        rw [hVF] at hchainV
        rw [hHgF, h0, h2] at hchainH
        have hdiff : (eval q (V (X 1)) - eval q (H g (X 1))) * eval q (pderiv 1 F) = 0 := by
          linear_combination -hchainV + hchainH
        have hpd := hpd1 q hq
        rcases mul_eq_zero.mp hdiff with hsub | hbad
        · exact sub_eq_zero.mp hsub
        · exact (hpd hbad).elim
      fin_cases i
      · exact h0.symm
      · exact h1
      · exact h2.symm
    · rintro ⟨g, hg⟩ f hf
      rw [eval_vf_eq_of_X q V (H g) hg f]
      rcases (hvan_iff f).mp hf with ⟨k, rfl⟩
      rw [(H g).leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hq.1, zero_mul, zero_add]
      rcases hF_inv g with ⟨m, hm⟩
      rw [hm, map_mul, hq.1, zero_mul, mul_zero]
  refine ⟨hIrred, hInt, ?_⟩
  intro T hUT hTIrred hTInt
  apply Set.Subset.antisymm _ hUT
  -- Step 1: F vanishes on T
  have hTF : Vanishes T F := by
    rcases hne with ⟨q₀, hq₀U⟩
    have hq₀T : q₀ ∈ T := hUT hq₀U
    have hnot_ham : ¬ ∃ g : OMA.S_mo_239063_c2.Poly K, ∀ i : Fin 3,
        eval q₀ (pderiv (1 : Fin 3) (X i)) = eval q₀ (H g (X i)) := by
      rintro ⟨g, hg⟩
      have h1 : eval q₀ (pderiv (1 : Fin 3) F) = eval q₀ (H g F) :=
        eval_vf_eq_of_X q₀ (pderiv 1) (H g) hg F
      rcases hF_inv g with ⟨k, hk⟩
      rw [hk, map_mul, hq₀U.1, zero_mul] at h1
      exact hpd1 q₀ hq₀U h1
    have hex_f : ∃ f : OMA.S_mo_239063_c2.Poly K, Vanishes T f ∧ eval q₀ (pderiv (1 : Fin 3) f) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hnot_ham ((hTInt q₀ hq₀T (pderiv 1)).mp hall)
    rcases hex_f with ⟨f, hfT, hfpd⟩
    have hfU : Vanishes U f := fun r hr => hfT r (hUT hr)
    rcases (hvan_iff f).mp hfU with ⟨k, rfl⟩
    have hk_ne : eval q₀ k ≠ 0 := by
      intro hk0
      apply hfpd
      rw [(pderiv 1).leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        hq₀U.1, zero_mul, hk0, zero_mul, add_zero]
    rcases hTIrred.2 F k hfT with h1 | h2
    · exact h1
    · exact (hk_ne (h2 q₀ hq₀T)).elim
  -- Step 2: Every q ∈ T has eval q (H (X 2) (X 0)) ≠ 0
  intro q hqT
  refine ⟨hTF q hqT, ?_⟩
  intro hD0
  have hHall0 : ∀ g (i : Fin 3), eval q (H g (X i)) = 0 := hbdry q (hTF q hqT) hD0
  -- Build a nonzero tangent vector V at q annihilating F
  set a0 := eval q (pderiv (0 : Fin 3) F)
  set a1 := eval q (pderiv (1 : Fin 3) F)
  obtain ⟨v0, v1, hv_ne, hv_orth⟩ : ∃ v0 v1 : K, (v0 ≠ 0 ∨ v1 ≠ 0) ∧ v0 * a0 + v1 * a1 = 0 := by
    by_cases ha0 : a0 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha0]⟩
    · exact ⟨-a1, a0, Or.inr ha0, by ring⟩
  let V : VF K := (C v0 : OMA.S_mo_239063_c2.Poly K) • pderiv (0 : Fin 3) + (C v1 : OMA.S_mo_239063_c2.Poly K) • pderiv (1 : Fin 3)
  have hVF0 : eval q (V F) = 0 := by
    change eval q (C v0 * pderiv 0 F + C v1 * pderiv 1 F) = 0
    rw [map_add, map_mul, map_mul, eval_C, eval_C]
    exact hv_orth
  have hVvan : ∀ f, Vanishes T f → eval q (V f) = 0 := by
    intro f hfT
    have hfU : Vanishes U f := fun r hr => hfT r (hUT hr)
    rcases (hvan_iff f).mp hfU with ⟨k, rfl⟩
    rw [V.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      hTF q hqT, zero_mul, hVF0, mul_zero, add_zero]
  rcases (hTInt q hqT V).mp hVvan with ⟨g, hg⟩
  have hv0 : v0 = 0 := by
    have h0 := hg 0
    rw [hHall0 g 0] at h0
    change eval q (C v0 * pderiv 0 (X 0) + C v1 * pderiv 1 (X 0)) = 0 at h0
    rw [pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1)] at h0
    simpa using h0
  have hv1 : v1 = 0 := by
    have h1 := hg 1
    rw [hHall0 g 1] at h1
    change eval q (C v0 * pderiv 0 (X 1) + C v1 * pderiv 1 (X 1)) = 0 at h1
    rw [pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0)] at h1
    simpa using h1
  rcases hv_ne with h | h
  · exact h hv0
  · exact h hv1

-- ==================== CONJUNCT 2: POISSON LAWS FOR ham a ====================

private lemma weight_pderiv2_comm (a : K) (f : OMA.S_mo_239063_c2.Poly K) :
    weight a (pderiv (2 : Fin 3) f) = pderiv (2 : Fin 3) (weight a f) := by
  rw [weight_apply, weight_apply]
  rw [map_add, (pderiv 2).leibniz, (pderiv 2).leibniz, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  have hX0 : pderiv (2 : Fin 3) (X 0 : OMA.S_mo_239063_c2.Poly K) = 0 := pderiv_X_of_ne (by decide)
  have hX1 : pderiv (2 : Fin 3) (C a * X 1 : OMA.S_mo_239063_c2.Poly K) = 0 := by
    rw [(pderiv 2).leibniz, smul_eq_mul, smul_eq_mul, pderiv_C, pderiv_X_of_ne (by decide)]
    ring
  rw [hX0, hX1, pderiv_comm_local 0 2 f, pderiv_comm_local 1 2 f]
  ring

private lemma ham_apply (a : K) (f g : OMA.S_mo_239063_c2.Poly K) :
    ham a f g = pderiv (2 : Fin 3) f * weight a g - weight a f * pderiv (2 : Fin 3) g := by
  simp only [ham, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]

private lemma poisson_laws_ham (a : K) : PoissonLaws (ham a) := by
  refine ⟨fun f => ?_, fun f g => ?_, fun f g h => ?_⟩
  · rw [ham_apply]; ring
  · rw [ham_apply, ham_apply]; ring
  · simp only [ham_apply, map_sub, Derivation.leibniz, smul_eq_mul, weight_pderiv2_comm]
    ring

-- ==================== CONJUNCT 3 & 4 ====================

private lemma ham_X2_eq_weight (a : K) : ham a (X 2) = weight a := by
  ext f
  rw [ham_apply, pderiv_X_self, one_mul]
  have hw2 : weight a (X 2) = 0 := by
    rw [weight_apply, pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
        pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    ring
  rw [hw2, zero_mul, sub_zero]

private lemma X_mul_pderiv_monomial (i : Fin 3) (m : Fin 3 →₀ ℕ) (r : K) :
    (X i : OMA.S_mo_239063_c2.Poly K) * pderiv i (monomial m r) = monomial m ((m i : K) * r) := by
  induction m using Finsupp.induction with
  | zero =>
    rw [monomial_zero']
    simp
  | single_add j k m hjm hk ih =>
    have hmul : monomial (Finsupp.single j k + m) r = (X j : OMA.S_mo_239063_c2.Poly K) ^ k * monomial m r := by
      rw [X_pow_eq_monomial, monomial_mul, one_mul]
    rw [hmul, (pderiv i).leibniz, smul_eq_mul, smul_eq_mul, mul_add]
    have hterm1 : (X i : OMA.S_mo_239063_c2.Poly K) * ((X j : OMA.S_mo_239063_c2.Poly K) ^ k * pderiv i (monomial m r)) =
        (X j : OMA.S_mo_239063_c2.Poly K) ^ k * monomial m ((m i : K) * r) := by
      rw [← mul_assoc, mul_comm (X i : OMA.S_mo_239063_c2.Poly K) ((X j : OMA.S_mo_239063_c2.Poly K) ^ k), mul_assoc, ih]
    rw [hterm1, pderiv_X_pow]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add]
      have hXk : (X i : OMA.S_mo_239063_c2.Poly K) * (monomial m r * ((k : OMA.S_mo_239063_c2.Poly K) * (X i : OMA.S_mo_239063_c2.Poly K) ^ (k - 1))) =
          (X i : OMA.S_mo_239063_c2.Poly K) ^ k * monomial m ((k : K) * r) := by
        cases k with
        | zero => exact (hk rfl).elim
        | succ k' =>
          simp only [Nat.add_sub_cancel]
          rw [show (X i : OMA.S_mo_239063_c2.Poly K) ^ (k' + 1) = (X i : OMA.S_mo_239063_c2.Poly K) * (X i : OMA.S_mo_239063_c2.Poly K) ^ k' by rw [pow_succ']]
          rw [show ((k' + 1 : ℕ) : OMA.S_mo_239063_c2.Poly K) = C ((k' + 1 : ℕ) : K) by simp]
          rw [show monomial m (((k' + 1 : ℕ) : K) * r) = C ((k' + 1 : ℕ) : K) * monomial m r by
            rw [C_mul_monomial]]
          ring
      rw [hXk, ← mul_add, ← map_add (monomial m), X_pow_eq_monomial, monomial_mul, one_mul]
      congr 1; ring
    · simp only [hij, ↓reduceIte, mul_zero, add_zero]
      rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hij), zero_add,
        X_pow_eq_monomial, monomial_mul, one_mul]

private lemma weight_monomial (a : K) (m : Fin 3 →₀ ℕ) (r : K) :
    weight a (monomial m r) = monomial m (((m 0 : K) + a * (m 1 : K)) * r) := by
  rw [weight_apply, X_mul_pderiv_monomial 0 m r, mul_assoc, X_mul_pderiv_monomial 1 m r,
    C_mul_monomial, ← map_add (monomial m)]
  congr 1; ring

private lemma coeff_weight (a : K) (f : OMA.S_mo_239063_c2.Poly K) (m : Fin 3 →₀ ℕ) :
    coeff m (weight a f) = ((m 0 : K) + a * (m 1 : K)) * coeff m f := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum, coeff_sum]
  trans (∑ x ∈ f.support, coeff m (monomial x (((x 0 : K) + a * (x 1 : K)) * coeff x f)))
  · apply Finset.sum_congr rfl
    intro x _; rw [weight_monomial]
  · simp only [coeff_monomial]
    by_cases hm : m ∈ f.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro x _ hxm; simp [hxm]
      · intro h; exact (h hm).elim
    · rw [Finset.sum_eq_zero]
      · have h0 : coeff m f = 0 := notMem_support_iff.mp hm
        rw [h0, mul_zero]
      · intro x hx
        have hxm : x ≠ m := fun h => hm (h ▸ hx)
        simp [hxm]

private lemma X1_mul_pderiv1_of_const_deg1 (f : OMA.S_mo_239063_c2.Poly K) (c : K)
    (hdeg : ∀ m ∈ f.support, (m 1 : K) = c) :
    (X 1 : OMA.S_mo_239063_c2.Poly K) * pderiv (1 : Fin 3) f = C c * f := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  rw [map_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [X_mul_pderiv_monomial 1 m (coeff m f), C_mul_monomial, hdeg m hm]

private lemma nat_cast_pow_char (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) :
    (n : K) ^ p = (n : K) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_pow (Fact.out : p.Prime).ne_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_pow_char, one_pow, ih]

private lemma frob_eq_of_integral (p : ℕ) [Fact p.Prime] [CharP K p]
    (a : K) (q : Point K) (hq0 : q 0 ≠ 0) (hq1 : q 1 ≠ 0)
    (S : Set (Point K)) (hqS : q ∈ S) (hInt : IntegralSet (ham a) S) :
    a ^ p = a := by
  -- 1. Show there exists f vanishing on S with eval q (pderiv 1 f) ≠ 0
  have hex : ∃ f : OMA.S_mo_239063_c2.Poly K, Vanishes S f ∧ eval q (pderiv (1 : Fin 3) f) ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases (hInt q hqS (pderiv 1)).mp hall with ⟨g, hg⟩
    have h0 := hg 0
    have h1 := hg 1
    rw [pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1), map_zero] at h0
    rw [pderiv_X_self, map_one] at h1
    have hH0 : eval q (ham a g (X 0)) = eval q (pderiv 2 g) * q 0 := by
      rw [ham_apply]
      have hw0 : weight a (X 0) = X 0 := by
        rw [weight_apply, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1)]; ring
      rw [hw0, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2), mul_zero, sub_zero, map_mul, eval_X]
    have hH1 : eval q (ham a g (X 1)) = eval q (pderiv 2 g) * (a * q 1) := by
      rw [ham_apply]
      have hw1 : weight a (X 1) = C a * X 1 := by
        rw [weight_apply, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0), pderiv_X_self]; ring
      rw [hw1, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2), mul_zero, sub_zero,
        map_mul, map_mul, eval_C, eval_X]
    rw [hH0] at h0
    rw [hH1] at h1
    have hpd2 : eval q (pderiv 2 g) = 0 := by
      rcases mul_eq_zero.mp h0.symm with h | h
      · exact h
      · exact (hq0 h).elim
    rw [hpd2, zero_mul] at h1
    exact one_ne_zero h1
  -- 2. Pick f minimizing f.support.card
  classical
  have hex_n : ∃ n : ℕ, ∃ f : OMA.S_mo_239063_c2.Poly K, f.support.card = n ∧ Vanishes S f ∧
      eval q (pderiv (1 : Fin 3) f) ≠ 0 := by
    rcases hex with ⟨f, h1, h2⟩
    exact ⟨f.support.card, f, rfl, h1, h2⟩
  let n₀ := Nat.find hex_n
  obtain ⟨f, hf_card, hf_van, hf_pd1⟩ := Nat.find_spec hex_n
  have hmin : ∀ g : OMA.S_mo_239063_c2.Poly K, g.support.card < f.support.card → Vanishes S g →
      eval q (pderiv (1 : Fin 3) g) = 0 := by
    intro g hg_card hg_van
    by_contra hg_ne
    have hle : n₀ ≤ g.support.card := Nat.find_min' hex_n ⟨g, rfl, hg_van, hg_ne⟩
    omega
  -- 3. weight a f vanishes on S
  have hwf_van : Vanishes S (weight a f) := by
    intro r hrS
    have h := (hInt r hrS (weight a)).mpr ⟨X 2, fun i => by rw [ham_X2_eq_weight]⟩
    exact h f hf_van
  -- 4. Every m ∈ f.support has the same eigenvalue λ(m) = (m 0 : K) + a * (m 1 : K)
  have heig : ∀ m ∈ f.support,
      eval q (pderiv (1 : Fin 3) (weight a f)) =
        ((m 0 : K) + a * (m 1 : K)) * eval q (pderiv (1 : Fin 3) f) := by
    intro m hm
    let lam : K := (m 0 : K) + a * (m 1 : K)
    let g : OMA.S_mo_239063_c2.Poly K := weight a f - C lam * f
    have hg_van : Vanishes S g := by
      intro r hrS
      dsimp only [g]
      rw [map_sub, map_mul, hwf_van r hrS, hf_van r hrS, mul_zero, sub_zero]
    have hg_sub : g.support ⊆ f.support.erase m := by
      intro x hx
      rw [mem_support_iff] at hx
      rw [Finset.mem_erase]
      have hcoeff : coeff x g = (((x 0 : K) + a * (x 1 : K)) - lam) * coeff x f := by
        dsimp only [g]
        rw [coeff_sub, coeff_weight, coeff_C_mul]
        ring
      rw [hcoeff] at hx
      refine ⟨?_, ?_⟩
      · intro hxm; subst hxm; apply hx; simp [lam]
      · rw [mem_support_iff]; intro hx0; exact hx (by rw [hx0, mul_zero])
    have hg_lt : g.support.card < f.support.card := by
      calc g.support.card ≤ (f.support.erase m).card := Finset.card_le_card hg_sub
        _ = f.support.card - 1 := Finset.card_erase_of_mem hm
        _ < f.support.card := by
          have : 0 < f.support.card := Finset.card_pos.mpr ⟨m, hm⟩
          omega
    have hpd0 := hmin g hg_lt hg_van
    dsimp only [g] at hpd0
    rw [map_sub, (pderiv 1).leibniz, smul_eq_mul, smul_eq_mul, pderiv_C, mul_zero, add_zero,
      map_sub, map_mul, eval_C] at hpd0
    exact sub_eq_zero.mp hpd0
  -- 5. Since eval q (pderiv 1 f) ≠ 0, f.support is nonempty
  have hsupp_ne : f.support.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, support_eq_empty] at hne
    subst hne; simp at hf_pd1
  rcases hsupp_ne with ⟨m₀, hm₀⟩
  -- Check if all m ∈ f.support have the same (m 1 : K)
  by_cases hall : ∀ m ∈ f.support, (m 1 : K) = (m₀ 1 : K)
  · exfalso
    have hrel := X1_mul_pderiv1_of_const_deg1 f (m₀ 1 : K) hall
    have hev := congr_arg (eval q) hrel
    rw [map_mul, eval_X, map_mul, eval_C, hf_van q hqS, mul_zero] at hev
    rcases mul_eq_zero.mp hev with h1 | h2
    · exact hq1 h1
    · exact hf_pd1 h2
  · push Not at hall
    rcases hall with ⟨m₁, hm₁, hne1⟩
    have heq_e := (heig m₁ hm₁).symm.trans (heig m₀ hm₀)
    have hlam : (m₁ 0 : K) + a * (m₁ 1 : K) = (m₀ 0 : K) + a * (m₀ 1 : K) :=
      mul_right_cancel₀ hf_pd1 heq_e
    have hsub_ne : (m₁ 1 : K) - (m₀ 1 : K) ≠ 0 := sub_ne_zero.mpr hne1
    have ha_eq : a = ((m₀ 0 : K) - (m₁ 0 : K)) / ((m₁ 1 : K) - (m₀ 1 : K)) := by
      rw [eq_div_iff hsub_ne]
      linear_combination hlam
    rw [ha_eq, div_pow, sub_pow_char, sub_pow_char,
      nat_cast_pow_char p (m₀ 0), nat_cast_pow_char p (m₁ 0),
      nat_cast_pow_char p (m₁ 1), nat_cast_pow_char p (m₀ 1)]

private lemma exists_nat_of_pow_eq (p : ℕ) [Fact p.Prime] [CharP K p]
    (a : K) (ha : a ^ p = a) : ∃ n : ℕ, (n : K) = a := by
  classical
  let P : Polynomial K := Polynomial.X ^ p - Polynomial.X
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hdeg : P.natDegree = p := by
    have hlt : (Polynomial.X : Polynomial K).natDegree < (Polynomial.X ^ p : Polynomial K).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  let S : Finset K := (Finset.range p).image (fun k : ℕ => (k : K))
  have hinj : Set.InjOn (fun k : ℕ => (k : K)) (Finset.range p : Set ℕ) := by
    intro x hx y hy hxy
    dsimp only at hxy
    simp only [Finset.mem_coe, Finset.mem_range] at hx hy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : ((y - x : ℕ) : K) = 0 := by
        rw [Nat.cast_sub (le_of_lt hlt), hxy, sub_self]
      have hdvd : p ∣ y - x := (CharP.cast_eq_zero_iff K p (y - x)).mp hsub
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hsub : ((x - y : ℕ) : K) = 0 := by
        rw [Nat.cast_sub (le_of_lt hgt), hxy, sub_self]
      have hdvd : p ∣ x - y := (CharP.cast_eq_zero_iff K p (x - y)).mp hsub
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  have hScard : S.card = p := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hSsub : S ⊆ P.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    simp [P, nat_cast_pow_char p k]
  have ha_mem : a ∈ S := by
    by_contra ha_not
    have hins_sub : insert a S ⊆ P.roots.toFinset := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
        simp [P, ha]
      · exact hSsub hxS
    have hle1 : (insert a S).card ≤ P.roots.toFinset.card := Finset.card_le_card hins_sub
    have hle2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
    have hle3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    rw [Finset.card_insert_of_notMem ha_not, hScard] at hle1
    omega
  rcases Finset.mem_image.mp ha_mem with ⟨n, _, hn⟩
  exact ⟨n, hn⟩

private lemma prime_X1_sub_monomial (n : ℕ) (c : K) :
    Prime (X 1 - C c * X 0 ^ n : OMA.S_mo_239063_c2.Poly K) := by
  let F : OMA.S_mo_239063_c2.Poly K := X 1 - C c * X 0 ^ n
  let ψ : OMA.S_mo_239063_c2.Poly K →ₐ[K] OMA.S_mo_239063_c2.Poly K := MvPolynomial.aeval ![X 0, C c * X 0 ^ n, X 2]
  have hψF : ψ F = 0 := by
    simp [F, ψ]
  have hψ_dvd : ∀ h : OMA.S_mo_239063_c2.Poly K, F ∣ h - ψ h := by
    intro h
    induction h using MvPolynomial.induction_on with
    | C r =>
      have : ψ (C r) = C r := MvPolynomial.aeval_C _ r
      rw [this, sub_self]; exact dvd_zero F
    | add h₁ h₂ ih₁ ih₂ =>
      rw [map_add, show (h₁ + h₂) - (ψ h₁ + ψ h₂) = (h₁ - ψ h₁) + (h₂ - ψ h₂) by ring]
      exact dvd_add ih₁ ih₂
    | mul_X h i ih =>
      rw [map_mul, show h * X i - ψ h * ψ (X i) = (h - ψ h) * X i + ψ h * (X i - ψ (X i)) by ring]
      apply dvd_add (dvd_mul_of_dvd_left ih _)
      apply dvd_mul_of_dvd_right
      fin_cases i
      · simp [ψ]
      · simp [ψ, F]
      · simp [ψ]
  have hdvd_iff : ∀ h : OMA.S_mo_239063_c2.Poly K, F ∣ h ↔ ψ h = 0 := by
    intro h
    constructor
    · rintro ⟨k, rfl⟩; rw [map_mul, hψF, zero_mul]
    · intro h0; simpa [h0] using hψ_dvd h
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h1 := congr_arg (eval ![1, c + 1, 0]) h0
    simp only [map_sub, map_mul, map_pow, eval_X, eval_C, map_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, add_sub_cancel_left] at h1
    exact one_ne_zero h1
  · intro hunit
    rcases hunit.exists_right_inv with ⟨u, hu⟩
    have := congr_arg ψ hu
    rw [map_mul, hψF, zero_mul, map_one] at this
    exact zero_ne_one this
  · intro f g hfg
    change F ∣ f * g at hfg
    change F ∣ f ∨ F ∣ g
    simp only [hdvd_iff] at hfg ⊢
    rw [map_mul] at hfg
    exact mul_eq_zero.mp hfg

private lemma surface_maximal_integral [IsAlgClosed K] (a : K) (n : ℕ) (c : K)
    (hna : (n : K) = a) (q : Point K) (hq0 : q 0 ≠ 0) (hq1 : q 1 = c * q 0 ^ n) :
    MaximalIntegral (ham a) (surface n c) := by
  let F : OMA.S_mo_239063_c2.Poly K := X 1 - C c * X 0 ^ n
  have hham20 : ham a (X 2) (X 0) = X 0 := by
    rw [ham_X2_eq_weight, weight_apply, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    ring
  have hpatch : patch (ham a) F = surface n c := by
    ext r
    simp only [patch, surface, Set.mem_ofPred_eq, hham20, F, map_sub, map_mul, map_pow,
      eval_X, eval_C, sub_eq_zero]
    tauto
  rw [← hpatch]
  apply hypersurface_criterion (ham a) F (poisson_laws_ham a) (prime_X1_sub_monomial n c)
  · intro g
    have hwF : weight a F = C a * F := by
      dsimp only [F]
      rw [map_sub]
      have hwX1 : weight a (X 1) = C a * X 1 := by
        rw [weight_apply, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0), pderiv_X_self]; ring
      have hwX0n : weight a (C c * X 0 ^ n) = C a * (C c * X 0 ^ n) := by
        have hmon : C c * (X 0 : OMA.S_mo_239063_c2.Poly K) ^ n = monomial (Finsupp.single 0 n) c := by
          rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
        rw [hmon, weight_monomial]
        simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Nat.cast_zero, mul_zero, add_zero, hna]
        rw [← C_mul_monomial]
      rw [hwX1, hwX0n]; ring
    have hpd2F : pderiv (2 : Fin 3) F = 0 := by
      dsimp only [F]
      rw [map_sub, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
        (pderiv 2).leibniz, smul_eq_mul, smul_eq_mul, pderiv_C, mul_zero, add_zero,
        pderiv_X_pow]
      simp
    rw [ham_apply, hwF, hpd2F, mul_zero, sub_zero]
    exact ⟨pderiv 2 g * C a, by ring⟩
  · refine ⟨q, ?_⟩
    rw [hpatch]
    exact ⟨hq0, hq1⟩
  · intro r _
    have hpd1F : pderiv (1 : Fin 3) F = 1 := by
      dsimp only [F]
      rw [map_sub, pderiv_X_self, (pderiv 1).leibniz, smul_eq_mul, smul_eq_mul, pderiv_C,
        mul_zero, add_zero, pderiv_X_pow]
      simp
    rw [hpd1F, map_one]; exact one_ne_zero
  · intro r hrF hrD g i
    rw [hham20, eval_X] at hrD
    have hr1 : r 1 = c * r 0 ^ n := by
      dsimp only [F] at hrF
      simpa [sub_eq_zero] using hrF
    have har1 : a * r 1 = 0 := by
      cases n with
      | zero => rw [← hna]; simp
      | succ m => rw [hr1, hrD, zero_pow (Nat.succ_ne_zero m), mul_zero, mul_zero]
    have hwr : ∀ h : OMA.S_mo_239063_c2.Poly K, eval r (weight a h) = 0 := by
      intro h
      rw [weight_apply, map_add, map_mul, map_mul, map_mul, eval_X, eval_C, eval_X,
        hrD, zero_mul, zero_add, har1, zero_mul]
    rw [ham_apply, map_sub, map_mul, map_mul, hwr (X i), hwr g, mul_zero, zero_mul, sub_zero]

private lemma exists_not_frob [IsAlgClosed K] (p : ℕ) [Fact p.Prime] :
    ∃ a : K, a ^ p ≠ a := by
  let P : Polynomial K := Polynomial.X ^ p - Polynomial.X - 1
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hdeg : P.natDegree = p := by
    have hlt1 : (Polynomial.X + 1 : Polynomial K).natDegree < (Polynomial.X ^ p : Polynomial K).natDegree := by
      have h1 : (Polynomial.X + 1 : Polynomial K).natDegree ≤ 1 := by
        calc (Polynomial.X + 1 : Polynomial K).natDegree
            ≤ max (Polynomial.X : Polynomial K).natDegree (1 : Polynomial K).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ 1 := by simp
      rw [Polynomial.natDegree_X_pow]; omega
    have hPeq : P = Polynomial.X ^ p - (Polynomial.X + 1) := by ring
    rw [hPeq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt1, Polynomial.natDegree_X_pow]
  have hdeg0 : P.degree ≠ 0 := by
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  rcases IsAlgClosed.exists_root P hdeg0 with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  intro heq
  rw [Polynomial.IsRoot.def] at ha
  simp [P, heq] at ha

theorem sol_aux : ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p],
    HypersurfaceCriterion K ∧
    (∀ a : K, PoissonLaws (ham a)) ∧
    (∀ (a : K) (q : Point K), q 0 ≠ 0 → q 1 ≠ 0 →
      ((∃ S, q ∈ S ∧ IntegralSet (ham a) S) ↔ a ^ p = a) ∧
      (a ^ p = a → ∃ (n : ℕ) (c : K), (n : K) = a ∧ q ∈ surface n c ∧
        MaximalIntegral (ham a) (surface n c))) ∧
    (∃ a : K, ∀ q : Point K, q 0 ≠ 0 → q 1 ≠ 0 →
      ¬ ∃ S, q ∈ S ∧ IntegralSet (ham a) S) := by
  intro K _ _ p _ _
  have h3 : ∀ (a : K) (q : Point K), q 0 ≠ 0 → q 1 ≠ 0 →
      ((∃ S, q ∈ S ∧ IntegralSet (ham a) S) ↔ a ^ p = a) ∧
      (a ^ p = a → ∃ (n : ℕ) (c : K), (n : K) = a ∧ q ∈ surface n c ∧
        MaximalIntegral (ham a) (surface n c)) := by
    intro a q hq0 hq1
    have hsurf : a ^ p = a → ∃ (n : ℕ) (c : K), (n : K) = a ∧ q ∈ surface n c ∧
        MaximalIntegral (ham a) (surface n c) := by
      intro hap
      rcases exists_nat_of_pow_eq p a hap with ⟨n, hna⟩
      let c : K := q 1 / q 0 ^ n
      have hq1_eq : q 1 = c * q 0 ^ n := by
        dsimp only [c]
        exact (div_mul_cancel₀ (q 1) (pow_ne_zero n hq0)).symm
      exact ⟨n, c, hna, ⟨hq0, hq1_eq⟩, surface_maximal_integral a n c hna q hq0 hq1_eq⟩
    refine ⟨⟨?_, ?_⟩, hsurf⟩
    · rintro ⟨S, hqS, hInt⟩
      exact frob_eq_of_integral p a q hq0 hq1 S hqS hInt
    · intro hap
      rcases hsurf hap with ⟨n, c, _, hq_mem, hMax⟩
      exact ⟨surface n c, hq_mem, hMax.2.1⟩
  refine ⟨hypersurface_criterion, poisson_laws_ham, h3, ?_⟩
  rcases exists_not_frob (K := K) p with ⟨a, ha⟩
  exact ⟨a, fun q hq0 hq1 hS => ha ((h3 a q hq0 hq1).1.mp hS)⟩

end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_239063_c2.main := OMA.P1.sol_aux
