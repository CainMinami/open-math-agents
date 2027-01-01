import OMAStatements.S_arxiv_2503_09909_c2

namespace Arxiv250309909C2

open Matrix OMA.S_arxiv_2503_09909_c2 Filter Topology

private lemma step_mul_unstep {F : Type} [CommRing F] (a : F) :
    step a * unstep a = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [step, unstep, mul_apply, Fin.sum_univ_two]

private lemma unstep_mul_step {F : Type} [CommRing F] (a : F) :
    unstep a * step a = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [step, unstep, mul_apply, Fin.sum_univ_two]

private lemma det_step {F : Type} [CommRing F] (a : F) : (step a).det = -1 := by
  simp [step, det_fin_two]

private lemma det_unstep {F : Type} [CommRing F] (a : F) : (unstep a).det = -1 := by
  simp [unstep, det_fin_two]

private lemma det_continuant {F : Type} [CommRing F] (period : List F) :
    (continuant period).det = (-1 : F) ^ period.length := by
  unfold continuant
  induction period with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, det_mul, det_step, ih, List.length_cons, pow_succ]
    ring

private lemma fixedBy_entries {K : Subfield ℝ} {A : Matrix (Fin 2) (Fin 2) K} {x : ℝ}
    (hx2 : x ^ 2 ∈ K) (hx : x ∉ K) (hfix : FixedBy A x) :
    A 0 0 = A 1 1 ∧ (A 0 1 : ℝ) = (A 1 0 : ℝ) * x ^ 2 := by
  unfold FixedBy at hfix
  have hrel : ((A 0 0 : ℝ) - (A 1 1 : ℝ)) * x = (A 1 0 : ℝ) * x ^ 2 - (A 0 1 : ℝ) := by
    linear_combination hfix
  have hsv : A 0 0 = A 1 1 := by
    by_contra hne
    have hsub : (A 0 0 : ℝ) - (A 1 1 : ℝ) ≠ 0 := by
      intro h0; exact hne (Subtype.ext (sub_eq_zero.mp h0))
    have hmem : x ∈ K := by
      have hx_eq : x = ((A 1 0 : ℝ) * x ^ 2 - (A 0 1 : ℝ)) / ((A 0 0 : ℝ) - (A 1 1 : ℝ)) := by
        field_simp [hsub]; linarith
      rw [hx_eq]
      exact K.div_mem (K.sub_mem (K.mul_mem (A 1 0).2 hx2) (A 0 1).2)
        (K.sub_mem (A 0 0).2 (A 1 1).2)
    exact hx hmem
  refine ⟨hsv, ?_⟩
  rw [hsv] at hrel
  linarith

private lemma parent_props (K : Subfield ℝ) (x : ℝ) (hx2 : x ^ 2 ∈ K) (hx : x ∉ K)
    (period : List K) (_ : period ≠ []) :
    (FixedBy (continuant period) x →
      ((continuant period) 0 0 : ℝ) ^ 2 -
          x ^ 2 * ((continuant period) 1 0 : ℝ) ^ 2 = (-1 : ℝ) ^ period.length) ∧
    ∀ a₀ : K, let M := step a₀ * continuant period
      FixedBy (M * unstep a₀) x →
        (M 0 1 : ℝ) ^ 2 - x ^ 2 * (M 1 1 : ℝ) ^ 2 = (-1 : ℝ) ^ period.length := by
  constructor
  · intro hfix
    obtain ⟨hdiag, hoff⟩ := fixedBy_entries hx2 hx hfix
    have hdet : ((continuant period).det : ℝ) = (-1 : ℝ) ^ period.length := by
      rw [det_continuant]; push_cast; rfl
    rw [det_fin_two] at hdet
    push_cast at hdet
    have hdiag' : ((continuant period) 1 1 : ℝ) = ((continuant period) 0 0 : ℝ) :=
      congrArg Subtype.val hdiag.symm
    rw [hdiag', hoff] at hdet
    linear_combination hdet
  · intro a₀ M hfix
    obtain ⟨hdiag, hoff⟩ := fixedBy_entries hx2 hx hfix
    have hdet : ((M * unstep a₀).det : ℝ) = (-1 : ℝ) ^ period.length := by
      change ((step a₀ * continuant period * unstep a₀).det : ℝ) = _
      rw [det_mul, det_mul, det_step, det_unstep, det_continuant]
      push_cast; ring
    have h00 : ((M * unstep a₀) 0 0 : ℝ) = (M 0 1 : ℝ) := by
      simp [unstep, mul_apply, Fin.sum_univ_two]
    have h10 : ((M * unstep a₀) 1 0 : ℝ) = (M 1 1 : ℝ) := by
      simp [unstep, mul_apply, Fin.sum_univ_two]
    rw [det_fin_two] at hdet
    push_cast at hdet
    have hdiag' : ((M * unstep a₀) 1 1 : ℝ) = ((M * unstep a₀) 0 0 : ℝ) :=
      congrArg Subtype.val hdiag.symm
    rw [hdiag', hoff, h00, h10] at hdet
    linear_combination hdet

-- Tower X n = 2 cos(2π / 2^(n+2)) and Eisenstein irreducibility

private lemma X_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : 0 < X n := by
  unfold X
  have hlt : 2 * Real.pi / (2 : ℝ) ^ (n + 2) < Real.pi / 2 := by
    have hpow : (4 : ℝ) < (2 : ℝ) ^ (n + 2) := by
      have : (2 : ℝ) ^ 2 < (2 : ℝ) ^ (n + 2) :=
        pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
      norm_num at this ⊢; exact this
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hpos : 0 < 2 * Real.pi / (2 : ℝ) ^ (n + 2) := by positivity
  have := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
  linarith

private lemma X_zero : X 0 = 0 := by
  unfold X
  have : 2 * Real.pi / (2 : ℝ) ^ 2 = Real.pi / 2 := by ring
  rw [this, Real.cos_pi_div_two, mul_zero]

private lemma X_nonneg (n : ℕ) : 0 ≤ X n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [X_zero]
  · exact (X_pos_of_pos hpos).le

private lemma X_lt_two (n : ℕ) : X n < 2 := by
  unfold X
  have hpos : 0 < 2 * Real.pi / (2 : ℝ) ^ (n + 2) := by positivity
  have hle : 2 * Real.pi / (2 : ℝ) ^ (n + 2) ≤ Real.pi / 2 := by
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
      have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n + 2) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      norm_num at this ⊢; exact this
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  have hcos : Real.cos (2 * Real.pi / (2 : ℝ) ^ (n + 2)) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, by linarith [Real.pi_pos]⟩ hpos
  rw [Real.cos_zero] at hcos
  linarith

private lemma X_sq_eq (n : ℕ) (hn : 1 ≤ n) : X n ^ 2 = X (n - 1) + 2 := by
  unfold X
  have htheta : 2 * (2 * Real.pi / (2 : ℝ) ^ (n + 2)) = 2 * Real.pi / (2 : ℝ) ^ ((n - 1) + 2) := by
    have hidx : n + 2 = ((n - 1) + 2) + 1 := by omega
    rw [hidx, pow_succ]
    ring
  have hcos := Real.cos_two_mul (2 * Real.pi / (2 : ℝ) ^ (n + 2))
  rw [htheta] at hcos
  linarith

private lemma O_le_O_succ (n : ℕ) (hn : 1 ≤ n) : O (n - 1) ≤ O n := by
  apply Subring.closure_le.mpr
  intro x hx
  simp only [Set.mem_singleton_iff] at hx
  subst hx
  have h : X (n - 1) = X n ^ 2 - 2 := by linarith [X_sq_eq n hn]
  rw [h]
  exact (O n).sub_mem ((O n).pow_mem (Subring.subset_closure (Set.mem_singleton _)) 2)
    (natCast_mem (O n) 2)

private lemma O_le_subfield (n : ℕ) : (O n : Set ℝ) ⊆ (Subfield.closure {X n} : Set ℝ) := by
  have hle : O n ≤ (Subfield.closure {X n}).toSubring :=
    Subring.closure_le.mpr (fun x hx => Subfield.subset_closure hx)
  exact fun _ hx => hle hx

private noncomputable def towerPoly : ℕ → Polynomial ℤ
  | 0 => Polynomial.X
  | n + 1 => (towerPoly n).comp (Polynomial.X ^ 2 - 2)

private lemma towerPoly_eval_X (n : ℕ) :
    ((towerPoly n).map (Int.castRingHom ℝ)).eval (X n) = 0 := by
  induction n with
  | zero =>
    simp [towerPoly, X_zero]
  | succ n ih =>
    simp only [towerPoly, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    have hsq : X (n + 1) ^ 2 - 2 = X n := by
      have := X_sq_eq (n + 1) (by omega)
      simp only [Nat.add_sub_cancel] at this
      linarith
    rw [hsq, ih]

private lemma towerPoly_props {n : ℕ} (hn : 1 ≤ n) :
    (towerPoly n).Monic ∧
    (towerPoly n).natDegree = 2 ^ n ∧
    (∀ k < 2 ^ n, (2 : ℤ) ∣ (towerPoly n).coeff k) ∧
    ¬ (4 : ℤ) ∣ (towerPoly n).coeff 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hp1 : towerPoly 1 = Polynomial.X ^ 2 - 2 := by
      simp [towerPoly]
    rw [hp1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff,
        show (Polynomial.X ^ 2 - 2 : Polynomial ℤ).natDegree = 2 by compute_degree!]
      simp [Polynomial.coeff_X_pow]
    · compute_degree!
    · intro k hk
      match k with
      | 0 => simp [Polynomial.coeff_X_pow]
      | 1 => simp [Polynomial.coeff_X_pow]
    · simp [Polynomial.coeff_X_pow]
  | succ n hn ih =>
    obtain ⟨hmon, hdeg, hdvd2, hndvd4⟩ := ih
    have hq_mon : (Polynomial.X ^ 2 - 2 : Polynomial ℤ).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff,
        show (Polynomial.X ^ 2 - 2 : Polynomial ℤ).natDegree = 2 by compute_degree!]
      simp [Polynomial.coeff_X_pow]
    have hq_deg : (Polynomial.X ^ 2 - 2 : Polynomial ℤ).natDegree = 2 := by compute_degree!
    have hdeg' : (towerPoly (n + 1)).natDegree = 2 ^ (n + 1) := by
      simp only [towerPoly]
      rw [Polynomial.natDegree_comp, hdeg, hq_deg, pow_succ]
    have hmon' : (towerPoly (n + 1)).Monic := by
      simp only [towerPoly]
      exact hmon.comp hq_mon (by rw [hq_deg]; norm_num)
    have hdvd2' : ∀ k < 2 ^ (n + 1), (2 : ℤ) ∣ (towerPoly (n + 1)).coeff k := by
      intro k hk
      have hmod : (towerPoly n).map (Int.castRingHom (ZMod 2)) = Polynomial.X ^ (2 ^ n) := by
        ext j
        rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
        by_cases hj : j = 2 ^ n
        · subst hj
          have hc : (towerPoly n).coeff (2 ^ n) = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
          simp [hc]
        · simp only [hj, ite_false]
          by_cases hlt : j < 2 ^ n
          · rcases hdvd2 j hlt with ⟨c, hc⟩
            rw [hc]; simp [show (2 : ZMod 2) = 0 by decide]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      have hmod' : (towerPoly (n + 1)).map (Int.castRingHom (ZMod 2)) = Polynomial.X ^ (2 ^ (n + 1)) := by
        simp only [towerPoly, Polynomial.map_comp, hmod, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_ofNat, Polynomial.pow_comp, Polynomial.X_comp]
        have h20 : (2 : Polynomial (ZMod 2)) = 0 := by
          rw [← Polynomial.C_ofNat, show (2 : ZMod 2) = 0 by decide, map_zero]
        rw [h20, sub_zero, ← pow_mul, ← pow_succ']
      have hcz : ((towerPoly (n + 1)).coeff k : ZMod 2) = 0 := by
        have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff k) hmod'
        simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow, Nat.ne_of_lt hk, ite_false] at this
        exact this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hcz
    have hndvd4' : ¬ (4 : ℤ) ∣ (towerPoly (n + 1)).coeff 0 := by
      have hc0 : (towerPoly (n + 1)).coeff 0 = (towerPoly n).eval (-2) := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simp [towerPoly]
      rw [hc0]
      have heval : (towerPoly n).eval (-2) =
          ∑ k ∈ Finset.range (2 ^ n + 1), (towerPoly n).coeff k * (-2 : ℤ) ^ k := by
        rw [Polynomial.eval_eq_sum_range, hdeg]
      have h4_diff : (4 : ℤ) ∣ ((towerPoly n).eval (-2) - (towerPoly n).coeff 0) := by
        rw [heval]
        have hsplit : ∑ k ∈ Finset.range (2 ^ n + 1), (towerPoly n).coeff k * (-2 : ℤ) ^ k =
            (towerPoly n).coeff 0 + ∑ k ∈ Finset.Ico 1 (2 ^ n + 1), (towerPoly n).coeff k * (-2 : ℤ) ^ k := by
          have := Finset.sum_range_succ' (fun k => (towerPoly n).coeff k * (-2 : ℤ) ^ k) (2 ^ n)
          simp only [pow_zero, mul_one] at this
          rw [this, add_comm]
          congr 1
          refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico]; omega
          · intro a _ b _ h; omega
          · intro b hb; simp only [Finset.mem_Ico] at hb; exact ⟨b - 1, by simp; omega, by omega⟩
          · intro k _; rfl
        rw [hsplit, add_sub_cancel_left]
        apply Finset.dvd_sum
        intro k hk
        simp only [Finset.mem_Ico] at hk
        by_cases htop : k = 2 ^ n
        · subst htop
          have hpow : 2 ≤ 2 ^ n := by
            have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
            omega
          have h4pow : (4 : ℤ) ∣ (-2 : ℤ) ^ (2 ^ n) := by
            refine dvd_trans ?_ (pow_dvd_pow (-2 : ℤ) hpow)
            norm_num
          exact dvd_mul_of_dvd_right h4pow _
        · have hlt : k < 2 ^ n := by omega
          have h2c : (2 : ℤ) ∣ (towerPoly n).coeff k := hdvd2 k hlt
          have h2p : (2 : ℤ) ∣ (-2 : ℤ) ^ k :=
            dvd_trans (by norm_num : (2 : ℤ) ∣ -2) (dvd_pow_self (-2 : ℤ) (by omega))
          exact mul_dvd_mul h2c h2p
      intro h4
      exact hndvd4 (by
        have := dvd_sub h4 h4_diff
        have heq : (towerPoly n).eval (-2) - ((towerPoly n).eval (-2) - (towerPoly n).coeff 0) =
            (towerPoly n).coeff 0 := by ring
        rwa [heq] at this)
    exact ⟨hmon', hdeg', hdvd2', hndvd4'⟩

private lemma towerPoly_irreducible_rat {n : ℕ} (hn : 1 ≤ n) :
    Irreducible ((towerPoly n).map (Int.castRingHom ℚ)) := by
  obtain ⟨hmon, hdeg, hdvd2, hndvd4⟩ := towerPoly_props hn
  have hP : (Ideal.span {(2 : ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)]
    exact Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hirr_int : Irreducible (towerPoly n) :=
    Polynomial.irreducible_of_eisenstein_criterion hP
      (by rw [hmon.leadingCoeff]; rw [Ideal.mem_span_singleton]; norm_num)
      (fun k hk => by
        rw [Ideal.mem_span_singleton]
        exact hdvd2 k (by
          rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg] at hk
          exact_mod_cast WithBot.coe_lt_coe.mp hk))
      (by rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
          exact_mod_cast pow_pos (by norm_num : 0 < 2) n)
      (by rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; norm_num; exact hndvd4)
      hmon.isPrimitive
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).mp hirr_int

private lemma finrank_adjoin_X (n : ℕ) :
    Module.finrank ℚ ↥(IntermediateField.adjoin ℚ ({X n} : Set ℝ)) = 2 ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [X_zero, pow_zero]
    have hbot : IntermediateField.adjoin ℚ ({(0 : ℝ)} : Set ℝ) = ⊥ := by
      rw [eq_bot_iff]
      exact IntermediateField.adjoin_le_iff.mpr (by simp)
    rw [hbot]
    exact IntermediateField.finrank_bot
  · obtain ⟨hmon, hdeg, _, _⟩ := towerPoly_props hn
    have hmon_q : ((towerPoly n).map (Int.castRingHom ℚ)).Monic := hmon.map _
    have hdeg_q : ((towerPoly n).map (Int.castRingHom ℚ)).natDegree = 2 ^ n := by
      rw [hmon.natDegree_map, hdeg]
    have hroot : Polynomial.aeval (X n) ((towerPoly n).map (Int.castRingHom ℚ)) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by
        ext k; simp
      rw [hcomp, ← Polynomial.eval_map]
      exact towerPoly_eval_X n
    have hint : IsIntegral ℚ (X n) := ⟨_, hmon_q, hroot⟩
    have hmin : minpoly ℚ (X n) = (towerPoly n).map (Int.castRingHom ℚ) :=
      (minpoly.eq_of_irreducible_of_monic (towerPoly_irreducible_rat hn) hroot hmon_q).symm
    rw [IntermediateField.adjoin.finrank hint, hmin, hdeg_q]

private lemma X_not_mem_prev_subfield {n : ℕ} (hn : 1 ≤ n) :
    X n ∉ Subfield.closure {X (n - 1)} := by
  intro hmem
  have hsub_if : Subfield.closure ({X (n - 1)} : Set ℝ) ≤
      (IntermediateField.adjoin ℚ ({X (n - 1)} : Set ℝ)).toSubfield :=
    Subfield.closure_le.mpr (fun x hx => IntermediateField.subset_adjoin ℚ _ hx)
  have hmem_if : X n ∈ IntermediateField.adjoin ℚ ({X (n - 1)} : Set ℝ) := hsub_if hmem
  have hle : IntermediateField.adjoin ℚ ({X n} : Set ℝ) ≤
      IntermediateField.adjoin ℚ ({X (n - 1)} : Set ℝ) :=
    IntermediateField.adjoin_le_iff.mpr (by simpa using hmem_if)
  have hfin_prev : Module.finrank ℚ ↥(IntermediateField.adjoin ℚ ({X (n - 1)} : Set ℝ)) =
      2 ^ (n - 1) := finrank_adjoin_X (n - 1)
  have hfin_cur : Module.finrank ℚ ↥(IntermediateField.adjoin ℚ ({X n} : Set ℝ)) =
      2 ^ n := finrank_adjoin_X n
  have hfd : FiniteDimensional ℚ ↥(IntermediateField.adjoin ℚ ({X (n - 1)} : Set ℝ)) := by
    have : Module.finrank ℚ ↥(IntermediateField.adjoin ℚ ({X (n - 1)} : Set ℝ)) ≠ 0 := by
      rw [hfin_prev]; exact pow_ne_zero _ (by norm_num)
    exact Module.finite_of_finrank_pos (Nat.pos_of_ne_zero this)
  have hle_fin : Module.finrank ℚ ↥(IntermediateField.adjoin ℚ ({X n} : Set ℝ)) ≤
      Module.finrank ℚ ↥(IntermediateField.adjoin ℚ ({X (n - 1)} : Set ℝ)) :=
    Submodule.finrank_mono (show
      (IntermediateField.adjoin ℚ ({X n} : Set ℝ)).toSubmodule ≤
      (IntermediateField.adjoin ℚ ({X (n - 1)} : Set ℝ)).toSubmodule from hle)
  rw [hfin_cur, hfin_prev] at hle_fin
  have hlt : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

private lemma unique_decomp {n : ℕ} (hn : 1 ≤ n) (e : ℝ) (he : e ∈ O n) :
    ∃! pq : ℝ × ℝ, pq.1 ∈ O (n - 1) ∧ pq.2 ∈ O (n - 1) ∧ e = pq.1 + X n * pq.2 := by
  let S : Subring ℝ :=
    { carrier := {x | ∃ p ∈ O (n - 1), ∃ q ∈ O (n - 1), x = p + X n * q}
      zero_mem' := ⟨0, (O (n - 1)).zero_mem, 0, (O (n - 1)).zero_mem, by ring⟩
      one_mem' := ⟨1, (O (n - 1)).one_mem, 0, (O (n - 1)).zero_mem, by ring⟩
      add_mem' := by
        rintro a b ⟨p1, hp1, q1, hq1, rfl⟩ ⟨p2, hp2, q2, hq2, rfl⟩
        exact ⟨p1 + p2, (O (n - 1)).add_mem hp1 hp2, q1 + q2, (O (n - 1)).add_mem hq1 hq2, by ring⟩
      neg_mem' := by
        rintro a ⟨p, hp, q, hq, rfl⟩
        exact ⟨-p, (O (n - 1)).neg_mem hp, -q, (O (n - 1)).neg_mem hq, by ring⟩
      mul_mem' := by
        rintro a b ⟨p1, hp1, q1, hq1, rfl⟩ ⟨p2, hp2, q2, hq2, rfl⟩
        have hX2 : X n ^ 2 ∈ O (n - 1) := by
          rw [X_sq_eq n hn]
          exact (O (n - 1)).add_mem (Subring.subset_closure (Set.mem_singleton _))
            (natCast_mem (O (n - 1)) 2)
        refine ⟨p1 * p2 + X n ^ 2 * (q1 * q2),
          (O (n - 1)).add_mem ((O (n - 1)).mul_mem hp1 hp2)
            ((O (n - 1)).mul_mem hX2 ((O (n - 1)).mul_mem hq1 hq2)),
          p1 * q2 + q1 * p2,
          (O (n - 1)).add_mem ((O (n - 1)).mul_mem hp1 hq2) ((O (n - 1)).mul_mem hq1 hp2),
          by ring⟩ }
  have hle : O n ≤ S := Subring.closure_le.mpr (by
    intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx
    exact ⟨0, (O (n - 1)).zero_mem, 1, (O (n - 1)).one_mem, by ring⟩)
  obtain ⟨p, hp, q, hq, rfl⟩ := hle he
  refine ⟨(p, q), ⟨hp, hq, rfl⟩, ?_⟩
  rintro ⟨p', q'⟩ ⟨hp', hq', heq⟩
  have hqeq : q' = q := by
    by_contra hne
    have hsub : q' - q ≠ 0 := sub_ne_zero.mpr hne
    have hX_eq : X n = (p - p') / (q' - q) := by
      field_simp [hsub]; linarith
    have hmem : X n ∈ Subfield.closure {X (n - 1)} := by
      rw [hX_eq]
      exact (Subfield.closure {X (n - 1)}).div_mem
        ((Subfield.closure {X (n - 1)}).sub_mem (O_le_subfield (n - 1) hp) (O_le_subfield (n - 1) hp'))
        ((Subfield.closure {X (n - 1)}).sub_mem (O_le_subfield (n - 1) hq') (O_le_subfield (n - 1) hq))
    exact X_not_mem_prev_subfield hn hmem
  subst hqeq
  have hpeq : p' = p := by linarith
  subst hpeq
  rfl

private lemma lin_indep_over_O {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (ha : a ∈ O (n - 1)) (hb : b ∈ O (n - 1)) (heq : a + X n * b = 0) :
    a = 0 ∧ b = 0 := by
  have hb0 : b = 0 := by
    by_contra hne
    have hX_eq : X n = -a / b := by field_simp [hne]; linarith
    have hmem : X n ∈ Subfield.closure {X (n - 1)} := by
      rw [hX_eq]
      exact (Subfield.closure {X (n - 1)}).div_mem
        ((Subfield.closure {X (n - 1)}).neg_mem (O_le_subfield (n - 1) ha))
        (O_le_subfield (n - 1) hb)
    exact X_not_mem_prev_subfield hn hmem
  subst hb0
  exact ⟨by linarith, rfl⟩

-- Convergence of Pell matrices E = ![![p, X^2 * q], ![q, p]]

private lemma pell_mat_pow_mulVec (p q x : ℝ) (m : ℕ) (u₀ w₀ : ℝ) :
    let E : Matrix (Fin 2) (Fin 2) ℝ := !![p, x ^ 2 * q; q, p]
    let c1 := (u₀ + x * w₀) / (2 * x)
    let c2 := (x * w₀ - u₀) / (2 * x)
    let lam1 := p + x * q
    let lam2 := p - x * q
    (x ≠ 0 →
      (E ^ m *ᵥ ![u₀, w₀]) 0 = c1 * lam1 ^ m * x - c2 * lam2 ^ m * x ∧
      (E ^ m *ᵥ ![u₀, w₀]) 1 = c1 * lam1 ^ m + c2 * lam2 ^ m) := by
  intro E c1 c2 lam1 lam2 hx
  induction m with
  | zero =>
    simp only [pow_zero, one_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    constructor
    · dsimp [c1, c2]; field_simp [hx]; ring
    · dsimp [c1, c2]; field_simp [hx]; ring
  | succ m ih =>
    obtain ⟨ih0, ih1⟩ := ih
    rw [pow_succ', ← mulVec_mulVec]
    have hstep : ∀ v : Fin 2 → ℝ,
        (E *ᵥ v) 0 = p * v 0 + x ^ 2 * q * v 1 ∧
        (E *ᵥ v) 1 = q * v 0 + p * v 1 := fun v => by
      constructor <;> simp [E, mulVec, dotProduct, Fin.sum_univ_two]
    constructor
    · rw [(hstep (E ^ m *ᵥ ![u₀, w₀])).1, ih0, ih1]
      dsimp [lam1, lam2]; rw [pow_succ, pow_succ]; ring
    · rw [(hstep (E ^ m *ᵥ ![u₀, w₀])).2, ih0, ih1]
      dsimp [lam1, lam2]; rw [pow_succ, pow_succ]; ring

private lemma pell_mat_converges {p q sX : ℝ} (hsX : sX ≠ 0) (hpq : 0 < p * q * sX)
    (_hnorm : p ^ 2 - sX ^ 2 * q ^ 2 = 1 ∨ p ^ 2 - sX ^ 2 * q ^ 2 = -1)
    {u₀ w₀ : ℝ} (hnondeg : u₀ + sX * w₀ ≠ 0) :
    let E : Matrix (Fin 2) (Fin 2) ℝ := !![p, sX ^ 2 * q; q, p]
    (∀ᶠ m in atTop, (E ^ m *ᵥ ![u₀, w₀]) 1 ≠ 0) ∧
    Tendsto (fun m => (E ^ m *ᵥ ![u₀, w₀]) 0 / (E ^ m *ᵥ ![u₀, w₀]) 1) atTop (nhds sX) := by
  intro E
  set c1 := (u₀ + sX * w₀) / (2 * sX)
  set c2 := (sX * w₀ - u₀) / (2 * sX)
  set lam1 := p + sX * q
  set lam2 := p - sX * q
  have hc1 : c1 ≠ 0 := div_ne_zero hnondeg (mul_ne_zero (by norm_num) hsX)
  have hlt : |lam2| < |lam1| := by
    have hdiff : lam1 ^ 2 - lam2 ^ 2 = 4 * (p * q * sX) := by dsimp [lam1, lam2]; ring
    have hpos : 0 < lam1 ^ 2 - lam2 ^ 2 := by linarith
    have hsq : |lam2| ^ 2 < |lam1| ^ 2 := by
      rw [sq_abs, sq_abs]; linarith
    nlinarith [abs_nonneg lam1, abs_nonneg lam2]
  have hlam1_ne : lam1 ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hlt; linarith [abs_nonneg lam2]
  have hratio_lt : |lam2 / lam1| < 1 := by
    rw [abs_div, div_lt_one (abs_pos.mpr hlam1_ne)]
    exact hlt
  have htend_pow : Tendsto (fun m : ℕ => (lam2 / lam1) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hratio_lt
  have htend_den : Tendsto (fun m : ℕ => 1 + (c2 / c1) * (lam2 / lam1) ^ m) atTop (nhds 1) := by
    have h := (htend_pow.const_mul (c2 / c1)).const_add 1
    simpa using h
  have htend_num : Tendsto (fun m : ℕ => sX - sX * (c2 / c1) * (lam2 / lam1) ^ m) atTop (nhds sX) := by
    have h := (htend_pow.const_mul (sX * (c2 / c1))).const_sub sX
    simpa using h
  have hev_den : ∀ᶠ m in atTop, 1 + (c2 / c1) * (lam2 / lam1) ^ m ≠ 0 :=
    htend_den.eventually (isOpen_ne.mem_nhds one_ne_zero)
  have heq_den : ∀ m : ℕ, (E ^ m *ᵥ ![u₀, w₀]) 1 = c1 * lam1 ^ m * (1 + (c2 / c1) * (lam2 / lam1) ^ m) := by
    intro m
    have h := (pell_mat_pow_mulVec p q sX m u₀ w₀ hsX).2
    rw [h]
    have hlm : lam1 ^ m * (lam2 / lam1) ^ m = lam2 ^ m := by
      rw [← mul_pow, mul_div_cancel₀ _ hlam1_ne]
    calc c1 * lam1 ^ m + c2 * lam2 ^ m
        = c1 * lam1 ^ m + (c1 * (c2 / c1)) * (lam1 ^ m * (lam2 / lam1) ^ m) := by
          rw [mul_div_cancel₀ _ hc1, hlm]
      _ = c1 * lam1 ^ m * (1 + (c2 / c1) * (lam2 / lam1) ^ m) := by ring
  have heq_num : ∀ m : ℕ, (E ^ m *ᵥ ![u₀, w₀]) 0 = c1 * lam1 ^ m * (sX - sX * (c2 / c1) * (lam2 / lam1) ^ m) := by
    intro m
    have h := (pell_mat_pow_mulVec p q sX m u₀ w₀ hsX).1
    rw [h]
    have hlm : lam1 ^ m * (lam2 / lam1) ^ m = lam2 ^ m := by
      rw [← mul_pow, mul_div_cancel₀ _ hlam1_ne]
    calc c1 * lam1 ^ m * sX - c2 * lam2 ^ m * sX
        = c1 * lam1 ^ m * sX - (c1 * (c2 / c1)) * (lam1 ^ m * (lam2 / lam1) ^ m) * sX := by
          rw [mul_div_cancel₀ _ hc1, hlm]
      _ = c1 * lam1 ^ m * (sX - sX * (c2 / c1) * (lam2 / lam1) ^ m) := by ring
  refine ⟨hev_den.mono (fun m hm => ?_), ?_⟩
  · rw [heq_den m]
    exact mul_ne_zero (mul_ne_zero hc1 (pow_ne_zero m hlam1_ne)) hm
  · have htend_q : Tendsto (fun m : ℕ =>
        (sX - sX * (c2 / c1) * (lam2 / lam1) ^ m) / (1 + (c2 / c1) * (lam2 / lam1) ^ m))
        atTop (nhds sX) := by
      have h := htend_num.div htend_den one_ne_zero
      rwa [div_one] at h
    refine htend_q.congr (fun m => ?_)
    rw [heq_num m, heq_den m]
    have hfac : c1 * lam1 ^ m ≠ 0 := mul_ne_zero hc1 (pow_ne_zero m hlam1_ne)
    exact (mul_div_mul_left _ _ hfac).symm

-- Matrix factorization for (1,2) and (0,3) continued fractions

private lemma convMat_succ (pre period : List ℝ) (k : ℕ) :
    convMat pre period (k + 1) = convMat pre period k * step (cfTerm pre period (k + 1)) := by
  unfold convMat
  rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]

private lemma convMat_12_even (a0 a1 a2 : ℝ) (m : ℕ) :
    convMat [a0] [a1, a2] (2 * m) =
      (step a0 * step a1 * step a2 * unstep a0) ^ m * step a0 := by
  induction m with
  | zero =>
    simp [convMat, cfTerm]
  | succ m ih =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, convMat_succ, convMat_succ, ih]
    have ht1 : cfTerm [a0] [a1, a2] (2 * m + 1) = a1 := by
      unfold cfTerm
      simp only [show ¬ 2 * m + 1 < 1 by omega, ↓reduceDIte,
        List.length_cons, List.length_nil, Nat.zero_lt_succ]
      have : (2 * m + 1 - 1) % 2 = 0 := by omega
      simp only [this, List.getElem_cons_zero]
    have ht2 : cfTerm [a0] [a1, a2] (2 * m + 1 + 1) = a2 := by
      unfold cfTerm
      simp only [show ¬ 2 * m + 1 + 1 < 1 by omega, ↓reduceDIte,
        List.length_cons, List.length_nil, Nat.zero_lt_succ]
      have : (2 * m + 1 + 1 - 1) % 2 = 1 := by omega
      simp only [this, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [ht1, ht2, pow_succ]
    calc (step a0 * step a1 * step a2 * unstep a0) ^ m * step a0 * step a1 * step a2
        = (step a0 * step a1 * step a2 * unstep a0) ^ m *
            (step a0 * step a1 * step a2 * (unstep a0 * step a0)) := by
          rw [unstep_mul_step, mul_one]; simp only [mul_assoc]
      _ = (step a0 * step a1 * step a2 * unstep a0) ^ m *
            (step a0 * step a1 * step a2 * unstep a0) * step a0 := by
          simp only [mul_assoc]

private lemma convMat_12_odd (a0 a1 a2 : ℝ) (m : ℕ) :
    convMat [a0] [a1, a2] (2 * m + 1) =
      (step a0 * step a1 * step a2 * unstep a0) ^ m * (step a0 * step a1) := by
  rw [convMat_succ, convMat_12_even]
  have ht1 : cfTerm [a0] [a1, a2] (2 * m + 1) = a1 := by
    unfold cfTerm
    simp only [show ¬ 2 * m + 1 < 1 by omega, ↓reduceDIte,
      List.length_cons, List.length_nil, Nat.zero_lt_succ]
    have : (2 * m + 1 - 1) % 2 = 0 := by omega
    simp only [this, List.getElem_cons_zero]
  rw [ht1, mul_assoc]

private lemma convMat_03_mod (a1 a2 a3 : ℝ) (m : ℕ) :
    let E := step a1 * step a2 * step a3
    convMat [] [a1, a2, a3] (3 * m) = E ^ m * step a1 ∧
    convMat [] [a1, a2, a3] (3 * m + 1) = E ^ m * (step a1 * step a2) ∧
    convMat [] [a1, a2, a3] (3 * m + 2) = E ^ m * E := by
  intro E
  have ht0 : ∀ k, cfTerm [] [a1, a2, a3] (3 * k) = a1 := fun k => by
    unfold cfTerm; simp [show (3 * k) % 3 = 0 by omega]
  have ht1 : ∀ k, cfTerm [] [a1, a2, a3] (3 * k + 1) = a2 := fun k => by
    unfold cfTerm; simp [show (3 * k + 1) % 3 = 1 by omega]
  have ht2 : ∀ k, cfTerm [] [a1, a2, a3] (3 * k + 2) = a3 := fun k => by
    unfold cfTerm; simp [show (3 * k + 2) % 3 = 2 by omega]
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp [convMat, ht0 0]
    · rw [convMat_succ]; simp [convMat, ht0 0, ht1 0]
    · rw [convMat_succ, convMat_succ]; simp [convMat, E, ht0 0, ht1 0, ht2 0, mul_assoc]
  | succ m ih =>
    have h0 : convMat [] [a1, a2, a3] (3 * (m + 1)) = E ^ (m + 1) * step a1 := by
      have : 3 * (m + 1) = (3 * m + 2) + 1 := by omega
      rw [this, convMat_succ, ih.2.2, ← this, ht0 (m + 1), pow_succ]
    have h1 : convMat [] [a1, a2, a3] (3 * (m + 1) + 1) = E ^ (m + 1) * (step a1 * step a2) := by
      rw [convMat_succ, h0, ht1 (m + 1), mul_assoc]
    have h2 : convMat [] [a1, a2, a3] (3 * (m + 1) + 2) = E ^ (m + 1) * E := by
      rw [convMat_succ, h1, ht2 (m + 1)]
      simp only [E, mul_assoc]
    exact ⟨h0, h1, h2⟩

private lemma converges_of_mod2 {pre period : List ℝ} {x : ℝ}
    (h0 : (∀ᶠ m in atTop, convMat pre period (2 * m) 1 0 ≠ 0) ∧
          Tendsto (fun m => convMat pre period (2 * m) 0 0 / convMat pre period (2 * m) 1 0) atTop (nhds x))
    (h1 : (∀ᶠ m in atTop, convMat pre period (2 * m + 1) 1 0 ≠ 0) ∧
          Tendsto (fun m => convMat pre period (2 * m + 1) 0 0 / convMat pre period (2 * m + 1) 1 0) atTop (nhds x)) :
    ConvergesTo pre period x := by
  constructor
  · obtain ⟨N0, hN0⟩ := eventually_atTop.mp h0.1
    obtain ⟨N1, hN1⟩ := eventually_atTop.mp h1.1
    refine eventually_atTop.mpr ⟨2 * max N0 N1, fun k hk => ?_⟩
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by omega]
      exact hN0 m (by omega)
    · exact hN1 m (by omega)
  · rw [Metric.tendsto_atTop] at h0 h1 ⊢
    intro ε hε
    obtain ⟨N0, hN0⟩ := h0.2 ε hε
    obtain ⟨N1, hN1⟩ := h1.2 ε hε
    refine ⟨2 * max N0 N1, fun k hk => ?_⟩
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by omega]
      exact hN0 m (by omega)
    · exact hN1 m (by omega)

private lemma converges_of_mod3 {pre period : List ℝ} {x : ℝ}
    (h0 : (∀ᶠ m in atTop, convMat pre period (3 * m) 1 0 ≠ 0) ∧
          Tendsto (fun m => convMat pre period (3 * m) 0 0 / convMat pre period (3 * m) 1 0) atTop (nhds x))
    (h1 : (∀ᶠ m in atTop, convMat pre period (3 * m + 1) 1 0 ≠ 0) ∧
          Tendsto (fun m => convMat pre period (3 * m + 1) 0 0 / convMat pre period (3 * m + 1) 1 0) atTop (nhds x))
    (h2 : (∀ᶠ m in atTop, convMat pre period (3 * m + 2) 1 0 ≠ 0) ∧
          Tendsto (fun m => convMat pre period (3 * m + 2) 0 0 / convMat pre period (3 * m + 2) 1 0) atTop (nhds x)) :
    ConvergesTo pre period x := by
  constructor
  · obtain ⟨N0, hN0⟩ := eventually_atTop.mp h0.1
    obtain ⟨N1, hN1⟩ := eventually_atTop.mp h1.1
    obtain ⟨N2, hN2⟩ := eventually_atTop.mp h2.1
    refine eventually_atTop.mpr ⟨3 * max (max N0 N1) N2, fun k hk => ?_⟩
    have hm : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
    have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rw [hm]
    rcases hrem with hr | hr | hr <;> rw [hr]
    · exact hN0 (k / 3) (by omega)
    · exact hN1 (k / 3) (by omega)
    · exact hN2 (k / 3) (by omega)
  · rw [Metric.tendsto_atTop] at h0 h1 h2 ⊢
    intro ε hε
    obtain ⟨N0, hN0⟩ := h0.2 ε hε
    obtain ⟨N1, hN1⟩ := h1.2 ε hε
    obtain ⟨N2, hN2⟩ := h2.2 ε hε
    refine ⟨3 * max (max N0 N1) N2, fun k hk => ?_⟩
    have hm : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
    have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rw [hm]
    rcases hrem with hr | hr | hr <;> rw [hr]
    · exact hN0 (k / 3) (by omega)
    · exact hN1 (k / 3) (by omega)
    · exact hN2 (k / 3) (by omega)

private lemma mul_col0_eq_mulVec (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A * B) 0 0 = (A *ᵥ ![B 0 0, B 1 0]) 0 ∧
    (A * B) 1 0 = (A *ᵥ ![B 0 0, B 1 0]) 1 := by
  constructor <;> simp [mul_apply, mulVec, dotProduct, Fin.sum_univ_two]

private lemma fixedBy_of_subseq_converge {E : Matrix (Fin 2) (Fin 2) ℝ}
    {f : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ}
    (hf : ∀ m, f (m + 1) = E * f m)
    (hev : ∀ᶠ m in atTop, f m 1 0 ≠ 0)
    (htend : Tendsto (fun m => f m 0 0 / f m 1 0) atTop (nhds x))
    (hdenom : E 1 0 * x + E 1 1 ≠ 0) :
    E 0 0 * x + E 0 1 = x * (E 1 0 * x + E 1 1) := by
  have htend_shift : Tendsto (fun m => f (m + 1) 0 0 / f (m + 1) 1 0) atTop (nhds x) :=
    htend.comp (tendsto_add_atTop_nat 1)
  have htend_rhs : Tendsto (fun m => (E 0 0 * (f m 0 0 / f m 1 0) + E 0 1) /
      (E 1 0 * (f m 0 0 / f m 1 0) + E 1 1)) atTop
      (nhds ((E 0 0 * x + E 0 1) / (E 1 0 * x + E 1 1))) :=
    ((htend.const_mul (E 0 0)).add_const (E 0 1)).div
      ((htend.const_mul (E 1 0)).add_const (E 1 1)) hdenom
  have htend_lhs : Tendsto (fun m => (E 0 0 * (f m 0 0 / f m 1 0) + E 0 1) /
      (E 1 0 * (f m 0 0 / f m 1 0) + E 1 1)) atTop (nhds x) := by
    refine htend_shift.congr' (hev.mono (fun m hm => ?_))
    rw [hf m]
    have h00 : (E * f m) 0 0 = E 0 0 * f m 0 0 + E 0 1 * f m 1 0 := by
      simp [mul_apply, Fin.sum_univ_two]
    have h10 : (E * f m) 1 0 = E 1 0 * f m 0 0 + E 1 1 * f m 1 0 := by
      simp [mul_apply, Fin.sum_univ_two]
    rw [h00, h10]
    field_simp [hm]
  have heq : x = (E 0 0 * x + E 0 1) / (E 1 0 * x + E 1 1) :=
    tendsto_nhds_unique htend_lhs htend_rhs
  have hdenom' : x * E 1 0 + E 1 1 ≠ 0 := by rwa [mul_comm]
  rw [eq_div_iff hdenom] at heq
  linarith

private lemma keytheorem_12 {n : ℕ} (hn : 1 ≤ n) {a0 a1 a2 : ℝ}
    (ha0 : a0 ∈ O (n - 1)) (ha1 : a1 ∈ O (n - 1)) (ha2 : a2 ∈ O (n - 1)) :
    ConvergesTo [a0] [a1, a2] (X n) ↔
      ∃ p q : ℝ, InREPos n p q ∧ 0 < p * q ∧
        a1 = q ∧ p - 1 = a0 * q ∧ a2 = 2 * a0 := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := step a0 * step a1 * step a2 * unstep a0
  have hE_entries : E 0 0 = a0 * a1 + 1 ∧
      E 0 1 = a0 * (a1 * a2 + 1) + a2 - a0 * (a0 * a1 + 1) ∧
      E 1 0 = a1 ∧
      E 1 1 = a1 * a2 + 1 - a0 * a1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp [E, step, unstep]; try ring
  constructor
  · intro hconv
    have hXpos : 0 < X n := X_pos_of_pos hn
    have hdetE : E.det = 1 := by
      simp [E, step, unstep]; ring
    have hE_mem : ∀ i j, E i j ∈ O (n - 1) := by
      intro i j
      fin_cases i <;> fin_cases j
      · change E 0 0 ∈ O (n - 1); rw [hE_entries.1]
        exact (O (n - 1)).add_mem ((O (n - 1)).mul_mem ha0 ha1) (O (n - 1)).one_mem
      · change E 0 1 ∈ O (n - 1); rw [hE_entries.2.1]
        have h12 := (O (n - 1)).add_mem ((O (n - 1)).mul_mem ha1 ha2) (O (n - 1)).one_mem
        have h01 := (O (n - 1)).add_mem ((O (n - 1)).mul_mem ha0 ha1) (O (n - 1)).one_mem
        exact (O (n - 1)).sub_mem ((O (n - 1)).add_mem ((O (n - 1)).mul_mem ha0 h12) ha2)
          ((O (n - 1)).mul_mem ha0 h01)
      · change E 1 0 ∈ O (n - 1); rw [hE_entries.2.2.1]; exact ha1
      · change E 1 1 ∈ O (n - 1); rw [hE_entries.2.2.2]
        exact (O (n - 1)).sub_mem
          ((O (n - 1)).add_mem ((O (n - 1)).mul_mem ha1 ha2) (O (n - 1)).one_mem)
          ((O (n - 1)).mul_mem ha0 ha1)
    have hdenom : E 1 0 * X n + E 1 1 ≠ 0 := by
      intro hz
      obtain ⟨h11, h10⟩ := lin_indep_over_O hn (hE_mem 1 1) (hE_mem 1 0) (by linarith)
      have hdet0 : E.det = 0 := by
        rw [det_fin_two, h10, h11]; ring
      linarith
    have hfix : E 0 0 * X n + E 0 1 = X n * (E 1 0 * X n + E 1 1) := by
      refine fixedBy_of_subseq_converge (E := E) (f := fun m => convMat [a0] [a1, a2] (2 * m))
        (fun m => by
          rw [convMat_12_even, convMat_12_even, pow_succ', mul_assoc])
        ((tendsto_atTop_mono (fun m : ℕ => show m ≤ 2 * m by omega) tendsto_id).eventually hconv.1)
        (hconv.2.comp (tendsto_atTop_mono (fun m : ℕ => show m ≤ 2 * m by omega) tendsto_id))
        hdenom
    have hX2_mem : X n ^ 2 ∈ O (n - 1) := by
      rw [X_sq_eq n hn]
      exact (O (n - 1)).add_mem (Subring.subset_closure (Set.mem_singleton _))
        (natCast_mem (O (n - 1)) 2)
    have hrel : (E 0 1 - X n ^ 2 * E 1 0) + X n * (E 0 0 - E 1 1) = 0 := by
      linear_combination hfix
    obtain ⟨hoff, hdiag⟩ := lin_indep_over_O hn
      ((O (n - 1)).sub_mem (hE_mem 0 1) ((O (n - 1)).mul_mem hX2_mem (hE_mem 1 0)))
      ((O (n - 1)).sub_mem (hE_mem 0 0) (hE_mem 1 1))
      hrel
    set p := E 0 0
    set q := E 1 0
    have hE_eq : E = !![p, X n ^ 2 * q; q, p] := by
      ext i j; fin_cases i <;> fin_cases j <;> dsimp [p, q] <;> linarith
    have hnorm : p ^ 2 - X n ^ 2 * q ^ 2 = 1 := by
      have : E.det = p ^ 2 - X n ^ 2 * q ^ 2 := by
        rw [hE_eq, det_fin_two]; simp; ring
      linarith
    have hq_ne : q ≠ 0 := by
      intro hq0
      have ha1_0 : a1 = 0 := by linarith [hE_entries.2.2.1]
      have hp1 : p = 1 := by
        have he00 : p = a0 * a1 + 1 := hE_entries.1
        rw [ha1_0] at he00; linarith
      have hconv0 : Tendsto (fun m => convMat [a0] [a1, a2] (2 * m) 0 0 /
          convMat [a0] [a1, a2] (2 * m) 1 0) atTop (nhds a0) := by
        have hconst : ∀ m, convMat [a0] [a1, a2] (2 * m) = step a0 := by
          intro m
          rw [convMat_12_even]
          change E ^ m * step a0 = step a0
          rw [hE_eq, hp1, hq0]
          have hI : (!![(1 : ℝ), X n ^ 2 * 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp
          rw [hI, one_pow, one_mul]
        have : (fun m => convMat [a0] [a1, a2] (2 * m) 0 0 /
            convMat [a0] [a1, a2] (2 * m) 1 0) = fun _ => a0 := by
          ext m; rw [hconst m]; simp [step]
        rw [this]; exact tendsto_const_nhds
      have hXa0 : X n = a0 := tendsto_nhds_unique
        (hconv.2.comp (tendsto_atTop_mono (fun m : ℕ => show m ≤ 2 * m by omega) tendsto_id)) hconv0
      exact X_not_mem_prev_subfield hn (hXa0 ▸ O_le_subfield (n - 1) ha0)
    have hp_ne : p ≠ 0 := by
      intro hp0; nlinarith [sq_nonneg (X n * q)]
    have hpq_ne : p * q ≠ 0 := mul_ne_zero hp_ne hq_ne
    have hpq_pos : 0 < p * q := by
      by_contra hle
      have hneg : p * q < 0 := lt_of_le_of_ne (not_lt.mp hle) hpq_ne
      have hpc := pell_mat_converges (p := p) (q := q) (sX := -X n) (neg_ne_zero.mpr hXpos.ne')
        (by nlinarith) (Or.inl (by ring_nf; linear_combination hnorm))
        (u₀ := a0) (w₀ := 1)
        (by
          intro hz
          obtain ⟨_, h10⟩ := lin_indep_over_O hn ha0 ((O (n - 1)).neg_mem (O (n - 1)).one_mem) (by linarith)
          exact one_ne_zero (by linarith : (1 : ℝ) = 0))
      have hE_eq' : E = !![p, (-X n) ^ 2 * q; q, p] := by
        rw [hE_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
      have hlim_neg : Tendsto (fun m => convMat [a0] [a1, a2] (2 * m) 0 0 /
          convMat [a0] [a1, a2] (2 * m) 1 0) atTop (nhds (-X n)) := by
        refine hpc.2.congr (fun m => ?_)
        symm
        rw [convMat_12_even]
        change (E ^ m * step a0) 0 0 / (E ^ m * step a0) 1 0 = _
        rw [hE_eq']
        obtain ⟨h0, h1⟩ := mul_col0_eq_mulVec
          ((!![p, (-X n) ^ 2 * q; q, p] : Matrix (Fin 2) (Fin 2) ℝ) ^ m) (step a0)
        rw [h0, h1]; simp [step]
      have hlim_pos := hconv.2.comp (tendsto_atTop_mono (fun m : ℕ => show m ≤ 2 * m by omega) tendsto_id)
      have := tendsto_nhds_unique hlim_pos hlim_neg
      linarith
    have ha1_eq : a1 = q := hE_entries.2.2.1.symm
    have hp1_eq : p - 1 = a0 * q := by
      rw [← ha1_eq]; linarith [hE_entries.1]
    have ha2_eq : a2 = 2 * a0 := by
      have hdiag' : p = E 1 1 := by linarith
      rw [hE_entries.1, hE_entries.2.2.2] at hdiag'
      have hfac : a1 * (a2 - 2 * a0) = 0 := by linear_combination -hdiag'
      have ha1_ne : a1 ≠ 0 := ha1_eq.symm ▸ hq_ne
      linarith [(mul_eq_zero.mp hfac).resolve_left ha1_ne]
    exact ⟨p, q, ⟨hE_mem 0 0, hE_mem 1 0, hnorm⟩, hpq_pos, ha1_eq, hp1_eq, ha2_eq⟩
  · rintro ⟨p, q, ⟨hp, hq, hnorm⟩, hpq_pos, ha1_eq, hp1, ha2_eq⟩
    have hXpos : 0 < X n := X_pos_of_pos hn
    have hE_eq : E = !![p, X n ^ 2 * q; q, p] := by
      ext i j; fin_cases i <;> fin_cases j
      · change E 0 0 = p; rw [hE_entries.1, ha1_eq]; linarith
      · change E 0 1 = X n ^ 2 * q; rw [hE_entries.2.1, ha1_eq, ha2_eq]
        have hq_ne : q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hpq_pos; linarith
        have h00 : q * (a0 * (q * (2 * a0) + 1) + 2 * a0 - a0 * (a0 * q + 1) - X n ^ 2 * q) = 0 := by
          have hp_eq : p = a0 * q + 1 := by linarith
          rw [hp_eq] at hnorm
          linear_combination hnorm
        have := (mul_eq_zero.mp h00).resolve_left hq_ne
        linarith
      · change E 1 0 = q; rw [hE_entries.2.2.1, ha1_eq]
      · change E 1 1 = p; rw [hE_entries.2.2.2, ha1_eq, ha2_eq]; linarith
    have h0 := pell_mat_converges (p := p) (q := q) (sX := X n) hXpos.ne'
      (mul_pos hpq_pos hXpos) (Or.inl hnorm) (u₀ := a0) (w₀ := 1)
      (fun hz => one_ne_zero (lin_indep_over_O hn ha0 (O (n - 1)).one_mem (by linarith)).2)
    have h1 := pell_mat_converges (p := p) (q := q) (sX := X n) hXpos.ne'
      (mul_pos hpq_pos hXpos) (Or.inl hnorm) (u₀ := a0 * q + 1) (w₀ := q)
      (fun hz => by
        obtain ⟨h1, hq0⟩ := lin_indep_over_O hn
          ((O (n - 1)).add_mem ((O (n - 1)).mul_mem ha0 hq) (O (n - 1)).one_mem) hq
          (by linarith)
        rw [hq0, mul_zero, zero_add] at h1
        exact one_ne_zero h1)
    apply converges_of_mod2
    · constructor
      · refine h0.1.mono (fun m hm => ?_)
        rw [convMat_12_even]
        change (E ^ m * step a0) 1 0 ≠ 0
        rw [hE_eq, (mul_col0_eq_mulVec _ (step a0)).2]; simpa [step] using hm
      · refine h0.2.congr (fun m => ?_)
        symm
        rw [convMat_12_even]
        change (E ^ m * step a0) 0 0 / (E ^ m * step a0) 1 0 = _
        rw [hE_eq]
        obtain ⟨h0a, h1a⟩ := mul_col0_eq_mulVec
          ((!![p, X n ^ 2 * q; q, p] : Matrix (Fin 2) (Fin 2) ℝ) ^ m) (step a0)
        rw [h0a, h1a]; simp [step]
    · constructor
      · refine h1.1.mono (fun m hm => ?_)
        rw [convMat_12_odd]
        change (E ^ m * (step a0 * step a1)) 1 0 ≠ 0
        rw [hE_eq, ha1_eq, (mul_col0_eq_mulVec _ (step a0 * step q)).2]
        have hs : (step a0 * step q) 0 0 = a0 * q + 1 ∧ (step a0 * step q) 1 0 = q := by
          constructor <;> simp [step, mul_apply, Fin.sum_univ_two]
        rw [hs.1, hs.2]; exact hm
      · refine h1.2.congr (fun m => ?_)
        symm
        rw [convMat_12_odd]
        change (E ^ m * (step a0 * step a1)) 0 0 / (E ^ m * (step a0 * step a1)) 1 0 = _
        rw [hE_eq, ha1_eq]
        obtain ⟨h0a, h1a⟩ := mul_col0_eq_mulVec
          ((!![p, X n ^ 2 * q; q, p] : Matrix (Fin 2) (Fin 2) ℝ) ^ m) (step a0 * step q)
        have hs : (step a0 * step q) 0 0 = a0 * q + 1 ∧ (step a0 * step q) 1 0 = q := by
          constructor <;> simp [step, mul_apply, Fin.sum_univ_two]
        rw [h0a, h1a, hs.1, hs.2]

private lemma defPoly_03 {n : ℕ} (hn : 1 ≤ n) {a1 a2 a3 : ℝ}
    (h1 : a1 * a2 + 1 = X n ^ 2 * (a2 * a3 + 1))
    (h2 : a2 ^ 2 - X n ^ 2 * (a2 * a3 + 1) ^ 2 = -1) :
    a1 * a2 * a3 + a1 + a3 = a2 := by
  have hX2 : 2 ≤ X n ^ 2 := by rw [X_sq_eq n hn]; linarith [X_nonneg (n - 1)]
  have ha2_ne : a2 ≠ 0 := by
    intro h0; rw [h0] at h2; linarith
  have hprod : a2 * (a1 * a2 * a3 + a1 + a3 - a2) = 0 := by
    linear_combination (a2 * a3 + 1) * h1 - h2
  linarith [(mul_eq_zero.mp hprod).resolve_left ha2_ne]

private lemma keytheorem_03 {n : ℕ} (hn : 1 ≤ n) {a1 a2 a3 : ℝ}
    (ha1 : a1 ∈ O (n - 1)) (ha2 : a2 ∈ O (n - 1)) (ha3 : a3 ∈ O (n - 1)) :
    ConvergesTo [] [a1, a2, a3] (X n) ↔
      ∃ p q : ℝ, InRENeg n p q ∧ 0 < p * q ∧
        a2 = p ∧ q - 1 = a3 * p ∧ X n ^ 2 * q - 1 = a1 * p := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := step a1 * step a2 * step a3
  have hE_entries : E 0 0 = a1 * a2 * a3 + a1 + a3 ∧
      E 0 1 = a1 * a2 + 1 ∧
      E 1 0 = a2 * a3 + 1 ∧
      E 1 1 = a2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp [E, step]; try ring
  constructor
  · intro hconv
    have hXpos : 0 < X n := X_pos_of_pos hn
    have hdetE : E.det = -1 := by
      simp [E, step]; ring
    have hE_mem : ∀ i j, E i j ∈ O (n - 1) := by
      intro i j
      fin_cases i <;> fin_cases j
      · change E 0 0 ∈ O (n - 1); rw [hE_entries.1]
        exact (O (n - 1)).add_mem
          ((O (n - 1)).add_mem ((O (n - 1)).mul_mem ((O (n - 1)).mul_mem ha1 ha2) ha3) ha1) ha3
      · change E 0 1 ∈ O (n - 1); rw [hE_entries.2.1]
        exact (O (n - 1)).add_mem ((O (n - 1)).mul_mem ha1 ha2) (O (n - 1)).one_mem
      · change E 1 0 ∈ O (n - 1); rw [hE_entries.2.2.1]
        exact (O (n - 1)).add_mem ((O (n - 1)).mul_mem ha2 ha3) (O (n - 1)).one_mem
      · change E 1 1 ∈ O (n - 1); rw [hE_entries.2.2.2]; exact ha2
    have hdenom : E 1 0 * X n + E 1 1 ≠ 0 := by
      intro hz
      obtain ⟨h11, h10⟩ := lin_indep_over_O hn (hE_mem 1 1) (hE_mem 1 0) (by linarith)
      have hdet0 : E.det = 0 := by rw [det_fin_two, h10, h11]; ring
      linarith
    have hfix : E 0 0 * X n + E 0 1 = X n * (E 1 0 * X n + E 1 1) := by
      refine fixedBy_of_subseq_converge (E := E)
        (f := fun m => convMat [] [a1, a2, a3] (3 * m))
        (fun m => by
          rw [(convMat_03_mod a1 a2 a3 (m + 1)).1, (convMat_03_mod a1 a2 a3 m).1,
            pow_succ', mul_assoc])
        ((tendsto_atTop_mono (fun m : ℕ => show m ≤ 3 * m by omega) tendsto_id).eventually hconv.1)
        (hconv.2.comp (tendsto_atTop_mono (fun m : ℕ => show m ≤ 3 * m by omega) tendsto_id))
        hdenom
    have hX2_mem : X n ^ 2 ∈ O (n - 1) := by
      rw [X_sq_eq n hn]
      exact (O (n - 1)).add_mem (Subring.subset_closure (Set.mem_singleton _))
        (natCast_mem (O (n - 1)) 2)
    have hrel : (E 0 1 - X n ^ 2 * E 1 0) + X n * (E 0 0 - E 1 1) = 0 := by
      linear_combination hfix
    obtain ⟨hoff, hdiag⟩ := lin_indep_over_O hn
      ((O (n - 1)).sub_mem (hE_mem 0 1) ((O (n - 1)).mul_mem hX2_mem (hE_mem 1 0)))
      ((O (n - 1)).sub_mem (hE_mem 0 0) (hE_mem 1 1))
      hrel
    set p := E 1 1
    set q := E 1 0
    have hE_eq : E = !![p, X n ^ 2 * q; q, p] := by
      ext i j; fin_cases i <;> fin_cases j <;> dsimp [p, q] <;> linarith
    have hnorm : p ^ 2 - X n ^ 2 * q ^ 2 = -1 := by
      have : E.det = p ^ 2 - X n ^ 2 * q ^ 2 := by
        rw [hE_eq, det_fin_two]; simp; ring
      linarith
    have hX2_ge : 2 ≤ X n ^ 2 := by rw [X_sq_eq n hn]; linarith [X_nonneg (n - 1)]
    have hq_ne : q ≠ 0 := by
      intro hq0; rw [hq0] at hnorm; nlinarith [sq_nonneg p]
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hq1 : q = 1 := by
        have := hE_entries.2.2.1
        have ha2_0 : a2 = 0 := by linarith [hE_entries.2.2.2]
        rw [ha2_0] at this; linarith
      rw [hp0, hq1] at hnorm
      linarith
    have hpq_pos : 0 < p * q := by
      by_contra hle
      have hneg : p * q < 0 := lt_of_le_of_ne (not_lt.mp hle) (mul_ne_zero hp_ne hq_ne)
      have hpc := pell_mat_converges (p := p) (q := q) (sX := -X n) (neg_ne_zero.mpr hXpos.ne')
        (by nlinarith) (Or.inr (by ring_nf; linear_combination hnorm))
        (u₀ := a1) (w₀ := 1)
        (fun hz => by
          obtain ⟨_, h10⟩ := lin_indep_over_O hn ha1 ((O (n - 1)).neg_mem (O (n - 1)).one_mem) (by linarith)
          exact one_ne_zero (by linarith : (1 : ℝ) = 0))
      have hE_eq' : E = !![p, (-X n) ^ 2 * q; q, p] := by
        rw [hE_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
      have hlim_neg : Tendsto (fun m => convMat [] [a1, a2, a3] (3 * m) 0 0 /
          convMat [] [a1, a2, a3] (3 * m) 1 0) atTop (nhds (-X n)) := by
        refine hpc.2.congr (fun m => ?_)
        symm
        rw [(convMat_03_mod a1 a2 a3 m).1]
        change (E ^ m * step a1) 0 0 / (E ^ m * step a1) 1 0 = _
        rw [hE_eq']
        obtain ⟨h0, h1⟩ := mul_col0_eq_mulVec
          ((!![p, (-X n) ^ 2 * q; q, p] : Matrix (Fin 2) (Fin 2) ℝ) ^ m) (step a1)
        rw [h0, h1]; simp [step]
      have hlim_pos := hconv.2.comp (tendsto_atTop_mono (fun m : ℕ => show m ≤ 3 * m by omega) tendsto_id)
      have := tendsto_nhds_unique hlim_pos hlim_neg
      linarith
    exact ⟨p, q, ⟨hE_mem 1 1, hE_mem 1 0, hnorm⟩, hpq_pos,
      hE_entries.2.2.2.symm,
      by rw [hE_entries.2.2.1, hE_entries.2.2.2]; ring,
      by rw [hE_entries.2.2.2]; linarith [hE_entries.2.1, hoff]⟩
  · rintro ⟨p, q, ⟨hp, hq, hnorm⟩, hpq_pos, ha2_eq, hq1, hXq1⟩
    have hXpos : 0 < X n := X_pos_of_pos hn
    have ha12 : a1 * a2 + 1 = X n ^ 2 * (a2 * a3 + 1) := by
      rw [ha2_eq]; linear_combination -hXq1 + X n ^ 2 * hq1
    have hnorm' : a2 ^ 2 - X n ^ 2 * (a2 * a3 + 1) ^ 2 = -1 := by
      have : a2 * a3 + 1 = q := by rw [ha2_eq]; linarith
      rw [this, ha2_eq]; exact hnorm
    have hdiag := defPoly_03 hn ha12 hnorm'
    have hE_eq : E = !![p, X n ^ 2 * q; q, p] := by
      ext i j; fin_cases i <;> fin_cases j
      · change E 0 0 = p; rw [hE_entries.1, hdiag, ha2_eq]
      · change E 0 1 = X n ^ 2 * q; rw [hE_entries.2.1, ha2_eq]; linarith
      · change E 1 0 = q; rw [hE_entries.2.2.1, ha2_eq]; linarith
      · change E 1 1 = p; rw [hE_entries.2.2.2, ha2_eq]
    have h0 := pell_mat_converges (p := p) (q := q) (sX := X n) hXpos.ne'
      (mul_pos hpq_pos hXpos) (Or.inr hnorm) (u₀ := a1) (w₀ := 1)
      (fun hz => one_ne_zero (lin_indep_over_O hn ha1 (O (n - 1)).one_mem (by linarith)).2)
    have h1 := pell_mat_converges (p := p) (q := q) (sX := X n) hXpos.ne'
      (mul_pos hpq_pos hXpos) (Or.inr hnorm) (u₀ := a1 * a2 + 1) (w₀ := a2)
      (fun hz => by
        obtain ⟨_, ha2_0⟩ := lin_indep_over_O hn
          ((O (n - 1)).add_mem ((O (n - 1)).mul_mem ha1 ha2) (O (n - 1)).one_mem) ha2
          (by linarith)
        rw [ha2_eq] at ha2_0
        rw [ha2_0, zero_mul] at hpq_pos
        linarith)
    have h2 := pell_mat_converges (p := p) (q := q) (sX := X n) hXpos.ne'
      (mul_pos hpq_pos hXpos) (Or.inr hnorm) (u₀ := p) (w₀ := q)
      (fun hz => by
        obtain ⟨_, hq0⟩ := lin_indep_over_O hn hp hq (by linarith)
        rw [hq0, mul_zero] at hpq_pos
        linarith)
    apply converges_of_mod3
    · constructor
      · refine h0.1.mono (fun m hm => ?_)
        rw [(convMat_03_mod a1 a2 a3 m).1]
        change (E ^ m * step a1) 1 0 ≠ 0
        rw [hE_eq, (mul_col0_eq_mulVec _ (step a1)).2]; simpa [step] using hm
      · refine h0.2.congr (fun m => ?_)
        symm
        rw [(convMat_03_mod a1 a2 a3 m).1]
        change (E ^ m * step a1) 0 0 / (E ^ m * step a1) 1 0 = _
        rw [hE_eq]
        obtain ⟨h0a, h1a⟩ := mul_col0_eq_mulVec
          ((!![p, X n ^ 2 * q; q, p] : Matrix (Fin 2) (Fin 2) ℝ) ^ m) (step a1)
        rw [h0a, h1a]; simp [step]
    · constructor
      · refine h1.1.mono (fun m hm => ?_)
        rw [(convMat_03_mod a1 a2 a3 m).2.1]
        change (E ^ m * (step a1 * step a2)) 1 0 ≠ 0
        rw [hE_eq, (mul_col0_eq_mulVec _ (step a1 * step a2)).2]
        have hs : (step a1 * step a2) 0 0 = a1 * a2 + 1 ∧ (step a1 * step a2) 1 0 = a2 := by
          constructor <;> simp [step, mul_apply, Fin.sum_univ_two]
        rw [hs.1, hs.2]; exact hm
      · refine h1.2.congr (fun m => ?_)
        symm
        rw [(convMat_03_mod a1 a2 a3 m).2.1]
        change (E ^ m * (step a1 * step a2)) 0 0 / (E ^ m * (step a1 * step a2)) 1 0 = _
        rw [hE_eq]
        obtain ⟨h0a, h1a⟩ := mul_col0_eq_mulVec
          ((!![p, X n ^ 2 * q; q, p] : Matrix (Fin 2) (Fin 2) ℝ) ^ m) (step a1 * step a2)
        have hs : (step a1 * step a2) 0 0 = a1 * a2 + 1 ∧ (step a1 * step a2) 1 0 = a2 := by
          constructor <;> simp [step, mul_apply, Fin.sum_univ_two]
        rw [h0a, h1a, hs.1, hs.2]
    · constructor
      · refine h2.1.mono (fun m hm => ?_)
        rw [(convMat_03_mod a1 a2 a3 m).2.2]
        change (E ^ m * E) 1 0 ≠ 0
        rw [hE_eq, (mul_col0_eq_mulVec _ (!![p, X n ^ 2 * q; q, p])).2]
        simpa using hm
      · refine h2.2.congr (fun m => ?_)
        symm
        rw [(convMat_03_mod a1 a2 a3 m).2.2]
        change (E ^ m * E) 0 0 / (E ^ m * E) 1 0 = _
        rw [hE_eq]
        obtain ⟨h0a, h1a⟩ := mul_col0_eq_mulVec
          ((!![p, X n ^ 2 * q; q, p] : Matrix (Fin 2) (Fin 2) ℝ) ^ m)
          (!![p, X n ^ 2 * q; q, p])
        rw [h0a, h1a]; simp

-- Explicit units delta_n and eta_n

private lemma invSub2_props (n : ℕ) :
    invSub2 n ∈ O n ∧ invSub2 n * (X n - 2) = 2 := by
  induction n with
  | zero =>
    refine ⟨(O 0).neg_mem (O 0).one_mem, ?_⟩
    simp [invSub2, X_zero]
  | succ n ih =>
    obtain ⟨hmem, hmul⟩ := ih
    have hle : O n ≤ O (n + 1) := by
      have := O_le_O_succ (n + 1) (by omega)
      simpa using this
    refine ⟨(O (n + 1)).mul_mem (hle hmem)
      ((O (n + 1)).add_mem (Subring.subset_closure (Set.mem_singleton _))
        (natCast_mem (O (n + 1)) 2)), ?_⟩
    change invSub2 n * (X (n + 1) + 2) * (X (n + 1) - 2) = 2
    have hsq : X (n + 1) ^ 2 = X n + 2 := by
      have := X_sq_eq (n + 1) (by omega); simpa using this
    linear_combination invSub2 n * hsq + hmul

private lemma delta_props {n : ℕ} (hn : 1 ≤ n) :
    (X n + 2) / (X n - 2) ∈ O n ∧
    InREPos n ((X (n - 1) + 6) / (X (n - 1) - 2)) (4 / (X (n - 1) - 2)) ∧
    0 < ((X (n - 1) + 6) / (X (n - 1) - 2)) * (4 / (X (n - 1) - 2)) := by
  obtain ⟨hw_cur, hw_cur_eq⟩ := invSub2_props n
  obtain ⟨hw_prev, hw_prev_eq⟩ := invSub2_props (n - 1)
  have hne_cur : X n - 2 ≠ 0 := by linarith [X_lt_two n]
  have hne_prev : X (n - 1) - 2 ≠ 0 := by linarith [X_lt_two (n - 1)]
  have hdelta_eq : (X n + 2) / (X n - 2) = 1 + 2 * invSub2 n := by
    field_simp [hne_cur]; linarith
  have hp_eq : (X (n - 1) + 6) / (X (n - 1) - 2) = 1 + 4 * invSub2 (n - 1) := by
    field_simp [hne_prev]; linarith
  have hq_eq : 4 / (X (n - 1) - 2) = 2 * invSub2 (n - 1) := by
    field_simp [hne_prev]; linarith
  have hnorm : ((X (n - 1) + 6) / (X (n - 1) - 2)) ^ 2 -
      X n ^ 2 * (4 / (X (n - 1) - 2)) ^ 2 = 1 := by
    rw [X_sq_eq n hn]; field_simp [hne_prev]; ring
  have hpos : 0 < ((X (n - 1) + 6) / (X (n - 1) - 2)) * (4 / (X (n - 1) - 2)) := by
    have hneg_d : X (n - 1) - 2 < 0 := by linarith [X_lt_two (n - 1)]
    have hpos_n : 0 < X (n - 1) + 6 := by linarith [X_nonneg (n - 1)]
    exact mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg hpos_n hneg_d)
      (div_neg_of_pos_of_neg (by norm_num) hneg_d)
  refine ⟨?_, ⟨?_, ?_, hnorm⟩, hpos⟩
  · rw [hdelta_eq]
    exact (O n).add_mem (O n).one_mem ((O n).mul_mem (natCast_mem (O n) 2) hw_cur)
  · rw [hp_eq]
    exact (O (n - 1)).add_mem (O (n - 1)).one_mem ((O (n - 1)).mul_mem (natCast_mem (O (n - 1)) 4) hw_prev)
  · rw [hq_eq]
    exact (O (n - 1)).mul_mem (natCast_mem (O (n - 1)) 2) hw_prev

private lemma two_cos_mul_mem_O (n k : ℕ) :
    2 * Real.cos ((k : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1)) ∈ O n := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      simp only [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero, mul_one]
      exact natCast_mem (O n) 2
    | 1 =>
      simp only [Nat.cast_one]
      have : (1 : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1) = 2 * Real.pi / (2 : ℝ) ^ (n + 2) := by
        rw [pow_succ]; ring
      rw [this]
      exact Subring.subset_closure (Set.mem_singleton _)
    | k + 2 =>
      set θ : ℝ := Real.pi / (2 : ℝ) ^ (n + 1)
      have hX : X n = 2 * Real.cos θ := by
        unfold X; dsimp [θ]; congr 2; rw [pow_succ]; ring
      have htrig : 2 * Real.cos (((k + 2 : ℕ) : ℝ) * θ) =
          X n * (2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) - 2 * Real.cos ((k : ℝ) * θ) := by
        rw [hX]
        have h1 : Real.cos (((k + 2 : ℕ) : ℝ) * θ) =
            Real.cos (((k + 1 : ℕ) : ℝ) * θ + θ) := by push_cast; ring_nf
        have h2 : Real.cos ((k : ℝ) * θ) =
            Real.cos (((k + 1 : ℕ) : ℝ) * θ - θ) := by push_cast; ring_nf
        rw [h1, h2, Real.cos_add, Real.cos_sub]
        ring
      have hrw : ∀ j : ℕ, (j : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1) = (j : ℝ) * θ := fun j => by
        dsimp [θ]; ring
      rw [hrw (k + 2), htrig]
      refine (O n).sub_mem
        ((O n).mul_mem (Subring.subset_closure (Set.mem_singleton _)) ?_) ?_
      · rw [← hrw (k + 1)]; exact ih (k + 1) (by omega)
      · rw [← hrw k]; exact ih k (by omega)

private lemma two_cos_odd_div_X_mem_O {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    2 * Real.cos (((2 * m + 1 : ℕ) : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1)) / X n ∈ O (n - 1) := by
  have hXne : X n ≠ 0 := (X_pos_of_pos hn).ne'
  induction m with
  | zero =>
    have hθ : ((2 * 0 + 1 : ℕ) : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1) =
        2 * Real.pi / (2 : ℝ) ^ (n + 2) := by
      rw [pow_succ]; push_cast; ring
    rw [hθ]
    change X n / X n ∈ O (n - 1)
    rw [div_self hXne]
    exact (O (n - 1)).one_mem
  | succ m ih =>
    set θ : ℝ := Real.pi / (2 : ℝ) ^ (n + 1)
    have hX : X n = 2 * Real.cos θ := by
      unfold X; dsimp [θ]; congr 2; rw [pow_succ]; ring
    have htrig : 2 * Real.cos (((2 * (m + 1) + 1 : ℕ) : ℝ) * θ) =
        X n * (2 * Real.cos (((2 * (m + 1) : ℕ) : ℝ) * θ)) -
          2 * Real.cos (((2 * m + 1 : ℕ) : ℝ) * θ) := by
      rw [hX]
      have h1 : Real.cos (((2 * (m + 1) + 1 : ℕ) : ℝ) * θ) =
          Real.cos (((2 * (m + 1) : ℕ) : ℝ) * θ + θ) := by push_cast; ring_nf
      have h2 : Real.cos (((2 * m + 1 : ℕ) : ℝ) * θ) =
          Real.cos (((2 * (m + 1) : ℕ) : ℝ) * θ - θ) := by push_cast; ring_nf
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      ring
    have heven : 2 * Real.cos (((2 * (m + 1) : ℕ) : ℝ) * θ) =
        2 * Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi / (2 : ℝ) ^ ((n - 1) + 1)) := by
      congr 2; dsimp [θ]
      have hidx : n + 1 = ((n - 1) + 1) + 1 := by omega
      rw [hidx, pow_succ]; push_cast; ring
    have hrw : ∀ j : ℕ, (j : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1) = (j : ℝ) * θ := fun j => by
      dsimp [θ]; ring
    rw [hrw (2 * (m + 1) + 1), htrig, sub_div, mul_div_cancel_left₀ _ hXne, heven]
    refine (O (n - 1)).sub_mem (two_cos_mul_mem_O (n - 1) (m + 1)) ?_
    rw [← hrw (2 * m + 1)]
    exact ih

private lemma eta_mem_O (n : ℕ) : eta n ∈ O n := by
  unfold eta
  refine (O n).add_mem (O n).one_mem ?_
  exact (O n).sum_mem (fun k _ => two_cos_mul_mem_O n k)

private lemma etaQ_mem_O {n : ℕ} (hn : 1 ≤ n) : etaQ n ∈ O (n - 1) := by
  unfold etaQ
  have hdiff : eta n - eta (n - 1) =
      ∑ m ∈ Finset.range (2 ^ (n - 1)),
        2 * Real.cos (((2 * m + 1 : ℕ) : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1)) := by
    unfold eta
    have hsplit : ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ n), 2 * Real.cos ((k : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1)) =
        (∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ (n - 1)), 2 * Real.cos (((2 * k : ℕ) : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1))) +
        (∑ m ∈ Finset.range (2 ^ (n - 1)), 2 * Real.cos (((2 * m + 1 : ℕ) : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1))) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Ico (1 : ℕ) (2 ^ n)) (fun k => k % 2 = 0)
        (fun k => 2 * Real.cos ((k : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1)))).symm
      rw [hpart]
      congr 1
      · refine Finset.sum_bij (fun k _ => k / 2) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_Ico] at hk
          have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
          simp only [Finset.mem_Ico]; omega
        · intro a ha b hb h
          simp only [Finset.mem_filter] at ha hb
          omega
        · intro j hj
          simp only [Finset.mem_Ico] at hj
          have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
          exact ⟨2 * j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩,
            by omega⟩
        · intro k hk
          simp only [Finset.mem_filter] at hk
          have : 2 * (k / 2) = k := by omega
          rw [this]
      · refine Finset.sum_bij (fun k _ => k / 2) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_Ico] at hk
          have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
          simp only [Finset.mem_range]; omega
        · intro a ha b hb h
          simp only [Finset.mem_filter] at ha hb
          omega
        · intro j hj
          simp only [Finset.mem_range] at hj
          have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
          exact ⟨2 * j + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩,
            by omega⟩
        · intro k hk
          simp only [Finset.mem_filter] at hk
          have : 2 * (k / 2) + 1 = k := by omega
          rw [this]
    have heven_eq : ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ (n - 1)),
        2 * Real.cos (((2 * k : ℕ) : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1)) =
        ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ (n - 1)),
        2 * Real.cos ((k : ℝ) * Real.pi / (2 : ℝ) ^ ((n - 1) + 1)) := by
      apply Finset.sum_congr rfl
      intro k _
      congr 2
      have hidx : n + 1 = ((n - 1) + 1) + 1 := by omega
      rw [hidx, pow_succ]; push_cast; ring
    rw [hsplit, heven_eq]
    ring
  rw [hdiff, Finset.sum_div]
  exact (O (n - 1)).sum_mem (fun m _ => two_cos_odd_div_X_mem_O hn m)

private lemma geom_zpow_telescope (z : ℂ) (hz : z ≠ 0) (a : ℤ) (k : ℕ) :
    (∑ j ∈ Finset.range k, z ^ (a + 2 * (j : ℤ))) * (z - z⁻¹) =
      z ^ (a + 2 * (k : ℤ) - 1) - z ^ (a - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h1 : z ^ (a + 2 * (k : ℤ)) * z = z ^ (a + 2 * ((k + 1 : ℕ) : ℤ) - 1) := by
      rw [← zpow_add_one₀ hz]; congr 1; push_cast; ring
    have h2 : z ^ (a + 2 * (k : ℤ)) * z⁻¹ = z ^ (a + 2 * (k : ℤ) - 1) := by
      rw [← zpow_sub_one₀ hz]
    rw [mul_sub, h1, h2]
    ring

private lemma eta_norm_neg_one {n : ℕ} (hn : 1 ≤ n) :
    eta (n - 1) ^ 2 - X n ^ 2 * etaQ n ^ 2 = -1 := by
  set θ : ℝ := Real.pi / (2 : ℝ) ^ (n + 1)
  set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hz_pow : ∀ k : ℤ, z ^ k = Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) := by
    intro k
    dsimp [z]
    rw [← Complex.exp_int_mul]
    congr 1; ring
  have hz_add_inv : ∀ k : ℤ, z ^ k + z ^ (-k) = (2 * Real.cos ((k : ℝ) * θ) : ℝ) := by
    intro k
    rw [hz_pow k, hz_pow (-k)]
    push_cast
    rw [Complex.cos]
    have h1 : -((k : ℂ) * (θ : ℂ)) * Complex.I = Complex.I * (-(k : ℂ) * (θ : ℂ)) := by ring
    have h2 : ((k : ℂ) * (θ : ℂ)) * Complex.I = Complex.I * ((k : ℂ) * (θ : ℂ)) := by ring
    rw [h1, h2]
    ring
  have h2m_pow : z ^ (2 * (2 ^ (n - 1) : ℤ)) = Complex.I := by
    rw [hz_pow]
    have harg : Complex.I * (((2 * (2 ^ (n - 1) : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
        (Real.pi / 2 : ℂ) * Complex.I := by
      dsimp [θ]
      have hpow : (2 : ℝ) ^ (n + 1) = 4 * (2 : ℝ) ^ (n - 1) := by
        have hidx : n + 1 = (n - 1) + 2 := by omega
        rw [hidx, pow_add]; norm_num; ring
      rw [hpow]; push_cast
      have hne : (((2 : ℝ) ^ (n - 1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      push_cast at hne
      field_simp [hne]; ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  have h2m_neg_pow : z ^ (-(2 * (2 ^ (n - 1) : ℤ))) = -Complex.I := by
    rw [_root_.zpow_neg, h2m_pow, Complex.inv_I]
  set m : ℕ := 2 ^ (n - 1)
  have hm_pos : 1 ≤ m := Nat.one_le_pow _ _ (by norm_num)
  have hp_c : (eta (n - 1) : ℂ) =
      ∑ j ∈ Finset.range (2 * m - 1), z ^ ((2 : ℤ) * ((j : ℤ) - ((m : ℤ) - 1))) := by
    unfold eta
    have hsplit : ∑ j ∈ Finset.range (2 * m - 1), z ^ ((2 : ℤ) * ((j : ℤ) - ((m : ℤ) - 1))) =
        1 + ∑ k ∈ Finset.Ico 1 m, (z ^ (2 * (k : ℤ)) + z ^ (-(2 * (k : ℤ)))) := by
      have hlow : ∑ j ∈ Finset.range (m - 1), z ^ ((2 : ℤ) * ((j : ℤ) - ((m : ℤ) - 1))) =
          ∑ k ∈ Finset.Ico 1 m, z ^ (-(2 * (k : ℤ))) := by
        refine Finset.sum_bij (fun j _ => m - 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ico]; omega
        · intro a ha b hb h; simp only [Finset.mem_range] at ha hb; omega
        · intro k hk; simp only [Finset.mem_Ico] at hk
          exact ⟨m - 1 - k, by simp; omega, by omega⟩
        · intro j hj; simp only [Finset.mem_range] at hj; congr 1; omega
      have hhi : ∑ j ∈ Finset.Ico m (2 * m - 1), z ^ ((2 : ℤ) * ((j : ℤ) - ((m : ℤ) - 1))) =
          ∑ k ∈ Finset.Ico 1 m, z ^ (2 * (k : ℤ)) := by
        refine Finset.sum_bij (fun j _ => j - (m - 1)) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_Ico] at ha hb; omega
        · intro k hk; simp only [Finset.mem_Ico] at hk
          exact ⟨k + (m - 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; simp only [Finset.mem_Ico] at hj; congr 1; omega
      have hmid : (∑ j ∈ Finset.range (2 * m - 1), z ^ ((2 : ℤ) * ((j : ℤ) - ((m : ℤ) - 1)))) =
          (∑ j ∈ Finset.range (m - 1), z ^ ((2 : ℤ) * ((j : ℤ) - ((m : ℤ) - 1)))) +
          z ^ ((2 : ℤ) * (((m - 1 : ℕ) : ℤ) - ((m : ℤ) - 1))) +
          (∑ j ∈ Finset.Ico m (2 * m - 1), z ^ ((2 : ℤ) * ((j : ℤ) - ((m : ℤ) - 1)))) := by
        have h1 := (Finset.sum_range_add_sum_Ico
          (fun j => z ^ ((2 : ℤ) * ((j : ℤ) - ((m : ℤ) - 1)))) (show m ≤ 2 * m - 1 by omega)).symm
        have h2 := Finset.sum_range_succ (fun j => z ^ ((2 : ℤ) * ((j : ℤ) - ((m : ℤ) - 1)))) (m - 1)
        rw [show m - 1 + 1 = m by omega] at h2
        rw [h1, h2]
      have hz0 : z ^ ((2 : ℤ) * (((m - 1 : ℕ) : ℤ) - ((m : ℤ) - 1))) = 1 := by
        have : (2 : ℤ) * (((m - 1 : ℕ) : ℤ) - ((m : ℤ) - 1)) = 0 := by omega
        rw [this, zpow_zero]
      rw [hmid, hlow, hhi, hz0, Finset.sum_add_distrib]
      ring
    rw [hsplit]
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have h := hz_add_inv (2 * (k : ℤ))
    rw [h]
    congr 2; dsimp [θ]
    have hidx : n + 1 = ((n - 1) + 1) + 1 := by omega
    rw [hidx, pow_succ]; push_cast; ring
  have hXq_c : ((X n * etaQ n : ℝ) : ℂ) =
      ∑ j ∈ Finset.range (2 * m), z ^ (-(2 * (m : ℤ) - 1) + 2 * (j : ℤ)) := by
    have hdiff : X n * etaQ n = eta n - eta (n - 1) := by
      unfold etaQ; exact mul_div_cancel₀ _ (X_pos_of_pos hn).ne'
    rw [hdiff]
    have hodd_sum : eta n - eta (n - 1) =
        ∑ k ∈ Finset.range m, 2 * Real.cos (((2 * k + 1 : ℕ) : ℝ) * θ) := by
      have hrw : ∀ j : ℕ, (j : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1) = (j : ℝ) * θ := fun j => by
        dsimp [θ]; ring
      unfold eta
      have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Ico (1 : ℕ) (2 ^ n)) (fun k => k % 2 = 0)
        (fun k => 2 * Real.cos ((k : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1)))).symm
      rw [hpart]
      have hev : ∑ k ∈ (Finset.Ico (1 : ℕ) (2 ^ n)).filter (fun k => k % 2 = 0),
          2 * Real.cos ((k : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1)) =
          ∑ k ∈ Finset.Ico (1 : ℕ) m, 2 * Real.cos ((k : ℝ) * Real.pi / (2 : ℝ) ^ ((n - 1) + 1)) := by
        refine Finset.sum_bij (fun k _ => k / 2) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_Ico] at hk
          have : 2 ^ n = 2 * m := by dsimp [m]; conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
          simp only [Finset.mem_Ico]; omega
        · intro a ha b hb h; simp only [Finset.mem_filter] at ha hb; omega
        · intro j hj; simp only [Finset.mem_Ico] at hj
          have : 2 ^ n = 2 * m := by dsimp [m]; conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
          exact ⟨2 * j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩
        · intro k hk; simp only [Finset.mem_filter] at hk
          have hk2 : ((k / 2 : ℕ) : ℝ) * 2 = (k : ℝ) := by
            have : (k / 2) * 2 = k := by omega
            exact_mod_cast this
          congr 2
          have hidx : n + 1 = ((n - 1) + 1) + 1 := by omega
          rw [hidx, pow_succ, ← hk2]; ring
      have hodd : ∑ k ∈ (Finset.Ico (1 : ℕ) (2 ^ n)).filter (fun k => ¬ k % 2 = 0),
          2 * Real.cos ((k : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1)) =
          ∑ k ∈ Finset.range m, 2 * Real.cos (((2 * k + 1 : ℕ) : ℝ) * θ) := by
        refine Finset.sum_bij (fun k _ => k / 2) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_Ico] at hk
          have : 2 ^ n = 2 * m := by dsimp [m]; conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
          simp only [Finset.mem_range]; omega
        · intro a ha b hb h; simp only [Finset.mem_filter] at ha hb; omega
        · intro j hj; simp only [Finset.mem_range] at hj
          have : 2 ^ n = 2 * m := by dsimp [m]; conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
          exact ⟨2 * j + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩
        · intro k hk; simp only [Finset.mem_filter] at hk
          have : 2 * (k / 2) + 1 = k := by omega
          rw [this, hrw]
      rw [hev, hodd]; ring
    rw [hodd_sum]
    push_cast
    have hsplit : ∑ j ∈ Finset.range (2 * m), z ^ (-(2 * (m : ℤ) - 1) + 2 * (j : ℤ)) =
        ∑ k ∈ Finset.range m, (z ^ (2 * (k : ℤ) + 1) + z ^ (-(2 * (k : ℤ) + 1))) := by
      have h1 := (Finset.sum_range_add_sum_Ico
        (fun j => z ^ (-(2 * (m : ℤ) - 1) + 2 * (j : ℤ))) (show m ≤ 2 * m by omega)).symm
      rw [h1]
      have hlow : ∑ j ∈ Finset.range m, z ^ (-(2 * (m : ℤ) - 1) + 2 * (j : ℤ)) =
          ∑ k ∈ Finset.range m, z ^ (-(2 * (k : ℤ) + 1)) := by
        refine Finset.sum_bij (fun j _ => m - 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_range] at ha hb; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨m - 1 - k, by simp; omega, by omega⟩
        · intro j hj; simp only [Finset.mem_range] at hj; congr 1; omega
      have hhi : ∑ j ∈ Finset.Ico m (2 * m), z ^ (-(2 * (m : ℤ) - 1) + 2 * (j : ℤ)) =
          ∑ k ∈ Finset.range m, z ^ (2 * (k : ℤ) + 1) := by
        refine Finset.sum_bij (fun j _ => j - m) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
        · intro a ha b hb h; simp only [Finset.mem_Ico] at ha hb; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨k + m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; simp only [Finset.mem_Ico] at hj; congr 1; omega
      rw [hlow, hhi, Finset.sum_add_distrib, add_comm]
    rw [hsplit]
    apply Finset.sum_congr rfl
    intro k _
    have h := hz_add_inv (2 * (k : ℤ) + 1)
    rw [h]; push_cast; rfl
  have hp_tel : (eta (n - 1) : ℂ) * (z - z⁻¹) = Complex.I * (z + z⁻¹) := by
    rw [hp_c]
    have hrew : ∀ j ∈ Finset.range (2 * m - 1),
        z ^ ((2 : ℤ) * ((j : ℤ) - ((m : ℤ) - 1))) =
        z ^ (-(2 * (m : ℤ) - 2) + 2 * (j : ℤ)) := fun j _ => by congr 1; ring
    rw [Finset.sum_congr rfl hrew, geom_zpow_telescope z hz_ne]
    have ha1 : -(2 * (m : ℤ) - 2) + 2 * ((2 * m - 1 : ℕ) : ℤ) - 1 = 2 * (m : ℤ) - 1 := by omega
    have ha2 : -(2 * (m : ℤ) - 2) - 1 = -(2 * (m : ℤ)) + 1 := by omega
    rw [ha1, ha2, show (2 * (m : ℤ) - 1) = (2 * (m : ℤ)) + (-1) by ring,
      zpow_add₀ hz_ne, zpow_add₀ hz_ne, _root_.zpow_neg_one, zpow_one,
      show 2 * (m : ℤ) = 2 * (2 ^ (n - 1) : ℤ) by rfl, h2m_pow, h2m_neg_pow]
    ring
  have hXq_tel : ((X n * etaQ n : ℝ) : ℂ) * (z - z⁻¹) = 2 * Complex.I := by
    rw [hXq_c, geom_zpow_telescope z hz_ne]
    have ha1 : -(2 * (m : ℤ) - 1) + 2 * ((2 * m : ℕ) : ℤ) - 1 = 2 * (m : ℤ) := by omega
    have ha2 : -(2 * (m : ℤ) - 1) - 1 = -(2 * (m : ℤ)) := by omega
    rw [ha1, ha2, show 2 * (m : ℤ) = 2 * (2 ^ (n - 1) : ℤ) by rfl, h2m_pow, h2m_neg_pow]
    ring
  have hsq_c : (((eta (n - 1) ^ 2 - X n ^ 2 * etaQ n ^ 2 : ℝ) : ℂ)) * (z - z⁻¹) ^ 2 =
      (-1 : ℂ) * (z - z⁻¹) ^ 2 := by
    have h1 : (((eta (n - 1) ^ 2 - X n ^ 2 * etaQ n ^ 2 : ℝ) : ℂ)) * (z - z⁻¹) ^ 2 =
        ((eta (n - 1) : ℂ) * (z - z⁻¹)) ^ 2 - (((X n * etaQ n : ℝ) : ℂ) * (z - z⁻¹)) ^ 2 := by
      push_cast; ring
    rw [h1, hp_tel, hXq_tel]
    have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz_ne
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc (Complex.I * (z + z⁻¹)) ^ 2 - (2 * Complex.I) ^ 2
        = Complex.I ^ 2 * (z ^ 2 + 2 * (z * z⁻¹) + z⁻¹ ^ 2) - 4 * Complex.I ^ 2 := by ring
      _ = -(z ^ 2 + 2 + z⁻¹ ^ 2) + 4 := by rw [hI2, hzz]; ring
      _ = -(z ^ 2 - 2 * (z * z⁻¹) + z⁻¹ ^ 2) := by rw [hzz]; ring
      _ = (-1 : ℂ) * (z - z⁻¹) ^ 2 := by ring
  have hzz_ne : z - z⁻¹ ≠ 0 := by
    intro h0
    have hsin : (z - z⁻¹) = 2 * Complex.I * Complex.sin (θ : ℂ) := by
      rw [Complex.sin]
      have hz' : z = Complex.exp ((θ : ℂ) * Complex.I) := by dsimp [z]; congr 1; ring
      have hzi : z⁻¹ = Complex.exp (-(θ : ℂ) * Complex.I) := by
        dsimp [z]; rw [← Complex.exp_neg]; congr 1; ring
      rw [hzi, hz']
      linear_combination (Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) * (-Complex.I_sq)
    rw [hsin, ← Complex.ofReal_sin] at h0
    have hpos : 0 < θ := by dsimp [θ]; positivity
    have hlt : θ < Real.pi := by
      dsimp [θ]
      have hpow : (1 : ℝ) < (2 : ℝ) ^ (n + 1) := by
        have : (2 : ℝ) ^ 0 < (2 : ℝ) ^ (n + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
        simpa using this
      exact div_lt_self Real.pi_pos hpow
    have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
    have hne : (2 : ℂ) * Complex.I * (Real.sin θ : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hsin_ne)
    exact hne h0
  have hres_c : ((eta (n - 1) ^ 2 - X n ^ 2 * etaQ n ^ 2 : ℝ) : ℂ) = (-1 : ℝ) := by
    have := mul_right_cancel₀ (pow_ne_zero 2 hzz_ne) hsq_c
    simpa using this
  exact Complex.ofReal_injective hres_c

private lemma eta_pos (n : ℕ) : 0 < eta n := by
  unfold eta
  refine add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun k hk => ?_))
  simp only [Finset.mem_Ico] at hk
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hpos : 0 < (k : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1) := by positivity
  have hlt : (k : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have hk_lt : (k : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast hk.2
    rw [pow_succ]
    nlinarith [Real.pi_pos]
  have := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
  linarith

private lemma etaQ_pos {n : ℕ} (hn : 1 ≤ n) : 0 < etaQ n := by
  unfold etaQ
  refine div_pos ?_ (X_pos_of_pos hn)
  have hdiff : eta n - eta (n - 1) =
      ∑ k ∈ Finset.range (2 ^ (n - 1)),
        2 * Real.cos (((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1)) := by
    unfold eta
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Ico (1 : ℕ) (2 ^ n)) (fun k => k % 2 = 0)
      (fun k => 2 * Real.cos ((k : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1)))).symm
    rw [hpart]
    have hev : ∑ k ∈ (Finset.Ico (1 : ℕ) (2 ^ n)).filter (fun k => k % 2 = 0),
        2 * Real.cos ((k : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1)) =
        ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ (n - 1)),
          2 * Real.cos ((k : ℝ) * Real.pi / (2 : ℝ) ^ ((n - 1) + 1)) := by
      refine Finset.sum_bij (fun k _ => k / 2) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_Ico] at hk
        have : 2 ^ n = 2 * 2 ^ (n - 1) := by conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        simp only [Finset.mem_Ico]; omega
      · intro a ha b hb h; simp only [Finset.mem_filter] at ha hb; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj
        have : 2 ^ n = 2 * 2 ^ (n - 1) := by conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        exact ⟨2 * j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩
      · intro k hk; simp only [Finset.mem_filter] at hk
        have hk2 : ((k / 2 : ℕ) : ℝ) * 2 = (k : ℝ) := by
          have : (k / 2) * 2 = k := by omega
          exact_mod_cast this
        congr 2
        have hidx : n + 1 = ((n - 1) + 1) + 1 := by omega
        rw [hidx, pow_succ, ← hk2]; ring
    have hodd : ∑ k ∈ (Finset.Ico (1 : ℕ) (2 ^ n)).filter (fun k => ¬ k % 2 = 0),
        2 * Real.cos ((k : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1)) =
        ∑ k ∈ Finset.range (2 ^ (n - 1)),
          2 * Real.cos (((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1)) := by
      refine Finset.sum_bij (fun k _ => k / 2) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_Ico] at hk
        have : 2 ^ n = 2 * 2 ^ (n - 1) := by conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        simp only [Finset.mem_range]; omega
      · intro a ha b hb h; simp only [Finset.mem_filter] at ha hb; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        have : 2 ^ n = 2 * 2 ^ (n - 1) := by conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        exact ⟨2 * j + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩
      · intro k hk; simp only [Finset.mem_filter] at hk
        have : 2 * (k / 2) + 1 = k := by omega
        rw [this]
    rw [hev, hodd]; ring
  rw [hdiff]
  refine Finset.sum_pos (fun k hk => ?_) ⟨0, Finset.mem_range.mpr (by positivity)⟩
  simp only [Finset.mem_range] at hk
  have hpos : 0 < ((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1) := by positivity
  have hlt : ((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have hk_lt : (2 * k + 1 : ℕ) < 2 ^ n := by omega
    have hk_r : ((2 * k + 1 : ℕ) : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast hk_lt
    rw [pow_succ]; nlinarith [Real.pi_pos]
  have := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
  linarith

private lemma eta_inv_mem_O (n : ℕ) : (eta n)⁻¹ ∈ O n := by
  induction n with
  | zero =>
    have h0 : eta 0 = 1 := by simp [eta]
    rw [h0, inv_one]
    exact (O 0).one_mem
  | succ n _ =>
    have hnorm := eta_norm_neg_one (n := n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hnorm
    have hne : eta (n + 1) ≠ 0 := (eta_pos (n + 1)).ne'
    have hmul : eta (n + 1) * (X (n + 1) * etaQ (n + 1) - eta n) = 1 := by
      have hdecomp : eta (n + 1) = eta n + X (n + 1) * etaQ (n + 1) := by
        unfold etaQ
        rw [mul_div_cancel₀ _ (X_pos_of_pos (by omega : 1 ≤ n + 1)).ne']
        simp only [Nat.add_sub_cancel]; ring
      rw [hdecomp]
      linear_combination -hnorm
    have hinv_eq : (eta (n + 1))⁻¹ = X (n + 1) * etaQ (n + 1) - eta n := by
      field_simp [hne]; linarith
    rw [hinv_eq]
    have hle : O n ≤ O (n + 1) := by
      have := O_le_O_succ (n + 1) (by omega); simpa using this
    exact (O (n + 1)).sub_mem
      ((O (n + 1)).mul_mem (Subring.subset_closure (Set.mem_singleton _))
        (hle (by simpa using etaQ_mem_O (n := n + 1) (by omega))))
      (hle (eta_mem_O n))

end Arxiv250309909C2

open Arxiv250309909C2 OMA.S_arxiv_2503_09909_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_09909_c2.main := by
  refine ⟨parent_props, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact ⟨X_sq_eq n hn, X_not_mem_prev_subfield hn, O_le_O_succ n hn, unique_decomp hn⟩
  · intro n hn a0 a1 a2 ha0 ha1 ha2
    exact keytheorem_12 hn ha0 ha1 ha2
  · intro n hn a1 a2 a3 h1 h2
    exact defPoly_03 hn h1 h2
  · intro n hn a1 a2 a3 ha1 ha2 ha3
    exact keytheorem_03 hn ha1 ha2 ha3
  · intro n hn
    obtain ⟨hw, hweq⟩ := invSub2_props n
    obtain ⟨hd, hre, _⟩ := delta_props hn
    have hdec : eta n = eta (n - 1) + X n * etaQ n := by
      unfold etaQ; rw [mul_div_cancel₀ _ (X_pos_of_pos hn).ne']; ring
    exact ⟨hw, hweq, hd, hre, eta_mem_O n, eta_mem_O (n - 1), etaQ_mem_O hn, hdec,
      ⟨eta_mem_O (n - 1), etaQ_mem_O hn, eta_norm_neg_one hn⟩⟩
  · intro n hn
    obtain ⟨_, ⟨hp_mem, hq_mem, hre_norm⟩, hre_pos⟩ := delta_props hn
    have hne_prev : X (n - 1) - 2 ≠ 0 := by linarith [X_lt_two (n - 1)]
    have h12 : ConvergesTo [2] [4 / (X (n - 1) - 2), 4] (X n) := by
      refine (keytheorem_12 hn (natCast_mem (O (n - 1)) 2) hq_mem (natCast_mem (O (n - 1)) 4)).mpr
        ⟨(X (n - 1) + 6) / (X (n - 1) - 2), 4 / (X (n - 1) - 2),
          ⟨hp_mem, hq_mem, hre_norm⟩, hre_pos, rfl, ?_, by ring⟩
      field_simp [hne_prev]; ring
    have hXne : X n ≠ 0 := (X_pos_of_pos hn).ne'
    have heta_ne : eta (n - 1) ≠ 0 := (eta_pos (n - 1)).ne'
    have hinv_mem : (eta (n - 1))⁻¹ ∈ O (n - 1) := eta_inv_mem_O (n - 1)
    have hX2_mem : X n ^ 2 ∈ O (n - 1) := by
      rw [X_sq_eq n hn]
      exact (O (n - 1)).add_mem (Subring.subset_closure (Set.mem_singleton _))
        (natCast_mem (O (n - 1)) 2)
    have ha1_eq : ((eta n - eta (n - 1)) * X n - 1) / eta (n - 1) =
        (X n ^ 2 * etaQ n - 1) * (eta (n - 1))⁻¹ := by
      unfold etaQ; field_simp [hXne, heta_ne]
    have ha3_eq : ((eta n - eta (n - 1)) / X n - 1) / eta (n - 1) =
        (etaQ n - 1) * (eta (n - 1))⁻¹ := by
      unfold etaQ; field_simp [hXne, heta_ne]
    have ha1_mem : ((eta n - eta (n - 1)) * X n - 1) / eta (n - 1) ∈ O (n - 1) := by
      rw [ha1_eq]
      exact (O (n - 1)).mul_mem
        ((O (n - 1)).sub_mem ((O (n - 1)).mul_mem hX2_mem (etaQ_mem_O hn)) (O (n - 1)).one_mem)
        hinv_mem
    have ha3_mem : ((eta n - eta (n - 1)) / X n - 1) / eta (n - 1) ∈ O (n - 1) := by
      rw [ha3_eq]
      exact (O (n - 1)).mul_mem ((O (n - 1)).sub_mem (etaQ_mem_O hn) (O (n - 1)).one_mem) hinv_mem
    have h03 : ConvergesTo []
        [((eta n - eta (n - 1)) * X n - 1) / eta (n - 1),
          eta (n - 1),
          ((eta n - eta (n - 1)) / X n - 1) / eta (n - 1)] (X n) := by
      refine (keytheorem_03 hn ha1_mem (eta_mem_O (n - 1)) ha3_mem).mpr
        ⟨eta (n - 1), etaQ n,
          ⟨eta_mem_O (n - 1), etaQ_mem_O hn, eta_norm_neg_one hn⟩,
          mul_pos (eta_pos (n - 1)) (etaQ_pos hn), rfl, ?_, ?_⟩
      · unfold etaQ; field_simp [hXne, heta_ne]
      · unfold etaQ; field_simp [hXne, heta_ne]
    exact ⟨hq_mem, h12, ha1_mem, eta_mem_O (n - 1), ha3_mem, h03⟩
