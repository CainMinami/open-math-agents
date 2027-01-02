import OMAStatements.S_mo_241672

/-!
# Proof of mo-241672 (assembled from closed reduction tree R1)

Credits:
- Statement: @romechenko (PR #156064)
- Reduction R1 & translation_case (H1): @bigdegenenergy (PR #294700)
- Step R1.H1: @derek1403 (PR #306966)
- Step R1.H2: @apullin (PR #348196)
- Step R1.H3: @Whiteoak789 (PR #311515)
-/

section OMAWrapR1

/-! Credit: @bigdegenenergy.
Normalize the residue of a matrix in Γ₀(N) to a diagonal one using a right
translation. The identity residue acts trivially, leaving only nonidentity
diagonal residues for the arithmetic step. At level three it suffices to
construct a form with an integral expansion and coefficient 1 at q₃⁻¹.
-/

open UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup OMA.S_mo_241672 Filter
open scoped Manifold MatrixGroups ModularForm ENNReal Topology

namespace OMA.R_mo_241672_R1

/-- The exact coefficient formula for translations, including negative exponents. -/
def H1 : Prop :=
  ∀ (N : ℕ) (k m : ℤ), 0 < N → ∀ (f : UpperHalfPlane → ℂ) (a b : ℤ → ℂ),
    HasExpansion N f a → HasExpansion N (f ∣[k] (ModularGroup.T ^ m)) b →
    ∀ j : ℤ, b j = a j * Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (m : ℂ) / (N : ℂ))

/-- Arithmetic integrality for matrices with nonidentity diagonal residue. -/
def H2 : Prop :=
  ∀ (N : ℕ) (k : ℤ), 0 < N →
    ∀ (f : SlashInvariantForm (level N) k) (γ : SL(2, ℤ)),
      WeaklyHolomorphic N f → γ ∈ Gamma0 N →
      (γ 0 1 : ZMod N) = 0 → (γ 0 0 : ZMod N) ≠ 1 →
      ∀ a b : ℤ → ℂ, HasExpansion N f a →
        HasExpansion N ((f : UpperHalfPlane → ℂ) ∣[k] γ) b →
        (∀ j : ℤ, IsIntegral ℤ (a j)) → ∀ j : ℤ, IsIntegral ℤ (b j)

/-- The level-three construction, with no assertion about any translated expansion. -/
def H3 : Prop :=
  ∃ (f : SlashInvariantForm (level 3) 0) (a : ℤ → ℂ),
    WeaklyHolomorphic 3 f ∧ HasExpansion 3 f a ∧ IntegerCoeffs a ∧ a (-1) = 1

theorem phase_integral {N : ℕ} (hN : 0 < N) (j m : ℤ) :
    IsIntegral ℤ (Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (m : ℂ) / (N : ℂ))) := by
  apply IsIntegral.of_pow hN
  rw [← Complex.exp_nat_mul]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [show (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (m : ℂ) / (N : ℂ)) =
      ((j * m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; field_simp,
    Complex.exp_int_mul_two_pi_mul_I]
  exact isIntegral_one

private theorem right_translate (γ : SL(2, ℤ)) (s : ℤ) :
    (γ * ModularGroup.T ^ s) 0 0 = γ 0 0 ∧
    (γ * ModularGroup.T ^ s) 0 1 = γ 0 0 * s + γ 0 1 ∧
    (γ * ModularGroup.T ^ s) 1 0 = γ 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]

private theorem diagonal_product {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    (γ 0 0 : ZMod N) * (γ 1 1 : ZMod N) = 1 := by
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.property
  have hz := congrArg (fun x : ℤ => (x : ZMod N)) hd
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_one, Gamma0_mem.mp hγ,
    mul_zero, sub_zero] using hz

private theorem level_three_phase_im :
    (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) *
      ((1 : ℤ) : ℂ) / (3 : ℂ))).im ≠ 0 := by
  have hp : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) / (3 : ℂ)) =
      ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  exact neg_ne_zero.mpr hp.ne'

private theorem pad_expansion {N : ℕ} {f : UpperHalfPlane → ℂ} {a : ℤ → ℂ}
    {Y : ℝ} {d D : ℕ} (hd : d ≤ D) (hzero : ∀ j : ℤ, j < -(d : ℤ) → a j = 0)
    (h : ∀ τ : UpperHalfPlane, Y < τ.im → HasSum (fun n : ℕ =>
      let j := (n : ℤ) - d
      a j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (τ : ℂ) / (N : ℂ)))
      (f τ)) (τ : UpperHalfPlane) (hτ : Y < τ.im) :
    HasSum (fun n : ℕ => let j := (n : ℤ) - D
      a j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (τ : ℂ) / (N : ℂ)))
      (f τ) := by
  let g := fun n : ℕ => let j := (n : ℤ) - D
    a j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (τ : ℂ) / (N : ℂ))
  change HasSum g (f τ)
  have hz : ∑ i ∈ Finset.range (D - d), g i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hij : (i : ℤ) - D < -(d : ℤ) := by omega
    simp [g, hzero _ hij]
  apply (hasSum_nat_add_iff' (D - d)).mp
  rw [hz, sub_zero]
  apply (h τ hτ).congr_fun
  intro n
  have hn : ((n + (D - d) : ℕ) : ℤ) - (D : ℤ) = (n : ℤ) - d := by omega
  dsimp [g]
  push_cast only [Nat.cast_add] at hn
  rw [hn]

private theorem qParam_zpow (N : ℕ) (τ : UpperHalfPlane) (j : ℤ) :
    Function.Periodic.qParam (N : ℝ) (τ : ℂ) ^ j =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (τ : ℂ) / (N : ℂ)) := by
  rw [Function.Periodic.qParam, ← Complex.exp_int_mul]
  push_cast
  congr 1
  ring

private theorem shift_to_power_series (N D : ℕ) (τ : UpperHalfPlane) (a : ℤ → ℂ) (v : ℂ)
    (h : HasSum (fun n : ℕ => let j := (n : ℤ) - D
      a j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (τ : ℂ) / (N : ℂ))) v) :
    HasSum (fun n : ℕ => a ((n : ℤ) - D) * Function.Periodic.qParam (N : ℝ) (τ : ℂ) ^ n)
      (Function.Periodic.qParam (N : ℝ) (τ : ℂ) ^ D * v) := by
  let q := Function.Periodic.qParam (N : ℝ) (τ : ℂ)
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  refine (h.mul_left (q ^ D)).congr_fun ?_
  intro n
  dsimp only
  rw [← qParam_zpow]
  change a ((n : ℤ) - D) * q ^ n = q ^ D * (a ((n : ℤ) - D) * q ^ ((n : ℤ) - D))
  rw [mul_left_comm, ← zpow_natCast q D, ← zpow_add₀ hq]
  simp

private theorem expansion_unique {N : ℕ} (hN : 0 < N) {f : UpperHalfPlane → ℂ}
    {a b : ℤ → ℂ} (ha : HasExpansion N f a) (hb : HasExpansion N f b) : a = b := by
  obtain ⟨d, Y, ha0, ha⟩ := ha
  obtain ⟨e, Z, hb0, hb⟩ := hb
  let D := max d e
  let W := max (max Y Z) 0
  let R := Real.exp (-2 * Real.pi * W / (N : ℝ))
  have hR : 0 < R := Real.exp_pos _
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  let C := fun n : ℕ => a ((n : ℤ) - D) - b ((n : ℤ) - D)
  have hz (q : ℂ) (hq : q ≠ 0) (hqr : ‖q‖ < R) :
      HasSum (fun n : ℕ => C n * q ^ n) 0 := by
    let z := Function.Periodic.invQParam (N : ℝ) q
    have hqz : Function.Periodic.qParam (N : ℝ) z = q :=
      Function.Periodic.qParam_right_inv hNr.ne' hq
    have hzW : W < z.im := (Function.Periodic.norm_qParam_lt_iff hNr W z).mp (hqz ▸ hqr)
    let τ : UpperHalfPlane := ⟨z, lt_of_le_of_lt (le_max_right _ _) hzW⟩
    have hτY : Y < τ.im := (le_trans (le_max_left _ _) (le_max_left _ _)).trans_lt hzW
    have hτZ : Z < τ.im := (le_trans (le_max_right _ _) (le_max_left _ _)).trans_lt hzW
    have hsa := shift_to_power_series N D τ a (f τ)
      (pad_expansion (le_max_left d e) ha0 ha τ hτY)
    have hsb := shift_to_power_series N D τ b (f τ)
      (pad_expansion (le_max_right d e) hb0 hb τ hτZ)
    have hqτ : Function.Periodic.qParam (N : ℝ) (τ : ℂ) = q := hqz
    simpa only [C, sub_mul, sub_self, hqτ] using hsa.sub hsb
  let p := FormalMultilinearSeries.ofScalars ℂ C
  let r : NNReal := ⟨R / 2, (half_pos hR).le⟩
  have hr : 0 < (r : ℝ) := half_pos hR
  have hrad : (r : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_tendsto (l := 0)
    have hrr : ‖((r : ℝ) : ℂ)‖ < R := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact half_lt_self hR
    have hr0 : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hr.le, norm_zero] using
      (hz _ hr0 hrr).summable.tendsto_atTop_zero.norm
  have hp : HasFPowerSeriesAt p.sum p 0 :=
    (p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by exact_mod_cast hr) hrad)).hasFPowerSeriesAt
  have hball : {q : ℂ | ‖q‖ < R} ∈ 𝓝 (0 : ℂ) := by
    simpa [Metric.ball, dist_zero_right] using Metric.ball_mem_nhds (0 : ℂ) hR
  have hpunct : p.sum =ᶠ[𝓝[≠] (0 : ℂ)] (fun _ => 0) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hball, self_mem_nhdsWithin] with q hq hq0
    change FormalMultilinearSeries.ofScalarsSum C q = 0
    simpa [FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul] using
      (hz q (by simpa using hq0) hq).tsum_eq
  have hzero : p.sum 0 = 0 := tendsto_nhds_unique
    (hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hpunct.symm)
  have he : ∀ᶠ q in 𝓝 (0 : ℂ), p.sum q = 0 := by
    filter_upwards [hball] with q hq
    by_cases hq0 : q = 0
    · simpa [hq0] using hzero
    · change FormalMultilinearSeries.ofScalarsSum C q = 0
      simpa [FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul] using (hz q hq0 hq).tsum_eq
  have hp0 := hp.eq_zero_of_eventually he
  have hC (n : ℕ) : C n = 0 := by
    have hcoef : (FormalMultilinearSeries.ofScalars ℂ C).coeff n =
        (0 : FormalMultilinearSeries ℂ ℂ ℂ).coeff n :=
      congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) hp0
    rw [FormalMultilinearSeries.coeff_ofScalars] at hcoef
    simpa [FormalMultilinearSeries.coeff] using hcoef
  funext j
  by_cases hj : j < -(D : ℤ)
  · have hdD : d ≤ D := le_max_left _ _
    have heD : e ≤ D := le_max_right _ _
    rw [ha0 j (by omega), hb0 j (by omega)]
  · let n := (j + (D : ℤ)).toNat
    have hn : (n : ℤ) - (D : ℤ) = j := by dsimp [n]; omega
    exact sub_eq_zero.mp (by simpa only [C, hn] using hC n)

/-- Verify the translation step: translate the series termwise and use Laurent uniqueness. -/
theorem translation_case : H1 := by
  intro N k m hN f a b ha hb j
  let c := fun i : ℤ => a i * Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I * (i : ℂ) * (m : ℂ) / (N : ℂ))
  have hc : HasExpansion N (f ∣[k] (ModularGroup.T ^ m)) c := by
    obtain ⟨d, Y, ha0, ha⟩ := ha
    refine ⟨d, Y, fun i hi => by simp [c, ha0 i hi], ?_⟩
    intro τ hτ
    have him : (ModularGroup.T ^ m • τ).im = τ.im := ModularGroup.im_T_zpow_smul τ m
    have hs := ha (ModularGroup.T ^ m • τ) (him.symm ▸ hτ)
    have hslash : (f ∣[k] (ModularGroup.T ^ m)) τ = f (ModularGroup.T ^ m • τ) := by
      have hd : UpperHalfPlane.denom (ModularGroup.T ^ m : SL(2, ℤ)) (τ : ℂ) = 1 := by
        change ((↑((ModularGroup.T ^ m) 1 0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) +
          ((↑((ModularGroup.T ^ m) 1 1 : ℤ) : ℝ) : ℂ) = 1
        simp [ModularGroup.coe_T_zpow]
      rw [ModularForm.SL_slash_apply, hd, one_zpow, mul_one]
    rw [hslash]
    apply hs.congr_fun
    intro n
    let i : ℤ := (n : ℤ) - d
    change c i * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (i : ℂ) * (τ : ℂ) / (N : ℂ)) =
      a i * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (i : ℂ) *
        ((ModularGroup.T ^ m • τ : UpperHalfPlane) : ℂ) / (N : ℂ))
    dsimp only [c]
    rw [ModularGroup.coe_T_zpow_smul_eq]
    rw [mul_add, add_div, Complex.exp_add]
    ring
  exact congrFun (expansion_unique hN hb hc) j

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_241672.main := by
  intro h1 h2 h3
  constructor
  · intro N k hN f γ hf hγ a b ha hb hai
    let s : ℤ := -(γ 0 1 * γ 1 1)
    let δ := γ * ModularGroup.T ^ s
    obtain ⟨h00, h01, h10⟩ := right_translate γ s
    have hδ : δ ∈ Gamma0 N := by
      rw [Gamma0_mem]
      change ((γ * ModularGroup.T ^ s) 1 0 : ZMod N) = 0
      rw [h10]
      exact Gamma0_mem.mp hγ
    have hbδ : (δ 0 1 : ZMod N) = 0 := by
      change ((γ * ModularGroup.T ^ s) 0 1 : ZMod N) = 0
      rw [h01]
      simp only [s, Int.cast_add, Int.cast_mul, Int.cast_neg]
      rw [mul_comm (γ 0 1 : ZMod N), mul_neg, ← mul_assoc, diagonal_product hγ, one_mul,
        neg_add_cancel]
    obtain ⟨c, hc⟩ := hf.2 δ
    have hci : ∀ j : ℤ, IsIntegral ℤ (c j) := by
      by_cases hd : (δ 0 0 : ZMod N) = 1
      · have hd11 := diagonal_product hδ
        rw [hd, one_mul] at hd11
        have hδ' : δ ∈ Gamma N := Gamma_mem.mpr ⟨hd, hbδ, Gamma0_mem.mp hδ, hd11⟩
        have hinv : ((f : UpperHalfPlane → ℂ) ∣[k] δ) = f :=
          SlashInvariantForm.slash_action_eqn f _ (by simpa [level] using hδ')
        rw [hinv] at hc
        have hsame : HasExpansion N ((f : UpperHalfPlane → ℂ) ∣[k] (ModularGroup.T ^ (0 : ℤ))) c := by
          simpa [SlashAction.slash_one] using hc
        intro j
        have hj := h1 N k 0 hN f a c ha hsame j
        simpa [show c j = a j by simpa using hj] using hai j
      · exact h2 N k hN f δ hf hδ hbδ hd a c ha hc hai
    have hback : δ * ModularGroup.T ^ (-s) = γ := by
      dsimp [δ]
      rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
    have hb' : HasExpansion N (((f : UpperHalfPlane → ℂ) ∣[k] δ) ∣[k] (ModularGroup.T ^ (-s))) b := by
      rw [← SlashAction.slash_mul, hback]
      exact hb
    intro j
    rw [h1 N k (-s) hN _ c b hc hb' j]
    exact (hci j).mul (phase_integral hN j (-s))
  · obtain ⟨f, a, hf, ha, hai, hlead⟩ := h3
    obtain ⟨b, hb⟩ := hf.2 ModularGroup.T
    refine ⟨f, ModularGroup.T, a, b, hf, (Gamma1_mem 3 _).mpr ?_, ha, hb, hai, ?_⟩
    · norm_num [ModularGroup.T]
    · intro hbi
      obtain ⟨c, hc⟩ := hbi (-1)
      have hb' : HasExpansion 3 ((f : UpperHalfPlane → ℂ) ∣[(0 : ℤ)] (ModularGroup.T ^ (1 : ℤ))) b := by
        simpa using hb
      have hp := h1 3 0 1 (by norm_num) f a b ha hb' (-1)
      rw [hlead, one_mul, hc] at hp
      exact level_three_phase_im (by simpa using (congrArg Complex.im hp).symm)

end OMA.R_mo_241672_R1
end OMAWrapR1

section OMAWrapH2
open UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup OMA.S_mo_241672 Filter
open scoped Manifold MatrixGroups ModularForm Topology
namespace OMA.H2Lemmas

theorem expansion_unique {N : ℕ} (hN : 0 < N) {f : ℍ → ℂ} {a b : ℤ → ℂ}
    (ha : HasExpansion N f a) (hb : HasExpansion N f b) : a = b := by
  funext j
  have hb' : HasExpansion N (f ∣[(0:ℤ)] (ModularGroup.T ^ (0:ℤ))) b := by
    simpa [SlashAction.slash_one] using hb
  have := OMA.R_mo_241672_R1.translation_case N 0 0 hN f a b ha hb' j
  simpa using this.symm

theorem diagonal_product {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    (γ 0 0 : ZMod N) * (γ 1 1 : ZMod N) = 1 := by
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.property
  have hz := congrArg (fun x : ℤ => (x : ZMod N)) hd
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_one, Gamma0_mem.mp hγ,
    mul_zero, sub_zero] using hz

end OMA.H2Lemmas

noncomputable section
namespace Diamond

open Finset in
theorem integral_diagonal {ι V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Infinite ι] [DecidableEq ι] (v : ι → V) (L : ι → V →ₗ[ℂ] ℂ) (d : ι → ℕ) (x : ℂ)
    (h : ∀ i j, IsIntegral ℤ (L i (v j) - if i = j then (d i : ℂ) * x else 0))
    (hd : ∀ i, 0 < d i) (m : ℕ) (hm : ∀ i, (d i).Coprime m) :
    ∃ D : ℕ, 0 < D ∧ D.Coprime m ∧ IsIntegral ℤ ((D : ℂ) * x) := by
  classical
  obtain ⟨s,c,hc,i,hi,hci⟩ := not_linearIndependent_iff.mp
    (show ¬LinearIndependent ℂ v from fun hl => not_finite_iff_infinite.mpr inferInstance hl.finite)
  let D := ∏ j ∈ s, d j
  refine ⟨D, prod_pos fun j _ => hd j, Nat.coprime_prod_left_iff.mpr fun j _ => hm j, ?_⟩
  let R := integralClosure ℤ ℂ
  let M := Submodule.span R (c '' ↑s)
  have mem (j) (hj : j ∈ s) : c j ∈ M := Submodule.subset_span ⟨j,hj,rfl⟩
  apply isIntegral_trans (A := R)
  refine isIntegral_of_smul_mem_submodule M (fun he => hci (by
    simpa [he] using mem i hi)) (Submodule.fg_span (s.finite_toSet.image c)) _ ?_
  intro z hz
  induction hz using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [smul_add]; exact M.add_mem ha hb
  | smul a b _ hb => rw [smul_comm]; exact M.smul_mem a hb
  | mem z hz =>
    obtain ⟨j,hj,rfl⟩ := hz
    change j ∈ s at hj
    have ht : (∑ l ∈ s, (L j (v l) - if j = l then (d j : ℂ) * x else 0) * c l) ∈ M :=
      M.sum_mem fun l hl => M.smul_mem (⟨_,h j l⟩ : R) (mem l hl)
    have he := congrArg (L j) hc
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at he
    simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, if_pos hj] at ht
    simp_rw [mul_comm (L j _)] at ht
    rw [he, zero_sub, M.neg_mem_iff] at ht
    obtain ⟨t,ht'⟩ := show d j ∣ D from dvd_prod_of_mem d hj
    rw [smul_eq_mul, ht', Nat.cast_mul, mul_comm (d j : ℂ), mul_assoc, mul_assoc (t : ℂ)]
    rw [mul_assoc] at ht
    exact M.smul_mem (⟨_,isIntegral_natCast t⟩ : R) ht


theorem prime_diagonal {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {N u n w : ℕ} (hN : N ≠ 0) (hu : u.Coprime N)
    (x : ℂ) (L : ℕ → V →ₗ[ℂ] ℂ)
    (hv : ∀ p : ℕ, p.Prime → p ≡ u [MOD N] → n < p → ∃ v : V,
      ∀ r : ℕ, r.Prime → n < r →
        IsIntegral ℤ (L r v - if r = p then (p : ℂ)^w * x else 0)) :
    IsIntegral ℤ x := by
  classical
  have aux (m : ℕ) (hm : 0 < m) :
      ∃ D : ℕ, 0 < D ∧ D.Coprime m ∧ IsIntegral ℤ ((D : ℂ) * x) := by
    let S := {p : ℕ | (p.Prime ∧ p ≡ u [MOD N]) ∧ max m n < p}
    have hS : S.Infinite := Nat.frequently_atTop_iff_infinite.mp
      ((Nat.frequently_atTop_prime_and_modEq hN hu).and_eventually (eventually_gt_atTop _))
    letI := hS.to_subtype
    have hlt (p : S) := lt_of_le_of_lt (le_max_right m n) p.property.2
    choose v hv' using fun p : S => hv p p.property.1.1 p.property.1.2 (hlt p)
    refine integral_diagonal v (fun p => L p) (fun p => p.val ^ w) x ?_
      (fun p => pow_pos p.property.1.1.pos w) m ?_
    · intro i j
      have := hv' j i i.property.1.1 (hlt i)
      by_cases he : i = j
      · subst i; simpa using this
      · simpa [he, show i.val ≠ j.val from fun h => he (Subtype.ext h)] using this
    · intro i
      exact Nat.Coprime.pow_left _ (i.property.1.1.coprime_iff_not_dvd.mpr
        (fun h => (not_le.mpr (lt_of_le_of_lt (le_max_left m n) i.property.2)) (Nat.le_of_dvd hm h)))
  obtain ⟨d,hd,_,hdx⟩ := aux 1 one_pos
  obtain ⟨e,_,he,hex⟩ := aux d hd
  obtain ⟨a,b,hab⟩ := he.isCoprime
  have h' : (a : ℂ) * e + b * d = 1 := by exact_mod_cast hab
  convert! ((isIntegral_intCast a).mul hex).add ((isIntegral_intCast b).mul hdx) using 1
  rw [← mul_assoc, ← mul_assoc, ← add_mul, h', one_mul]


def ev {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {k : ℤ} (z : ℍ) : ModularForm Γ k →ₗ[ℂ] ℂ where
  toFun f := f z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem determine (k : ℤ) : ∃ s : Finset ℍ, ∀ f : ModularForm 𝒮ℒ k,
    (∀ z ∈ s, f z = 0) → f = 0 := by
  classical
  let K (s : Finset ℍ) : Submodule ℂ (ModularForm 𝒮ℒ k) :=
    ⨅ z ∈ s, LinearMap.ker (ev z)
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := wellFounded_lt.has_min (Set.range K) (Set.range_nonempty _)
  refine ⟨s,fun f hf => ?_⟩
  have hf' : f ∈ K s := by simpa [K,Submodule.mem_iInf,ev] using hf
  ext z
  have hle : K (insert z s) ≤ K s := by
    exact le_iInf₂ fun i hi => iInf₂_le i (Finset.mem_insert_of_mem hi)
  have he := le_of_eq (eq_of_le_of_not_lt hle (hs _ ⟨_,rfl⟩)).symm
  have h := he hf'
  simp [K,Submodule.mem_iInf,ev] at h
  exact h.1

theorem finite_forms (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne] (k : ℤ) :
    FiniteDimensional ℂ (ModularForm Γ k) := by
  classical
  obtain ⟨s,hs⟩ := determine (k * Nat.card (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ))
  apply Module.Finite.of_injective (LinearMap.pi fun i : s => ev (Γ := Γ) (k := k) i.val)
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  apply DFunLike.coe_injective
  rw [FunLike.coe_zero, ← ModularForm.norm_eq_zero_iff 𝒮ℒ]
  apply hs
  intro z hz
  letI := Fintype.ofFinite (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ)
  rw [ModularForm.coe_norm, Finset.prod_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ (⟦(1 : 𝒮ℒ)⟧ : 𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ))
  have hh : f z = 0 := congrFun hf ⟨z,hz⟩
  simpa [SlashAction.slash_one] using hh


open Function.Periodic (qParam)
variable {N p : ℕ}
def Exp (N : ℕ) (f : ℍ → ℂ) (a : ℕ → ℂ) :=
  ∀ᶠ (z : ℍ) in atImInfty, HasSum (fun n : ℕ => a n * qParam N z ^ n) (f z)

def sparse (p : ℕ) (a : ℕ → ℂ) (m : ℕ) := if p ∣ m then a (m / p) else 0

lemma sparse_sum {a : ℕ → ℂ} {v q : ℂ} (hp : 0 < p)
    (h : HasSum (fun n => a n * (q ^ p) ^ n) v) :
    HasSum (fun n => sparse p a n * q ^ n) v := by
  apply (Function.Injective.hasSum_iff (g := fun n => p * n)
    (fun _ _ he => Nat.eq_of_mul_eq_mul_left hp he) ?_).mp
  · simpa [Function.comp_def,sparse,Nat.mul_div_cancel_left _ hp,pow_mul] using h
  · intro m hm
    simp [sparse,show ¬p ∣ m from fun ⟨t,ht⟩ => hm ⟨t,ht.symm⟩]

lemma qscale (hp : 0 < p) (z : ℍ) : qParam N z = qParam (↑(p*N : ℕ)) z ^ p := by
  rw [Function.Periodic.qParam,Function.Periodic.qParam,← Complex.exp_nat_mul]
  push_cast
  congr 1
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp


lemma Exp.toExpansion {f : ℍ → ℂ} {a : ℕ → ℂ} (h : Exp N f a) :
    HasExpansion N f (fun j => if j < 0 then 0 else a j.toNat) := by
  obtain ⟨Y,hY⟩ := (atImInfty_mem _).mp h
  refine ⟨0,Y,fun j hj => by simp_all,fun z hz => ?_⟩
  apply (show HasSum (fun n : ℕ => a n * qParam N z ^ n) (f z) from hY z hz.le).congr_fun
  intro n
  simp [Function.Periodic.qParam,← Complex.exp_nat_mul,not_lt.mpr (Int.natCast_nonneg n)]
  <;> ring_nf <;> simp

lemma Exp.unique {f : ℍ → ℂ} {a b : ℕ → ℂ} (ha : Exp N f a) (hb : Exp N f b)
    (hN : 0 < N) (n : ℕ) : a n = b n := by
  have he := OMA.H2Lemmas.expansion_unique hN ha.toExpansion hb.toExpansion
  simpa [not_lt.mpr (Int.natCast_nonneg n)] using congrFun he (n : ℤ)

lemma npos (N : ℕ) [NeZero N] : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)

lemma period (N : ℕ) : (N : ℝ) ∈ (level N).strictPeriods := by
  change (N : ℝ) ∈ ((Gamma N).map (mapGL ℝ)).strictPeriods
  rw [strictPeriods_Gamma]
  exact AddSubgroup.mem_zmultiples _

lemma Exp.widen {f : ℍ → ℂ} {a : ℕ → ℂ} (h : Exp N f a) (hp : 0 < p) :
    Exp (p*N) f (sparse p a) := by
  filter_upwards [h] with z hz
  rw [qscale hp z] at hz
  exact sparse_sum hp hz

lemma phase (hp : 0 < p) (m n : ℕ) : qParam p (m : ℂ) ^ (p*n) = 1 := by
  rw [Function.Periodic.qParam,← Complex.exp_nat_mul]
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  convert! Complex.exp_int_mul_two_pi_mul_I ((m : ℤ) * n) using 2
  push_cast
  field_simp
  <;> ring


abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
def tri (N p : ℕ) : Option (ZMod p) → Mat
  | none => !![p,0;0,1]
  | some i => !![1,(N : ℤ) * i.val;0,p]

variable {p N : ℕ}
lemma tri_det (i : Option (ZMod p)) : (tri N p i).det = p := by
  cases i <;> simp [tri,Matrix.det_fin_two]

lemma factor [Fact p.Prime] (hn : (N : ZMod p) ≠ 0) (A : Mat) (ha : A.det = p) :
    ∃ i : Option (ZMod p), ∃ B : SL(2, ℤ), A = B.val * tri N p i := by
  have finish (i : Option (ZMod p)) (B : Mat) (he : A = B * tri N p i) :
      ∃ i : Option (ZMod p), ∃ B : SL(2, ℤ), A = B.val * tri N p i := by
    rw [he,Matrix.det_mul,tri_det] at ha
    have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    exact ⟨i,⟨B,mul_right_cancel₀ hp (ha.trans (one_mul _).symm)⟩,he⟩
  by_cases hz : ∀ r, (A r 0 : ZMod p) = 0
  · choose c hc using fun r => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hz r)
    apply finish none (Matrix.of fun r j => if j = 0 then c r else A r 1)
    ext r j
    fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,tri,hc,mul_comm]
  push Not at hz
  obtain ⟨r,hr⟩ := hz
  let i := (A r 1 : ZMod p) / (A r 0 * (N : ZMod p))
  have hdet : (A 0 0 : ZMod p) * A 1 1 - A 0 1 * A 1 0 = 0 := by
    rw [Matrix.det_fin_two] at ha
    simpa using congrArg (fun a : ℤ => (a : ZMod p)) ha
  have hd (s) : (p : ℤ) ∣ A s 1 - A s 0 * (N * (i.val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp [i]
    field_simp
    fin_cases r <;> fin_cases s <;> simp <;> first | linear_combination hdet | linear_combination -hdet | ring
  choose c hc using hd
  apply finish (some i) (Matrix.of fun s j => if j = 0 then A s 0 else c s)
  ext s j
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,tri]
  simpa [sub_eq_iff_eq_add',mul_comm,add_comm] using hc s


lemma tri_unique [Fact p.Prime] (hn : (N : ZMod p) ≠ 0)
    {i j : Option (ZMod p)} {g : SL(2, ℤ)} (he : tri N p i = g.val * tri N p j) :
    i = j := by
  have h (r s : Fin 2) := congrArg (fun A : Mat => (A r s : ZMod p)) he
  cases i <;> cases j
  · rfl
  · have a := h 0 0
    have b := h 1 0
    simp [tri, Matrix.mul_apply, Fin.sum_univ_two] at a b
    have hd := congrArg (fun t : ℤ => (t : ZMod p)) g.property
    rw [Matrix.det_fin_two] at hd
    simp [← a, ← b] at hd
  · have a := h 0 0
    simp [tri, Matrix.mul_apply, Fin.sum_univ_two] at a
  · have a := h 0 0
    have b := h 0 1
    simp [tri, Matrix.mul_apply, Fin.sum_univ_two] at a b
    rw [← a, one_mul] at b
    exact congrArg some (mul_left_cancel₀ hn b)


def twist (γ : SL(2, ℤ)) : Option (ZMod p) → SL(2, ℤ)
  | none => γ
  | some _ => 1

def rep (N : ℕ) (γ : SL(2, ℤ)) (i : Option (ZMod p)) :=
  (twist γ i).val * tri N p i

lemma rep_factor [Fact p.Prime] (hn : (N : ZMod p) ≠ 0)
    (γ g : SL(2, ℤ)) (i : Option (ZMod p)) :
    ∃ j : Option (ZMod p), ∃ b : SL(2, ℤ), rep N γ i * g.val = b.val * rep N γ j := by
  obtain ⟨j,c,hc⟩ := factor hn (rep N γ i * g.val) (by simp [rep,Matrix.det_mul,tri_det])
  refine ⟨j,c * (twist γ j)⁻¹, ?_⟩
  rw [hc,rep,← mul_assoc,← coe_mul, inv_mul_cancel_right]

lemma rep_perm [Fact p.Prime] (hn : (N : ZMod p) ≠ 0)
    (γ g : SL(2, ℤ)) :
    ∃ e : Equiv.Perm (Option (ZMod p)), ∃ b : Option (ZMod p) → SL(2, ℤ),
      ∀ i, rep N γ i * g.val = (b i).val * rep N γ (e i) := by
  choose j b hb using rep_factor hn γ g
  have hj : Function.Injective j := by
    intro i l hil
    have h : rep N γ i = (b i * (b l)⁻¹).val * rep N γ l := by
      have h₁ := hb i
      rw [hil] at h₁
      calc
        _ = rep N γ i * g.val * (g⁻¹).val := by rw [mul_assoc,← coe_mul,mul_inv_cancel,coe_one,mul_one]
        _ = _ := by
          rw [h₁]
          have he : (b i).val * rep N γ (j l) = (b i * (b l)⁻¹).val * (rep N γ l * g.val) := by
            rw [hb,← mul_assoc,← coe_mul, inv_mul_cancel_right]
          rw [he,mul_assoc,mul_assoc,← coe_mul,mul_inv_cancel,coe_one,mul_one]
    apply tri_unique hn (g := (twist γ i)⁻¹ * (b i * (b l)⁻¹) * twist γ l)
    unfold rep at h
    rw [coe_mul,coe_mul, mul_assoc, mul_assoc, ← h,
      ← mul_assoc,← coe_mul,inv_mul_cancel,coe_one,one_mul]
  exact ⟨Equiv.ofBijective j (Finite.injective_iff_bijective.mp hj),b,hb⟩


def red (N : ℕ) : Mat →+* Matrix (Fin 2) (Fin 2) (ZMod N) := (Int.castRingHom _).mapMatrix

lemma red_level {g : SL(2, ℤ)} : g ∈ Gamma N ↔ red N g.val = 1 := by
  rw [Gamma_mem,← Matrix.ext_iff]
  simp [red, Fin.forall_fin_two,and_assoc,Matrix.one_apply]

structure Good (N p : ℕ) (γ : SL(2, ℤ)) : Prop where
  hn : (N : ZMod p) ≠ 0
  h00 : (γ 0 0 : ZMod N) * p = 1
  h01 : (γ 0 1 : ZMod N) = 0
  h10 : (γ 1 0 : ZMod N) = 0
  h11 : (γ 1 1 : ZMod N) = p

variable {γ : SL(2, ℤ)}
lemma Good.red_rep (h : Good N p γ) (i : Option (ZMod p)) :
    red N (rep N γ i) = !![1,0;0,(p : ZMod N)] := by
  ext r s
  cases i <;> fin_cases r <;> fin_cases s <;>
    simp [red,rep,twist,tri,Matrix.mul_apply,Fin.sum_univ_two,h.h01,h.h10,h.h11,h.h00]

lemma Good.level (h : Good N p γ)
    {g b : SL(2, ℤ)} (hg : g ∈ Gamma N) {i j : Option (ZMod p)}
    (he : rep N γ i * g.val = b.val * rep N γ j) : b ∈ Gamma N := by
  have hu : IsUnit !![(1 : ZMod N),0;0,(p : ZMod N)] := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_fin_two]
    simpa using (show IsUnit (p : ZMod N) from ⟨⟨_,_,(mul_comm _ _).trans h.h00,h.h00⟩,rfl⟩)
  have hr := congrArg (red N) he
  rw [map_mul,map_mul,h.red_rep,h.red_rep,red_level.mp hg,mul_one] at hr
  apply red_level.mpr
  exact hu.mul_left_inj.mp (hr.symm.trans (one_mul _).symm)


variable [Fact p.Prime]

def U (N : ℕ) (i : Option (ZMod p)) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((Int.castRingHom ℝ).mapMatrix (tri N p i))
    (by rw [← RingHom.map_det,tri_det]; simpa using (Fact.out : p.Prime).ne_zero)

lemma Udet (i : Option (ZMod p)) : (U N i).det.val = p := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  change ((Int.castRingHom ℝ).mapMatrix (tri N p i)).det = _
  rw [← RingHom.map_det,tri_det]
  simp

def R (N : ℕ) (γ : SL(2, ℤ)) (i : Option (ZMod p)) :=
  mapGL ℝ (twist γ i) * U N i

lemma Rval (i : Option (ZMod p)) :
    (R N γ i).val = (Int.castRingHom ℝ).mapMatrix (rep N γ i) := by
  rw [rep,map_mul]
  rfl

lemma Rmul {i j : Option (ZMod p)} {g b : SL(2, ℤ)}
    (he : rep N γ i * g.val = b.val * rep N γ j) :
    R N γ i * mapGL ℝ g = mapGL ℝ b * R N γ j := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,Rval,Rval]
  simpa only [map_mul] using! congrArg (Int.castRingHom ℝ).mapMatrix he

instance arithLevel [NeZero N] : (level N).IsArithmetic := by unfold level; infer_instance
instance detLevel : (level N).HasDetOne := by unfold level; infer_instance

variable {k : ℤ}


def hecke [NeZero N] (h : Good N p γ) (f : ModularForm (level N) k) :
    ModularForm (level N) k where
  toFun := ∑ i : Option (ZMod p), (f : ℍ → ℂ) ∣[k] R N γ i
  slash_action_eq' := by
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨e,b,hb⟩ := rep_perm h.hn γ g
    rw [SlashAction.sum_slash]
    refine Eq.trans ?_ (Equiv.sum_comp e _)
    apply Finset.sum_congr rfl
    intro i _
    have hbi : mapGL ℝ (b i) ∈ level N := ⟨_,h.level hg (hb i),rfl⟩
    rw [← SlashAction.slash_mul,Rmul (hb i),SlashAction.slash_mul,
      SlashInvariantForm.slash_action_eqn f _ hbi]
  holo' := .sum fun i _ => f.holo'.slash _ _
  bdd_at_cusps' := by
    intro c hc
    apply (OnePoint.isBoundedAt_iff_forall_SL2Z
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc)).mpr
    intro g _
    rw [IsBoundedAtImInfty, BoundedAtFilter, SlashAction.sum_slash, Finset.sum_fn]
    apply Asymptotics.IsBigO.fun_sum
    intro i _
    obtain ⟨j,b,hb⟩ := rep_factor h.hn γ g i
    change IsBoundedAtImInfty (((f : ℍ → ℂ) ∣[k] R N γ i) ∣[k] mapGL ℝ g)
    rw [← SlashAction.slash_mul,Rmul hb,R,← mul_assoc,← map_mul, SlashAction.slash_mul]
    apply IsBoundedAtImInfty.slash k _ (ModularFormClass.bdd_at_infty_slash f (b * twist γ j))
    cases j <;> simp [U,tri]


lemma hecke_eval [NeZero N] (h : Good N p γ) (w : ℕ) (f : ModularForm (level N) (w : ℤ))
    (z : ℍ) :
    ((p : ℂ) • hecke h f) z =
      (p : ℂ)^w * ((f : ℍ → ℂ) ∣[(w : ℤ)] γ) (U N (none : Option (ZMod p)) • z) +
      ∑ i : ZMod p, f (U N (some i) • z) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  change (p : ℂ) * ((∑ i : Option (ZMod p), (f : ℍ → ℂ) ∣[(w : ℤ)] R N γ i) z) = _
  rw [Finset.sum_apply,Fintype.sum_option,mul_add,Finset.mul_sum]
  congr 1
  · rw [R, SlashAction.slash_mul, ModularForm.slash_apply]
    have hd : denom (U N (none : Option (ZMod p))) z = 1 := by simp [denom,U,tri]
    simp [σ,-Matrix.GeneralLinearGroup.val_det_apply,Udet,hp,abs_of_pos,hd,twist,zpow_sub₀ hp']
    change (p : ℂ) * (((f : ℍ → ℂ) ∣[(w : ℤ)] γ) _ * _) = _
    field_simp
  · apply Finset.sum_congr rfl
    intro i _
    have hd : denom (U N (some i)) z = p := by simp [denom,U,tri]
    rw [R, SlashAction.slash_mul, ModularForm.slash_apply]
    simp [σ,-Matrix.GeneralLinearGroup.val_det_apply,Udet,hp,abs_of_pos,hd,twist,zpow_sub₀ hp',SlashAction.slash_one]
    field_simp



lemma up (z : ℍ) :
    qParam N ↑(U N (none : Option (ZMod p)) • z) = qParam (↑(p*N : ℕ)) z ^ (p*p : ℕ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [coe_smul_of_det_pos (by rw [Udet]; exact hp),Function.Periodic.qParam,
    Function.Periodic.qParam,← Complex.exp_nat_mul]
  simp [num,denom,U,tri,-ZMod.natCast_val]
  congr 1
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  field_simp
  <;> ring
lemma down [NeZero N] (z : ℍ) (i : ZMod p) :
    qParam N ↑(U N (some i) • z) = qParam p i.val * qParam (↑(p*N : ℕ)) z := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [coe_smul_of_det_pos (by rw [Udet]; exact hp),Function.Periodic.qParam,
    Function.Periodic.qParam,Function.Periodic.qParam,← Complex.exp_add]
  simp [num,denom,U,tri,-ZMod.natCast_val]
  congr 1
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  field_simp
  <;> ring


lemma hecke_sum [NeZero N] (h : Good N p γ) (w : ℕ) (f : ModularForm (level N) (w : ℤ))
    {a b : ℕ → ℂ} (ha : Exp N f a) (hb : Exp N ((f : ℍ → ℂ) ∣[(w : ℤ)] γ) b) :
    Exp (p*N) ((p : ℂ) • hecke h f : ModularForm (level N) _) (fun m =>
      (p : ℂ)^w * sparse (p*p) b m + ∑ i : ZMod p, a m * qParam p (i.val : ℂ) ^ m) := by
  have ht (i : Option (ZMod p)) : Tendsto (fun z : ℍ => U N i • z) atImInfty atImInfty :=
    tendsto_smul_atImInfty (by cases i <;> simp [U,tri])
  have hA := eventually_all.mpr fun i : ZMod p => (ht (some i)).eventually ha
  filter_upwards [(ht none).eventually hb,hA] with z hz hA
  rw [hecke_eval]
  simp only [up] at hz
  have hp := (Fact.out : p.Prime).pos
  have hf (i : ZMod p) (_ : i ∈ Finset.univ) :
      HasSum (fun m => a m * qParam p (i.val : ℂ) ^ m * qParam (↑(p*N : ℕ)) z ^ m)
        (f (U N (some i) • z)) := by
    simpa only [down,mul_pow,mul_assoc] using hA i
  simpa only [add_mul,mul_assoc,Finset.sum_mul] using
    ((sparse_sum (Nat.mul_pos hp hp) hz).mul_left ((p : ℂ)^w)).add (hasSum_sum hf)


def coeffL [NeZero N] (k : ℤ) (m : ℕ) : ModularForm (level N) k →ₗ[ℂ] ℂ where
  toFun f := (qExpansion N f).coeff m
  map_add' f g := by
    simp only [FunLike.coe_add,ModularForm.qExpansion_add (npos N) (period N),map_add]
  map_smul' c f := by
    simp [ModularForm.qExpansion_smul (npos N) (period N)]

lemma sparse_diag {r n : ℕ} (hp : p.Prime) (hr : r.Prime) (hn : 0 < n) (hl : n < p)
    (b : ℕ → ℂ) :
    sparse (p*p) b (p*(r*n)) = if r = p then b n else 0 := by
  by_cases he : r = p
  · subst r
    simp [sparse,← mul_assoc,Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hp.pos)]
  · have hnd : ¬p ∣ r*n := fun h => (hp.dvd_mul.mp h).elim
      (fun h => he ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm)
      (fun h => (not_le.mpr hl) (Nat.le_of_dvd hn h))
    simp [sparse,Nat.mul_dvd_mul_iff_left hp.pos,hnd,he]


lemma hecke_coeff [NeZero N] (h : Good N p γ) (w : ℕ) (f : ModularForm (level N) (w : ℤ))
    {a b : ℕ → ℂ} (ha : Exp N f a) (hb : Exp N ((f : ℍ → ℂ) ∣[(w : ℤ)] γ) b)
    (hai : ∀ n, IsIntegral ℤ (a n)) {r n : ℕ} (hr : r.Prime) (hn : 0 < n) (hl : n < p) :
    IsIntegral ℤ (coeffL (w : ℤ) (r*n) ((p : ℂ) • hecke h f) -
      if r = p then (p : ℂ)^w * b n else 0) := by
  have hp : p.Prime := Fact.out
  let F := (p : ℂ) • hecke h f
  have he : Exp N F (fun i => (qExpansion N F).coeff i) :=
    Eventually.of_forall (ModularForm.hasSum_qExpansion F (npos N) (period N))
  have ht := (he.widen hp.pos).unique (hecke_sum h w f ha hb) (Nat.mul_pos hp.pos (Nat.pos_of_ne_zero (NeZero.ne N))) (p*(r*n))
  rw [sparse_diag hp hr hn hl] at ht
  simp only [sparse, dvd_mul_right, if_true,Nat.mul_div_cancel_left _ hp.pos,
    phase hp.pos,mul_one,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,
    mul_ite,mul_zero] at ht
  change IsIntegral ℤ ((qExpansion N F).coeff (r*n) - _)
  rw [ht,add_sub_cancel_left]
  exact (isIntegral_natCast p).mul (hai _)


theorem holomorphic [NeZero N] (hγ : γ ∈ Gamma0 N) (h01 : (γ 0 1 : ZMod N) = 0)
    (w : ℕ) (f : ModularForm (level N) (w : ℤ)) {a b : ℕ → ℂ} (ha : Exp N f a)
    (hb : Exp N ((f : ℍ → ℂ) ∣[(w : ℤ)] γ) b) (hai : ∀ n, IsIntegral ℤ (a n))
    (n : ℕ) (hn : 0 < n) : IsIntegral ℤ (b n) := by
  let u := (γ 1 1 : ZMod N).val
  have hu : (u : ZMod N) = γ 1 1 := ZMod.natCast_zmod_val _
  have hd := OMA.H2Lemmas.diagonal_product hγ
  have hunit : IsUnit (γ 1 1 : ZMod N) := ⟨⟨_,_,(mul_comm _ _).trans hd,hd⟩,rfl⟩
  have hcop := (ZMod.isUnit_iff_coprime u N).mp (hu.symm ▸ hunit)
  letI := finite_forms (level N) (w : ℤ)
  apply prime_diagonal (n := n) (w := w) (NeZero.ne N) hcop (b n)
    (fun r => coeffL (N := N) w (r*n))
  intro p hp hpu hl
  letI : Fact p.Prime := ⟨hp⟩
  have he := ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hpu).trans hu
  have hpn := (ZMod.isUnit_iff_coprime p N).mp (he.symm ▸ hunit)
  have hnp : (N : ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime N p).mpr hpn.symm).ne_zero
  have h : Good N p γ := ⟨hnp,by rwa [he],h01,Gamma0_mem.mp hγ,he.symm⟩
  exact ⟨(p : ℂ) • hecke h f,fun _ hr _ => hecke_coeff h w f ha hb hai hr hn hl⟩

end Diamond

namespace Diamond
open Function.Periodic (qParam)
variable {N : ℕ}

def conv (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (n+1), a i * b (n-i)

variable {a b : ℕ → ℂ} {f g : ℍ → ℂ}

lemma Exp.mul (ha : Exp N f a) (hb : Exp N g b) : Exp N (f*g) (conv a b) := by
  filter_upwards [ha,hb] with z h₁ h₂
  have hs := hasSum_sum_range_mul_of_summable_norm h₁.summable.norm h₂.summable.norm
  rw [h₁.tsum_eq,h₂.tsum_eq] at hs
  apply hs.congr_fun
  intro n
  rw [conv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  calc
    _ = a i * b (n-i) * (qParam N z ^ i * qParam N z ^ (n-i)) := by
      rw [← pow_add, Nat.add_sub_of_le hi']
    _ = _ := by ring

lemma Exp.add (ha : Exp N f a) (hb : Exp N g b) :
    Exp N (f+g) (fun n => a n + b n) := by
  filter_upwards [ha,hb] with z h₁ h₂
  simpa only [add_mul, Pi.add_apply] using h₁.add h₂

lemma Exp.scale (c : ℂ) (ha : Exp N f a) :
    Exp N (fun z => c * f z) (fun n => c * a n) := by
  filter_upwards [ha] with z h
  simpa only [mul_assoc] using h.mul_left c

lemma conv_int (ha : ∀ n, IsIntegral ℤ (a n)) (hb : ∀ n, IsIntegral ℤ (b n))
    (n : ℕ) : IsIntegral ℤ (conv a b n) :=
  IsIntegral.sum _ fun i _ => (ha i).mul (hb _)

lemma exp_one : Exp N 1 (fun n => if n = 0 then 1 else 0) := by
  filter_upwards with z
  simpa +contextual [ite_mul] using (hasSum_ite_eq (0 : ℕ) (1 : ℂ))

lemma Exp.limit [NeZero N] (ha : Exp N f a) : Tendsto f atImInfty (𝓝 (a 0)) := by
  obtain ⟨z,hz⟩ := ha.exists
  let P := FormalMultilinearSeries.ofScalars ℂ a
  have hp : 0 < P.radius := by
    refine lt_of_lt_of_le (show 0 < (↑‖qParam N z‖₊ : ENNReal) by
      simp [Function.Periodic.qParam,Complex.exp_ne_zero]) (P.le_radius_of_summable ?_)
    simpa [P,FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow] using hz.summable.norm
  have hc := (P.hasFPowerSeriesOnBall hp).hasFPowerSeriesAt.continuousAt.tendsto.comp
    (qParam_tendsto_atImInfty (npos N))
  have h0 : P.sum 0 = a 0 := by
    simp [P,FormalMultilinearSeries.sum,zero_pow_eq, ite_mul,tsum_ite_eq]
  rw [h0] at hc
  apply hc.congr'
  filter_upwards [ha] with z hz
  change FormalMultilinearSeries.ofScalarsSum a (qParam N z) = _
  simpa [FormalMultilinearSeries.ofScalars_sum_eq,smul_eq_mul] using hz.tsum_eq

open ModularForm EisensteinSeries

def sig (k n : ℕ) : ℂ := ArithmeticFunction.sigma k n

lemma sig_int (k n : ℕ) : IsIntegral ℤ (sig k n) := isIntegral_natCast _

lemma linear_int (n : ℕ) : IsIntegral ℤ ((5 * sig 3 n + 7 * sig 5 n) / 12) := by
  have hd : ∀ d : ZMod 12, 5*d^3+7*d^5=0 := by decide
  have h : 12 ∣ 5 * ArithmeticFunction.sigma 3 n + 7 * ArithmeticFunction.sigma 5 n := by
    rw [← ZMod.natCast_eq_zero_iff, ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply]
    push_cast
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => hd _
  obtain ⟨m,hm⟩ := h
  have he := congrArg (fun x : ℕ => (x : ℂ)) hm
  push_cast at he
  rw [sig,sig, he, mul_div_cancel_left₀ _ (by norm_num : (12 : ℂ) ≠ 0)]
  exact isIntegral_natCast _

def A (z : ℍ) := (E₄ z - 1)/240
def B (z : ℍ) := (1 - E₆ z)/504

lemma expA : Exp 1 A (sig 3) := by
  have h : Exp 1 E₄ (fun n => (qExpansion 1 E₄).coeff n) :=
    Eventually.of_forall (by simpa using ModularForm.hasSum_qExpansion E₄ one_pos one_mem_strictPeriods_SL)
  have he := (h.add (exp_one.scale (-1))).scale (1/240)
  convert! he using 1
  · funext z
    simp [A]
    ring
  · funext n
    rw [E₄,E_qExpansion_coeff _ ⟨2,rfl⟩]
    by_cases hn : n = 0 <;> norm_num [sig,hn, show bernoulli 4 = -1 / 30 by decide +kernel]
    <;> ring

lemma expB : Exp 1 B (sig 5) := by
  have h : Exp 1 E₆ (fun n => (qExpansion 1 E₆).coeff n) :=
    Eventually.of_forall (by simpa using ModularForm.hasSum_qExpansion E₆ one_pos one_mem_strictPeriods_SL)
  have he := ((exp_one.add (h.scale (-1)))).scale (1/504)
  convert! he using 1
  · funext z
    simp [B]
    ring
  · funext n
    rw [E₆,E_qExpansion_coeff _ ⟨3,rfl⟩]
    by_cases hn : n = 0 <;> norm_num [sig,hn, show bernoulli 6 = 1 / 42 by decide +kernel]
    <;> ring

lemma delta_integral (n : ℕ) : IsIntegral ℤ ((qExpansion 1 discriminant).coeff n) := by
  have h := ((((expA.scale 5).add (expB.scale 7)).scale (1/12)).add
    ((expA.mul expA).scale 100)).add (((expA.mul expA).mul expA).scale 8000)
  have hh := h.add ((expB.mul expB).scale (-147))
  have hd : Exp 1 discriminant (fun i => (qExpansion 1 discriminant).coeff i) :=
    Eventually.of_forall (by simpa using
      ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos one_mem_strictPeriods_SL)
  have eq : (fun z => 1 / 12 * (5 * A z + 7 * B z)) + (fun z => 100 * (A * A) z) +
      (fun z => 8000 * (A * A * A) z) + (fun z => -147 * (B * B) z) = discriminant := by
    funext z
    simp only [Pi.add_apply, Pi.mul_apply, A, B, discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  nth_rw 1 [← eq] at hd
  rw [hd.unique hh one_pos n]
  have hi : IsIntegral ℤ ((1:ℂ) / 12 * (5 * sig 3 n + 7 * sig 5 n)) := by
    rw [one_div,inv_mul_eq_div]
    exact linear_int n
  have h3 := sig_int 3
  have h5 := sig_int 5
  exact ((hi.add ((show IsIntegral ℤ (100 : ℂ) by exact_mod_cast isIntegral_natCast (R := ℤ) (B := ℂ) 100).mul
      (conv_int h3 h3 n))).add ((show IsIntegral ℤ (8000 : ℂ) by exact_mod_cast isIntegral_natCast (R := ℤ) (B := ℂ) 8000).mul
      (conv_int (conv_int h3 h3) h3 n))).add
      ((show IsIntegral ℤ (-147 : ℂ) by exact_mod_cast (isIntegral_natCast (R := ℤ) (B := ℂ) 147).neg).mul
        (conv_int h5 h5 n))

def unitD (z : ℍ) := discriminant z / qParam 1 z

lemma unitD_exp : Exp 1 unitD (fun i => (qExpansion 1 discriminant).coeff (i+1)) := by
  have h0 : (qExpansion 1 discriminant).coeff 0 = 0 := by
    exact CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  filter_upwards with z
  have h : HasSum (fun i => (qExpansion 1 discriminant).coeff i * qParam 1 z ^ i)
      (discriminant z) := ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos one_mem_strictPeriods_SL z
  have ht := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.range_one,Finset.sum_singleton,h0,zero_mul,sub_zero] at ht
  have hq : qParam 1 z ≠ 0 := Complex.exp_ne_zero _
  simp only [Nat.cast_one,unitD]
  apply (ht.div_const (qParam 1 z)).congr_fun
  intro n
  rw [pow_succ,← mul_assoc,mul_div_cancel_right₀ _ hq]

def shift (N D : ℕ) (f : ℍ → ℂ) (z : ℍ) := qParam N z ^ D * f z

lemma shifted {a : ℤ → ℂ} (ha : HasExpansion N f a) :
    ∃ d : ℕ, (∀ j : ℤ, j < -(d : ℤ) → a j = 0) ∧ ∀ D : ℕ, d ≤ D →
      Exp N (shift N D f) (fun n => a ((n : ℤ) - D)) := by
  obtain ⟨d,Y,hzero,hs⟩ := ha
  refine ⟨d,hzero,fun D hD => ?_⟩
  have hY : ∀ᶠ z : ℍ in atImInfty, Y < z.im :=
    (atImInfty_mem _).mpr ⟨Y+1,fun z hz => by change Y < z.im; linarith⟩
  filter_upwards [hY] with z hz
  let q := qParam N z
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  apply (hasSum_nat_add_iff' (D-d)).mp
  have h0 : (∑ i ∈ Finset.range (D-d), a ((i : ℤ) - D) * q ^ i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [hzero _ (by omega),zero_mul]
  rw [h0,sub_zero]
  apply ((hs z hz).mul_left (q ^ D)).congr_fun
  intro i
  have he (j : ℤ) : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) *
      (z : ℂ) / (N : ℂ)) = q ^ j := by
    rw [show q = qParam N z from rfl, qParam,← Complex.exp_int_mul]
    push_cast
    congr 1
    ring
  dsimp only
  rw [he, show ((i+(D-d) : ℕ) : ℤ) - D = (i:ℤ)-d by omega, mul_left_comm,
    ← zpow_natCast q D,← zpow_add₀ hq, ← zpow_natCast q (i+(D-d))]
  congr 2
  omega

variable {k : ℤ}
lemma all_cusps [NeZero N] {F : SlashInvariantForm (level N) k}
    (hF : WeaklyHolomorphic N F) :
    ∃ d : ℕ, ∀ D : ℕ, d ≤ D → ∀ g : SL(2, ℤ), ∃ c : ℕ → ℂ,
      Exp N (shift N D ((F : ℍ → ℂ) ∣[k] g)) c := by
  letI := Gamma_normal N
  let S := SL(2, ℤ) ⧸ Gamma N
  choose a ha using fun i : S => hF.2 i.out
  choose d _ hd using fun i => shifted (ha i)
  obtain ⟨m,hm⟩ := (Set.finite_range d).bddAbove
  refine ⟨m, fun D hD g => ?_⟩
  let i : S := ⟦g⟧
  have hg : g / i.out ∈ Gamma N :=
    QuotientGroup.eq_iff_div_mem.mp (QuotientGroup.out_eq' i).symm
  have he : (F : ℍ → ℂ) ∣[k] g = (F : ℍ → ℂ) ∣[k] i.out := by
    have h : (F : ℍ → ℂ) ∣[k] (g / i.out) = F :=
      SlashInvariantForm.slash_action_eqn F _ ⟨_,hg,rfl⟩
    conv_rhs => rw [← h, ← SlashAction.slash_mul, div_mul_cancel]
  rw [he]
  exact ⟨_, hd i D ((hm (Set.mem_range_self i)).trans hD)⟩

lemma unit_pow [NeZero N] (t : ℕ) :
    ∃ u : ℕ → ℂ, Exp N (unitD ^ t) u ∧ u 0 = 1 ∧ ∀ n, IsIntegral ℤ (u n) := by
  induction t with
  | zero =>
    rw [pow_zero]
    exact ⟨_, exp_one, rfl, fun n => by split; exact isIntegral_one; exact isIntegral_zero⟩
  | succ t ih =>
    obtain ⟨u,hu,h0,hi⟩ := ih
    have hp := Nat.pos_of_ne_zero (NeZero.ne N)
    have hd := unitD_exp.widen hp
    rw [Nat.mul_one] at hd
    rw [pow_succ]
    refine ⟨_, hu.mul hd, ?_, conv_int hi ?_⟩
    · simp [conv,h0,sparse,discriminant_qExpansion_coeff_one]
    · intro n
      unfold sparse
      split
      · exact delta_integral _
      · exact isIntegral_zero

lemma clear_eq [NeZero N] (t : ℕ) (f : ℍ → ℂ) :
    discriminant ^ t * f = unitD ^ t * shift N (N*t) f := by
  funext z
  have he := qscale (N := 1) (Nat.pos_of_ne_zero (NeZero.ne N)) z
  rw [Nat.mul_one,Nat.cast_one] at he
  have hq : qParam 1 z ≠ 0 := Complex.exp_ne_zero _
  simp only [Pi.mul_apply, Pi.pow_apply, unitD, shift, pow_mul,← he,div_pow,
    ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hq)]

lemma clear_slash (t : ℕ) (f : ℍ → ℂ) (g : SL(2, ℤ)) :
    (discriminant ^ t * f) ∣[12 * (t:ℤ) + k] g =
      discriminant ^ t * (f ∣[k] g) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ',mul_assoc,mul_assoc, Nat.cast_succ,
      show 12 * ((t:ℤ)+1) + k = 12 + (12 * (t:ℤ) + k) by ring,
      ModularForm.mul_slash_SL2,ih]
    have he : discriminant ∣[(12:ℤ)] g = discriminant :=
      SlashInvariantForm.slash_action_eqn CuspForm.discriminant _ ⟨g,rfl⟩
    rw [he]

lemma make_form [NeZero N] (F : SlashInvariantForm (level N) k)
    (hF : WeaklyHolomorphic N F) (t w : ℕ) (hw : (w:ℤ) = 12 * (t:ℤ) + k)
    (hc : ∀ g : SL(2, ℤ), ∃ c : ℕ → ℂ, Exp N (shift N (N*t) ((F : ℍ → ℂ) ∣[k] g)) c) :
    ∃ G : ModularForm (level N) (w : ℤ), (G : ℍ → ℂ) = discriminant ^ t * (F : ℍ → ℂ) := by
  rw [hw]
  refine ⟨{ toFun := discriminant ^ t * (F : ℍ → ℂ)
            slash_action_eq' := ?_
            holo' := (CuspForm.discriminant.holo'.pow t).mul hF.1
            bdd_at_cusps' := ?_ },rfl⟩
  · rintro _ ⟨g,hg,rfl⟩
    have he : (F : ℍ → ℂ) ∣[k] g = F :=
      SlashInvariantForm.slash_action_eqn F _ ⟨_,hg,rfl⟩
    exact (clear_slash t _ g).trans (by rw [he])
  · intro c hc'
    apply (OnePoint.isBoundedAt_iff_forall_SL2Z
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc')).mpr
    intro g _
    obtain ⟨a,ha⟩ := hc g
    obtain ⟨u,hu,_⟩ := unit_pow (N := N) t
    rw [clear_slash,clear_eq (N := N)]
    exact (hu.mul ha).limit.isBigO_one ℝ

lemma cancel_unit {u c : ℕ → ℂ} (hu : u 0 = 1) (hi : ∀ n, IsIntegral ℤ (u n))
    (hc : c 0 = 0) (h : ∀ n : ℕ, 0 < n → IsIntegral ℤ (conv u c n)) :
    ∀ n, IsIntegral ℤ (c n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · rw [hn,hc]
      exact isIntegral_zero
    have ht := h n (Nat.pos_of_ne_zero hn)
    rw [conv, Finset.sum_range_succ',hu,one_mul,Nat.sub_zero] at ht
    have hs : IsIntegral ℤ (∑ i ∈ Finset.range n, u (i+1) * c (n-(i+1))) := by
      apply IsIntegral.sum
      intro i _
      exact (hi _).mul (ih _ (by omega))
    simpa using ht.sub hs

end Diamond

open Diamond ModularForm

-- Step mo-241672.R1.H2: hypothesis H2 of reduction mo-241672.R1
-- Credit: @apullin

theorem mo241672_sol_h2 : OMA.R_mo_241672_R1.H2 := by
  intro N k hN F γ hF hγ h01 _ a b ha hb hi
  letI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨d,hd⟩ := all_cusps hF
  obtain ⟨e,_,he⟩ := shifted ha
  obtain ⟨l,hl0,hl⟩ := shifted hb
  let t := d + e + l + k.natAbs + 1
  let w := (12 * (t:ℤ) + k).toNat
  have hw : (w:ℤ) = 12 * (t:ℤ) + k := by unfold w t; omega
  have ht : t ≤ N*t := Nat.le_mul_of_pos_left _ hN
  have hd' : d ≤ N*t := by unfold t at *; omega
  have he' : e ≤ N*t := by unfold t at *; omega
  have hl' : l < N*t := by unfold t at *; omega
  obtain ⟨G,hG⟩ := make_form F hF t w hw (hd _ hd')
  obtain ⟨u,hu,hu0,hui⟩ := unit_pow (N := N) t
  let a' (n : ℕ) := a ((n:ℤ) - ↑(N*t))
  let b' (n : ℕ) := b ((n:ℤ) - ↑(N*t))
  have hA : Exp N G (conv u a') := by
    rw [hG,clear_eq (N := N)]
    exact hu.mul (he _ he')
  have hB : Exp N ((G : ℍ → ℂ) ∣[(w:ℤ)] γ) (conv u b') := by
    rw [hG,hw,clear_slash,clear_eq (N := N)]
    exact hu.mul (hl _ hl'.le)
  have hbi := cancel_unit (c := b') hu0 hui (hl0 _ (by omega))
    (holomorphic hγ h01 w G hA hB (conv_int hui (fun i => hi _)))
  intro j
  by_cases hj : j < -(l:ℤ)
  · rw [hl0 _ hj]
    exact isIntegral_zero
  have heq : ((j + ↑(N*t) : ℤ).toNat : ℤ) - ↑(N*t) = j := by omega
  simpa only [b',heq] using hbi (j + ↑(N*t)).toNat

end -- closes H2's unclosed noncomputable section (standalone L24)
end OMAWrapH2

section OMAWrapH3

-- Step mo-241672.R1.H3: hypothesis H3 of reduction mo-241672.R1
-- Credit: @Whiteoak789
-- H3 := ∃ (f : SlashInvariantForm (level 3) 0) (a : ℤ → ℂ),
--     WeaklyHolomorphic 3 f ∧ HasExpansion 3 f a ∧ IntegerCoeffs a ∧ a (-1) = 1

namespace OMA.Mo241672R1H3Proof

open UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup OMA.S_mo_241672
  Filter ModularForm Complex
open scoped Manifold MatrixGroups ModularForm Real Topology

private noncomputable def E4 : ModularForm 𝒮ℒ 4 :=
  ModularForm.E (by decide : 3 ≤ 4)

private noncomputable def Δ : CuspForm 𝒮ℒ 12 :=
  CuspForm.discriminant

private noncomputable def jFun (z : ℍ) : ℂ :=
  (E4 z) ^ 3 / Δ z

private noncomputable def div3 (τ : ℍ) : ℍ :=
  ⟨(τ : ℂ) / 3, by
    rw [Complex.div_ofNat_im]
    exact div_pos τ.im_pos (by norm_num)⟩

private noncomputable def mul3 (τ : ℍ) : ℍ :=
  ⟨3 * (τ : ℂ), by
    rw [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
    exact mul_pos (by norm_num) τ.im_pos⟩

private noncomputable def shiftDiv3 (v : ℤ) (τ : ℍ) : ℍ :=
  ⟨((τ : ℂ) + (v : ℂ)) / 3, by
    rw [Complex.div_ofNat_im, Complex.add_im, Complex.intCast_im, add_zero]
    exact div_pos τ.im_pos (by norm_num)⟩

private noncomputable def fFun (τ : ℍ) : ℂ :=
  jFun (div3 τ)

private lemma E4_slash (γ : SL(2, ℤ)) (z : ℍ) :
    E4 (γ • z) = (denom γ z) ^ (4 : ℤ) * E4 z := by
  have h := congrFun (E4.slash_action_eq' (γ : GL (Fin 2) ℝ) ⟨γ, rfl⟩) z
  change ((E4 : ℍ → ℂ) ∣[(4 : ℤ)] γ) z = E4 z at h
  rw [SL_slash_apply] at h
  have hden : denom γ z ≠ 0 := UpperHalfPlane.denom_ne_zero γ z
  have hpow : (denom γ z) ^ (4 : ℤ) ≠ 0 := zpow_ne_zero 4 hden
  rw [zpow_neg] at h
  calc E4 (γ • z)
      = E4 (γ • z) * ((denom γ z) ^ (4 : ℤ))⁻¹ * (denom γ z) ^ (4 : ℤ) := by
          rw [mul_assoc, inv_mul_cancel₀ hpow, mul_one]
    _ = E4 z * (denom γ z) ^ (4 : ℤ) := by rw [h]
    _ = (denom γ z) ^ (4 : ℤ) * E4 z := mul_comm _ _

private lemma Δ_slash (γ : SL(2, ℤ)) (z : ℍ) :
    Δ (γ • z) = (denom γ z) ^ (12 : ℤ) * Δ z := by
  have h := congrFun (Δ.slash_action_eq' (γ : GL (Fin 2) ℝ) ⟨γ, rfl⟩) z
  change ((Δ : ℍ → ℂ) ∣[(12 : ℤ)] γ) z = Δ z at h
  rw [SL_slash_apply] at h
  have hden : denom γ z ≠ 0 := UpperHalfPlane.denom_ne_zero γ z
  have hpow : (denom γ z) ^ (12 : ℤ) ≠ 0 := zpow_ne_zero 12 hden
  rw [zpow_neg] at h
  calc Δ (γ • z)
      = Δ (γ • z) * ((denom γ z) ^ (12 : ℤ))⁻¹ * (denom γ z) ^ (12 : ℤ) := by
          rw [mul_assoc, inv_mul_cancel₀ hpow, mul_one]
    _ = Δ z * (denom γ z) ^ (12 : ℤ) := by rw [h]
    _ = (denom γ z) ^ (12 : ℤ) * Δ z := mul_comm _ _

private lemma jFun_invariant (γ : SL(2, ℤ)) (z : ℍ) : jFun (γ • z) = jFun z := by
  simp only [jFun, E4_slash, Δ_slash, mul_pow]
  have hden : denom γ z ≠ 0 := UpperHalfPlane.denom_ne_zero γ z
  have hpow : (denom γ z) ^ (12 : ℤ) ≠ 0 := zpow_ne_zero 12 hden
  have h12 : ((denom γ z) ^ (4 : ℤ)) ^ 3 = (denom γ z) ^ (12 : ℤ) := by
    rw [← zpow_natCast ((denom γ z) ^ (4 : ℤ)) 3, ← zpow_mul]
    norm_num
  rw [h12, mul_div_mul_left _ _ hpow]

private lemma sl_smul_coe (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) =
      ((γ 0 0 : ℂ) * (z : ℂ) + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) := by
  simpa [UpperHalfPlane.num, UpperHalfPlane.denom] using
    (UpperHalfPlane.coe_smul_of_det_pos (g := (γ : GL (Fin 2) ℝ)) (by simp) z)

private lemma div3_smul_gamma3 (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma 3) (τ : ℍ) :
    ∃ γ' : SL(2, ℤ), div3 (γ • τ) = γ' • div3 τ := by
  have hb0 : (γ 0 1 : ZMod 3) = 0 := by
    have hmap : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3)) γ = 1 :=
      (CongruenceSubgroup.Gamma_mem' (N := 3) (γ := γ)).mp hγ
    have h01 := congrArg (fun M : SL(2, ZMod 3) => M 0 1) hmap
    simpa using h01
  have hb3 : (3 : ℤ) ∣ γ 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 0 1) 3).mp hb0
  rcases hb3 with ⟨b', hb'⟩
  have hdet : γ 0 0 * γ 1 1 - b' * (3 * γ 1 0) = 1 := by
    have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using γ.property
    rw [hb'] at hd
    linear_combination hd
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0, b'; 3 * γ 1 0, γ 1 1], by
    rw [Matrix.det_fin_two]; simpa using hdet⟩
  refine ⟨γ', ?_⟩
  apply UpperHalfPlane.ext
  change ((γ • τ : ℍ) : ℂ) / 3 = ((γ' • div3 τ : ℍ) : ℂ)
  rw [sl_smul_coe, sl_smul_coe]
  have hden1 : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
    simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero γ τ
  have hden2 : (γ' 1 0 : ℂ) * ((div3 τ : ℍ) : ℂ) + (γ' 1 1 : ℂ) ≠ 0 := by
    simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero γ' (div3 τ)
  simp only [γ', div3, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Int.cast_mul, Int.cast_ofNat] at hden2 ⊢
  have hb'c : (γ 0 1 : ℂ) = 3 * (b' : ℂ) := by exact_mod_cast hb'
  rw [hb'c]
  field_simp [hden1, hden2]

private noncomputable def fSIF : SlashInvariantForm (level 3) 0 where
  toFun := fFun
  slash_action_eq' A hA := by
    rcases hA with ⟨γ, hγ, rfl⟩
    ext τ
    change (fFun ∣[(0 : ℤ)] γ) τ = fFun τ
    rw [SL_slash_apply]
    simp only [neg_zero, zpow_zero, mul_one, fFun]
    obtain ⟨γ', hγ'⟩ := div3_smul_gamma3 γ hγ τ
    rw [hγ', jFun_invariant]

private lemma fSIF_mdiff : MDiff (fSIF : ℍ → ℂ) := by
  have hE4 : DifferentiableOn ℂ ((E4 : ℍ → ℂ) ∘ ofComplex) upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp E4.holo'
  have hΔ : DifferentiableOn ℂ ((Δ : ℍ → ℂ) ∘ ofComplex) upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp Δ.holo'
  have hj : DifferentiableOn ℂ (jFun ∘ ofComplex) upperHalfPlaneSet := by
    refine (hE4.pow 3).div hΔ ?_
    intro z hz
    simp only [ofComplex_apply_of_im_pos hz]
    exact ModularForm.discriminant_ne_zero ⟨z, hz⟩
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hdiv : DifferentiableOn ℂ (fun z : ℂ => z / 3) upperHalfPlaneSet := by fun_prop
  have hmaps : Set.MapsTo (fun z : ℂ => z / 3) upperHalfPlaneSet upperHalfPlaneSet := by
    intro z hz
    change 0 < (z / 3).im
    simpa [Complex.div_ofNat_im] using div_pos hz (by norm_num : (0 : ℝ) < 3)
  refine (hj.comp hdiv hmaps).congr ?_
  intro z hz
  have hz3 : 0 < (z / 3).im := hmaps hz
  simp only [Function.comp_apply, fSIF, SlashInvariantForm.coe_mk, fFun, div3,
    ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz3]

-- Integer Taylor coefficients of G₁(q) = ∏' n, (1 - q^(n+1))
private noncomputable def G1 (q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - q ^ (n + 1))

private noncomputable def P_poly_set (s : Finset ℕ) : Polynomial ℤ :=
  ∏ i ∈ s, (1 - Polynomial.X ^ (i + 1))

private lemma P_poly_set_coeff_stable (n : ℕ) (s : Finset ℕ) (hs : Finset.range n ⊆ s) :
    (P_poly_set s).coeff n = (P_poly_set (Finset.range n)).coeff n := by
  have hsplit : s = Finset.range n ∪ (s \ Finset.range n) := (Finset.union_sdiff_of_subset hs).symm
  have hdisj : Disjoint (Finset.range n) (s \ Finset.range n) := Finset.disjoint_sdiff
  rw [hsplit, P_poly_set, Finset.prod_union hdisj, ← P_poly_set]
  set t := s \ Finset.range n
  have ht : ∀ i ∈ t, n ≤ i := by
    intro i hi
    have hnot : i ∉ Finset.range n := (Finset.mem_sdiff.mp hi).2
    rw [Finset.mem_range] at hnot
    omega
  clear hsplit hdisj hs
  revert ht
  induction t using Finset.induction_on with
  | empty => intro _; simp
  | @insert a t' ha ih =>
    intro ht
    rw [Finset.prod_insert ha, mul_left_comm, mul_comm (1 - Polynomial.X ^ (a + 1)),
      mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']
    have han : n ≤ a := ht a (Finset.mem_insert_self a t')
    have hlt : ¬ (a + 1 ≤ n) := by omega
    simp only [hlt, ↓reduceIte, sub_zero]
    exact ih fun i hi => ht i (Finset.mem_insert_of_mem hi)

private lemma poly_eval_iteratedDeriv (p : Polynomial ℤ) (n : ℕ) :
    ((n.factorial : ℂ)⁻¹) * iteratedDeriv n (fun q : ℂ => (p.map (Int.castRingHom ℂ)).eval q) 0 =
      (p.coeff n : ℂ) := by
  let pc : Polynomial ℂ := p.map (Int.castRingHom ℂ)
  have heq : ∀ k : ℕ, iteratedDeriv k (fun q : ℂ => pc.eval q) =
      fun q : ℂ => (Polynomial.derivative^[k] pc).eval q := by
    intro k
    induction k with
    | zero => rfl
    | succ j ihj =>
      ext x
      rw [iteratedDeriv_succ, ihj, Function.iterate_succ_apply', Polynomial.deriv]
  have hval : (Polynomial.derivative^[n] pc).eval 0 = (n.factorial : ℂ) * pc.coeff n := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
    simp [Nat.descFactorial_self]
  rw [heq n]
  dsimp only
  rw [hval, Polynomial.coeff_map, eq_intCast]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac]

private lemma tendstoLocallyUniformlyOn_iteratedDeriv {ι : Type*} {φ : Filter ι}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (htend : TendstoLocallyUniformlyOn F f φ U)
    (hdiff : ∀ᶠ i in φ, DifferentiableOn ℂ (F i) U)
    (hU : IsOpen U) :
    ∀ n : ℕ, TendstoLocallyUniformlyOn (fun i => iteratedDeriv n (F i)) (iteratedDeriv n f) φ U ∧
      ∀ᶠ i in φ, DifferentiableOn ℂ (iteratedDeriv n (F i)) U := by
  intro n
  induction n with
  | zero => exact ⟨by simpa [iteratedDeriv_zero] using htend, by simpa [iteratedDeriv_zero] using hdiff⟩
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · have h := ih.1.deriv ih.2 hU
      simpa only [iteratedDeriv_succ, Function.comp_def] using h
    · refine ih.2.mono fun i hi => ?_
      simpa only [iteratedDeriv_succ] using hi.deriv hU

private lemma G1_taylor_int (n : ℕ) :
    ∃ m : ℤ, ((n.factorial : ℂ)⁻¹) * iteratedDeriv n G1 0 = (m : ℂ) := by
  have hprod : TendstoLocallyUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ) => ∏ i ∈ s, (1 - q ^ (i + 1))) G1 atTop (Metric.ball (0 : ℂ) 1) :=
    ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
  have hdiff : ∀ᶠ s : Finset ℕ in atTop,
      DifferentiableOn ℂ (fun q : ℂ => ∏ i ∈ s, (1 - q ^ (i + 1))) (Metric.ball (0 : ℂ) 1) :=
    Eventually.of_forall fun s => by
      simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun i _ => by fun_prop)
  have hderiv := (tendstoLocallyUniformlyOn_iteratedDeriv hprod hdiff Metric.isOpen_ball n).1
  have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hpt : Tendsto
      (fun s : Finset ℕ => ((n.factorial : ℂ)⁻¹) *
        iteratedDeriv n (fun q : ℂ => ∏ i ∈ s, (1 - q ^ (i + 1))) 0)
      atTop (𝓝 (((n.factorial : ℂ)⁻¹) * iteratedDeriv n G1 0)) :=
    (hderiv.tendsto_at h0mem).const_mul ((n.factorial : ℂ)⁻¹)
  refine ⟨(P_poly_set (Finset.range n)).coeff n, ?_⟩
  have hev : ∀ᶠ s : Finset ℕ in atTop,
      ((n.factorial : ℂ)⁻¹) *
        iteratedDeriv n (fun q : ℂ => ∏ i ∈ s, (1 - q ^ (i + 1))) 0 =
      ((P_poly_set (Finset.range n)).coeff n : ℂ) := by
    filter_upwards [eventually_ge_atTop (Finset.range n)] with s hs
    have hfun : (fun q : ℂ => ∏ i ∈ s, (1 - q ^ (i + 1))) =
        (fun q : ℂ => ((P_poly_set s).map (Int.castRingHom ℂ)).eval q) := by
      ext q
      simp [P_poly_set, Polynomial.map_prod, Polynomial.eval_prod]
    rw [hfun, poly_eval_iteratedDeriv, P_poly_set_coeff_stable n s hs]
  exact tendsto_nhds_unique hpt (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

private lemma G1_zero : G1 0 = 1 := by
  simp [G1]

private noncomputable def G (q : ℂ) : ℂ := (G1 q) ^ 24
private noncomputable def F (q : ℂ) : ℂ := (UpperHalfPlane.cuspFunction 1 E4 q) ^ 3
private noncomputable def H (q : ℂ) : ℂ := F q / G q

private lemma G_ne_zero {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) : G q ≠ 0 := by
  by_cases hq0 : q = 0
  · simp [hq0, G, G1_zero]
  · have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos
      (by simpa [Metric.mem_ball, dist_zero_right] using hq) hq0
    let z : ℍ := ⟨Function.Periodic.invQParam 1 q, him⟩
    have hqz : Function.Periodic.qParam (1 : ℝ) (z : ℂ) = q :=
      Function.Periodic.qParam_right_inv one_ne_zero hq0
    have hΔ : Δ z ≠ 0 := ModularForm.discriminant_ne_zero z
    have hΔeq : Δ z = q * G q := by
      have := ModularForm.discriminant_eq_q_prod z
      change ModularForm.discriminant z = q * G q
      rw [this, hqz, G, G1]
      congr 1
      rw [← Multipliable.tprod_pow (ModularForm.multipliable_one_sub_pow
        (by simpa [Metric.mem_ball, dist_zero_right] using hq))]
      simp [ModularForm.eta_q, hqz]
    intro hG0
    rw [hG0, mul_zero] at hΔeq
    exact hΔ hΔeq

private lemma E4_qExpansion_int (m : ℕ) :
    ∃ k : ℤ, (UpperHalfPlane.qExpansion 1 E4).coeff m = (k : ℂ) := by
  have hc := EisensteinSeries.E_qExpansion_coeff (k := 4) (by decide : 3 ≤ 4) (by decide : Even 4) m
  have hE4eq : (E4 : ℍ → ℂ) = (ModularForm.E (by decide : 3 ≤ 4) : ℍ → ℂ) := rfl
  rw [hE4eq, hc]
  split_ifs with hm
  · exact ⟨1, by simp⟩
  · have hb4 : bernoulli 4 = (-1 / 30 : ℚ) := by
      norm_num [bernoulli_eq_bernoulli'_of_ne_one, bernoulli']
    refine ⟨240 * (ArithmeticFunction.sigma 3 m : ℤ), ?_⟩
    rw [hb4]
    push_cast
    ring

private lemma mul_taylor_coeff {u v : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (Metric.ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (Metric.ball (0 : ℂ) 1)) (n : ℕ) :
    ((n.factorial : ℂ)⁻¹) * iteratedDeriv n (fun q => u q * v q) 0 =
      ∑ k ∈ Finset.range (n + 1),
        (((k.factorial : ℂ)⁻¹) * iteratedDeriv k u 0) *
        ((((n - k).factorial : ℂ)⁻¹) * iteratedDeriv (n - k) v 0) := by
  have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hcu : ContDiffAt ℂ n u 0 :=
    (hu.analyticAt (Metric.isOpen_ball.mem_nhds h0mem)).contDiffAt.of_le le_top
  have hcv : ContDiffAt ℂ n v 0 :=
    (hv.analyticAt (Metric.isOpen_ball.mem_nhds h0mem)).contDiffAt.of_le le_top
  rw [iteratedDeriv_fun_mul hcu hcv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : ((n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ)) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfnk : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hfn, hfk, hfnk]
  linear_combination (iteratedDeriv k u 0 * iteratedDeriv (n - k) v 0) * hch

private lemma pow_taylor_int {u : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (Metric.ball (0 : ℂ) 1))
    (hint : ∀ n, ∃ m : ℤ, ((n.factorial : ℂ)⁻¹) * iteratedDeriv n u 0 = (m : ℂ)) :
    ∀ d n : ℕ, ∃ m : ℤ, ((n.factorial : ℂ)⁻¹) * iteratedDeriv n (fun q => u q ^ d) 0 = (m : ℂ) := by
  intro d
  induction d with
  | zero =>
    intro n
    cases n with
    | zero => exact ⟨1, by simp⟩
    | succ k =>
      refine ⟨0, ?_⟩
      simp only [pow_zero, Int.cast_zero, iteratedDeriv_succ', deriv_const']
      simp
  | succ d ih =>
    intro n
    have hpow : (fun q => u q ^ (d + 1)) = fun q => u q ^ d * u q := by ext q; ring
    have hud : DifferentiableOn ℂ (fun q => u q ^ d) (Metric.ball (0 : ℂ) 1) := hu.fun_pow d
    rw [hpow, mul_taylor_coeff hud hu n]
    choose m1 hm1 using ih
    choose m2 hm2 using hint
    refine ⟨∑ k ∈ Finset.range (n + 1), m1 k * m2 (n - k), ?_⟩
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hm1 k, hm2 (n - k)]

private lemma F_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) := by
  have hE4_diff : DifferentiableOn ℂ (UpperHalfPlane.cuspFunction 1 E4) (Metric.ball (0 : ℂ) 1) := by
    intro q hq
    exact (ModularFormClass.differentiableAt_cuspFunction (f := E4) one_pos
      one_mem_strictPeriods_SL (by simpa [Metric.mem_ball, dist_zero_right] using hq)).differentiableWithinAt
  exact hE4_diff.fun_pow 3

private lemma G_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) :=
  ModularForm.differentiableOn_tprod_one_sub_pow.fun_pow 24

private lemma H_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1) :=
  F_diff.div G_diff fun _ hq => G_ne_zero hq

private noncomputable def cSeq (n : ℕ) : ℂ :=
  ((n.factorial : ℂ)⁻¹) * iteratedDeriv n H 0

private lemma cSeq_zero : cSeq 0 = 1 := by
  have hE4_0 : UpperHalfPlane.cuspFunction 1 E4 0 = 1 := by
    have h0 := EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by decide : 3 ≤ 4) (by decide : Even 4)
    have hE4eq : (E4 : ℍ → ℂ) = (ModularForm.E (by decide : 3 ≤ 4) : ℍ → ℂ) := rfl
    rw [← hE4eq] at h0
    simpa [UpperHalfPlane.qExpansion_coeff] using h0
  simp [cSeq, H, F, G, G1_zero, hE4_0]

private lemma cSeq_int (n : ℕ) : ∃ m : ℤ, cSeq n = (m : ℂ) := by
  have hF_int : ∀ k, ∃ m : ℤ, ((k.factorial : ℂ)⁻¹) * iteratedDeriv k F 0 = (m : ℂ) := by
    have hE4_diff : DifferentiableOn ℂ (UpperHalfPlane.cuspFunction 1 E4) (Metric.ball (0 : ℂ) 1) := by
      intro q hq
      exact (ModularFormClass.differentiableAt_cuspFunction (f := E4) one_pos
        one_mem_strictPeriods_SL (by simpa [Metric.mem_ball, dist_zero_right] using hq)).differentiableWithinAt
    exact pow_taylor_int hE4_diff (fun k => by
      simpa [UpperHalfPlane.qExpansion_coeff] using E4_qExpansion_int k) 3
  have hG_int : ∀ k, ∃ m : ℤ, ((k.factorial : ℂ)⁻¹) * iteratedDeriv k G 0 = (m : ℂ) :=
    pow_taylor_int ModularForm.differentiableOn_tprod_one_sub_pow G1_taylor_int 24
  have hF_eq : F =ᶠ[𝓝 (0 : ℂ)] fun q => G q * H q := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
    simp [H, mul_div_cancel₀ _ (G_ne_zero hq)]
  have hmul : ∀ k, ((k.factorial : ℂ)⁻¹) * iteratedDeriv k F 0 =
      ∑ i ∈ Finset.range (k + 1),
        (((i.factorial : ℂ)⁻¹) * iteratedDeriv i G 0) * cSeq (k - i) := by
    intro k
    rw [hF_eq.iteratedDeriv_eq k]
    exact mul_taylor_coeff G_diff H_diff k
  induction n using Nat.strong_induction_on with
  | h k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · exact ⟨1, by simpa using cSeq_zero⟩
    · have hk := hmul k
      rw [Finset.sum_range_succ'] at hk
      simp only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, inv_one, iteratedDeriv_zero,
        one_mul, G, G1_zero, one_pow] at hk
      obtain ⟨mF, hmF⟩ := hF_int k
      have hsum_int : ∃ mS : ℤ,
          ∑ i ∈ Finset.range k,
            ((((i + 1).factorial : ℂ)⁻¹) * iteratedDeriv (i + 1) G 0) * cSeq (k - (i + 1)) =
          (mS : ℂ) := by
        have hterm : ∀ i ∈ Finset.range k,
            ∃ mt : ℤ, ((((i + 1).factorial : ℂ)⁻¹) * iteratedDeriv (i + 1) G 0) * cSeq (k - (i + 1)) =
              (mt : ℂ) := by
          intro i hi
          have hik : k - (i + 1) < k := by
            have := Finset.mem_range.mp hi
            omega
          obtain ⟨m1, hm1⟩ := hG_int (i + 1)
          obtain ⟨m2, hm2⟩ := ih (k - (i + 1)) hik
          exact ⟨m1 * m2, by rw [hm1, hm2]; push_cast; ring⟩
        choose mt hmt using hterm
        refine ⟨∑ i ∈ Finset.range k, if h : i ∈ Finset.range k then mt i h else 0, ?_⟩
        push_cast
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [hi, hmt i hi]
      obtain ⟨mS, hmS⟩ := hsum_int
      refine ⟨mF - mS, ?_⟩
      push_cast
      rw [← hmF, ← hmS]
      linear_combination -hk

private lemma jFun_hasSum (z : ℍ) :
    HasSum (fun n : ℕ => cSeq n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) - 1) : ℂ) * (z : ℂ)))
      (jFun z) := by
  let q := Function.Periodic.qParam (1 : ℝ) (z : ℂ)
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq1 : ‖q‖ < 1 := by
    simpa [q, Function.Periodic.qParam] using UpperHalfPlane.norm_exp_two_pi_I_lt_one z
  have hqmem : q ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hq1
  have hH' : HasSum (fun n : ℕ => cSeq n * q ^ n) (H q) := by
    refine (Complex.hasSum_taylorSeries_on_ball H_diff hqmem).congr_fun fun n => ?_
    simp only [sub_zero, smul_eq_mul, cSeq]
    ring
  have hj_eq : jFun z = q⁻¹ * H q := by
    have hE4_eq : UpperHalfPlane.cuspFunction 1 E4 q = E4 z :=
      SlashInvariantFormClass.eq_cuspFunction E4 z one_mem_strictPeriods_SL one_ne_zero
    have hΔ_eq : Δ z = q * G q := by
      have := ModularForm.discriminant_eq_q_prod z
      change ModularForm.discriminant z = q * G q
      rw [this, G, G1]
      congr 1
      rw [← Multipliable.tprod_pow (ModularForm.multipliable_one_sub_pow hq1)]
    simp only [jFun, H, F, hE4_eq, hΔ_eq]
    field_simp [hq0, G_ne_zero hqmem]
  rw [hj_eq]
  refine (hH'.mul_left q⁻¹).congr_fun fun n => ?_
  have hq_exp : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ)) := by
    simp [q, Function.Periodic.qParam]
  rw [hq_exp, ← Complex.exp_neg, ← Complex.exp_nat_mul]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 1
  congr 1
  push_cast
  ring

private noncomputable def aSeq (k : ℤ) : ℂ :=
  if -1 ≤ k then cSeq (k + 1).toNat else 0

private lemma fSIF_hasExpansion : HasExpansion 3 (fSIF : ℍ → ℂ) aSeq := by
  refine ⟨1, 0, ?_, ?_⟩
  · intro j hj
    have : ¬ (-1 ≤ j) := by omega
    simp [aSeq, this]
  · intro τ _
    have h := jFun_hasSum (div3 τ)
    refine h.congr_fun fun n => ?_
    dsimp only
    have hn : -1 ≤ (n : ℤ) - (1 : ℕ) := by omega
    have hto : ((n : ℤ) - (1 : ℕ) + 1).toNat = n := by omega
    congr 1
    · rw [aSeq, if_pos hn, hto]
    · congr 1
      change 2 * (Real.pi : ℂ) * Complex.I * ((((n : ℤ) - (1 : ℕ)) : ℤ) : ℂ) * (τ : ℂ) / (3 : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) - 1) : ℂ) * ((τ : ℂ) / 3)
      push_cast
      ring

private lemma fSIF_weaklyHolomorphic : WeaklyHolomorphic 3 fSIF := by
  refine ⟨fSIF_mdiff, ?_⟩
  intro γ
  by_cases h3a : (3 : ℤ) ∣ γ 0 0
  · rcases h3a with ⟨a', ha'⟩
    have hdet : a' * (3 * γ 1 1) - γ 0 1 * γ 1 0 = 1 := by
      have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        simpa only [Matrix.det_fin_two] using γ.property
      rw [ha'] at hd
      linear_combination hd
    let δ : SL(2, ℤ) := ⟨!![a', γ 0 1; γ 1 0, 3 * γ 1 1], by
      rw [Matrix.det_fin_two]; simpa using hdet⟩
    have hdiv : ∀ τ : ℍ, div3 (γ • τ) = δ • mul3 τ := by
      intro τ
      apply UpperHalfPlane.ext
      change ((γ • τ : ℍ) : ℂ) / 3 = ((δ • mul3 τ : ℍ) : ℂ)
      rw [sl_smul_coe, sl_smul_coe]
      have hden1 : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
        simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero γ τ
      have hden2 : (δ 1 0 : ℂ) * ((mul3 τ : ℍ) : ℂ) + (δ 1 1 : ℂ) ≠ 0 := by
        simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero δ (mul3 τ)
      simp only [δ, mul3, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_mul, Int.cast_ofNat] at hden2 ⊢
      have ha'c : (γ 0 0 : ℂ) = 3 * (a' : ℂ) := by exact_mod_cast ha'
      rw [ha'c]
      field_simp [hden1, hden2]
    let b : ℤ → ℂ := fun k =>
      if (9 : ℤ) ∣ k ∧ -9 ≤ k then cSeq (k / 9 + 1).toNat else 0
    refine ⟨b, 9, 0, ?_, ?_⟩
    · intro j hj
      have : ¬ (-9 ≤ j) := by omega
      simp [b, this]
    · intro τ _
      have hval : ((fSIF : ℍ → ℂ) ∣[(0 : ℤ)] γ) τ = jFun (mul3 τ) := by
        rw [SL_slash_apply]
        simp only [neg_zero, zpow_zero, mul_one, fSIF, SlashInvariantForm.coe_mk, fFun, hdiv τ,
          jFun_invariant]
      rw [hval]
      have hj := jFun_hasSum (mul3 τ)
      have hinj : Function.Injective (fun m : ℕ => 9 * m) := fun x y h => by dsimp at h; omega
      have hsub : HasSum (fun n : ℕ =>
          let j := (n : ℤ) - (9 : ℕ)
          b j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (τ : ℂ) / (3 : ℂ)))
          (jFun (mul3 τ)) := by
        rw [← Function.Injective.hasSum_iff hinj]
        · refine hj.congr_fun fun m => ?_
          dsimp only [Function.comp_apply, b]
          have hdvd : (9 : ℤ) ∣ ((9 * m : ℕ) : ℤ) - (9 : ℕ) := ⟨(m : ℤ) - 1, by push_cast; ring⟩
          have hge : (-9 : ℤ) ≤ ((9 * m : ℕ) : ℤ) - (9 : ℕ) := by omega
          have hdiv9 : (((9 * m : ℕ) : ℤ) - (9 : ℕ)) / 9 + 1 = (m : ℤ) := by
            have h9 : ((9 * m : ℕ) : ℤ) - (9 : ℕ) = 9 * ((m : ℤ) - 1) := by push_cast; ring
            rw [h9, Int.mul_ediv_cancel_left _ (by norm_num)]
            ring
          congr 1
          · rw [if_pos ⟨hdvd, hge⟩, hdiv9, Int.toNat_natCast]
          · congr 1
            change 2 * (Real.pi : ℂ) * Complex.I * ((((9 * m : ℕ) : ℤ) - (9 : ℕ) : ℤ) : ℂ) * (τ : ℂ) / (3 : ℂ) =
              2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) - 1) : ℂ) * (3 * (τ : ℂ))
            push_cast
            ring
        · intro n hn
          dsimp only [b]
          have hndvd : ¬ ((9 : ℤ) ∣ (n : ℤ) - (9 : ℕ)) := by
            rintro ⟨r, hr⟩
            have hr0 : 0 ≤ r + 1 := by omega
            apply hn
            refine ⟨(r + 1).toNat, ?_⟩
            dsimp only
            have hto : (((r + 1).toNat : ℕ) : ℤ) = r + 1 := Int.toNat_of_nonneg hr0
            omega
          rw [if_neg (fun h => hndvd h.1), zero_mul]
      exact hsub
  · let v : ℤ := γ 0 0 * γ 0 1
    have h3b : (3 : ℤ) ∣ γ 0 1 - γ 0 0 * v := by
      have ha1 : γ 0 0 % 3 = 1 ∨ γ 0 0 % 3 = 2 := by
        have h0 : γ 0 0 % 3 ≠ 0 := fun h => h3a (Int.dvd_of_emod_eq_zero h)
        omega
      let q0 : ℤ := γ 0 0 / 3
      have hdiv_eq : γ 0 0 = 3 * q0 + γ 0 0 % 3 := (Int.mul_ediv_add_emod (γ 0 0) 3).symm
      rcases ha1 with h1 | h2
      · refine ⟨γ 0 1 * (-(3 * q0 * q0 + 2 * q0)), ?_⟩
        dsimp [v]
        rw [hdiv_eq, h1]
        ring
      · refine ⟨γ 0 1 * (-(3 * q0 * q0 + 4 * q0 + 1)), ?_⟩
        dsimp [v]
        rw [hdiv_eq, h2]
        ring
    rcases h3b with ⟨b', hb'⟩
    have hdet : γ 0 0 * (γ 1 1 - γ 1 0 * v) - b' * (3 * γ 1 0) = 1 := by
      have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        simpa only [Matrix.det_fin_two] using γ.property
      linear_combination hd + γ 1 0 * hb'
    let δ : SL(2, ℤ) := ⟨!![γ 0 0, b'; 3 * γ 1 0, γ 1 1 - γ 1 0 * v], by
      rw [Matrix.det_fin_two]; simpa using hdet⟩
    have hdiv : ∀ τ : ℍ, div3 (γ • τ) = δ • shiftDiv3 v τ := by
      intro τ
      apply UpperHalfPlane.ext
      change ((γ • τ : ℍ) : ℂ) / 3 = ((δ • shiftDiv3 v τ : ℍ) : ℂ)
      rw [sl_smul_coe, sl_smul_coe]
      have hden1 : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
        simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero γ τ
      simp only [δ, shiftDiv3, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
      have hden_eq : 3 * (γ 1 0 : ℂ) * (((τ : ℂ) + (v : ℂ)) / 3) +
          ((γ 1 1 : ℂ) - (γ 1 0 : ℂ) * (v : ℂ)) = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by ring
      rw [hden_eq, div_div, div_eq_div_iff (mul_ne_zero hden1 (by norm_num)) hden1]
      have hb'c : 3 * (b' : ℂ) = (γ 0 1 : ℂ) - (γ 0 0 : ℂ) * (v : ℂ) := by
        exact_mod_cast hb'.symm
      linear_combination -((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * hb'c
    let b : ℤ → ℂ := fun k =>
      if -1 ≤ k then
        cSeq (k + 1).toNat *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (v : ℂ) / (3 : ℂ))
      else 0
    refine ⟨b, 1, 0, ?_, ?_⟩
    · intro j hj
      have : ¬ (-1 ≤ j) := by omega
      simp [b, this]
    · intro τ _
      have hval : ((fSIF : ℍ → ℂ) ∣[(0 : ℤ)] γ) τ = jFun (shiftDiv3 v τ) := by
        rw [SL_slash_apply]
        simp only [neg_zero, zpow_zero, mul_one, fSIF, SlashInvariantForm.coe_mk, fFun, hdiv τ,
          jFun_invariant]
      rw [hval]
      refine (jFun_hasSum (shiftDiv3 v τ)).congr_fun fun n => ?_
      dsimp only [b]
      have hn : -1 ≤ (n : ℤ) - (1 : ℕ) := by omega
      have hto : ((n : ℤ) - (1 : ℕ) + 1).toNat = n := by omega
      rw [if_pos hn, hto, mul_assoc, ← Complex.exp_add]
      congr 1
      congr 1
      change 2 * (Real.pi : ℂ) * Complex.I * ((((n : ℤ) - (1 : ℕ)) : ℤ) : ℂ) * (v : ℂ) / (3 : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((((n : ℤ) - (1 : ℕ)) : ℤ) : ℂ) * (τ : ℂ) / (3 : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) - 1) : ℂ) * (((τ : ℂ) + (v : ℂ)) / 3)
      push_cast
      ring

end OMA.Mo241672R1H3Proof

theorem mo241672_sol_h3 : OMA.R_mo_241672_R1.H3 := by
  refine ⟨OMA.Mo241672R1H3Proof.fSIF, OMA.Mo241672R1H3Proof.aSeq,
    OMA.Mo241672R1H3Proof.fSIF_weaklyHolomorphic,
    OMA.Mo241672R1H3Proof.fSIF_hasExpansion, ?_, ?_⟩
  · intro j
    by_cases hj : -1 ≤ j
    · simpa [OMA.Mo241672R1H3Proof.aSeq, hj] using
        OMA.Mo241672R1H3Proof.cSeq_int (j + 1).toNat
    · exact ⟨0, by simp [OMA.Mo241672R1H3Proof.aSeq, hj]⟩
  · simp [OMA.Mo241672R1H3Proof.aSeq, OMA.Mo241672R1H3Proof.cSeq_zero]
end OMAWrapH3

theorem OMA.solution : type_of% @OMA.S_mo_241672.main :=
  OMA.R_mo_241672_R1.main OMA.R_mo_241672_R1.translation_case mo241672_sol_h2 mo241672_sol_h3
