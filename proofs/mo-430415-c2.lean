import OMAStatements.S_mo_430415_c2
import Mathlib

namespace MO430415K
open OMA.S_mo_430415_c2
open scoped ContDiff Nat Topology

/-- `t ↦ ∑ t_j f_j` as a linear map. -/
noncomputable def lam {m : ℕ} (f : Fin m → Test) : (Fin m → ℝ) →ₗ[ℝ] Test where
  toFun t := ∑ j, t j • f j
  map_add' s t := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c t := by simp [mul_smul, Finset.smul_sum]

lemma bound (T : ∀ n : ℕ, MultilinearMap ℝ (fun _ : Fin n => Test) ℂ) {m : ℕ} (f : Fin m → Test)
    (C R : ℝ) (h : ∀ (n : ℕ) (e : Fin n → Fin m), ‖T n (f ∘ e)‖ ≤ C * R ^ n * n !) (n : ℕ)
    (v : Fin n → Fin m → ℝ) :
    ‖(((n ! : ℂ))⁻¹ • (T n).compLinearMap (fun _ => lam f)) v‖
      ≤ |C| * (m * |R|) ^ n * ∏ i, ‖v i‖ := by
  have hf : (0:ℝ) < n ! := by positivity
  have e1 : T n (fun i => lam f (v i)) = ∑ e : Fin n → Fin m, (∏ i, v i (e i)) • T n (f ∘ e) := by
    show T n (fun i => ∑ j, v i j • f j) = _
    rw [MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun e _ => MultilinearMap.map_smul_univ _ _ _
  have e2 : ‖T n (fun i => lam f (v i))‖ ≤ (m:ℝ) ^ n * ((∏ i, ‖v i‖) * (|C| * |R| ^ n * n !)) := by
    rw [e1]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ e ∈ (Finset.univ : Finset (Fin n → Fin m)), ‖(∏ i, v i (e i)) • T n (f ∘ e)‖
        ≤ (∏ i, ‖v i‖) * (|C| * |R| ^ n * n !) := by
      intro e _
      rw [norm_smul, norm_prod]
      refine mul_le_mul (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun i _ => norm_le_pi_norm (v i) (e i))) ((h n e).trans ?_) (norm_nonneg _)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ hf.le
      calc C * R ^ n ≤ |C * R ^ n| := le_abs_self _
        _ = _ := by rw [abs_mul, abs_pow]
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
    simp [Fintype.card_pi]
  show ‖((n ! : ℂ))⁻¹ • T n (fun i => lam f (v i))‖ ≤ _
  rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hf]
  refine e2.trans (le_of_eq ?_)
  rw [mul_pow]; ring

/-- The Taylor series of the functional along a finite family. -/
noncomputable def ser (T : ∀ n : ℕ, MultilinearMap ℝ (fun _ : Fin n => Test) ℂ) {m : ℕ}
    (f : Fin m → Test) (C R : ℝ)
    (h : ∀ (n : ℕ) (e : Fin n → Fin m), ‖T n (f ∘ e)‖ ≤ C * R ^ n * n !) :
    FormalMultilinearSeries ℝ (Fin m → ℝ) ℂ :=
  fun n => MultilinearMap.mkContinuous (((n ! : ℂ))⁻¹ • (T n).compLinearMap (fun _ => lam f))
    (|C| * (m * |R|) ^ n) (bound T f C R h n)

lemma ser_radius (T : ∀ n : ℕ, MultilinearMap ℝ (fun _ : Fin n => Test) ℂ) {m : ℕ}
    (f : Fin m → Test) (C R : ℝ)
    (h : ∀ (n : ℕ) (e : Fin n → Fin m), ‖T n (f ∘ e)‖ ≤ C * R ^ n * n !) :
    0 < (ser T f C R h).radius := by
  have hp : (0:ℝ) < m * |R| + 1 := by positivity
  let r : NNReal := ⟨(m * |R| + 1)⁻¹, by positivity⟩
  have hr : 0 < r := by
    rw [← NNReal.coe_pos]; exact inv_pos.2 hp
  refine lt_of_lt_of_le (by exact_mod_cast hr) ((ser T f C R h).le_radius_of_bound |C| (r := r) ?_)
  intro n
  have h1 : ‖ser T f C R h n‖ ≤ |C| * (m * |R|) ^ n :=
    MultilinearMap.mkContinuous_norm_le _ (by positivity) _
  have h2 : ((m * |R|) * (m * |R| + 1)⁻¹) ^ n ≤ 1 := by
    refine pow_le_one₀ (by positivity) ?_
    rw [← div_eq_mul_inv, div_le_one hp]; linarith
  calc ‖ser T f C R h n‖ * (r:ℝ) ^ n ≤ |C| * (m * |R|) ^ n * ((m * |R| + 1)⁻¹) ^ n :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = |C| * ((m * |R|) * (m * |R| + 1)⁻¹) ^ n := by rw [mul_pow]; ring
    _ ≤ |C| := mul_le_of_le_one_right (abs_nonneg _) h2

lemma exist (T : ∀ n : ℕ, MultilinearMap ℝ (fun _ : Fin n => Test) ℂ) (h0 : ∀ g, T 0 g = 1)
    (hs : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (g : Fin n → Test), T n (g ∘ σ) = T n g)
    (hb : ∀ (m : ℕ) (f : Fin m → Test), ∃ C R : ℝ, ∀ (n : ℕ) (e : Fin n → Fin m),
        ‖T n (f ∘ e)‖ ≤ C * R ^ n * n !) :
    Generates (fun F => ∑' n : ℕ, ((n ! : ℂ))⁻¹ * T n (fun _ => F)) T := by
  have z : (∑' n : ℕ, ((n ! : ℂ))⁻¹ * T n (fun _ => (0 : Test))) = 1 := by
    rw [tsum_eq_single 0]
    · simp [h0]
    · intro n hn
      rw [(T n).map_coord_zero (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n) rfl, mul_zero]
  refine ⟨by simp only [z]; exact one_ne_zero, fun m f => ?_⟩
  obtain ⟨C, R, h⟩ := hb m f
  have e : cylinder (fun F => ∑' n : ℕ, ((n ! : ℂ))⁻¹ * T n (fun _ => F)) f
      = (ser T f C R h).sum := by
    funext t
    simp only [cylinder, z, div_one]
    rfl
  have H := (ser T f C R h).hasFPowerSeriesOnBall (ser_radius T f C R h)
  rw [e]
  refine ⟨H.analyticAt.contDiffAt, fun n v => ?_⟩
  rw [H.iteratedFDeriv_eq_sum_of_completeSpace]
  have : ∀ σ : Equiv.Perm (Fin n), (ser T f C R h) n (fun i => v (σ i))
      = ((n ! : ℂ))⁻¹ * T n (fun i => ∑ j, v i j • f j) := by
    intro σ
    rw [← hs n σ]; rfl
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_mul]

lemma necessary (T : ∀ n : ℕ, MultilinearMap ℝ (fun _ : Fin n => Test) ℂ) (Z : Test → ℂ)
    (hZ : Generates Z T) : (∀ g, T 0 g = 1) ∧ ∀ g h : Test, T 2 ![g, h] = T 2 ![h, g] := by
  constructor
  · intro g
    have h := (hZ.2 0 ![]).2 0 (fun i => i.elim0)
    rw [iteratedFDeriv_zero_apply] at h
    have e : (fun i : Fin 0 => ∑ j, (i.elim0 : Fin 0 → ℝ) j • (![] : Fin 0 → Test) j) = g :=
      funext fun i => i.elim0
    have h' : T 0 g = T 0 (fun i : Fin 0 => ∑ j, (i.elim0 : Fin 0 → ℝ) j • (![] : Fin 0 → Test) j) := by
      rw [e]
    rw [h']
    refine Eq.trans h.symm ?_
    simp [cylinder, hZ.1]
  · intro g h
    obtain ⟨hc, hd⟩ := hZ.2 2 ![g, h]
    have hsym := (hc.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eq (Pi.single 0 1) (Pi.single 1 1)
    have a := hd 2 ![Pi.single 0 1, Pi.single 1 1]
    have b := hd 2 ![Pi.single 1 1, Pi.single 0 1]
    rw [iteratedFDeriv_two_apply] at a b
    have ea : (fun i => ∑ j, (![Pi.single 0 1, Pi.single 1 1] : Fin 2 → Fin 2 → ℝ) i j •
        (![g, h] : Fin 2 → Test) j) = ![g, h] := by
      funext i; fin_cases i <;> simp
    have eb : (fun i => ∑ j, (![Pi.single 1 1, Pi.single 0 1] : Fin 2 → Fin 2 → ℝ) i j •
        (![g, h] : Fin 2 → Test) j) = ![h, g] := by
      funext i; fin_cases i <;> simp
    rw [ea] at a; rw [eb] at b
    rw [← a, ← b]
    simpa using hsym

lemma unique_iff (T : ∀ n : ℕ, MultilinearMap ℝ (fun _ : Fin n => Test) ℂ) (Z : Test → ℂ)
    (hZ : Generates Z T) (Z' : Test → ℂ) :
    Generates Z' T ↔ Z' 0 ≠ 0 ∧ ∀ (m : ℕ) (f : Fin m → Test),
        ContDiffAt ℝ ∞ (fun t => cylinder Z' f t - cylinder Z f t) 0 ∧
        ∀ n : ℕ, iteratedFDeriv ℝ n (fun t => cylinder Z' f t - cylinder Z f t) 0 = 0 := by
  have le : ∀ n : ℕ, ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞ := fun n => by exact_mod_cast le_top
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun m f => ⟨(h m f).1.sub (hZ.2 m f).1, fun n => ?_⟩⟩
    have := iteratedFDeriv_sub_apply (i := n) ((h m f).1.of_le (le n)) ((hZ.2 m f).1.of_le (le n))
    refine Eq.trans this ?_
    ext v
    simp [(h m f).2, (hZ.2 m f).2]
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun m f => ?_⟩
    have e : cylinder Z' f = (fun t => cylinder Z' f t - cylinder Z f t) + cylinder Z f := by
      funext t; simp
    have hc : ContDiffAt ℝ ∞ (cylinder Z' f) 0 := by
      rw [e]; exact (h m f).1.add (hZ.2 m f).1
    refine ⟨hc, fun n v => ?_⟩
    rw [e, iteratedFDeriv_add_apply ((h m f).1.of_le (le n)) ((hZ.2 m f).1.of_le (le n)),
      (h m f).2 n, zero_add, (hZ.2 m f).2]

noncomputable def flat (x : ℝ) : ℂ := (expNegInvGlue x : ℂ)

lemma flat_smooth : ContDiff ℝ ∞ flat :=
  Complex.ofRealCLM.contDiff.comp expNegInvGlue.contDiff

lemma flat_deriv (n : ℕ) : iteratedFDeriv ℝ n flat 0 = 0 := by
  have hc : Continuous (iteratedFDeriv ℝ n flat) :=
    flat_smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have h : ∀ x ∈ Set.Iio (0:ℝ), iteratedFDeriv ℝ n flat x = 0 := by
    intro x hx
    have : flat =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [flat, expNegInvGlue.zero_of_nonpos (le_of_lt hy)]
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ this n).eq_of_nhds]
    simp
  have hcl : IsClosed {x | iteratedFDeriv ℝ n flat x = 0} := isClosed_eq hc continuous_const
  have : (0:ℝ) ∈ closure (Set.Iio (0:ℝ)) := by simp
  exact closure_minimal h hcl this

lemma another (T : ∀ n : ℕ, MultilinearMap ℝ (fun _ : Fin n => Test) ℂ) (Z : Test → ℂ)
    (hZ : Generates Z T) : ∃ Z' : Test → ℂ, Generates Z' T ∧ ¬ ∃ c : ℂ, ∀ F, Z' F = c * Z F := by
  have f0 : flat 0 = 0 := by simp [flat]
  let Z' : Test → ℂ := fun F => Z F + Z 0 * flat (F.1 0)
  have hz : Z' 0 = Z 0 := by simp [Z', f0]
  refine ⟨Z', (unique_iff T Z hZ Z').2 ⟨by rw [hz]; exact hZ.1, fun m f => ?_⟩, ?_⟩
  · let l : (Fin m → ℝ) →L[ℝ] ℝ := ∑ j, (f j).1 0 • (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ)
    have e : (fun t => cylinder Z' f t - cylinder Z f t) = flat ∘ l := by
      funext t
      have hl : (∑ j, t j • f j : Test).1 0 = l t := by
        simp [l, mul_comm]
      simp only [cylinder, hz, Function.comp, Z', hl]
      have := hZ.1
      field_simp; ring
    rw [e]
    refine ⟨(flat_smooth.comp l.contDiff).contDiffAt, fun n => ?_⟩
    rw [l.iteratedFDeriv_comp_right flat_smooth 0 (i := n) (by exact_mod_cast le_top), map_zero,
      flat_deriv]
    ext v; simp
  · rintro ⟨c, hc⟩
    have h1 : c = 1 := by
      have := hc 0
      rw [hz] at this
      exact (mul_right_cancel₀ hZ.1 (by rw [one_mul]; exact this)).symm
    let b : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, one_lt_two⟩
    let F : Test := ⟨b, b.contDiff, b.hasCompactSupport⟩
    have h2 := hc F
    have h3 : F.1 0 = 1 := b.one_of_mem_closedBall (by simp [b])
    rw [h1, one_mul] at h2
    simp only [Z', h3] at h2
    have h4 : flat 1 = 0 := by
      have : Z 0 * flat 1 = 0 := by linear_combination h2
      exact (mul_eq_zero.1 this).resolve_left hZ.1
    have h5 := expNegInvGlue.pos_of_pos (x := 1) one_pos
    rw [flat, Complex.ofReal_eq_zero] at h4
    exact h5.ne' h4

end MO430415K

open MO430415K OMA.S_mo_430415_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_430415_c2.main := by
  intro T
  exact ⟨necessary T, exist T, fun Z hZ => ⟨unique_iff T Z hZ, another T Z hZ⟩⟩
