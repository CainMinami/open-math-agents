import OMAStatements.S_mo_250634_c2
import Mathlib

/-!
Proof. For g = f − ∫ f and j ≠ k the map (θ, x) ↦ (x + jθ, x + kθ) preserves the measure, so the functions g(x + jθ) are
pairwise orthogonal and the partial sums T_N satisfy ∫ T_N² = N ∫ g². By Chebyshev, applied to Σ T_{m⁴}² / m⁶, outside a
small set T_N² ≤ L K m⁶ for all N = m⁴. Between m⁴ and (m+1)⁴ the sums change by at most 15 m³ terms, which costs O(m⁶)
in the square, and m⁶ ≤ N^(3/2).
-/

namespace OMA.MO250634

open MeasureTheory ProbabilityTheory OMA.S_mo_250634_c2

abbrev T := UnitAddCircle

instance : IsProbabilityMeasure (volume : Measure T) := ⟨by simp⟩

/-- Chebyshev along fourth powers. -/
lemma maximal {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 4 ≤ C ∧ ∀ (Ω : Type) [MeasureSpace Ω] (Q : ℕ → Ω → ℝ) (K : ℝ),
    0 ≤ K → (∀ N, Integrable (Q N)) → (∀ N ω, 0 ≤ Q N ω) → (∀ N, ∫ ω, Q N ω ≤ N * K) →
    (∀ M N ω, M ≤ N → Q N ω ≤ 2 * Q M ω + 2 * ((N : ℝ) - M) ^ 2 * K) →
    ∃ E : Set Ω, volume E ≤ ENNReal.ofReal ε ∧ ∀ ω ∉ E, ∀ N : ℕ, 1 ≤ N → Q N ω ≤ C * K * (N : ℝ) ^ (3 / 2 : ℝ) := by
  have hsum : Summable fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2 := by
    simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  set A := ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2 with hA
  have hA0 : 0 < A := hsum.tsum_pos (fun _ => by positivity) 0 (by norm_num)
  have hL : 0 < A / ε := div_pos hA0 hε
  refine ⟨2 * (A / ε) + 450, by linarith, fun Ω _ Q K hK hi h0 h2 hs => ?_⟩
  set G : Ω → ENNReal := fun ω =>
    ∑' m : ℕ, ENNReal.ofReal (Q ((m + 1) ^ 4) ω) * (ENNReal.ofReal (K * ((m : ℝ) + 1) ^ 6))⁻¹ with hG
  have hm (m : ℕ) := (hi ((m + 1) ^ 4)).aemeasurable.ennreal_ofReal
  have hI : ∫⁻ ω, G ω ≤ ENNReal.ofReal A := by
    rw [hG, lintegral_tsum fun m => (hm m).mul_const _, hA, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
    refine ENNReal.tsum_le_tsum fun m => ?_
    rw [lintegral_mul_const'' _ (hm m), ← div_eq_mul_inv]
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (ae_of_all _ (h0 _)), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((h2 _).trans_eq ?_)
    push_cast
    field_simp
  refine ⟨{ω | ENNReal.ofReal (A / ε) ≤ G ω}, ?_, fun ω hω N hN => ?_⟩
  · refine (meas_ge_le_lintegral_div (AEMeasurable.tsum fun m => (hm m).mul_const _)
      (ENNReal.ofReal_pos.2 hL).ne' ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_div_right hI _).trans_eq ?_)
    rw [← ENNReal.ofReal_div_of_pos hL, div_div_cancel₀ hA0.ne']
  obtain ⟨m, h3, h4⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun m => N < (m + 1) ^ 4) (not_lt.2 hN)
    ⟨N, N.lt_succ_self.trans_le (Nat.le_self_pow four_ne_zero _)⟩
  replace h3 := not_lt.1 h3
  have h5 : Q ((m + 1) ^ 4) ω ≤ A / ε * (K * ((m : ℝ) + 1) ^ 6) := by
    have := (ENNReal.le_tsum m).trans (not_le.1 hω).le
    rw [← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (.inr ENNReal.ofReal_ne_top) (.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul hL.le] at this
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
  have hNr : ((m : ℝ) + 1) ^ 4 ≤ N := mod_cast h3
  have hNr2 : (N : ℝ) ≤ ((m : ℝ) + 1 + 1) ^ 4 := mod_cast h4.le
  have h8 : ((N : ℝ) - ((m + 1) ^ 4 : ℕ)) ^ 2 ≤ (15 * ((m : ℝ) + 1) ^ 3) ^ 2 := by
    push_cast
    refine pow_le_pow_left₀ (by linarith) ?_ 2
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    nlinarith [pow_nonneg this 2, pow_nonneg this 3]
  have h9 : ((m : ℝ) + 1) ^ 6 ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
    refine Eq.trans_le ?_ (Real.rpow_le_rpow (by positivity) hNr (by norm_num))
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  calc Q N ω ≤ (2 * (A / ε) + 450) * K * ((m : ℝ) + 1) ^ 6 := by
        nlinarith [hs _ N ω h3, mul_le_mul_of_nonneg_right h8 hK]
    _ ≤ _ := by gcongr

lemma int_comp {α β : Type*} [MeasureSpace α] [MeasureSpace β] {φ : α → β} (h : MeasurePreserving φ) {F : β → ℝ}
    (hF : Measurable F) : ∫ a, F (φ a) = ∫ b, F b :=
  (integral_map h.aemeasurable hF.aestronglyMeasurable).symm.trans (by rw [h.map_eq])

/-- `(θ, x) ↦ (x + jθ, x + kθ)` preserves the measure. -/
lemma mp2 {j k : ℕ} (h : j ≠ k) : MeasurePreserving fun z : T × T => (z.2 + j • z.1, z.2 + k • z.1) :=
  AddMonoidHom.measurePreserving (μ := volume.prod volume) (ν := volume.prod volume)
    (f := (AddMonoidHom.snd T T + j • .fst T T).prod (.snd T T + k • .fst T T))
    (by show Continuous fun z : T × T => (z.2 + j • z.1, z.2 + k • z.1); fun_prop)
    (fun ⟨a, b⟩ => by
      obtain ⟨θ, hθ⟩ := DivisibleBy.surjective_smul T ℤ (show (k : ℤ) - j ≠ 0 by omega) (b - a)
      refine ⟨(θ, a - j • θ), Prod.ext (sub_add_cancel _ _) ?_⟩
      change a - j • θ + k • θ = b
      linear_combination (norm := module) hθ) rfl

lemma mp (j : ℕ) : MeasurePreserving fun z : T × T => z.2 + j • z.1 :=
  measurePreserving_fst.comp (mp2 j.lt_succ_self.ne)

noncomputable def S (g : T → ℝ) (N : ℕ) (z : T × T) : ℝ := ∑ j ∈ Finset.range N, g (z.2 + j • z.1)

section
variable {g : T → ℝ}

lemma S_memLp (hg : MemLp g 2) (N : ℕ) : MemLp (S g N) 2 :=
  memLp_finsetSum _ fun j _ => hg.comp_measurePreserving (mp j)

lemma S_sq (hgm : Measurable g) (hg : MemLp g 2) (h0 : ∫ x, g x = 0) (N : ℕ) :
    ∫ z : T × T, S g N z ^ 2 = N * ∫ x, g x ^ 2 := by
  have i (j k : ℕ) : Integrable fun z : T × T => g (z.2 + j • z.1) * g (z.2 + k • z.1) :=
    (hg.comp_measurePreserving (mp j)).integrable_mul (hg.comp_measurePreserving (mp k))
  have (j) (hj : j ∈ Finset.range N) :
      ∑ k ∈ Finset.range N, ∫ z : T × T, g (z.2 + j • z.1) * g (z.2 + k • z.1) = ∫ x, g x * g x := by
    rw [Finset.sum_eq_single_of_mem j hj fun k _ hk => ?_]
    · exact int_comp (mp j) (F := fun t => g t * g t) (hgm.mul hgm)
    · exact (int_comp (mp2 hk.symm) (F := fun w => g w.1 * g w.2) (by fun_prop)).trans <|
        (integral_prod_mul g g).trans <| by rw [h0, zero_mul]
  simp only [S, sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i j k]
  simp only [integral_finsetSum _ fun k _ => i _ k]
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The change of the partial sums. -/
lemma S_step {M N : ℕ} (h : M ≤ N) (z : T × T) :
    S g N z ^ 2 ≤ 2 * S g M z ^ 2 + 2 * (((N : ℝ) - M) * ∑ j ∈ Finset.Ico M N, g (z.2 + j • z.1) ^ 2) := by
  unfold S
  rw [← Finset.sum_range_add_sum_Ico _ h]
  have := sq_sum_le_card_mul_sum_sq (s := Finset.Ico M N) (f := fun j => g (z.2 + j • z.1))
  rw [Nat.card_Ico, Nat.cast_sub h] at this
  exact add_sq_le.trans (by linarith)

end

lemma orbitAverage_eq (f : T → ℝ) (m : ℝ) {N : ℕ} (hN : 1 ≤ N) (θ x : T) :
    orbitAverage f N θ x - m = S (fun t => f t - m) N (θ, x) / N := by
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp [orbitAverage, S, sub_div, this]

lemma center {f : T → ℝ} (hf : MemLp f 2) :
    MemLp (fun t => f t - ∫ s, f s) 2 ∧ ∫ x, (f x - ∫ s, f s) = 0 ∧ ∫ x, (f x - ∫ s, f s) ^ 2 ≤ ∫ x, f x ^ 2 :=
  ⟨hf.sub (memLp_const _), by simp [integral_sub (hf.integrable one_le_two) (integrable_const _)],
    variance_eq_integral hf.aemeasurable ▸ variance_le_expectation_sq hf.aestronglyMeasurable⟩

end OMA.MO250634

open MeasureTheory OMA.MO250634 OMA.S_mo_250634_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_250634_c2.main := by
  refine ⟨fun f hfm hf N hN => ?_, fun ε hε => ?_⟩
  · obtain ⟨hg, h0, -⟩ := center hf
    simp only [orbitAverage_eq f _ hN, div_pow, integral_div, Prod.mk.eta, S_sq (hfm.sub_const _) hg h0]
    field_simp
  obtain ⟨C, hC4, hC⟩ := maximal hε
  have hC0 : 0 < C := by linarith
  refine ⟨C, hC0, fun f hfm hf => ?_, fun f B hfm hB => ?_⟩
  · obtain ⟨hg, h0, hle⟩ := center hf
    have hgm : Measurable fun t => f t - ∫ s, f s := hfm.sub_const _
    set g : T → ℝ := fun t => f t - ∫ s, f s
    have ht (a : T) : MemLp (fun x => g (x + a)) 2 := hg.comp_measurePreserving (measurePreserving_add_right volume a)
    have hsl N θ : MemLp (fun x => S g N (θ, x)) 2 := memLp_finsetSum _ fun j _ => ht (j • θ)
    have hint N : Integrable (fun z => S g N z ^ 2) (volume.prod volume) := (S_memLp hg N).integrable_sq
    obtain ⟨E, h1, h2⟩ := hC T (fun N θ => ∫ x, S g N (θ, x) ^ 2) (∫ x, g x ^ 2) (integral_nonneg fun _ => sq_nonneg _)
      (fun N => (hint N).integral_prod_left) (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      (fun N => (integral_prod _ (hint N)).symm.trans_le (S_sq hgm hg h0 N).le)
      fun M N θ hMN => by
        have i1 : ∀ j ∈ Finset.Ico M N, Integrable fun x => g (x + j • θ) ^ 2 := fun j _ => (ht _).integrable_sq
        have i2 := (hsl M θ).integrable_sq.const_mul 2
        have i3 := ((integrable_finsetSum _ i1).const_mul ((N : ℝ) - M)).const_mul 2
        refine (integral_mono (hsl N θ).integrable_sq (i2.add i3) fun x => S_step hMN (θ, x)).trans_eq ?_
        simp only [Pi.add_apply]
        rw [integral_add i2 i3, integral_const_mul, integral_const_mul, integral_const_mul, integral_finsetSum _ i1]
        simp only [integral_add_right_eq_self (fun x => g x ^ 2), Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          Nat.cast_sub hMN]
        ring
    refine ⟨E, h1, fun θ hθ N hN => ?_⟩
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
    simp only [orbitAverage_eq f _ hN, div_pow, integral_div]
    refine (div_le_div_of_nonneg_right (h2 θ hθ N hN) (sq_nonneg _)).trans ?_
    rw [mul_div_assoc, ← Real.rpow_natCast (N : ℝ), ← Real.rpow_sub hN0, mul_right_comm]
    norm_num
    gcongr
  · have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    have hf : MemLp f 2 := .of_bound hfm.aestronglyMeasurable B (ae_of_all _ hB)
    obtain ⟨hg, h0, -⟩ := center hf
    have hgm : Measurable fun t => f t - ∫ s, f s := hfm.sub_const _
    have hmB : |∫ s, f s| ≤ B := by
      simpa using norm_integral_le_of_norm_le_const (μ := (volume : Measure T)) (f := f) (ae_of_all _ hB)
    set g : T → ℝ := fun t => f t - ∫ s, f s
    have hgB t : g t ^ 2 ≤ (2 * B) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub (f t) (∫ s, f s)).trans (by linarith [hB t])) 2
    obtain ⟨E, h1, h2⟩ := hC (T × T) (fun N z => S g N z ^ 2) ((2 * B) ^ 2) (sq_nonneg _)
      (fun N => (S_memLp hg N).integrable_sq) (fun _ _ => sq_nonneg _)
      (fun N => (S_sq hgm hg h0 N).trans_le <| mul_le_mul_of_nonneg_left
        (by simpa using integral_mono hg.integrable_sq (integrable_const _) hgB) N.cast_nonneg)
      fun M N z hMN => by
        have h3 := Finset.sum_le_card_nsmul (Finset.Ico M N) (fun j => g (z.2 + j • z.1) ^ 2) _ fun j _ => hgB _
        rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hMN] at h3
        have : (0 : ℝ) ≤ N - M := sub_nonneg.2 (Nat.cast_le.2 hMN)
        exact (S_step hMN z).trans (by nlinarith [mul_le_mul_of_nonneg_left h3 this])
    refine ⟨E, h1, fun θ x hz N hN => abs_le_of_sq_le_sq ?_ (by positivity)⟩
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have e : (N : ℝ) ^ (3 / 2 : ℝ) = ((N : ℝ) ^ (-(1 / 4) : ℝ) * N) ^ 2 := by
      rw [← Real.rpow_add_one hN0.ne', ← Real.rpow_mul_natCast hN0.le]
      norm_num
    rw [orbitAverage_eq f _ hN, div_pow, div_le_iff₀ (by positivity)]
    refine (h2 (θ, x) hz N hN).trans ?_
    rw [e]
    nlinarith [mul_nonneg (mul_nonneg hC0.le (sub_nonneg.2 hC4)) (sq_nonneg (B * (N : ℝ) ^ (-(1 / 4) : ℝ) * N))]
