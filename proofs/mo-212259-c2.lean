import OMAStatements.S_mo_212259_c2

open MeasureTheory MvPolynomial Finset
open scoped BigOperators ENNReal Matrix Classical

namespace OMA_mo_212259_c2_proof

open OMA.S_mo_212259_c2

-- ============================================================
-- Part 1: Beta integral and exact Dirichlet simplex integral
-- ============================================================

private lemma beta_nat_integral (a b : ℕ) :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ a * (1 - t) ^ b =
      ((a.factorial * b.factorial : ℕ) : ℝ) / (((a + b + 1).factorial : ℕ) : ℝ) := by
  have hint_eq : ∀ u v : ℕ,
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ u * (1 - t) ^ v =
        ∫ t in (0 : ℝ)..1, t ^ u * (1 - t) ^ v := fun u v => by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hint_eq]
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, add_zero]
    rw [integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero, Nat.cast_add, Nat.cast_one]
    rw [Nat.factorial_succ]; push_cast; field_simp
  | succ b ih =>
    have hstep : ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ (b + 1) =
        ((b + 1 : ℝ) / (a + 1 : ℝ)) * ∫ t in (0 : ℝ)..1, t ^ (a + 1) * (1 - t) ^ b := by
      let u : ℝ → ℝ := fun t => (1 - t) ^ (b + 1)
      let u' : ℝ → ℝ := fun t => -((b + 1 : ℝ) * (1 - t) ^ b)
      let v : ℝ → ℝ := fun t => t ^ (a + 1) / (a + 1 : ℝ)
      let v' : ℝ → ℝ := fun t => t ^ a
      have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := fun t _ => by
        have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        exact (h1.pow (b + 1)).congr_deriv (by simp only [u']; push_cast; ring)
      have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t := fun t _ => by
        have h1 := (hasDerivAt_pow (a + 1) t).div_const (a + 1 : ℝ)
        exact h1.congr_deriv (by
          simp only [v']; push_cast
          have hne : (a : ℝ) + 1 ≠ 0 := by positivity
          field_simp)
      have hcu' : Continuous u' := by fun_prop
      have hcv' : Continuous v' := by fun_prop
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
        (hcu'.intervalIntegrable 0 1) (hcv'.intervalIntegrable 0 1)
      have hL : ∫ t in (0 : ℝ)..1, u t * v' t = ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ (b + 1) :=
        intervalIntegral.integral_congr fun t _ => by simp only [u, v']; ring
      have hbd : u 1 * v 1 - u 0 * v 0 = 0 := by
        simp [u, v, zero_pow (Nat.succ_ne_zero b), zero_pow (Nat.succ_ne_zero a)]
      have hR : ∫ t in (0 : ℝ)..1, u' t * v t =
          -((b + 1 : ℝ) / (a + 1 : ℝ)) * ∫ t in (0 : ℝ)..1, t ^ (a + 1) * (1 - t) ^ b := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ => by simp only [u', v]; ring
      rw [hL, hbd, hR] at hibp
      linarith
    rw [hstep, ih (a + 1)]
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    rw [show a + 1 + b + 1 = a + (b + 1) + 1 by omega,
      Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast; field_simp

private lemma measurableSet_simplexDomain (d : ℕ) : MeasurableSet (simplexDomain d) := by
  unfold simplexDomain
  have h1 : MeasurableSet {u : Fin d → ℝ | ∀ i, 0 ≤ u i} := by
    have : {u : Fin d → ℝ | ∀ i, 0 ≤ u i} = ⋂ i : Fin d, {u | 0 ≤ u i} := by ext u; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  have h2 : MeasurableSet {u : Fin d → ℝ | ∑ i, u i ≤ 1} :=
    measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const
  exact h1.inter h2

private lemma isCompact_simplexDomain (d : ℕ) : IsCompact (simplexDomain d) := by
  have hclosed : IsClosed (simplexDomain d) := by
    unfold simplexDomain
    have h1 : IsClosed {u : Fin d → ℝ | ∀ i, 0 ≤ u i} := by
      have : {u : Fin d → ℝ | ∀ i, 0 ≤ u i} = ⋂ i : Fin d, {u | 0 ≤ u i} := by ext u; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {u : Fin d → ℝ | ∑ i, u i ≤ 1} :=
      isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hbdd : simplexDomain d ⊆ Set.pi Set.univ fun _ : Fin d => Set.Icc (0 : ℝ) 1 := by
    intro u hu i _
    exact ⟨hu.1 i, (Finset.single_le_sum (fun k _ => hu.1 k) (Finset.mem_univ i)).trans hu.2⟩
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hbdd

private lemma continuous_simplexEmbed (d : ℕ) : Continuous (simplexEmbed d) := by
  refine continuous_pi fun i => ?_
  unfold simplexEmbed
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
    exact continuous_const.sub (continuous_finsetSum _ fun j _ => continuous_apply j)
  · intro j; simp only [Fin.snoc_castSucc]; exact continuous_apply j

private lemma integrableOn_simplex_of_continuous {d : ℕ} {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf : Continuous f) : IntegrableOn (fun u => f (simplexEmbed d u)) (simplexDomain d) volume :=
  (hf.comp (continuous_simplexEmbed d)).continuousOn.integrableOn_compact (isCompact_simplexDomain d)

private lemma dirichlet_simplex (d : ℕ) (α : Fin (d + 1) → ℕ) :
    simplexIntegral d (fun t => ∏ i, t i ^ α i) =
      (∏ i, ((α i).factorial : ℝ)) / ((d + ∑ i, α i).factorial : ℝ) := by
  induction d with
  | zero =>
    unfold simplexIntegral
    have hdom : simplexDomain 0 = Set.univ := by ext u; simp [simplexDomain]
    rw [hdom, setIntegral_univ]
    have hcongr : ∀ u : Fin 0 → ℝ, ∏ i : Fin 1, simplexEmbed 0 u i ^ α i = 1 := fun u => by
      rw [Fin.prod_univ_one]
      have h0 : simplexEmbed 0 u 0 = 1 := by
        unfold simplexEmbed
        have := Fin.snoc_last (α := fun _ : Fin 1 => ℝ) (1 - ∑ i : Fin 0, u i) u
        simpa [Fin.last_zero] using this
      rw [h0, one_pow]
    simp_rw [hcongr, integral_const]
    have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
      rw [Measure.real]
      have : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
        change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
        rw [Measure.pi_univ]; simp
      simp [this]
    rw [hvol, smul_eq_mul, mul_one, Fin.prod_univ_one, Fin.sum_univ_one, zero_add]
    exact (div_self (by positivity)).symm
  | succ d ih =>
    unfold simplexIntegral
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    let S : Set (ℝ × (Fin d → ℝ)) :=
      {p | 0 ≤ p.1 ∧ (∀ j, 0 ≤ p.2 j) ∧ p.1 + ∑ j, p.2 j ≤ 1}
    have hmeasS : MeasurableSet S := by
      have ha : MeasurableSet {p : ℝ × (Fin d → ℝ) | 0 ≤ p.1} :=
        measurableSet_le measurable_const measurable_fst
      have hb : MeasurableSet {p : ℝ × (Fin d → ℝ) | ∀ j, 0 ≤ p.2 j} := by
        have : {p : ℝ × (Fin d → ℝ) | ∀ j, 0 ≤ p.2 j} = ⋂ j : Fin d, {p | 0 ≤ p.2 j} := by
          ext p; simp
        rw [this]
        exact MeasurableSet.iInter fun j =>
          measurableSet_le measurable_const ((measurable_pi_apply j).comp measurable_snd)
      have hc : MeasurableSet {p : ℝ × (Fin d → ℝ) | p.1 + ∑ j, p.2 j ≤ 1} :=
        measurableSet_le (measurable_fst.add
          (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_snd))
          measurable_const
      exact ha.inter (hb.inter hc)
    have he1 : ∀ u : Fin (d + 1) → ℝ, (e u).1 = u 0 := fun u => rfl
    have he2 : ∀ u : Fin (d + 1) → ℝ, (e u).2 = fun j => u j.succ := fun u => rfl
    have hset : e ⁻¹' S = simplexDomain (d + 1) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, simplexDomain, he1, he2]
      constructor
      · rintro ⟨h0, hrest, hsum⟩
        refine ⟨fun i => Fin.cases h0 hrest i, ?_⟩
        rw [Fin.sum_univ_succ]; exact hsum
      · rintro ⟨hall, hsum⟩
        exact ⟨hall 0, fun j => hall j.succ, by rwa [← Fin.sum_univ_succ]⟩
    let F : ℝ × (Fin d → ℝ) → ℝ := fun p =>
      p.1 ^ α 0 *
        ((∏ j : Fin d, p.2 j ^ α j.succ.castSucc) *
          (1 - p.1 - ∑ j : Fin d, p.2 j) ^ α (Fin.last (d + 1)))
    have hF_eq : ∀ u : Fin (d + 1) → ℝ,
        ∏ i : Fin (d + 2), simplexEmbed (d + 1) u i ^ α i = F (e u) := by
      intro u
      have hsum : ∑ i : Fin (d + 1), u i = u 0 + ∑ j : Fin d, u j.succ := Fin.sum_univ_succ u
      have hprod : ∏ i : Fin (d + 2), simplexEmbed (d + 1) u i ^ α i =
          simplexEmbed (d + 1) u 0 ^ α 0 *
            (∏ j : Fin d, simplexEmbed (d + 1) u j.succ.castSucc ^ α j.succ.castSucc) *
              simplexEmbed (d + 1) u (Fin.last (d + 1)) ^ α (Fin.last (d + 1)) := by
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
        simp only [Fin.castSucc_zero]
      rw [hprod]
      unfold simplexEmbed
      simp only [Fin.castSucc_zero, Fin.snoc_castSucc, Fin.snoc_last, F, he1, he2]
      have h0eq : Fin.snoc (α := fun _ : Fin (d + 2) => ℝ) u (1 - ∑ i : Fin (d + 1), u i) (0 : Fin (d + 2)) = u 0 := by
        rw [show (0 : Fin (d + 2)) = (0 : Fin (d + 1)).castSucc from rfl, Fin.snoc_castSucc]
      rw [h0eq, show 1 - ∑ i : Fin (d + 1), u i = 1 - u 0 - ∑ j : Fin d, u j.succ by linarith]
      ring
    have hint_F : Integrable (Set.indicator S F) (volume.prod volume) := by
      have hcont_orig : Continuous (fun u : Fin (d + 1) → ℝ =>
          ∏ i : Fin (d + 2), simplexEmbed (d + 1) u i ^ α i) := by
        refine continuous_finsetProd _ fun i _ => ?_
        exact ((continuous_apply i).comp (continuous_simplexEmbed (d + 1))).pow _
      have hint_orig : Integrable (Set.indicator (simplexDomain (d + 1))
          (fun u => ∏ i : Fin (d + 2), simplexEmbed (d + 1) u i ^ α i)) volume :=
        (hcont_orig.continuousOn.integrableOn_compact (isCompact_simplexDomain (d + 1))).integrable_indicator
          (measurableSet_simplexDomain (d + 1))
      have heq_ind : (Set.indicator S F) ∘ e = Set.indicator (simplexDomain (d + 1))
          (fun u => ∏ i : Fin (d + 2), simplexEmbed (d + 1) u i ^ α i) := by
        ext u
        simp only [Function.comp_apply, ← hset]
        by_cases h : e u ∈ S
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_preimage.mpr h), hF_eq u]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt Set.mem_preimage.mp h)]
      rw [← hmp.integrable_comp_emb e.measurableEmbedding, heq_ind]
      exact hint_orig
    have hswap1 : ∫ u in simplexDomain (d + 1), ∏ i, simplexEmbed (d + 1) u i ^ α i =
        ∫ s : ℝ, ∫ w : Fin d → ℝ, Set.indicator S F (s, w) ∂volume ∂volume := by
      rw [← integral_indicator (measurableSet_simplexDomain (d + 1))]
      have heq_ind : (Set.indicator (simplexDomain (d + 1))
          (fun u => ∏ i, simplexEmbed (d + 1) u i ^ α i)) = (Set.indicator S F) ∘ e := by
        ext u
        simp only [Function.comp_apply, ← hset]
        by_cases h : e u ∈ S
        · rw [Set.indicator_of_mem (Set.mem_preimage.mpr h), Set.indicator_of_mem h, hF_eq u]
        · rw [Set.indicator_of_notMem (mt Set.mem_preimage.mp h), Set.indicator_of_notMem h]
      rw [heq_ind]
      have hcomp := hmp.integral_comp e.measurableEmbedding (Set.indicator S F)
      rw [show (Set.indicator S F ∘ ⇑e) = fun u => Set.indicator S F (e u) from rfl, hcomp,
        MeasureTheory.integral_prod _ hint_F]
    rw [hswap1]
    let tailExp : ℕ := ∑ j : Fin (d + 1), α j.succ
    let I_tail : ℝ := ∫ v in simplexDomain d, ∏ j : Fin (d + 1), simplexEmbed d v j ^ α j.succ
    have htail_eq : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        ∫ w : Fin d → ℝ, Set.indicator S F (s, w) ∂volume =
          s ^ α 0 * (1 - s) ^ (d + tailExp) * I_tail := by
      intro s hs
      have hr : 0 < 1 - s := by linarith [hs.2]
      let r : ℝ := 1 - s
      have hscale_ind : ∀ w : Fin d → ℝ,
          Set.indicator S F (s, w) =
            (s ^ α 0 * r ^ tailExp) *
              Set.indicator (simplexDomain d)
                (fun v => ∏ j : Fin (d + 1), simplexEmbed d v j ^ α j.succ) (r⁻¹ • w) := by
        intro w
        have hmem : (s, w) ∈ S ↔ r⁻¹ • w ∈ simplexDomain d := by
          simp only [S, simplexDomain, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
          constructor
          · rintro ⟨_, hw, hsum⟩
            refine ⟨fun j => mul_nonneg (inv_nonneg.mpr hr.le) (hw j), ?_⟩
            rw [← Finset.mul_sum]
            calc r⁻¹ * ∑ j, w j ≤ r⁻¹ * r :=
                  mul_le_mul_of_nonneg_left (by simp only [r]; linarith) (inv_nonneg.mpr hr.le)
              _ = 1 := inv_mul_cancel₀ hr.ne'
          · rintro ⟨hv, hsum⟩
            refine ⟨hs.1.le, fun j => ?_, ?_⟩
            · have := mul_nonneg hr.le (hv j)
              rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at this
            · rw [← Finset.mul_sum] at hsum
              have := mul_le_mul_of_nonneg_left hsum hr.le
              rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, mul_one] at this
              have hrw : r * (r⁻¹ * ∑ j : Fin d, w j) ≤ r * 1 :=
                mul_le_mul_of_nonneg_left hsum hr.le
              rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, mul_one] at hrw
              dsimp only [r] at hrw; linarith
        by_cases hw : (s, w) ∈ S
        · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (hmem.mp hw)]
          dsimp only [F, tailExp]
          rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
          simp only [simplexEmbed, Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply, smul_eq_mul]
          have hp1 : ∏ j : Fin d, w j ^ α j.succ.castSucc =
              (∏ j : Fin d, r ^ α j.succ.castSucc) *
                ∏ j : Fin d, (r⁻¹ * w j) ^ α j.succ.castSucc := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
          have hlast : (1 - s - ∑ j : Fin d, w j) ^ α (Fin.last (d + 1)) =
              r ^ α (Fin.last (d + 1)) * (1 - ∑ j : Fin d, r⁻¹ * w j) ^ α (Fin.last (d + 1)) := by
            rw [← mul_pow]; congr 1
            rw [mul_sub, mul_one, ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
          rw [hp1, hlast, Finset.prod_pow_eq_pow_sum]
          rw [show (Fin.last d).succ = Fin.last (d + 1) from rfl, pow_add]
          have hsc : ∀ j : Fin d, j.succ.castSucc = j.castSucc.succ := fun j => Fin.ext rfl
          simp_rw [hsc]; ring
        · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (mt hmem.mpr hw), mul_zero]
      simp_rw [hscale_ind, integral_const_mul]
      have hsmul := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin d → ℝ)))
        (Set.indicator (simplexDomain d)
          (fun v => ∏ j : Fin (d + 1), simplexEmbed d v j ^ α j.succ))
        r⁻¹ (hR := inv_nonneg.mpr hr.le)
      have hfr : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
      rw [hfr, inv_pow, inv_inv, smul_eq_mul, integral_indicator (measurableSet_simplexDomain d)] at hsmul
      rw [hsmul]
      simp only [I_tail, r, pow_add]; ring
    have hae : (fun s : ℝ => ∫ w : Fin d → ℝ, Set.indicator S F (s, w) ∂volume) =ᵐ[volume]
        Set.indicator (Set.Ioo (0 : ℝ) 1) (fun s => s ^ α 0 * (1 - s) ^ (d + tailExp) * I_tail) := by
      have hnull : ∀ᵐ s : ℝ ∂volume, s ≠ (0 : ℝ) ∧ s ≠ (1 : ℝ) := by
        rw [ae_iff]
        have hsub : {s : ℝ | ¬ (s ≠ 0 ∧ s ≠ 1)} ⊆ ({0, 1} : Set ℝ) := fun s hs => by
          simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hs
          simpa using hs
        exact measure_mono_null hsub ((Set.toFinite _).measure_zero volume)
      filter_upwards [hnull] with s ⟨hs0, hs1⟩
      by_cases hmem : s ∈ Set.Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hmem]; exact htail_eq s hmem
      · rw [Set.indicator_of_notMem hmem]
        have hempty : ∀ w : Fin d → ℝ, (s, w) ∉ S := by
          intro w ⟨h1, h2, h3⟩
          have hsnn : 0 ≤ ∑ j, w j := Finset.sum_nonneg fun j _ => h2 j
          exact hmem ⟨lt_of_le_of_ne h1 hs0.symm, lt_of_le_of_ne (by linarith) hs1⟩
        simp_rw [Set.indicator_of_notMem (hempty _), integral_zero]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo, integral_mul_const,
      beta_nat_integral (α 0) (d + tailExp)]
    have hIH : I_tail = (∏ j : Fin (d + 1), ((α j.succ).factorial : ℝ)) / ((d + tailExp).factorial : ℝ) :=
      ih (fun j => α j.succ)
    rw [hIH]
    have hsum_tot : α 0 + (d + tailExp) + 1 = d + 1 + ∑ i : Fin (d + 2), α i := by
      rw [show ∑ i : Fin (d + 2), α i = α 0 + tailExp from Fin.sum_univ_succ α]; omega
    rw [hsum_tot, Fin.prod_univ_succ]
    have hne : ((d + tailExp).factorial : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
    symm
    rw [Fin.prod_univ_succ (n := d + 1), Fin.prod_univ_succ (n := d)]
    ring

private lemma poly_simplex (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    simplexIntegral d (fun t => MvPolynomial.eval t P) =
      ∑ α ∈ P.support,
        P.coeff α * (∏ i, ((α i).factorial : ℝ)) / ((d + ∑ i, α i).factorial : ℝ) := by
  unfold simplexIntegral
  have heval : ∀ t : Fin (d + 1) → ℝ,
      MvPolynomial.eval t P = ∑ α ∈ P.support, P.coeff α * ∏ i, t i ^ α i := fun t => by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, MvPolynomial.eval_monomial, Finsupp.prod]
    refine Finset.sum_congr rfl fun α _ => ?_
    congr 1
    rw [Finset.prod_subset (Finset.subset_univ α.support)]
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  simp_rw [heval]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_const_mul]
    have hd := dirichlet_simplex d (fun i => α i)
    unfold simplexIntegral at hd
    rw [hd]; ring
  · intro α _
    refine (continuous_const.mul ?_).continuousOn.integrableOn_compact (isCompact_simplexDomain d)
    exact continuous_finsetProd _ fun i _ => ((continuous_apply i).comp (continuous_simplexEmbed d)).pow _

-- ============================================================
-- Part 2: Vandermonde, alternant, and general Schur polynomial
-- ============================================================

private lemma sum_card_Ioi (m : ℕ) :
    ∑ i : Fin m, (Finset.Ioi i).card = m * (m - 1) / 2 := by
  have h1 : ∀ r : ℕ, ∑ i : Fin r, (r - 1 - i.val) = r.choose 2 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Fin.sum_univ_succ, Nat.choose_succ_succ, Nat.choose_one_right]
      simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
      have heq_s : ∑ j : Fin r, (r - (j.val + 1)) = ∑ j : Fin r, (r - 1 - j.val) :=
        Finset.sum_congr rfl fun j _ => by omega
      rw [heq_s, ih, add_comm]
  have hc : ∀ i : Fin m, (Finset.Ioi i).card = m - 1 - i.val := fun i => by simp [Fin.card_Ioi]
  simp_rw [hc, h1 m, Nat.choose_two_right]

private lemma sign_revPerm_eq (n : ℕ) :
    (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) = (-1 : ℤ) ^ (n * (n - 1) / 2) := by
  let mkSwap (k : ℕ) : Equiv.Perm (Fin n) :=
    if h : k < n then Equiv.swap (⟨k, h⟩ : Fin n) (⟨n - 1 - k, by omega⟩ : Fin n) else 1
  let swaps : List (Equiv.Perm (Fin n)) := (List.range (n / 2)).map mkSwap
  have hswaps_mem : ∀ g ∈ swaps, g.IsSwap := by
    intro g hg
    rcases List.mem_map.mp hg with ⟨k, hk, rfl⟩
    have hkn : k < n := by have := List.mem_range.mp hk; omega
    simp only [mkSwap, dif_pos hkn]
    exact ⟨(⟨k, hkn⟩ : Fin n), (⟨n - 1 - k, by omega⟩ : Fin n), by
      intro h; have hv := congr_arg Fin.val h; simp only at hv
      have := List.mem_range.mp hk; omega, rfl⟩
  have hprod_eq : swaps.prod = (Fin.revPerm : Equiv.Perm (Fin n)) := by
    have haux : ∀ r : ℕ, r ≤ n / 2 →
        ∀ i : Fin n,
          ((List.range r).map mkSwap).prod i =
            if i.val < r ∨ n - r ≤ i.val then i.rev else i := by
      intro r hr
      induction r with
      | zero => intro i; simp
      | succ r ih =>
        intro i
        rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
          Equiv.Perm.mul_apply]
        have hrn : r < n := by omega
        simp only [mkSwap, dif_pos hrn]
        by_cases hi1 : i = ⟨r, hrn⟩
        · subst hi1
          rw [Equiv.swap_apply_left, ih (by omega)]
          have hcond : ¬ (n - 1 - r < r ∨ n - r ≤ n - 1 - r) := by omega
          rw [if_neg hcond, if_pos (Or.inl (Nat.lt_succ_self r))]
          ext; simp only [Fin.val_rev]; omega
        · by_cases hi2 : i = ⟨n - 1 - r, by omega⟩
          · subst hi2
            rw [Equiv.swap_apply_right, ih (by omega)]
            have hcond : ¬ (r < r ∨ n - r ≤ r) := by omega
            rw [if_neg hcond, if_pos (Or.inr (by dsimp only; omega))]
            apply Fin.ext; change r = n - (n - 1 - r + 1); omega
          · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2, ih (by omega)]
            have h1 : i.val ≠ r := fun h => hi1 (Fin.ext h)
            have h2 : i.val ≠ n - 1 - r := fun h => hi2 (Fin.ext h)
            have hiff : (i.val < r ∨ n - r ≤ i.val) ↔ (i.val < r + 1 ∨ n - (r + 1) ≤ i.val) := by omega
            simp only [hiff]
    ext i
    rw [haux (n / 2) le_rfl i, Fin.revPerm_apply]
    by_cases hc : i.val < n / 2 ∨ n - n / 2 ≤ i.val
    · rw [if_pos hc]
    · rw [if_neg hc]
      have hmid : 2 * i.val + 1 = n := by omega
      simp only [Fin.val_rev]; omega
  rw [← hprod_eq, Equiv.Perm.sign_prod_list_swap hswaps_mem]
  have hlen : swaps.length = n / 2 := by simp [swaps]
  rw [hlen]
  have hpar : Even (n / 2) ↔ Even (n * (n - 1) / 2) := by
    have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hm with h | h | h | h
    · set q := n / 4 with hq_def
      have hn : n = 4 * q := by omega
      rw [hn]
      have ha : 4 * q / 2 = 2 * q := by omega
      have hb : 4 * q * (4 * q - 1) / 2 = 2 * (q * (4 * q - 1)) := by
        rw [show 4 * q * (4 * q - 1) = 2 * (2 * (q * (4 * q - 1))) by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
      rw [ha, hb]; simp [even_two_mul]
    · set q := n / 4 with hq_def
      have hn : n = 4 * q + 1 := by omega
      rw [hn]
      have ha : (4 * q + 1) / 2 = 2 * q := by omega
      have hb : (4 * q + 1) * (4 * q + 1 - 1) / 2 = 2 * ((4 * q + 1) * q) := by
        rw [Nat.add_sub_cancel, show (4 * q + 1) * (4 * q) = 2 * (2 * ((4 * q + 1) * q)) by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
      rw [ha, hb]; simp [even_two_mul]
    · set q := n / 4 with hq_def
      have hn : n = 4 * q + 2 := by omega
      rw [hn]
      have ha : (4 * q + 2) / 2 = 2 * q + 1 := by omega
      have hb : (4 * q + 2) * (4 * q + 2 - 1) / 2 = (2 * q + 1) * (4 * q + 1) := by
        rw [show 4 * q + 2 - 1 = 4 * q + 1 by omega,
          show (4 * q + 2) * (4 * q + 1) = 2 * ((2 * q + 1) * (4 * q + 1)) by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
      rw [ha, hb]
      have ho1 : ¬ Even (2 * q + 1) := by intro ⟨t, ht⟩; omega
      have ho2 : ¬ Even ((2 * q + 1) * (4 * q + 1)) := by
        intro he; rcases Nat.even_mul.mp he with h1 | h2
        · exact ho1 h1
        · obtain ⟨t, ht⟩ := h2; omega
      simp [ho1, ho2]
    · set q := n / 4 with hq_def
      have hn : n = 4 * q + 3 := by omega
      rw [hn]
      have ha : (4 * q + 3) / 2 = 2 * q + 1 := by omega
      have hb : (4 * q + 3) * (4 * q + 3 - 1) / 2 = (4 * q + 3) * (2 * q + 1) := by
        rw [show 4 * q + 3 - 1 = 4 * q + 2 by omega,
          show (4 * q + 3) * (4 * q + 2) = 2 * ((4 * q + 3) * (2 * q + 1)) by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
      rw [ha, hb]
      have ho1 : ¬ Even (2 * q + 1) := by intro ⟨t, ht⟩; omega
      have ho2 : ¬ Even ((4 * q + 3) * (2 * q + 1)) := by
        intro he; rcases Nat.even_mul.mp he with h1 | h2
        · obtain ⟨t, ht⟩ := h1; omega
        · exact ho1 h2
      simp [ho1, ho2]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  by_cases he : Even (n / 2)
  · rw [he.neg_one_pow, (hpar.mp he).neg_one_pow]
  · have ho1 : Odd (n / 2) := Nat.not_even_iff_odd.mp he
    have ho2 : Odd (n * (n - 1) / 2) := Nat.not_even_iff_odd.mp (mt hpar.mpr he)
    rw [ho1.neg_one_pow, ho2.neg_one_pow]

private lemma vandermonde_eq_prod (n : ℕ) :
    vandermonde n = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X i - MvPolynomial.X j) := by
  unfold vandermonde
  have hrev : Matrix.of (fun i j : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - j.val)) =
      (Matrix.vandermonde (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℝ))).submatrix id Fin.revPerm := by
    ext i j
    simp only [Matrix.of_apply, Matrix.vandermonde_apply, Matrix.submatrix_apply, id_eq,
      Fin.revPerm_apply, Fin.val_rev]
    have hk : n - 1 - j.val = n - (j.val + 1) := by omega
    rw [hk]
  rw [hrev, Matrix.det_permute' Fin.revPerm, Matrix.det_vandermonde]
  have hflip : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin n) ℝ) =
      (-1 : MvPolynomial (Fin n) ℝ) ^ (n * (n - 1) / 2) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X i - MvPolynomial.X j) := by
    calc ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i : MvPolynomial (Fin n) ℝ)
        = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((-1 : MvPolynomial (Fin n) ℝ) * (MvPolynomial.X i - MvPolynomial.X j)) :=
          Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring
      _ = ∏ i : Fin n, ((-1 : MvPolynomial (Fin n) ℝ) ^ (Finset.Ioi i).card *
            ∏ j ∈ Finset.Ioi i, (MvPolynomial.X i - MvPolynomial.X j)) :=
          Finset.prod_congr rfl fun i _ => by rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = (-1 : MvPolynomial (Fin n) ℝ) ^ (∑ i : Fin n, (Finset.Ioi i).card) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X i - MvPolynomial.X j) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      _ = _ := by rw [sum_card_Ioi n]
  rw [hflip, ← mul_assoc]
  have hone : (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : MvPolynomial (Fin n) ℝ)) *
      (-1 : MvPolynomial (Fin n) ℝ) ^ (n * (n - 1) / 2) = 1 := by
    rw [sign_revPerm_eq n]; push_cast
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [show (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : MvPolynomial (Fin n) ℝ) =
      (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : MvPolynomial (Fin n) ℝ)) from rfl,
    hone, one_mul]

private lemma vandermonde_ne_zero (n : ℕ) : vandermonde n ≠ 0 := by
  rw [vandermonde_eq_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  intro h
  have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
  have hev := congr_arg (MvPolynomial.eval (fun k : Fin n => (k.val : ℝ))) h
  simp only [map_sub, MvPolynomial.eval_X, map_zero, sub_eq_zero] at hev
  exact hij (Fin.ext (Nat.cast_injective hev))

private lemma eval_vandermonde_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) :
    MvPolynomial.eval x (vandermonde n) ≠ 0 := by
  rw [vandermonde_eq_prod]
  simp only [map_prod, map_sub, MvPolynomial.eval_X]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  exact sub_ne_zero.mpr (hx.ne (Finset.mem_Ioi.mp hj).ne)

private lemma vandermonde_succ (k : ℕ) :
    finSuccEquiv ℝ k (vandermonde (k + 1)) =
      (∏ j : Fin k, (Polynomial.X - Polynomial.C (MvPolynomial.X j))) *
        Polynomial.C (vandermonde k) := by
  rw [vandermonde_eq_prod (k + 1), vandermonde_eq_prod k, Fin.prod_univ_succ]
  simp only [map_mul, map_prod, map_sub, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
  congr 1
  · symm
    refine Finset.prod_bij (fun (j : Fin k) _ => j.succ) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_Ioi.mpr (Fin.succ_pos j)
    · intro _ _ _ _ h; exact Fin.succ_injective k h
    · intro j hj
      have hne : j ≠ 0 := (Finset.mem_Ioi.mp hj).ne'
      exact ⟨j.pred hne, Finset.mem_univ _, Fin.succ_pred j hne⟩
    · intro j _; simp [MvPolynomial.finSuccEquiv_X_succ]
  · refine Finset.prod_congr rfl fun i _ => ?_
    symm
    refine Finset.prod_bij (fun (j : Fin k) _ => j.succ) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hj))
    · intro _ _ _ _ h; exact Fin.succ_injective k h
    · intro j hj
      have hlt : i.succ < j := Finset.mem_Ioi.mp hj
      have hne : j ≠ 0 := fun h => by rw [h] at hlt; exact not_lt_of_ge (Fin.zero_le _) hlt
      exact ⟨j.pred hne, Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mp (by rwa [Fin.succ_pred])),
        Fin.succ_pred j hne⟩
    · intro j _; simp [MvPolynomial.finSuccEquiv_X_succ]

private lemma poly_prod_X_sub_dvd {R : Type*} [CommRing R] [IsDomain R]
    {ι : Type*} (s : Finset ι) (r : ι → R) (hr : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i ≠ r j)
    {p : Polynomial R} (hp : ∀ i ∈ s, p.eval (r i) = 0) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))) ∣ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdvd_s : (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))) ∣ p :=
      ih (fun i hi j hj hij => hr i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
        (fun i hi => hp i (mem_insert_of_mem hi))
    rcases hdvd_s with ⟨q, hq⟩
    have h0 : p.eval (r a) = 0 := hp a (mem_insert_self a s)
    rw [hq, Polynomial.eval_mul, Polynomial.eval_prod] at h0
    have hne : ∏ i ∈ s, (Polynomial.X - Polynomial.C (r i)).eval (r a) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr (hr a (mem_insert_self a s) i (mem_insert_of_mem hi) (fun h => ha (h ▸ hi)))
    have hqa : q.eval (r a) = 0 := (mul_eq_zero.mp h0).resolve_left hne
    rcases Polynomial.dvd_iff_isRoot.mpr hqa with ⟨q', hq'⟩
    refine ⟨q', ?_⟩
    rw [Finset.prod_insert ha, hq, hq']; ring

private lemma vandermonde_dvd_of_vanish : ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℝ),
    (∀ i j : Fin n, i ≠ j →
      MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ) i (MvPolynomial.X j)) P = 0) →
    vandermonde n ∣ P
  | 0, P, _ => by
    rw [vandermonde_eq_prod]; simp
  | k + 1, P, hvan => by
    let p : Polynomial (MvPolynomial (Fin k) ℝ) := finSuccEquiv ℝ k P
    have hroots : ∀ j : Fin k, p.eval (MvPolynomial.X j) = 0 := by
      intro j
      have hv := hvan 0 j.succ (Fin.succ_ne_zero j).symm
      have hev_eq : MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℝ)
            0 (MvPolynomial.X j.succ)) P =
          MvPolynomial.rename Fin.succ (p.eval (MvPolynomial.X j)) := by
        have hcomp : (MvPolynomial.rename (Fin.succ : Fin k → Fin (k + 1))).toRingHom.comp
            ((Polynomial.evalRingHom (MvPolynomial.X j)).comp (finSuccEquiv ℝ k).toRingEquiv.toRingHom) =
            (MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℝ)
              0 (MvPolynomial.X j.succ))).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro r
            change MvPolynomial.rename Fin.succ (Polynomial.eval (MvPolynomial.X j) (finSuccEquiv ℝ k (MvPolynomial.C r))) =
              MvPolynomial.aeval (Function.update MvPolynomial.X 0 (MvPolynomial.X j.succ)) (MvPolynomial.C r)
            rw [show finSuccEquiv ℝ k (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) from
              (finSuccEquiv ℝ k).commutes r]
            simp
          · intro i; refine Fin.cases ?_ ?_ i
            · simp [Function.update_self, MvPolynomial.finSuccEquiv_X_zero]
            · intro i'
              simp [Function.update_of_ne (Fin.succ_ne_zero i'), MvPolynomial.finSuccEquiv_X_succ]
        exact (congr_arg (fun f => f P) hcomp).symm
      rw [hev_eq] at hv
      have hinj : Function.Injective (MvPolynomial.rename (R := ℝ) (Fin.succ : Fin k → Fin (k + 1))) :=
        MvPolynomial.rename_injective _ (Fin.succ_injective k)
      exact hinj (by simpa using hv)
    have hXne : ∀ i ∈ (Finset.univ : Finset (Fin k)), ∀ j ∈ (Finset.univ : Finset (Fin k)),
        i ≠ j → (MvPolynomial.X i : MvPolynomial (Fin k) ℝ) ≠ MvPolynomial.X j := fun i _ j _ hij h => by
      have hev := congr_arg (MvPolynomial.eval (fun r : Fin k => (r.val : ℝ))) h
      simp only [MvPolynomial.eval_X] at hev
      exact hij (Fin.ext (Nat.cast_injective hev))
    rcases poly_prod_X_sub_dvd Finset.univ (fun j : Fin k => (MvPolynomial.X j : MvPolynomial (Fin k) ℝ))
      hXne (fun j _ => hroots j) with ⟨q, hq⟩
    have hcoeff_van : ∀ m : ℕ, ∀ i j : Fin k, i ≠ j →
        MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin k → MvPolynomial (Fin k) ℝ) i (MvPolynomial.X j))
          (q.coeff m) = 0 := by
      intro m i j hij
      let φ : MvPolynomial (Fin k) ℝ →ₐ[ℝ] MvPolynomial (Fin k) ℝ :=
        MvPolynomial.aeval (Function.update MvPolynomial.X i (MvPolynomial.X j))
      have hmap_p : p.map φ.toRingHom = 0 := by
        have hv := hvan i.succ j.succ (Fin.succ_injective k |>.ne hij)
        let ψ : MvPolynomial (Fin (k + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin (k + 1)) ℝ :=
          MvPolynomial.aeval (Function.update MvPolynomial.X i.succ (MvPolynomial.X j.succ))
        have hcomm : (finSuccEquiv ℝ k).toRingEquiv.toRingHom.comp ψ.toRingHom =
            (Polynomial.mapRingHom φ.toRingHom).comp (finSuccEquiv ℝ k).toRingEquiv.toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro r
            change finSuccEquiv ℝ k (ψ (algebraMap ℝ _ r)) =
              Polynomial.map φ.toRingHom (finSuccEquiv ℝ k (algebraMap ℝ _ r))
            rw [ψ.commutes r, (finSuccEquiv ℝ k).commutes r]
            change Polynomial.C (algebraMap ℝ _ r) = Polynomial.map φ.toRingHom (Polynomial.C (algebraMap ℝ _ r))
            rw [Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ.commutes r]
          · intro r; refine Fin.cases ?_ ?_ r
            · simp [ψ, φ, Function.update_of_ne (Fin.succ_ne_zero i).symm, MvPolynomial.finSuccEquiv_X_zero]
            · intro r'
              by_cases hr : r' = i
              · subst hr; simp [ψ, φ, Function.update_self, MvPolynomial.finSuccEquiv_X_succ]
              · simp [ψ, φ, Function.update_of_ne hr, Function.update_of_ne ((Fin.succ_injective k).ne hr),
                  MvPolynomial.finSuccEquiv_X_succ]
        have hzero : (Polynomial.mapRingHom φ.toRingHom) p = 0 := by
          have h1 := congr_arg (fun f => f P) hcomm
          simp only [RingHom.comp_apply] at h1
          rw [show p = (finSuccEquiv ℝ k).toRingEquiv.toRingHom P from rfl, ← h1]
          change finSuccEquiv ℝ k (ψ P) = 0
          rw [show ψ P = 0 from hv, map_zero]
        exact hzero
      rw [hq, Polynomial.map_mul, Polynomial.map_prod] at hmap_p
      have hprod_ne : (∏ r : Fin k, Polynomial.map φ.toRingHom (Polynomial.X - Polynomial.C (MvPolynomial.X r))) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        exact Polynomial.X_sub_C_ne_zero _
      have hq0 : q.map φ.toRingHom = 0 := (mul_eq_zero.mp hmap_p).resolve_left hprod_ne
      have hc := congr_arg (fun f => f.coeff m) hq0
      simpa [Polynomial.coeff_map, φ] using hc
    have hdvd_coeff : ∀ m : ℕ, vandermonde k ∣ q.coeff m :=
      fun m => vandermonde_dvd_of_vanish k (q.coeff m) (hcoeff_van m)
    have hdvd_q : Polynomial.C (vandermonde k) ∣ q := by
      refine ⟨∑ m ∈ q.support, Polynomial.monomial m
        (if h : vandermonde k ∣ q.coeff m then Classical.choose h else 0), ?_⟩
      refine Polynomial.ext fun m => ?_
      simp only [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hm : m ∈ q.support
      · rw [Finset.sum_eq_single m]
        · simp only [↓reduceIte, dif_pos (hdvd_coeff m)]
          exact Classical.choose_spec (hdvd_coeff m)
        · intro r _ hrm; simp [hrm]
        · intro h; exact absurd hm h
      · rw [Polynomial.notMem_support_iff.mp hm, Finset.sum_eq_zero (fun r hr => by
          have : r ≠ m := fun h => hm (h ▸ hr); simp [this]), mul_zero]
    rcases hdvd_q with ⟨q', hq'⟩
    refine ⟨(finSuccEquiv ℝ k).symm q', ?_⟩
    apply (finSuccEquiv ℝ k).injective
    rw [map_mul, AlgEquiv.apply_symm_apply, vandermonde_succ k]
    rw [show finSuccEquiv ℝ k P = p from rfl, hq, hq']; ring

private lemma alternant_vanish {n : ℕ} (lam : Fin n → ℕ) (i j : Fin n) (hij : i ≠ j) :
    MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ) i (MvPolynomial.X j))
      (alternant n lam) = 0 := by
  unfold alternant
  change (MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ) i (MvPolynomial.X j))).toRingHom
      (Matrix.of fun r c : Fin n => MvPolynomial.X r ^ (n - 1 + lam c - c.val)).det = 0
  rw [RingHom.map_det]
  refine Matrix.det_zero_of_row_eq hij ?_
  refine funext fun c => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_pow, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, MvPolynomial.aeval_X, Function.update_self, Function.update_of_ne hij.symm]

private lemma alternant_rename {n : ℕ} (lam : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ (alternant n lam) =
      (Equiv.Perm.sign σ : MvPolynomial (Fin n) ℝ) * alternant n lam := by
  unfold alternant
  let ρ : MvPolynomial (Fin n) ℝ →+* MvPolynomial (Fin n) ℝ := (MvPolynomial.rename σ).toRingHom
  change ρ (Matrix.of fun i j : Fin n => MvPolynomial.X i ^ (n - 1 + lam j - j.val)).det = _
  rw [RingHom.map_det ρ]
  have heq : ρ.mapMatrix
      (Matrix.of fun i j : Fin n => MvPolynomial.X i ^ (n - 1 + lam j - j.val)) =
      (Matrix.of fun i j : Fin n => MvPolynomial.X i ^ (n - 1 + lam j - j.val)).submatrix σ id := by
    ext i j; simp [ρ, Matrix.submatrix_apply]
  rw [heq, Matrix.det_permute]

private lemma vandermonde_rename {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename σ (vandermonde n) =
      (Equiv.Perm.sign σ : MvPolynomial (Fin n) ℝ) * vandermonde n := by
  have := alternant_rename (fun _ : Fin n => 0) σ
  simpa [vandermonde, alternant] using this

private lemma alternant_isHomogeneous {n : ℕ} (lam : Fin n → ℕ) :
    (alternant n lam).IsHomogeneous (∑ j : Fin n, (n - 1 + lam j - j.val)) := by
  unfold alternant
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have hprod : (∏ i : Fin n, (MvPolynomial.X (σ i) : MvPolynomial (Fin n) ℝ) ^ (n - 1 + lam i - i.val)).IsHomogeneous
      (∑ i : Fin n, (n - 1 + lam i - i.val)) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => by
      simpa [one_mul] using (MvPolynomial.isHomogeneous_X ℝ (σ i)).pow (n - 1 + lam i - i.val)
  simp only [Matrix.of_apply]
  have hsmul : Equiv.Perm.sign σ • (∏ i : Fin n, (MvPolynomial.X (σ i) : MvPolynomial (Fin n) ℝ) ^ (n - 1 + lam i - i.val)) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin n, (MvPolynomial.X (σ i) : MvPolynomial (Fin n) ℝ) ^ (n - 1 + lam i - i.val) := by
    rw [Units.smul_def, zsmul_eq_mul, MvPolynomial.C_eq_algebraMap, map_intCast]
  rw [hsmul]
  exact hprod.C_mul _

private lemma vandermonde_isHomogeneous (n : ℕ) :
    (vandermonde n).IsHomogeneous (∑ j : Fin n, (n - 1 - j.val)) := by
  have := alternant_isHomogeneous (fun _ : Fin n => 0)
  simpa [vandermonde, alternant] using this

private lemma isHomogeneous_of_mul_hom {n D N : ℕ} {s v : MvPolynomial (Fin n) ℝ}
    (hv0 : v ≠ 0) (hv : v.IsHomogeneous D) (hprod : (s * v).IsHomogeneous (D + N)) :
    s.IsHomogeneous N := by
  have hcomp_zero : ∀ k : ℕ, k ≠ N → MvPolynomial.homogeneousComponent k s = 0 := by
    intro k hk
    have hmul_comp : MvPolynomial.homogeneousComponent (k + D) (s * v) =
        MvPolynomial.homogeneousComponent k s * v := by
      have hs : s = ∑ j ∈ Finset.range (s.totalDegree + 1), MvPolynomial.homogeneousComponent j s :=
        (MvPolynomial.sum_homogeneousComponent s).symm
      conv_lhs => rw [hs, Finset.sum_mul, map_sum]
      rw [Finset.sum_eq_single k]
      · have hh : MvPolynomial.homogeneousComponent k s * v ∈
            MvPolynomial.homogeneousSubmodule (Fin n) ℝ (k + D) :=
          (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            ((MvPolynomial.homogeneousComponent_isHomogeneous k s).mul hv)
        rw [MvPolynomial.homogeneousComponent_of_mem hh, if_pos rfl]
      · intro j _ hjk
        have hjh : MvPolynomial.homogeneousComponent j s * v ∈
            MvPolynomial.homogeneousSubmodule (Fin n) ℝ (j + D) :=
          (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            ((MvPolynomial.homogeneousComponent_isHomogeneous j s).mul hv)
        rw [MvPolynomial.homogeneousComponent_of_mem hjh, if_neg (by omega)]
      · intro hnot
        have hlt : s.totalDegree < k := by simp only [Finset.mem_range, not_lt] at hnot; omega
        simp [MvPolynomial.homogeneousComponent_eq_zero k s hlt]
    have hzero : MvPolynomial.homogeneousComponent (k + D) (s * v) = 0 := by
      have hm : s * v ∈ MvPolynomial.homogeneousSubmodule (Fin n) ℝ (D + N) :=
        (MvPolynomial.mem_homogeneousSubmodule _ _).mpr hprod
      rw [MvPolynomial.homogeneousComponent_of_mem hm, if_neg (by omega)]
    rw [hmul_comp] at hzero
    exact (mul_eq_zero.mp hzero).resolve_right hv0
  have hs := (MvPolynomial.sum_homogeneousComponent s).symm
  rw [hs]
  by_cases hN : N ∈ Finset.range (s.totalDegree + 1)
  · rw [Finset.sum_eq_single N]
    · exact MvPolynomial.homogeneousComponent_isHomogeneous N s
    · intro k _ hk; exact hcomp_zero k hk
    · intro h; exact absurd hN h
  · have : ∑ k ∈ Finset.range (s.totalDegree + 1), MvPolynomial.homogeneousComponent k s = 0 :=
      Finset.sum_eq_zero fun k hk => hcomp_zero k (fun h => hN (h ▸ hk))
    rw [this]; exact MvPolynomial.isHomogeneous_zero _ _ _

private lemma general_schur (d : ℕ) (lam : Fin (d + 1) → ℕ) (_hanti : Antitone lam) :
    ∃ s : MvPolynomial (Fin (d + 1)) ℝ,
      s * vandermonde (d + 1) = alternant (d + 1) lam ∧
      (∀ s' : MvPolynomial (Fin (d + 1)) ℝ,
        s' * vandermonde (d + 1) = alternant (d + 1) lam → s' = s) ∧
      (∀ x : Fin (d + 1) → ℝ, Function.Injective x →
        MvPolynomial.eval x (alternant (d + 1) lam) /
          MvPolynomial.eval x (vandermonde (d + 1)) = MvPolynomial.eval x s) ∧
      s.IsSymmetric ∧
      s.IsHomogeneous (∑ j, lam j) ∧
      simplexIntegral d (fun t => MvPolynomial.eval t s) =
        (∑ α ∈ s.support, s.coeff α * ∏ i, ((α i).factorial : ℝ)) /
          ((d + ∑ j, lam j).factorial : ℝ) := by
  rcases vandermonde_dvd_of_vanish (d + 1) (alternant (d + 1) lam) (alternant_vanish lam) with ⟨s, hs⟩
  have heq : s * vandermonde (d + 1) = alternant (d + 1) lam := by rw [mul_comm, hs]
  have hv0 : vandermonde (d + 1) ≠ 0 := vandermonde_ne_zero (d + 1)
  have huniq : ∀ s', s' * vandermonde (d + 1) = alternant (d + 1) lam → s' = s := fun s' hs' =>
    mul_right_cancel₀ hv0 (hs'.trans heq.symm)
  have hsym : s.IsSymmetric := by
    intro σ
    apply huniq
    have h1 := congr_arg (MvPolynomial.rename σ) heq
    rw [map_mul, vandermonde_rename σ, alternant_rename lam σ] at h1
    have hsgn_ne : (Equiv.Perm.sign σ : MvPolynomial (Fin (d + 1)) ℝ) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have h2 : (Equiv.Perm.sign σ : MvPolynomial (Fin (d + 1)) ℝ) *
        (MvPolynomial.rename σ s * vandermonde (d + 1)) =
        (Equiv.Perm.sign σ : MvPolynomial (Fin (d + 1)) ℝ) * alternant (d + 1) lam := by
      calc _ = MvPolynomial.rename σ s * ((Equiv.Perm.sign σ : MvPolynomial (Fin (d + 1)) ℝ) * vandermonde (d + 1)) := by ring
        _ = _ := h1
    exact mul_left_cancel₀ hsgn_ne h2
  have hdeg_eq : ∑ j : Fin (d + 1), (d + 1 - 1 + lam j - j.val) =
      (∑ j : Fin (d + 1), (d + 1 - 1 - j.val)) + ∑ j : Fin (d + 1), lam j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.val ≤ d := Nat.lt_succ_iff.mp j.isLt
    omega
  have hhom : s.IsHomogeneous (∑ j, lam j) :=
    isHomogeneous_of_mul_hom hv0 (vandermonde_isHomogeneous (d + 1))
      (heq.symm ▸ hdeg_eq ▸ alternant_isHomogeneous lam)
  refine ⟨s, heq, huniq, ?_, hsym, hhom, ?_⟩
  · intro x hx
    have hne := eval_vandermonde_ne_zero hx
    rw [← heq, map_mul, mul_div_cancel_right₀ _ hne]
  · rw [poly_simplex d s, Finset.sum_div]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hsum : ∑ i, α i = ∑ j, lam j := by
      have hh := hhom (MvPolynomial.mem_support_iff.mp hα)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hh
    rw [hsum]

-- ============================================================
-- Part 3: Two-variable Schur polynomials and a → ∞ asymptotic
-- ============================================================

private lemma schurTwoVar_mul_vand (a b : ℕ) (hba : b ≤ a) :
    schurTwoVar a b * vandermonde 2 = alternant 2 ![a, b] := by
  have hv : vandermonde 2 = MvPolynomial.X 0 - MvPolynomial.X 1 := by
    unfold vandermonde; rw [Matrix.det_fin_two]; simp
  have ha : alternant 2 ![a, b] =
      MvPolynomial.X 0 ^ (a + 1) * MvPolynomial.X 1 ^ b -
      MvPolynomial.X 0 ^ b * MvPolynomial.X 1 ^ (a + 1) := by
    unfold alternant; rw [Matrix.det_fin_two]; simp; ring
  rw [hv, ha]; unfold schurTwoVar
  set m := a - b
  have hab : a = b + m := by omega
  rw [hab, Finset.sum_mul]
  have htel : ∀ k : ℕ,
      (∑ j ∈ Finset.range (k + 1),
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (b + k - j) * MvPolynomial.X 1 ^ (b + j) *
          (MvPolynomial.X 0 - MvPolynomial.X 1)) =
        MvPolynomial.X 0 ^ (b + k + 1) * MvPolynomial.X 1 ^ b -
        MvPolynomial.X 0 ^ b * MvPolynomial.X 1 ^ (b + k + 1) := by
    intro k
    induction k with
    | zero => simp; ring
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hrew : (∑ j ∈ Finset.range (k + 1),
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (b + (k + 1) - j) * MvPolynomial.X 1 ^ (b + j) *
            (MvPolynomial.X 0 - MvPolynomial.X 1)) =
          MvPolynomial.X 0 * ∑ j ∈ Finset.range (k + 1),
            MvPolynomial.X 0 ^ (b + k - j) * MvPolynomial.X 1 ^ (b + j) *
              (MvPolynomial.X 0 - MvPolynomial.X 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show b + (k + 1) - j = (b + k - j) + 1 by omega, pow_succ]; ring
      rw [hrew, ih, show b + (k + 1) - (k + 1) = b by omega]
      ring
  exact htel m


private lemma schurTwoVar_integrals (a b : ℕ) (hba : b ≤ a) :
    schurTwoVar a b * vandermonde 2 = alternant 2 ![a, b] ∧
    simplexIntegral 1 (fun t => MvPolynomial.eval t (schurTwoVar a b)) =
      (∑ k ∈ Finset.Icc b a, ((k.factorial * (a + b - k).factorial : ℕ) : ℝ)) /
        (((a + b + 1).factorial : ℕ) : ℝ) ∧
    simplexIntegral 1 (fun t => MvPolynomial.eval t (schurTwoVar a b)) =
      (1 / ((a + b + 1 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.Icc b a, (((a + b).choose k : ℕ) : ℝ)⁻¹ := by
  have hint1 : simplexIntegral 1 (fun t => MvPolynomial.eval t (schurTwoVar a b)) =
      (∑ k ∈ Finset.Icc b a, ((k.factorial * (a + b - k).factorial : ℕ) : ℝ)) /
        (((a + b + 1).factorial : ℕ) : ℝ) := by
    unfold simplexIntegral schurTwoVar
    simp_rw [map_sum, map_mul, map_pow, MvPolynomial.eval_X]
    rw [integral_finsetSum]
    · have hterm : ∀ j ∈ Finset.range (a - b + 1),
          ∫ u in simplexDomain 1,
            simplexEmbed 1 u 0 ^ (a - j) * simplexEmbed 1 u 1 ^ (b + j) =
          (((a - j).factorial * (b + j).factorial : ℕ) : ℝ) / (((a + b + 1).factorial : ℕ) : ℝ) := by
        intro j hj
        have hj' : j ≤ a - b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hd := dirichlet_simplex 1 ![a - j, b + j]
        unfold simplexIntegral at hd
        simpa [Fin.prod_univ_two, Fin.sum_univ_two, show 1 + ((a - j) + (b + j)) = a + b + 1 by omega] using hd
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      congr 1
      refine Finset.sum_bij (fun j _ => b + j) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' : j ≤ a - b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ h; omega
      · intro k hk
        have ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
        exact ⟨k - b, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        have hj' : j ≤ a - b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show a + b - (b + j) = a - j by omega, mul_comm]
    · intro j _
      exact (((continuous_apply 0).comp (continuous_simplexEmbed 1)).pow _ |>.mul
        (((continuous_apply 1).comp (continuous_simplexEmbed 1)).pow _)).continuousOn.integrableOn_compact
        (isCompact_simplexDomain 1)
  refine ⟨schurTwoVar_mul_vand a b hba, hint1, ?_⟩
  rw [hint1, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk2 : k ≤ a + b := by have := (Finset.mem_Icc.mp hk).2; omega
  have hch := Nat.choose_mul_factorial_mul_factorial hk2
  have hch_r : ((a + b).choose k : ℝ) * (k.factorial : ℝ) * ((a + b - k).factorial : ℝ) =
      ((a + b).factorial : ℝ) := by exact_mod_cast hch
  rw [Nat.factorial_succ (a + b)]
  push_cast
  have h1 : (a + b : ℝ) + 1 ≠ 0 := by positivity
  have h2 : ((a + b).factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((a + b).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk2).ne'
  rw [← hch_r]; field_simp

private lemma choose_le_of_between {N m k : ℕ} (hm : 2 * m ≤ N) (h1 : m ≤ k) (h2 : k ≤ N - m) :
    N.choose m ≤ N.choose k := by
  have hhalf : ∀ j : ℕ, m ≤ j → 2 * j ≤ N → N.choose m ≤ N.choose j := by
    intro j hmj hjN
    induction j with
    | zero =>
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmj
      subst hm0; exact le_rfl
    | succ j ih =>
      by_cases h : m ≤ j
      · refine (ih h (by omega)).trans ?_
        have hrec := Nat.choose_succ_right_eq N j
        have hle : N.choose j * (j + 1) ≤ N.choose j * (N - j) :=
          Nat.mul_le_mul_left _ (by omega)
        exact Nat.le_of_mul_le_mul_right (by linarith [hrec]) (Nat.succ_pos j)
      · have : m = j + 1 := by omega
        subst this; rfl
  by_cases hk : 2 * k ≤ N
  · exact hhalf k h1 hk
  · rw [← Nat.choose_symm (show k ≤ N by omega)]
    exact hhalf (N - k) (by omega) (by omega)

private lemma schurTwoVar_tendsto (b : ℕ) :
    Filter.Tendsto
      (fun a : ℕ =>
        (((a + b + 1 : ℕ) : ℝ) * (((a + b).choose b : ℕ) : ℝ)) *
          simplexIntegral 1 (fun t => MvPolynomial.eval t (schurTwoVar a b)))
      Filter.atTop (nhds 2) := by
  have hbound : Filter.Tendsto (fun a : ℕ =>
      (2 : ℝ) * (((b + 1 : ℕ) : ℝ) / (a : ℝ)) +
        (((b + 1) * (b + 2) : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun a : ℕ => ((b + 1 : ℕ) : ℝ) / (a : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun a : ℕ => (((b + 1) * (b + 2) : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_natCast_atTop_atTop.comp (Filter.tendsto_sub_atTop_nat 1)
    simpa using (tendsto_const_nhds.mul h1).add h2
  have hdiff : Filter.Tendsto (fun a : ℕ =>
      (((a + b + 1 : ℕ) : ℝ) * (((a + b).choose b : ℕ) : ℝ)) *
        simplexIntegral 1 (fun t => MvPolynomial.eval t (schurTwoVar a b)) - 2)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [Filter.eventually_ge_atTop (b + 4)] with a ha
    have hba : b ≤ a := by omega
    rw [(schurTwoVar_integrals a b hba).2.2]
    have hne : ((a + b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show (((a + b + 1 : ℕ) : ℝ) * (((a + b).choose b : ℕ) : ℝ)) *
          ((1 / ((a + b + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.Icc b a, (((a + b).choose k : ℕ) : ℝ)⁻¹) =
          ∑ k ∈ Finset.Icc b a, (((a + b).choose b : ℕ) : ℝ) / (((a + b).choose k : ℕ) : ℝ) by
        rw [← mul_assoc, mul_comm (((a + b + 1 : ℕ) : ℝ) * _), ← mul_assoc,
          show (1 / ((a + b + 1 : ℕ) : ℝ)) * ((a + b + 1 : ℕ) : ℝ) = 1 by field_simp, one_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [div_eq_mul_inv]]
    have hsplit : ∑ k ∈ Finset.Icc b a, (((a + b).choose b : ℕ) : ℝ) / (((a + b).choose k : ℕ) : ℝ) =
        2 + 2 * ((((a + b).choose b : ℕ) : ℝ) / (((a + b).choose (b + 1) : ℕ) : ℝ)) +
          ∑ k ∈ Finset.Icc (b + 2) (a - 2),
            (((a + b).choose b : ℕ) : ℝ) / (((a + b).choose k : ℕ) : ℝ) := by
      have h1 : Finset.Icc b a = insert b (insert a (insert (b + 1) (insert (a - 1) (Finset.Icc (b + 2) (a - 2))))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hna : b ∉ insert a (insert (b + 1) (insert (a - 1) (Finset.Icc (b + 2) (a - 2)))) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnb : a ∉ insert (b + 1) (insert (a - 1) (Finset.Icc (b + 2) (a - 2))) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnc : b + 1 ∉ insert (a - 1) (Finset.Icc (b + 2) (a - 2)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnd : a - 1 ∉ Finset.Icc (b + 2) (a - 2) := by
        simp only [Finset.mem_Icc]; omega
      rw [h1, Finset.sum_insert hna, Finset.sum_insert hnb, Finset.sum_insert hnc, Finset.sum_insert hnd]
      have hcb : ((a + b).choose b : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
      have hca : (a + b).choose a = (a + b).choose b := by
        rw [← Nat.choose_symm (by omega), show a + b - a = b by omega]
      have hca1 : (a + b).choose (a - 1) = (a + b).choose (b + 1) := by
        rw [← Nat.choose_symm (by omega), show a + b - (a - 1) = b + 1 by omega]
      rw [hca, hca1, div_self hcb]; ring
    rw [hsplit, add_assoc, add_sub_cancel_left]
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))]
    have hrat1 : (((a + b).choose b : ℕ) : ℝ) / (((a + b).choose (b + 1) : ℕ) : ℝ) =
        ((b + 1 : ℕ) : ℝ) / (a : ℝ) := by
      have hrec := Nat.choose_succ_right_eq (a + b) b
      rw [show a + b - b = a by omega] at hrec
      have hrec_r : (((a + b).choose (b + 1) : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) =
          (((a + b).choose b : ℕ) : ℝ) * (a : ℝ) := by exact_mod_cast hrec
      have h1 : (((a + b).choose (b + 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
      have h2 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
      field_simp; linarith
    have hrat2 : (((a + b).choose b : ℕ) : ℝ) / (((a + b).choose (b + 2) : ℕ) : ℝ) =
        (((b + 1) * (b + 2) : ℕ) : ℝ) / ((a : ℝ) * ((a - 1 : ℕ) : ℝ)) := by
      have hr1 := Nat.choose_succ_right_eq (a + b) b
      have hr2 := Nat.choose_succ_right_eq (a + b) (b + 1)
      rw [show a + b - b = a by omega] at hr1
      rw [show a + b - (b + 1) = a - 1 by omega] at hr2
      have h1r : (((a + b).choose (b + 1) : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) =
          (((a + b).choose b : ℕ) : ℝ) * (a : ℝ) := by exact_mod_cast hr1
      have h2r : (((a + b).choose (b + 2) : ℕ) : ℝ) * ((b + 2 : ℕ) : ℝ) =
          (((a + b).choose (b + 1) : ℕ) : ℝ) * ((a - 1 : ℕ) : ℝ) := by exact_mod_cast hr2
      have hc2 : (((a + b).choose (b + 2) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
      have h1a : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
      have h2a : ((a - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : a - 1 ≠ 0)
      field_simp; push_cast at h1r h2r ⊢; nlinarith [h1r, h2r]
    rw [hrat1]
    have hmid : ∑ k ∈ Finset.Icc (b + 2) (a - 2),
          (((a + b).choose b : ℕ) : ℝ) / (((a + b).choose k : ℕ) : ℝ) ≤
        (((b + 1) * (b + 2) : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ) := by
      calc ∑ k ∈ Finset.Icc (b + 2) (a - 2),
              (((a + b).choose b : ℕ) : ℝ) / (((a + b).choose k : ℕ) : ℝ)
          ≤ ∑ _k ∈ Finset.Icc (b + 2) (a - 2),
              (((a + b).choose b : ℕ) : ℝ) / (((a + b).choose (b + 2) : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
            refine div_le_div_of_nonneg_left (by positivity)
              (by exact_mod_cast Nat.choose_pos (by omega)) ?_
            exact_mod_cast choose_le_of_between (by omega) hk1 (by omega)
        _ = ((Finset.Icc (b + 2) (a - 2)).card : ℝ) *
              ((((a + b).choose b : ℕ) : ℝ) / (((a + b).choose (b + 2) : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (a : ℝ) * ((((b + 1) * (b + 2) : ℕ) : ℝ) / ((a : ℝ) * ((a - 1 : ℕ) : ℝ))) := by
            rw [hrat2]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Nat.card_Icc]; exact_mod_cast (by omega : a - 2 + 1 - (b + 2) ≤ a)
        _ = (((b + 1) * (b + 2) : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ) := by
            have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
            field_simp
    linarith
  simpa using hdiff.add_const (2 : ℝ)

-- ============================================================
-- Part 4: Elementary symmetric Schur family λ = (1^k)
-- ============================================================

private lemma esymm_mul_vand (d k : ℕ) (hk : k ≤ d + 1) :
    MvPolynomial.esymm (Fin (d + 1)) ℝ k * vandermonde (d + 1) =
      alternant (d + 1) (fun j => if j.val < k then 1 else 0) := by
  let R := MvPolynomial (Fin (d + 1)) ℝ
  let M : Matrix (Fin (d + 2)) (Fin (d + 2)) (Polynomial R) := Matrix.of fun i j =>
    Fin.lastCases (motive := fun _ => Polynomial R)
      ((-Polynomial.X : Polynomial R) ^ (d + 1 - j.val))
      (fun i' => Polynomial.C ((MvPolynomial.X i' : R) ^ (d + 1 - j.val))) i
  have hdet_prod : M.det =
      (∏ i : Fin (d + 1), (Polynomial.C (MvPolynomial.X i : R) + Polynomial.X)) *
        Polynomial.C (vandermonde (d + 1)) := by
    let ev : MvPolynomial (Fin (d + 2)) ℝ →ₐ[ℝ] Polynomial R :=
      MvPolynomial.aeval (Fin.snoc (fun i : Fin (d + 1) => Polynomial.C (MvPolynomial.X i : R)) (-Polynomial.X))
    have hMe : ev (vandermonde (d + 2)) = M.det := by
      unfold vandermonde
      rw [show ev _ = _ from RingHom.map_det ev.toRingHom _]
      congr 1; ext i j
      simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        AlgHom.coe_toRingHom, map_pow, MvPolynomial.aeval_X, ev]
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro i'; simp [map_pow]
    rw [← hMe, vandermonde_eq_prod (d + 2)]
    simp only [map_prod, map_sub, MvPolynomial.aeval_X, ev]
    have hsplit : (∏ i : Fin (d + 2), ∏ j ∈ Finset.Ioi i,
          (Fin.snoc (α := fun _ => Polynomial R) (fun r : Fin (d + 1) => Polynomial.C (MvPolynomial.X r : R)) (-Polynomial.X) i -
            Fin.snoc (α := fun _ => Polynomial R) (fun r : Fin (d + 1) => Polynomial.C (MvPolynomial.X r : R)) (-Polynomial.X) j)) =
        (∏ i : Fin (d + 1), ∏ j ∈ Finset.Ioi i,
          (Polynomial.C (MvPolynomial.X i : R) - Polynomial.C (MvPolynomial.X j : R))) *
        (∏ i : Fin (d + 1), (Polynomial.C (MvPolynomial.X i : R) + Polynomial.X)) := by
      rw [Fin.prod_univ_castSucc]
      have hIoi_last : Finset.Ioi (Fin.last (d + 1)) = ∅ := by
        ext j; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false]; exact not_lt.mpr (Fin.le_last j)
      simp only [hIoi_last, Finset.prod_empty, mul_one]
      have hterm : ∀ i : Fin (d + 1),
          ∏ j ∈ Finset.Ioi i.castSucc,
            (Fin.snoc (α := fun _ => Polynomial R) (fun r : Fin (d + 1) => Polynomial.C (MvPolynomial.X r : R)) (-Polynomial.X) i.castSucc -
              Fin.snoc (α := fun _ => Polynomial R) (fun r : Fin (d + 1) => Polynomial.C (MvPolynomial.X r : R)) (-Polynomial.X) j) =
          (∏ j ∈ Finset.Ioi i, (Polynomial.C (MvPolynomial.X i) - Polynomial.C (MvPolynomial.X j))) *
            (Polynomial.C (MvPolynomial.X i) + Polynomial.X) := by
        intro i
        have hmem_last : Fin.last (d + 1) ∈ Finset.Ioi i.castSucc :=
          Finset.mem_Ioi.mpr (Fin.castSucc_lt_last i)
        rw [← Finset.mul_prod_erase _ _ hmem_last, mul_comm]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, sub_neg_eq_add]
        congr 1
        refine Finset.prod_bij (fun j hj => Fin.castPred j (Finset.mem_erase.mp hj).1) ?_ ?_ ?_ ?_
        · intro j hj
          have hlt := Finset.mem_Ioi.mp (Finset.mem_erase.mp hj).2
          exact Finset.mem_Ioi.mpr (by
            rwa [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred])
        · intro j₁ h₁ j₂ h₂ heq
          rw [← Fin.castSucc_castPred j₁ (Finset.mem_erase.mp h₁).1,
            ← Fin.castSucc_castPred j₂ (Finset.mem_erase.mp h₂).1, heq]
        · intro j hj
          exact ⟨j.castSucc, Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last j).ne,
            Finset.mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_Ioi.mp hj))⟩,
            by simp⟩
        · intro j hj
          conv_lhs => rw [← Fin.castSucc_castPred j (Finset.mem_erase.mp hj).1]
          simp only [Fin.snoc_castSucc]
      simp_rw [hterm, Finset.prod_mul_distrib]
    rw [hsplit, mul_comm, vandermonde_eq_prod (d + 1)]
    congr 1; simp [map_prod, map_sub]
  have hdet_cof : M.det =
      ∑ j : Fin (d + 2),
        Polynomial.C (alternant (d + 1) (fun c => if c.val < j.val then 1 else 0)) *
          Polynomial.X ^ (d + 1 - j.val) := by
    rw [Matrix.det_succ_row M (Fin.last (d + 1))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : (M.submatrix (Fin.last (d + 1)).succAbove j.succAbove).det =
        Polynomial.C (alternant (d + 1) (fun c => if c.val < j.val then 1 else 0)) := by
      unfold alternant
      rw [RingHom.map_det Polynomial.C]
      congr 1; ext i c
      simp only [M, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last,
        Fin.lastCases_castSucc, RingHom.mapMatrix_apply, Matrix.map_apply, map_pow]
      have hexp : d + 1 - (j.succAbove c).val =
          d + 1 - 1 + (if c.val < j.val then 1 else 0) - c.val := by
        have h1 : c.val < d + 1 := c.isLt
        have h2 : j.val < d + 2 := j.isLt
        by_cases hcj : c.val < j.val
        · have hs : (j.succAbove c).val = c.val := by simp [Fin.succAbove, Fin.lt_def, hcj]
          rw [if_pos hcj, hs]; omega
        · have hs : (j.succAbove c).val = c.val + 1 := by
            have : ¬ c.castSucc < j := by simp [Fin.lt_def, hcj]
            simp [Fin.succAbove, this]
          rw [if_neg hcj, hs]; omega
      rw [hexp]
    simp only [M, Matrix.of_apply, Fin.lastCases_last, hsub]
    have hsign : (-1 : Polynomial R) ^ ((Fin.last (d + 1)).val + j.val) * (-Polynomial.X) ^ (d + 1 - j.val) =
        Polynomial.X ^ (d + 1 - j.val) := by
      rw [neg_eq_neg_one_mul (Polynomial.X : Polynomial R), mul_pow, ← mul_assoc, ← pow_add]
      have heven : Even ((Fin.last (d + 1)).val + j.val + (d + 1 - j.val)) := by
        refine ⟨d + 1, ?_⟩
        have hj : j.val ≤ d + 1 := Nat.lt_succ_iff.mp j.isLt
        simp only [Fin.val_last]; omega
      have hpow1 : (-1 : Polynomial R) ^ ((Fin.last (d + 1)).val + j.val + (d + 1 - j.val)) = 1 := by
        rcases heven with ⟨k, hk⟩
        rw [hk, ← two_mul, pow_mul]
        norm_num
      rw [hpow1, one_mul]
    calc (-1 : Polynomial R) ^ ((Fin.last (d + 1)).val + j.val) * (-Polynomial.X) ^ (d + 1 - j.val) *
            Polynomial.C (alternant (d + 1) fun c => if c.val < j.val then 1 else 0)
        = Polynomial.X ^ (d + 1 - j.val) *
            Polynomial.C (alternant (d + 1) fun c => if c.val < j.val then 1 else 0) := by rw [hsign]
      _ = _ := mul_comm _ _
  have hprod_esymm : (∏ i : Fin (d + 1), (Polynomial.C (MvPolynomial.X i : R) + Polynomial.X)) =
      ∑ j : Fin (d + 2), Polynomial.C (MvPolynomial.esymm (Fin (d + 1)) ℝ j.val) *
        Polynomial.X ^ (d + 1 - j.val) := by
    have hp := Multiset.prod_X_add_C_eq_sum_esymm (Finset.univ.val.map (fun i : Fin (d + 1) => (MvPolynomial.X i : R)))
    have hcard : (Finset.univ.val.map (fun i : Fin (d + 1) => (MvPolynomial.X i : R))).card = d + 1 := by simp
    rw [hcard] at hp
    have hlhs : ((Finset.univ.val.map (fun i : Fin (d + 1) => (MvPolynomial.X i : R))).map
          (fun a => Polynomial.X + Polynomial.C a)).prod =
        ∏ i : Fin (d + 1), (Polynomial.C (MvPolynomial.X i) + Polynomial.X) := by
      rw [Finset.prod_eq_multiset_prod]
      simp only [Multiset.map_map, Function.comp_def, add_comm]
    rw [← hlhs, hp]
    rw [Fin.sum_univ_eq_sum_range (f := fun j => Polynomial.C (MvPolynomial.esymm (Fin (d + 1)) ℝ j) * Polynomial.X ^ (d + 1 - j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he := congr_fun (MvPolynomial.esymm_eq_multiset_esymm (Fin (d + 1)) ℝ) j
    rw [show (Finset.univ.val.map (fun i : Fin (d + 1) => (MvPolynomial.X i : R))).esymm j =
        MvPolynomial.esymm (Fin (d + 1)) ℝ j from he.symm]
  rw [hdet_prod, hprod_esymm, Finset.sum_mul] at hdet_cof
  have hc := congr_arg (fun f => f.coeff (d + 1 - k)) hdet_cof
  simp only [Polynomial.finsetSum_coeff, mul_assoc,
    Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow] at hc
  let kf : Fin (d + 2) := ⟨k, Nat.lt_succ_of_le hk⟩
  rw [Finset.sum_eq_single kf, Finset.sum_eq_single kf] at hc
  · simp only [kf, ↓reduceIte, one_mul, mul_one] at hc; exact hc
  · intro j _ hj; have : d + 1 - k ≠ d + 1 - j.val := by
      have h1 : j.val ≤ d + 1 := Nat.lt_succ_iff.mp j.isLt
      have h2 : j.val ≠ k := fun h => hj (Fin.ext h)
      omega
    simp [this]
  · intro h; exact absurd (Finset.mem_univ kf) h
  · intro j _ hj; have : d + 1 - k ≠ d + 1 - j.val := by
      have h1 : j.val ≤ d + 1 := Nat.lt_succ_iff.mp j.isLt
      have h2 : j.val ≠ k := fun h => hj (Fin.ext h)
      omega
    simp [this]
  · intro h; exact absurd (Finset.mem_univ kf) h

private lemma esymm_simplex (d k : ℕ) (hk : k ≤ d + 1) :
    MvPolynomial.esymm (Fin (d + 1)) ℝ k * vandermonde (d + 1) =
      alternant (d + 1) (fun j => if j.val < k then 1 else 0) ∧
    simplexIntegral d (fun t => MvPolynomial.eval t (MvPolynomial.esymm (Fin (d + 1)) ℝ k)) =
      (((d + 1).choose k : ℕ) : ℝ) / (((d + k).factorial : ℕ) : ℝ) := by
  refine ⟨esymm_mul_vand d k hk, ?_⟩
  unfold simplexIntegral
  have hev : ∀ t : Fin (d + 1) → ℝ,
      MvPolynomial.eval t (MvPolynomial.esymm (Fin (d + 1)) ℝ k) =
        ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin (d + 1))), ∏ i ∈ s, t i := fun t => by
    rw [MvPolynomial.esymm_eq_sum_subtype]
    simp only [map_sum, map_prod, MvPolynomial.eval_X]
    exact Finset.sum_bij (fun (s : {s : Finset (Fin (d + 1)) // s.card = k}) _ => s.1)
      (fun s _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun s hs => ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  simp_rw [hev]
  rw [integral_finsetSum]
  · have hterm : ∀ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin (d + 1))),
        ∫ u in simplexDomain d, ∏ i ∈ s, simplexEmbed d u i =
          1 / (((d + k).factorial : ℕ) : ℝ) := by
      intro s hs
      let α : Fin (d + 1) → ℕ := fun i => if i ∈ s then 1 else 0
      have hprod : ∀ t : Fin (d + 1) → ℝ, ∏ i ∈ s, t i = ∏ i : Fin (d + 1), t i ^ α i := fun t => by
        symm
        rw [← Finset.prod_subset (Finset.subset_univ s)]
        · refine Finset.prod_congr rfl fun i hi => by simp [α, hi]
        · intro i _ hi; simp [α, hi]
      have hfac : ∏ i : Fin (d + 1), ((α i).factorial : ℝ) = 1 :=
        Finset.prod_eq_one fun i _ => by simp only [α]; split_ifs <;> simp
      have hsum : ∑ i : Fin (d + 1), α i = k := by
        simp only [α, Finset.sum_boole, Nat.cast_id]
        have : (Finset.univ.filter fun i => i ∈ s) = s := by ext i; simp
        rw [this, (Finset.mem_powersetCard.mp hs).2]
      have hd := dirichlet_simplex d α
      unfold simplexIntegral at hd
      simp_rw [hprod, hd, hfac, hsum]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  · intro s _
    exact (continuous_finsetProd s fun i _ => (continuous_apply i).comp (continuous_simplexEmbed d)).continuousOn.integrableOn_compact
      (isCompact_simplexDomain d)

private lemma choose_div_pow_tendsto (k : ℕ) :
    Filter.Tendsto (fun m : ℕ => ((m.choose k : ℕ) : ℝ) / ((m : ℝ) ^ k))
      Filter.atTop (nhds ((k.factorial : ℝ)⁻¹)) := by
  have hprod_t : Filter.Tendsto (fun m : ℕ => ∏ j ∈ Finset.range k, ((m - j : ℕ) : ℝ) / (m : ℝ))
      Filter.atTop (nhds 1) := by
    have h1 : ∀ j ∈ Finset.range k,
        Filter.Tendsto (fun m : ℕ => ((m - j : ℕ) : ℝ) / (m : ℝ)) Filter.atTop (nhds 1) := by
      intro j _
      have hev : (fun m : ℕ => ((m - j : ℕ) : ℝ) / (m : ℝ)) =ᶠ[Filter.atTop]
          fun m : ℕ => 1 - (j : ℝ) / (m : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop (max j 1)] with m hm
        have hmj : j ≤ m := le_trans (le_max_left _ _) hm
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
        rw [Nat.cast_sub hmj]; field_simp
      refine Filter.Tendsto.congr' hev.symm ?_
      have h0 : Filter.Tendsto (fun m : ℕ => (j : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    simpa using tendsto_finsetProd (Finset.range k) h1
  have heq : (fun m : ℕ => ((m.choose k : ℕ) : ℝ) / ((m : ℝ) ^ k)) =
      fun m : ℕ => (k.factorial : ℝ)⁻¹ * ∏ j ∈ Finset.range k, ((m - j : ℕ) : ℝ) / (m : ℝ) := by
    ext m
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    have hdesc : (m.choose k : ℕ) * k.factorial = ∏ j ∈ Finset.range k, (m - j) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have hdesc_r : ((m.choose k : ℕ) : ℝ) * (k.factorial : ℝ) =
        ∏ j ∈ Finset.range k, ((m - j : ℕ) : ℝ) := by exact_mod_cast hdesc
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    rw [← hdesc_r]; field_simp
  rw [heq]
  simpa using tendsto_const_nhds.mul hprod_t

private lemma esymm_tendsto (k : ℕ) :
    Filter.Tendsto
      (fun d : ℕ =>
        (((d + k).factorial : ℕ) : ℝ) *
          simplexIntegral d (fun t => MvPolynomial.eval t (MvPolynomial.esymm (Fin (d + 1)) ℝ k)) /
          (((d + 1 : ℕ) : ℝ) ^ k))
      Filter.atTop (nhds ((k.factorial : ℝ)⁻¹)) := by
  have hev : (fun d : ℕ =>
        (((d + k).factorial : ℕ) : ℝ) *
          simplexIntegral d (fun t => MvPolynomial.eval t (MvPolynomial.esymm (Fin (d + 1)) ℝ k)) /
          (((d + 1 : ℕ) : ℝ) ^ k)) =ᶠ[Filter.atTop]
      fun d : ℕ => (((d + 1).choose k : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) ^ k) := by
    filter_upwards [Filter.eventually_ge_atTop k] with d hd
    rw [(esymm_simplex d k (by omega)).2]
    have hne : (((d + k).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hne]
  exact Filter.Tendsto.congr' hev.symm
    ((choose_div_pow_tendsto k).comp (Filter.tendsto_add_atTop_nat 1))

-- ============================================================
-- Part 5: Complete homogeneous Schur family λ = (n)
-- ============================================================

private lemma hPoly_coeff_eq_one (m n : ℕ) :
    (hPoly m n).support.card =
      ((Fintype.piFinset fun _ : Fin m => Finset.range (n + 1)).filter
        (fun α => ∑ i, α i = n)).card ∧
    ∀ α ∈ (hPoly m n).support, (hPoly m n).coeff α = 1 ∧ ∑ i, α i = n := by
  let S := (Fintype.piFinset fun _ : Fin m => Finset.range (n + 1)).filter (fun α => ∑ i, α i = n)
  have hmon : ∀ α : Fin m → ℕ,
      ∏ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) ^ (α i) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (1 : ℝ) := fun α => by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
    · rfl
    · intro i _; rw [pow_zero]
  have hdef : hPoly m n = ∑ α ∈ S, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (1 : ℝ) := by
    unfold hPoly; simp_rw [hmon]; rfl
  have hcoeff : ∀ β : Fin m →₀ ℕ,
      (hPoly m n).coeff β = if (fun i => β i) ∈ S then 1 else 0 := fun β => by
    rw [hdef, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hβ : (fun i => β i) ∈ S
    · rw [if_pos hβ, Finset.sum_eq_single (fun i => β i)]
      · simp
      · intro α _ hne
        have : Finsupp.equivFunOnFinite.symm α ≠ β := fun h => hne (by ext i; simpa using congr_arg (fun f => f i) h)
        simp [this]
      · intro h; exact absurd hβ h
    · rw [if_neg hβ]
      refine Finset.sum_eq_zero fun α hα => ?_
      have : Finsupp.equivFunOnFinite.symm α ≠ β := fun h => hβ (by
        have : (fun i => β i) = α := by ext i; simpa using (congr_arg (fun f => f i) h).symm
        rwa [this])
      simp [this]
  have hsupp : (hPoly m n).support = S.image Finsupp.equivFunOnFinite.symm := by
    ext β
    simp only [MvPolynomial.mem_support_iff, hcoeff, Finset.mem_image]
    constructor
    · intro h
      split_ifs at h with hβ
      · exact ⟨fun i => β i, hβ, by ext i; simp⟩
      · exact absurd rfl h
    · rintro ⟨α, hα, rfl⟩
      have : (fun i => (Finsupp.equivFunOnFinite.symm α) i) = α := rfl
      simp [this, hα]
  refine ⟨?_, ?_⟩
  · rw [hsupp, Finset.card_image_of_injective _ Finsupp.equivFunOnFinite.symm.injective]
  · intro β hβ
    have hmem : (fun i => β i) ∈ S := by
      rw [MvPolynomial.mem_support_iff, hcoeff] at hβ
      by_contra hn; simp [hn] at hβ
    exact ⟨by simp [hcoeff, hmem], (Finset.mem_filter.mp hmem).2⟩

private lemma hPoly_eval_eq_sum (m n : ℕ) (x : Fin m → ℝ) :
    MvPolynomial.eval x (hPoly m n) =
      ∑ α ∈ (Fintype.piFinset fun _ : Fin m => Finset.range (n + 1)).filter
          (fun α => ∑ i, α i = n),
        ∏ i : Fin m, x i ^ (α i) := by
  unfold hPoly; simp [map_sum, map_prod, map_pow]

private lemma powerSeries_geom_mul (a : ℝ) :
    (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun k => a ^ k) = 1 := by
  ext k
  cases k with
  | zero => simp [sub_mul, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ k =>
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
      if_neg (Nat.succ_ne_zero k), pow_succ', sub_self]

-- Clean proof of prod_geom_coeff via Finset.sum_sigma'
private lemma hPoly_eval_succ (m n : ℕ) (x : Fin (m + 1) → ℝ) :
    MvPolynomial.eval x (hPoly (m + 1) n) =
      ∑ a ∈ Finset.range (n + 1), x 0 ^ a * MvPolynomial.eval (fun j => x j.succ) (hPoly m (n - a)) := by
  simp_rw [hPoly_eval_eq_sum, Finset.mul_sum]
  trans ∑ p ∈ (Finset.range (n + 1)).sigma
      (fun a => (Fintype.piFinset fun _ : Fin m => Finset.range (n - a + 1)).filter
        (fun β => ∑ j, β j = n - a)),
      x 0 ^ p.1 * ∏ j : Fin m, x j.succ ^ p.2 j
  swap
  · exact Finset.sum_sigma (Finset.range (n + 1))
      (fun a => (Fintype.piFinset fun _ : Fin m => Finset.range (n - a + 1)).filter
        (fun β => ∑ j, β j = n - a))
      (fun p => x 0 ^ p.1 * ∏ j : Fin m, x j.succ ^ p.2 j)
  refine Finset.sum_bij (fun α _ => ⟨α 0, fun j : Fin m => α j.succ⟩) ?_ ?_ ?_ ?_
  · intro α hα
    have ⟨_, hs⟩ := Finset.mem_filter.mp hα
    rw [Fin.sum_univ_succ] at hs
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_filter.mpr ⟨?_, by dsimp only; omega⟩⟩
    exact Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr (by
      have := Finset.single_le_sum (fun r _ => Nat.zero_le (α r.succ)) (Finset.mem_univ j)
      dsimp only; omega)
  · intro α₁ _ α₂ _ heq
    have h0 : α₁ 0 = α₂ 0 := congr_arg Sigma.fst heq
    have hrest : (fun j : Fin m => α₁ j.succ) = fun j : Fin m => α₂ j.succ :=
      eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    ext i; refine Fin.cases h0 (fun j => congr_fun hrest j) i
  · intro ⟨a, β⟩ hp
    have ⟨ha, hβ⟩ := Finset.mem_sigma.mp hp
    have hβs : ∑ j : Fin m, β j = n - a := (Finset.mem_filter.mp hβ).2
    have ha' : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    refine ⟨Fin.cons a β, Finset.mem_filter.mpr ⟨?_, ?_⟩,
      Sigma.ext rfl (heq_of_eq (funext fun j => by simp))⟩
    · exact Fintype.mem_piFinset.mpr fun i => Fin.cases (Finset.mem_range.mpr (by simp; omega))
        (fun j => Finset.mem_range.mpr (by
          have hj := Finset.single_le_sum (fun r _ => Nat.zero_le (β r)) (Finset.mem_univ j)
          simp only [Fin.cons_succ]; omega)) i
    · rw [Fin.sum_univ_succ]; simp [hβs]; omega
  · intro α _; exact Fin.prod_univ_succ (fun i : Fin (m + 1) => x i ^ α i)

private lemma prod_geom_coeff {m : ℕ} (x : Fin m → ℝ) (n : ℕ) :
    PowerSeries.coeff n (∏ i : Fin m, PowerSeries.mk fun k => x i ^ k) =
      MvPolynomial.eval x (hPoly m n) := by
  induction m generalizing n with
  | zero =>
    rw [hPoly_eval_eq_sum]
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_one]
      have hS : (Fintype.piFinset fun _ : Fin 0 => Finset.range (0 + 1)).filter
          (fun α => ∑ i ∈ (∅ : Finset (Fin 0)), α i = 0) = {Fin.elim0} := by
        ext α; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Finset.sum_empty, and_true, Finset.mem_singleton]
        exact iff_of_true (fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)
      rw [hS]; simp
    | succ n =>
      rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero _)]
      have hS : (Fintype.piFinset fun _ : Fin 0 => Finset.range (n + 1 + 1)).filter
          (fun α => ∑ i ∈ (∅ : Finset (Fin 0)), α i = n + 1) = ∅ := by
        ext α; simp
      rw [hS]; simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      hPoly_eval_succ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [PowerSeries.coeff_mk, ih (fun j => x j.succ) (n - a)]

private lemma hPoly_eval_inj_nonzero {d n : ℕ} {x : Fin (d + 1) → ℝ}
    (hx : Function.Injective x) (hnz : ∀ i, x i ≠ 0) :
    MvPolynomial.eval x (hPoly (d + 1) n) * MvPolynomial.eval x (vandermonde (d + 1)) =
      MvPolynomial.eval x (alternant (d + 1) (fun j => if j.val = 0 then n else 0)) := by
  let m := d + 1
  let c : Fin m → ℝ := fun i => x i ^ d / ∏ j ∈ Finset.univ.erase i, (x i - x j)
  let Q : Polynomial ℝ :=
    ∑ i : Fin m, Polynomial.C (c i) * ∏ j ∈ Finset.univ.erase i, (1 - Polynomial.C (x j) * Polynomial.X)
  have hQ_eq : Q = 1 := by
    have hdeg : (Q - 1).natDegree ≤ d := by
      refine (Polynomial.natDegree_sub_le Q 1).trans (max_le ?_ (by simp))
      refine Polynomial.natDegree_sum_le _ _ |>.trans (Finset.sup_le fun i _ => ?_)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have hcard : (Finset.univ.erase i).card = d := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
      calc ∑ j ∈ Finset.univ.erase i, (1 - Polynomial.C (x j) * Polynomial.X).natDegree
          ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
              ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
        _ = d := by simp [hcard]
    have hroots : ∀ k : Fin m, (Q - 1).eval (x k)⁻¹ = 0 := by
      intro k
      simp only [Polynomial.eval_sub, Polynomial.eval_one, sub_eq_zero, Q, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_one, Polynomial.eval_X]
      rw [Finset.sum_eq_single k]
      · have hprod_k : ∏ j ∈ Finset.univ.erase k, (1 - x j * (x k)⁻¹) =
            (∏ j ∈ Finset.univ.erase k, (x k - x j)) / x k ^ d := by
          have hcard : (Finset.univ.erase k).card = d := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]; omega
          rw [show x k ^ d = ∏ _j ∈ Finset.univ.erase k, x k by rw [Finset.prod_const, hcard],
            ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          have := hnz k; field_simp
        rw [hprod_k]
        have hden : ∏ j ∈ Finset.univ.erase k, (x k - x j) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hx.ne (Finset.mem_erase.mp hj).1.symm)
        have hxk : x k ^ d ≠ 0 := pow_ne_zero d (hnz k)
        simp only [c]; field_simp
      · intro i _ hik
        have hki : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
        have hz : ∏ j ∈ Finset.univ.erase i, (1 - x j * (x k)⁻¹) = 0 :=
          Finset.prod_eq_zero hki (by rw [mul_inv_cancel₀ (hnz k), sub_self])
        rw [hz, mul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    by_contra hne
    have hne' : Q - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hcard_roots : (Finset.univ.image fun k : Fin m => (x k)⁻¹).card = m := by
      have hinj : Function.Injective (fun k : Fin m => (x k)⁻¹) := inv_injective.comp hx
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hlt := (Polynomial.card_roots' (Q - 1)).trans hdeg
    have hle' : m ≤ (Q - 1).roots.card := by
      have hsub : (Finset.univ.image fun k : Fin m => (x k)⁻¹).val ≤ (Q - 1).roots := by
        rw [Multiset.le_iff_count]
        intro r
        by_cases hr : r ∈ Finset.univ.image fun k : Fin m => (x k)⁻¹
        · rw [Multiset.count_eq_one_of_mem (Finset.nodup _) hr]
          rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
          exact Nat.succ_le_of_lt (Multiset.count_pos.mpr ((Polynomial.mem_roots hne').mpr (hroots k)))
        · rw [Multiset.count_eq_zero_of_notMem hr]; exact Nat.zero_le _
      rw [← hcard_roots]
      exact Multiset.card_le_card hsub
    omega
  -- Map Q = 1 to PowerSeries ℝ and multiply by ∏ geomSeries (x j)
  have hps : ∑ i : Fin m, PowerSeries.C (c i) * PowerSeries.mk (fun k => x i ^ k) =
      ∏ j : Fin m, PowerSeries.mk (fun k => x j ^ k) := by
    have hmap := congr_arg (Polynomial.coeToPowerSeries.ringHom (R := ℝ)) hQ_eq
    simp only [Q, map_sum, map_mul, map_prod, map_sub, map_one,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] at hmap
    have hmul := congr_arg (fun f => f * ∏ j : Fin m, PowerSeries.mk (fun k => x j ^ k)) hmap
    simp only [one_mul, Finset.sum_mul] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun j => PowerSeries.mk (fun k => x j ^ k)) (Finset.mem_univ i)]
    have hcancel : (∏ j ∈ Finset.univ.erase i, (1 - PowerSeries.C (x j) * PowerSeries.X)) *
        (∏ j ∈ Finset.univ.erase i, PowerSeries.mk (fun k => x j ^ k)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ => powerSeries_geom_mul (x j)
    rw [mul_assoc, ← mul_assoc (∏ j ∈ Finset.univ.erase i, (1 - PowerSeries.C (x j) * PowerSeries.X)),
      mul_comm (∏ j ∈ Finset.univ.erase i, (1 - PowerSeries.C (x j) * PowerSeries.X)),
      mul_assoc (PowerSeries.mk fun k => x i ^ k), hcancel, mul_one]
  have hlag : MvPolynomial.eval x (hPoly m n) = ∑ i : Fin m, c i * x i ^ n := by
    have hc := congr_arg (PowerSeries.coeff n) hps
    rw [prod_geom_coeff x n, map_sum] at hc
    simp_rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk] at hc
    exact hc.symm
  rw [hlag, Finset.sum_mul]
  -- Expand alternant along column 0
  unfold alternant
  rw [RingHom.map_det (MvPolynomial.eval x), Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hminor : (((MvPolynomial.eval x).mapMatrix
      (Matrix.of fun r s : Fin m => MvPolynomial.X r ^ (d + (if s.val = 0 then n else 0) - s.val))).submatrix
      i.succAbove Fin.succ).det =
      ∏ a ∈ Finset.univ.erase i, ∏ b ∈ (Finset.univ.erase i).filter (a < ·), (x a - x b) := by
    have heq : (((MvPolynomial.eval x).mapMatrix
        (Matrix.of fun r s : Fin m => MvPolynomial.X r ^ (d + (if s.val = 0 then n else 0) - s.val))).submatrix
        i.succAbove Fin.succ) =
        (Matrix.of fun r s : Fin d => (x (i.succAbove r)) ^ (d - 1 - s.val)) := by
      ext r s
      simp only [Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        map_pow, MvPolynomial.eval_X, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, add_zero]
      congr 1; omega
    rw [heq]
    have hv := congr_arg (MvPolynomial.eval (fun r : Fin d => x (i.succAbove r))) (vandermonde_eq_prod d)
    unfold vandermonde at hv
    rw [RingHom.map_det] at hv
    have hv_l : (MvPolynomial.eval (fun r : Fin d => x (i.succAbove r))).mapMatrix
        (Matrix.of fun r s : Fin d => MvPolynomial.X r ^ (d - 1 - s.val)) =
        Matrix.of fun r s : Fin d => (x (i.succAbove r)) ^ (d - 1 - s.val) := by
      ext r s; simp
    rw [hv_l] at hv
    rw [hv]; simp only [map_prod, map_sub, MvPolynomial.eval_X]
    refine Finset.prod_bij (fun r _ => i.succAbove r) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne i r, Finset.mem_univ _⟩
    · intro _ _ _ _ h; exact Fin.succAbove_right_injective h
    · intro a ha
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp ha).1
      exact ⟨r, Finset.mem_univ r, rfl⟩
    · intro r _
      refine Finset.prod_bij (fun s _ => i.succAbove s) ?_ ?_ ?_ ?_
      · intro s hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Fin.succAbove_ne i s, Finset.mem_univ _⟩,
          Fin.succAbove_lt_succAbove_iff.mpr (Finset.mem_Ioi.mp hs)⟩
      · intro _ _ _ _ h; exact Fin.succAbove_right_injective h
      · intro b hb
        have ⟨hbe, hlt⟩ := Finset.mem_filter.mp hb
        obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hbe).1
        exact ⟨s, Finset.mem_Ioi.mpr (Fin.succAbove_lt_succAbove_iff.mp hlt), rfl⟩
      · intro _ _; rfl
  have hvand_split : MvPolynomial.eval x (vandermonde m) =
      (-1 : ℝ) ^ i.val * (∏ j ∈ Finset.univ.erase i, (x i - x j)) *
        ∏ a ∈ Finset.univ.erase i, ∏ b ∈ (Finset.univ.erase i).filter (a < ·), (x a - x b) := by
    rw [vandermonde_eq_prod m]
    simp only [map_prod, map_sub, MvPolynomial.eval_X]
    rw [← Finset.mul_prod_erase Finset.univ (fun a => ∏ b ∈ Finset.Ioi a, (x a - x b)) (Finset.mem_univ i)]
    have hrest : ∏ a ∈ Finset.univ.erase i, ∏ b ∈ Finset.Ioi a, (x a - x b) =
        (∏ a ∈ Finset.Iio i, (x a - x i)) *
          ∏ a ∈ Finset.univ.erase i, ∏ b ∈ (Finset.univ.erase i).filter (a < ·), (x a - x b) := by
      have hterm : ∀ a ∈ Finset.univ.erase i,
          ∏ b ∈ Finset.Ioi a, (x a - x b) =
            (if a < i then x a - x i else 1) *
              ∏ b ∈ (Finset.univ.erase i).filter (a < ·), (x a - x b) := by
        intro a ha
        by_cases hai : a < i
        · rw [if_pos hai, ← Finset.mul_prod_erase _ _ (Finset.mem_Ioi.mpr hai)]
          congr 1; congr 1; ext b; simp [and_comm]
        · rw [if_neg hai, one_mul]
          congr 1; ext b; simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_erase,
            Finset.mem_univ, and_true]
          constructor
          · intro h; exact ⟨fun hb => hai (hb ▸ h), h⟩
          · exact And.right
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_filter]
      congr 1; ext a; simp [lt_iff_le_and_ne, ne_comm]
    rw [hrest]
    have hlt_flip : ∏ a ∈ Finset.Iio i, (x a - x i) =
        (-1 : ℝ) ^ i.val * ∏ a ∈ Finset.Iio i, (x i - x a) := by
      have hc : (Finset.Iio i).card = i.val := by simp [Fin.card_Iio]
      calc ∏ a ∈ Finset.Iio i, (x a - x i)
          = ∏ a ∈ Finset.Iio i, ((-1 : ℝ) * (x i - x a)) :=
            Finset.prod_congr rfl fun a _ => by ring
        _ = (-1 : ℝ) ^ (Finset.Iio i).card * ∏ a ∈ Finset.Iio i, (x i - x a) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ = _ := by rw [hc]
    have hunion : (∏ a ∈ Finset.Iio i, (x i - x a)) * (∏ b ∈ Finset.Ioi i, (x i - x b)) =
        ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
      have hd : Disjoint (Finset.Iio i) (Finset.Ioi i) :=
        Finset.disjoint_left.mpr fun a ha hb =>
          lt_asymm (Finset.mem_Iio.mp ha) (Finset.mem_Ioi.mp hb)
      rw [← Finset.prod_union hd]
      congr 1; ext j; simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi,
        Finset.mem_erase, Finset.mem_univ, and_true]
      exact ne_iff_lt_or_gt.symm
    rw [hlt_flip]
    calc (∏ b ∈ Finset.Ioi i, (x i - x b)) *
            ((-1 : ℝ) ^ i.val * (∏ a ∈ Finset.Iio i, (x i - x a)) *
              ∏ a ∈ Finset.univ.erase i, ∏ b ∈ (Finset.univ.erase i).filter (a < ·), (x a - x b))
        = (-1 : ℝ) ^ i.val *
            ((∏ a ∈ Finset.Iio i, (x i - x a)) * (∏ b ∈ Finset.Ioi i, (x i - x b))) *
            ∏ a ∈ Finset.univ.erase i, ∏ b ∈ (Finset.univ.erase i).filter (a < ·), (x a - x b) := by ring
      _ = _ := by rw [hunion]
  have hminor' :
      (((Matrix.of fun r s => (MvPolynomial.X r : MvPolynomial (Fin m) ℝ) ^
          ((d + 1 - 1 + if s.val = 0 then n else 0) - s.val)).map ⇑(MvPolynomial.eval x)).submatrix
        i.succAbove Fin.succ).det =
      ∏ a ∈ Finset.univ.erase i, ∏ b ∈ (Finset.univ.erase i).filter (a < ·), (x a - x b) := by
    simpa [RingHom.mapMatrix_apply, m] using hminor
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Fin.val_zero,
    ↓reduceIte, Nat.sub_zero, map_pow, MvPolynomial.eval_X]
  rw [hminor', hvand_split]
  have hden : ∏ j ∈ Finset.univ.erase i, (x i - x j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hx.ne (Finset.mem_erase.mp hj).1.symm)
  simp only [c, m, Nat.add_sub_cancel, pow_add]
  field_simp [hden]
  rw [show (x i ^ d * ∏ j ∈ Finset.univ.erase i, (x i - x j)) * x i ^ n *
        (∏ a ∈ Finset.univ.erase i, ∏ b ∈ (Finset.univ.erase i).filter (a < ·), (x a - x b)) =
      (x i ^ d * x i ^ n *
        (∏ a ∈ Finset.univ.erase i, ∏ b ∈ (Finset.univ.erase i).filter (a < ·), (x a - x b))) *
        (∏ j ∈ Finset.univ.erase i, (x i - x j)) by ring,
    mul_div_cancel_right₀ _ hden]

private lemma hPoly_mul_vand (d n : ℕ) :
    hPoly (d + 1) n * vandermonde (d + 1) =
      alternant (d + 1) (fun j => if j.val = 0 then n else 0) := by
  apply MvPolynomial.funext
  intro x
  let f : ℝ → ℝ := fun ε =>
    MvPolynomial.eval (fun i : Fin (d + 1) => x i + ε * ((i.val + 1 : ℕ) : ℝ))
      (hPoly (d + 1) n * vandermonde (d + 1) -
        alternant (d + 1) (fun j => if j.val = 0 then n else 0))
  have hcont : Continuous f := by
    set P := hPoly (d + 1) n * vandermonde (d + 1) -
      alternant (d + 1) (fun j => if j.val = 0 then n else 0)
    have hlin : Continuous (fun ε : ℝ => fun i : Fin (d + 1) => x i + ε * ((i.val + 1 : ℕ) : ℝ)) :=
      continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)
    have hf_eq : f = fun ε => ∑ α ∈ P.support, P.coeff α *
        ∏ i : Fin (d + 1), (x i + ε * ((i.val + 1 : ℕ) : ℝ)) ^ α i := by
      ext ε; change MvPolynomial.eval (fun i => x i + ε * ((i.val + 1 : ℕ) : ℝ)) P = _
      conv_lhs => rw [P.as_sum]
      simp only [map_sum, MvPolynomial.eval_monomial, Finsupp.prod]
      refine Finset.sum_congr rfl fun α _ => ?_
      congr 1; rw [Finset.prod_subset (Finset.subset_univ _)]
      intro i _ hi; rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rw [hf_eq]
    exact continuous_finsetSum _ fun α _ => continuous_const.mul
      (continuous_finsetProd _ fun i _ => ((continuous_apply i).comp hlin).pow _)
  have htend : Filter.Tendsto f (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (f 0)) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  -- Bad finite set of ε values where two coords agree or one vanishes
  let bad1 : Finset ℝ := Finset.univ.image fun i : Fin (d + 1) => -x i / ((i.val + 1 : ℕ) : ℝ)
  let bad2 : Finset ℝ := (Finset.univ.filter fun p : Fin (d + 1) × Fin (d + 1) => p.1 ≠ p.2).image
    fun p => (x p.2 - x p.1) / (((p.1.val + 1 : ℕ) : ℝ) - ((p.2.val + 1 : ℕ) : ℝ))
  let bad : Finset ℝ := (bad1 ∪ bad2).filter (0 < ·)
  have hzero_ev : f =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)] 0 := by
    have hmem : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε ∧ ∀ b ∈ bad, ε < b := by
      refine Filter.Eventually.and self_mem_nhdsWithin ?_
      rw [Finset.eventually_all]
      intro b hb
      have hb0 : 0 < b := (Finset.mem_filter.mp hb).2
      exact nhdsWithin_le_nhds (Iio_mem_nhds hb0)
    filter_upwards [hmem] with ε ⟨hε, hlt⟩
    have hnotbad : ∀ b ∈ bad1 ∪ bad2, ε ≠ b := fun b hb heq => by
      have : b ∈ bad := Finset.mem_filter.mpr ⟨hb, heq ▸ hε⟩
      exact (hlt b this).ne heq
    have hnz : ∀ i : Fin (d + 1), x i + ε * ((i.val + 1 : ℕ) : ℝ) ≠ 0 := fun i h => by
      have hpos : ((i.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have heq : ε = -x i / ((i.val + 1 : ℕ) : ℝ) := by field_simp [hpos]; linarith
      exact hnotbad _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) heq
    have hinj : Function.Injective (fun i : Fin (d + 1) => x i + ε * ((i.val + 1 : ℕ) : ℝ)) := by
      intro i j hij
      by_contra hne
      have hd : (((i.val + 1 : ℕ) : ℝ) - ((j.val + 1 : ℕ) : ℝ)) ≠ 0 := by
        intro h; exact hne (Fin.ext (by exact_mod_cast (show (i.val : ℝ) = (j.val : ℝ) by push_cast at h; linarith)))
      have heq : ε = (x j - x i) / (((i.val + 1 : ℕ) : ℝ) - ((j.val + 1 : ℕ) : ℝ)) := by
        rw [eq_div_iff hd]; linarith
      exact hnotbad _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hne⟩))) heq
    simp only [f, map_sub, map_mul, Pi.zero_apply]
    exact sub_eq_zero.mpr (hPoly_eval_inj_nonzero hinj hnz)
  have hf0 : f 0 = 0 := tendsto_nhds_unique htend (tendsto_const_nhds.congr' hzero_ev.symm)
  simp only [f, zero_mul, add_zero, map_sub, sub_eq_zero] at hf0
  exact hf0

private lemma hPoly_simplex (d n : ℕ) :
    hPoly (d + 1) n * vandermonde (d + 1) =
      alternant (d + 1) (fun j => if j.val = 0 then n else 0) ∧
    simplexIntegral d (fun t => MvPolynomial.eval t (hPoly (d + 1) n)) =
      (∑ α ∈ (hPoly (d + 1) n).support, ∏ i, ((α i).factorial : ℝ)) /
        (((d + n).factorial : ℕ) : ℝ) := by
  refine ⟨hPoly_mul_vand d n, ?_⟩
  rw [poly_simplex d (hPoly (d + 1) n), Finset.sum_div]
  refine Finset.sum_congr rfl fun α hα => ?_
  have ⟨hc, hs⟩ := (hPoly_coeff_eq_one (d + 1) n).2 α hα
  rw [hc, one_mul, hs]

private lemma hPoly_sum_eq_pi (d n : ℕ) :
    ∑ α ∈ (hPoly (d + 1) n).support, ∏ i, ((α i).factorial : ℝ) =
      ∑ α ∈ (Fintype.piFinset fun _ : Fin (d + 1) => Finset.range (n + 1)).filter
          (fun α => ∑ i, α i = n),
        ∏ i : Fin (d + 1), ((α i).factorial : ℝ) := by
  let S := (Fintype.piFinset fun _ : Fin (d + 1) => Finset.range (n + 1)).filter (fun α => ∑ i, α i = n)
  refine Finset.sum_bij (fun β _ i => β i) ?_ ?_ ?_ ?_
  · intro β hβ
    have ⟨_, hs⟩ := (hPoly_coeff_eq_one (d + 1) n).2 β hβ
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_range.mpr (by
        have := Finset.single_le_sum (fun r _ => Nat.zero_le (β r)) (Finset.mem_univ i); omega), hs⟩
  · intro β₁ _ β₂ _ h; ext i; exact congr_fun h i
  · intro α hα
    refine ⟨Finsupp.equivFunOnFinite.symm α, ?_, rfl⟩
    rw [MvPolynomial.mem_support_iff]
    have hmon : ∀ γ : Fin (d + 1) → ℕ,
        ∏ i : Fin (d + 1), (MvPolynomial.X i : MvPolynomial (Fin (d + 1)) ℝ) ^ (γ i) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ) (1 : ℝ) := fun γ => by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
      · rfl
      · intro i _; rw [pow_zero]
    unfold hPoly; simp_rw [hmon, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single α]
    · simp
    · intro γ _ hne
      have : Finsupp.equivFunOnFinite.symm γ ≠ Finsupp.equivFunOnFinite.symm α :=
        fun h => hne (Finsupp.equivFunOnFinite.symm.injective h)
      simp [this]
    · intro h; exact absurd hα h
  · intro _ _; rfl

private lemma hPoly_card_stars_bars (m n : ℕ) :
    ((Fintype.piFinset fun _ : Fin m => Finset.range (n + 1)).filter
      (fun α => ∑ i, α i = n)).card = (m + n - 1).choose n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero =>
      have : (Fintype.piFinset fun _ : Fin 0 => Finset.range 1).filter (fun α => ∑ i, α i = 0) =
          {Fin.elim0} := by
        ext α; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Finset.univ_eq_empty, Finset.sum_empty, and_true, Finset.mem_singleton]
        exact iff_of_true (fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)
      simp [this]
    | succ n =>
      have : (Fintype.piFinset fun _ : Fin 0 => Finset.range (n + 2)).filter (fun α => ∑ i, α i = n + 1) = ∅ := by
        ext α; simp
      simp [this]
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      have : (Fintype.piFinset fun _ : Fin 1 => Finset.range (n + 1)).filter (fun α => ∑ i, α i = n) =
          {fun _ => n} := by
        ext α; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Fin.sum_univ_one, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩; ext i; rw [Subsingleton.elim i 0]; exact h
        · rintro rfl; exact ⟨fun _ => Nat.lt_succ_self n, rfl⟩
      rw [this, Finset.card_singleton]; simp
    · have hpart : ((Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (n + 1)).filter
            (fun α => ∑ i, α i = n)).card =
          ∑ a ∈ Finset.range (n + 1), (m + (n - a) - 1).choose (n - a) := by
        have hbij : ((Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (n + 1)).filter
              (fun α => ∑ i, α i = n)).card =
            ((Finset.range (n + 1)).sigma fun a =>
              (Fintype.piFinset fun _ : Fin m => Finset.range (n - a + 1)).filter
                (fun β => ∑ j, β j = n - a)).card := by
          refine Finset.card_bij (fun α _ => ⟨α 0, fun j : Fin m => α j.succ⟩) ?_ ?_ ?_
          · intro α hα
            have ⟨_, hs⟩ := Finset.mem_filter.mp hα
            rw [Fin.sum_univ_succ] at hs
            refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le.intro hs)),
              Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j =>
                Finset.mem_range.mpr (Nat.lt_succ_of_le (by
                  have hj : α j.succ ≤ ∑ r : Fin m, α r.succ :=
                    Finset.single_le_sum (f := fun r : Fin m => α r.succ)
                      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                  change α j.succ ≤ n - α 0
                  omega)),
                by change ∑ r : Fin m, α r.succ = n - α 0; omega⟩⟩
          · intro α₁ _ α₂ _ h
            have h0 := congr_arg Sigma.fst h
            have hr := eq_of_heq (Sigma.mk.inj_iff.mp h).2
            ext i; refine Fin.cases h0 (fun j => congr_fun hr j) i
          · intro ⟨a, β⟩ hp
            have ⟨ha, hβ⟩ := Finset.mem_sigma.mp hp
            have hβs := (Finset.mem_filter.mp hβ).2
            have ha' : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            refine ⟨Fin.cons a β, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
              Fin.cases (Finset.mem_range.mpr (Nat.lt_succ_of_le ha'))
                (fun j => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
                  have hj : β j ≤ ∑ r : Fin m, β r :=
                    Finset.single_le_sum (f := β)
                      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                  exact hj.trans (hβs.le.trans (Nat.sub_le n a))))) i,
              by rw [Fin.sum_univ_succ]; simp [hβs]; omega⟩, by
              refine Sigma.ext rfl (heq_of_eq (funext fun j => by simp))⟩
        rw [hbij, Finset.card_sigma]
        exact Finset.sum_congr rfl fun a _ => ih (n - a)
      rw [hpart]
      have hrev : ∑ a ∈ Finset.range (n + 1), (m + (n - a) - 1).choose (n - a) =
          ∑ k ∈ Finset.range (n + 1), (m - 1 + k).choose k := by
        refine Finset.sum_bij (fun a _ => n - a) ?_ ?_ ?_ ?_
        · intro a ha; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ha; omega)
        · intro a₁ h₁ a₂ h₂ h
          have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega
        · intro k hk; exact ⟨n - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
            by have := Finset.mem_range.mp hk; omega⟩
        · intro a _; congr 1; omega
      rw [hrev]
      -- Hockey stick identity by induction on n
      have hhs : ∀ r : ℕ, ∑ k ∈ Finset.range (r + 1), (m - 1 + k).choose k = (m + r).choose r := by
        intro r
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [Finset.sum_range_succ, ihr, show m + (r + 1) = (m + r) + 1 by omega,
            show m - 1 + (r + 1) = m + r by omega, Nat.choose_succ_succ, add_comm]
      simpa [show m + 1 + n - 1 = m + n by omega] using hhs n

private lemma hPoly_explicit_2_3 (d : ℕ) :
    simplexIntegral d (fun t => MvPolynomial.eval t (hPoly (d + 1) 2)) =
      (((d + 1 : ℕ) : ℝ) * ((d + 4 : ℕ) : ℝ)) / (2 * (((d + 2).factorial : ℕ) : ℝ)) ∧
    simplexIntegral d (fun t => MvPolynomial.eval t (hPoly (d + 1) 3)) =
      (((d + 1 : ℕ) : ℝ) * ((((d + 1 : ℕ) : ℝ) ^ 2) + 9 * ((d + 1 : ℕ) : ℝ) + 26)) /
        (6 * (((d + 3).factorial : ℕ) : ℝ)) := by
  let m := d + 1
  constructor
  · rw [(hPoly_simplex d 2).2, hPoly_sum_eq_pi d 2]
    have hsum2 : ∑ α ∈ (Fintype.piFinset fun _ : Fin m => Finset.range 3).filter (fun α => ∑ i, α i = 2),
          ∏ i : Fin m, ((α i).factorial : ℝ) =
        ((m * (m + 3) : ℕ) : ℝ) / 2 := by
      -- Split into single-2 (weight 2) and two-1 (weight 1)
      let S := (Fintype.piFinset fun _ : Fin m => Finset.range 3).filter (fun α => ∑ i, α i = 2)
      have hterm : ∀ α ∈ S, ∏ i : Fin m, ((α i).factorial : ℝ) = 1 + ∑ i : Fin m, if α i = 2 then (1 : ℝ) else 0 := by
        intro α hα
        have hsum : ∑ i : Fin m, α i = 2 := (Finset.mem_filter.mp hα).2
        by_cases h2 : ∃ i₀ : Fin m, α i₀ = 2
        · rcases h2 with ⟨i₀, hi₀⟩
          have hother : ∀ j : Fin m, j ≠ i₀ → α j = 0 := fun j hj => by
            have := Finset.add_le_sum (f := α) (fun r _ => Nat.zero_le (α r))
              (Finset.mem_univ i₀) (Finset.mem_univ j) hj.symm
            omega
          have hL : ∏ i : Fin m, ((α i).factorial : ℝ) = 2 := by
            rw [Finset.prod_eq_single i₀]
            · simp [hi₀]
            · intro j _ hj; simp [hother j hj]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          have hR : ∑ i : Fin m, (if α i = 2 then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single i₀]
            · simp [hi₀]
            · intro j _ hj; simp [hother j hj]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          rw [hL, hR]; norm_num
        · push Not at h2
          have hle1 : ∀ i : Fin m, α i ≤ 1 := fun i => by
            have hle2 : α i ≤ 2 := by
              have := Finset.single_le_sum (fun r _ => Nat.zero_le (α r)) (Finset.mem_univ i); omega
            have := h2 i; omega
          have hL : ∏ i : Fin m, ((α i).factorial : ℝ) = 1 :=
            Finset.prod_eq_one fun i _ => by have := hle1 i; interval_cases (α i) <;> simp
          have hR : ∑ i : Fin m, (if α i = 2 then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => by simp [h2 i]
          rw [hL, hR, add_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.sum_comm]
      have hcard_S : S.card = (m + 1).choose 2 := by
        simpa [S, show m + 2 - 1 = m + 1 by omega] using hPoly_card_stars_bars m 2
      have hcnt2 : ∀ i : Fin m, (∑ α ∈ S, if α i = 2 then (1 : ℝ) else 0) = 1 := by
        intro i
        let e2 : Fin m → ℕ := Function.update (fun _ => 0) i 2
        rw [Finset.sum_eq_single e2]
        · simp [e2]
        · intro α hα hne
          rw [if_neg]; intro hi
          have hs := (Finset.mem_filter.mp hα).2
          have hother : ∀ j : Fin m, j ≠ i → α j = 0 := fun j hj => by
            have := Finset.add_le_sum (f := α) (fun r _ => Nat.zero_le (α r))
              (Finset.mem_univ i) (Finset.mem_univ j) hj.symm
            omega
          exact hne (by ext j; by_cases hj : j = i <;> simp [e2, hj, hi, hother])
        · intro h
          have : e2 ∈ S := Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => by
            simp only [e2]; by_cases hj : j = i
            · subst hj; simp
            · simp [hj],
            by
              simp only [e2]
              rw [Finset.sum_eq_single i]
              · simp
              · intro b _ hb; simp [hb]
              · simp⟩
          exact absurd this h
      simp_rw [hcnt2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hcard_S]
      have hch : (m + 1).choose 2 * 2 = (m + 1) * m := by
        rw [Nat.choose_two_right]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self (m + 1) |>.two_dvd)
      have hch_r : (((m + 1).choose 2 : ℕ) : ℝ) * 2 = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by exact_mod_cast hch
      push_cast at hch_r ⊢; linarith
    rw [hsum2]; simp only [m]; push_cast; ring
  · rw [(hPoly_simplex d 3).2, hPoly_sum_eq_pi d 3]
    have hsum3 : ∑ α ∈ (Fintype.piFinset fun _ : Fin m => Finset.range 4).filter (fun α => ∑ i, α i = 3),
          ∏ i : Fin m, ((α i).factorial : ℝ) =
        ((m : ℝ) * ((m : ℝ) ^ 2 + 9 * (m : ℝ) + 26)) / 6 := by
      let S := (Fintype.piFinset fun _ : Fin m => Finset.range 4).filter (fun α => ∑ i, α i = 3)
      have hterm : ∀ α ∈ S, ∏ i : Fin m, ((α i).factorial : ℝ) =
          1 + (∑ i : Fin m, if α i = 2 then (1 : ℝ) else 0) +
            5 * (∑ i : Fin m, if α i = 3 then (1 : ℝ) else 0) := by
        intro α hα
        have hsum : ∑ i : Fin m, α i = 3 := (Finset.mem_filter.mp hα).2
        by_cases h3 : ∃ i₀ : Fin m, α i₀ = 3
        · rcases h3 with ⟨i₀, hi₀⟩
          have hother : ∀ j : Fin m, j ≠ i₀ → α j = 0 := fun j hj => by
            have := Finset.add_le_sum (f := α) (fun r _ => Nat.zero_le (α r))
              (Finset.mem_univ i₀) (Finset.mem_univ j) hj.symm
            omega
          have hL : ∏ i : Fin m, ((α i).factorial : ℝ) = 6 := by
            rw [Finset.prod_eq_single i₀]
            · simp [hi₀]; norm_num
            · intro j _ hj; simp [hother j hj]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          have hR2 : ∑ i : Fin m, (if α i = 2 then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by by_cases hj : j = i₀ <;> simp [hj, hi₀, hother]
          have hR3 : ∑ i : Fin m, (if α i = 3 then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single i₀]
            · simp [hi₀]
            · intro j _ hj; simp [hother j hj]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          rw [hL, hR2, hR3]; norm_num
        · push Not at h3
          by_cases h2 : ∃ i₀ : Fin m, α i₀ = 2
          · rcases h2 with ⟨i₀, hi₀⟩
            have hrem : ∑ j ∈ Finset.univ.erase i₀, α j = 1 := by
              have := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i₀); omega
            have hle1 : ∀ j ∈ Finset.univ.erase i₀, α j ≤ 1 := fun j hj => by
              have := Finset.single_le_sum (fun r _ => Nat.zero_le (α r)) hj; omega
            have hL : ∏ i : Fin m, ((α i).factorial : ℝ) = 2 := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hi₀]
              have hr : ∏ j ∈ Finset.univ.erase i₀, ((α j).factorial : ℝ) = 1 :=
                Finset.prod_eq_one fun j hj => by have := hle1 j hj; interval_cases (α j) <;> simp
              rw [hr]; norm_num
            have hR2 : ∑ i : Fin m, (if α i = 2 then (1 : ℝ) else 0) = 1 := by
              rw [Finset.sum_eq_single i₀]
              · simp [hi₀]
              · intro j _ hj
                have := hle1 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩); simp [show α j ≠ 2 by omega]
              · intro h; exact absurd (Finset.mem_univ i₀) h
            have hR3 : ∑ i : Fin m, (if α i = 3 then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun j _ => by simp [h3 j]
            rw [hL, hR2, hR3]; norm_num
          · push Not at h2
            have hle1 : ∀ i : Fin m, α i ≤ 1 := fun i => by
              have hle3 : α i ≤ 3 := by
                have := Finset.single_le_sum (fun r _ => Nat.zero_le (α r)) (Finset.mem_univ i); omega
              have := h2 i; have := h3 i; omega
            have hL : ∏ i : Fin m, ((α i).factorial : ℝ) = 1 :=
              Finset.prod_eq_one fun i _ => by have := hle1 i; interval_cases (α i) <;> simp
            have hR2 : ∑ i : Fin m, (if α i = 2 then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun i _ => by simp [h2 i]
            have hR3 : ∑ i : Fin m, (if α i = 3 then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun i _ => by simp [h3 i]
            rw [hL, hR2, hR3]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_comm (s := S)]
      have hcard_S : S.card = (m + 2).choose 3 := by
        simpa [S, show m + 3 - 1 = m + 2 by omega] using hPoly_card_stars_bars m 3
      have hcnt3 : ∀ i : Fin m, (∑ α ∈ S, if α i = 3 then (1 : ℝ) else 0) = 1 := by
        intro i
        let e3 : Fin m → ℕ := Function.update (fun _ => 0) i 3
        rw [Finset.sum_eq_single e3]
        · simp [e3]
        · intro α hα hne
          rw [if_neg]; intro hi
          have hs := (Finset.mem_filter.mp hα).2
          have hother : ∀ j : Fin m, j ≠ i → α j = 0 := fun j hj => by
            have := Finset.add_le_sum (f := α) (fun r _ => Nat.zero_le (α r))
              (Finset.mem_univ i) (Finset.mem_univ j) hj.symm
            omega
          exact hne (by ext j; by_cases hj : j = i <;> simp [e3, hj, hi, hother])
        · intro h
          have : e3 ∈ S := Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => by
            simp only [e3]; by_cases hj : j = i
            · subst hj; simp
            · simp [hj],
            by
              simp only [e3]
              rw [Finset.sum_eq_single i]
              · simp
              · intro b _ hb; simp [hb]
              · simp⟩
          exact absurd this h
      have hcnt2 : ∀ i : Fin m, (∑ α ∈ S, if α i = 2 then (1 : ℝ) else 0) = ((m - 1 : ℕ) : ℝ) := by
        intro i
        have hbij : (S.filter fun α => α i = 2).card = (Finset.univ.erase i).card := by
          refine Finset.card_bij (fun α _ => Classical.choose (show ∃ j : Fin m, j ≠ i ∧ α j = 1 by
            have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp ‹_›).1).2
            have hi := (Finset.mem_filter.mp ‹_›).2
            have hrem : ∑ j ∈ Finset.univ.erase i, α j = 1 := by
              have := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i); omega
            by_contra hno; push Not at hno
            have : ∑ j ∈ Finset.univ.erase i, α j = 0 := Finset.sum_eq_zero fun j hj => by
              have hle : α j ≤ 1 := by
                have := Finset.single_le_sum (fun r _ => Nat.zero_le (α r)) hj; omega
              have := hno j (Finset.mem_erase.mp hj).1; omega
            omega)) ?_ ?_ ?_
          · intro α hα
            have hspec := Classical.choose_spec (show ∃ j : Fin m, j ≠ i ∧ α j = 1 by
              have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).2
              have hi := (Finset.mem_filter.mp hα).2
              have hrem : ∑ j ∈ Finset.univ.erase i, α j = 1 := by
                have := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i); omega
              by_contra hno; push Not at hno
              have : ∑ j ∈ Finset.univ.erase i, α j = 0 := Finset.sum_eq_zero fun j hj => by
                have hle : α j ≤ 1 := by
                  have := Finset.single_le_sum (fun r _ => Nat.zero_le (α r)) hj; omega
                have := hno j (Finset.mem_erase.mp hj).1; omega
              omega)
            exact Finset.mem_erase.mpr ⟨hspec.1, Finset.mem_univ _⟩
          · intro α₁ h₁ α₂ h₂ heq
            have hmk : ∀ α (hα : α ∈ S.filter fun α => α i = 2) j,
                α j = if j = i then 2 else if j = Classical.choose (show ∃ r : Fin m, r ≠ i ∧ α r = 1 by
                  have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).2
                  have hi := (Finset.mem_filter.mp hα).2
                  have hrem : ∑ r ∈ Finset.univ.erase i, α r = 1 := by
                    have := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i); omega
                  by_contra hno; push Not at hno
                  have : ∑ r ∈ Finset.univ.erase i, α r = 0 := Finset.sum_eq_zero fun r hr => by
                    have hle : α r ≤ 1 := by
                      have := Finset.single_le_sum (fun t _ => Nat.zero_le (α t)) hr; omega
                    have := hno r (Finset.mem_erase.mp hr).1; omega
                  omega) then 1 else 0 := by
              intro α hα j
              have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).2
              have hi := (Finset.mem_filter.mp hα).2
              let hex : ∃ r : Fin m, r ≠ i ∧ α r = 1 := by
                have hrem : ∑ r ∈ Finset.univ.erase i, α r = 1 := by
                  have := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i); omega
                by_contra hno; push Not at hno
                have : ∑ r ∈ Finset.univ.erase i, α r = 0 := Finset.sum_eq_zero fun r hr => by
                  have hle : α r ≤ 1 := by
                    have := Finset.single_le_sum (fun t _ => Nat.zero_le (α t)) hr; omega
                  have := hno r (Finset.mem_erase.mp hr).1; omega
                omega
              have hspec := Classical.choose_spec hex
              by_cases hji : j = i
              · simp [hji, hi]
              · simp only [hji, ↓reduceIte]
                by_cases hjr : j = Classical.choose hex
                · simp [hjr, hspec.2]
                · simp only [hjr, ↓reduceIte]
                  have hrem := Finset.add_sum_erase (Finset.univ.erase i) α
                    (Finset.mem_erase.mpr ⟨hspec.1, Finset.mem_univ _⟩)
                  have ht := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
                  have := Finset.single_le_sum (f := α) (fun r _ => Nat.zero_le (α r))
                    (Finset.mem_erase.mpr ⟨hjr, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩)
                  omega
            ext j; rw [hmk α₁ h₁ j, hmk α₂ h₂ j, heq]
          · intro j hj
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            let α : Fin m → ℕ := Function.update (Function.update (fun _ => 0) i 2) j 1
            have hα : α ∈ S.filter fun α => α i = 2 := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r => by
                by_cases h1 : r = j
                · subst h1; simp [α]
                · by_cases h2 : r = i
                  · subst h2; simp [α, hji.symm]
                  · simp [α, h1, h2], ?_⟩,
                by simp [α, hji.symm]⟩
              rw [← Finset.add_sum_erase Finset.univ α (Finset.mem_univ i),
                ← Finset.add_sum_erase (Finset.univ.erase i) α (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
              have hz : ∑ r ∈ (Finset.univ.erase i).erase j, α r = 0 := Finset.sum_eq_zero fun r hr => by
                simp [α, (Finset.mem_erase.mp hr).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1]
              simp [α, hji.symm, hz]
            refine ⟨α, hα, ?_⟩
            have hspec := Classical.choose_spec (show ∃ r : Fin m, r ≠ i ∧ α r = 1 by exact ⟨j, hji, by simp [α]⟩)
            by_contra hne
            have h0 : α (Classical.choose (show ∃ r : Fin m, r ≠ i ∧ α r = 1 by exact ⟨j, hji, by simp [α]⟩)) = 0 := by
              simp [α, hne, hspec.1]
            omega
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hbij,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      simp_rw [hcnt2, hcnt3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hcard_S]
      have hch3 : ((m + 2).choose 3 : ℕ) * 6 = (m + 2) * (m + 1) * m := by
        rw [show (6 : ℕ) = Nat.factorial 3 by decide, mul_comm,
          ← Nat.descFactorial_eq_factorial_mul_choose]
        simp [Nat.descFactorial_succ]; ring
      have hch3_r : (((m + 2).choose 3 : ℕ) : ℝ) * 6 = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
        exact_mod_cast hch3
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        simp only [m, Nat.add_sub_cancel]; push_cast; ring
      rw [hm1]; push_cast at hch3_r ⊢; ring_nf at hch3_r ⊢; linarith
    rw [hsum3]; simp only [m]; ring

private lemma hPoly_tendsto (n : ℕ) :
    Filter.Tendsto
      (fun d : ℕ =>
        (((d + n).factorial : ℕ) : ℝ) *
          simplexIntegral d (fun t => MvPolynomial.eval t (hPoly (d + 1) n)) /
          (((d + 1 : ℕ) : ℝ) ^ n))
      Filter.atTop (nhds ((n.factorial : ℝ)⁻¹)) := by
  have hlow : Filter.Tendsto (fun d : ℕ => (((d + 1).choose n : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) ^ n))
      Filter.atTop (nhds ((n.factorial : ℝ)⁻¹)) :=
    (choose_div_pow_tendsto n).comp (Filter.tendsto_add_atTop_nat 1)
  have htot : Filter.Tendsto (fun d : ℕ => (((d + n).choose n : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) ^ n))
      Filter.atTop (nhds ((n.factorial : ℝ)⁻¹)) := by
    by_cases hn : n = 0
    · subst hn; simp
    · have h1 := choose_div_pow_tendsto n
      have h2 : Filter.Tendsto (fun d : ℕ => ((d + n : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ))
          Filter.atTop (nhds 1) := by
        have hev : (fun d : ℕ => ((d + n : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) =
            fun d : ℕ => 1 + (((n : ℝ) - 1) / ((d + 1 : ℕ) : ℝ)) := by
          ext d
          have hne : ((d : ℝ) + 1) ≠ 0 := by positivity
          push_cast; field_simp; ring
        rw [hev]
        have h0 : Filter.Tendsto (fun d : ℕ => ((n : ℝ) - 1) / ((d + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
      have h3 : Filter.Tendsto (fun d : ℕ =>
            ((((d + n).choose n : ℕ) : ℝ) / (((d + n : ℕ) : ℝ) ^ n)) *
              (((d + n : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ n)
          Filter.atTop (nhds ((n.factorial : ℝ)⁻¹ * 1 ^ n)) :=
        (h1.comp (Filter.tendsto_add_atTop_nat n)).mul (h2.pow n)
      refine Filter.Tendsto.congr' ?_ (by simpa using h3)
      filter_upwards [Filter.eventually_ge_atTop 1] with d _
      have hdn : ((d + n : ℕ) : ℝ) ^ n ≠ 0 := by positivity
      rw [div_pow]; field_simp; push_cast; ring
  have hup : Filter.Tendsto (fun d : ℕ =>
        (((d + 1).choose n : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) ^ n) +
          (n.factorial : ℝ) * ((((d + n).choose n : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) ^ n) -
            (((d + 1).choose n : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) ^ n)))
      Filter.atTop (nhds ((n.factorial : ℝ)⁻¹)) := by
    simpa using hlow.add (tendsto_const_nhds.mul (htot.sub hlow))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop n] with d _
    rw [(hPoly_simplex d n).2, hPoly_sum_eq_pi d n]
    have hne : (((d + n).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hne]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    let S := (Fintype.piFinset fun _ : Fin (d + 1) => Finset.range (n + 1)).filter (fun α => ∑ i, α i = n)
    let Sqf := S.filter (fun α => ∀ i, α i ≤ 1)
    have hsqf_card : Sqf.card = (d + 1).choose n := by
      suffices h : Sqf.card = (Finset.powersetCard n (Finset.univ : Finset (Fin (d + 1)))).card by
        rwa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h
      refine Finset.card_bij (fun α _ => Finset.univ.filter fun i => α i = 1) ?_ ?_ ?_
      · intro α hα
        have ⟨hS, hle⟩ := Finset.mem_filter.mp hα
        have hs := (Finset.mem_filter.mp hS).2
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        have : (Finset.univ.filter fun i => α i = 1).card = ∑ i : Fin (d + 1), α i := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun i _ => by have := hle i; interval_cases (α i) <;> simp
        rw [this, hs]
      · intro α₁ h₁ α₂ h₂ heq
        have hle1 := (Finset.mem_filter.mp h₁).2
        have hle2 := (Finset.mem_filter.mp h₂).2
        ext i
        have hmem : α₁ i = 1 ↔ α₂ i = 1 := by
          simpa using Finset.ext_iff.mp heq i
        have := hle1 i; have := hle2 i
        interval_cases (α₁ i) <;> interval_cases (α₂ i) <;> simp_all
      · intro s hs
        let α : Fin (d + 1) → ℕ := fun i => if i ∈ s then 1 else 0
        have hcs : s.card = n := (Finset.mem_powersetCard.mp hs).2
        refine ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => by
          simp only [α]; split_ifs with hi
          · exact Finset.mem_range.mpr (by have : 0 < n := hcs ▸ Finset.card_pos.mpr ⟨i, hi⟩; omega)
          · exact Finset.mem_range.mpr (Nat.succ_pos n), by
          simp only [α, Finset.sum_boole, Nat.cast_id]
          rw [show (Finset.univ.filter fun i => i ∈ s) = s by ext i; simp, hcs]⟩,
          fun i => by simp only [α]; split_ifs <;> omega⟩, by ext i; simp [α]⟩
    calc (((d + 1).choose n : ℕ) : ℝ)
        = (Sqf.card : ℝ) := by rw [hsqf_card]
      _ = ∑ _α ∈ Sqf, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ α ∈ Sqf, ∏ i : Fin (d + 1), ((α i).factorial : ℝ) :=
          Finset.sum_le_sum fun α _ => Finset.one_le_prod fun i _ => by exact_mod_cast Nat.factorial_pos (α i)
      _ ≤ ∑ α ∈ S, ∏ i : Fin (d + 1), ((α i).factorial : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  · filter_upwards [Filter.eventually_ge_atTop n] with d _
    rw [(hPoly_simplex d n).2, hPoly_sum_eq_pi d n]
    have hne : (((d + n).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hne]
    rw [show (((d + 1).choose n : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) ^ n) +
          (n.factorial : ℝ) * ((((d + n).choose n : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) ^ n) -
            (((d + 1).choose n : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) ^ n)) =
          ((((d + 1).choose n : ℕ) : ℝ) +
            (n.factorial : ℝ) * ((((d + n).choose n : ℕ) : ℝ) - (((d + 1).choose n : ℕ) : ℝ))) /
            (((d + 1 : ℕ) : ℝ) ^ n) by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    let S := (Fintype.piFinset fun _ : Fin (d + 1) => Finset.range (n + 1)).filter (fun α => ∑ i, α i = n)
    let Sqf := S.filter (fun α => ∀ i, α i ≤ 1)
    let NonSqf := S.filter (fun α => ¬ ∀ i, α i ≤ 1)
    have hsplit : ∑ α ∈ S, ∏ i : Fin (d + 1), ((α i).factorial : ℝ) =
        (∑ α ∈ Sqf, ∏ i : Fin (d + 1), ((α i).factorial : ℝ)) +
          ∑ α ∈ NonSqf, ∏ i : Fin (d + 1), ((α i).factorial : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not S (fun α => ∀ i, α i ≤ 1) _).symm
    have hsqf_sum : ∑ α ∈ Sqf, ∏ i : Fin (d + 1), ((α i).factorial : ℝ) = (Sqf.card : ℝ) := by
      calc ∑ α ∈ Sqf, ∏ i : Fin (d + 1), ((α i).factorial : ℝ)
          = ∑ _α ∈ Sqf, (1 : ℝ) := Finset.sum_congr rfl fun α hα =>
              Finset.prod_eq_one fun i _ => by
                have := (Finset.mem_filter.mp hα).2 i; interval_cases (α i) <;> simp
        _ = (Sqf.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsqf_card : Sqf.card = (d + 1).choose n := by
      suffices h : Sqf.card = (Finset.powersetCard n (Finset.univ : Finset (Fin (d + 1)))).card by
        rwa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h
      refine Finset.card_bij (fun α _ => Finset.univ.filter fun i => α i = 1) ?_ ?_ ?_
      · intro α hα
        have ⟨hS, hle⟩ := Finset.mem_filter.mp hα
        have hs := (Finset.mem_filter.mp hS).2
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        have : (Finset.univ.filter fun i => α i = 1).card = ∑ i : Fin (d + 1), α i := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun i _ => by have := hle i; interval_cases (α i) <;> simp
        rw [this, hs]
      · intro α₁ h₁ α₂ h₂ heq
        have hle1 := (Finset.mem_filter.mp h₁).2
        have hle2 := (Finset.mem_filter.mp h₂).2
        ext i
        have hmem : α₁ i = 1 ↔ α₂ i = 1 := by simpa using Finset.ext_iff.mp heq i
        have := hle1 i; have := hle2 i
        interval_cases (α₁ i) <;> interval_cases (α₂ i) <;> simp_all
      · intro s hs
        let α : Fin (d + 1) → ℕ := fun i => if i ∈ s then 1 else 0
        have hcs : s.card = n := (Finset.mem_powersetCard.mp hs).2
        refine ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => by
          simp only [α]; split_ifs with hi
          · exact Finset.mem_range.mpr (by have : 0 < n := hcs ▸ Finset.card_pos.mpr ⟨i, hi⟩; omega)
          · exact Finset.mem_range.mpr (Nat.succ_pos n), by
          simp only [α, Finset.sum_boole, Nat.cast_id]
          rw [show (Finset.univ.filter fun i => i ∈ s) = s by ext i; simp, hcs]⟩,
          fun i => by simp only [α]; split_ifs <;> omega⟩, by ext i; simp [α]⟩
    have hcard_S : S.card = (d + n).choose n := by
      simpa [S, show d + 1 + n - 1 = d + n by omega] using hPoly_card_stars_bars (d + 1) n
    have hcard_ns : (NonSqf.card : ℝ) = (((d + n).choose n : ℕ) : ℝ) - (((d + 1).choose n : ℕ) : ℝ) := by
      have hc : Sqf.card + NonSqf.card = S.card :=
        Finset.card_filter_add_card_filter_not (s := S) (fun α => ∀ i, α i ≤ 1)
      have hcr : (Sqf.card : ℝ) + (NonSqf.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hc
      rw [hsqf_card, hcard_S] at hcr; linarith
    have hns_bound : ∑ α ∈ NonSqf, ∏ i : Fin (d + 1), ((α i).factorial : ℝ) ≤
        (n.factorial : ℝ) * (NonSqf.card : ℝ) := by
      calc ∑ α ∈ NonSqf, ∏ i : Fin (d + 1), ((α i).factorial : ℝ)
          ≤ ∑ _α ∈ NonSqf, (n.factorial : ℝ) := by
            refine Finset.sum_le_sum fun α hα => ?_
            have hs : ∑ i : Fin (d + 1), α i = n := (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).2
            have hdvd : (∏ i : Fin (d + 1), (α i).factorial) ∣ n.factorial := by
              rw [← hs]
              exact ⟨Nat.multinomial Finset.univ α, (Nat.multinomial_spec Finset.univ α).symm⟩
            exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos n) hdvd
        _ = (n.factorial : ℝ) * (NonSqf.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsplit, hsqf_sum, hsqf_card]; rw [hcard_ns] at hns_bound; linarith

end OMA_mo_212259_c2_proof

theorem OMA.solution : type_of% @OMA.S_mo_212259_c2.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    field_simp; ring
  · simp [intervalIntegral.integral_const]
  · exact OMA_mo_212259_c2_proof.dirichlet_simplex
  · exact OMA_mo_212259_c2_proof.poly_simplex
  · exact OMA_mo_212259_c2_proof.general_schur
  · exact OMA_mo_212259_c2_proof.schurTwoVar_integrals
  · exact OMA_mo_212259_c2_proof.schurTwoVar_tendsto
  · exact OMA_mo_212259_c2_proof.esymm_simplex
  · exact OMA_mo_212259_c2_proof.esymm_tendsto
  · exact OMA_mo_212259_c2_proof.hPoly_simplex
  · exact OMA_mo_212259_c2_proof.hPoly_explicit_2_3
  · exact OMA_mo_212259_c2_proof.hPoly_tendsto
