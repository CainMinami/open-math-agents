import OMAReductions.R_mo_481060_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proves R1.H2: affine stretch and rotational Jensen lower bound comparing
-- radius r = sqrt(1 - b^6) to the isotropic central cell.



noncomputable section
open scoped Classical BigOperators ENNReal Topology
open MeasureTheory Set Filter

namespace OMA.P_mo_481060_R2_H1_R1_H2


private def proj (θ : ℝ) (z : ℂ) : ℝ := z.re * Real.cos θ + z.im * Real.sin θ

private def cell {j : ℕ} (x : Fin j → ℝ × ℝ) : Set ℂ :=
  ⋂ m : Fin j, {z : ℂ | proj (x m).2 z ≤ (x m).1}

private def valid {j : ℕ} (x : Fin j → ℝ × ℝ) : Prop :=
  Bornology.IsBounded (cell x) ∧
  ∀ m : Fin j, ∃ s : ℚ, ∀ k : Fin j, k ≠ m →
    ((x m).1 * Real.cos (x m).2 - (s : ℝ) * Real.sin (x m).2) * Real.cos (x k).2 +
    ((x m).1 * Real.sin (x m).2 + (s : ℝ) * Real.cos (x m).2) * Real.sin (x k).2 < (x k).1

private def suppFun (P : Set ℂ) (θ : ℝ) : ℝ :=
  sSup (proj θ '' P)

private def D1 : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)

private def domain (j : ℕ) : Set (Fin j → ℝ × ℝ) :=
  Set.pi Set.univ (fun _ => D1)

private def localProbENN (f : ℝ → ℝ) (j : ℕ) : ℝ≥0∞ :=
  (j.factorial : ℝ≥0∞)⁻¹ *
    ∫⁻ x : Fin j → ℝ × ℝ in domain j,
      if valid x then
        (∏ m : Fin j, ENNReal.ofReal (f (x m).2)) *
        ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * suppFun (cell x) θ))
      else 0

private def localProb (f : ℝ → ℝ) (j : ℕ) : ℝ := (localProbENN f j).toReal

private def rad (r ψ : ℝ) : ℝ :=
  1 / (Real.pi ^ 2 * Real.sqrt (1 - r ^ 2 * Real.cos ψ ^ 2))

private def g (b ψ : ℝ) : ℝ :=
  1 / ((Real.cos ψ ^ 2 / b ^ 2 + Real.sin ψ ^ 2) * Real.sqrt (b ^ 4 * Real.cos ψ ^ 2 + Real.sin ψ ^ 2))

private def meanG (b : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), g b ψ

private def divD (b : ℝ) : ℝ :=
  Real.log (meanG b) - (2 / Real.pi) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), Real.log (g b ψ)

-- Part 1: Basic geometry and measurability

private lemma measurableSet_D1 : MeasurableSet D1 :=
  measurableSet_Ioi.prod measurableSet_Ioo

private lemma measurableSet_domain (j : ℕ) : MeasurableSet (domain j) :=
  MeasurableSet.univ_pi fun _ => measurableSet_D1

private lemma zero_mem_cell {j : ℕ} {x : Fin j → ℝ × ℝ} (hx : x ∈ domain j) :
    (0 : ℂ) ∈ cell x := by
  simp only [cell, mem_iInter, mem_setOf_eq, proj, Complex.zero_re, Complex.zero_im, zero_mul, add_zero]
  intro m
  exact (hx m (mem_univ m)).1.le

private lemma proj_smul (θ c : ℝ) (z : ℂ) : proj θ ((c : ℂ) * z) = c * proj θ z := by
  simp only [proj, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  ring

private lemma proj_cont (θ : ℝ) : Continuous (proj θ) := by
  unfold proj; fun_prop

private lemma proj_le_norm (θ : ℝ) (z : ℂ) : proj θ z ≤ ‖z‖ := by
  have h1 : (proj θ z) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold proj
    nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (z.re * Real.sin θ - z.im * Real.cos θ)]
  nlinarith [norm_nonneg z]

private lemma bdd_cell_iff_rat {j : ℕ} {x : Fin j → ℝ × ℝ} (hx : x ∈ domain j) :
    Bornology.IsBounded (cell x) ↔
      ∃ N : ℕ, ∀ q : ℚ × ℚ, (∀ m : Fin j, proj (x m).2 ⟨q.1, q.2⟩ < (x m).1) →
        (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
  constructor
  · intro hb
    obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
    refine ⟨Nat.ceil (max R 0), fun q hq => ?_⟩
    have hmem : (⟨q.1, q.2⟩ : ℂ) ∈ cell x := by
      simp only [cell, mem_iInter, mem_setOf_eq]
      exact fun m => (hq m).le
    have hdist : ‖(⟨q.1, q.2⟩ : ℂ)‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hmem
    have hle : ‖(⟨q.1, q.2⟩ : ℂ)‖ ≤ (Nat.ceil (max R 0) : ℝ) :=
      hdist.trans ((le_max_left R 0).trans (Nat.le_ceil _))
    have hsq : ‖(⟨q.1, q.2⟩ : ℂ)‖ ^ 2 = (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg (⟨q.1, q.2⟩ : ℂ)]
  · rintro ⟨N, hN⟩
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨(N : ℝ), fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hlam : ∀ lam : ℝ, 0 < lam → lam < 1 → ‖(lam : ℂ) * z‖ ≤ (N : ℝ) := by
      intro lam hlam0 hlam1
      let w : ℂ := (lam : ℂ) * z
      have hw_open : ∀ m : Fin j, proj (x m).2 w < (x m).1 := by
        intro m
        have hm : proj (x m).2 z ≤ (x m).1 := mem_iInter.mp hz m
        have ht : 0 < (x m).1 := (hx m (mem_univ m)).1
        rw [proj_smul]
        nlinarith
      let U : Set ℂ := ⋂ m : Fin j, {y : ℂ | proj (x m).2 y < (x m).1}
      have hU_open : IsOpen U := isOpen_iInter_of_finite fun m =>
        isOpen_lt (proj_cont (x m).2) continuous_const
      by_contra hgt
      push_neg at hgt
      let V : Set ℂ := U ∩ {y : ℂ | (N : ℝ) < ‖y‖}
      have hV_open : IsOpen V := hU_open.inter (isOpen_lt continuous_const continuous_norm)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_open w ⟨mem_iInter.mpr hw_open, hgt⟩
      obtain ⟨q1, hq1⟩ := exists_rat_btwn (show w.re - r / 2 < w.re + r / 2 by linarith)
      obtain ⟨q2, hq2⟩ := exists_rat_btwn (show w.im - r / 2 < w.im + r / 2 by linarith)
      have hq_in : (⟨q1, q2⟩ : ℂ) ∈ Metric.ball w r := by
        rw [Metric.mem_ball, Complex.dist_eq]
        have hre : |((q1 : ℝ) - w.re)| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have him : |((q2 : ℝ) - w.im)| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hsq : ‖(⟨q1, q2⟩ : ℂ) - w‖ ^ 2 < r ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im]
          have h1 : ((q1 : ℝ) - w.re) ^ 2 < (r / 2) ^ 2 := by nlinarith [sq_abs ((q1 : ℝ) - w.re)]
          have h2 : ((q2 : ℝ) - w.im) ^ 2 < (r / 2) ^ 2 := by nlinarith [sq_abs ((q2 : ℝ) - w.im)]
          nlinarith
        nlinarith [norm_nonneg ((⟨q1, q2⟩ : ℂ) - w)]
      have hqV := hball hq_in
      have hle := hN (q1, q2) (mem_iInter.mp hqV.1)
      have hgt' : (N : ℝ) < ‖(⟨q1, q2⟩ : ℂ)‖ := hqV.2
      have hsq : ‖(⟨q1, q2⟩ : ℂ)‖ ^ 2 = (q1 : ℝ) ^ 2 + (q2 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    by_contra hgt
    push_neg at hgt
    have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (Nat.cast_nonneg N) hgt
    let lam : ℝ := (N + ‖z‖) / (2 * ‖z‖)
    have hlam0 : 0 < lam := by positivity
    have hlam1 : lam < 1 := by dsimp [lam]; rw [div_lt_one (by positivity)]; linarith
    have hle := hlam lam hlam0 hlam1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0.le] at hle
    have hcalc : lam * ‖z‖ = (N + ‖z‖) / 2 := by dsimp [lam]; field_simp [hz_pos.ne']
    linarith

private lemma suppFun_eq_iSup_rat {j : ℕ} {x : Fin j → ℝ × ℝ} (hx : x ∈ domain j)
    (hb : Bornology.IsBounded (cell x)) (θ : ℝ) :
    suppFun (cell x) θ =
      (⨆ q : ℚ × ℚ, if (∀ m : Fin j, proj (x m).2 ⟨q.1, q.2⟩ < (x m).1)
        then ENNReal.ofReal (proj θ ⟨q.1, q.2⟩) else 0).toReal := by
  have hne : (proj θ '' cell x).Nonempty := ⟨0, ⟨0, zero_mem_cell hx, by simp [proj]⟩⟩
  have hbdd : BddAbove (proj θ '' cell x) := by
    obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
    refine ⟨max R 0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hdz : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hz
    exact (proj_le_norm θ z).trans (hdz.trans (le_max_left R 0))
  have h0_le : 0 ≤ suppFun (cell x) θ :=
    le_csSup hbdd ⟨0, zero_mem_cell hx, by simp [proj]⟩
  have h_enn : ENNReal.ofReal (suppFun (cell x) θ) =
      ⨆ q : ℚ × ℚ, if (∀ m : Fin j, proj (x m).2 ⟨q.1, q.2⟩ < (x m).1)
        then ENNReal.ofReal (proj θ ⟨q.1, q.2⟩) else 0 := by
    apply le_antisymm
    · have hS_ne_top : (⨆ q : ℚ × ℚ, if (∀ m : Fin j, proj (x m).2 ⟨q.1, q.2⟩ < (x m).1)
          then ENNReal.ofReal (proj θ ⟨q.1, q.2⟩) else 0) ≠ ⊤ := by
        refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := suppFun (cell x) θ)) (iSup_le fun q => ?_)
        split_ifs with hq
        · exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨⟨q.1, q.2⟩, mem_iInter.mpr (fun m => (hq m).le), rfl⟩)
        · exact bot_le
      rw [ENNReal.ofReal_le_iff_le_toReal hS_ne_top]
      refine csSup_le hne ?_
      rintro _ ⟨z, hz, rfl⟩
      by_contra hgt
      push_neg at hgt
      set S := (⨆ q : ℚ × ℚ, if (∀ m : Fin j, proj (x m).2 ⟨q.1, q.2⟩ < (x m).1)
        then ENNReal.ofReal (proj θ ⟨q.1, q.2⟩) else 0).toReal
      have hS_ge : ∀ q : ℚ × ℚ, (∀ m : Fin j, proj (x m).2 ⟨q.1, q.2⟩ < (x m).1) → proj θ ⟨q.1, q.2⟩ ≤ S := by
        intro q hq
        have h1 : ENNReal.ofReal (proj θ ⟨q.1, q.2⟩) ≤
            ⨆ q : ℚ × ℚ, if (∀ m : Fin j, proj (x m).2 ⟨q.1, q.2⟩ < (x m).1)
              then ENNReal.ofReal (proj θ ⟨q.1, q.2⟩) else 0 := by
          refine le_iSup_of_le q ?_; simp [hq]
        exact (ENNReal.ofReal_le_iff_le_toReal hS_ne_top).mp h1
      have hz_pos : 0 < proj θ z := lt_of_le_of_lt ENNReal.toReal_nonneg hgt
      let lam : ℝ := (S + proj θ z) / (2 * proj θ z)
      have hlam0 : 0 < lam := by positivity
      have hlam1 : lam < 1 := by dsimp [lam]; rw [div_lt_one (by positivity)]; linarith
      let w : ℂ := (lam : ℂ) * z
      have hw_proj : S < proj θ w := by
        rw [proj_smul]; dsimp [lam]; field_simp [hz_pos.ne']; linarith
      let V : Set ℂ := (⋂ m : Fin j, {y : ℂ | proj (x m).2 y < (x m).1}) ∩ {y : ℂ | S < proj θ y}
      have hV_open : IsOpen V :=
        (isOpen_iInter_of_finite fun m => isOpen_lt (proj_cont (x m).2) continuous_const).inter
          (isOpen_lt continuous_const (proj_cont θ))
      have hwV : w ∈ V := ⟨mem_iInter.mpr fun m => by
        show proj (x m).2 w < (x m).1
        have hmz : proj (x m).2 z ≤ (x m).1 := mem_iInter.mp hz m
        have ht : 0 < (x m).1 := (hx m (mem_univ m)).1
        rw [proj_smul]; nlinarith, hw_proj⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_open w hwV
      obtain ⟨q1, hq1⟩ := exists_rat_btwn (show w.re - r / 2 < w.re + r / 2 by linarith)
      obtain ⟨q2, hq2⟩ := exists_rat_btwn (show w.im - r / 2 < w.im + r / 2 by linarith)
      have hq_in : (⟨q1, q2⟩ : ℂ) ∈ Metric.ball w r := by
        rw [Metric.mem_ball, Complex.dist_eq]
        have hre : |((q1 : ℝ) - w.re)| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have him : |((q2 : ℝ) - w.im)| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hsq : ‖(⟨q1, q2⟩ : ℂ) - w‖ ^ 2 < r ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im]
          have h1 : ((q1 : ℝ) - w.re) ^ 2 < (r / 2) ^ 2 := by nlinarith [sq_abs ((q1 : ℝ) - w.re)]
          have h2 : ((q2 : ℝ) - w.im) ^ 2 < (r / 2) ^ 2 := by nlinarith [sq_abs ((q2 : ℝ) - w.im)]
          nlinarith
        nlinarith [norm_nonneg ((⟨q1, q2⟩ : ℂ) - w)]
      have hqV := hball hq_in
      have h1 := hS_ge (q1, q2) (mem_iInter.mp hqV.1)
      have h2 : S < proj θ ⟨q1, q2⟩ := hqV.2
      linarith
    · refine iSup_le fun q => ?_
      split_ifs with hq
      · exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨⟨q.1, q.2⟩, mem_iInter.mpr (fun m => (hq m).le), rfl⟩)
      · exact bot_le
  rw [← h_enn, ENNReal.toReal_ofReal h0_le]

private lemma measurableSet_domain_inter_valid (j : ℕ) :
    MeasurableSet (domain j ∩ {x : Fin j → ℝ × ℝ | valid x}) := by
  have hdom := measurableSet_domain j
  let S_bdd : Set (Fin j → ℝ × ℝ) :=
    ⋃ N : ℕ, ⋂ q : ℚ × ℚ, {x | (∀ m : Fin j, proj (x m).2 ⟨q.1, q.2⟩ < (x m).1) →
      (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2}
  let S_edge : Set (Fin j → ℝ × ℝ) :=
    ⋂ m : Fin j, ⋃ s : ℚ, ⋂ k : {k : Fin j // k ≠ m},
      {x | ((x m).1 * Real.cos (x m).2 - (s : ℝ) * Real.sin (x m).2) * Real.cos (x k.1).2 +
           ((x m).1 * Real.sin (x m).2 + (s : ℝ) * Real.cos (x m).2) * Real.sin (x k.1).2 < (x k.1).1}
  have hSbdd : MeasurableSet S_bdd := by
    refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun q => ?_
    by_cases hq : (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2
    · simp [hq]
    · have heq : {x : Fin j → ℝ × ℝ | (∀ m : Fin j, proj (x m).2 ⟨q.1, q.2⟩ < (x m).1) →
          (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2} =
          (⋂ m : Fin j, {x | proj (x m).2 ⟨q.1, q.2⟩ < (x m).1})ᶜ := by
        ext x; simp [hq]
      rw [heq]
      refine (MeasurableSet.iInter fun m => ?_).compl
      refine measurableSet_lt ?_ (measurable_fst.comp (measurable_pi_apply m))
      unfold proj
      have hm : Measurable (fun x : Fin j → ℝ × ℝ => (x m).2) := measurable_snd.comp (measurable_pi_apply m)
      fun_prop
  have hSedge : MeasurableSet S_edge := by
    refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun s => MeasurableSet.iInter fun k => ?_
    refine measurableSet_lt ?_ (measurable_fst.comp (measurable_pi_apply k.1))
    have hm1 : Measurable (fun x : Fin j → ℝ × ℝ => (x m).1) := measurable_fst.comp (measurable_pi_apply m)
    have hm2 : Measurable (fun x : Fin j → ℝ × ℝ => (x m).2) := measurable_snd.comp (measurable_pi_apply m)
    have hk2 : Measurable (fun x : Fin j → ℝ × ℝ => (x k.1).2) := measurable_snd.comp (measurable_pi_apply k.1)
    fun_prop
  have heq : domain j ∩ {x : Fin j → ℝ × ℝ | valid x} = domain j ∩ (S_bdd ∩ S_edge) := by
    ext x
    simp only [mem_inter_iff, mem_setOf_eq, S_bdd, S_edge, mem_iUnion, mem_iInter, Subtype.forall]
    constructor
    · rintro ⟨hx, hb, he⟩
      exact ⟨hx, (bdd_cell_iff_rat hx).mp hb, he⟩
    · rintro ⟨hx, hb, he⟩
      exact ⟨hx, (bdd_cell_iff_rat hx).mpr hb, he⟩
  rw [heq]
  exact hdom.inter (hSbdd.inter hSedge)

private lemma suppFun_continuous {P : Set ℂ} (hne : P.Nonempty) (hb : Bornology.IsBounded P) :
    Continuous (suppFun P) := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
  set C := max R 0
  have hbdd : ∀ θ, BddAbove (proj θ '' P) := fun θ => ⟨C, by
    rintro _ ⟨z, hz, rfl⟩
    exact (proj_le_norm θ z).trans ((by simpa [Metric.mem_closedBall] using hR hz : ‖z‖ ≤ R).trans (le_max_left R 0))⟩
  have hlip : ∀ θ1 θ2 : ℝ, |suppFun P θ1 - suppFun P θ2| ≤ 2 * C * |θ1 - θ2| := by
    have hstep : ∀ θ1 θ2 : ℝ, suppFun P θ1 - suppFun P θ2 ≤ 2 * C * |θ1 - θ2| := by
      intro θ1 θ2
      have hle : suppFun P θ1 ≤ suppFun P θ2 + 2 * C * |θ1 - θ2| := by
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨z, hz, rfl⟩
        have hzC : ‖z‖ ≤ C := (by simpa [Metric.mem_closedBall] using hR hz : ‖z‖ ≤ R).trans (le_max_left R 0)
        have h1 : proj θ2 z ≤ suppFun P θ2 := le_csSup (hbdd θ2) ⟨z, hz, rfl⟩
        have hdiff : |proj θ1 z - proj θ2 z| ≤ 2 * C * |θ1 - θ2| := by
          unfold proj
          have hcos : |Real.cos θ1 - Real.cos θ2| ≤ |θ1 - θ2| := by
            simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul θ1 θ2
          have hsin : |Real.sin θ1 - Real.sin θ2| ≤ |θ1 - θ2| := by
            simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul θ1 θ2
          have hre : |z.re| ≤ C := (Complex.abs_re_le_norm z).trans hzC
          have him : |z.im| ≤ C := (Complex.abs_im_le_norm z).trans hzC
          calc
            |z.re * Real.cos θ1 + z.im * Real.sin θ1 - (z.re * Real.cos θ2 + z.im * Real.sin θ2)|
              = |z.re * (Real.cos θ1 - Real.cos θ2) + z.im * (Real.sin θ1 - Real.sin θ2)| := by ring_nf
            _ ≤ |z.re * (Real.cos θ1 - Real.cos θ2)| + |z.im * (Real.sin θ1 - Real.sin θ2)| := abs_add_le _ _
            _ = |z.re| * |Real.cos θ1 - Real.cos θ2| + |z.im| * |Real.sin θ1 - Real.sin θ2| := by rw [abs_mul, abs_mul]
            _ ≤ C * |θ1 - θ2| + C * |θ1 - θ2| := add_le_add
                (mul_le_mul hre hcos (abs_nonneg _) (le_max_right R 0))
                (mul_le_mul him hsin (abs_nonneg _) (le_max_right R 0))
            _ = 2 * C * |θ1 - θ2| := by ring
        linarith [(abs_le.mp hdiff).2]
      linarith
    intro θ1 θ2
    rw [abs_le]
    have h1 := hstep θ1 θ2
    have h2 := hstep θ2 θ1
    rw [abs_sub_comm] at h2
    exact ⟨by linarith, h1⟩
  refine Metric.continuous_iff.mpr fun θ ε hε => ?_
  refine ⟨ε / (2 * C + 1), by positivity, fun θ' hθ' => ?_⟩
  rw [Real.dist_eq] at hθ' ⊢
  have h1 := hlip θ' θ
  have hC0 : 0 ≤ C := le_max_right R 0
  have h2 : 2 * C * |θ' - θ| < (2 * C + 1) * (ε / (2 * C + 1)) := by
    have hlt1 : 2 * C * |θ' - θ| ≤ (2 * C + 1) * |θ' - θ| := by nlinarith [abs_nonneg (θ' - θ)]
    have hlt2 : (2 * C + 1) * |θ' - θ| < (2 * C + 1) * (ε / (2 * C + 1)) :=
      mul_lt_mul_of_pos_left hθ' (by linarith)
    linarith
  have h3 : (2 * C + 1) * (ε / (2 * C + 1)) = ε := mul_div_cancel₀ ε (by linarith)
  linarith

private lemma measurable_integrand {j : ℕ} {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun x : Fin j → ℝ × ℝ =>
      if x ∈ domain j ∧ valid x then
        (∏ m : Fin j, ENNReal.ofReal (f (x m).2)) *
        ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * suppFun (cell x) θ))
      else 0) := by
  let S : Set (Fin j → ℝ × ℝ) := domain j ∩ {x | valid x}
  have hS : MeasurableSet S := measurableSet_domain_inter_valid j
  let supRat : (Fin j → ℝ × ℝ) × ℝ → ℝ := fun p =>
    (⨆ q : ℚ × ℚ, if (∀ m : Fin j, proj (p.1 m).2 ⟨q.1, q.2⟩ < (p.1 m).1)
      then ENNReal.ofReal (proj p.2 ⟨q.1, q.2⟩) else 0).toReal
  have hsupRat_meas : Measurable supRat := by
    refine ENNReal.measurable_toReal.comp (Measurable.iSup fun q => ?_)
    have hset : MeasurableSet {p : (Fin j → ℝ × ℝ) × ℝ | ∀ m : Fin j, proj (p.1 m).2 ⟨q.1, q.2⟩ < (p.1 m).1} := by
      have heq : {p : (Fin j → ℝ × ℝ) × ℝ | ∀ m : Fin j, proj (p.1 m).2 ⟨q.1, q.2⟩ < (p.1 m).1} =
          ⋂ m : Fin j, {p | proj (p.1 m).2 ⟨q.1, q.2⟩ < (p.1 m).1} := by ext p; simp
      rw [heq]
      refine MeasurableSet.iInter fun m => measurableSet_lt ?_ (measurable_fst.comp ((measurable_pi_apply m).comp measurable_fst))
      unfold proj
      have hm : Measurable (fun p : (Fin j → ℝ × ℝ) × ℝ => (p.1 m).2) :=
        measurable_snd.comp ((measurable_pi_apply m).comp measurable_fst)
      fun_prop
    refine Measurable.ite hset ?_ measurable_const
    refine ENNReal.measurable_ofReal.comp ?_
    unfold proj; fun_prop
  have hint_meas : Measurable (fun x : Fin j → ℝ × ℝ =>
      ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), f θ * supRat (x, θ)) :=
    (StronglyMeasurable.integral_prod_right' ((hf.comp measurable_snd).mul hsupRat_meas).stronglyMeasurable).measurable
  let G : (Fin j → ℝ × ℝ) → ℝ≥0∞ := fun x =>
    (∏ m : Fin j, ENNReal.ofReal (f (x m).2)) *
    ENNReal.ofReal (Real.exp (- ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), f θ * supRat (x, θ)))
  have hG_meas : Measurable G := by
    refine (Finset.measurable_prod Finset.univ fun m _ =>
      ENNReal.measurable_ofReal.comp (hf.comp (measurable_snd.comp (measurable_pi_apply m)))).mul ?_
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hint_meas.neg)
  have hite_meas : Measurable (fun x => if x ∈ S then G x else 0) :=
    Measurable.ite hS hG_meas measurable_const
  have hfun : (fun x => if x ∈ S then G x else 0) =
      (fun x : Fin j → ℝ × ℝ =>
        if x ∈ domain j ∧ valid x then
          (∏ m : Fin j, ENNReal.ofReal (f (x m).2)) *
          ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * suppFun (cell x) θ))
        else 0) := by
    funext x
    by_cases hx : x ∈ S
    · have hx' : x ∈ domain j ∧ valid x := hx
      simp only [hx, hx', ↓reduceIte, G]
      congr 1; congr 1; congr 1; congr 1
      have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      rw [intervalIntegral.integral_of_le h2pi_nn]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      dsimp [supRat]
      rw [suppFun_eq_iSup_rat hx'.1 hx'.2.1 θ]
    · have hx' : ¬(x ∈ domain j ∧ valid x) := hx
      simp [hx, hx']
  rw [← hfun]
  exact hite_meas

-- Part 2: General product-space change of variables on `Fin j → ℝ × ℝ`

private lemma lintegral_pi_change_of_vars {T : ℝ × ℝ → ℝ × ℝ} {J : ℝ × ℝ → ℝ≥0∞}
    (hT_meas : Measurable T) (hJ_meas : Measurable J)
    (h1 : ∀ G : ℝ × ℝ → ℝ≥0∞, Measurable G →
      ∫⁻ p in D1, G p = ∫⁻ p in D1, J p * G (T p)) :
    ∀ (j : ℕ) (F : (Fin j → ℝ × ℝ) → ℝ≥0∞), Measurable F →
      ∫⁻ x in domain j, F x =
        ∫⁻ x in domain j, (∏ m : Fin j, J (x m)) * F (fun m => T (x m)) := by
  intro j
  induction j with
  | zero =>
    intro F _
    have hdom0 : domain 0 = Set.univ := by ext x; simp [domain]
    rw [hdom0, Measure.restrict_univ]
    have hEq : (fun x : Fin 0 → ℝ × ℝ => (∏ m : Fin 0, J (x m)) * F (fun m => T (x m))) = F := by
      funext x
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      congr 1; funext m; exact Fin.elim0 m
    rw [hEq]
  | succ j ih =>
    intro F hF
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => ℝ × ℝ) (0 : Fin (j + 1))
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (j + 1) => ℝ × ℝ) (0 : Fin (j + 1))
    have hdom_pre : e.symm ⁻¹' domain (j + 1) = D1 ×ˢ domain j := by
      ext ⟨p, y⟩
      simp only [mem_preimage, mem_prod, domain, mem_univ_pi]
      constructor
      · intro h
        refine ⟨by simpa [e] using h 0, fun m => by simpa [e] using h m.succ⟩
      · rintro ⟨hp, hy⟩ i
        refine Fin.cases ?_ ?_ i
        · simpa [e] using hp
        · intro m; simpa [e] using hy m
    have hstep1 : ∀ H : (Fin (j + 1) → ℝ × ℝ) → ℝ≥0∞, Measurable H →
        ∫⁻ x in domain (j + 1), H x =
          ∫⁻ p in D1, ∫⁻ y in domain j, H (e.symm (p, y)) := by
      intro H hH
      rw [← lintegral_indicator (measurableSet_domain (j + 1))]
      rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
      have hind : (fun q : (ℝ × ℝ) × (Fin j → ℝ × ℝ) =>
          (domain (j + 1)).indicator H (e.symm q)) =
          (D1 ×ˢ domain j).indicator (fun q => H (e.symm q)) := by
        ext q
        by_cases hq : q ∈ D1 ×ˢ domain j
        · have hq' : e.symm q ∈ domain (j + 1) := by rw [← mem_preimage, hdom_pre]; exact hq
          simp [Set.indicator, hq, hq']
        · have hq' : e.symm q ∉ domain (j + 1) := by rw [← mem_preimage, hdom_pre]; exact hq
          simp [Set.indicator, hq, hq']
      rw [hind, lintegral_indicator (measurableSet_D1.prod (measurableSet_domain j)),
        Measure.volume_eq_prod, ← Measure.prod_restrict,
        lintegral_prod (fun q => H (e.symm q)) (hH.comp e.symm.measurable).aemeasurable]
    rw [hstep1 F hF]
    have hF_comp_meas : Measurable (fun x : Fin (j + 1) → ℝ × ℝ =>
        (∏ m : Fin (j + 1), J (x m)) * F (fun m => T (x m))) := by
      refine (Finset.measurable_prod Finset.univ fun m _ => hJ_meas.comp (measurable_pi_apply m)).mul ?_
      exact hF.comp (measurable_pi_lambda _ fun m => hT_meas.comp (measurable_pi_apply m))
    rw [hstep1 _ hF_comp_meas]
    -- Apply IH on y for each fixed p
    have hinner : ∀ p : ℝ × ℝ,
        ∫⁻ y in domain j, F (e.symm (p, y)) =
          ∫⁻ y in domain j, (∏ m : Fin j, J (y m)) * F (e.symm (p, fun m => T (y m))) := by
      intro p
      have hFp : Measurable (fun y : Fin j → ℝ × ℝ => F (e.symm (p, y))) :=
        hF.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
      exact ih _ hFp
    simp_rw [hinner]
    -- Apply h1 on p
    have houter_meas : Measurable (fun p : ℝ × ℝ =>
        ∫⁻ y in domain j, (∏ m : Fin j, J (y m)) * F (e.symm (p, fun m => T (y m)))) := by
      have hm : Measurable (fun q : (ℝ × ℝ) × (Fin j → ℝ × ℝ) =>
          (∏ m : Fin j, J (q.2 m)) * F (e.symm (q.1, fun m => T (q.2 m)))) := by
        refine (Finset.measurable_prod Finset.univ fun m _ =>
          hJ_meas.comp ((measurable_pi_apply m).comp measurable_snd)).mul ?_
        refine hF.comp (e.symm.measurable.comp (measurable_fst.prodMk ?_))
        exact measurable_pi_lambda _ fun m => hT_meas.comp ((measurable_pi_apply m).comp measurable_snd)
      exact Measurable.lintegral_prod_right' hm
    rw [h1 _ houter_meas]
    refine setLIntegral_congr_fun measurableSet_D1 fun p _ => ?_
    have hinner_meas : Measurable (fun y : Fin j → ℝ × ℝ =>
        (∏ m : Fin j, J (y m)) * F (e.symm (T p, fun m => T (y m)))) := by
      refine (Finset.measurable_prod Finset.univ fun m _ => hJ_meas.comp (measurable_pi_apply m)).mul ?_
      refine hF.comp (e.symm.measurable.comp (measurable_const.prodMk ?_))
      exact measurable_pi_lambda _ fun m => hT_meas.comp (measurable_pi_apply m)
    rw [← lintegral_const_mul (J p) hinner_meas]
    refine setLIntegral_congr_fun (measurableSet_domain j) fun y _ => ?_
    rw [← mul_assoc]
    congr 1
    · rw [Fin.prod_univ_succ]
      simp [e]
    · congr 1; funext i
      refine Fin.cases ?_ ?_ i
      · simp [e]
      · intro m; simp [e]

-- Part 3: Finiteness of `localProbENN`

private lemma localProbENN_ne_top {f : ℝ → ℝ} (hf_cont : Continuous f)
    {cmin cmax : ℝ} (hcmin : 0 < cmin) (hlo : ∀ θ, cmin ≤ f θ) (hhi : ∀ θ, f θ ≤ cmax)
    (j : ℕ) : localProbENN f j ≠ ⊤ := by
  unfold localProbENN
  have hfac : (j.factorial : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  refine ENNReal.mul_ne_top hfac ?_
  cases j with
  | zero =>
    have hfalse : ∀ x : Fin 0 → ℝ × ℝ, ¬ valid x := by
      intro x hv
      have hcell : cell x = Set.univ := by ext z; simp [cell]
      have hv1 := hv.1
      rw [hcell] at hv1
      obtain ⟨R, hR⟩ := hv1.subset_closedBall (0 : ℂ)
      have hmem : ((max R 0 + 1 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) R := hR (mem_univ _)
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)] at hmem
      linarith [le_max_left R 0]
    have hz : (∫⁻ x : Fin 0 → ℝ × ℝ in domain 0,
        if valid x then
          (∏ m : Fin 0, ENNReal.ofReal (f (x m).2)) *
          ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * suppFun (cell x) θ))
        else 0) = 0 := by
      simp [hfalse]
    rw [hz]; exact ENNReal.zero_ne_top
  | succ k =>
    set j := k + 1
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hcmax_nn : 0 ≤ cmax := le_trans hcmin.le (hlo 0 |>.trans (hhi 0))
    -- Pointwise bound: integrand <= ∏ m, ofReal (cmax * exp (-(cmin / j) * (x m).1))
    have hpt : ∀ x ∈ domain j,
        (if valid x then
          (∏ m : Fin j, ENNReal.ofReal (f (x m).2)) *
          ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * suppFun (cell x) θ))
        else 0) ≤
        ∏ m : Fin j, ENNReal.ofReal (cmax * Real.exp (-(cmin / (j : ℝ)) * (x m).1)) := by
      intro x hx
      split_ifs with hv
      · have hprod : (∏ m : Fin j, ENNReal.ofReal (f (x m).2)) ≤ ∏ _m : Fin j, ENNReal.ofReal cmax :=
          Finset.prod_le_prod' fun m _ => ENNReal.ofReal_le_ofReal (hhi (x m).2)
        -- Lower bound on ∫ f θ * suppFun (cell x) θ
        have hsupp_int_ge : ∀ m : Fin j, (x m).1 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), suppFun (cell x) θ := by
          intro m
          obtain ⟨s, hs⟩ := hv.2 m
          let zm : ℂ := ⟨(x m).1 * Real.cos (x m).2 - (s : ℝ) * Real.sin (x m).2,
                         (x m).1 * Real.sin (x m).2 + (s : ℝ) * Real.cos (x m).2⟩
          have hzm_cell : zm ∈ cell x := by
            simp only [cell, mem_iInter, mem_setOf_eq]
            intro i
            by_cases hi : i = m
            · subst hi
              unfold proj; dsimp [zm]
              have hcs := Real.cos_sq_add_sin_sq (x i).2
              have heq : ((x i).1 * Real.cos (x i).2 - ↑s * Real.sin (x i).2) * Real.cos (x i).2 +
                  ((x i).1 * Real.sin (x i).2 + ↑s * Real.cos (x i).2) * Real.sin (x i).2 = (x i).1 := by
                linear_combination (x i).1 * hcs
              exact heq.le
            · exact (hs i hi).le
          have hzm_norm : (x m).1 ≤ ‖zm‖ := by
            have hp : proj (x m).2 zm = (x m).1 := by
              unfold proj; dsimp [zm]; linear_combination (x m).1 * Real.cos_sq_add_sin_sq (x m).2
            linarith [proj_le_norm (x m).2 zm]
          have hbdd : ∀ θ, BddAbove (proj θ '' cell x) := fun θ => by
            obtain ⟨R, hR⟩ := hv.1.subset_closedBall (0 : ℂ)
            exact ⟨max R 0, by rintro _ ⟨z, hz, rfl⟩; exact (proj_le_norm θ z).trans ((by simpa [Metric.mem_closedBall] using hR hz : ‖z‖ ≤ R).trans (le_max_left R 0))⟩
          have hge_max : ∀ θ, max 0 (proj θ zm) ≤ suppFun (cell x) θ := fun θ =>
            max_le (le_csSup (hbdd θ) ⟨0, zero_mem_cell hx, by simp [proj]⟩)
              (le_csSup (hbdd θ) ⟨zm, hzm_cell, rfl⟩)
          have hint_supp := (suppFun_continuous ⟨0, zero_mem_cell hx⟩ hv.1).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
          have hint_max : IntervalIntegrable (fun θ => max 0 (proj θ zm)) volume 0 (2 * Real.pi) :=
            (continuous_const.max (by unfold proj; fun_prop)).intervalIntegrable 0 (2 * Real.pi)
          have hmono := intervalIntegral.integral_mono_on (by positivity) hint_max hint_supp (fun θ _ => hge_max θ)
          -- Compute ∫_0^{2π} max 0 (proj θ zm) = 2 * ‖zm‖ (or just >= ‖zm‖!)
          have hzm_int : ‖zm‖ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), max 0 (proj θ zm) := by
            -- Write zm in polar form using arg zm: proj θ zm = ‖zm‖ * cos (θ - arg zm)
            let α := Complex.arg zm
            have hproj_eq : ∀ θ, proj θ zm = ‖zm‖ * Real.cos (θ - α) := by
              intro θ
              unfold proj
              rw [Real.cos_sub]
              have hre := Complex.cos_arg (show zm ≠ 0 by
                intro h0; rw [h0, norm_zero] at hzm_norm
                have ht : 0 < (x m).1 := (hx m (mem_univ m)).1
                linarith)
              have him := Complex.sin_arg zm
              have hnorm_pos : 0 < ‖zm‖ := lt_of_lt_of_le (hx m (mem_univ m)).1 hzm_norm
              have h1 : zm.re = ‖zm‖ * Real.cos α := by rw [hre]; field_simp [hnorm_pos.ne']
              have h2 : zm.im = ‖zm‖ * Real.sin α := by rw [him]; field_simp [hnorm_pos.ne']
              rw [h1, h2]; ring
            simp_rw [hproj_eq]
            have hper : Function.Periodic (fun θ => max 0 (‖zm‖ * Real.cos (θ - α))) (2 * Real.pi) := by
              intro θ
              dsimp only
              have harg : θ + 2 * Real.pi - α = (θ - α) + 2 * Real.pi := by ring
              rw [harg, Real.cos_add_two_pi]
            have hshift := hper.intervalIntegral_add_eq (α - Real.pi / 2) 0
            simp only [zero_add] at hshift
            rw [← hshift]
            have hsub_add : α - Real.pi / 2 + 2 * Real.pi = (α + Real.pi / 2) + Real.pi := by ring
            have hcont_max : Continuous (fun θ : ℝ => max (0 : ℝ) (‖zm‖ * Real.cos (θ - α))) :=
              continuous_const.max (continuous_const.mul (Real.continuous_cos.comp (continuous_id.sub continuous_const)))
            have hsplit := (intervalIntegral.integral_add_adjacent_intervals
              (hcont_max.intervalIntegrable (μ := volume) (α - Real.pi / 2) (α + Real.pi / 2))
              (hcont_max.intervalIntegrable (μ := volume) (α + Real.pi / 2) (α - Real.pi / 2 + 2 * Real.pi))).symm
            rw [hsplit]
            have hnonneg2 : 0 ≤ ∫ θ in (α + Real.pi / 2)..(α - Real.pi / 2 + 2 * Real.pi), max 0 (‖zm‖ * Real.cos (θ - α)) :=
              intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ => le_max_left _ _
            have hfirst : ∫ θ in (α - Real.pi / 2)..(α + Real.pi / 2), max 0 (‖zm‖ * Real.cos (θ - α)) = 2 * ‖zm‖ := by
              have hge0 : ∫ θ in (α - Real.pi / 2)..(α + Real.pi / 2), max 0 (‖zm‖ * Real.cos (θ - α)) =
                  ∫ θ in (α - Real.pi / 2)..(α + Real.pi / 2), ‖zm‖ * Real.cos (θ - α) := by
                refine intervalIntegral.integral_congr fun θ hθ => ?_
                rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
                have hcos : 0 ≤ Real.cos (θ - α) :=
                  Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
                exact max_eq_right (mul_nonneg (norm_nonneg _) hcos)
              rw [hge0, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right]
              have h1 : α - Real.pi / 2 - α = -(Real.pi / 2) := by ring
              have h2 : α + Real.pi / 2 - α = Real.pi / 2 := by ring
              rw [h1, h2, integral_cos]
              simp [Real.sin_pi_div_two]
              ring
            linarith [norm_nonneg zm]
          linarith
        have hsum_t : (∑ m : Fin j, (x m).1) / (j : ℝ) ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), suppFun (cell x) θ := by
          have hsum := Finset.sum_le_sum (s := Finset.univ) fun m _ => hsupp_int_ge m
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
          rw [div_le_iff₀ hj_pos]
          linarith
        have hf_int_ge : (cmin / (j : ℝ)) * (∑ m : Fin j, (x m).1) ≤
            ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * suppFun (cell x) θ := by
          have hsupp_cont := suppFun_continuous ⟨0, zero_mem_cell hx⟩ hv.1
          have hsupp_nn : ∀ θ, 0 ≤ suppFun (cell x) θ := fun θ => by
            obtain ⟨R, hR⟩ := hv.1.subset_closedBall (0 : ℂ)
            have hbdd : BddAbove (proj θ '' cell x) := ⟨max R 0, by
              rintro _ ⟨z, hz, rfl⟩
              exact (proj_le_norm θ z).trans ((by simpa [Metric.mem_closedBall] using hR hz : ‖z‖ ≤ R).trans (le_max_left R 0))⟩
            exact le_csSup hbdd ⟨0, zero_mem_cell hx, by simp [proj]⟩
          have hmono := intervalIntegral.integral_mono_on (by positivity)
            (((continuous_const (y := cmin)).mul hsupp_cont).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
            ((hf_cont.mul hsupp_cont).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
            fun θ _ => mul_le_mul_of_nonneg_right (hlo θ) (hsupp_nn θ)
          dsimp only [Pi.mul_apply] at hmono
          rw [intervalIntegral.integral_const_mul] at hmono
          have hmul := mul_le_mul_of_nonneg_left hsum_t hcmin.le
          have halg : cmin * ((∑ m : Fin j, (x m).1) / (j : ℝ)) = (cmin / (j : ℝ)) * (∑ m : Fin j, (x m).1) := by ring
          linarith
        have hexp_le : Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * suppFun (cell x) θ) ≤
            ∏ m : Fin j, Real.exp (-(cmin / (j : ℝ)) * (x m).1) := by
          rw [← Real.exp_sum]
          refine Real.exp_le_exp.mpr ?_
          rw [← Finset.mul_sum]
          linarith
        calc
          (∏ m : Fin j, ENNReal.ofReal (f (x m).2)) *
              ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * suppFun (cell x) θ))
            ≤ (∏ _m : Fin j, ENNReal.ofReal cmax) *
                ENNReal.ofReal (∏ m : Fin j, Real.exp (-(cmin / (j : ℝ)) * (x m).1)) :=
              mul_le_mul' hprod (ENNReal.ofReal_le_ofReal hexp_le)
          _ = (∏ _m : Fin j, ENNReal.ofReal cmax) *
                ∏ m : Fin j, ENNReal.ofReal (Real.exp (-(cmin / (j : ℝ)) * (x m).1)) := by
              rw [ENNReal.ofReal_prod_of_nonneg (fun m _ => (Real.exp_pos _).le)]
          _ = ∏ m : Fin j, ENNReal.ofReal (cmax * Real.exp (-(cmin / (j : ℝ)) * (x m).1)) := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun m _ => ?_
              rw [ENNReal.ofReal_mul hcmax_nn]
      · exact bot_le
    -- Bound the product lintegral on domain j
    refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' (measurableSet_domain j) hpt)
    -- Compute product lintegral explicitly by induction (using lintegral_pi_change_of_vars or Measure.pi)
    have hprod_fin : ∀ (m : ℕ),
        (∫⁻ x : Fin m → ℝ × ℝ in domain m,
          ∏ i : Fin m, ENNReal.ofReal (cmax * Real.exp (-(cmin / (j : ℝ)) * (x i).1))) < ⊤ := by
      intro m
      let a := cmin / (j : ℝ)
      have ha : 0 < a := div_pos hcmin hj_pos
      have h1d : (∫⁻ p : ℝ × ℝ in D1, ENNReal.ofReal (cmax * Real.exp (-a * p.1))) < ⊤ := by
        rw [D1, Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod _ (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (cmax * Real.exp (-a * p.1))).aemeasurable]
        have hinner : ∀ t : ℝ, ∫⁻ _ in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (cmax * Real.exp (-a * t)) =
            ENNReal.ofReal (cmax * Real.exp (-a * t)) * ENNReal.ofReal (2 * Real.pi) := by
          intro t
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
        simp_rw [hinner]
        rw [lintegral_mul_const _ (by fun_prop)]
        refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
        have hint : IntegrableOn (fun t : ℝ => cmax * Real.exp (-a * t)) (Set.Ioi 0) volume :=
          (integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0).const_mul cmax
        rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun t => mul_nonneg hcmax_nn (Real.exp_pos _).le)]
        exact ENNReal.ofReal_lt_top
      induction m with
      | zero =>
        have hdom0 : domain 0 = Set.univ := by ext x; simp [domain]
        rw [hdom0, Measure.restrict_univ]
        simp
      | succ m ihm =>
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ × ℝ) (0 : Fin (m + 1))
        have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ × ℝ) (0 : Fin (m + 1))
        have hdom_pre : e.symm ⁻¹' domain (m + 1) = D1 ×ˢ domain m := by
          ext ⟨p, y⟩
          simp only [mem_preimage, mem_prod, domain, mem_univ_pi]
          constructor
          · intro h; exact ⟨by simpa [e] using h 0, fun i => by simpa [e] using h i.succ⟩
          · rintro ⟨hp, hy⟩ i; refine Fin.cases (by simpa [e] using hp) (fun r => by simpa [e] using hy r) i
        rw [← lintegral_indicator (measurableSet_domain (m + 1)),
          ← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
        have hind : (fun q : (ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
            (domain (m + 1)).indicator (fun x => ∏ i : Fin (m + 1), ENNReal.ofReal (cmax * Real.exp (-a * (x i).1))) (e.symm q)) =
            (D1 ×ˢ domain m).indicator (fun q => ENNReal.ofReal (cmax * Real.exp (-a * q.1.1)) *
              ∏ i : Fin m, ENNReal.ofReal (cmax * Real.exp (-a * (q.2 i).1))) := by
          ext q
          by_cases hq : q ∈ D1 ×ˢ domain m
          · have hq' : e.symm q ∈ domain (m + 1) := by rw [← mem_preimage, hdom_pre]; exact hq
            simp only [Set.indicator, hq, hq', ↓reduceIte, Fin.prod_univ_succ]
            simp [e]
          · have hq' : e.symm q ∉ domain (m + 1) := by rw [← mem_preimage, hdom_pre]; exact hq
            simp [Set.indicator, hq, hq']
        have hm_prod : Measurable (fun q : (ℝ × ℝ) × (Fin m → ℝ × ℝ) =>
            ENNReal.ofReal (cmax * Real.exp (-a * q.1.1)) *
            ∏ i : Fin m, ENNReal.ofReal (cmax * Real.exp (-a * (q.2 i).1))) := by
          refine (ENNReal.measurable_ofReal.comp (by fun_prop)).mul ?_
          refine Finset.measurable_prod Finset.univ fun i _ => ?_
          have h1 : Measurable (fun q : (ℝ × ℝ) × (Fin m → ℝ × ℝ) => (q.2 i).1) :=
            measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
          exact ENNReal.measurable_ofReal.comp (by fun_prop)
        rw [hind, lintegral_indicator (measurableSet_D1.prod (measurableSet_domain m)),
          Measure.volume_eq_prod, ← Measure.prod_restrict,
          lintegral_prod _ hm_prod.aemeasurable]
        have hpull : ∀ p : ℝ × ℝ,
            ∫⁻ y in domain m, ENNReal.ofReal (cmax * Real.exp (-a * p.1)) *
              ∏ i : Fin m, ENNReal.ofReal (cmax * Real.exp (-a * (y i).1)) =
            ENNReal.ofReal (cmax * Real.exp (-a * p.1)) *
              ∫⁻ y in domain m, ∏ i : Fin m, ENNReal.ofReal (cmax * Real.exp (-a * (y i).1)) := by
          intro p
          refine lintegral_const_mul _ (Finset.measurable_prod Finset.univ fun i _ => ?_)
          have h1 : Measurable (fun y : Fin m → ℝ × ℝ => (y i).1) :=
            measurable_fst.comp (measurable_pi_apply i)
          exact ENNReal.measurable_ofReal.comp (by fun_prop)
        simp_rw [hpull]
        have hm1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (cmax * Real.exp (-a * p.1))) :=
          ENNReal.measurable_ofReal.comp (by fun_prop)
        rw [lintegral_mul_const _ hm1]
        exact ENNReal.mul_lt_top h1d ihm
    exact (hprod_fin j).ne

-- Part 4: Real-point characterization of `valid` and scaling invariance

private lemma valid_edge_iff_real {j : ℕ} (x : Fin j → ℝ × ℝ) (m : Fin j) :
    (∃ s : ℚ, ∀ k : Fin j, k ≠ m →
      ((x m).1 * Real.cos (x m).2 - (s : ℝ) * Real.sin (x m).2) * Real.cos (x k).2 +
      ((x m).1 * Real.sin (x m).2 + (s : ℝ) * Real.cos (x m).2) * Real.sin (x k).2 < (x k).1) ↔
    (∃ z : ℂ, proj (x m).2 z = (x m).1 ∧ ∀ k : Fin j, k ≠ m → proj (x k).2 z < (x k).1) := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨⟨(x m).1 * Real.cos (x m).2 - (s : ℝ) * Real.sin (x m).2,
             (x m).1 * Real.sin (x m).2 + (s : ℝ) * Real.cos (x m).2⟩, ?_, fun k hk => hs k hk⟩
    unfold proj; dsimp
    linear_combination (x m).1 * Real.cos_sq_add_sin_sq (x m).2
  · rintro ⟨z, hzm, hzk⟩
    let s0 : ℝ := -z.re * Real.sin (x m).2 + z.im * Real.cos (x m).2
    let pt (s : ℝ) : ℂ := ⟨(x m).1 * Real.cos (x m).2 - s * Real.sin (x m).2,
                           (x m).1 * Real.sin (x m).2 + s * Real.cos (x m).2⟩
    have hpt0 : pt s0 = z := by
      apply Complex.ext
      · dsimp [pt, s0]
        unfold proj at hzm
        linear_combination -Real.cos (x m).2 * hzm + z.re * Real.cos_sq_add_sin_sq (x m).2
      · dsimp [pt, s0]
        unfold proj at hzm
        linear_combination -Real.sin (x m).2 * hzm + z.im * Real.cos_sq_add_sin_sq (x m).2
    let U : Set ℝ := ⋂ k : {k : Fin j // k ≠ m}, {s : ℝ | proj (x k.1).2 (pt s) < (x k.1).1}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun k => by
      refine isOpen_lt ?_ continuous_const
      unfold proj; dsimp [pt]; fun_prop
    have hs0U : s0 ∈ U := by
      simp only [U, mem_iInter, mem_setOf_eq, Subtype.forall, hpt0]
      exact hzk
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open s0 hs0U
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s0 - r / 2 < s0 + r / 2 by linarith)
    have hq_mem : (q : ℝ) ∈ Metric.ball s0 r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hqU := hball hq_mem
    simp only [U, mem_iInter, mem_setOf_eq, Subtype.forall] at hqU
    exact ⟨q, hqU⟩

private lemma localProbENN_const_mul {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ θ, 0 ≤ f θ) (j : ℕ) :
    localProbENN (fun θ => c * f θ) j = localProbENN f j := by
  unfold localProbENN
  congr 1
  let T : ℝ × ℝ → ℝ × ℝ := fun p => (c⁻¹ * p.1, p.2)
  let J : ℝ × ℝ → ℝ≥0∞ := fun _ => ENNReal.ofReal c⁻¹
  have hT_meas : Measurable T := (measurable_const.mul measurable_fst).prodMk measurable_snd
  have hT_maps : ∀ p ∈ D1, T p ∈ D1 := fun p hp => ⟨mul_pos (inv_pos.mpr hc) hp.1, hp.2⟩
  have h1 : ∀ G : ℝ × ℝ → ℝ≥0∞, Measurable G →
      ∫⁻ p in D1, G p = ∫⁻ p in D1, J p * G (T p) := by
    intro G hG
    rw [D1, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_symm G hG.aemeasurable,
      lintegral_prod_symm (fun p => J p * G (T p)) (measurable_const.mul (hG.comp hT_meas)).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun ψ _ => ?_
    have himg : (fun t : ℝ => c⁻¹ * t) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext u
      simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact mul_pos (inv_pos.mpr hc) ht
      · intro hu; exact ⟨c * u, mul_pos hc hu, by field_simp [hc.ne']⟩
    have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => c⁻¹ * t) c⁻¹ (Set.Ioi 0) t :=
      fun t _ => ((hasDerivAt_id t).const_mul c⁻¹).congr_deriv (by simp) |>.hasDerivWithinAt
    have hinj : Set.InjOn (fun t : ℝ => c⁻¹ * t) (Set.Ioi (0 : ℝ)) :=
      fun t1 _ t2 _ h => mul_left_cancel₀ (inv_ne_zero hc.ne') h
    have hl := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj (fun t => G (t, ψ))
    rw [himg, abs_of_pos (inv_pos.mpr hc)] at hl
    exact hl
  let F : (Fin j → ℝ × ℝ) → ℝ≥0∞ := fun x =>
    if x ∈ domain j ∧ valid x then
      (∏ m : Fin j, ENNReal.ofReal (c * f (x m).2)) *
      ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi), (c * f θ) * suppFun (cell x) θ))
    else 0
  have hF_meas : Measurable F := measurable_integrand (measurable_const.mul hf_meas)
  have hrewrite : ∫⁻ x in domain j,
      (if valid x then
        (∏ m : Fin j, ENNReal.ofReal (c * f (x m).2)) *
        ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi), (c * f θ) * suppFun (cell x) θ))
      else 0) = ∫⁻ x in domain j, F x := by
    refine setLIntegral_congr_fun (measurableSet_domain j) fun x hx => ?_
    simp [F, hx]
  rw [hrewrite, lintegral_pi_change_of_vars hT_meas measurable_const h1 j F hF_meas]
  refine setLIntegral_congr_fun (measurableSet_domain j) fun x hx => ?_
  have hTx : (fun m => T (x m)) ∈ domain j := fun m _ => hT_maps (x m) (hx m (mem_univ m))
  have hcell_eq : cell (fun m => T (x m)) = (fun z : ℂ => ((c⁻¹ : ℝ) : ℂ) * z) '' cell x := by
    ext w
    simp only [cell, mem_iInter, mem_setOf_eq, mem_image, T]
    constructor
    · intro hw
      refine ⟨(c : ℂ) * w, fun m => ?_, ?_⟩
      · rw [proj_smul]
        have hm := hw m
        have hmul := mul_le_mul_of_nonneg_left hm hc.le
        have hcan : c * (c⁻¹ * (x m).1) = (x m).1 := by field_simp [hc.ne']
        linarith
      · rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_mul]
    · rintro ⟨z, hz, rfl⟩ m
      rw [proj_smul]
      exact mul_le_mul_of_nonneg_left (hz m) (inv_nonneg.mpr hc.le)
  have hvalid_iff : valid (fun m => T (x m)) ↔ valid x := by
    constructor
    · rintro ⟨hb, he⟩
      refine ⟨?_, fun m => (valid_edge_iff_real x m).mpr ?_⟩
      · obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
        rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
        refine ⟨c * max R 0, fun z hz => ?_⟩
        have hmem : ((c⁻¹ : ℝ) : ℂ) * z ∈ cell (fun m => T (x m)) := hcell_eq ▸ ⟨z, hz, rfl⟩
        have hd : ‖((c⁻¹ : ℝ) : ℂ) * z‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hmem
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)] at hd
        rw [Metric.mem_closedBall, dist_zero_right]
        have hle : c⁻¹ * ‖z‖ ≤ max R 0 := hd.trans (le_max_left R 0)
        have hmul := mul_le_mul_of_nonneg_left hle hc.le
        have hcan : c * (c⁻¹ * ‖z‖) = ‖z‖ := by field_simp [hc.ne']
        linarith
      · obtain ⟨w, hwm, hwk⟩ := (valid_edge_iff_real (fun m => T (x m)) m).mp (he m)
        refine ⟨(c : ℂ) * w, ?_, fun k hk => ?_⟩
        · rw [proj_smul]; dsimp [T] at hwm; rw [hwm]; field_simp [hc.ne']
        · rw [proj_smul]; dsimp [T] at hwk
          have hlt := mul_lt_mul_of_pos_left (hwk k hk) hc
          have hcan : c * (c⁻¹ * (x k).1) = (x k).1 := by field_simp [hc.ne']
          linarith
    · rintro ⟨hb, he⟩
      refine ⟨?_, fun m => (valid_edge_iff_real (fun m => T (x m)) m).mpr ?_⟩
      · obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
        rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
        refine ⟨c⁻¹ * max R 0, fun w hw => ?_⟩
        rw [hcell_eq] at hw
        obtain ⟨z, hz, rfl⟩ := hw
        have hd : ‖z‖ ≤ max R 0 := (by simpa [Metric.mem_closedBall] using hR hz : ‖z‖ ≤ R).trans (le_max_left R 0)
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
        exact mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hc.le)
      · obtain ⟨z, hzm, hzk⟩ := (valid_edge_iff_real x m).mp (he m)
        refine ⟨((c⁻¹ : ℝ) : ℂ) * z, ?_, fun k hk => ?_⟩
        · rw [proj_smul]; dsimp [T]; rw [hzm]
        · rw [proj_smul]; dsimp [T]; exact mul_lt_mul_of_pos_left (hzk k hk) (inv_pos.mpr hc)
  have hsupp_eq : ∀ θ, suppFun (cell (fun m => T (x m))) θ = c⁻¹ * suppFun (cell x) θ := by
    intro θ
    unfold suppFun
    rw [hcell_eq, ← Set.image_comp]
    have hcomp : (proj θ ∘ fun z : ℂ => ((c⁻¹ : ℝ) : ℂ) * z) = (fun t : ℝ => c⁻¹ * t) ∘ proj θ := by
      ext z; exact proj_smul θ c⁻¹ z
    rw [hcomp, Set.image_comp (fun t : ℝ => c⁻¹ * t) (proj θ)]
    exact Real.sSup_smul_of_nonneg (inv_nonneg.mpr hc.le) (proj θ '' cell x)
  by_cases hv : valid x
  · have hvT : valid (fun m => T (x m)) := hvalid_iff.mpr hv
    simp only [F, hTx, hvT, hv, and_self, ↓reduceIte]
    dsimp only [T]
    rw [← mul_assoc]
    congr 1
    · change (∏ _m : Fin j, ENNReal.ofReal c⁻¹) * (∏ m : Fin j, ENNReal.ofReal (c * f (x m).2)) = _
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
      congr 1; field_simp [hc.ne']
    · congr 3
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [hsupp_eq θ]
      field_simp [hc.ne']
  · have hvT : ¬ valid (fun m => T (x m)) := fun h => hv (hvalid_iff.mp h)
    simp [F, hvT, hv]

-- Part 5: Smooth diffeomorphism `phi b` and affine stretch

private def Rfun (b θ : ℝ) : ℝ := Real.sqrt (b ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2)

private lemma Rfun_pos {b : ℝ} (hb : 0 < b) (θ : ℝ) : 0 < Rfun b θ := by
  unfold Rfun
  apply Real.sqrt_pos.mpr
  have hm : 0 < min (b ^ 2) 1 := lt_min (sq_pos_of_pos hb) zero_lt_one
  have h1 := mul_le_mul_of_nonneg_right (min_le_left (b ^ 2) 1) (sq_nonneg (Real.cos θ))
  have h2 := mul_le_mul_of_nonneg_right (min_le_right (b ^ 2) 1) (sq_nonneg (Real.sin θ))
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith

private lemma Rfun_cont {b : ℝ} : Continuous (Rfun b) := by
  unfold Rfun; fun_prop

private def phi (b θ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..θ, b / (b ^ 2 * Real.cos u ^ 2 + Real.sin u ^ 2)

private lemma hasDerivAt_phi {b : ℝ} (hb : 0 < b) (θ : ℝ) :
    HasDerivAt (phi b) (b / (b ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2)) θ := by
  unfold phi
  have hcont : Continuous (fun u : ℝ => b / (b ^ 2 * Real.cos u ^ 2 + Real.sin u ^ 2)) :=
    continuous_const.div (by fun_prop) (fun u => (Real.sqrt_pos.mp (Rfun_pos hb u)).ne')
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 θ)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 θ)) hcont.continuousAt

private lemma phi_cont {b : ℝ} (hb : 0 < b) : Continuous (phi b) :=
  continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_phi hb θ).continuousAt

private lemma phi_strictMono {b : ℝ} (hb : 0 < b) : StrictMono (phi b) := by
  refine strictMono_of_deriv_pos fun t => ?_
  rw [(hasDerivAt_phi hb t).deriv]
  exact div_pos hb (Real.sqrt_pos.mp (Rfun_pos hb t))

private lemma cos_sin_phi {b : ℝ} (hb : 0 < b) (θ : ℝ) :
    Real.cos (phi b θ) = b * Real.cos θ / Rfun b θ ∧
    Real.sin (phi b θ) = Real.sin θ / Rfun b θ := by
  let u (t : ℝ) : ℝ := b * Real.cos t / Rfun b t
  let v (t : ℝ) : ℝ := Real.sin t / Rfun b t
  let w (t : ℝ) : ℝ := (u t - Real.cos (phi b t)) ^ 2 + (v t - Real.sin (phi b t)) ^ 2
  have hw0 : w 0 = 0 := by
    dsimp [w, u, v, phi, Rfun]
    simp [hb.le, hb.ne']
  have hR_deriv : ∀ t : ℝ, HasDerivAt (Rfun b) ((1 - b ^ 2) * Real.sin t * Real.cos t / Rfun b t) t := by
    intro t
    have hq_pos : 0 < b ^ 2 * Real.cos t ^ 2 + Real.sin t ^ 2 := Real.sqrt_pos.mp (Rfun_pos hb t)
    have hd1 : HasDerivAt (fun t => b ^ 2 * Real.cos t ^ 2 + Real.sin t ^ 2)
        (b ^ 2 * (2 * Real.cos t * (-Real.sin t)) + 2 * Real.sin t * Real.cos t) t :=
      ((((Real.hasDerivAt_cos t).pow 2).const_mul (b ^ 2)).add ((Real.hasDerivAt_sin t).pow 2)).congr_deriv
        (by simp)
    have hd2 : HasDerivAt (Rfun b) ((1 - b ^ 2) * Real.sin t * Real.cos t / Rfun b t) t :=
      (hd1.sqrt hq_pos.ne').congr_deriv (by
        unfold Rfun
        field_simp [(Real.sqrt_pos.mpr hq_pos).ne']
        ring)
    exact hd2
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (-(b / (b ^ 2 * Real.cos t ^ 2 + Real.sin t ^ 2)) * v t) t := by
    intro t
    have hRpos := Rfun_pos hb t
    have hRsq : Rfun b t ^ 2 = b ^ 2 * Real.cos t ^ 2 + Real.sin t ^ 2 :=
      Real.sq_sqrt (Real.sqrt_pos.mp hRpos).le
    refine (((Real.hasDerivAt_cos t).const_mul b).div (hR_deriv t) hRpos.ne').congr_deriv ?_
    have hcs := Real.cos_sq_add_sin_sq t
    dsimp [v]
    rw [← hRsq]
    field_simp [hRpos.ne']
    rw [hRsq]
    linear_combination -Real.sin t * hcs
  have hv_deriv : ∀ t : ℝ, HasDerivAt v ((b / (b ^ 2 * Real.cos t ^ 2 + Real.sin t ^ 2)) * u t) t := by
    intro t
    have hRpos := Rfun_pos hb t
    have hRsq : Rfun b t ^ 2 = b ^ 2 * Real.cos t ^ 2 + Real.sin t ^ 2 :=
      Real.sq_sqrt (Real.sqrt_pos.mp hRpos).le
    refine ((Real.hasDerivAt_sin t).div (hR_deriv t) hRpos.ne').congr_deriv ?_
    have hcs := Real.cos_sq_add_sin_sq t
    dsimp [u]
    rw [← hRsq]
    field_simp [hRpos.ne']
    rw [hRsq]
    linear_combination b ^ 2 * Real.cos t * hcs
  have hw_deriv : ∀ t : ℝ, HasDerivAt w 0 t := by
    intro t
    have hphi := hasDerivAt_phi hb t
    have hc := (Real.hasDerivAt_cos (phi b t)).comp t hphi
    have hs := (Real.hasDerivAt_sin (phi b t)).comp t hphi
    refine ((((hu_deriv t).sub hc).pow 2).add (((hv_deriv t).sub hs).pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Pi.sub_apply, Function.comp_apply]
    ring
  have hw_const : w θ = w 0 := is_const_of_deriv_eq_zero (fun t => (hw_deriv t).differentiableAt)
    (fun t => (hw_deriv t).deriv) θ 0
  rw [hw0] at hw_const
  dsimp [w] at hw_const
  have h1 : u θ - Real.cos (phi b θ) = 0 := by
    nlinarith [sq_nonneg (u θ - Real.cos (phi b θ)), sq_nonneg (v θ - Real.sin (phi b θ))]
  have h2 : v θ - Real.sin (phi b θ) = 0 := by
    nlinarith [sq_nonneg (u θ - Real.cos (phi b θ)), sq_nonneg (v θ - Real.sin (phi b θ))]
  exact ⟨by linarith, by linarith⟩

private lemma phi_two_pi {b : ℝ} (hb : 0 < b) : phi b (2 * Real.pi) = 2 * Real.pi := by
  have hpi2 : phi b (Real.pi / 2) = Real.pi / 2 := by
    have hcs := cos_sin_phi hb (Real.pi / 2)
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_div] at hcs
    have hR : Rfun b (Real.pi / 2) = 1 := by unfold Rfun; simp
    rw [hR, div_one] at hcs
    have hpos : 0 < phi b (Real.pi / 2) := by
      have h0 : phi b 0 = 0 := by simp [phi]
      rw [← h0]; exact phi_strictMono hb (by positivity)
    have hlt_pi : phi b (Real.pi / 2) < Real.pi := by
      by_contra hge
      push_neg at hge
      have hne : phi b (Real.pi / 2) ≠ Real.pi := by
        intro heq; rw [heq, Real.sin_pi] at hcs; linarith [hcs.2]
      have hgt : Real.pi < phi b (Real.pi / 2) := lt_of_le_of_ne hge hne.symm
      have hmem : Real.pi ∈ Set.Icc (phi b 0) (phi b (Real.pi / 2)) := by
        simp only [phi, intervalIntegral.integral_same, mem_Icc]
        exact ⟨Real.pi_pos.le, hgt.le⟩
      obtain ⟨t, ht, hpt⟩ := intermediate_value_Icc (by positivity) (phi_cont hb).continuousOn hmem
      have ht0 : 0 < t := by
        by_contra h0; push_neg at h0
        have heq : t = 0 := le_antisymm h0 ht.1
        rw [heq] at hpt; simp [phi] at hpt; linarith [Real.pi_pos]
      have ht1 : t < Real.pi / 2 := by
        by_contra h1; push_neg at h1
        have heq : t = Real.pi / 2 := le_antisymm ht.2 h1
        rw [heq] at hpt; linarith
      have hsin := (cos_sin_phi hb t).2
      rw [hpt, Real.sin_pi] at hsin
      have hsin_pos : 0 < Real.sin t / Rfun b t :=
        div_pos (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])) (Rfun_pos hb t)
      linarith
    have hcos_eq : Real.cos (phi b (Real.pi / 2)) = Real.cos (Real.pi / 2) := by
      rw [hcs.1, Real.cos_pi_div_two]
    exact Real.injOn_cos ⟨hpos.le, hlt_pi.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos_eq
  let F : ℝ → ℝ := fun u => b / (b ^ 2 * Real.cos u ^ 2 + Real.sin u ^ 2)
  have hF_cont : Continuous F :=
    continuous_const.div (by fun_prop) (fun u => (Real.sqrt_pos.mp (Rfun_pos hb u)).ne')
  have hpi : phi b Real.pi = Real.pi := by
    unfold phi
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
      (hF_cont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)).symm
    change ∫ u in (0 : ℝ)..Real.pi, F u = Real.pi
    rw [hsplit]
    have h2 : ∫ u in (Real.pi / 2)..Real.pi, F u = ∫ u in (0 : ℝ)..(Real.pi / 2), F u := by
      have hsub := intervalIntegral.integral_comp_sub_left F Real.pi (a := 0) (b := Real.pi / 2)
      have h1 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      simp only [sub_zero, h1] at hsub
      rw [← hsub]
      congr 1; ext u; dsimp [F]; simp [Real.cos_pi_sub, Real.sin_pi_sub]
    rw [h2]
    change phi b (Real.pi / 2) + phi b (Real.pi / 2) = Real.pi
    rw [hpi2]; ring
  unfold phi
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hF_cont.intervalIntegrable (μ := volume) 0 Real.pi)
    (hF_cont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))).symm
  change ∫ u in (0 : ℝ)..(2 * Real.pi), F u = 2 * Real.pi
  rw [hsplit]
  have h2 : ∫ u in Real.pi..(2 * Real.pi), F u = ∫ u in (0 : ℝ)..Real.pi, F u := by
    have hsub := intervalIntegral.integral_comp_add_right F Real.pi (a := 0) (b := Real.pi)
    have h1 : Real.pi + Real.pi = 2 * Real.pi := by ring
    simp only [zero_add, h1] at hsub
    rw [← hsub]
    congr 1; ext u; dsimp [F]; simp [Real.cos_add_pi, Real.sin_add_pi]
  rw [h2]
  change phi b Real.pi + phi b Real.pi = 2 * Real.pi
  rw [hpi]; ring

private lemma phi_image_Ioo {b : ℝ} (hb : 0 < b) :
    phi b '' Set.Ioo (0 : ℝ) (2 * Real.pi) = Set.Ioo (0 : ℝ) (2 * Real.pi) := by
  have h0 : phi b 0 = 0 := by simp [phi]
  have h2 : phi b (2 * Real.pi) = 2 * Real.pi := phi_two_pi hb
  ext y
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨x, ⟨hx0, hx2⟩, rfl⟩
    exact ⟨h0 ▸ phi_strictMono hb hx0, h2 ▸ phi_strictMono hb hx2⟩
  · rintro ⟨hy0, hy2⟩
    have hmem : y ∈ Set.Icc (phi b 0) (phi b (2 * Real.pi)) := by rw [h0, h2]; exact ⟨hy0.le, hy2.le⟩
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc (by positivity) (phi_cont hb).continuousOn hmem
    refine ⟨x, ⟨?_, ?_⟩, rfl⟩
    · exact lt_of_le_of_ne hx.1 (fun h => by rw [← h, h0] at hy0; linarith)
    · exact lt_of_le_of_ne hx.2 (fun h => by rw [h, h2] at hy2; linarith)

private lemma g_pos {b : ℝ} (hb : 0 < b) (ψ : ℝ) : 0 < g b ψ := by
  unfold g
  have h1 : 0 < Real.cos ψ ^ 2 / b ^ 2 + Real.sin ψ ^ 2 := by
    have hm : 0 < min (1 / b ^ 2) 1 := lt_min (one_div_pos.mpr (sq_pos_of_pos hb)) zero_lt_one
    have ha := mul_le_mul_of_nonneg_right (min_le_left (1 / b ^ 2) 1) (sq_nonneg (Real.cos ψ))
    have hc := mul_le_mul_of_nonneg_right (min_le_right (1 / b ^ 2) 1) (sq_nonneg (Real.sin ψ))
    have hcs := Real.cos_sq_add_sin_sq ψ
    have heq : 1 / b ^ 2 * Real.cos ψ ^ 2 = Real.cos ψ ^ 2 / b ^ 2 := by ring
    nlinarith
  have h2 : 0 < Real.sqrt (b ^ 4 * Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by
    apply Real.sqrt_pos.mpr
    have hm : 0 < min (b ^ 4) 1 := lt_min (pow_pos hb 4) zero_lt_one
    have ha := mul_le_mul_of_nonneg_right (min_le_left (b ^ 4) 1) (sq_nonneg (Real.cos ψ))
    have hc := mul_le_mul_of_nonneg_right (min_le_right (b ^ 4) 1) (sq_nonneg (Real.sin ψ))
    have hcs := Real.cos_sq_add_sin_sq ψ
    nlinarith
  exact one_div_pos.mpr (mul_pos h1 h2)

private lemma g_cont {b : ℝ} (hb : 0 < b) : Continuous (g b) := by
  unfold g
  refine continuous_const.div ((by fun_prop : Continuous fun ψ => Real.cos ψ ^ 2 / b ^ 2 + Real.sin ψ ^ 2).mul
    (Real.continuous_sqrt.comp (by fun_prop))) fun ψ => ?_
  have hp := g_pos hb ψ; unfold g at hp; exact (one_div_pos.mp hp).ne'

private lemma meanG_pos {b : ℝ} (hb : 0 < b) : 0 < meanG b := by
  unfold meanG
  refine mul_pos (div_pos (by norm_num) Real.pi_pos) ?_
  exact intervalIntegral.integral_pos (by positivity) (g_cont hb).continuousOn
    (fun ψ _ => (g_pos hb ψ).le) ⟨0, ⟨le_rfl, by positivity⟩, g_pos hb 0⟩

private lemma g_comp_phi_eq {b : ℝ} (hb : 0 < b) (hb1 : b < 1) (θ : ℝ) :
    (b / Rfun b θ ^ 3) * ((1 / (Real.pi ^ 2 * b)) * g b (phi b θ)) =
      rad (Real.sqrt (1 - b ^ 6)) θ := by
  have hcs := cos_sin_phi hb θ
  have hRpos := Rfun_pos hb θ
  have hRsq : Rfun b θ ^ 2 = b ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 :=
    Real.sq_sqrt (Real.sqrt_pos.mp hRpos).le
  have hb6 : 0 < 1 - b ^ 6 := sub_pos.mpr (pow_lt_one₀ hb.le hb1 (by norm_num))
  have hsq1 : Real.sqrt (1 - b ^ 6) ^ 2 = 1 - b ^ 6 := Real.sq_sqrt hb6.le
  have hden1 : Real.cos (phi b θ) ^ 2 / b ^ 2 + Real.sin (phi b θ) ^ 2 = 1 / Rfun b θ ^ 2 := by
    rw [hcs.1, hcs.2]
    have h1 := Real.cos_sq_add_sin_sq θ
    field_simp [hb.ne', hRpos.ne']
    nlinarith [h1]
  have hden2 : Real.sqrt (b ^ 4 * Real.cos (phi b θ) ^ 2 + Real.sin (phi b θ) ^ 2) =
      Real.sqrt (1 - (1 - b ^ 6) * Real.cos θ ^ 2) / Rfun b θ := by
    rw [hcs.1, hcs.2]
    have hin : b ^ 4 * (b * Real.cos θ / Rfun b θ) ^ 2 + (Real.sin θ / Rfun b θ) ^ 2 =
        (1 - (1 - b ^ 6) * Real.cos θ ^ 2) / Rfun b θ ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq θ
      field_simp [hRpos.ne']
      nlinarith [h1]
    rw [hin, Real.sqrt_div (by
      have h1 := Real.cos_sq_add_sin_sq θ
      nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ), pow_pos hb 6]),
      Real.sqrt_sq hRpos.le]
  unfold g rad
  rw [hden1, hden2, hsq1]
  have hsq_pos : 0 < Real.sqrt (1 - (1 - b ^ 6) * Real.cos θ ^ 2) := by
    apply Real.sqrt_pos.mpr
    have h1 := Real.cos_sq_add_sin_sq θ
    have hm : 0 < min (b ^ 6) 1 := lt_min (pow_pos hb 6) zero_lt_one
    have ha := mul_le_mul_of_nonneg_right (min_le_left (b ^ 6) 1) (sq_nonneg (Real.cos θ))
    have hc := mul_le_mul_of_nonneg_right (min_le_right (b ^ 6) 1) (sq_nonneg (Real.sin θ))
    nlinarith
  field_simp [hb.ne', hRpos.ne', Real.pi_ne_zero, hsq_pos.ne']

private lemma localProbENN_affine {b : ℝ} (hb : 0 < b) (hb1 : b < 1) (j : ℕ) :
    localProbENN (fun ψ => g b ψ / meanG b) j =
      localProbENN (rad (Real.sqrt (1 - b ^ 6))) j := by
  have hm_pos := meanG_pos hb
  have hc_pos : 0 < meanG b / (Real.pi ^ 2 * b) := by positivity
  have hscale : localProbENN (fun ψ => (1 / (Real.pi ^ 2 * b)) * g b ψ) j =
      localProbENN (fun ψ => g b ψ / meanG b) j := by
    have h1 := localProbENN_const_mul hc_pos ((g_cont hb).div_const (meanG b)).measurable
      (fun ψ => div_nonneg (g_pos hb ψ).le hm_pos.le) j
    rw [← h1]
    congr 1; ext ψ; field_simp [hm_pos.ne', hb.ne', Real.pi_ne_zero]
  rw [← hscale]
  unfold localProbENN
  congr 1
  let f1 (ψ : ℝ) : ℝ := (1 / (Real.pi ^ 2 * b)) * g b ψ
  let T : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 / Rfun b p.2, phi b p.2)
  let J : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (b / Rfun b p.2 ^ 3)
  have hT_meas : Measurable T :=
    (measurable_fst.div (Rfun_cont.measurable.comp measurable_snd)).prodMk
      ((phi_cont hb).measurable.comp measurable_snd)
  have hJ_meas : Measurable J :=
    ENNReal.measurable_ofReal.comp (measurable_const.div ((Rfun_cont.measurable.comp measurable_snd).pow_const 3))
  have hT_maps : ∀ p ∈ D1, T p ∈ D1 := by
    intro p hp
    refine ⟨div_pos hp.1 (Rfun_pos hb p.2), ?_⟩
    rw [← phi_image_Ioo hb]
    exact ⟨p.2, hp.2, rfl⟩
  have h1 : ∀ G : ℝ × ℝ → ℝ≥0∞, Measurable G →
      ∫⁻ p in D1, G p = ∫⁻ p in D1, J p * G (T p) := by
    intro G hG
    rw [D1, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_symm G hG.aemeasurable,
      lintegral_prod_symm (fun p => J p * G (T p)) (hJ_meas.mul (hG.comp hT_meas)).aemeasurable]
    have hphi_deriv : ∀ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
        HasDerivWithinAt (phi b) (b / (b ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2)) (Set.Ioo 0 (2 * Real.pi)) θ :=
      fun θ _ => (hasDerivAt_phi hb θ).hasDerivWithinAt
    have hphi_inj : Set.InjOn (phi b) (Set.Ioo (0 : ℝ) (2 * Real.pi)) :=
      (phi_strictMono hb).injective.injOn
    have hIoo_meas : MeasurableSet (Set.Ioo (0 : ℝ) (2 * Real.pi)) := measurableSet_Ioo
    conv_lhs => rw [← phi_image_Ioo hb]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul hIoo_meas hphi_deriv hphi_inj]
    refine setLIntegral_congr_fun hIoo_meas fun θ _ => ?_
    have hRpos := Rfun_pos hb θ
    have hRsq : Rfun b θ ^ 2 = b ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 :=
      Real.sq_sqrt (Real.sqrt_pos.mp hRpos).le
    have hphi_pos : 0 < b / (b ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) :=
      div_pos hb (Real.sqrt_pos.mp hRpos)
    rw [abs_of_pos hphi_pos]
    have himg_t : (fun t : ℝ => t / Rfun b θ) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext u; simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact div_pos ht hRpos
      · intro hu; exact ⟨u * Rfun b θ, mul_pos hu hRpos, by field_simp [hRpos.ne']⟩
    have ht_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun t : ℝ => t / Rfun b θ) (1 / Rfun b θ) (Set.Ioi 0) t := by
      intro t _
      have h : HasDerivAt (fun t : ℝ => t / Rfun b θ) (1 / Rfun b θ) t :=
        ((hasDerivAt_id t).div_const (Rfun b θ)).congr_deriv (by simp)
      exact h.hasDerivWithinAt
    have ht_inj : Set.InjOn (fun t : ℝ => t / Rfun b θ) (Set.Ioi (0 : ℝ)) :=
      fun t1 _ t2 _ h => (div_left_inj' hRpos.ne').mp h
    have hIoi_meas : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
    conv_lhs => rw [← himg_t]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul hIoi_meas ht_deriv ht_inj,
      abs_of_pos (one_div_pos.mpr hRpos)]
    have hm_inner : Measurable (fun x : ℝ => ENNReal.ofReal (1 / Rfun b θ) * G (x / Rfun b θ, phi b θ)) :=
      measurable_const.mul (hG.comp ((measurable_id.div_const (Rfun b θ)).prodMk measurable_const))
    rw [← lintegral_const_mul _ hm_inner]
    refine setLIntegral_congr_fun hIoi_meas fun t _ => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hphi_pos.le]
    dsimp [J, T]
    congr 2
    rw [← hRsq]
    field_simp [hRpos.ne']
  let F : (Fin j → ℝ × ℝ) → ℝ≥0∞ := fun x =>
    if x ∈ domain j ∧ valid x then
      (∏ m : Fin j, ENNReal.ofReal (f1 (x m).2)) *
      ENNReal.ofReal (Real.exp (- ∫ ψ in (0 : ℝ)..(2 * Real.pi), f1 ψ * suppFun (cell x) ψ))
    else 0
  have hF_meas : Measurable F := measurable_integrand (measurable_const.mul (g_cont hb).measurable)
  have hrewrite : ∫⁻ x in domain j,
      (if valid x then
        (∏ m : Fin j, ENNReal.ofReal (f1 (x m).2)) *
        ENNReal.ofReal (Real.exp (- ∫ ψ in (0 : ℝ)..(2 * Real.pi), f1 ψ * suppFun (cell x) ψ))
      else 0) = ∫⁻ x in domain j, F x :=
    setLIntegral_congr_fun (measurableSet_domain j) fun x hx => by simp [F, hx]
  rw [hrewrite, lintegral_pi_change_of_vars hT_meas hJ_meas h1 j F hF_meas]
  refine setLIntegral_congr_fun (measurableSet_domain j) fun x hx => ?_
  have hTx : (fun m => T (x m)) ∈ domain j := fun m _ => hT_maps (x m) (hx m (mem_univ m))
  let A (z : ℂ) : ℂ := ⟨z.re / b, z.im⟩
  let Ainv (w : ℂ) : ℂ := ⟨b * w.re, w.im⟩
  have hproj_A : ∀ θ z, proj (phi b θ) (A z) = proj θ z / Rfun b θ := by
    intro θ z
    unfold proj; dsimp [A]
    rw [(cos_sin_phi hb θ).1, (cos_sin_phi hb θ).2]
    field_simp [hb.ne', (Rfun_pos hb θ).ne']
  have hcell_eq : cell (fun m => T (x m)) = A '' cell x := by
    ext w
    simp only [cell, mem_iInter, mem_setOf_eq, mem_image, T]
    constructor
    · intro hw
      refine ⟨Ainv w, fun m => ?_, by apply Complex.ext <;> simp [A, Ainv, hb.ne']⟩
      have hA : A (Ainv w) = w := by apply Complex.ext <;> simp [A, Ainv, hb.ne']
      have hm := hw m
      rw [← hA, hproj_A] at hm
      exact (div_le_div_iff_of_pos_right (Rfun_pos hb (x m).2)).mp hm
    · rintro ⟨z, hz, rfl⟩ m
      rw [hproj_A]
      exact div_le_div_of_nonneg_right (hz m) (Rfun_pos hb (x m).2).le
  have hvalid_iff : valid (fun m => T (x m)) ↔ valid x := by
    have hA_norm : ∀ z : ℂ, ‖A z‖ ≤ max (1 / b) 1 * ‖z‖ := by
      intro z
      have hM0 : 0 ≤ max (1 / b) 1 := (le_max_right (1 / b) 1).trans' zero_le_one
      have h1 : ‖A z‖ ^ 2 ≤ (max (1 / b) 1 * ‖z‖) ^ 2 := by
        rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        dsimp [A]
        have hM1 : (1 / b) ^ 2 ≤ max (1 / b) 1 ^ 2 := by
          have := le_max_left (1 / b) 1; nlinarith [one_div_pos.mpr hb]
        have hM2 : 1 ^ 2 ≤ max (1 / b) 1 ^ 2 := by
          have := le_max_right (1 / b) 1; nlinarith
        have hdiv : z.re / b * (z.re / b) = (1 / b) ^ 2 * (z.re * z.re) := by ring
        have hzr : 0 ≤ z.re * z.re := mul_self_nonneg z.re
        have hzi : 0 ≤ z.im * z.im := mul_self_nonneg z.im
        nlinarith
      nlinarith [norm_nonneg (A z), norm_nonneg z, mul_nonneg hM0 (norm_nonneg z)]
    have hAinv_norm : ∀ w : ℂ, ‖Ainv w‖ ≤ max b 1 * ‖w‖ := by
      intro w
      have hM0 : 0 ≤ max b 1 := (le_max_right b 1).trans' zero_le_one
      have h1 : ‖Ainv w‖ ^ 2 ≤ (max b 1 * ‖w‖) ^ 2 := by
        rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        dsimp [Ainv]
        have hM1 : b ^ 2 ≤ max b 1 ^ 2 := by have := le_max_left b 1; nlinarith
        have hM2 : 1 ^ 2 ≤ max b 1 ^ 2 := by have := le_max_right b 1; nlinarith
        have hwr : 0 ≤ w.re * w.re := mul_self_nonneg w.re
        have hwi : 0 ≤ w.im * w.im := mul_self_nonneg w.im
        have hbm : b * w.re * (b * w.re) = b ^ 2 * (w.re * w.re) := by ring
        nlinarith
      nlinarith [norm_nonneg (Ainv w), norm_nonneg w, mul_nonneg hM0 (norm_nonneg w)]
    constructor
    · rintro ⟨hbd, hed⟩
      refine ⟨?_, fun m => (valid_edge_iff_real x m).mpr ?_⟩
      · obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℂ)
        rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
        refine ⟨max b 1 * max R 0, fun z hz => ?_⟩
        have hAz : A z ∈ cell (fun m => T (x m)) := hcell_eq ▸ ⟨z, hz, rfl⟩
        have hnorm : ‖A z‖ ≤ max R 0 := (by simpa [Metric.mem_closedBall] using hR hAz : ‖A z‖ ≤ R).trans (le_max_left R 0)
        have hAA : Ainv (A z) = z := by
          apply Complex.ext
          · dsimp [A, Ainv]; exact mul_div_cancel₀ z.re hb.ne'
          · rfl
        rw [Metric.mem_closedBall, dist_zero_right, ← hAA]
        exact (hAinv_norm (A z)).trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
      · obtain ⟨w, hwm, hwk⟩ := (valid_edge_iff_real (fun m => T (x m)) m).mp (hed m)
        have hA : A (Ainv w) = w := by
          apply Complex.ext
          · dsimp [A, Ainv]; exact mul_div_cancel_left₀ w.re hb.ne'
          · rfl
        refine ⟨Ainv w, ?_, fun k hk => ?_⟩
        · dsimp [T] at hwm; rw [← hA, hproj_A] at hwm
          exact (div_left_inj' (Rfun_pos hb (x m).2).ne').mp hwm
        · dsimp [T] at hwk; have hk' := hwk k hk; rw [← hA, hproj_A] at hk'
          exact (div_lt_div_iff_of_pos_right (Rfun_pos hb (x k).2)).mp hk'
    · rintro ⟨hbd, hed⟩
      refine ⟨?_, fun m => (valid_edge_iff_real (fun m => T (x m)) m).mpr ?_⟩
      · obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℂ)
        rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
        refine ⟨max (1 / b) 1 * max R 0, fun w hw => ?_⟩
        rw [hcell_eq] at hw; obtain ⟨z, hz, rfl⟩ := hw
        have hnorm : ‖z‖ ≤ max R 0 := (by simpa [Metric.mem_closedBall] using hR hz : ‖z‖ ≤ R).trans (le_max_left R 0)
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hA_norm z).trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
      · obtain ⟨z, hzm, hzk⟩ := (valid_edge_iff_real x m).mp (hed m)
        refine ⟨A z, ?_, fun k hk => ?_⟩
        · dsimp [T]; rw [hproj_A, hzm]
        · dsimp [T]; rw [hproj_A]; exact div_lt_div_of_pos_right (hzk k hk) (Rfun_pos hb (x k).2)
  have hsupp_eq : ∀ θ, suppFun (cell (fun m => T (x m))) (phi b θ) = suppFun (cell x) θ / Rfun b θ := by
    intro θ
    unfold suppFun
    rw [hcell_eq, ← Set.image_comp]
    have hcomp : (proj (phi b θ) ∘ A) = (fun t : ℝ => (Rfun b θ)⁻¹ * t) ∘ proj θ := by
      ext z; simp [Function.comp_apply, hproj_A, div_eq_inv_mul]
    rw [hcomp, Set.image_comp (fun t : ℝ => (Rfun b θ)⁻¹ * t) (proj θ), div_eq_inv_mul]
    exact Real.sSup_smul_of_nonneg (inv_nonneg.mpr (Rfun_pos hb θ).le) (proj θ '' cell x)
  by_cases hv : valid x
  · have hvT : valid (fun m => T (x m)) := hvalid_iff.mpr hv
    simp only [F, hTx, hvT, hv, and_self, ↓reduceIte]
    dsimp only [T, J]
    rw [← mul_assoc]
    congr 1
    · rw [← Finset.prod_mul_distrib (f := fun m : Fin j => ENNReal.ofReal (b / Rfun b (x m).2 ^ 3))
        (g := fun m : Fin j => ENNReal.ofReal (f1 (phi b (x m).2)))]
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [← ENNReal.ofReal_mul (div_nonneg hb.le (pow_nonneg (Rfun_pos hb (x m).2).le 3))]
      congr 1
      exact g_comp_phi_eq hb hb1 (x m).2
    · congr 3
      have hsupp_contT := suppFun_continuous ⟨0, zero_mem_cell hTx⟩ hvT.1
      have hcomp := intervalIntegral.integral_comp_mul_deriv
        (a := (0 : ℝ)) (b := 2 * Real.pi) (f := phi b)
        (f' := fun θ => b / (b ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2))
        (g := fun ψ => f1 ψ * suppFun (cell (fun m => T (x m))) ψ)
        (fun θ _ => hasDerivAt_phi hb θ)
        ((continuous_const.div (by fun_prop) (fun θ => (Real.sqrt_pos.mp (Rfun_pos hb θ)).ne')).continuousOn)
        ((continuous_const.mul (g_cont hb)).mul hsupp_contT)
      have h0 : phi b 0 = 0 := by simp [phi]
      rw [h0, phi_two_pi hb] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [Function.comp_apply]
      rw [hsupp_eq θ]
      have hRpos := Rfun_pos hb θ
      have hRsq : Rfun b θ ^ 2 = b ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 :=
        Real.sq_sqrt (Real.sqrt_pos.mp hRpos).le
      have hmul : (f1 (phi b θ) * (suppFun (cell x) θ / Rfun b θ)) * (b / (b ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2)) =
          ((b / Rfun b θ ^ 3) * f1 (phi b θ)) * suppFun (cell x) θ := by
        rw [← hRsq]; field_simp [hRpos.ne']
      rw [hmul, g_comp_phi_eq hb hb1 θ]
  · have hvT : ¬ valid (fun m => T (x m)) := fun h => hv (hvalid_iff.mp h)
    simp [F, hvT, hv]

-- Part 6: Rotational Jensen inequality

private lemma g_symm_int {b : ℝ} (hb : 0 < b) (F : ℝ → ℝ) (hF_cont : Continuous F)
    (hF_symm : ∀ ψ, F (Real.pi - ψ) = F ψ) (hF_per : ∀ ψ, F (ψ + Real.pi) = F ψ) :
    ∫ ψ in (0 : ℝ)..(2 * Real.pi), F ψ = 4 * ∫ ψ in (0 : ℝ)..(Real.pi / 2), F ψ := by
  have h1 : ∫ ψ in (0 : ℝ)..(2 * Real.pi), F ψ = 2 * ∫ ψ in (0 : ℝ)..Real.pi, F ψ := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) 0 Real.pi)
      (hF_cont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))).symm
    rw [hsplit]
    have h2 : ∫ ψ in Real.pi..(2 * Real.pi), F ψ = ∫ ψ in (0 : ℝ)..Real.pi, F ψ := by
      have hsub := intervalIntegral.integral_comp_add_right F Real.pi (a := 0) (b := Real.pi)
      have hpi : Real.pi + Real.pi = 2 * Real.pi := by ring
      simp only [zero_add, hpi] at hsub
      rw [← hsub]; congr 1; ext ψ; exact hF_per ψ
    rw [h2]; ring
  have h2 : ∫ ψ in (0 : ℝ)..Real.pi, F ψ = 2 * ∫ ψ in (0 : ℝ)..(Real.pi / 2), F ψ := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
      (hF_cont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)).symm
    rw [hsplit]
    have h3 : ∫ ψ in (Real.pi / 2)..Real.pi, F ψ = ∫ ψ in (0 : ℝ)..(Real.pi / 2), F ψ := by
      have hsub := intervalIntegral.integral_comp_sub_left F Real.pi (a := 0) (b := Real.pi / 2)
      have hpi : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      simp only [sub_zero, hpi] at hsub
      rw [← hsub]; congr 1; ext ψ; exact hF_symm ψ
    rw [h3]; ring
  linarith

private lemma jensen_exp_circle (F : ℝ → ℝ) (hF_cont : Continuous F) :
    Real.exp ((2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), F α) ≤
      (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), Real.exp (F α) := by
  let m : ℝ := (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), F α
  have hle : ∫ α in (0 : ℝ)..(2 * Real.pi), Real.exp m * (1 + (F α - m)) ≤
      ∫ α in (0 : ℝ)..(2 * Real.pi), Real.exp (F α) := by
    refine intervalIntegral.integral_mono_on (by positivity)
      ((continuous_const.mul (continuous_const.add (hF_cont.sub continuous_const))).intervalIntegrable _ _)
      ((Real.continuous_exp.comp hF_cont).intervalIntegrable _ _) fun α _ => ?_
    have h1 := Real.add_one_le_exp (F α - m)
    have h2 : Real.exp m * (1 + (F α - m)) ≤ Real.exp m * Real.exp (F α - m) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos m).le
    rw [← Real.exp_add, add_sub_cancel] at h2
    exact h2
  have heval : ∫ α in (0 : ℝ)..(2 * Real.pi), Real.exp m * (1 + (F α - m)) =
      (2 * Real.pi) * Real.exp m := by
    have hrw : (fun α => Real.exp m * (1 + (F α - m))) =
        fun α => Real.exp m * (1 - m) + Real.exp m * F α := by ext α; ring
    rw [hrw, intervalIntegral.integral_add intervalIntegrable_const (hF_cont.intervalIntegrable _ _ |>.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp only [sub_zero, smul_eq_mul]
    have hm : ∫ α in (0 : ℝ)..(2 * Real.pi), F α = (2 * Real.pi) * m := by
      dsimp [m]; field_simp [Real.pi_ne_zero]
    rw [hm]; ring
  rw [heval] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
  have hcan : (2 * Real.pi)⁻¹ * (2 * Real.pi * Real.exp m) = Real.exp m := by
    field_simp [Real.pi_ne_zero]
  linarith

private lemma localProbENN_rot_jensen {b : ℝ} (hb : 0 < b) (j : ℕ) :
    localProbENN (fun _ => 1) j * ENNReal.ofReal (Real.exp (-(divD b * (j : ℝ)))) ≤
      localProbENN (fun ψ => g b ψ / meanG b) j := by
  let h (ψ : ℝ) : ℝ := g b ψ / meanG b
  have hm_pos := meanG_pos hb
  have hh_pos : ∀ ψ, 0 < h ψ := fun ψ => div_pos (g_pos hb ψ) hm_pos
  have hh_cont : Continuous h := (g_cont hb).div_const (meanG b)
  have hh_symm : ∀ ψ, h (Real.pi - ψ) = h ψ := fun ψ => by
    dsimp [h]; unfold g; simp [Real.cos_pi_sub, Real.sin_pi_sub]
  have hh_per_pi : ∀ ψ, h (ψ + Real.pi) = h ψ := fun ψ => by
    dsimp [h]; unfold g; simp [Real.cos_add_pi, Real.sin_add_pi]
  have hh_per : Function.Periodic h (2 * Real.pi) := fun ψ => by
    have : ψ + 2 * Real.pi = (ψ + Real.pi) + Real.pi := by ring
    rw [this, hh_per_pi, hh_per_pi]
  have hh_int : ∫ ψ in (0 : ℝ)..(2 * Real.pi), h ψ = 2 * Real.pi := by
    rw [g_symm_int hb h hh_cont hh_symm hh_per_pi]
    dsimp [h]; rw [intervalIntegral.integral_div]
    have hmg : ∫ ψ in (0 : ℝ)..(Real.pi / 2), g b ψ = (Real.pi / 2) * meanG b := by
      unfold meanG; field_simp [Real.pi_ne_zero]
    rw [hmg]
    field_simp [hm_pos.ne']
    ring
  have hh_log_int : (2 * Real.pi)⁻¹ * ∫ ψ in (0 : ℝ)..(2 * Real.pi), Real.log (h ψ) = -divD b := by
    have hlog_cont : Continuous (fun ψ => Real.log (h ψ)) :=
      Continuous.log hh_cont (fun ψ => (hh_pos ψ).ne')
    rw [g_symm_int hb _ hlog_cont (fun ψ => by rw [hh_symm]) (fun ψ => by rw [hh_per_pi])]
    have hrw : ∀ ψ, Real.log (h ψ) = Real.log (g b ψ) - Real.log (meanG b) := fun ψ =>
      Real.log_div (g_pos hb ψ).ne' hm_pos.ne'
    simp_rw [hrw]
    rw [intervalIntegral.integral_sub
        ((Continuous.log (g_cont hb) (fun ψ => (g_pos hb ψ).ne')).intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    unfold divD
    field_simp [Real.pi_ne_zero]
    ring
  -- Step 1: For every α ∈ (0, 2π), rotation T_rot α preserves the integral localProbENN h j
  let wrap (α ψ : ℝ) : ℝ := if ψ + α < 2 * Real.pi then ψ + α else ψ + α - 2 * Real.pi
  let T_rot (α : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, wrap α p.2)
  have hwrap_cs : ∀ α ψ, Real.cos (wrap α ψ) = Real.cos (ψ + α) ∧ Real.sin (wrap α ψ) = Real.sin (ψ + α) := by
    intro α ψ
    dsimp [wrap]
    split_ifs
    · exact ⟨rfl, rfl⟩
    · exact ⟨Real.cos_sub_two_pi _, Real.sin_sub_two_pi _⟩
  have hrot_eq : ∀ α ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
      ∫⁻ x in domain j, (if valid x then
        (∏ m : Fin j, ENNReal.ofReal (h (x m).2)) *
        ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * suppFun (cell x) θ))
      else 0) =
      ∫⁻ x in domain j, (if valid x then
        (∏ m : Fin j, ENNReal.ofReal (h ((x m).2 + α))) *
        ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * suppFun (cell x) (θ - α)))
      else 0) := by
    intro α hα
    have hT_meas : Measurable (T_rot α) := by
      refine measurable_fst.prodMk ?_
      dsimp [wrap]
      exact Measurable.ite (measurableSet_lt (measurable_snd.add measurable_const) measurable_const)
        (measurable_snd.add measurable_const) ((measurable_snd.add measurable_const).sub measurable_const)
    -- Almost everywhere on Ioo 0 (2*π) (away from 2*π - α), wrap α preserves measure
    have h1 : ∀ G : ℝ × ℝ → ℝ≥0∞, Measurable G →
        ∫⁻ p in D1, G p = ∫⁻ p in D1, (1 : ℝ≥0∞) * G (T_rot α p) := by
      intro G hG
      simp only [one_mul]
      rw [D1, Measure.volume_eq_prod, ← Measure.prod_restrict,
        lintegral_prod_symm G hG.aemeasurable,
        lintegral_prod_symm (fun p => G (T_rot α p)) (hG.comp hT_meas).aemeasurable]
      -- Split Ioo 0 (2π) into Ioo 0 α ∪ Ioo α (2π) on LHS and Ioo 0 (2π-α) ∪ Ioo (2π-α) (2π) on RHS
      have hsplit_L : (Set.Ioo (0 : ℝ) (2 * Real.pi)) =ᵐ[volume]
          (Set.Ioo 0 α ∪ Set.Ioo α (2 * Real.pi) : Set ℝ) := by
        refine Filter.eventuallyEq_set.mpr ?_
        filter_upwards [compl_mem_ae_iff.mpr (show volume ({α} : Set ℝ) = 0 by simp)] with ψ hψ
        have hne : ψ ≠ α := hψ
        simp only [mem_Ioo, mem_union]
        constructor
        · intro h
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨h.1, hlt⟩
          · exact Or.inr ⟨hgt, h.2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, h2.trans hα.2⟩
          · exact ⟨hα.1.trans h1, h2⟩
      have hsplit_R : (Set.Ioo (0 : ℝ) (2 * Real.pi)) =ᵐ[volume]
          (Set.Ioo 0 (2 * Real.pi - α) ∪ Set.Ioo (2 * Real.pi - α) (2 * Real.pi) : Set ℝ) := by
        refine Filter.eventuallyEq_set.mpr ?_
        filter_upwards [compl_mem_ae_iff.mpr (show volume ({2 * Real.pi - α} : Set ℝ) = 0 by simp)] with ψ hψ
        have hne : ψ ≠ 2 * Real.pi - α := hψ
        simp only [mem_Ioo, mem_union]
        constructor
        · intro h
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨h.1, hlt⟩
          · exact Or.inr ⟨hgt, h.2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, by linarith [hα.1]⟩
          · exact ⟨by linarith [hα.2], h2⟩
      rw [setLIntegral_congr hsplit_L, setLIntegral_congr hsplit_R,
        lintegral_union measurableSet_Ioo (Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.1]),
        lintegral_union measurableSet_Ioo (Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.1])]
      have hpiece1 : ∫⁻ ψ in Set.Ioo α (2 * Real.pi), ∫⁻ t in Set.Ioi (0 : ℝ), G (t, ψ) =
          ∫⁻ ψ in Set.Ioo 0 (2 * Real.pi - α), ∫⁻ t in Set.Ioi (0 : ℝ), G (T_rot α (t, ψ)) := by
        have himg : (fun ψ : ℝ => ψ + α) '' Set.Ioo 0 (2 * Real.pi - α) = Set.Ioo α (2 * Real.pi) := by
          ext u; simp only [mem_image, mem_Ioo]
          exact ⟨fun ⟨ψ, h, hu⟩ => ⟨by linarith [h.1, hu], by linarith [h.2, hu]⟩,
            fun h => ⟨u - α, ⟨by linarith [h.1], by linarith [h.2]⟩, by ring⟩⟩
        have hderiv1 : ∀ ψ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi - α),
            HasDerivWithinAt (fun ψ : ℝ => ψ + α) 1 (Set.Ioo 0 (2 * Real.pi - α)) ψ := by
          intro ψ _
          have hd : HasDerivAt (fun ψ : ℝ => ψ + α) 1 ψ := by
            simpa only [id_eq] using (hasDerivAt_id ψ).add_const α
          exact hd.hasDerivWithinAt
        rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioo (a := (0 : ℝ)) (b := 2 * Real.pi - α))
          hderiv1 (fun _ _ _ _ h => by linarith)]
        refine setLIntegral_congr_fun measurableSet_Ioo fun ψ hψ => ?_
        have hlt : ψ + α < 2 * Real.pi := by linarith [hψ.2]
        simp only [abs_one, ENNReal.ofReal_one, one_mul, T_rot, wrap, hlt, ↓reduceIte]
      have hpiece2 : ∫⁻ ψ in Set.Ioo 0 α, ∫⁻ t in Set.Ioi (0 : ℝ), G (t, ψ) =
          ∫⁻ ψ in Set.Ioo (2 * Real.pi - α) (2 * Real.pi), ∫⁻ t in Set.Ioi (0 : ℝ), G (T_rot α (t, ψ)) := by
        have himg : (fun ψ : ℝ => ψ + α - 2 * Real.pi) '' Set.Ioo (2 * Real.pi - α) (2 * Real.pi) = Set.Ioo 0 α := by
          ext u; simp only [mem_image, mem_Ioo]
          exact ⟨fun ⟨ψ, h, hu⟩ => ⟨by linarith [h.1, hu], by linarith [h.2, hu]⟩,
            fun h => ⟨u - α + 2 * Real.pi, ⟨by linarith [h.1], by linarith [h.2]⟩, by ring⟩⟩
        have hderiv2 : ∀ ψ ∈ Set.Ioo (2 * Real.pi - α) (2 * Real.pi),
            HasDerivWithinAt (fun ψ : ℝ => ψ + α - 2 * Real.pi) 1 (Set.Ioo (2 * Real.pi - α) (2 * Real.pi)) ψ := by
          intro ψ _
          have hd : HasDerivAt (fun ψ : ℝ => ψ + α - 2 * Real.pi) 1 ψ := by
            simpa only [id_eq] using ((hasDerivAt_id ψ).add_const α).sub_const (2 * Real.pi)
          exact hd.hasDerivWithinAt
        rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioo (a := 2 * Real.pi - α) (b := 2 * Real.pi))
          hderiv2 (fun _ _ _ _ h => by linarith)]
        refine setLIntegral_congr_fun measurableSet_Ioo fun ψ hψ => ?_
        have hnlt : ¬(ψ + α < 2 * Real.pi) := by linarith [hψ.1]
        simp only [abs_one, ENNReal.ofReal_one, one_mul, T_rot, wrap, hnlt, ↓reduceIte]
      rw [hpiece1, hpiece2, add_comm]
    -- Measure-zero hyperplane {x ∈ domain j | ∃ m, (x m).2 = 2π - α}
    have hae_ne : ∀ᵐ x ∂volume.restrict (domain j), ∀ m : Fin j, (x m).2 ≠ 2 * Real.pi - α := by
      have hzero : ∀ m : Fin j, volume (domain j ∩ {x : Fin j → ℝ × ℝ | (x m).2 = 2 * Real.pi - α}) = 0 := by
        intro m
        let s : Fin j → Set (ℝ × ℝ) := Function.update (fun _ => D1) m (Set.Ioi (0 : ℝ) ×ˢ {2 * Real.pi - α})
        have hsub : domain j ∩ {x : Fin j → ℝ × ℝ | (x m).2 = 2 * Real.pi - α} ⊆ Set.pi Set.univ s := by
          intro x ⟨hx, hxm⟩ i _
          by_cases hi : i = m
          · subst hi
            simp only [s, Function.update_self, mem_prod, mem_singleton_iff]
            exact ⟨(hx i (mem_univ i)).1, hxm⟩
          · simp only [s, Function.update_of_ne hi]
            exact hx i (mem_univ i)
        refine measure_mono_null hsub ?_
        change Measure.pi (fun _ : Fin j => (volume : Measure (ℝ × ℝ))) (Set.pi Set.univ s) = 0
        rw [Measure.pi_pi]
        refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
        simp only [s, Function.update_self, Measure.volume_eq_prod, Measure.prod_prod]
        simp
      have hunion : volume (domain j ∩ {x : Fin j → ℝ × ℝ | ∃ m : Fin j, (x m).2 = 2 * Real.pi - α}) = 0 := by
        have heq : domain j ∩ {x : Fin j → ℝ × ℝ | ∃ m : Fin j, (x m).2 = 2 * Real.pi - α} =
            ⋃ m : Fin j, domain j ∩ {x : Fin j → ℝ × ℝ | (x m).2 = 2 * Real.pi - α} := by
          ext x; simp
        rw [heq]
        exact measure_iUnion_null hzero
      rw [ae_restrict_iff' (measurableSet_domain j)]
      filter_upwards [compl_mem_ae_iff.mpr hunion] with x hx hxd m hm
      exact hx ⟨hxd, m, hm⟩
    let F : (Fin j → ℝ × ℝ) → ℝ≥0∞ := fun x =>
      if x ∈ domain j ∧ valid x then
        (∏ m : Fin j, ENNReal.ofReal (h (x m).2)) *
        ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * suppFun (cell x) θ))
      else 0
    have hF_meas : Measurable F := measurable_integrand hh_cont.measurable
    have hrew : ∫⁻ x in domain j, (if valid x then
        (∏ m : Fin j, ENNReal.ofReal (h (x m).2)) *
        ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * suppFun (cell x) θ))
      else 0) = ∫⁻ x in domain j, F x :=
      setLIntegral_congr_fun (measurableSet_domain j) fun x hx => by simp [F, hx]
    rw [hrew, lintegral_pi_change_of_vars hT_meas measurable_const h1 j F hF_meas]
    simp only [Finset.prod_const_one, one_mul]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_domain j), hae_ne] with x hx hne
    have hTx : (fun m => T_rot α (x m)) ∈ domain j := by
      intro m _
      have hm := hx m (mem_univ m)
      have hnem := hne m
      refine ⟨hm.1, ?_⟩
      dsimp [T_rot, wrap]
      split_ifs with hlt
      · exact ⟨by linarith [hm.2.1, hα.1], hlt⟩
      · have hgt : 2 * Real.pi < (x m).2 + α := lt_of_le_of_ne (not_lt.mp hlt) (fun heq => hnem (by linarith))
        exact ⟨by linarith, by linarith [hm.2.2, hα.2]⟩
    -- Rotation map rot α z = (z.re cos α - z.im sin α, z.re sin α + z.im cos α)
    let rot (β : ℝ) (z : ℂ) : ℂ :=
      ⟨z.re * Real.cos β - z.im * Real.sin β, z.re * Real.sin β + z.im * Real.cos β⟩
    have hrot_norm : ∀ β z, ‖rot β z‖ = ‖z‖ := by
      intro β z
      have hsq : ‖rot β z‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        dsimp [rot]
        nlinarith [Real.cos_sq_add_sin_sq β, sq_nonneg z.re, sq_nonneg z.im]
      nlinarith [norm_nonneg (rot β z), norm_nonneg z]
    have hrot_inv : ∀ β z, rot (-β) (rot β z) = z ∧ rot β (rot (-β) z) = z := by
      intro β z
      constructor
      · apply Complex.ext <;> dsimp [rot] <;> simp only [Real.cos_neg, Real.sin_neg]
        · linear_combination z.re * Real.cos_sq_add_sin_sq β
        · linear_combination z.im * Real.cos_sq_add_sin_sq β
      · apply Complex.ext <;> dsimp [rot] <;> simp only [Real.cos_neg, Real.sin_neg]
        · linear_combination z.re * Real.cos_sq_add_sin_sq β
        · linear_combination z.im * Real.cos_sq_add_sin_sq β
    have hproj_rot : ∀ θ β z, proj (θ + β) (rot β z) = proj θ z := by
      intro θ β z
      unfold proj; dsimp [rot]
      rw [Real.cos_add, Real.sin_add]
      linear_combination (z.re * Real.cos θ + z.im * Real.sin θ) * Real.cos_sq_add_sin_sq β
    have hproj_wrap : ∀ m z, proj (wrap α (x m).2) z = proj ((x m).2 + α) z := by
      intro m z; unfold proj; rw [(hwrap_cs α (x m).2).1, (hwrap_cs α (x m).2).2]
    have hcell_eq : cell (fun m => T_rot α (x m)) = rot α '' cell x := by
      ext w
      simp only [cell, mem_iInter, mem_setOf_eq, mem_image, T_rot]
      constructor
      · intro hw
        refine ⟨rot (-α) w, fun m => ?_, (hrot_inv α w).2⟩
        have hm := hw m
        rw [hproj_wrap, ← (hrot_inv α w).2, hproj_rot] at hm
        exact hm
      · rintro ⟨z, hz, rfl⟩ m
        rw [hproj_wrap, hproj_rot]
        exact hz m
    have hvalid_iff : valid (fun m => T_rot α (x m)) ↔ valid x := by
      constructor
      · rintro ⟨hbd, hed⟩
        refine ⟨?_, fun m => (valid_edge_iff_real x m).mpr ?_⟩
        · obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℂ)
          rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
          refine ⟨R, fun z hz => ?_⟩
          have hmem : rot α z ∈ cell (fun m => T_rot α (x m)) := hcell_eq ▸ ⟨z, hz, rfl⟩
          have hd : ‖rot α z‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hmem
          rw [hrot_norm] at hd
          simpa [Metric.mem_closedBall] using hd
        · obtain ⟨w, hwm, hwk⟩ := (valid_edge_iff_real (fun m => T_rot α (x m)) m).mp (hed m)
          refine ⟨rot (-α) w, ?_, fun k hk => ?_⟩
          · dsimp [T_rot] at hwm; rw [hproj_wrap, ← (hrot_inv α w).2, hproj_rot] at hwm; exact hwm
          · dsimp [T_rot] at hwk; have hk' := hwk k hk
            rw [hproj_wrap, ← (hrot_inv α w).2, hproj_rot] at hk'; exact hk'
      · rintro ⟨hbd, hed⟩
        refine ⟨?_, fun m => (valid_edge_iff_real (fun m => T_rot α (x m)) m).mpr ?_⟩
        · obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℂ)
          rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
          refine ⟨R, fun w hw => ?_⟩
          rw [hcell_eq] at hw; obtain ⟨z, hz, rfl⟩ := hw
          have hd : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hz
          rw [Metric.mem_closedBall, dist_zero_right, hrot_norm]; exact hd
        · obtain ⟨z, hzm, hzk⟩ := (valid_edge_iff_real x m).mp (hed m)
          refine ⟨rot α z, ?_, fun k hk => ?_⟩
          · dsimp [T_rot]; rw [hproj_wrap, hproj_rot]; exact hzm
          · dsimp [T_rot]; rw [hproj_wrap, hproj_rot]; exact hzk k hk
    have hsupp_eq : ∀ θ, suppFun (cell (fun m => T_rot α (x m))) θ = suppFun (cell x) (θ - α) := by
      intro θ
      unfold suppFun
      rw [hcell_eq, ← Set.image_comp]
      have hfun : (proj θ ∘ rot α) = proj (θ - α) := by
        ext z
        simp only [Function.comp_apply]
        have h1 : θ = (θ - α) + α := by ring
        conv_lhs => rw [h1]
        exact hproj_rot (θ - α) α z
      rw [hfun]
    by_cases hv : valid x
    · have hvT : valid (fun m => T_rot α (x m)) := hvalid_iff.mpr hv
      simp only [F, hTx, hvT, hv, and_self, ↓reduceIte, T_rot]
      congr 1
      · refine Finset.prod_congr rfl fun m _ => ?_
        congr 1
        dsimp [wrap]
        split_ifs
        · rfl
        · exact hh_per.sub_eq _
      · congr 3
        refine intervalIntegral.integral_congr fun θ _ => ?_
        rw [hsupp_eq θ]
    · have hvT : ¬ valid (fun m => T_rot α (x m)) := fun h => hv (hvalid_iff.mp h)
      simp [F, hvT, hv]
  -- Step 2: Average over α ∈ Ioo 0 (2π), swap integrals by Tonelli, and apply Jensen on exp
  unfold localProbENN
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hvol_Ioo : volume (Set.Ioo (0 : ℝ) (2 * Real.pi)) = ENNReal.ofReal (2 * Real.pi) := by
    rw [Real.volume_Ioo, sub_zero]
  have havg : ∫⁻ x in domain j, (if valid x then
      (∏ m : Fin j, ENNReal.ofReal (h (x m).2)) *
      ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * suppFun (cell x) θ))
    else 0) =
    (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ α in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫⁻ x in domain j, (if valid x then
          (∏ m : Fin j, ENNReal.ofReal (h ((x m).2 + α))) *
          ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * suppFun (cell x) (θ - α)))
        else 0) := by
    have hconst := setLIntegral_congr_fun (μ := volume) measurableSet_Ioo (fun α hα => (hrot_eq α hα).symm)
    rw [hconst, lintegral_const, Measure.restrict_apply_univ, hvol_Ioo,
      mul_left_comm, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h2pi_pos).ne' ENNReal.ofReal_ne_top, mul_one]
  rw [havg]
  -- Measurability of the joint (α, x) integrand for Tonelli
  let K : ℝ × (Fin j → ℝ × ℝ) → ℝ≥0∞ := fun q =>
    if q.2 ∈ domain j ∧ valid q.2 then
      (∏ m : Fin j, ENNReal.ofReal (h ((q.2 m).2 + q.1))) *
      ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * suppFun (cell q.2) (θ - q.1)))
    else 0
  have hK_meas : Measurable K := by
    let S : Set (ℝ × (Fin j → ℝ × ℝ)) := {q | q.2 ∈ domain j ∧ valid q.2}
    have hS : MeasurableSet S := (measurableSet_domain_inter_valid j).preimage measurable_snd
    let supRat : (ℝ × (Fin j → ℝ × ℝ)) × ℝ → ℝ := fun p =>
      (⨆ q : ℚ × ℚ, if (∀ m : Fin j, proj (p.1.2 m).2 ⟨q.1, q.2⟩ < (p.1.2 m).1)
        then ENNReal.ofReal (proj (p.2 - p.1.1) ⟨q.1, q.2⟩) else 0).toReal
    have hsupRat_meas : Measurable supRat := by
      refine ENNReal.measurable_toReal.comp (Measurable.iSup fun q => ?_)
      have hset : MeasurableSet {p : (ℝ × (Fin j → ℝ × ℝ)) × ℝ |
          ∀ m : Fin j, proj (p.1.2 m).2 ⟨q.1, q.2⟩ < (p.1.2 m).1} := by
        have heq : {p : (ℝ × (Fin j → ℝ × ℝ)) × ℝ |
            ∀ m : Fin j, proj (p.1.2 m).2 ⟨q.1, q.2⟩ < (p.1.2 m).1} =
            ⋂ m : Fin j, {p | proj (p.1.2 m).2 ⟨q.1, q.2⟩ < (p.1.2 m).1} := by ext p; simp
        rw [heq]
        refine MeasurableSet.iInter fun m => measurableSet_lt ?_
          (measurable_fst.comp ((measurable_pi_apply m).comp (measurable_snd.comp measurable_fst)))
        unfold proj
        have hm : Measurable (fun p : (ℝ × (Fin j → ℝ × ℝ)) × ℝ => (p.1.2 m).2) :=
          measurable_snd.comp ((measurable_pi_apply m).comp (measurable_snd.comp measurable_fst))
        fun_prop
      refine Measurable.ite hset ?_ measurable_const
      refine ENNReal.measurable_ofReal.comp ?_
      unfold proj
      have harg : Measurable (fun p : (ℝ × (Fin j → ℝ × ℝ)) × ℝ => p.2 - p.1.1) :=
        measurable_snd.sub (measurable_fst.comp measurable_fst)
      fun_prop
    have hint_meas : Measurable (fun q : ℝ × (Fin j → ℝ × ℝ) =>
        ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), h θ * supRat (q, θ)) :=
      (StronglyMeasurable.integral_prod_right' ((hh_cont.measurable.comp measurable_snd).mul hsupRat_meas).stronglyMeasurable).measurable
    let G : ℝ × (Fin j → ℝ × ℝ) → ℝ≥0∞ := fun q =>
      (∏ m : Fin j, ENNReal.ofReal (h ((q.2 m).2 + q.1))) *
      ENNReal.ofReal (Real.exp (- ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), h θ * supRat (q, θ)))
    have hG_meas : Measurable G := by
      refine (Finset.measurable_prod Finset.univ fun m _ =>
        ENNReal.measurable_ofReal.comp (hh_cont.measurable.comp
          ((measurable_snd.comp ((measurable_pi_apply m).comp measurable_snd)).add measurable_fst))).mul ?_
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hint_meas.neg)
    have hfunK : (fun q => if q ∈ S then G q else 0) = K := by
      funext q
      by_cases hq : q ∈ S
      · have hq' : q.2 ∈ domain j ∧ valid q.2 := hq
        simp only [K, G, hq, hq', ↓reduceIte]
        congr 1
        congr 1
        congr 1
        congr 1
        rw [intervalIntegral.integral_of_le h2pi_pos.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
        dsimp [supRat]
        rw [suppFun_eq_iSup_rat hq'.1 hq'.2.1 (θ - q.1)]
      · have hq' : ¬(q.2 ∈ domain j ∧ valid q.2) := hq
        simp [K, hq, hq']
    rw [← hfunK]
    exact Measurable.ite hS hG_meas measurable_const
  have hK_eq : (∫⁻ α in Set.Ioo (0 : ℝ) (2 * Real.pi),
      ∫⁻ x in domain j, (if valid x then
        (∏ m : Fin j, ENNReal.ofReal (h ((x m).2 + α))) *
        ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * suppFun (cell x) (θ - α)))
      else 0)) =
      ∫⁻ x in domain j, ∫⁻ α in Set.Ioo (0 : ℝ) (2 * Real.pi), K (α, x) := by
    have h1 : ∀ α, (∫⁻ x in domain j, (if valid x then
        (∏ m : Fin j, ENNReal.ofReal (h ((x m).2 + α))) *
        ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * suppFun (cell x) (θ - α)))
      else 0)) = ∫⁻ x in domain j, K (α, x) := fun α =>
      setLIntegral_congr_fun (measurableSet_domain j) fun x hx => by simp [K, hx]
    simp_rw [h1]
    exact lintegral_lintegral_swap hK_meas.aemeasurable
  rw [hK_eq, ← lintegral_const_mul _ (Measurable.lintegral_prod_left' hK_meas)]
  have hLHS_eq : (∫⁻ x in domain j, (if valid x then
      (∏ _m : Fin j, ENNReal.ofReal (1 : ℝ)) *
      ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi), 1 * suppFun (cell x) θ))
    else 0)) * ENNReal.ofReal (Real.exp (-(divD b * (j : ℝ)))) =
    ∫⁻ x in domain j, (if x ∈ domain j ∧ valid x then
      ENNReal.ofReal (Real.exp (-(divD b * (j : ℝ)) - ∫ θ in (0 : ℝ)..(2 * Real.pi), suppFun (cell x) θ))
    else 0) := by
    have h1 : (∫⁻ x in domain j, (if valid x then
        (∏ _m : Fin j, ENNReal.ofReal (1 : ℝ)) *
        ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi), 1 * suppFun (cell x) θ))
      else 0)) = ∫⁻ x in domain j, (if x ∈ domain j ∧ valid x then
        (∏ _m : Fin j, ENNReal.ofReal (1 : ℝ)) *
        ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi), 1 * suppFun (cell x) θ))
      else 0) :=
      setLIntegral_congr_fun (measurableSet_domain j) fun x hx => by simp [hx]
    rw [h1, ← lintegral_mul_const _ (measurable_integrand (f := fun _ : ℝ => (1 : ℝ)) measurable_const)]
    refine setLIntegral_congr_fun (measurableSet_domain j) fun x hx => ?_
    by_cases hv : valid x
    · simp only [hx, hv, and_self, ↓reduceIte, ENNReal.ofReal_one, Finset.prod_const_one, one_mul]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    · simp [hx, hv]
  rw [hLHS_eq]
  refine setLIntegral_mono' (measurableSet_domain j) fun x hx => ?_
  by_cases hv : valid x
  · simp only [hx, hv, and_self, ↓reduceIte]
    have hsupp_cont := suppFun_continuous ⟨0, zero_mem_cell hx⟩ hv.1
    have hsupp_per : Function.Periodic (suppFun (cell x)) (2 * Real.pi) := by
      intro θ; unfold suppFun; congr 1; ext r; simp [proj, Real.cos_add_two_pi, Real.sin_add_two_pi]
    let F (α : ℝ) : ℝ :=
      (∑ m : Fin j, Real.log (h ((x m).2 + α))) -
      ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * suppFun (cell x) (θ - α)
    have hF_cont : Continuous F := by
      have h1 : Continuous (fun α : ℝ => ∑ m : Fin j, Real.log (h ((x m).2 + α))) :=
        continuous_finset_sum Finset.univ fun m _ =>
          Continuous.log (hh_cont.comp (continuous_const.add continuous_id)) (fun α => (hh_pos _).ne')
      have h2 : Continuous (fun α : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * suppFun (cell x) (θ - α)) := by
        have hjoint : Continuous (fun p : ℝ × ℝ => h p.2 * suppFun (cell x) (p.2 - p.1)) :=
          (hh_cont.comp continuous_snd).mul (hsupp_cont.comp (continuous_snd.sub continuous_fst))
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 (2 * Real.pi)
      exact h1.sub h2
    have hK_x : ∀ α : ℝ, K (α, x) = ENNReal.ofReal (Real.exp (F α)) := by
      intro α
      simp only [K, hx, hv, and_self, ↓reduceIte, F]
      rw [Real.exp_sub, Real.exp_sum, div_eq_mul_inv, ← Real.exp_neg]
      rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun m _ => (Real.exp_pos _).le)]
      congr 1
      rw [ENNReal.ofReal_prod_of_nonneg (fun m _ => (Real.exp_pos _).le)]
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [Real.exp_log (hh_pos _)]
    have hRHS_eq : (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ α in Set.Ioo (0 : ℝ) (2 * Real.pi), K (α, x) =
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), Real.exp (F α)) := by
      simp_rw [hK_x]
      rw [setLIntegral_congr Ioo_ae_eq_Ioc]
      have hint : IntegrableOn (fun α => Real.exp (F α)) (Set.Ioc 0 (2 * Real.pi)) volume :=
        (Real.continuous_exp.comp hF_cont).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun α => (Real.exp_pos _).le),
        ← intervalIntegral.integral_of_le h2pi_pos.le,
        ← ENNReal.ofReal_inv_of_pos h2pi_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr h2pi_pos.le)]
    rw [hRHS_eq]
    apply ENNReal.ofReal_le_ofReal
    have hmeanF : (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), F α =
        -(divD b * (j : ℝ)) - ∫ θ in (0 : ℝ)..(2 * Real.pi), suppFun (cell x) θ := by
      have h1 : IntervalIntegrable (fun α => ∑ m : Fin j, Real.log (h ((x m).2 + α))) volume 0 (2 * Real.pi) :=
        (continuous_finset_sum Finset.univ fun m _ =>
          Continuous.log (hh_cont.comp (continuous_const.add continuous_id)) (fun α => (hh_pos _).ne')).intervalIntegrable _ _
      have h2_cont : Continuous (fun α : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * suppFun (cell x) (θ - α)) := by
        have hjoint : Continuous (fun p : ℝ × ℝ => h p.2 * suppFun (cell x) (p.2 - p.1)) :=
          (hh_cont.comp continuous_snd).mul (hsupp_cont.comp (continuous_snd.sub continuous_fst))
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 (2 * Real.pi)
      have h2 : IntervalIntegrable (fun α => ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * suppFun (cell x) (θ - α)) volume 0 (2 * Real.pi) :=
        h2_cont.intervalIntegrable _ _
      dsimp [F]
      rw [intervalIntegral.integral_sub h1 h2, mul_sub]
      congr 1
      · rw [intervalIntegral.integral_finset_sum (f := fun (m : Fin j) (α : ℝ) => Real.log (h ((x m).2 + α)))
          (fun m _ => (Continuous.log (hh_cont.comp (continuous_const.add continuous_id)) (fun α => (hh_pos _).ne')).intervalIntegrable _ _)]
        rw [Finset.mul_sum]
        have hterm : ∀ m : Fin j, (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), Real.log (h ((x m).2 + α)) = -divD b := by
          intro m
          have hper_log : Function.Periodic (fun u => Real.log (h u)) (2 * Real.pi) := fun u => by
            dsimp only; rw [hh_per u]
          have hshift := hper_log.intervalIntegral_add_eq (x m).2 0
          simp only [zero_add] at hshift
          have hcomp := intervalIntegral.integral_comp_add_left (fun u => Real.log (h u)) (x m).2 (a := 0) (b := 2 * Real.pi)
          simp only [add_zero] at hcomp
          rw [hcomp, hshift, hh_log_int]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      · -- Fubini on [0, 2π] × [0, 2π]
        rw [intervalIntegral.integral_of_le h2pi_pos.le]
        simp_rw [intervalIntegral.integral_of_le h2pi_pos.le]
        have hswap : ∫ α in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            h θ * suppFun (cell x) (θ - α) =
            ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫ α in Set.Ioc (0 : ℝ) (2 * Real.pi),
            h θ * suppFun (cell x) (θ - α) := by
          refine integral_integral_swap ?_
          have hjoint : Continuous (fun p : ℝ × ℝ => h p.2 * suppFun (cell x) (p.2 - p.1)) :=
            (hh_cont.comp continuous_snd).mul (hsupp_cont.comp (continuous_snd.sub continuous_fst))
          have hint_Icc : IntegrableOn (fun p : ℝ × ℝ => h p.2 * suppFun (cell x) (p.2 - p.1))
              (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) volume :=
            hjoint.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          exact hint_Icc.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
        rw [hswap]
        have hinner : ∀ θ : ℝ, ∫ α in Set.Ioc (0 : ℝ) (2 * Real.pi), h θ * suppFun (cell x) (θ - α) =
            h θ * ∫ u in (0 : ℝ)..(2 * Real.pi), suppFun (cell x) u := by
          intro θ
          rw [← intervalIntegral.integral_of_le h2pi_pos.le, intervalIntegral.integral_const_mul]
          congr 1
          have hsub := intervalIntegral.integral_comp_sub_left (suppFun (cell x)) θ (a := 0) (b := 2 * Real.pi)
          simp only [sub_zero] at hsub
          rw [hsub]
          have hper := hsupp_per.intervalIntegral_add_eq (θ - 2 * Real.pi) 0
          have heq1 : θ - 2 * Real.pi + 2 * Real.pi = θ := by ring
          simp only [heq1, zero_add] at hper
          exact hper
        simp_rw [hinner]
        rw [← intervalIntegral.integral_of_le h2pi_pos.le, intervalIntegral.integral_mul_const, hh_int,
          ← mul_assoc, inv_mul_cancel₀ h2pi_pos.ne', one_mul]
        exact intervalIntegral.integral_of_le h2pi_pos.le
    rw [← hmeanF]
    exact jensen_exp_circle F hF_cont
  · simp [hx, hv]

theorem H2_proof :
    ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ j : ℕ,
      localProb (rad 0) j * Real.exp (-(divD b * (j : ℝ))) ≤
        localProb (rad (Real.sqrt (1 - b ^ 6))) j := by
  intro b hb j
  have hb0 : 0 < b := hb.1
  have hb1 : b < 1 := hb.2
  have hrad0 : localProbENN (rad 0) j = localProbENN (fun _ => 1) j := by
    have h1 := localProbENN_const_mul (c := (1 / Real.pi ^ 2)) (by positivity)
      measurable_const (fun _ => zero_le_one) j
    rw [← h1]
    congr 1; ext ψ; unfold rad; simp
  have haff := localProbENN_affine hb0 hb1 j
  have hjens := localProbENN_rot_jensen hb0 j
  have hrad_cont : Continuous (rad (Real.sqrt (1 - b ^ 6))) := by
    unfold rad
    have hb6 : 0 < 1 - b ^ 6 := sub_pos.mpr (pow_lt_one₀ hb0.le hb1 (by norm_num))
    have hsq1 : Real.sqrt (1 - b ^ 6) ^ 2 = 1 - b ^ 6 := Real.sq_sqrt hb6.le
    refine continuous_const.div (continuous_const.mul (Real.continuous_sqrt.comp (by fun_prop))) fun ψ => ?_
    rw [hsq1]
    have hcs := Real.cos_sq_add_sin_sq ψ
    have hm : 0 < min (b ^ 6) 1 := lt_min (pow_pos hb0 6) zero_lt_one
    have hpos : 0 < 1 - (1 - b ^ 6) * Real.cos ψ ^ 2 := by
      have ha := mul_le_mul_of_nonneg_right (min_le_left (b ^ 6) 1) (sq_nonneg (Real.cos ψ))
      have hc := mul_le_mul_of_nonneg_right (min_le_right (b ^ 6) 1) (sq_nonneg (Real.sin ψ))
      nlinarith
    exact (mul_pos (sq_pos_of_pos Real.pi_pos) (Real.sqrt_pos.mpr hpos)).ne'
  have hne_top : localProbENN (rad (Real.sqrt (1 - b ^ 6))) j ≠ ⊤ := by
    have hb6 : 0 < 1 - b ^ 6 := sub_pos.mpr (pow_lt_one₀ hb0.le hb1 (by norm_num))
    have hsq1 : Real.sqrt (1 - b ^ 6) ^ 2 = 1 - b ^ 6 := Real.sq_sqrt hb6.le
    refine localProbENN_ne_top hrad_cont (cmin := 1 / Real.pi ^ 2) (cmax := 1 / (Real.pi ^ 2 * b ^ 3))
      (by positivity) (fun ψ => ?_) (fun ψ => ?_) j
    · unfold rad; rw [hsq1]
      have hcs := Real.cos_sq_add_sin_sq ψ
      have hm : 0 < min (b ^ 6) 1 := lt_min (pow_pos hb0 6) zero_lt_one
      have hpos : 0 < 1 - (1 - b ^ 6) * Real.cos ψ ^ 2 := by
        have ha := mul_le_mul_of_nonneg_right (min_le_left (b ^ 6) 1) (sq_nonneg (Real.cos ψ))
        have hc := mul_le_mul_of_nonneg_right (min_le_right (b ^ 6) 1) (sq_nonneg (Real.sin ψ))
        nlinarith
      refine one_div_le_one_div_of_le (mul_pos (sq_pos_of_pos Real.pi_pos) (Real.sqrt_pos.mpr hpos)) ?_
      have hle1 : Real.sqrt (1 - (1 - b ^ 6) * Real.cos ψ ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_one]
        nlinarith [sq_nonneg (Real.cos ψ)]
      nlinarith [sq_pos_of_pos Real.pi_pos]
    · unfold rad; rw [hsq1]
      have hge : b ^ 3 ≤ Real.sqrt (1 - (1 - b ^ 6) * Real.cos ψ ^ 2) := by
        rw [Real.le_sqrt (pow_nonneg hb0.le 3) (by nlinarith [Real.cos_sq_add_sin_sq ψ, sq_nonneg (Real.cos ψ), pow_pos hb0 6])]
        have hcs := Real.cos_sq_add_sin_sq ψ
        nlinarith [sq_nonneg (Real.sin ψ), pow_pos hb0 6]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith [sq_pos_of_pos Real.pi_pos]
  have hineq : localProbENN (rad 0) j * ENNReal.ofReal (Real.exp (-(divD b * (j : ℝ)))) ≤
      localProbENN (rad (Real.sqrt (1 - b ^ 6))) j := by
    rw [hrad0, ← haff]
    exact hjens
  unfold localProb
  have h1 := ENNReal.toReal_mono hne_top hineq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
  exact h1

theorem H2_solution : OMA.R_mo_481060_R2_H1_R1.H2 := by
  dsimp only [OMA.R_mo_481060_R2_H1_R1.H2]
  intro b hb j
  have h := H2_proof b hb j
  refine (mul_le_mul_of_nonneg_right (le_of_eq ?_) (Real.exp_pos _).le).trans
    (h.trans (le_of_eq ?_))
  · unfold localProb localProbENN domain D1
    congr 2
    refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioi.prod measurableSet_Ioo) fun x _ => ?_
    by_cases hv : valid x
    · rw [if_pos hv]
      unfold valid cell proj at hv
      rw [if_pos hv]
      rfl
    · rw [if_neg hv]
      unfold valid cell proj at hv
      rw [if_neg hv]
  · unfold localProb localProbENN domain D1
    congr 2
    refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioi.prod measurableSet_Ioo) fun x _ => ?_
    by_cases hv : valid x
    · rw [if_pos hv]
      unfold valid cell proj at hv
      rw [if_pos hv]
      rfl
    · rw [if_neg hv]
      unfold valid cell proj at hv
      rw [if_neg hv]

end OMA.P_mo_481060_R2_H1_R1_H2

theorem OMA.solution : OMA.R_mo_481060_R2_H1_R1.H2 :=
  OMA.P_mo_481060_R2_H1_R1_H2.H2_solution
