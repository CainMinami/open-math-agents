import OMAStatements.S_arxiv_2602_09928_c2

namespace OMA.P_arxiv_2602_09928_c2
noncomputable section

open OMA.S_arxiv_2602_09928_c2
open scoped RealInnerProductSpace

variable {n m : ℕ}

-- Regularity of iterated high-order control barrier functions
private lemma barrier_contDiff {r : ℕ} {f : Phase n m → V n} {h : V n → ℝ} {β : ℝ}
    (hf : ContDiff ℝ (r + 1 : ℕ) f) (hh : ContDiff ℝ (r + 2 : ℕ) h) :
    ∀ i ≤ r + 1, ContDiff ℝ ((r + 2 - i : ℕ) : WithTop ℕ∞) (barrier f h β i) := by
  intro i hi
  induction i with
  | zero =>
    change ContDiff ℝ ((r + 2 : ℕ) : WithTop ℕ∞) (fun z : Phase n m => h z.1)
    exact hh.comp contDiff_fst
  | succ i ih =>
    have hprev := ih (by omega)
    have hle : ((r + 2 - (i + 1) : ℕ) : WithTop ℕ∞) + 1 ≤ ((r + 2 - i : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (by omega : r + 2 - (i + 1) + 1 ≤ r + 2 - i)
    have hfd : ContDiff ℝ ((r + 2 - (i + 1) : ℕ) : WithTop ℕ∞) (fderiv ℝ (barrier f h β i)) :=
      hprev.fderiv_right hle
    have hpair : ContDiff ℝ ((r + 2 - (i + 1) : ℕ) : WithTop ℕ∞)
        (fun z : Phase n m => (f z, (0 : V m))) :=
      (hf.of_le (by exact_mod_cast (by omega : r + 2 - (i + 1) ≤ r + 1))).prodMk contDiff_const
    have hterm1 := hfd.clm_apply hpair
    have hterm2 := (contDiff_const (c := β)).mul
      (hprev.of_le (show ((r + 2 - (i + 1) : ℕ) : WithTop ℕ∞) ≤ ((r + 2 - i : ℕ) : WithTop ℕ∞) by
        exact WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))))
    exact hterm1.add hterm2

private lemma barrier_diff {r : ℕ} {f : Phase n m → V n} {h : V n → ℝ} {β : ℝ}
    (hf : ContDiff ℝ (r + 1 : ℕ) f) (hh : ContDiff ℝ (r + 2 : ℕ) h) {i : ℕ} (hi : i ≤ r) :
    Differentiable ℝ (barrier f h β i) :=
  (barrier_contDiff hf hh i (by omega)).differentiable (by simp; omega)

private lemma barrier_fderiv_diff {r : ℕ} {f : Phase n m → V n} {h : V n → ℝ} {β : ℝ}
    (hf : ContDiff ℝ (r + 1 : ℕ) f) (hh : ContDiff ℝ (r + 2 : ℕ) h) {i : ℕ} (hi : i ≤ r) :
    Differentiable ℝ (fderiv ℝ (barrier f h β i)) := by
  have hprev := barrier_contDiff (β := β) hf hh i (by omega)
  have hle : (1 : WithTop ℕ∞) + 1 ≤ ((r + 2 - i : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (by omega : 2 ≤ r + 2 - i)
  exact (hprev.fderiv_right hle).differentiable one_ne_zero

private lemma barrier_fderiv_cont {r : ℕ} {f : Phase n m → V n} {h : V n → ℝ} {β : ℝ}
    (hf : ContDiff ℝ (r + 1 : ℕ) f) (hh : ContDiff ℝ (r + 2 : ℕ) h) {i : ℕ} (hi : i ≤ r) :
    Continuous (fderiv ℝ (barrier f h β i)) :=
  (barrier_fderiv_diff hf hh hi).continuous

-- Scalar exponential comparison lemma on [0, ∞)
private lemma gronwall_exp_nonneg {g : ℝ → ℝ} {c : ℝ}
    (hg0 : 0 ≤ g 0)
    (hstep : ∀ t ∈ Set.Ici (0 : ℝ), ∃ g' : ℝ,
      HasDerivWithinAt g g' (Set.Ici 0) t ∧ 0 ≤ g' + c * g t) :
    ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ g t := by
  let F : ℝ → ℝ := fun t => Real.exp (c * t) * g t
  have hF_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∃ F' : ℝ,
      HasDerivWithinAt F F' (Set.Ici 0) t ∧ 0 ≤ F' := by
    intro t ht
    obtain ⟨g', hdg, hnn⟩ := hstep t ht
    have hexp : HasDerivWithinAt (fun s => Real.exp (c * s)) (Real.exp (c * t) * c) (Set.Ici 0) t := by
      have hl : HasDerivWithinAt (fun s => c * s) c (Set.Ici 0) t := by
        simpa using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt
      exact hl.exp
    refine ⟨Real.exp (c * t) * (g' + c * g t), ?_, mul_nonneg (Real.exp_pos _).le hnn⟩
    exact (hexp.mul hdg).congr_deriv (by ring)
  have hF_cont : ContinuousOn F (Set.Ici 0) := fun t ht => by
    obtain ⟨_, hd, _⟩ := hF_deriv t ht
    exact hd.continuousWithinAt
  have hF_mono : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hF_cont
    · intro t ht
      have hmem : t ∈ Set.Ici (0 : ℝ) := interior_subset ht
      obtain ⟨_, hd, _⟩ := hF_deriv t hmem
      have ha : HasDerivAt F _ t := hd.hasDerivAt (Ici_mem_nhds (by rwa [interior_Ici] at ht))
      exact ha.differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem : t ∈ Set.Ici (0 : ℝ) := interior_subset ht
      obtain ⟨F', hd, hnn⟩ := hF_deriv t hmem
      have ha : HasDerivAt F F' t := hd.hasDerivAt (Ici_mem_nhds (by rwa [interior_Ici] at ht))
      rw [ha.deriv]; exact hnn
  intro t ht
  have hle : F 0 ≤ F t := hF_mono (le_rfl : (0 : ℝ) ≤ 0) ht ht
  have h0 : F 0 = g 0 := by simp [F]
  rw [h0] at hle
  exact nonneg_of_mul_nonneg_right (le_trans hg0 hle) (Real.exp_pos _)

private lemma fderiv_snd_apply {b : V m → ℝ} (hb : Differentiable ℝ b) (z : Phase n m)
    (v : V n) (q : V m) :
    fderiv ℝ (fun y : Phase n m => b y.2) z (v, q) = fderiv ℝ b z.2 q := by
  have hd : HasFDerivAt (fun y : Phase n m => b y.2)
      ((fderiv ℝ b z.2).comp (ContinuousLinearMap.snd ℝ (V n) (V m))) z :=
    (hb z.2).hasFDerivAt.comp z (hasFDerivAt_snd)
  simp [hd.fderiv]

-- 1. Proposition prop:safety
lemma part1_safety :
    ∀ (n m r : ℕ), 0 < n → 0 < m → 0 < r →
    ∀ (f : Phase n m → V n) (h Φ : V n → ℝ) (b : V m → ℝ) (w : V m → V n)
      (β α γ ε : ℝ), 0 < β → 0 < α → 0 < γ → 0 < ε →
    let H := barrier f h β
    let Q := feasible f b H r α γ
    let sol := trajectory f Q (cost Φ w ε)
    ContDiff ℝ (r + 1 : ℕ) f → ContDiff ℝ (r + 2 : ℕ) h →
    ContDiff ℝ 2 b → ContDiff ℝ 2 Φ → ContDiff ℝ 2 w →
    (layer b H r).Nonempty →
    (∀ z ∈ layer b H r, H r z = 0 → ∃ q, fderiv ℝ (H r) z (0, q) ≠ 0) →
    (∀ z ∈ layer b H r, ∀ i < r, ∀ q, fderiv ℝ (H i) z (0, q) = 0) →
    (∀ z ∈ layer b H 0, b z.2 = 0 → fderiv ℝ b z.2 ≠ 0) →
    (∀ z ∈ safe b H r, ∃ q, Q z q) →
    (∀ a ∈ safe b H r, ∃ z, z 0 = a ∧ sol z ∧
      ∀ y, y 0 = a → sol y → Set.EqOn y z (Set.Ici 0)) →
    ∀ z, sol z → z 0 ∈ safe b H r → ∀ t ∈ Set.Ici (0 : ℝ), z t ∈ safe b H r := by
  intro n m r _ _ _ f h Φ b w β α γ ε hβ _ _ _ H Q sol hf hh hb _ _ _ _ hrel _ _ _ z hsol hz0
  have hb_diff : Differentiable ℝ b := hb.differentiable (by norm_num)
  have h0_mem : z 0 ∈ layer b H r := hz0 r le_rfl
  have hb_nn : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ b (z t).2 := by
    apply gronwall_exp_nonneg h0_mem.1
    intro t ht
    obtain ⟨q, hdz, hfeas, _⟩ := hsol t ht
    have hdb : HasDerivWithinAt (fun s => b (z s).2) (fderiv ℝ b (z t).2 q) (Set.Ici 0) t :=
      (hb_diff (z t).2).hasFDerivAt.comp_hasDerivWithinAt t hdz.snd
    refine ⟨fderiv ℝ b (z t).2 q, hdb, ?_⟩
    have hf1 := hfeas.1
    rwa [fderiv_snd_apply hb_diff] at hf1
  have hHr_nn : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ H r (z t) := by
    apply gronwall_exp_nonneg h0_mem.2
    intro t ht
    obtain ⟨q, hdz, hfeas, _⟩ := hsol t ht
    have hdH : HasDerivWithinAt (fun s => H r (z s)) (fderiv ℝ (H r) (z t) (f (z t), q)) (Set.Ici 0) t :=
      (barrier_diff hf hh le_rfl (z t)).hasFDerivAt.comp_hasDerivWithinAt t hdz
    exact ⟨fderiv ℝ (H r) (z t) (f (z t), q), hdH, hfeas.2⟩
  have hlayer_r : ∀ t ∈ Set.Ici (0 : ℝ), z t ∈ layer b H r :=
    fun t ht => ⟨hb_nn t ht, hHr_nn t ht⟩
  have hHi_nn : ∀ d : ℕ, d ≤ r → ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ H (r - d) (z t) := by
    intro d
    induction d with
    | zero => simpa using hHr_nn
    | succ d ih =>
      intro hd
      have hnext := ih (by omega)
      have hsub : r - d = (r - (d + 1)) + 1 := by omega
      have hlt : r - (d + 1) < r := by omega
      apply gronwall_exp_nonneg (hz0 (r - (d + 1)) (by omega)).2
      intro t ht
      obtain ⟨q, hdz, _, _⟩ := hsol t ht
      have hdi : Differentiable ℝ (H (r - (d + 1))) := barrier_diff hf hh (by omega)
      have hdH : HasDerivWithinAt (fun s => H (r - (d + 1)) (z s))
          (fderiv ℝ (H (r - (d + 1))) (z t) (f (z t), q)) (Set.Ici 0) t :=
        (hdi (z t)).hasFDerivAt.comp_hasDerivWithinAt t hdz
      refine ⟨fderiv ℝ (H (r - (d + 1))) (z t) (f (z t), q), hdH, ?_⟩
      have hsplit : (f (z t), q) = (f (z t), (0 : V m)) + ((0 : V n), q) := by
        ext <;> simp
      rw [hsplit, map_add, hrel (z t) (hlayer_r t ht) (r - (d + 1)) hlt q, add_zero]
      have hdef : H ((r - (d + 1)) + 1) (z t) =
          fderiv ℝ (H (r - (d + 1))) (z t) (f (z t), 0) + β * H (r - (d + 1)) (z t) := rfl
      rw [← hdef, ← hsub]
      exact hnext t ht
  intro t ht i hi
  have := hHi_nn (r - i) (by omega) t ht
  rw [show r - (r - i) = i by omega] at this
  exact ⟨hb_nn t ht, this⟩

-- Compact collar lemma: if φ ≥ 0 on compact C and U is open containing {z ∈ C | φ z = 0},
-- then ∃ c > 0 such that ∀ z ∈ C, φ z ≤ c → z ∈ U.
private lemma collar_of_open_cover {X : Type*} [TopologicalSpace X] {C U : Set X} {φ : X → ℝ}
    (hC : IsCompact C) (hφ_cont : ContinuousOn φ C) (hφ_nn : ∀ z ∈ C, 0 ≤ φ z)
    (hU_open : IsOpen U) (hcov : ∀ z ∈ C, φ z = 0 → z ∈ U) :
    ∃ c > 0, ∀ z ∈ C, φ z ≤ c → z ∈ U := by
  have hK : IsCompact (C \ U) := hC.diff hU_open
  by_cases hne : (C \ U).Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne (hφ_cont.mono Set.sdiff_subset)
    have hpos : 0 < φ z₀ := lt_of_le_of_ne (hφ_nn z₀ hz₀.1) (fun heq => hz₀.2 (hcov z₀ hz₀.1 heq.symm))
    refine ⟨φ z₀ / 2, by linarith, fun z hz hle => ?_⟩
    by_contra hnot
    have hle0 : φ z₀ ≤ φ z := hmin ⟨hz, hnot⟩
    linarith
  · refine ⟨1, zero_lt_one, fun z hz _ => ?_⟩
    by_contra hnot
    exact hne ⟨z, hz, hnot⟩

private lemma exists_bound_finset {X Y : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsCompact C) (t : Finset Y) (g : X → Y → ℝ)
    (hg : ∀ y, ContinuousOn (fun x => g x y) C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ C, ∀ y ∈ t, |g x y| ≤ M := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨0, le_rfl, fun _ _ _ hy => (Finset.notMem_empty _ hy).elim⟩
  | insert y s hy ih =>
    obtain ⟨Ms, hMs_nn, hMs⟩ := ih
    by_cases hne : C.Nonempty
    · obtain ⟨x₀, hx₀, hmax⟩ := hC.exists_isMaxOn hne ((hg y).abs)
      refine ⟨max Ms |g x₀ y|, le_trans hMs_nn (le_max_left _ _), fun x hx z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hzs
      · exact le_trans (hmax hx) (le_max_right _ _)
      · exact le_trans (hMs x hx z hzs) (le_max_left _ _)
    · exact ⟨0, le_rfl, fun x hx => (hne ⟨x, hx⟩).elim⟩

private lemma exists_finite_dir_cover {X Y : Type*} [TopologicalSpace X] {C S : Set X}
    (hS : IsCompact S) (_hSC : S ⊆ C) (P : X → Y → Prop)
    (hopen : ∀ y, IsOpen {x : X | P x y})
    (hpt : ∀ x ∈ S, ∃ y, P x y) :
    ∃ (t : Finset Y), ∀ x ∈ S, ∃ y ∈ t, P x y := by
  classical
  choose dir hdir using fun x : S => hpt x.val x.property
  have hcov : S ⊆ ⋃ x : S, {z : X | P z (dir x)} := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hdir ⟨z, hz⟩⟩
  obtain ⟨u, hu⟩ := hS.elim_finite_subcover (fun x : S => {z : X | P z (dir x)})
    (fun x => hopen (dir x)) hcov
  refine ⟨u.image dir, fun z hz => ?_⟩
  have hmem := hu hz
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
  obtain ⟨x, hxu, hP⟩ := hmem
  exact ⟨dir x, Finset.mem_image_of_mem dir hxu, hP⟩

-- 2. Proposition prop:feasibility
lemma part2_feasibility :
    ∀ (n m r : ℕ) (f : Phase n m → V n) (h : V n → ℝ) (b : V m → ℝ) (β : ℝ)
      (C : Set (Phase n m)),
      let H := barrier f h β
      ContDiff ℝ (r + 1 : ℕ) f → ContDiff ℝ (r + 2 : ℕ) h → ContDiff ℝ 2 b →
      IsCompact C → C ⊆ layer b H r →
      (∀ z ∈ C, ∃ q : V m,
        (b z.2 = 0 → 0 < fderiv ℝ b z.2 q) ∧
        (H r z = 0 → 0 < fderiv ℝ (H r) z (f z, q))) →
      ∃ αf > 0, ∃ γf > 0, ∀ α > αf, ∀ γ > γf, ∀ z ∈ C,
        ∃ q : V m, feasible f b H r α γ z q := by
  intro n m r f h b β C H hf hh hb hC hCsub hmfcq
  have hb_diff : Differentiable ℝ b := hb.differentiable (by norm_num)
  have hb_cont : Continuous (fun z : Phase n m => b z.2) := hb.continuous.comp continuous_snd
  have hDb_cont : Continuous (fun z : Phase n m => fderiv ℝ b z.2) :=
    ((hb.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous).comp continuous_snd
  have hHr_cont : Continuous (H r) := (barrier_diff hf hh le_rfl).continuous
  have hDHr_cont : Continuous (fderiv ℝ (H r)) := barrier_fderiv_cont hf hh le_rfl
  have hf_cont : Continuous f := hf.continuous
  let g1 : Phase n m → V m → ℝ := fun z q => fderiv ℝ b z.2 q
  let g2 : Phase n m → V m → ℝ := fun z q => fderiv ℝ (H r) z (f z, q)
  have hg1_cont : ∀ q : V m, Continuous (fun z => g1 z q) :=
    fun q => (ContinuousLinearMap.apply ℝ ℝ q).continuous.comp hDb_cont
  have hg2_cont : ∀ q : V m, Continuous (fun z => g2 z q) := fun q =>
    hDHr_cont.clm_apply (hf_cont.prodMk continuous_const)
  let S1 : Set (Phase n m) := {z ∈ C | b z.2 = 0}
  let S2 : Set (Phase n m) := {z ∈ C | H r z = 0}
  let S3 : Set (Phase n m) := {z ∈ C | b z.2 = 0 ∧ H r z = 0}
  have hS1 : IsCompact S1 := hC.inter_right (isClosed_eq hb_cont continuous_const)
  have hS2 : IsCompact S2 := hC.inter_right (isClosed_eq hHr_cont continuous_const)
  have hS3 : IsCompact S3 := hC.inter_right
    ((isClosed_eq hb_cont continuous_const).inter (isClosed_eq hHr_cont continuous_const))
  obtain ⟨t1, ht1⟩ := exists_finite_dir_cover hS1 (fun _ hz => hz.1)
    (fun z q => 0 < g1 z q) (fun q => isOpen_lt continuous_const (hg1_cont q))
    (fun z hz => by obtain ⟨q, hq1, _⟩ := hmfcq z hz.1; exact ⟨q, hq1 hz.2⟩)
  obtain ⟨t2, ht2⟩ := exists_finite_dir_cover hS2 (fun _ hz => hz.1)
    (fun z q => 0 < g2 z q) (fun q => isOpen_lt continuous_const (hg2_cont q))
    (fun z hz => by obtain ⟨q, _, hq2⟩ := hmfcq z hz.1; exact ⟨q, hq2 hz.2⟩)
  obtain ⟨t3, ht3⟩ := exists_finite_dir_cover hS3 (fun _ hz => hz.1)
    (fun z q => 0 < g1 z q ∧ 0 < g2 z q)
    (fun q => (isOpen_lt continuous_const (hg1_cont q)).inter (isOpen_lt continuous_const (hg2_cont q)))
    (fun z hz => by obtain ⟨q, hq1, hq2⟩ := hmfcq z hz.1; exact ⟨q, hq1 hz.2.1, hq2 hz.2.2⟩)
  let U1 : Set (Phase n m) := ⋃ q ∈ t1, {z | 0 < g1 z q}
  let U2 : Set (Phase n m) := ⋃ q ∈ t2, {z | 0 < g2 z q}
  let U3 : Set (Phase n m) := ⋃ q ∈ t3, {z | 0 < g1 z q ∧ 0 < g2 z q}
  have hU1 : IsOpen U1 := isOpen_biUnion fun q _ => isOpen_lt continuous_const (hg1_cont q)
  have hU2 : IsOpen U2 := isOpen_biUnion fun q _ => isOpen_lt continuous_const (hg2_cont q)
  have hU3 : IsOpen U3 := isOpen_biUnion fun q _ =>
    (isOpen_lt continuous_const (hg1_cont q)).inter (isOpen_lt continuous_const (hg2_cont q))
  obtain ⟨c1, hc1_pos, hc1⟩ := collar_of_open_cover hC hb_cont.continuousOn
    (fun z hz => (hCsub hz).1) hU1 (fun z hz h0 => by
      obtain ⟨q, hqt, hq⟩ := ht1 z ⟨hz, h0⟩; exact Set.mem_biUnion hqt hq)
  obtain ⟨c2, hc2_pos, hc2⟩ := collar_of_open_cover hC hHr_cont.continuousOn
    (fun z hz => (hCsub hz).2) hU2 (fun z hz h0 => by
      obtain ⟨q, hqt, hq⟩ := ht2 z ⟨hz, h0⟩; exact Set.mem_biUnion hqt hq)
  obtain ⟨c3, hc3_pos, hc3⟩ := collar_of_open_cover hC (hb_cont.max hHr_cont).continuousOn
    (fun z hz => le_trans (hCsub hz).1 (le_max_left _ _)) hU3 (fun z hz h0 => by
      have hb0 : b z.2 = 0 := le_antisymm (le_trans (le_max_left _ _) h0.le) (hCsub hz).1
      have hh0 : H r z = 0 := le_antisymm (le_trans (le_max_right _ _) h0.le) (hCsub hz).2
      obtain ⟨q, hqt, hq⟩ := ht3 z ⟨hz, hb0, hh0⟩; exact Set.mem_biUnion hqt hq)
  let c0 : ℝ := min c1 (min c2 c3)
  have hc0_pos : 0 < c0 := lt_min hc1_pos (lt_min hc2_pos hc3_pos)
  obtain ⟨M1, hM1_nn, hM1⟩ := exists_bound_finset hC t1 g2 (fun q => (hg2_cont q).continuousOn)
  obtain ⟨M2, hM2_nn, hM2⟩ := exists_bound_finset hC t2 g1 (fun q => (hg1_cont q).continuousOn)
  obtain ⟨M0, hM0_nn, hM0⟩ := exists_bound_finset hC ({0} : Finset (V m)) g2
    (fun q => (hg2_cont q).continuousOn)
  refine ⟨max 1 (M2 / c0), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    max 1 (max (M1 / c0) (M0 / c0)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro α hα γ hγ z hz
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hα.le)
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hγ.le)
  by_cases hbz : b z.2 ≤ c0
  · by_cases hhz : H r z ≤ c0
    · have hmem := hc3 z hz (max_le (le_trans hbz (le_trans (min_le_right _ _) (min_le_right _ _)))
        (le_trans hhz (le_trans (min_le_right _ _) (min_le_right _ _))))
      simp only [U3, Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
      obtain ⟨q, _, hq1, hq2⟩ := hmem
      refine ⟨q, ?_, ?_⟩
      · rw [fderiv_snd_apply hb_diff]; linarith [mul_nonneg hα_pos.le (hCsub hz).1]
      · linarith [mul_nonneg hγ_pos.le (hCsub hz).2]
    · push Not at hhz
      have hmem := hc1 z hz (le_trans hbz (min_le_left _ _))
      simp only [U1, Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
      obtain ⟨q, hqt, hq1⟩ := hmem
      refine ⟨q, ?_, ?_⟩
      · rw [fderiv_snd_apply hb_diff]; linarith [mul_nonneg hα_pos.le (hCsub hz).1]
      · have hbd := hM1 z hz q hqt
        have hγM : M1 / c0 < γ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hγ
        have hmul : M1 < γ * H r z := calc
          M1 = M1 / c0 * c0 := by field_simp [hc0_pos.ne']
          _ < γ * c0 := mul_lt_mul_of_pos_right hγM hc0_pos
          _ ≤ γ * H r z := mul_le_mul_of_nonneg_left hhz.le hγ_pos.le
        linarith [(abs_le.mp hbd).1]
  · push Not at hbz
    by_cases hhz : H r z ≤ c0
    · have hmem := hc2 z hz (le_trans hhz (le_trans (min_le_right _ _) (min_le_left _ _)))
      simp only [U2, Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
      obtain ⟨q, hqt, hq2⟩ := hmem
      refine ⟨q, ?_, ?_⟩
      · rw [fderiv_snd_apply hb_diff]
        have hbd := hM2 z hz q hqt
        have hαM : M2 / c0 < α := lt_of_le_of_lt (le_max_right _ _) hα
        have hmul : M2 < α * b z.2 := calc
          M2 = M2 / c0 * c0 := by field_simp [hc0_pos.ne']
          _ < α * c0 := mul_lt_mul_of_pos_right hαM hc0_pos
          _ ≤ α * b z.2 := mul_le_mul_of_nonneg_left hbz.le hα_pos.le
        linarith [(abs_le.mp hbd).1]
      · linarith [mul_nonneg hγ_pos.le (hCsub hz).2]
    · push Not at hhz
      refine ⟨0, ?_, ?_⟩
      · rw [fderiv_snd_apply hb_diff, map_zero, zero_add]
        exact (mul_pos hα_pos (lt_trans hc0_pos hbz)).le
      · have hbd := hM0 z hz 0 (Finset.mem_singleton_self 0)
        have hγM : M0 / c0 < γ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hγ
        have hmul : M0 < γ * H r z := calc
          M0 = M0 / c0 * c0 := by field_simp [hc0_pos.ne']
          _ < γ * c0 := mul_lt_mul_of_pos_right hγM hc0_pos
          _ ≤ γ * H r z := mul_le_mul_of_nonneg_left hhz.le hγ_pos.le
        linarith [(abs_le.mp hbd).1]

-- Openness of linear independence of two continuous linear functionals
private lemma isOpen_linIndep_pair' {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L1 L2 : X → E →L[ℝ] ℝ} (hL1 : Continuous L1) (hL2 : Continuous L2) :
    IsOpen {x : X | LinearIndependent ℝ ![L1 x, L2 x]} := by
  rw [isOpen_iff_mem_nhds]
  intro x0 hx0
  have hS_comp : IsCompact (Metric.sphere (0 : ℝ × ℝ) 1) := isCompact_sphere 0 1
  have hS_ne : (Metric.sphere (0 : ℝ × ℝ) 1).Nonempty := ⟨(1, 0), by simp⟩
  let φ : ℝ × ℝ → ℝ := fun p => ‖p.1 • L1 x0 + p.2 • L2 x0‖
  have hφ_cont : Continuous φ := by fun_prop
  obtain ⟨p0, hp0, hmin⟩ := hS_comp.exists_isMinOn hS_ne hφ_cont.continuousOn
  have hp0_ne : p0 ≠ 0 := by intro h; simp [h] at hp0
  have hcomb_ne : p0.1 • L1 x0 + p0.2 • L2 x0 ≠ 0 := by
    intro h0
    have hli := (Fintype.linearIndependent_iff.mp hx0) ![p0.1, p0.2]
    have hsum : ∑ i : Fin 2, ![p0.1, p0.2] i • ![L1 x0, L2 x0] i = 0 := by
      simpa [Fin.sum_univ_two] using h0
    have hz := hli hsum
    exact hp0_ne (Prod.ext (hz 0) (hz 1))
  have hm_pos : 0 < φ p0 := norm_pos_iff.mpr hcomb_ne
  have h1 : {x : X | ‖L1 x - L1 x0‖ < φ p0 / 4} ∈ nhds x0 := by
    have ho : IsOpen {x : X | ‖L1 x - L1 x0‖ < φ p0 / 4} :=
      isOpen_lt (by fun_prop) continuous_const
    exact ho.mem_nhds (by simp [show 0 < φ p0 / 4 by linarith])
  have h2 : {x : X | ‖L2 x - L2 x0‖ < φ p0 / 4} ∈ nhds x0 := by
    have ho : IsOpen {x : X | ‖L2 x - L2 x0‖ < φ p0 / 4} :=
      isOpen_lt (by fun_prop) continuous_const
    exact ho.mem_nhds (by simp [show 0 < φ p0 / 4 by linarith])
  filter_upwards [h1, h2] with x hx1 hx2
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  by_contra hnot
  push Not at hnot
  obtain ⟨j, hj⟩ := hnot
  have hnp : (g 0, g 1) ≠ (0, 0) := by
    fin_cases j <;> intro h <;> simp_all
  let r : ℝ := ‖(g 0, g 1)‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hnp
  let p : ℝ × ℝ := (g 0 / r, g 1 / r)
  have hp_mem : p ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    have hp_eq : p = r⁻¹ • (g 0, g 1) := by ext <;> simp [p, div_eq_inv_mul]
    rw [hp_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
    exact inv_mul_cancel₀ hr_pos.ne'
  have hp_sum : p.1 • L1 x + p.2 • L2 x = 0 := by
    have : p.1 • L1 x + p.2 • L2 x = r⁻¹ • (g 0 • L1 x + g 1 • L2 x) := by
      simp [p, div_eq_inv_mul, smul_add, smul_smul]
    rw [this, hg, smul_zero]
  have hp1_le : |p.1| ≤ 1 := by
    have : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
    have hp1 : ‖p‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp_mem
    simpa [Real.norm_eq_abs, hp1] using this
  have hp2_le : |p.2| ≤ 1 := by
    have : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
    have hp1 : ‖p‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp_mem
    simpa [Real.norm_eq_abs, hp1] using this
  have hdiff : ‖p.1 • L1 x0 + p.2 • L2 x0‖ = ‖p.1 • (L1 x0 - L1 x) + p.2 • (L2 x0 - L2 x)‖ := by
    congr 1
    calc p.1 • L1 x0 + p.2 • L2 x0
        = (p.1 • L1 x0 + p.2 • L2 x0) - (p.1 • L1 x + p.2 • L2 x) := by rw [hp_sum, sub_zero]
      _ = p.1 • (L1 x0 - L1 x) + p.2 • (L2 x0 - L2 x) := by simp [smul_sub]; abel
  have hle_m : φ p0 ≤ φ p := hmin hp_mem
  have hlt_m : φ p < φ p0 := by
    dsimp only [φ]; rw [hdiff]
    calc ‖p.1 • (L1 x0 - L1 x) + p.2 • (L2 x0 - L2 x)‖
        ≤ ‖p.1 • (L1 x0 - L1 x)‖ + ‖p.2 • (L2 x0 - L2 x)‖ := norm_add_le _ _
      _ = |p.1| * ‖L1 x - L1 x0‖ + |p.2| * ‖L2 x - L2 x0‖ := by
          simp [norm_smul, norm_sub_rev]
      _ ≤ 1 * ‖L1 x - L1 x0‖ + 1 * ‖L2 x - L2 x0‖ := by gcongr
      _ < φ p0 / 4 + φ p0 / 4 := by linarith [hx1, hx2]
      _ < φ p0 := by linarith
  linarith

-- 3. Proposition prop:crcq (uniform collar separation)
lemma part3_crcq :
    ∀ (n m r : ℕ) (f : Phase n m → V n) (h : V n → ℝ) (b : V m → ℝ) (β : ℝ)
      (C : Set (Phase n m)),
      let H := barrier f h β
      let DuH := fun z => (fderiv ℝ (H r) z).comp (ContinuousLinearMap.inr ℝ (V n) (V m))
      ContDiff ℝ (r + 1 : ℕ) f → ContDiff ℝ (r + 2 : ℕ) h → ContDiff ℝ 2 b →
      IsCompact C → C ⊆ layer b H r →
      (∀ z ∈ C, b z.2 = 0 → fderiv ℝ b z.2 ≠ 0) →
      (∀ z ∈ C, H r z = 0 → DuH z ≠ 0) →
      (∀ z ∈ C, b z.2 = 0 → H r z = 0 → LinearIndependent ℝ ![fderiv ℝ b z.2, DuH z]) →
      ∃ δ > 0, ∀ z ∈ C,
        (b z.2 ≤ δ → fderiv ℝ b z.2 ≠ 0) ∧
        (H r z ≤ δ → DuH z ≠ 0) ∧
        (b z.2 ≤ δ → H r z ≤ δ → LinearIndependent ℝ ![fderiv ℝ b z.2, DuH z]) := by
  intro n m r f h b β C H DuH hf hh hb hC hCsub hb_nz hH_nz hli
  have hb_cont : Continuous (fun z : Phase n m => b z.2) := hb.continuous.comp continuous_snd
  have hDb_cont : Continuous (fun z : Phase n m => fderiv ℝ b z.2) :=
    ((hb.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous).comp continuous_snd
  have hHr_cont : Continuous (H r) := (barrier_diff hf hh le_rfl).continuous
  have hDuH_cont : Continuous DuH := by
    have h1 := barrier_fderiv_cont (β := β) hf hh le_rfl
    exact ((ContinuousLinearMap.compL ℝ (V m) (Phase n m) ℝ).flip (ContinuousLinearMap.inr ℝ (V n) (V m))).continuous.comp h1
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := collar_of_open_cover hC hb_cont.continuousOn
    (fun z hz => (hCsub hz).1) (isOpen_ne.preimage hDb_cont) hb_nz
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := collar_of_open_cover hC hHr_cont.continuousOn
    (fun z hz => (hCsub hz).2) (isOpen_ne.preimage hDuH_cont) hH_nz
  obtain ⟨δ3, hδ3_pos, hδ3⟩ := collar_of_open_cover hC (hb_cont.max hHr_cont).continuousOn
    (fun z hz => le_trans (hCsub hz).1 (le_max_left _ _))
    (isOpen_linIndep_pair' hDb_cont hDuH_cont)
    (fun z hz h0 => by
      have hb0 : b z.2 = 0 := le_antisymm (le_trans (le_max_left _ _) h0.le) (hCsub hz).1
      have hh0 : H r z = 0 := le_antisymm (le_trans (le_max_right _ _) h0.le) (hCsub hz).2
      exact hli z hz hb0 hh0)
  refine ⟨min δ1 (min δ2 δ3), lt_min hδ1_pos (lt_min hδ2_pos hδ3_pos), fun z hz => ?_⟩
  refine ⟨fun h1 => hδ1 z hz (le_trans h1 (min_le_left _ _)),
    fun h2 => hδ2 z hz (le_trans h2 (le_trans (min_le_right _ _) (min_le_left _ _))),
    fun h1 h2 => hδ3 z hz (max_le
      (le_trans h1 (le_trans (min_le_right _ _) (min_le_right _ _)))
      (le_trans h2 (le_trans (min_le_right _ _) (min_le_right _ _))))⟩

-- 4. Proposition prop:feasible-points-lie-in-bigcap
lemma part4_feasible_in_bigcap :
    ∀ (n m r : ℕ) (f : Phase n m → V n) (h : V n → ℝ) (b : V m → ℝ) (β : ℝ)
      (w : V m → V n) (u : V m),
      0 < β → f (w u, u) = 0 → 0 ≤ h (w u) → 0 ≤ b u →
      (∀ i : ℕ, barrier f h β i (w u, u) = β ^ i * h (w u)) ∧
      (w u, u) ∈ safe b (barrier f h β) r := by
  intro n m r f h b β w u hβ hf hh hb
  have hval : ∀ i : ℕ, barrier f h β i (w u, u) = β ^ i * h (w u) := by
    intro i
    induction i with
    | zero => simp [barrier]
    | succ i ih =>
      simp only [barrier, hf]
      have hz : ((0 : V n), (0 : V m)) = 0 := rfl
      rw [hz, map_zero, zero_add, ih, pow_succ]; ring
  exact ⟨hval, fun i _ => ⟨hb, by rw [hval i]; exact mul_nonneg (pow_nonneg hβ.le i) hh⟩⟩

-- 5a. Exact coordinate-free derivative formula for H_r at an equilibrium
private lemma barrier_fderiv_rec {r : ℕ} {f : Phase n m → V n} {h : V n → ℝ} {β : ℝ}
    {z : Phase n m} (hf : ContDiff ℝ (r + 1 : ℕ) f) (hh : ContDiff ℝ (r + 2 : ℕ) h)
    (hfz : f z = 0) {i : ℕ} (hi : i < r) (p : Phase n m) :
    fderiv ℝ (barrier f h β (i + 1)) z p =
      fderiv ℝ (barrier f h β i) z (fderiv ℝ f z p, 0) + β * fderiv ℝ (barrier f h β i) z p := by
  have hL : HasFDerivAt (fderiv ℝ (barrier f h β i)) (fderiv ℝ (fderiv ℝ (barrier f h β i)) z) z :=
    (barrier_fderiv_diff hf hh (by omega) z).hasFDerivAt
  have hfd : DifferentiableAt ℝ f z :=
    ((hf.differentiable (by simp)) z)
  have hF : HasFDerivAt (fun y : Phase n m => (f y, (0 : V m)))
      ((ContinuousLinearMap.inl ℝ (V n) (V m)).comp (fderiv ℝ f z)) z :=
    hfd.hasFDerivAt.prodMk (hasFDerivAt_const 0 z)
  have h1 : HasFDerivAt (fun y : Phase n m => fderiv ℝ (barrier f h β i) y (f y, 0)) _ z :=
    hL.clm_apply hF
  have h2 : HasFDerivAt (fun y : Phase n m => β * barrier f h β i y)
      (β • fderiv ℝ (barrier f h β i) z) z :=
    (barrier_diff hf hh (by omega) z).hasFDerivAt.const_mul β
  have hsum := h1.add h2
  have hrew : fderiv ℝ (barrier f h β (i + 1)) z p = _ :=
    congrArg (fun L => L p) hsum.fderiv
  rw [hrew]
  simp [hfz, Prod.mk_zero_zero]

private lemma barrier_fderiv_x {r : ℕ} {f : Phase n m → V n} {h : V n → ℝ} {β : ℝ}
    {z : Phase n m} (hf : ContDiff ℝ (r + 1 : ℕ) f) (hh : ContDiff ℝ (r + 2 : ℕ) h)
    (hfz : f z = 0) :
    let Dfx : V n →L[ℝ] V n := (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ (V n) (V m))
    ∀ i ≤ r, ∀ v : V n,
      fderiv ℝ (barrier f h β i) z (v, 0) = fderiv ℝ h z.1 (((Dfx + β • 1) ^ i) v) := by
  intro Dfx i hi
  induction i with
  | zero =>
    intro v
    have hhd : DifferentiableAt ℝ h z.1 :=
      (hh.differentiable (by simp)) z.1
    have hd : HasFDerivAt (fun y : Phase n m => h y.1)
        ((fderiv ℝ h z.1).comp (ContinuousLinearMap.fst ℝ (V n) (V m))) z :=
      hhd.hasFDerivAt.comp z hasFDerivAt_fst
    simp [barrier, hd.fderiv]
  | succ i ih =>
    intro v
    rw [barrier_fderiv_rec hf hh hfz (by omega) (v, 0)]
    have h1 : fderiv ℝ f z (v, 0) = Dfx v := rfl
    rw [h1, ih (by omega) (Dfx v), ih (by omega) v, ← smul_eq_mul, ← map_smul, ← map_add]
    congr 1
    have hcomm : ((Dfx + β • 1) ^ i) (Dfx v) = Dfx (((Dfx + β • 1) ^ i) v) := by
      have hc : Commute (Dfx + β • (1 : V n →L[ℝ] V n)) Dfx := by
        change (Dfx + β • 1) * Dfx = Dfx * (Dfx + β • 1)
        ext x; simp [mul_apply_eq_comp]
      simpa [mul_apply_eq_comp] using congrArg (fun L => L v) (hc.pow_left i)
    rw [pow_succ']
    simp only [mul_apply_eq_comp, add_apply, smul_apply, one_apply_eq_self, hcomm]

private lemma barrier_fderiv_r_u {r : ℕ} (hr : 0 < r)
    {f : Phase n m → V n} {h : V n → ℝ} {β : ℝ} {w : V m → V n} {u : V m}
    (hf : ContDiff ℝ (r + 1 : ℕ) f) (hh : ContDiff ℝ (r + 2 : ℕ) h) (hw : ContDiff ℝ 2 w)
    (heq : ∀ v : V m, f (w v, v) = 0)
    (hrel : ∀ i < r, ∀ q : V m, fderiv ℝ (barrier f h β i) (w u, u) (0, q) = 0) :
    let z : Phase n m := (w u, u)
    let Dfx : V n →L[ℝ] V n := (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ (V n) (V m))
    let Dw : V m →L[ℝ] V n := fderiv ℝ w u
    ∀ q : V m, fderiv ℝ (barrier f h β r) z (0, q) = -fderiv ℝ h (w u) ((Dfx ^ r) (Dw q)) := by
  intro z Dfx Dw q
  let Dfu : V m →L[ℝ] V n := (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ (V n) (V m))
  have hfz : f z = 0 := heq u
  have hfx := barrier_fderiv_x (β := β) hf hh hfz
  have hwu_rel : ∀ v : V m, Dfx (Dw v) + Dfu v = 0 := by
    intro v
    have hfd : DifferentiableAt ℝ f z :=
      hf.differentiable (by simp) z
    have hwd : DifferentiableAt ℝ w u := hw.differentiable (by norm_num) u
    have hpair : HasFDerivAt (fun s : V m => (w s, s))
        (Dw.prod (ContinuousLinearMap.id ℝ (V m))) u :=
      hwd.hasFDerivAt.prodMk (hasFDerivAt_id u)
    have hcomp : HasFDerivAt (fun s : V m => f (w s, s))
        ((fderiv ℝ f z).comp (Dw.prod (ContinuousLinearMap.id ℝ (V m)))) u :=
      show HasFDerivAt (f ∘ fun s : V m => (w s, s)) _ u from
        HasFDerivAt.comp u hfd.hasFDerivAt hpair
    have hz0 : (fderiv ℝ f z).comp (Dw.prod (ContinuousLinearMap.id ℝ (V m))) = 0 := by
      have : (fun s : V m => f (w s, s)) = fun _ => 0 := funext heq
      rw [this] at hcomp
      exact hcomp.unique (hasFDerivAt_const 0 u)
    have hval := congrArg (fun L => L v) hz0
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] at hval
    have hsp : (Dw v, v) = (Dw v, (0 : V m)) + ((0 : V n), v) := by ext <;> simp
    rw [hsp, map_add] at hval
    exact hval
  have hpow_expand : ∀ k : ℕ,
      fderiv ℝ h (w u) (((Dfx + β • 1) ^ k) (Dfu q)) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * β ^ (k - j) * fderiv ℝ h (w u) ((Dfx ^ j) (Dfu q)) := by
    intro k
    have hcomm : Commute Dfx (β • (1 : V n →L[ℝ] V n)) := by
      ext v; simp [mul_apply_eq_comp]
    rw [hcomm.add_pow, sum_apply, map_sum]
    apply Finset.sum_congr rfl; intro j _
    have hscal_pow : ∀ d : ℕ, (β • (1 : V n →L[ℝ] V n)) ^ d = β ^ d • (1 : V n →L[ℝ] V n) := by
      intro d
      induction d with
      | zero => simp
      | succ d ihd =>
        rw [pow_succ, ihd, pow_succ]
        ext v; simp [mul_apply_eq_comp, smul_smul, mul_comm]
    have hscal : (Dfx ^ j * (β • (1 : V n →L[ℝ] V n)) ^ (k - j) * (k.choose j : V n →L[ℝ] V n)) (Dfu q) =
        ((k.choose j : ℝ) * β ^ (k - j)) • ((Dfx ^ j) (Dfu q)) := by
      rw [hscal_pow (k - j), show (k.choose j : V n →L[ℝ] V n) = (k.choose j : ℝ) • 1 by
        ext v; simp]
      simp [mul_apply_eq_comp, smul_smul, mul_comm]
    rw [hscal, map_smul, smul_eq_mul]
  have hzero_lt : ∀ k < r - 1, fderiv ℝ h (w u) ((Dfx ^ k) (Dfu q)) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hfu : fderiv ℝ f z (0, q) = Dfu q := rfl
      have hrec' := barrier_fderiv_rec (β := β) hf hh hfz (by omega : k < r) (0, q)
      rw [hrel (k + 1) (by omega) q, hrel k (by omega) q, mul_zero, add_zero, hfu,
        hfx k (by omega) (Dfu q), hpow_expand k, Finset.sum_range_succ] at hrec'
      have hsum0 : ∑ j ∈ Finset.range k,
          (k.choose j : ℝ) * β ^ (k - j) * fderiv ℝ h (w u) ((Dfx ^ j) (Dfu q)) = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        rw [ih j (Finset.mem_range.mp hj) (lt_trans (Finset.mem_range.mp hj) hk), mul_zero]
      rw [hsum0, zero_add] at hrec'
      simpa using hrec'.symm
  have hlast := barrier_fderiv_rec (β := β) hf hh hfz (by omega : r - 1 < r) (0, q)
  rw [show r - 1 + 1 = r by omega, hrel (r - 1) (by omega) q, mul_zero, add_zero] at hlast
  have hfu : fderiv ℝ f z (0, q) = Dfu q := rfl
  rw [hfu, hfx (r - 1) (by omega) (Dfu q), hpow_expand (r - 1), Finset.sum_range_succ] at hlast
  have hsum0 : ∑ j ∈ Finset.range (r - 1),
      ((r - 1).choose j : ℝ) * β ^ (r - 1 - j) * fderiv ℝ h (w u) ((Dfx ^ j) (Dfu q)) = 0 := by
    apply Finset.sum_eq_zero; intro j hj
    rw [hzero_lt j (Finset.mem_range.mp hj), mul_zero]
  rw [hsum0, zero_add] at hlast
  have hsimp : fderiv ℝ (barrier f h β r) z (0, q) = fderiv ℝ h (w u) ((Dfx ^ (r - 1)) (Dfu q)) := by
    simpa using hlast
  rw [hsimp]
  have hDfu : Dfu q = -Dfx (Dw q) := eq_neg_of_add_eq_zero_right (hwu_rel q)
  rw [hDfu, map_neg, map_neg]
  congr 2
  have hr_eq : r = (r - 1) + 1 := by omega
  conv_rhs => rw [hr_eq, pow_succ]
  rfl

-- Elementary 0/1/2-constraint Farkas lemmas in a finite-dimensional real inner product space
private lemma farkas0 {g : V m} (h : ∀ q : V m, 0 ≤ ⟪g, q⟫) : g = 0 := by
  have := h (-g)
  rw [inner_neg_right, real_inner_self_eq_norm_sq] at this
  have h0 : ‖g‖ = 0 := by nlinarith [norm_nonneg g]
  exact norm_eq_zero.mp h0

private lemma farkas1 {g v : V m} (hv : v ≠ 0) (h : ∀ q : V m, 0 ≤ ⟪v, q⟫ → 0 ≤ ⟪g, q⟫) :
    ∃ s : ℝ, 0 ≤ s ∧ g = s • v := by
  have hvn : 0 < ‖v‖ ^ 2 := by positivity
  let s : ℝ := ⟪g, v⟫ / ‖v‖ ^ 2
  let gperp : V m := g - s • v
  have horth : ⟪v, gperp⟫ = 0 := by
    dsimp only [gperp, s]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm v g]
    field_simp [hvn.ne']; ring
  have hperp : gperp = 0 := by
    have h1 := h (-gperp) (by rw [inner_neg_right, horth, neg_zero])
    have h2 : ⟪g, -gperp⟫ = -‖gperp‖ ^ 2 := by
      rw [inner_neg_right]
      have : ⟪g, gperp⟫ = ⟪gperp, gperp⟫ := by
        have hg : g = gperp + s • v := by dsimp only [gperp]; abel
        rw [hg, inner_add_left, inner_smul_left, RCLike.conj_to_real, horth, mul_zero, add_zero]
      rw [this, real_inner_self_eq_norm_sq]
    rw [h2] at h1
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg gperp])
  have hs_nn : 0 ≤ s := by
    have := h v (by rw [real_inner_self_eq_norm_sq]; exact hvn.le)
    exact div_nonneg this hvn.le
  exact ⟨s, hs_nn, sub_eq_zero.mp hperp⟩

private lemma farkas2 {g v1 v2 ψ : V m} (hψ1 : 0 < ⟪v1, ψ⟫) (hψ2 : 0 < ⟪v2, ψ⟫)
    (h : ∀ q : V m, 0 ≤ ⟪v1, q⟫ → 0 ≤ ⟪v2, q⟫ → 0 ≤ ⟪g, q⟫) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ g = s • v1 + t • v2 := by
  have hv1 : v1 ≠ 0 := by intro h0; simp [h0] at hψ1
  have hv2 : v2 ≠ 0 := by intro h0; simp [h0] at hψ2
  have hn1 : 0 < ‖v1‖ ^ 2 := by positivity
  have hn2 : 0 < ‖v2‖ ^ 2 := by positivity
  let Δ : ℝ := ‖v1‖ ^ 2 * ‖v2‖ ^ 2 - ⟪v1, v2⟫ ^ 2
  have hΔ_nn : 0 ≤ Δ := by
    have hcs := abs_real_inner_le_norm v1 v2
    have hsq : ⟪v1, v2⟫ ^ 2 ≤ (‖v1‖ * ‖v2‖) ^ 2 := by
      rw [← sq_abs ⟪v1, v2⟫]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    dsimp only [Δ]; nlinarith
  by_cases hΔ0 : Δ = 0
  · let c : ℝ := ⟪v1, v2⟫ / ‖v1‖ ^ 2
    have hdep : v2 = c • v1 := by
      have hsq : ‖v2 - c • v1‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm v2 v1]
        dsimp only [c, Δ] at hΔ0 ⊢
        field_simp [hn1.ne']
        rw [real_inner_comm v2 v1] at hΔ0 ⊢
        nlinarith [hΔ0]
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (v2 - c • v1)]))
    have hc_pos : 0 < c := by
      rw [hdep, inner_smul_left, RCLike.conj_to_real] at hψ2
      exact pos_of_mul_pos_left hψ2 hψ1.le
    obtain ⟨s, hs, hgs⟩ := farkas1 hv1 (fun q hq => h q hq (by
      rw [hdep, inner_smul_left, RCLike.conj_to_real]; exact mul_nonneg hc_pos.le hq))
    exact ⟨s, 0, hs, le_rfl, by simpa using hgs⟩
  · have hΔ_pos : 0 < Δ := lt_of_le_of_ne hΔ_nn (Ne.symm hΔ0)
    let s : ℝ := (‖v2‖ ^ 2 * ⟪g, v1⟫ - ⟪v1, v2⟫ * ⟪g, v2⟫) / Δ
    let t : ℝ := (‖v1‖ ^ 2 * ⟪g, v2⟫ - ⟪v1, v2⟫ * ⟪g, v1⟫) / Δ
    let gperp : V m := g - (s • v1 + t • v2)
    have h1 : ⟪v1, gperp⟫ = 0 := by
      dsimp only [gperp, s, t]
      rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm v1 g]
      field_simp [hΔ_pos.ne']
      dsimp only [Δ]; ring
    have h2 : ⟪v2, gperp⟫ = 0 := by
      dsimp only [gperp, s, t]
      rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm v2 v1, real_inner_comm v2 g]
      field_simp [hΔ_pos.ne']
      dsimp only [Δ]; ring_nf
      rw [real_inner_comm v1 v2]; ring
    have hperp : gperp = 0 := by
      have ha := h (-gperp) (by rw [inner_neg_right, h1, neg_zero])
        (by rw [inner_neg_right, h2, neg_zero])
      have hb' : ⟪g, -gperp⟫ = -‖gperp‖ ^ 2 := by
        rw [inner_neg_right]
        have : ⟪g, gperp⟫ = ⟪gperp, gperp⟫ := by
          have hg : g = gperp + (s • v1 + t • v2) := by dsimp only [gperp]; abel
          rw [hg, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
            RCLike.conj_to_real, RCLike.conj_to_real, h1, h2, mul_zero, mul_zero, add_zero, add_zero]
        rw [this, real_inner_self_eq_norm_sq]
      rw [hb'] at ha
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg gperp])
    have hg_eq : g = s • v1 + t • v2 := sub_eq_zero.mp hperp
    let q1 : V m := ‖v2‖ ^ 2 • v1 - ⟪v1, v2⟫ • v2
    have hq1_1 : ⟪v1, q1⟫ = Δ := by
      dsimp only [q1, Δ]; rw [inner_sub_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq]; ring
    have hq1_2 : ⟪v2, q1⟫ = 0 := by
      dsimp only [q1]; rw [inner_sub_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm v2 v1]; ring
    have hs_nn : 0 ≤ s := by
      have := h q1 (hq1_1.symm ▸ hΔ_pos.le) (hq1_2.symm ▸ le_rfl)
      rw [hg_eq, inner_add_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real, hq1_1, hq1_2, mul_zero, add_zero] at this
      exact nonneg_of_mul_nonneg_left this hΔ_pos
    let q2 : V m := ‖v1‖ ^ 2 • v2 - ⟪v1, v2⟫ • v1
    have hq2_1 : ⟪v1, q2⟫ = 0 := by
      dsimp only [q2]; rw [inner_sub_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq]; ring
    have hq2_2 : ⟪v2, q2⟫ = Δ := by
      dsimp only [q2, Δ]; rw [inner_sub_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm v2 v1]; ring
    have ht_nn : 0 ≤ t := by
      have := h q2 (hq2_1.symm ▸ le_rfl) (hq2_2.symm ▸ hΔ_pos.le)
      rw [hg_eq, inner_add_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real, hq2_1, hq2_2, mul_zero, zero_add] at this
      exact nonneg_of_mul_nonneg_left this hΔ_pos
    exact ⟨s, t, hs_nn, ht_nn, hg_eq⟩

private lemma lin_farkas {L g1 g2 : V m →L[ℝ] ℝ} {ψ : V m} {a1 a2 : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hψ1 : a1 = 0 → 0 < g1 ψ) (hψ2 : a2 = 0 → 0 < g2 ψ)
    (h : ∀ q : V m, 0 ≤ g1 q + a1 → 0 ≤ g2 q + a2 → 0 ≤ L q) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s * a1 = 0 ∧ t * a2 = 0 ∧
      ∀ q : V m, L q = s * g1 q + t * g2 q := by
  let g := (InnerProductSpace.toDual ℝ (V m)).symm L
  let v1 := (InnerProductSpace.toDual ℝ (V m)).symm g1
  let v2 := (InnerProductSpace.toDual ℝ (V m)).symm g2
  have hg : ∀ q, L q = ⟪g, q⟫ := fun q => by simp [g]
  have hv1 : ∀ q, g1 q = ⟪v1, q⟫ := fun q => by simp [v1]
  have hv2 : ∀ q, g2 q = ⟪v2, q⟫ := fun q => by simp [v2]
  have hcone : ∀ q : V m, (a1 = 0 → 0 ≤ ⟪v1, q⟫) → (a2 = 0 → 0 ≤ ⟪v2, q⟫) → 0 ≤ ⟪g, q⟫ := by
    intro q hq1 hq2
    have h1 : ∃ t1 > 0, ∀ t ∈ Set.Ioo (0 : ℝ) t1, 0 ≤ g1 (t • q) + a1 := by
      by_cases ha : a1 = 0
      · exact ⟨1, zero_lt_one, fun t ht => by
          rw [ha, add_zero, map_smul, smul_eq_mul, hv1]; exact mul_nonneg ht.1.le (hq1 ha)⟩
      · have hp : 0 < a1 := lt_of_le_of_ne ha1 (Ne.symm ha)
        refine ⟨a1 / (|g1 q| + 1), by positivity, fun t ht => ?_⟩
        rw [map_smul, smul_eq_mul]
        have hlt : t * |g1 q| ≤ a1 := calc
          t * |g1 q| ≤ t * (|g1 q| + 1) := mul_le_mul_of_nonneg_left (by linarith) ht.1.le
          _ ≤ (a1 / (|g1 q| + 1)) * (|g1 q| + 1) := mul_le_mul_of_nonneg_right ht.2.le (by positivity)
          _ = a1 := div_mul_cancel₀ a1 (by positivity)
        have : -|g1 q| ≤ g1 q := (abs_le.mp le_rfl).1
        nlinarith [ht.1]
    have h2 : ∃ t2 > 0, ∀ t ∈ Set.Ioo (0 : ℝ) t2, 0 ≤ g2 (t • q) + a2 := by
      by_cases ha : a2 = 0
      · exact ⟨1, zero_lt_one, fun t ht => by
          rw [ha, add_zero, map_smul, smul_eq_mul, hv2]; exact mul_nonneg ht.1.le (hq2 ha)⟩
      · have hp : 0 < a2 := lt_of_le_of_ne ha2 (Ne.symm ha)
        refine ⟨a2 / (|g2 q| + 1), by positivity, fun t ht => ?_⟩
        rw [map_smul, smul_eq_mul]
        have hlt : t * |g2 q| ≤ a2 := calc
          t * |g2 q| ≤ t * (|g2 q| + 1) := mul_le_mul_of_nonneg_left (by linarith) ht.1.le
          _ ≤ (a2 / (|g2 q| + 1)) * (|g2 q| + 1) := mul_le_mul_of_nonneg_right ht.2.le (by positivity)
          _ = a2 := div_mul_cancel₀ a2 (by positivity)
        have : -|g2 q| ≤ g2 q := (abs_le.mp le_rfl).1
        nlinarith [ht.1]
    obtain ⟨t1, ht1, hok1⟩ := h1
    obtain ⟨t2, ht2, hok2⟩ := h2
    let t := min t1 t2 / 2
    have ht_pos : 0 < t := by positivity
    have hval := h (t • q) (hok1 t ⟨ht_pos, lt_of_lt_of_le (half_lt_self (lt_min ht1 ht2)) (min_le_left t1 t2)⟩)
      (hok2 t ⟨ht_pos, lt_of_lt_of_le (half_lt_self (lt_min ht1 ht2)) (min_le_right t1 t2)⟩)
    rw [map_smul, smul_eq_mul, hg] at hval
    exact nonneg_of_mul_nonneg_right hval ht_pos
  by_cases ha1z : a1 = 0
  · by_cases ha2z : a2 = 0
    · have hψ1' : 0 < ⟪v1, ψ⟫ := by rw [← hv1]; exact hψ1 ha1z
      have hψ2' : 0 < ⟪v2, ψ⟫ := by rw [← hv2]; exact hψ2 ha2z
      obtain ⟨s, t, hs, ht, heq⟩ := farkas2 hψ1' hψ2'
        (fun q hq1 hq2 => hcone q (fun _ => hq1) (fun _ => hq2))
      exact ⟨s, t, hs, ht, by simp [ha1z], by simp [ha2z], fun q => by
        rw [hg, heq, inner_add_left, inner_smul_left, inner_smul_left,
          RCLike.conj_to_real, RCLike.conj_to_real, ← hv1, ← hv2]⟩
    · have hv1_ne : v1 ≠ 0 := by intro h0; have := hψ1 ha1z; rw [hv1, h0] at this; simp at this
      obtain ⟨s, hs, heq⟩ := farkas1 hv1_ne (fun q hq1 => hcone q (fun _ => hq1) (fun h => absurd h ha2z))
      exact ⟨s, 0, hs, le_rfl, by simp [ha1z], by simp, fun q => by
        rw [hg, heq, inner_smul_left, RCLike.conj_to_real, ← hv1]; simp⟩
  · by_cases ha2z : a2 = 0
    · have hv2_ne : v2 ≠ 0 := by intro h0; have := hψ2 ha2z; rw [hv2, h0] at this; simp at this
      obtain ⟨t, ht, heq⟩ := farkas1 hv2_ne (fun q hq2 => hcone q (fun h => absurd h ha1z) (fun _ => hq2))
      exact ⟨0, t, le_rfl, ht, by simp, by simp [ha2z], fun q => by
        rw [hg, heq, inner_smul_left, RCLike.conj_to_real, ← hv2]; simp⟩
    · have hg0 : g = 0 := farkas0 (fun q => hcone q (fun h => absurd h ha1z) (fun h => absurd h ha2z))
      exact ⟨0, 0, le_rfl, le_rfl, by simp, by simp, fun q => by rw [hg, hg0]; simp⟩

-- 5. Proposition prop:critical_points_equilibria
lemma part5_critical_eq :
    ∀ (n m r : ℕ), 0 < r →
    ∀ (f : Phase n m → V n) (h Φ : V n → ℝ) (b : V m → ℝ) (w : V m → V n)
      (β α γ ε : ℝ) (u : V m),
      0 < β → 0 < α → 0 < γ → 0 < ε →
      let H := barrier f h β
      let z : Phase n m := (w u, u)
      let Dfx : V n →L[ℝ] V n := (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ (V n) (V m))
      let Dw : V m →L[ℝ] V n := fderiv ℝ w u
      ContDiff ℝ (r + 1 : ℕ) f → ContDiff ℝ (r + 2 : ℕ) h →
      ContDiff ℝ 2 b → ContDiff ℝ 2 Φ → ContDiff ℝ 2 w →
      (∀ v : V m, f (w v, v) = 0) →
      0 ≤ h (w u) → 0 ≤ b u →
      (∀ i < r, ∀ q : V m, fderiv ℝ (H i) z (0, q) = 0) →
      (∀ q : V m, fderiv ℝ (H r) z (0, q) = -fderiv ℝ h (w u) ((Dfx ^ r) (Dw q))) ∧
      ((∃ ψ : V m, (b u = 0 → 0 < fderiv ℝ b u ψ) ∧
          (h (w u) = 0 → 0 < fderiv ℝ (H r) z (0, ψ))) →
       (0 < h (w u) ∨
        ∃ e : ℝ, e ^ r < 0 ∧
          ∀ q : V m, fderiv ℝ h (w u) ((Dfx ^ r) (Dw q)) = e ^ r * fderiv ℝ h (w u) (Dw q)) →
       (IsSteadyKKT Φ h b w u ↔
         ∀ q : V m, feasible f b H r α γ z q → cost Φ w ε z 0 ≤ cost Φ w ε z q)) := by
  intro n m r hr f h Φ b w β α γ ε u hβ hα hγ hε H z Dfx Dw hf hh hb _ hw heq hhu hbu hrel
  have hb_diff : Differentiable ℝ b := hb.differentiable (by norm_num)
  have hfz : f z = 0 := heq u
  have hHr_u : ∀ q : V m, fderiv ℝ (H r) z (0, q) = -fderiv ℝ h (w u) ((Dfx ^ r) (Dw q)) :=
    barrier_fderiv_r_u hr hf hh hw heq hrel
  have hHr_val : H r z = β ^ r * h (w u) :=
    (part4_feasible_in_bigcap n m r f h b β w u hβ hfz hhu hbu).1 r
  refine ⟨hHr_u, ?_⟩
  intro hmfcq hcond
  have hfeas_rw : ∀ q : V m, feasible f b H r α γ z q ↔
      0 ≤ fderiv ℝ b u q + α * b u ∧ 0 ≤ fderiv ℝ (H r) z (0, q) + γ * (β ^ r * h (w u)) := by
    intro q; unfold feasible
    rw [fderiv_snd_apply hb_diff, show f z = 0 from hfz, hHr_val]
  constructor
  · rintro ⟨_, _, lamH, lamB, hlamH, hlamB, hcompH, hcompB, hstat⟩ q hfq
    rw [hfeas_rw] at hfq
    unfold cost
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      map_zero, mul_zero, add_zero]
    have hstat_q := hstat q
    have htermB : 0 ≤ lamB * fderiv ℝ b u q := by
      have := mul_nonneg hlamB hfq.1
      rw [mul_add, ← mul_assoc, mul_comm lamB α, mul_assoc, hcompB, mul_zero, add_zero] at this
      exact this
    have htermH : 0 ≤ lamH * fderiv ℝ h (w u) (Dw q) := by
      rcases hcond with hpos | ⟨e, her, heig⟩
      · have h0 : lamH = 0 := (mul_eq_zero.mp hcompH).resolve_right hpos.ne'
        rw [h0, zero_mul]
      · have hlp : 0 ≤ -(lamH / e ^ r) := by
          have : lamH / e ^ r ≤ 0 := div_nonpos_of_nonneg_of_nonpos hlamH her.le
          linarith
        have hmul := mul_nonneg hlp hfq.2
        have hcompH' : -(lamH / e ^ r) * (γ * (β ^ r * h (w u))) = 0 := by
          calc -(lamH / e ^ r) * (γ * (β ^ r * h (w u)))
              = -(γ * β ^ r / e ^ r) * (lamH * h (w u)) := by ring
            _ = 0 := by rw [hcompH, mul_zero]
        rw [mul_add, hcompH', add_zero, hHr_u, heig] at hmul
        have heq_t : -(lamH / e ^ r) * -(e ^ r * fderiv ℝ h (w u) (Dw q)) =
            lamH * fderiv ℝ h (w u) (Dw q) := by
          field_simp [her.ne]
        linarith
    have hlin : fderiv ℝ Φ (w u) (Dw q) =
        lamH * fderiv ℝ h (w u) (Dw q) + lamB * fderiv ℝ b u q := by linarith
    have : 0 ≤ ‖q‖ ^ 2 / 2 := by positivity
    rw [hlin]; nlinarith
  · intro hmin
    have hlin_nn : ∀ q : V m,
        0 ≤ fderiv ℝ b u q + α * b u →
        0 ≤ fderiv ℝ (H r) z (0, q) + γ * (β ^ r * h (w u)) →
        0 ≤ ε * fderiv ℝ Φ (w u) (Dw q) := by
      intro q hq1 hq2
      have hfeas_t : ∀ t ∈ Set.Icc (0 : ℝ) 1, feasible f b H r α γ z (t • q) := by
        intro t ht
        have h0t : ((0 : V n), t • q) = t • ((0 : V n), q) := by ext <;> simp
        rw [hfeas_rw, h0t, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have h1 : 0 ≤ t * (fderiv ℝ b u q + α * b u) + (1 - t) * (α * b u) := by
          nlinarith [ht.1, ht.2, mul_nonneg hα.le hbu]
        have h2 : 0 ≤ t * (fderiv ℝ (H r) z (0, q) + γ * (β ^ r * h (w u))) +
            (1 - t) * (γ * (β ^ r * h (w u))) := by
          nlinarith [ht.1, ht.2, mul_nonneg hγ.le (mul_nonneg (pow_nonneg hβ.le r) hhu)]
        exact ⟨by linarith, by linarith⟩
      by_contra hneg
      push Not at hneg
      let Lval : ℝ := ε * fderiv ℝ Φ (w u) (Dw q)
      have hq_ne : ‖q‖ ^ 2 ≠ 0 := by
        intro h0
        have : q = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg q])
        simp [this] at hneg
      let t : ℝ := min 1 (-Lval / ‖q‖ ^ 2)
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hq_ne)))
      have hc := hmin (t • q) (hfeas_t t ⟨ht_pos.le, min_le_left _ _⟩)
      unfold cost at hc
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        map_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
        mul_pow, map_smul, smul_eq_mul] at hc
      have htle : t * ‖q‖ ^ 2 ≤ -Lval := by
        have := min_le_right (1 : ℝ) (-Lval / ‖q‖ ^ 2)
        have hposq : 0 < ‖q‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hq_ne)
        calc t * ‖q‖ ^ 2 ≤ (-Lval / ‖q‖ ^ 2) * ‖q‖ ^ 2 := mul_le_mul_of_nonneg_right this hposq.le
          _ = -Lval := div_mul_cancel₀ (-Lval) hposq.ne'
      have : t * (t * ‖q‖ ^ 2 / 2 + Lval) ≥ 0 := by nlinarith
      nlinarith
    obtain ⟨ψ, hψ1, hψ2⟩ := hmfcq
    let L : V m →L[ℝ] ℝ := ε • (fderiv ℝ Φ (w u)).comp Dw
    let g1 : V m →L[ℝ] ℝ := fderiv ℝ b u
    let g2 : V m →L[ℝ] ℝ := (fderiv ℝ (H r) z).comp (ContinuousLinearMap.inr ℝ (V n) (V m))
    have ha1 : 0 ≤ α * b u := mul_nonneg hα.le hbu
    have ha2 : 0 ≤ γ * (β ^ r * h (w u)) := mul_nonneg hγ.le (mul_nonneg (pow_nonneg hβ.le r) hhu)
    obtain ⟨s, t, hs, ht, hcs, hct, hrep⟩ := lin_farkas (L := L) (g1 := g1) (g2 := g2)
      ha1 ha2
      (fun hz => hψ1 ((mul_eq_zero.mp hz).resolve_left hα.ne'))
      (fun hz => hψ2 ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hγ.ne')).resolve_left (pow_pos hβ r).ne'))
      (fun q hq1 hq2 => by simpa [L, g1, g2] using hlin_nn q hq1 hq2)
    have hcompB : (s / ε) * b u = 0 := by
      have h0 : s * b u = 0 := by
        have := (mul_eq_zero.mp (by linarith [hcs] : α * (s * b u) = 0)).resolve_left hα.ne'
        exact this
      rw [div_mul_eq_mul_div, h0, zero_div]
    have hct_h : t * h (w u) = 0 := by
      have h0 : (γ * β ^ r) * (t * h (w u)) = 0 := by linarith [hct]
      exact (mul_eq_zero.mp h0).resolve_left (mul_pos hγ (pow_pos hβ r)).ne'
    refine ⟨hhu, hbu, ?_⟩
    rcases hcond with hpos | ⟨e, her, heig⟩
    · have ht0 : t = 0 := (mul_eq_zero.mp hct_h).resolve_right hpos.ne'
      refine ⟨0, s / ε, le_rfl, div_nonneg hs hε.le, by simp, hcompB, fun q => ?_⟩
      have hq := hrep q
      simp only [L, g1, g2, ht0, zero_mul, add_zero, smul_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul] at hq
      have hdiv := congrArg (· / ε) hq
      rw [mul_div_cancel_left₀ _ hε.ne', mul_div_right_comm] at hdiv
      linarith
    · let lamH : ℝ := -(e ^ r / ε) * t
      have hlamH_nn : 0 ≤ lamH := by
        dsimp only [lamH]
        have : 0 ≤ -(e ^ r / ε) := by
          have : e ^ r / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg her.le hε.le
          linarith
        exact mul_nonneg this ht
      have hcompH : lamH * h (w u) = 0 := by
        dsimp only [lamH]; rw [mul_assoc, hct_h, mul_zero]
      refine ⟨lamH, s / ε, hlamH_nn, div_nonneg hs hε.le, hcompH, hcompB, fun q => ?_⟩
      have hq := hrep q
      simp only [L, g1, g2, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, smul_eq_mul] at hq
      rw [hHr_u, heig] at hq
      have hdiv := congrArg (· / ε) hq
      have : (s * fderiv ℝ b u q + t * -(e ^ r * fderiv ℝ h (w u) (Dw q))) / ε =
          (s / ε) * fderiv ℝ b u q + lamH * fderiv ℝ h (w u) (Dw q) := by
        dsimp only [lamH]; ring
      rw [this, mul_div_cancel_left₀ _ hε.ne'] at hdiv
      linarith

-- 6. Proposition prop:regularization
lemma part6_regularization :
    ∀ (n m : ℕ) (Φ h : V n → ℝ) (b : V m → ℝ) (w : V m → V n) (uStar : V m),
      Continuous Φ → Continuous h → Continuous w →
      DifferentiableAt ℝ h (w uStar) → DifferentiableAt ℝ w uStar →
      DifferentiableAt ℝ b uStar →
      0 ≤ b uStar → h (w uStar) = 0 →
      (∀ u : V m, 0 ≤ b u → 0 ≤ h (w u) → Φ (w uStar) ≤ Φ (w u)) →
      (∃ v : V m, 0 < fderiv ℝ h (w uStar) (fderiv ℝ w uStar v) ∧
        (b uStar = 0 → 0 < fderiv ℝ b uStar v)) →
      ∀ c > 0, ∃ p > 0, ∃ ε > 0,
        (∃ uc : V m, 0 ≤ b uc ∧ 0 < h (w uc) ∧ h (w uc) = ε ∧
          Φ (w uc) < Φ (w uStar) + p * ε ^ 2 ∧ |Φ (w uc) - Φ (w uStar)| < c) ∧
        ∀ u' : V m, 0 ≤ b u' → 0 ≤ h (w u') →
          (∀ u : V m, 0 ≤ b u → 0 ≤ h (w u) →
            Φ (w u') + p * (ε - h (w u')) ^ 2 ≤ Φ (w u) + p * (ε - h (w u)) ^ 2) →
          0 < h (w u') ∧ |Φ (w u') - Φ (w uStar)| < c := by
  intro n m Φ h b w uStar hΦ hh hw hdh hdw hdb hb0 hh0 hopt ⟨v, hdv_h, hdv_b⟩ c hc
  have hline : HasDerivAt (fun s : ℝ => uStar + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add uStar
  have hdw0 : HasFDerivAt w (fderiv ℝ w uStar) (uStar + (0 : ℝ) • v) := by
    simpa using hdw.hasFDerivAt
  have hdh0 : HasFDerivAt h (fderiv ℝ h (w uStar)) (w (uStar + (0 : ℝ) • v)) := by
    simpa using hdh.hasFDerivAt
  have hhw_d : HasDerivAt (fun s : ℝ => h (w (uStar + s • v)))
      (fderiv ℝ h (w uStar) (fderiv ℝ w uStar v)) 0 :=
    hdh0.comp_hasDerivAt 0 (hdw0.comp_hasDerivAt 0 hline)
  have hb_ev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ b (uStar + s • v) := by
    by_cases hbz : b uStar = 0
    · have hdb0 : HasFDerivAt b (fderiv ℝ b uStar) (uStar + (0 : ℝ) • v) := by
        simpa using hdb.hasFDerivAt
      have hbd : HasDerivAt (fun s : ℝ => b (uStar + s • v)) (fderiv ℝ b uStar v) 0 :=
        hdb0.comp_hasDerivAt 0 hline
      have hpos := hdv_b hbz
      have hslope : Filter.Tendsto (fun s : ℝ => (b (uStar + s • v) - b uStar) / s)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ b uStar v)) := by
        have ht0 := (hasDerivAt_iff_tendsto_slope.mp hbd).mono_left
          (nhdsWithin_mono 0 (fun s (hs : s ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hs))
        exact ht0.congr (fun s => by simp [slope_def_field, sub_zero])
      filter_upwards [hslope.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with s hs hs0
      rw [hbz, sub_zero] at hs
      exact ((div_pos_iff_of_pos_right hs0).mp hs).le
    · have hpos : 0 < b uStar := lt_of_le_of_ne hb0 (Ne.symm hbz)
      have hc_b0 : ContinuousAt b (uStar + (0 : ℝ) • v) := by simpa using hdb.continuousAt
      have hc_line : ContinuousAt (fun s : ℝ => uStar + s • v) 0 := by fun_prop
      have hc_b : ContinuousAt (fun s : ℝ => b (uStar + s • v)) 0 :=
        show ContinuousAt (b ∘ fun s : ℝ => uStar + s • v) 0 from
          ContinuousAt.comp hc_b0 hc_line
      have hev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < b (uStar + s • v) :=
        (hc_b.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (lt_mem_nhds (by simpa using hpos))
      filter_upwards [hev] with s hs
      exact hs.le
  have hh_ev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < h (w (uStar + s • v)) := by
    have hslope : Filter.Tendsto (fun s : ℝ => (h (w (uStar + s • v)) - h (w uStar)) / s)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ h (w uStar) (fderiv ℝ w uStar v))) := by
      have ht0 := (hasDerivAt_iff_tendsto_slope.mp hhw_d).mono_left
        (nhdsWithin_mono 0 (fun s (hs : s ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hs))
      exact ht0.congr (fun s => by simp [slope_def_field, sub_zero])
    filter_upwards [hslope.eventually (lt_mem_nhds hdv_h), self_mem_nhdsWithin] with s hs hs0
    rw [hh0, sub_zero] at hs
    exact (div_pos_iff_of_pos_right hs0).mp hs
  have hΦ_ev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |Φ (w (uStar + s • v)) - Φ (w uStar)| < c := by
    have hc_Φ : ContinuousAt (fun s : ℝ => |Φ (w (uStar + s • v)) - Φ (w uStar)|) 0 := by
      have : Continuous (fun s : ℝ => |Φ (w (uStar + s • v)) - Φ (w uStar)|) := by fun_prop
      exact this.continuousAt
    have hlt0 : |Φ (w (uStar + (0 : ℝ) • v)) - Φ (w uStar)| < c := by simpa using hc
    exact (hc_Φ.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hlt0)
  have hall : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 ≤ b (uStar + s • v) ∧ 0 < h (w (uStar + s • v)) ∧
      |Φ (w (uStar + s • v)) - Φ (w uStar)| < c := by
    filter_upwards [hb_ev, hh_ev, hΦ_ev] with s h1 h2 h3; exact ⟨h1, h2, h3⟩
  obtain ⟨s0, hsb, hsh, hsΦ⟩ := hall.exists
  let uc : V m := uStar + s0 • v
  let ε : ℝ := h (w uc)
  have hε_pos : 0 < ε := hsh
  let p : ℝ := (c + 1) / ε ^ 2
  have hp_pos : 0 < p := by positivity
  have hpe : p * ε ^ 2 = c + 1 := by dsimp only [p]; field_simp [hε_pos.ne']
  have hbeat : Φ (w uc) < Φ (w uStar) + p * ε ^ 2 := by
    rw [hpe]; linarith [(abs_lt.mp hsΦ).2]
  refine ⟨p, hp_pos, ε, hε_pos, ⟨uc, hsb, hsh, rfl, hbeat, hsΦ⟩, ?_⟩
  intro u' hb' hh' hmin'
  have hcmp := hmin' uc hsb hsh.le
  simp only [show ε - h (w uc) = 0 from sub_self ε, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero] at hcmp
  have hne0 : h (w u') ≠ 0 := by
    intro h0
    have hlow : Φ (w uStar) ≤ Φ (w u') := hopt u' hb' hh'
    rw [h0, sub_zero] at hcmp
    linarith
  have hpos' : 0 < h (w u') := lt_of_le_of_ne hh' (Ne.symm hne0)
  have hlow : Φ (w uStar) ≤ Φ (w u') := hopt u' hb' hh'
  have hup : Φ (w u') ≤ Φ (w uc) := by
    have : 0 ≤ p * (ε - h (w u')) ^ 2 := by positivity
    linarith
  refine ⟨hpos', abs_lt.mpr ⟨by linarith, by linarith [(abs_lt.mp hsΦ).2]⟩⟩

end
end OMA.P_arxiv_2602_09928_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_09928_c2.main :=
  ⟨OMA.P_arxiv_2602_09928_c2.part1_safety, OMA.P_arxiv_2602_09928_c2.part2_feasibility,
   OMA.P_arxiv_2602_09928_c2.part3_crcq, OMA.P_arxiv_2602_09928_c2.part4_feasible_in_bigcap,
   OMA.P_arxiv_2602_09928_c2.part5_critical_eq, OMA.P_arxiv_2602_09928_c2.part6_regularization⟩
