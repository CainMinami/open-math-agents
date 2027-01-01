import OMAStatements.S_arxiv_2411_09113_c2

namespace OMA.P_arxiv_2411_09113_c2

open Finset Metric

noncomputable def dualAdj {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (T : X →L[ℝ] Y) : Y →L[ℝ] StrongDual ℝ X :=
  ((ContinuousLinearMap.compL ℝ X Y ℝ).flip T).comp (innerSL ℝ)

def IsSubgrad {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (dom : Set X) (R : X → ℝ) (x : X) (ξ : StrongDual ℝ X) : Prop :=
  x ∈ dom ∧ ∀ xbar ∈ dom, R x + ξ (xbar - x) ≤ R xbar

def bregman {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : X → ℝ) (x : X) (ξ : StrongDual ℝ X) (xbar : X) : ℝ :=
  R xbar - R x - ξ (xbar - x)

def IsStronglyConvexOn {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (dom : Set X) (R : X → ℝ) (σ : ℝ) : Prop :=
  0 < σ ∧ Convex ℝ dom ∧
  ∀ xbar ∈ dom, ∀ x ∈ dom, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    R (t • xbar + (1 - t) • x) + σ * t * (1 - t) * ‖xbar - x‖ ^ 2 ≤
      t * R xbar + (1 - t) * R x

def IsLandweberIter {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (dom : Set X) (R : X → ℝ) (F : X → Y) (F' : X → X →L[ℝ] Y)
    (x0 : X) (ξ0 : StrongDual ℝ X) (yδ : Y)
    (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X) (γ : ℕ → ℝ) : Prop :=
  x 0 = x0 ∧ ξ 0 = ξ0 ∧
  (∀ k, ξ (k + 1) = ξ k - γ k • dualAdj (F' (x k)) (F (x k) - yδ)) ∧
  (∀ k, IsSubgrad dom R (x k) (ξ k))

def HasAss1 {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (dom : Set X) (R : X → ℝ) (F : X → Y) (F' : X → X →L[ℝ] Y)
    (x0 : X) (ξ0 : StrongDual ℝ X) (xdag : X) (y : Y)
    (σ ρ L η : ℝ) : Prop :=
  0 < ρ ∧ 0 ≤ L ∧ 0 ≤ η ∧ η < 1 ∧
  xdag ∈ dom ∧ F xdag = y ∧
  bregman R x0 ξ0 xdag ≤ σ * ρ ^ 2 / 2 ∧
  (∀ x ∈ Metric.ball x0 (2 * ρ), HasFDerivAt F (F' x) x ∧ ‖F' x‖ ≤ L) ∧
  (∀ x1 ∈ Metric.ball x0 (2 * ρ), ∀ x2 ∈ Metric.ball x0 (2 * ρ),
    ‖F x1 - F x2 - F' x2 (x1 - x2)‖ ≤ η * ‖F x1 - F x2‖)

def HasAss15 {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (F' : X → X →L[ℝ] Y) (x0 xdag : X) (ρ κ0 : ℝ) (Q : X → Y →L[ℝ] Y) : Prop :=
  0 ≤ κ0 ∧
  ∀ x ∈ Metric.ball x0 (2 * ρ),
    F' x = (Q x).comp (F' xdag) ∧
    ‖ContinuousLinearMap.id ℝ Y - Q x‖ ≤ κ0 * ‖x - xdag‖

def HasSourceCond {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (dom : Set X) (R : X → ℝ) (F' : X → X →L[ℝ] Y)
    (ξ0 : StrongDual ℝ X) (xdag : X) (lamdag : Y) : Prop :=
  IsSubgrad dom R xdag (ξ0 + dualAdj (F' xdag) lamdag)

def StepBounds {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F : X → Y) (F' : X → X →L[ℝ] Y) (yδ : Y)
    (x : ℕ → X) (γ : ℕ → ℝ) (γlo γc γbar : ℝ) (k : ℕ) : Prop :=
  γlo ≤ γ k ∧ γ k ≤ γbar ∧
  γ k * ‖dualAdj (F' (x k)) (F (x k) - yδ)‖ ^ 2 ≤ γc * ‖F (x k) - yδ‖ ^ 2

def IsDPStop {X Y : Type} [NormedAddCommGroup Y]
    (F : X → Y) (yδ : Y) (τ δ : ℝ) (x : ℕ → X) (kd : ℕ) : Prop :=
  ‖F (x kd) - yδ‖ ≤ τ * δ ∧ ∀ k < kd, τ * δ < ‖F (x k) - yδ‖

noncomputable def minErrStep {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F : X → Y) (F' : X → X →L[ℝ] Y) (yδ : Y)
    (γc γbar : ℝ) (xk : X) : ℝ :=
  open scoped Classical in
  let r := F xk - yδ
  let g := dualAdj (F' xk) r
  if g = 0 then γbar else min (γc * ‖r‖ ^ 2 / ‖g‖ ^ 2) γbar

noncomputable def adaptiveStep {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F : X → Y) (F' : X → X →L[ℝ] Y) (yδ : Y)
    (γ0 γbar η τ L δ : ℝ) (xk : X) : ℝ :=
  open scoped Classical in
  let r := F xk - yδ
  if τ * δ < ‖r‖ then
    let g := dualAdj (F' xk) r
    if g = 0 then γbar
    else min (γ0 * ((1 - η) * ‖r‖ - (1 + η) * δ) * ‖r‖ / ‖g‖ ^ 2) γbar
  else min (γ0 * (1 - η) / L ^ 2) γbar

/-! ## Helper lemmas for `dualAdj` and Hilbert-space MVT -/

private lemma dualAdj_apply {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (T : X →L[ℝ] Y) (r : Y) (v : X) :
    dualAdj T r v = inner ℝ r (T v) := by
  simp [dualAdj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, innerSL_apply_apply]

private lemma norm_dualAdj_le {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (T : X →L[ℝ] Y) (r : Y) :
    ‖dualAdj T r‖ ≤ ‖T‖ * ‖r‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [dualAdj_apply]
  calc ‖inner ℝ r (T v)‖ ≤ ‖r‖ * ‖T v‖ := norm_inner_le_norm r (T v)
    _ ≤ ‖r‖ * (‖T‖ * ‖v‖) := mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg r)
    _ = ‖T‖ * ‖r‖ * ‖v‖ := by ring

private lemma dualAdj_comp {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (Q : Y →L[ℝ] Y) (A : X →L[ℝ] Y) (r : Y) :
    dualAdj (Q.comp A) r = dualAdj A (Q.adjoint r) := by
  ext v
  simp [dualAdj_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]

private lemma norm_sub_le_of_hasDerivAt_bound {Y : Type}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (g g' : ℝ → Y) (φ φ' : ℝ → ℝ)
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g' t‖ ≤ φ' t) :
    ‖g 1 - g 0‖ ≤ φ 1 - φ 0 := by
  by_cases hz : g 1 - g 0 = 0
  · rw [hz, norm_zero]
    have hmono : MonotoneOn φ (Set.Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t ht => (hφ t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hφ t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hφ t (interior_subset ht)).deriv]
          exact le_trans (norm_nonneg _) (hbd t (interior_subset ht)))
    have := hmono (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      (by norm_num)
    linarith
  · have hpos : 0 < ‖g 1 - g 0‖ := norm_pos_iff.mpr hz
    let u : Y := (‖g 1 - g 0‖)⁻¹ • (g 1 - g 0)
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (ne_of_gt hpos)]
    let ψ : ℝ → ℝ := fun t => inner ℝ u (g t) - φ t
    have hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (inner ℝ u (g' t) - φ' t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => inner ℝ u (g s)) (inner ℝ u (g' t)) t := by
        simpa using (hasDerivAt_const t u).inner ℝ (hg t ht)
      exact h1.sub (hφ t ht)
    have hanti : AntitoneOn ψ (Set.Icc (0 : ℝ) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun t ht => (hψ t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hψ t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hψ t (interior_subset ht)).deriv]
          have hcs : inner ℝ u (g' t) ≤ ‖u‖ * ‖g' t‖ := real_inner_le_norm u (g' t)
          rw [hu, one_mul] at hcs
          linarith [hbd t (interior_subset ht)])
    have hle := hanti (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) (by norm_num)
    have hval : inner ℝ u (g 1) - inner ℝ u (g 0) = ‖g 1 - g 0‖ := by
      rw [← inner_sub_right]
      simp only [u, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [ne_of_gt hpos]
    dsimp only [ψ] at hle
    linarith

private lemma sum_range_sub (n : ℕ) :
    ∑ k ∈ Finset.range n, ((n - k : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      rw [ih]; push_cast; ring

/-! ## (0) Parent statement: Lemma 3.6 (`Land:lem3`) -/

lemma parent_lem36 (a b : ℕ → ℝ) (c : ℝ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hc : 0 ≤ c)
    (hb_mono : Monotone b)
    (hineq : ∀ k, a k ^ 2 ≤ b k ^ 2 + c * ∑ j ∈ Finset.range k, a j) :
    ∀ k, a k ≤ b k + c * k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      have hsum : ∑ j ∈ Finset.range k, a j ≤ ∑ j ∈ Finset.range k, (b j + c * j) :=
        Finset.sum_le_sum fun j hj => ih j (mem_range.mp hj)
      have hsum2 : ∑ j ∈ Finset.range k, (b j + c * j) ≤ k * b k + c * k ^ 2 := by
        have h1 : ∑ j ∈ Finset.range k, b j ≤ k * b k := by
          calc ∑ j ∈ Finset.range k, b j
              ≤ ∑ _j ∈ Finset.range k, b k :=
                Finset.sum_le_sum fun j hj => hb_mono (le_of_lt (mem_range.mp hj))
            _ = k * b k := by simp
        have h2 : ∑ j ∈ Finset.range k, c * (j : ℝ) ≤ c * (k : ℝ) ^ 2 := by
          calc ∑ j ∈ Finset.range k, c * (j : ℝ)
              ≤ ∑ _j ∈ Finset.range k, c * (k : ℝ) :=
                Finset.sum_le_sum fun j hj =>
                  mul_le_mul_of_nonneg_left (by exact_mod_cast le_of_lt (mem_range.mp hj)) hc
            _ = c * (k : ℝ) ^ 2 := by simp [sq]; ring
        rw [Finset.sum_add_distrib]
        linarith
      have hsq : a k ^ 2 ≤ (b k + c * k) ^ 2 := by
        have h1 := hineq k
        have h2 := mul_le_mul_of_nonneg_left (le_trans hsum hsum2) hc
        have h3 : b k ^ 2 + c * (k * b k + c * k ^ 2) ≤ (b k + c * k) ^ 2 := by
          have := hb k; have : 0 ≤ c * k * b k := by positivity
          nlinarith
        linarith
      nlinarith [ha k, hb k, show (0 : ℝ) ≤ c * k by positivity]

/-! ## (1) Section 2 Bregman identities -/

lemma bregman_three_point {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : X → ℝ) (x x1 x2 : X) (ξ1 ξ2 : StrongDual ℝ X) :
    bregman R x2 ξ2 x - bregman R x1 ξ1 x =
      bregman R x2 ξ2 x1 + (ξ2 - ξ1) (x1 - x) := by
  simp only [bregman, sub_apply, map_sub]
  ring

lemma bregman_ge_sq {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {dom : Set X} {R : X → ℝ} {σ : ℝ} (hR : IsStronglyConvexOn dom R σ)
    {xbar x : X} {ξ : StrongDual ℝ X} (hxbar : xbar ∈ dom)
    (hsub : IsSubgrad dom R x ξ) :
    σ * ‖xbar - x‖ ^ 2 ≤ bregman R x ξ xbar := by
  obtain ⟨hσ, hconv, hsc⟩ := hR
  obtain ⟨hx, hmin⟩ := hsub
  have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 →
      σ * (1 - t) * ‖xbar - x‖ ^ 2 ≤ bregman R x ξ xbar := by
    intro t ht0 ht1
    have hz : t • xbar + (1 - t) • x ∈ dom := hconv hxbar hx (le_of_lt ht0) (by linarith) (by ring)
    have h1 := hmin (t • xbar + (1 - t) • x) hz
    have h2 := hsc xbar hxbar x hx t (le_of_lt ht0) ht1
    have hdiff : t • xbar + (1 - t) • x - x = t • (xbar - x) := by
      simp [sub_smul, smul_sub]; abel
    have hlin : ξ (t • xbar + (1 - t) • x - x) = t * ξ (xbar - x) := by
      rw [hdiff, map_smul, smul_eq_mul]
    rw [hlin] at h1
    have hmul : t * (σ * (1 - t) * ‖xbar - x‖ ^ 2) ≤ t * bregman R x ξ xbar := by
      dsimp only [bregman]
      nlinarith
    exact le_of_mul_le_mul_left hmul ht0
  by_contra hlt
  push Not at hlt
  set gap := σ * ‖xbar - x‖ ^ 2 - bregman R x ξ xbar
  have hgap : 0 < gap := by dsimp [gap]; linarith
  by_cases hn : ‖xbar - x‖ = 0
  · have h0 := hstep 1 (by norm_num) le_rfl
    simp [hn] at h0 hlt
    linarith
  · have hsq_pos : 0 < σ * ‖xbar - x‖ ^ 2 := by positivity
    let t := min 1 (gap / (2 * (σ * ‖xbar - x‖ ^ 2)))
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht2 : t ≤ gap / (2 * (σ * ‖xbar - x‖ ^ 2)) := min_le_right _ _
    have hmul : t * (σ * ‖xbar - x‖ ^ 2) ≤ gap / 2 := by
      have := mul_le_mul_of_nonneg_right ht2 (le_of_lt hsq_pos)
      field_simp [ne_of_gt hsq_pos] at this ⊢
      linarith
    have hb := hstep t ht0 ht1
    dsimp [gap] at hmul
    nlinarith

lemma bregman_le_dual_sq {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {dom : Set X} {R : X → ℝ} {σ : ℝ} (hR : IsStronglyConvexOn dom R σ)
    {x1 x2 : X} {ξ1 ξ2 : StrongDual ℝ X}
    (hsub1 : IsSubgrad dom R x1 ξ1) (hsub2 : IsSubgrad dom R x2 ξ2) :
    bregman R x2 ξ2 x1 ≤ (1 / (4 * σ)) * ‖ξ2 - ξ1‖ ^ 2 := by
  have hσ := hR.1
  have hsum : bregman R x2 ξ2 x1 + bregman R x1 ξ1 x2 = (ξ2 - ξ1) (x2 - x1) := by
    simp only [bregman, sub_apply, map_sub]
    ring
  have hlow : σ * ‖x2 - x1‖ ^ 2 ≤ bregman R x1 ξ1 x2 := bregman_ge_sq hR hsub2.1 hsub1
  have hpair : (ξ2 - ξ1) (x2 - x1) ≤ ‖ξ2 - ξ1‖ * ‖x2 - x1‖ := by
    calc (ξ2 - ξ1) (x2 - x1) ≤ ‖(ξ2 - ξ1) (x2 - x1)‖ := Real.le_norm_self _
      _ ≤ ‖ξ2 - ξ1‖ * ‖x2 - x1‖ := (ξ2 - ξ1).le_opNorm (x2 - x1)
  have hquad : ‖ξ2 - ξ1‖ * ‖x2 - x1‖ - σ * ‖x2 - x1‖ ^ 2 ≤ (1 / (4 * σ)) * ‖ξ2 - ξ1‖ ^ 2 := by
    have hsq : 0 ≤ (‖ξ2 - ξ1‖ - 2 * σ * ‖x2 - x1‖) ^ 2 := sq_nonneg _
    have h4σ : 0 < 4 * σ := by positivity
    rw [one_div, inv_mul_eq_div, le_div_iff₀ h4σ]
    nlinarith
  linarith

/-! ## (2) Range invariance implies tangential cone condition -/

lemma ass15_implies_tcc (X Y : Type)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F : X → Y) (F' : X → X →L[ℝ] Y) (x0 xdag : X) (ρ κ0 : ℝ) (Q : X → Y →L[ℝ] Y)
    (hρ : 0 < ρ) (hxdag : ‖xdag - x0‖ ≤ ρ)
    (hderiv : ∀ x ∈ Metric.ball x0 (2 * ρ), HasFDerivAt F (F' x) x)
    (h15 : HasAss15 F' x0 xdag ρ κ0 Q)
    (hsmall : 9 * κ0 * ρ < 1) :
    let η := 6 * κ0 * ρ / (1 - 3 * κ0 * ρ)
    0 ≤ η ∧ η < 1 ∧
    ∀ x1 ∈ Metric.ball x0 (2 * ρ), ∀ x2 ∈ Metric.ball x0 (2 * ρ),
      ‖F x1 - F x2 - F' x2 (x1 - x2)‖ ≤ η * ‖F x1 - F x2‖ := by
  obtain ⟨hκ0, hQ⟩ := h15
  have hden : 0 < 1 - 3 * κ0 * ρ := by nlinarith
  have hη0 : 0 ≤ 6 * κ0 * ρ / (1 - 3 * κ0 * ρ) := div_nonneg (by positivity) (le_of_lt hden)
  have hη1 : 6 * κ0 * ρ / (1 - 3 * κ0 * ρ) < 1 := by
    rw [div_lt_one hden]; linarith
  refine ⟨hη0, hη1, fun x1 hx1 x2 hx2 => ?_⟩
  set A := F' xdag
  have hball_dist : ∀ x ∈ Metric.ball x0 (2 * ρ), ‖x - xdag‖ ≤ 3 * ρ := fun x hx => by
    have hx' : ‖x - x0‖ < 2 * ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have htri : ‖x - xdag‖ ≤ ‖x - x0‖ + ‖x0 - xdag‖ := norm_sub_le_norm_sub_add_norm_sub x x0 xdag
    rw [norm_sub_rev x0 xdag] at htri
    linarith
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x2 + t • (x1 - x2) ∈ Metric.ball x0 (2 * ρ) := by
    intro t ht
    have hconv := convex_ball x0 (2 * ρ)
    have heq : x2 + t • (x1 - x2) = t • x1 + (1 - t) • x2 := by
      simp [sub_smul, smul_sub]; abel
    rw [heq]
    exact hconv hx1 hx2 ht.1 (by linarith [ht.2]) (by ring)
  have hA_diff : ‖F x1 - F x2 - A (x1 - x2)‖ ≤ 3 * κ0 * ρ * ‖A (x1 - x2)‖ := by
    let g : ℝ → Y := fun t => F (x2 + t • (x1 - x2)) - t • A (x1 - x2)
    let g' : ℝ → Y := fun t => F' (x2 + t • (x1 - x2)) (x1 - x2) - A (x1 - x2)
    let c := 3 * κ0 * ρ * ‖A (x1 - x2)‖
    have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht => by
      have hp : HasDerivAt (fun s : ℝ => x2 + s • (x1 - x2)) (x1 - x2) t := by
        simpa using ((hasDerivAt_id t).smul_const (x1 - x2)).const_add x2
      have h1 := (hderiv _ (hseg t ht)).comp_hasDerivAt t hp
      have h2 : HasDerivAt (fun s : ℝ => s • A (x1 - x2)) (A (x1 - x2)) t := by
        simpa using (hasDerivAt_id t).smul_const (A (x1 - x2))
      exact h1.sub h2
    have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g' t‖ ≤ c := fun t ht => by
      have hqt := hQ _ (hseg t ht)
      have heq : g' t = -(ContinuousLinearMap.id ℝ Y - Q (x2 + t • (x1 - x2))) (A (x1 - x2)) := by
        simp [g', hqt.1, A]
      rw [heq, norm_neg]
      calc ‖(ContinuousLinearMap.id ℝ Y - Q (x2 + t • (x1 - x2))) (A (x1 - x2))‖
          ≤ ‖ContinuousLinearMap.id ℝ Y - Q (x2 + t • (x1 - x2))‖ * ‖A (x1 - x2)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (κ0 * ‖x2 + t • (x1 - x2) - xdag‖) * ‖A (x1 - x2)‖ :=
            mul_le_mul_of_nonneg_right hqt.2 (norm_nonneg _)
        _ ≤ (κ0 * (3 * ρ)) * ‖A (x1 - x2)‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hball_dist _ (hseg t ht)) hκ0) (norm_nonneg _)
        _ = c := by ring
    have hres := norm_sub_le_of_hasDerivAt_bound g g' (fun t => c * t) (fun _ => c)
      hg (fun t _ => by simpa using (hasDerivAt_id t).const_mul c) hbd
    have hg1 : g 1 - g 0 = F x1 - F x2 - A (x1 - x2) := by simp [g, map_sub]; abel
    simpa [hg1, c] using hres
  have hA_le : ‖A (x1 - x2)‖ ≤ ‖F x1 - F x2‖ / (1 - 3 * κ0 * ρ) := by
    have htri : ‖A (x1 - x2)‖ - ‖F x1 - F x2‖ ≤ ‖F x1 - F x2 - A (x1 - x2)‖ := by
      have := norm_sub_norm_le (A (x1 - x2)) (F x1 - F x2)
      rwa [norm_sub_rev (A (x1 - x2))] at this
    rw [le_div_iff₀ hden]
    linarith
  have hF2_diff : ‖F x1 - F x2 - F' x2 (x1 - x2)‖ ≤ 6 * κ0 * ρ * ‖A (x1 - x2)‖ := by
    let g : ℝ → Y := fun t => F (x2 + t • (x1 - x2)) - t • F' x2 (x1 - x2)
    let g' : ℝ → Y := fun t => F' (x2 + t • (x1 - x2)) (x1 - x2) - F' x2 (x1 - x2)
    let c := 6 * κ0 * ρ * ‖A (x1 - x2)‖
    have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht => by
      have hp : HasDerivAt (fun s : ℝ => x2 + s • (x1 - x2)) (x1 - x2) t := by
        simpa using ((hasDerivAt_id t).smul_const (x1 - x2)).const_add x2
      have h1 := (hderiv _ (hseg t ht)).comp_hasDerivAt t hp
      have h2 : HasDerivAt (fun s : ℝ => s • F' x2 (x1 - x2)) (F' x2 (x1 - x2)) t := by
        simpa using (hasDerivAt_id t).smul_const (F' x2 (x1 - x2))
      exact h1.sub h2
    have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g' t‖ ≤ c := fun t ht => by
      have hqt := hQ _ (hseg t ht)
      have hq2 := hQ x2 hx2
      have heq : g' t = (ContinuousLinearMap.id ℝ Y - Q x2) (A (x1 - x2)) -
          (ContinuousLinearMap.id ℝ Y - Q (x2 + t • (x1 - x2))) (A (x1 - x2)) := by
        simp [g', hqt.1, hq2.1, A]
      rw [heq]
      have h1 : ‖(ContinuousLinearMap.id ℝ Y - Q x2) (A (x1 - x2))‖ ≤
          3 * κ0 * ρ * ‖A (x1 - x2)‖ := by
        calc _ ≤ ‖ContinuousLinearMap.id ℝ Y - Q x2‖ * ‖A (x1 - x2)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (κ0 * ‖x2 - xdag‖) * ‖A (x1 - x2)‖ :=
              mul_le_mul_of_nonneg_right hq2.2 (norm_nonneg _)
          _ ≤ (κ0 * (3 * ρ)) * ‖A (x1 - x2)‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hball_dist x2 hx2) hκ0) (norm_nonneg _)
          _ = 3 * κ0 * ρ * ‖A (x1 - x2)‖ := by ring
      have h2 : ‖(ContinuousLinearMap.id ℝ Y - Q (x2 + t • (x1 - x2))) (A (x1 - x2))‖ ≤
          3 * κ0 * ρ * ‖A (x1 - x2)‖ := by
        calc _ ≤ ‖ContinuousLinearMap.id ℝ Y - Q (x2 + t • (x1 - x2))‖ * ‖A (x1 - x2)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (κ0 * ‖x2 + t • (x1 - x2) - xdag‖) * ‖A (x1 - x2)‖ :=
              mul_le_mul_of_nonneg_right hqt.2 (norm_nonneg _)
          _ ≤ (κ0 * (3 * ρ)) * ‖A (x1 - x2)‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hball_dist _ (hseg t ht)) hκ0) (norm_nonneg _)
          _ = 3 * κ0 * ρ * ‖A (x1 - x2)‖ := by ring
      calc ‖(ContinuousLinearMap.id ℝ Y - Q x2) (A (x1 - x2)) -
              (ContinuousLinearMap.id ℝ Y - Q (x2 + t • (x1 - x2))) (A (x1 - x2))‖
          ≤ ‖(ContinuousLinearMap.id ℝ Y - Q x2) (A (x1 - x2))‖ +
              ‖(ContinuousLinearMap.id ℝ Y - Q (x2 + t • (x1 - x2))) (A (x1 - x2))‖ :=
            norm_sub_le _ _
        _ ≤ c := by dsimp [c]; linarith
    have hres := norm_sub_le_of_hasDerivAt_bound g g' (fun t => c * t) (fun _ => c)
      hg (fun t _ => by simpa using (hasDerivAt_id t).const_mul c) hbd
    have hg1 : g 1 - g 0 = F x1 - F x2 - F' x2 (x1 - x2) := by simp [g, map_sub]; abel
    simpa [hg1, c] using hres
  calc ‖F x1 - F x2 - F' x2 (x1 - x2)‖
      ≤ 6 * κ0 * ρ * ‖A (x1 - x2)‖ := hF2_diff
    _ ≤ 6 * κ0 * ρ * (‖F x1 - F x2‖ / (1 - 3 * κ0 * ρ)) :=
        mul_le_mul_of_nonneg_left hA_le (by positivity)
    _ = 6 * κ0 * ρ / (1 - 3 * κ0 * ρ) * ‖F x1 - F x2‖ := by ring

/-! ## Shared one-step Bregman inequality (`Land.11`) -/

private lemma xdag_dist_lt_rho {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {dom : Set X} {R : X → ℝ} {F : X → Y} {F' : X → X →L[ℝ] Y}
    {x0 : X} {ξ0 : StrongDual ℝ X} {xdag : X} {y : Y}
    {σ ρ L η : ℝ}
    (hR : IsStronglyConvexOn dom R σ)
    (h1 : HasAss1 dom R F F' x0 ξ0 xdag y σ ρ L η)
    (hsub0 : IsSubgrad dom R x0 ξ0) :
    ‖xdag - x0‖ < ρ := by
  have hσ := hR.1
  have hρ := h1.1
  have hlow := bregman_ge_sq hR h1.2.2.2.2.1 hsub0
  have hΔ0 := h1.2.2.2.2.2.2.1
  have hsq : ‖xdag - x0‖ ^ 2 < ρ ^ 2 := by nlinarith only [hσ, mul_pos hσ (sq_pos_of_pos hρ), hlow, hΔ0]
  nlinarith only [hsq, hρ, norm_nonneg (xdag - x0)]

private lemma one_step_bregman_raw {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {dom : Set X} {R : X → ℝ} {F : X → Y} {F' : X → X →L[ℝ] Y}
    {x0 : X} {ξ0 : StrongDual ℝ X} {xdag : X} {y yδ : Y}
    {σ ρ L η δ : ℝ} {x : ℕ → X} {ξ : ℕ → StrongDual ℝ X} {γ : ℕ → ℝ}
    (hR : IsStronglyConvexOn dom R σ)
    (h1 : HasAss1 dom R F F' x0 ξ0 xdag y σ ρ L η)
    (hδ : ‖yδ - y‖ ≤ δ)
    (hiter : IsLandweberIter dom R F F' x0 ξ0 yδ x ξ γ)
    {k : ℕ} (hγ0 : 0 ≤ γ k)
    (hxk : x k ∈ Metric.ball x0 (2 * ρ)) :
    bregman R (x (k + 1)) (ξ (k + 1)) xdag - bregman R (x k) (ξ k) xdag ≤
      (1 / (4 * σ)) * (γ k) ^ 2 * ‖dualAdj (F' (x k)) (F (x k) - yδ)‖ ^ 2 -
      (1 - η) * γ k * ‖F (x k) - yδ‖ ^ 2 +
      (1 + η) * γ k * δ * ‖F (x k) - yδ‖ := by
  have hσ := hR.1
  have hxdag_ball : xdag ∈ Metric.ball x0 (2 * ρ) := by
    have hρ0 := h1.1
    have := xdag_dist_lt_rho hR h1 (hiter.1 ▸ hiter.2.1 ▸ hiter.2.2.2 0)
    simp only [Metric.mem_ball, dist_eq_norm]; linarith
  obtain ⟨_, _, hη0, _, _, hFdag, _, _, htcc⟩ := h1
  obtain ⟨_, _, hξ_step, hsub⟩ := hiter
  have h3 := bregman_three_point R xdag (x k) (x (k + 1)) (ξ k) (ξ (k + 1))
  have hdual := bregman_le_dual_sq hR (hsub k) (hsub (k + 1))
  have hdiff : ξ (k + 1) - ξ k = -γ k • dualAdj (F' (x k)) (F (x k) - yδ) := by
    rw [hξ_step k]; ext v; simp
  have hnorm_diff : ‖ξ (k + 1) - ξ k‖ ^ 2 = (γ k) ^ 2 * ‖dualAdj (F' (x k)) (F (x k) - yδ)‖ ^ 2 := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hγ0, mul_pow]
  rw [hnorm_diff] at hdual
  set r := F (x k) - yδ
  have hlin : (ξ (k + 1) - ξ k) (x k - xdag) = -γ k * inner ℝ r (F' (x k) (x k - xdag)) := by
    rw [hdiff, smul_apply, smul_eq_mul, neg_mul, dualAdj_apply]; ring
  have hdecomp : F' (x k) (x k - xdag) = r + (yδ - y) + (F xdag - F (x k) - F' (x k) (xdag - x k)) := by
    have : F' (x k) (xdag - x k) = -F' (x k) (x k - xdag) := by rw [← map_neg]; congr 1; abel
    rw [this, hFdag]; dsimp [r]; abel
  have hinner_lb : (1 - η) * ‖r‖ ^ 2 - (1 + η) * δ * ‖r‖ ≤ inner ℝ r (F' (x k) (x k - xdag)) := by
    rw [hdecomp, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
    have h1' : -‖r‖ * ‖yδ - y‖ ≤ inner ℝ r (yδ - y) := by
      have := neg_abs_le (inner ℝ r (yδ - y))
      have hcs := abs_real_inner_le_norm r (yδ - y)
      linarith
    have h2' : -‖r‖ * ‖F xdag - F (x k) - F' (x k) (xdag - x k)‖ ≤
        inner ℝ r (F xdag - F (x k) - F' (x k) (xdag - x k)) := by
      have := neg_abs_le (inner ℝ r (F xdag - F (x k) - F' (x k) (xdag - x k)))
      have hcs := abs_real_inner_le_norm r (F xdag - F (x k) - F' (x k) (xdag - x k))
      linarith
    have htc := htcc xdag hxdag_ball (x k) hxk
    have hfy : ‖F xdag - F (x k)‖ ≤ ‖r‖ + δ := by
      have : F xdag - F (x k) = -(r + (yδ - y)) := by rw [hFdag]; dsimp [r]; abel
      rw [this, norm_neg]
      exact le_trans (norm_add_le _ _) (by linarith)
    have htc' : ‖F xdag - F (x k) - F' (x k) (xdag - x k)‖ ≤ η * (‖r‖ + δ) :=
      le_trans htc (mul_le_mul_of_nonneg_left hfy hη0)
    have h1'' : -‖r‖ * δ ≤ inner ℝ r (yδ - y) := by
      have := mul_le_mul_of_nonneg_left hδ (norm_nonneg r)
      linarith
    have h2'' : -‖r‖ * (η * (‖r‖ + δ)) ≤
        inner ℝ r (F xdag - F (x k) - F' (x k) (xdag - x k)) := by
      have := mul_le_mul_of_nonneg_left htc' (norm_nonneg r)
      linarith
    linarith
  have hmul_lb := mul_le_mul_of_nonneg_left hinner_lb hγ0
  linarith

/-! ## (3) Lemma 3.4 (`Land:lem1`) -/

lemma lem1 (X Y : Type)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (dom : Set X) (R : X → ℝ) (F : X → Y) (F' : X → X →L[ℝ] Y)
    (x0 : X) (ξ0 : StrongDual ℝ X) (xdag : X) (y yδ : Y)
    (σ ρ L η γlo γc γbar δ : ℝ) (khat : ℕ)
    (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X) (γ : ℕ → ℝ)
    (hR : IsStronglyConvexOn dom R σ)
    (h1 : HasAss1 dom R F F' x0 ξ0 xdag y σ ρ L η)
    (_hδ0 : 0 ≤ δ) (hδ : ‖yδ - y‖ ≤ δ)
    (hγlo : 0 < γlo) (_hγc : 0 < γc) (hγbar : 0 < γbar)
    (hc0 : 0 < (1 - η - γc / (4 * σ)) / 2)
    (hkhat : (1 + η) ^ 2 * γbar / (4 * ((1 - η - γc / (4 * σ)) / 2)) * δ ^ 2 * khat < σ * ρ ^ 2 / 2)
    (hiter : IsLandweberIter dom R F F' x0 ξ0 yδ x ξ γ)
    (hstep : ∀ k < khat, x k ∈ Metric.ball x0 (2 * ρ) → StepBounds F F' yδ x γ γlo γc γbar k) :
    let c0 := (1 - η - γc / (4 * σ)) / 2
    let c1 := (1 + η) ^ 2 * γbar / (4 * c0)
    (∀ k ≤ khat, x k ∈ Metric.ball x0 (2 * ρ)) ∧
    (∀ k < khat,
      bregman R (x (k + 1)) (ξ (k + 1)) xdag - bregman R (x k) (ξ k) xdag ≤
        -c0 * γ k * ‖F (x k) - yδ‖ ^ 2 + c1 * δ ^ 2) := by
  set c0 := (1 - η - γc / (4 * σ)) / 2
  set c1 := (1 + η) ^ 2 * γbar / (4 * c0)
  have hσ := hR.1
  have hρ := h1.1
  have hxdag_rho : ‖xdag - x0‖ < ρ :=
    xdag_dist_lt_rho hR h1 (hiter.1 ▸ hiter.2.1 ▸ hiter.2.2.2 0)
  have hdesc_at : ∀ k < khat, x k ∈ Metric.ball x0 (2 * ρ) →
      bregman R (x (k + 1)) (ξ (k + 1)) xdag - bregman R (x k) (ξ k) xdag ≤
        -c0 * γ k * ‖F (x k) - yδ‖ ^ 2 + c1 * δ ^ 2 := by
    intro k hk hxk
    obtain ⟨hlo, hhi, hbd⟩ := hstep k hk hxk
    have hγk0 : 0 ≤ γ k := le_of_lt (lt_of_lt_of_le hγlo hlo)
    have hraw := one_step_bregman_raw hR h1 hδ hiter hγk0 hxk
    have h1' : (1 / (4 * σ)) * (γ k) ^ 2 * ‖dualAdj (F' (x k)) (F (x k) - yδ)‖ ^ 2 ≤
        (γc / (4 * σ)) * γ k * ‖F (x k) - yδ‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hbd (show 0 ≤ (1 / (4 * σ)) * γ k by positivity)
      calc (1 / (4 * σ)) * (γ k) ^ 2 * ‖dualAdj (F' (x k)) (F (x k) - yδ)‖ ^ 2
          = (1 / (4 * σ)) * γ k * (γ k * ‖dualAdj (F' (x k)) (F (x k) - yδ)‖ ^ 2) := by ring
        _ ≤ (1 / (4 * σ)) * γ k * (γc * ‖F (x k) - yδ‖ ^ 2) := this
        _ = (γc / (4 * σ)) * γ k * ‖F (x k) - yδ‖ ^ 2 := by ring
    have hyoung : (1 + η) * δ * ‖F (x k) - yδ‖ ≤
        c0 * ‖F (x k) - yδ‖ ^ 2 + (1 + η) ^ 2 / (4 * c0) * δ ^ 2 := by
      have hsq : 0 ≤ (2 * c0 * ‖F (x k) - yδ‖ - (1 + η) * δ) ^ 2 := sq_nonneg _
      have h4c0 : 0 < 4 * c0 := by positivity
      have hrw : (1 + η) ^ 2 / (4 * c0) * δ ^ 2 = ((1 + η) ^ 2 * δ ^ 2) / (4 * c0) := by ring
      rw [hrw]
      have hle : (1 + η) * δ * ‖F (x k) - yδ‖ - c0 * ‖F (x k) - yδ‖ ^ 2 ≤
          ((1 + η) ^ 2 * δ ^ 2) / (4 * c0) := by
        rw [le_div_iff₀ h4c0]; nlinarith
      linarith
    have hyoung' : (1 + η) * γ k * δ * ‖F (x k) - yδ‖ ≤
        c0 * γ k * ‖F (x k) - yδ‖ ^ 2 + (1 + η) ^ 2 * γ k / (4 * c0) * δ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hyoung hγk0
      linarith only [this, show γ k * ((1 + η) * δ * ‖F (x k) - yδ‖) = (1 + η) * γ k * δ * ‖F (x k) - yδ‖ by ring,
        show γ k * (c0 * ‖F (x k) - yδ‖ ^ 2 + (1 + η) ^ 2 / (4 * c0) * δ ^ 2) =
          c0 * γ k * ‖F (x k) - yδ‖ ^ 2 + (1 + η) ^ 2 * γ k / (4 * c0) * δ ^ 2 by ring]
    have hbar : (1 + η) ^ 2 * γ k / (4 * c0) * δ ^ 2 ≤ c1 * δ ^ 2 := by
      dsimp [c1]; gcongr
    have h2c0 : (1 - η) * γ k - (γc / (4 * σ)) * γ k - c0 * γ k = c0 * γ k := by dsimp [c0]; ring
    linarith only [hraw, h1', hyoung', hbar,
      show ((1 - η) * γ k - (γc / (4 * σ)) * γ k - c0 * γ k) * ‖F (x k) - yδ‖ ^ 2 =
        c0 * γ k * ‖F (x k) - yδ‖ ^ 2 by rw [h2c0]]
  have hind : ∀ k ≤ khat,
      x k ∈ Metric.ball x0 (2 * ρ) ∧
      bregman R (x k) (ξ k) xdag ≤ bregman R x0 ξ0 xdag + c1 * δ ^ 2 * k := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨by rw [hiter.1]; exact Metric.mem_ball_self (by linarith), ?_⟩
        rw [hiter.1, hiter.2.1]; simp
    | succ l ih =>
        obtain ⟨hl_ball, hl_Δ⟩ := ih (Nat.le_of_succ_le hk)
        have hd := hdesc_at l (Nat.lt_of_succ_le hk) hl_ball
        have hc0_nn : 0 ≤ c0 * γ l * ‖F (x l) - yδ‖ ^ 2 := by
          have hγl : 0 ≤ γ l := le_of_lt (lt_of_lt_of_le hγlo (hstep l (Nat.lt_of_succ_le hk) hl_ball).1)
          positivity
        have hΔ_next : bregman R (x (l + 1)) (ξ (l + 1)) xdag ≤
            bregman R x0 ξ0 xdag + c1 * δ ^ 2 * (l + 1 : ℕ) := by
          push_cast; linarith
        have hΔ_lt : bregman R (x (l + 1)) (ξ (l + 1)) xdag < σ * ρ ^ 2 := by
          have hc1_nn : 0 ≤ c1 * δ ^ 2 := by positivity
          have hl_le : ((l + 1 : ℕ) : ℝ) ≤ (khat : ℝ) := by exact_mod_cast hk
          have := mul_le_mul_of_nonneg_left hl_le hc1_nn
          linarith [h1.2.2.2.2.2.2.1]
        have hdist_dag : ‖x (l + 1) - xdag‖ < ρ := by
          have hlow := bregman_ge_sq hR h1.2.2.2.2.1 (hiter.2.2.2 (l + 1))
          rw [norm_sub_rev] at hlow
          have hsq : ‖x (l + 1) - xdag‖ ^ 2 < ρ ^ 2 := by nlinarith only [hσ, hlow, hΔ_lt]
          nlinarith only [hsq, hρ, norm_nonneg (x (l + 1) - xdag)]
        have hball_next : x (l + 1) ∈ Metric.ball x0 (2 * ρ) := by
          simp only [Metric.mem_ball, dist_eq_norm]
          calc ‖x (l + 1) - x0‖ ≤ ‖x (l + 1) - xdag‖ + ‖xdag - x0‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ < ρ + ρ := add_lt_add hdist_dag hxdag_rho
            _ = 2 * ρ := by ring
        exact ⟨hball_next, hΔ_next⟩
  exact ⟨fun k hk => (hind k hk).1, fun k hk => hdesc_at k hk (hind k (Nat.le_of_lt hk)).1⟩

/-! ## (4) Lemma 3.5 (`Land:lem2`) -/

lemma lem2 (X Y : Type)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (dom : Set X) (R : X → ℝ) (F : X → Y) (F' : X → X →L[ℝ] Y)
    (x0 : X) (ξ0 : StrongDual ℝ X) (xdag : X) (y yδ lamdag : Y)
    (Q : X → Y →L[ℝ] Y) (σ ρ L η κ0 γlo γc γbar δ : ℝ) (khat : ℕ)
    (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X) (γ : ℕ → ℝ)
    (hR : IsStronglyConvexOn dom R σ)
    (h1 : HasAss1 dom R F F' x0 ξ0 xdag y σ ρ L η)
    (h15 : HasAss15 F' x0 xdag ρ κ0 Q)
    (hsc : HasSourceCond dom R F' ξ0 xdag lamdag)
    (hδ0 : 0 ≤ δ) (hδ : ‖yδ - y‖ ≤ δ)
    (hγlo : 0 < γlo) (hγc : 0 < γc) (hγbar : 0 < γbar)
    (hc0 : 0 < (1 - η - γc / (4 * σ)) / 2)
    (hkhat : (1 + η) ^ 2 * γbar / (4 * ((1 - η - γc / (4 * σ)) / 2)) * δ ^ 2 * khat < σ * ρ ^ 2 / 2)
    (hiter : IsLandweberIter dom R F F' x0 ξ0 yδ x ξ γ)
    (hstep : ∀ k < khat, x k ∈ Metric.ball x0 (2 * ρ) → StepBounds F F' yδ x γ γlo γc γbar k) :
    let c2 := (1 + κ0 * ρ) ^ 2
    let c3 := 2 + (1 + η) * κ0 * ρ
    ∃ lam : ℕ → Y, lam 0 = 0 ∧
      (∀ k ≤ khat, ξ k = ξ0 + dualAdj (F' xdag) (lam k)) ∧
      (∀ k < khat,
        ‖lam (k + 1) - lamdag‖ ^ 2 ≤
          (1 + (3 + η) ^ 2 * κ0 ^ 2 / (8 * σ) * γ k * ‖F (x k) - yδ‖ ^ 2) *
            ‖lam k - lamdag‖ ^ 2 +
          c2 * γbar * γ k * ‖F (x k) - yδ‖ ^ 2 +
          c3 * γbar * δ * ‖lam k - lamdag‖ -
          2 * γ k * bregman R (x k) (ξ k) xdag) := by
  have hσ := hR.1
  have hρ := h1.1
  have hη0 := h1.2.2.1
  have hκ0 := h15.1
  obtain ⟨hball, hdesc⟩ := lem1 X Y dom R F F' x0 ξ0 xdag y yδ σ ρ L η γlo γc γbar δ khat x ξ γ
    hR h1 hδ0 hδ hγlo hγc hγbar hc0 hkhat hiter hstep
  have hxdag_ball : xdag ∈ Metric.ball x0 (2 * ρ) := by
    have := xdag_dist_lt_rho hR h1 (hiter.1 ▸ hiter.2.1 ▸ hiter.2.2.2 0)
    simp only [Metric.mem_ball, dist_eq_norm]; linarith
  have hΔ_le : ∀ k ≤ khat, ‖x k - xdag‖ ≤ ρ := by
    intro k hk
    have hsum : bregman R (x k) (ξ k) xdag ≤ bregman R x0 ξ0 xdag +
        (1 + η) ^ 2 * γbar / (4 * ((1 - η - γc / (4 * σ)) / 2)) * δ ^ 2 * k := by
      induction k with
      | zero => rw [hiter.1, hiter.2.1]; simp
      | succ l ih =>
          have hd := hdesc l (Nat.lt_of_succ_le hk)
          have hl_ball := hball l (Nat.le_of_succ_le hk)
          have hγl : 0 ≤ γ l := le_of_lt (lt_of_lt_of_le hγlo (hstep l (Nat.lt_of_succ_le hk) hl_ball).1)
          have hc0_nn : 0 ≤ (1 - η - γc / (4 * σ)) / 2 * γ l * ‖F (x l) - yδ‖ ^ 2 := by positivity
          have ih' := ih (Nat.le_of_succ_le hk)
          push_cast; linarith
    have hk_le : (k : ℝ) ≤ (khat : ℝ) := by exact_mod_cast hk
    have hc1_nn : 0 ≤ (1 + η) ^ 2 * γbar / (4 * ((1 - η - γc / (4 * σ)) / 2)) * δ ^ 2 := by positivity
    have hlt : bregman R (x k) (ξ k) xdag < σ * ρ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hk_le hc1_nn
      linarith [h1.2.2.2.2.2.2.1]
    have hlow := bregman_ge_sq hR h1.2.2.2.2.1 (hiter.2.2.2 k)
    rw [norm_sub_rev] at hlow
    have hsq : ‖x k - xdag‖ ^ 2 ≤ ρ ^ 2 := by nlinarith only [hσ, hlow, hlt]
    nlinarith only [hsq, hρ, norm_nonneg (x k - xdag)]
  let lam : ℕ → Y := fun k => Nat.rec 0
    (fun l prev => prev - γ l • (Q (x l)).adjoint (F (x l) - yδ)) k
  have hlam_zero : lam 0 = 0 := rfl
  have hlam_succ : ∀ l, lam (l + 1) = lam l - γ l • (Q (x l)).adjoint (F (x l) - yδ) :=
    fun _ => rfl
  have hξ_eq : ∀ k ≤ khat, ξ k = ξ0 + dualAdj (F' xdag) (lam k) := by
    intro k hk
    induction k with
    | zero => rw [hiter.2.1, hlam_zero, map_zero, add_zero]
    | succ l ih =>
        rw [hiter.2.2.1 l, ih (Nat.le_of_succ_le hk), hlam_succ l]
        have hql := (h15.2 (x l) (hball l (Nat.le_of_succ_le hk))).1
        rw [hql, dualAdj_comp, ← map_smul, add_sub_assoc, ← map_sub]
  refine ⟨lam, hlam_zero, hξ_eq, fun k hk => ?_⟩
  set r := F (x k) - yδ
  set A := F' xdag
  have hxk_ball := hball k (Nat.le_of_lt hk)
  have hxk_rho := hΔ_le k (Nat.le_of_lt hk)
  have hqk := h15.2 (x k) hxk_ball
  obtain ⟨hlo, hhi, _⟩ := hstep k hk hxk_ball
  have hγk0 : 0 ≤ γ k := le_of_lt (lt_of_lt_of_le hγlo hlo)
  have hQadj_sub : ‖(Q (x k)).adjoint - ContinuousLinearMap.id ℝ Y‖ ≤ κ0 * ‖x k - xdag‖ := by
    have heq : (Q (x k)).adjoint - ContinuousLinearMap.id ℝ Y =
        -(ContinuousLinearMap.id ℝ Y - Q (x k)).adjoint := by
      ext w; simp [map_sub, ContinuousLinearMap.adjoint_id]
    rw [heq, norm_neg, ContinuousLinearMap.adjoint.norm_map]
    exact hqk.2
  have hQadj_norm : ‖(Q (x k)).adjoint‖ ≤ 1 + κ0 * ρ := by
    have htri : ‖(Q (x k)).adjoint‖ ≤
        ‖ContinuousLinearMap.id ℝ Y‖ + ‖(Q (x k)).adjoint - ContinuousLinearMap.id ℝ Y‖ := by
      have := norm_add_le (ContinuousLinearMap.id ℝ Y) ((Q (x k)).adjoint - ContinuousLinearMap.id ℝ Y)
      simpa using this
    have hid : ‖ContinuousLinearMap.id ℝ Y‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have := mul_le_mul_of_nonneg_left hxk_rho hκ0
    linarith
  have htaylor : ‖F (x k) - y - A (x k - xdag)‖ ≤
      κ0 / 2 * ‖x k - xdag‖ * ‖A (x k - xdag)‖ := by
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, xdag + t • (x k - xdag) ∈ Metric.ball x0 (2 * ρ) := by
      intro t ht
      have heq : xdag + t • (x k - xdag) = t • x k + (1 - t) • xdag := by
        simp [sub_smul, smul_sub]; abel
      rw [heq]
      exact convex_ball x0 (2 * ρ) hxk_ball hxdag_ball ht.1 (by linarith [ht.2]) (by ring)
    let g : ℝ → Y := fun t => F (xdag + t • (x k - xdag)) - t • A (x k - xdag)
    let g' : ℝ → Y := fun t => F' (xdag + t • (x k - xdag)) (x k - xdag) - A (x k - xdag)
    let coef := κ0 * ‖x k - xdag‖ * ‖A (x k - xdag)‖
    let φ : ℝ → ℝ := fun t => coef * (t ^ 2 / 2)
    let φ' : ℝ → ℝ := fun t => coef * t
    have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht => by
      have hp : HasDerivAt (fun s : ℝ => xdag + s • (x k - xdag)) (x k - xdag) t := by
        simpa using ((hasDerivAt_id t).smul_const (x k - xdag)).const_add xdag
      have hfd := (h1.2.2.2.2.2.2.2.1 _ (hseg t ht)).1.comp_hasDerivAt t hp
      have hlin : HasDerivAt (fun s : ℝ => s • A (x k - xdag)) (A (x k - xdag)) t := by
        simpa using (hasDerivAt_id t).smul_const (A (x k - xdag))
      exact hfd.sub hlin
    have hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t _ => by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      exact hsq.const_mul coef
    have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g' t‖ ≤ φ' t := fun t ht => by
      have hqt := h15.2 _ (hseg t ht)
      have heq : g' t = -(ContinuousLinearMap.id ℝ Y - Q (xdag + t • (x k - xdag))) (A (x k - xdag)) := by
        simp [g', hqt.1, A]
      have hnd : ‖xdag + t • (x k - xdag) - xdag‖ = t * ‖x k - xdag‖ := by
        simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      rw [heq, norm_neg]
      calc ‖(ContinuousLinearMap.id ℝ Y - Q (xdag + t • (x k - xdag))) (A (x k - xdag))‖
          ≤ ‖ContinuousLinearMap.id ℝ Y - Q (xdag + t • (x k - xdag))‖ * ‖A (x k - xdag)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (κ0 * (t * ‖x k - xdag‖)) * ‖A (x k - xdag)‖ :=
            mul_le_mul_of_nonneg_right (hnd ▸ hqt.2) (norm_nonneg _)
        _ = φ' t := by dsimp [φ', coef]; ring
    have hres := norm_sub_le_of_hasDerivAt_bound g g' φ φ' hg hφ hbd
    have hg1 : g 1 - g 0 = F (x k) - y - A (x k - xdag) := by
      simp [g, h1.2.2.2.2.2.1, map_sub]; abel
    have hφ1 : φ 1 - φ 0 = κ0 / 2 * ‖x k - xdag‖ * ‖A (x k - xdag)‖ := by
      dsimp [φ, coef]; ring
    rwa [hg1, hφ1] at hres
  have hA_bd : ‖A (x k - xdag)‖ ≤ (1 + η) * (‖r‖ + δ) := by
    have htcc := h1.2.2.2.2.2.2.2.2 (x k) hxk_ball xdag hxdag_ball
    have htri : ‖A (x k - xdag)‖ ≤ ‖F (x k) - y - A (x k - xdag)‖ + ‖F (x k) - y‖ := by
      have := norm_sub_le (F (x k) - y) (F (x k) - y - A (x k - xdag))
      have heq : F (x k) - y - (F (x k) - y - A (x k - xdag)) = A (x k - xdag) := by abel
      rw [heq] at this; linarith
    have hfy : ‖F (x k) - y‖ ≤ ‖r‖ + δ := by
      have heq : F (x k) - y = r + (yδ - y) := by dsimp [r]; abel
      rw [heq]; exact le_trans (norm_add_le _ _) (by linarith)
    rw [h1.2.2.2.2.2.1] at htcc
    have := mul_le_mul_of_nonneg_left hfy (show 0 ≤ 1 + η by linarith)
    linarith
  have htaylor2 : ‖F (x k) - y - A (x k - xdag)‖ ≤
      (1 + η) * κ0 / 2 * ‖x k - xdag‖ * (‖r‖ + δ) := by
    calc ‖F (x k) - y - A (x k - xdag)‖
        ≤ κ0 / 2 * ‖x k - xdag‖ * ((1 + η) * (‖r‖ + δ)) :=
          le_trans htaylor (mul_le_mul_of_nonneg_left hA_bd (by positivity))
      _ = (1 + η) * κ0 / 2 * ‖x k - xdag‖ * (‖r‖ + δ) := by ring
  have hexp : ‖lam (k + 1) - lamdag‖ ^ 2 - ‖lam k - lamdag‖ ^ 2 =
      (γ k) ^ 2 * ‖(Q (x k)).adjoint r‖ ^ 2 -
      2 * γ k * inner ℝ (lam k - lamdag) ((Q (x k)).adjoint r) := by
    have heq : lam (k + 1) - lamdag = (lam k - lamdag) - γ k • (Q (x k)).adjoint r := by
      rw [hlam_succ k]; abel
    rw [heq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hγk0, mul_pow,
      real_inner_smul_right]
    ring
  have hterm1 : ‖(Q (x k)).adjoint r‖ ^ 2 ≤ (1 + κ0 * ρ) ^ 2 * ‖r‖ ^ 2 := by
    have hq_r := ContinuousLinearMap.le_opNorm ((Q (x k)).adjoint) r
    have hle : ‖(Q (x k)).adjoint r‖ ≤ (1 + κ0 * ρ) * ‖r‖ :=
      le_trans hq_r (mul_le_mul_of_nonneg_right hQadj_norm (norm_nonneg r))
    calc ‖(Q (x k)).adjoint r‖ ^ 2 ≤ ((1 + κ0 * ρ) * ‖r‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (1 + κ0 * ρ) ^ 2 * ‖r‖ ^ 2 := by ring
  have hsplit : (Q (x k)).adjoint r =
      ((Q (x k)).adjoint - ContinuousLinearMap.id ℝ Y) r + (y - yδ) +
      (F (x k) - y - A (x k - xdag)) + A (x k - xdag) := by
    simp only [sub_apply, ContinuousLinearMap.id_apply]; dsimp [r]; abel
  have hA_inner : bregman R (x k) (ξ k) xdag + σ * ‖x k - xdag‖ ^ 2 ≤
      inner ℝ (lam k - lamdag) (A (x k - xdag)) := by
    have hξk := hξ_eq k (Nat.le_of_lt hk)
    have heq : inner ℝ (lam k - lamdag) (A (x k - xdag)) =
        (ξ k - (ξ0 + dualAdj A lamdag)) (x k - xdag) := by
      rw [hξk, show ξ0 + dualAdj A (lam k) - (ξ0 + dualAdj A lamdag) =
        dualAdj A (lam k - lamdag) by rw [map_sub]; abel, dualAdj_apply]
    have hsum : (ξ k - (ξ0 + dualAdj A lamdag)) (x k - xdag) =
        bregman R (x k) (ξ k) xdag + bregman R xdag (ξ0 + dualAdj A lamdag) (x k) := by
      simp only [bregman, sub_apply, map_sub]; ring
    rw [heq, hsum]
    linarith [bregman_ge_sq hR (hiter.2.2.2 k).1 hsc]
  have hinner_lb :
      -(κ0 * ‖x k - xdag‖ * ‖r‖ * ‖lam k - lamdag‖) -
      δ * ‖lam k - lamdag‖ -
      ((1 + η) * κ0 / 2 * ‖x k - xdag‖ * (‖r‖ + δ)) * ‖lam k - lamdag‖ +
      bregman R (x k) (ξ k) xdag + σ * ‖x k - xdag‖ ^ 2 ≤
      inner ℝ (lam k - lamdag) ((Q (x k)).adjoint r) := by
    rw [hsplit, inner_add_right, inner_add_right, inner_add_right]
    have hb1 : -(κ0 * ‖x k - xdag‖ * ‖r‖ * ‖lam k - lamdag‖) ≤
        inner ℝ (lam k - lamdag) (((Q (x k)).adjoint - ContinuousLinearMap.id ℝ Y) r) := by
      have hcs := neg_abs_le (inner ℝ (lam k - lamdag) (((Q (x k)).adjoint - ContinuousLinearMap.id ℝ Y) r))
      have hca := abs_real_inner_le_norm (lam k - lamdag) (((Q (x k)).adjoint - ContinuousLinearMap.id ℝ Y) r)
      have hnr := le_trans (ContinuousLinearMap.le_opNorm _ r)
        (mul_le_mul_of_nonneg_right hQadj_sub (norm_nonneg r))
      have := mul_le_mul_of_nonneg_left hnr (norm_nonneg (lam k - lamdag))
      linarith
    have hb2 : -δ * ‖lam k - lamdag‖ ≤ inner ℝ (lam k - lamdag) (y - yδ) := by
      have hcs := neg_abs_le (inner ℝ (lam k - lamdag) (y - yδ))
      have hca := abs_real_inner_le_norm (lam k - lamdag) (y - yδ)
      have hny : ‖y - yδ‖ ≤ δ := by rwa [norm_sub_rev]
      have := mul_le_mul_of_nonneg_left hny (norm_nonneg (lam k - lamdag))
      linarith
    have hb3 : -(((1 + η) * κ0 / 2 * ‖x k - xdag‖ * (‖r‖ + δ)) * ‖lam k - lamdag‖) ≤
        inner ℝ (lam k - lamdag) (F (x k) - y - A (x k - xdag)) := by
      have hcs := neg_abs_le (inner ℝ (lam k - lamdag) (F (x k) - y - A (x k - xdag)))
      have hca := abs_real_inner_le_norm (lam k - lamdag) (F (x k) - y - A (x k - xdag))
      have := mul_le_mul_of_nonneg_left htaylor2 (norm_nonneg (lam k - lamdag))
      linarith
    linarith
  have hyoung : (3 + η) * κ0 * ‖x k - xdag‖ * ‖r‖ * ‖lam k - lamdag‖ ≤
      2 * σ * ‖x k - xdag‖ ^ 2 + (3 + η) ^ 2 * κ0 ^ 2 / (8 * σ) * ‖r‖ ^ 2 * ‖lam k - lamdag‖ ^ 2 := by
    have hsq : 0 ≤ (4 * σ * ‖x k - xdag‖ - (3 + η) * κ0 * ‖r‖ * ‖lam k - lamdag‖) ^ 2 := sq_nonneg _
    have h8σ : 0 < 8 * σ := by positivity
    have hle : (3 + η) * κ0 * ‖x k - xdag‖ * ‖r‖ * ‖lam k - lamdag‖ - 2 * σ * ‖x k - xdag‖ ^ 2 ≤
        ((3 + η) ^ 2 * κ0 ^ 2 * ‖r‖ ^ 2 * ‖lam k - lamdag‖ ^ 2) / (8 * σ) := by
      rw [le_div_iff₀ h8σ]
      have hexp : (4 * σ * ‖x k - xdag‖ - (3 + η) * κ0 * ‖r‖ * ‖lam k - lamdag‖) ^ 2 =
          (3 + η) ^ 2 * κ0 ^ 2 * ‖r‖ ^ 2 * ‖lam k - lamdag‖ ^ 2 -
          ((3 + η) * κ0 * ‖x k - xdag‖ * ‖r‖ * ‖lam k - lamdag‖ - 2 * σ * ‖x k - xdag‖ ^ 2) * (8 * σ) := by ring
      linarith only [hsq, hexp]
    have hrw : (3 + η) ^ 2 * κ0 ^ 2 / (8 * σ) * ‖r‖ ^ 2 * ‖lam k - lamdag‖ ^ 2 =
        ((3 + η) ^ 2 * κ0 ^ 2 * ‖r‖ ^ 2 * ‖lam k - lamdag‖ ^ 2) / (8 * σ) := by ring
    linarith only [hle, hrw]
  have h1' : (γ k) ^ 2 * ‖(Q (x k)).adjoint r‖ ^ 2 ≤ (1 + κ0 * ρ) ^ 2 * γbar * γ k * ‖r‖ ^ 2 := by
    have ha := mul_le_mul_of_nonneg_left hterm1 (sq_nonneg (γ k))
    have hb : (γ k) ^ 2 ≤ γbar * γ k := by nlinarith only [hγk0, hhi]
    have hc := mul_le_mul_of_nonneg_right hb (show 0 ≤ (1 + κ0 * ρ) ^ 2 * ‖r‖ ^ 2 by positivity)
    linarith only [ha, hc,
      show (γ k) ^ 2 * ((1 + κ0 * ρ) ^ 2 * ‖r‖ ^ 2) = (γ k) ^ 2 * ((1 + κ0 * ρ) ^ 2 * ‖r‖ ^ 2) by ring,
      show γbar * γ k * ((1 + κ0 * ρ) ^ 2 * ‖r‖ ^ 2) = (1 + κ0 * ρ) ^ 2 * γbar * γ k * ‖r‖ ^ 2 by ring]
  have h2' : -(3 + η) ^ 2 * κ0 ^ 2 / (8 * σ) * γ k * ‖r‖ ^ 2 * ‖lam k - lamdag‖ ^ 2 -
      (2 + (1 + η) * κ0 * ρ) * γbar * δ * ‖lam k - lamdag‖ +
      2 * γ k * bregman R (x k) (ξ k) xdag ≤
      2 * γ k * inner ℝ (lam k - lamdag) ((Q (x k)).adjoint r) := by
    have hstep1 := mul_le_mul_of_nonneg_left hinner_lb (show 0 ≤ 2 * γ k by linarith)
    have hstep2 := mul_le_mul_of_nonneg_left hyoung hγk0
    have hstep3 : (2 + (1 + η) * κ0 * ‖x k - xdag‖) * γ k * δ * ‖lam k - lamdag‖ ≤
        (2 + (1 + η) * κ0 * ρ) * γbar * δ * ‖lam k - lamdag‖ := by
      have hcoef_le : (2 + (1 + η) * κ0 * ‖x k - xdag‖) * γ k ≤
          (2 + (1 + η) * κ0 * ρ) * γbar := by
        have hx1 : 2 + (1 + η) * κ0 * ‖x k - xdag‖ ≤ 2 + (1 + η) * κ0 * ρ := by
          have := mul_le_mul_of_nonneg_left hxk_rho (show 0 ≤ (1 + η) * κ0 by positivity)
          linarith
        exact mul_le_mul hx1 hhi hγk0 (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_le hδ0) (norm_nonneg _)
    have ha1 : 2 * γ k * (-(κ0 * ‖x k - xdag‖ * ‖r‖ * ‖lam k - lamdag‖) -
        δ * ‖lam k - lamdag‖ -
        ((1 + η) * κ0 / 2 * ‖x k - xdag‖ * (‖r‖ + δ)) * ‖lam k - lamdag‖ +
        bregman R (x k) (ξ k) xdag + σ * ‖x k - xdag‖ ^ 2) =
        -γ k * ((3 + η) * κ0 * ‖x k - xdag‖ * ‖r‖ * ‖lam k - lamdag‖) +
        2 * γ k * σ * ‖x k - xdag‖ ^ 2 -
        (2 + (1 + η) * κ0 * ‖x k - xdag‖) * γ k * δ * ‖lam k - lamdag‖ +
        2 * γ k * bregman R (x k) (ξ k) xdag := by ring
    have ha2 : γ k * (2 * σ * ‖x k - xdag‖ ^ 2 +
        (3 + η) ^ 2 * κ0 ^ 2 / (8 * σ) * ‖r‖ ^ 2 * ‖lam k - lamdag‖ ^ 2) =
        2 * γ k * σ * ‖x k - xdag‖ ^ 2 +
        (3 + η) ^ 2 * κ0 ^ 2 / (8 * σ) * γ k * ‖r‖ ^ 2 * ‖lam k - lamdag‖ ^ 2 := by ring
    have hneg : -((3 + η) ^ 2 * κ0 ^ 2 / (8 * σ) * γ k * ‖r‖ ^ 2 * ‖lam k - lamdag‖ ^ 2) =
        -(3 + η) ^ 2 * κ0 ^ 2 / (8 * σ) * γ k * ‖r‖ ^ 2 * ‖lam k - lamdag‖ ^ 2 := by ring
    linarith only [hstep1, hstep2, hstep3, ha1, ha2, hneg]
  have hneg2 : -((3 + η) ^ 2 * κ0 ^ 2 / (8 * σ) * γ k * ‖r‖ ^ 2 * ‖lam k - lamdag‖ ^ 2) =
      -(3 + η) ^ 2 * κ0 ^ 2 / (8 * σ) * γ k * ‖r‖ ^ 2 * ‖lam k - lamdag‖ ^ 2 := by ring
  have hdist : (1 + (3 + η) ^ 2 * κ0 ^ 2 / (8 * σ) * γ k * ‖r‖ ^ 2) * ‖lam k - lamdag‖ ^ 2 =
      ‖lam k - lamdag‖ ^ 2 + (3 + η) ^ 2 * κ0 ^ 2 / (8 * σ) * γ k * ‖r‖ ^ 2 * ‖lam k - lamdag‖ ^ 2 := by ring
  linarith only [hexp, h1', h2', hneg2, hdist]

/-! ## (5) Lemma 3.7 (`Land:lem4`) with exported recursion for `thm1` -/

private lemma lem4_with_rec {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (dom : Set X) (R : X → ℝ) (F : X → Y) (F' : X → X →L[ℝ] Y)
    (x0 : X) (ξ0 : StrongDual ℝ X) (xdag : X) (y lamdag : Y)
    (Q : X → Y →L[ℝ] Y) (σ ρ L η κ0 γlo γc γbar c : ℝ)
    (hR : IsStronglyConvexOn dom R σ)
    (h1 : HasAss1 dom R F F' x0 ξ0 xdag y σ ρ L η)
    (h15 : HasAss15 F' x0 xdag ρ κ0 Q)
    (hsc : HasSourceCond dom R F' ξ0 xdag lamdag)
    (hγlo : 0 < γlo) (hγc : 0 < γc) (hγbar : 0 < γbar) (hc : 0 < c)
    (hc0 : 0 < (1 - η - γc / (4 * σ)) / 2) :
    let c2 := (1 + κ0 * ρ) ^ 2
    let c3 := 2 + (1 + η) * κ0 * ρ
    ∃ C δbar : ℝ, 0 < C ∧ 0 < δbar ∧
      ∀ (δ : ℝ) (yδ : Y) (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X) (γ : ℕ → ℝ),
        0 < δ → δ ≤ δbar → ‖yδ - y‖ ≤ δ →
        let khat := Nat.floor (c / δ)
        IsLandweberIter dom R F F' x0 ξ0 yδ x ξ γ →
        (∀ k < khat, x k ∈ Metric.ball x0 (2 * ρ) → StepBounds F F' yδ x γ γlo γc γbar k) →
        ∃ lam : ℕ → Y, lam 0 = 0 ∧
          (∀ k ≤ khat, ξ k = ξ0 + dualAdj (F' xdag) (lam k)) ∧
          (∀ k ≤ khat, ‖lam k - lamdag‖ ≤ C) ∧
          (∀ k < khat,
            ‖lam (k + 1) - lamdag‖ ^ 2 ≤
              (1 + (3 + η) ^ 2 * κ0 ^ 2 / (8 * σ) * γ k * ‖F (x k) - yδ‖ ^ 2) *
                ‖lam k - lamdag‖ ^ 2 +
              c2 * γbar * γ k * ‖F (x k) - yδ‖ ^ 2 +
              c3 * γbar * δ * ‖lam k - lamdag‖ -
              2 * γ k * bregman R (x k) (ξ k) xdag) := by
  have hσ := hR.1
  have hρ := h1.1
  have hη0 := h1.2.2.1
  have hκ0 := h15.1
  set c0 := (1 - η - γc / (4 * σ)) / 2
  set c1 := (1 + η) ^ 2 * γbar / (4 * c0)
  set c2 := (1 + κ0 * ρ) ^ 2
  set c3 := 2 + (1 + η) * κ0 * ρ
  set M0 := σ * ρ ^ 2 / 2
  have hc1_pos : 0 < c1 := by positivity
  set δbar := σ * ρ ^ 2 / (4 * c1 * c)
  have hδbar_pos : 0 < δbar := by positivity
  set Ssum := (M0 + c1 * c * δbar) / c0
  set Kexp := Real.exp ((3 + η) ^ 2 * κ0 ^ 2 / (8 * σ) * Ssum)
  set C := Real.sqrt (Kexp * (‖lamdag‖ ^ 2 + c2 * γbar * Ssum)) + Kexp * c3 * γbar * c + 1
  refine ⟨C, δbar, by positivity, hδbar_pos, fun δ yδ x ξ γ hδ_pos hδ_le hδ hiter hstep => ?_⟩
  set khat := Nat.floor (c / δ)
  have hkhat_le : (khat : ℝ) ≤ c / δ := Nat.floor_le (by positivity)
  have hc1_lt : c1 * δ ^ 2 * (khat : ℝ) < σ * ρ ^ 2 / 2 := by
    have hmul1 : c1 * δ ^ 2 * (khat : ℝ) ≤ c1 * c * δ := by
      have := mul_le_mul_of_nonneg_left hkhat_le (show 0 ≤ c1 * δ ^ 2 by positivity)
      have heq : c1 * δ ^ 2 * (c / δ) = c1 * c * δ := by field_simp [ne_of_gt hδ_pos]
      linarith
    have hmul2 : c1 * c * δ ≤ c1 * c * δbar := mul_le_mul_of_nonneg_left hδ_le (by positivity)
    have hval : c1 * c * δbar = σ * ρ ^ 2 / 4 := by
      dsimp [δbar]; field_simp [ne_of_gt hc1_pos, ne_of_gt hc]
    linarith only [hmul1, hmul2, hval, mul_pos hσ (sq_pos_of_pos hρ)]
  obtain ⟨hball, hdesc⟩ := lem1 X Y dom R F F' x0 ξ0 xdag y yδ σ ρ L η γlo γc γbar δ khat x ξ γ
    hR h1 (le_of_lt hδ_pos) hδ hγlo hγc hγbar hc0 hc1_lt hiter hstep
  obtain ⟨lam, hlam0, hξ_eq, hlam_rec⟩ :=
    lem2 X Y dom R F F' x0 ξ0 xdag y yδ lamdag Q σ ρ L η κ0 γlo γc γbar δ khat x ξ γ
      hR h1 h15 hsc (le_of_lt hδ_pos) hδ hγlo hγc hγbar hc0 hc1_lt hiter hstep
  have hΔ_nn : ∀ k, 0 ≤ bregman R (x k) (ξ k) xdag := fun k =>
    le_trans (by positivity) (bregman_ge_sq hR h1.2.2.2.2.1 (hiter.2.2.2 k))
  have hsum_res : ∀ k ≤ khat,
      ∑ l ∈ Finset.range k, γ l * ‖F (x l) - yδ‖ ^ 2 ≤ Ssum := by
    intro k hk
    have htel : bregman R (x k) (ξ k) xdag - bregman R x0 ξ0 xdag ≤
        -c0 * (∑ l ∈ Finset.range k, γ l * ‖F (x l) - yδ‖ ^ 2) + c1 * δ ^ 2 * k := by
      induction k with
      | zero => rw [hiter.1, hiter.2.1]; simp
      | succ l ih =>
          rw [Finset.sum_range_succ]
          have hd : bregman R (x (l + 1)) (ξ (l + 1)) xdag - bregman R (x l) (ξ l) xdag ≤
              -c0 * γ l * ‖F (x l) - yδ‖ ^ 2 + c1 * δ ^ 2 := hdesc l (Nat.lt_of_succ_le hk)
          have ih' := ih (Nat.le_of_succ_le hk)
          have hcast : ((l + 1 : ℕ) : ℝ) = (l : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          linarith only [hd, ih',
            mul_add (-c0) (∑ j ∈ Finset.range l, γ j * ‖F (x j) - yδ‖ ^ 2) (γ l * ‖F (x l) - yδ‖ ^ 2),
            mul_add (c1 * δ ^ 2) (l : ℝ) 1,
            show (-c0) * (γ l * ‖F (x l) - yδ‖ ^ 2) = -c0 * γ l * ‖F (x l) - yδ‖ ^ 2 by ring]
    have hk_le : (k : ℝ) ≤ (khat : ℝ) := by exact_mod_cast hk
    have hc1_k : c1 * δ ^ 2 * k ≤ c1 * c * δbar := by
      have h1' := mul_le_mul_of_nonneg_left hk_le (show 0 ≤ c1 * δ ^ 2 by positivity)
      have h2' := mul_le_mul_of_nonneg_left hkhat_le (show 0 ≤ c1 * δ ^ 2 by positivity)
      have heq : c1 * δ ^ 2 * (c / δ) = c1 * c * δ := by field_simp [ne_of_gt hδ_pos]
      have h3' := mul_le_mul_of_nonneg_left hδ_le (show 0 ≤ c1 * c by positivity)
      linarith
    have h0_le : bregman R x0 ξ0 xdag ≤ M0 := h1.2.2.2.2.2.2.1
    dsimp [Ssum]; rw [le_div_iff₀ hc0]; linarith [hΔ_nn k]
  let a : ℕ → ℝ := fun k => ‖lam k - lamdag‖
  let β : ℕ → ℝ := fun k => (3 + η) ^ 2 * κ0 ^ 2 / (8 * σ) * γ k * ‖F (x k) - yδ‖ ^ 2
  let bb : ℕ → ℝ := fun k => c2 * γbar * γ k * ‖F (x k) - yδ‖ ^ 2
  let P : ℕ → ℝ := fun k => ∏ l ∈ Finset.range k, (1 + β l)
  have hβ_nn : ∀ l < khat, 0 ≤ β l := fun l hl => by
    have hγl : 0 ≤ γ l := le_of_lt (lt_of_lt_of_le hγlo (hstep l hl (hball l (Nat.le_of_lt hl))).1)
    dsimp [β]; positivity
  have hbb_nn : ∀ l < khat, 0 ≤ bb l := fun l hl => by
    have hγl : 0 ≤ γ l := le_of_lt (lt_of_lt_of_le hγlo (hstep l hl (hball l (Nat.le_of_lt hl))).1)
    dsimp [bb]; positivity
  have hP_ge1 : ∀ k ≤ khat, 1 ≤ P k := fun k hk =>
    Finset.one_le_prod fun l hl => by linarith [hβ_nn l (lt_of_lt_of_le (mem_range.mp hl) hk)]
  have hP_le : ∀ k ≤ khat, P k ≤ Kexp := fun k hk => by
    have hprod_le : P k ≤ Real.exp (∑ l ∈ Finset.range k, β l) := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod
        (fun l hl => by linarith [hβ_nn l (lt_of_lt_of_le (mem_range.mp hl) hk)])
        (fun l _ => by linarith [Real.add_one_le_exp (β l)])
    have hsum_β : ∑ l ∈ Finset.range k, β l ≤ (3 + η) ^ 2 * κ0 ^ 2 / (8 * σ) * Ssum := by
      have heq : ∑ l ∈ Finset.range k, β l =
          (3 + η) ^ 2 * κ0 ^ 2 / (8 * σ) * ∑ l ∈ Finset.range k, γ l * ‖F (x l) - yδ‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by dsimp [β]; ring
      rw [heq]; exact mul_le_mul_of_nonneg_left (hsum_res k hk) (by positivity)
    exact le_trans hprod_le (Real.exp_le_exp.mpr hsum_β)
  have htel_a : ∀ k ≤ khat,
      a k ^ 2 / P k ≤ a 0 ^ 2 + ∑ l ∈ Finset.range k, bb l + c3 * γbar * δ * ∑ l ∈ Finset.range k, a l := by
    intro k hk
    induction k with
    | zero => simp [P]
    | succ l ih =>
        have hlt : l < khat := Nat.lt_of_succ_le hk
        have hrec := hlam_rec l hlt
        have hγl : 0 ≤ γ l := le_of_lt (lt_of_lt_of_le hγlo (hstep l hlt (hball l (Nat.le_of_lt hlt))).1)
        have hrec' : a (l + 1) ^ 2 ≤ (1 + β l) * a l ^ 2 + bb l + c3 * γbar * δ * a l := by
          have hΔγ : 0 ≤ 2 * γ l * bregman R (x l) (ξ l) xdag := mul_nonneg (by positivity) (hΔ_nn l)
          dsimp [a, β, bb] at hrec ⊢; linarith
        have hP_pos : 0 < P l := lt_of_lt_of_le zero_lt_one (hP_ge1 l (Nat.le_of_lt hlt))
        have h1β_pos : 0 < 1 + β l := by linarith [hβ_nn l hlt]
        have hPs : P (l + 1) = P l * (1 + β l) := Finset.prod_range_succ _ l
        have hdiv : a (l + 1) ^ 2 / P (l + 1) ≤
            a l ^ 2 / P l + (bb l + c3 * γbar * δ * a l) / P (l + 1) := by
          rw [hPs, div_le_iff₀ (mul_pos hP_pos h1β_pos)]
          have heq : (a l ^ 2 / P l + (bb l + c3 * γbar * δ * a l) / (P l * (1 + β l))) *
              (P l * (1 + β l)) = (1 + β l) * a l ^ 2 + bb l + c3 * γbar * δ * a l := by
            field_simp [ne_of_gt hP_pos, ne_of_gt h1β_pos]; ring
          linarith
        have hdrop : (bb l + c3 * γbar * δ * a l) / P (l + 1) ≤ bb l + c3 * γbar * δ * a l :=
          div_le_self (by have := hbb_nn l hlt; dsimp only [a]; positivity) (hP_ge1 (l + 1) hk)
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        linarith only [hdiv, hdrop, ih (Nat.le_of_lt hlt),
          mul_add (c3 * γbar * δ) (∑ j ∈ Finset.range l, a j) (a l)]
  let btilde : ℕ → ℝ := fun k =>
    Real.sqrt (Kexp * (a 0 ^ 2 + ∑ l ∈ Finset.range (min k khat), bb l))
  let atilde : ℕ → ℝ := fun k => if k ≤ khat then a k else 0
  have hbt_mono : Monotone btilde := fun i j hij =>
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (min_le_min_right khat hij))
        (fun l hl _ => hbb_nn l (lt_of_lt_of_le (mem_range.mp hl) (min_le_right _ _)))) _)
      (by positivity))
  have hgron : ∀ k, atilde k ^ 2 ≤
      btilde k ^ 2 + (Kexp * c3 * γbar * δ) * ∑ j ∈ Finset.range k, atilde j := fun k => by
    by_cases hk : k ≤ khat
    · have hP_pos : 0 < P k := lt_of_lt_of_le zero_lt_one (hP_ge1 k hk)
      have h1' := (div_le_iff₀ hP_pos).mp (htel_a k hk)
      have hsum_eq : ∑ j ∈ Finset.range k, atilde j = ∑ j ∈ Finset.range k, a j :=
        Finset.sum_congr rfl fun j hj => if_pos (le_of_lt (lt_of_lt_of_le (mem_range.mp hj) hk))
      have hbt_sq : btilde k ^ 2 = Kexp * (a 0 ^ 2 + ∑ l ∈ Finset.range k, bb l) := by
        dsimp [btilde]; rw [min_eq_left hk, Real.sq_sqrt]
        exact mul_nonneg (by positivity)
          (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun l hl =>
            hbb_nn l (lt_of_lt_of_le (mem_range.mp hl) hk)))
      have hrhs_nn : 0 ≤ a 0 ^ 2 + ∑ l ∈ Finset.range k, bb l +
          c3 * γbar * δ * ∑ j ∈ Finset.range k, a j :=
        add_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun l hl =>
          hbb_nn l (lt_of_lt_of_le (mem_range.mp hl) hk)))
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => norm_nonneg _))
      have h2' := mul_le_mul_of_nonneg_left (hP_le k hk) hrhs_nn
      dsimp [atilde]; rw [if_pos hk, hbt_sq, hsum_eq]; linarith
    · dsimp [atilde]; rw [if_neg hk]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun j _ => by split_ifs <;> positivity))
  have hall := parent_lem36 atilde btilde (Kexp * c3 * γbar * δ)
    (fun k => by dsimp [atilde]; split_ifs <;> positivity)
    (fun _ => Real.sqrt_nonneg _) (by positivity) hbt_mono hgron
  refine ⟨lam, hlam0, hξ_eq, fun k hk => ?_, hlam_rec⟩
  have hbk := hall k; dsimp [atilde] at hbk; rw [if_pos hk] at hbk
  have hsum_bb : ∑ l ∈ Finset.range (min k khat), bb l ≤ c2 * γbar * Ssum := by
    have heq : ∑ l ∈ Finset.range (min k khat), bb l =
        c2 * γbar * ∑ l ∈ Finset.range (min k khat), γ l * ‖F (x l) - yδ‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by dsimp [bb]; ring
    rw [heq]; exact mul_le_mul_of_nonneg_left (hsum_res _ (min_le_right _ _)) (by positivity)
  have hbt_le : btilde k ≤ Real.sqrt (Kexp * (‖lamdag‖ ^ 2 + c2 * γbar * Ssum)) := by
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have ha0 : a 0 = ‖lamdag‖ := by dsimp [a]; rw [hlam0, zero_sub, norm_neg]
    rw [ha0]; linarith
  have hkδ : (k : ℝ) * δ ≤ c := by
    have h1' : (k : ℝ) ≤ (khat : ℝ) := by exact_mod_cast hk
    have h2' := mul_le_mul_of_nonneg_right (le_trans h1' hkhat_le) (le_of_lt hδ_pos)
    rw [div_mul_cancel₀ c (ne_of_gt hδ_pos)] at h2'; exact h2'
  have hlin_le := mul_le_mul_of_nonneg_left hkδ (show 0 ≤ Kexp * c3 * γbar by positivity)
  dsimp [C, a] at hbk ⊢; linarith

lemma lem4 (X Y : Type)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (dom : Set X) (R : X → ℝ) (F : X → Y) (F' : X → X →L[ℝ] Y)
    (x0 : X) (ξ0 : StrongDual ℝ X) (xdag : X) (y lamdag : Y)
    (Q : X → Y →L[ℝ] Y) (σ ρ L η κ0 γlo γc γbar c : ℝ)
    (hR : IsStronglyConvexOn dom R σ)
    (h1 : HasAss1 dom R F F' x0 ξ0 xdag y σ ρ L η)
    (h15 : HasAss15 F' x0 xdag ρ κ0 Q)
    (hsc : HasSourceCond dom R F' ξ0 xdag lamdag)
    (hγlo : 0 < γlo) (hγc : 0 < γc) (hγbar : 0 < γbar) (hc : 0 < c)
    (hc0 : 0 < (1 - η - γc / (4 * σ)) / 2) :
    ∃ C δbar : ℝ, 0 < C ∧ 0 < δbar ∧
      ∀ (δ : ℝ) (yδ : Y) (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X) (γ : ℕ → ℝ),
        0 < δ → δ ≤ δbar → ‖yδ - y‖ ≤ δ →
        let khat := Nat.floor (c / δ)
        IsLandweberIter dom R F F' x0 ξ0 yδ x ξ γ →
        (∀ k < khat, x k ∈ Metric.ball x0 (2 * ρ) → StepBounds F F' yδ x γ γlo γc γbar k) →
        ∃ lam : ℕ → Y, lam 0 = 0 ∧
          (∀ k ≤ khat, ξ k = ξ0 + dualAdj (F' xdag) (lam k)) ∧
          (∀ k ≤ khat, ‖lam k - lamdag‖ ≤ C) := by
  obtain ⟨C, δbar, hC, hδb, h⟩ := lem4_with_rec dom R F F' x0 ξ0 xdag y lamdag Q σ ρ L η κ0
    γlo γc γbar c hR h1 h15 hsc hγlo hγc hγbar hc hc0
  refine ⟨C, δbar, hC, hδb, fun δ yδ x ξ γ hp hle hδ hi hs => ?_⟩
  obtain ⟨lam, h0, heq, hbd, _⟩ := h δ yδ x ξ γ hp hle hδ hi hs
  exact ⟨lam, h0, heq, hbd⟩

/-! ## (6) Theorem 3.8 (`Land:thm1`) -/

lemma thm1 (X Y : Type)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (dom : Set X) (R : X → ℝ) (F : X → Y) (F' : X → X →L[ℝ] Y)
    (x0 : X) (ξ0 : StrongDual ℝ X) (xdag : X) (y lamdag : Y)
    (Q : X → Y →L[ℝ] Y) (σ ρ L η κ0 γlo γc γbar c : ℝ)
    (hR : IsStronglyConvexOn dom R σ)
    (h1 : HasAss1 dom R F F' x0 ξ0 xdag y σ ρ L η)
    (h15 : HasAss15 F' x0 xdag ρ κ0 Q)
    (hsc : HasSourceCond dom R F' ξ0 xdag lamdag)
    (hγlo : 0 < γlo) (hγc : 0 < γc) (hγbar : 0 < γbar) (hc : 0 < c)
    (hc0 : 0 < (1 - η - γc / (4 * σ)) / 2) :
    ∃ C δbar : ℝ, 0 < C ∧ 0 < δbar ∧
      ∀ (δ : ℝ) (yδ : Y) (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X) (γ : ℕ → ℝ),
        0 < δ → δ ≤ δbar → ‖yδ - y‖ ≤ δ →
        let khat := Nat.floor (c / δ)
        IsLandweberIter dom R F F' x0 ξ0 yδ x ξ γ →
        (∀ k < khat, x k ∈ Metric.ball x0 (2 * ρ) → StepBounds F F' yδ x γ γlo γc γbar k) →
        bregman R (x khat) (ξ khat) xdag ≤ C * δ ∧
        ‖x khat - xdag‖ ≤ C * Real.sqrt δ := by
  have hσ := hR.1
  have hρ := h1.1
  have hη0 := h1.2.2.1
  have hκ0 := h15.1
  set c0 := (1 - η - γc / (4 * σ)) / 2
  set c1 := (1 + η) ^ 2 * γbar / (4 * c0)
  set c2 := (1 + κ0 * ρ) ^ 2
  set c3 := 2 + (1 + η) * κ0 * ρ
  obtain ⟨C4, δbar4, hC4_pos, hδbar4_pos, hlem4⟩ :=
    lem4_with_rec dom R F F' x0 ξ0 xdag y lamdag Q σ ρ L η κ0 γlo γc γbar c
      hR h1 h15 hsc hγlo hγc hγbar hc hc0
  set Cres := (3 + η) ^ 2 * κ0 ^ 2 / (8 * σ) * C4 ^ 2 + c2 * γbar
  have hc2_pos : 0 < c2 := by dsimp [c2]; positivity
  have hCres_pos : 0 < Cres := by positivity
  set α := c0 / Cres
  have hα_pos : 0 < α := by positivity
  set c4 := 2 * α * γlo
  have hc4_pos : 0 < c4 := by positivity
  set D := α * c3 * γbar * C4
  set δbar := min δbar4 (σ * ρ ^ 2 / (4 * c1 * c))
  have hc1_pos : 0 < c1 := by positivity
  have hδbar_pos : 0 < δbar := lt_min hδbar4_pos (by positivity)
  set m1c4 := min 1 c4
  have hm_pos : 0 < m1c4 := lt_min zero_lt_one hc4_pos
  set Bconst := σ * ρ ^ 2 / 2 + α * ‖lamdag‖ ^ 2 + (D + c1 * δbar) * c +
      c1 * c4 * c * (c + δbar) / 2
  set CΔ := Bconst / (c * m1c4)
  have hCΔ_pos : 0 < CΔ := by positivity
  set C := max CΔ (Real.sqrt (CΔ / σ))
  refine ⟨C, δbar, lt_of_lt_of_le hCΔ_pos (le_max_left _ _), hδbar_pos,
    fun δ yδ x ξ γ hδ_pos hδ_le hδ hiter hstep => ?_⟩
  set khat := Nat.floor (c / δ)
  have hδ_le4 : δ ≤ δbar4 := le_trans hδ_le (min_le_left _ _)
  have hkhat_le : (khat : ℝ) ≤ c / δ := Nat.floor_le (by positivity)
  have hkhat_gt : c / δ < (khat : ℝ) + 1 := Nat.lt_floor_add_one (c / δ)
  have hc1_lt : c1 * δ ^ 2 * (khat : ℝ) < σ * ρ ^ 2 / 2 := by
    have hmul1 : c1 * δ ^ 2 * (khat : ℝ) ≤ c1 * c * δ := by
      have := mul_le_mul_of_nonneg_left hkhat_le (show 0 ≤ c1 * δ ^ 2 by positivity)
      have heq : c1 * δ ^ 2 * (c / δ) = c1 * c * δ := by field_simp [ne_of_gt hδ_pos]
      linarith
    have hle_d : δ ≤ σ * ρ ^ 2 / (4 * c1 * c) := le_trans hδ_le (min_le_right _ _)
    have hmul2 := mul_le_mul_of_nonneg_left hle_d (show 0 ≤ c1 * c by positivity)
    have hval : c1 * c * (σ * ρ ^ 2 / (4 * c1 * c)) = σ * ρ ^ 2 / 4 := by
      field_simp [ne_of_gt hc1_pos, ne_of_gt hc]
    linarith only [hmul1, hmul2, hval, mul_pos hσ (sq_pos_of_pos hρ)]
  obtain ⟨hball, hdesc⟩ := lem1 X Y dom R F F' x0 ξ0 xdag y yδ σ ρ L η γlo γc γbar δ khat x ξ γ
    hR h1 (le_of_lt hδ_pos) hδ hγlo hγc hγbar hc0 hc1_lt hiter hstep
  obtain ⟨lam, hlam0, _, hlam_bd, hlam_rec⟩ := hlem4 δ yδ x ξ γ hδ_pos hδ_le4 hδ hiter hstep
  let Δ : ℕ → ℝ := fun k => bregman R (x k) (ξ k) xdag
  have hΔ_nn : ∀ k, 0 ≤ Δ k := fun k =>
    le_trans (by positivity) (bregman_ge_sq hR h1.2.2.2.2.1 (hiter.2.2.2 k))
  have hstep_comb : ∀ k < khat,
      (Δ (k + 1) + α * ‖lam (k + 1) - lamdag‖ ^ 2) - (Δ k + α * ‖lam k - lamdag‖ ^ 2) ≤
        (D + c1 * δ) * δ - c4 * Δ k := by
    intro k hk
    have hγlo_k := (hstep k hk (hball k (Nat.le_of_lt hk))).1
    have hγk0 : 0 ≤ γ k := le_of_lt (lt_of_lt_of_le hγlo hγlo_k)
    have hlb := hlam_bd k (Nat.le_of_lt hk)
    have hlr := hlam_rec k hk
    have hsq_bd : ‖lam k - lamdag‖ ^ 2 ≤ C4 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlb 2
    have hlr' : ‖lam (k + 1) - lamdag‖ ^ 2 - ‖lam k - lamdag‖ ^ 2 ≤
        Cres * γ k * ‖F (x k) - yδ‖ ^ 2 + c3 * γbar * C4 * δ - 2 * γ k * Δ k := by
      have hm1 := mul_le_mul_of_nonneg_left hsq_bd
        (show 0 ≤ (3 + η) ^ 2 * κ0 ^ 2 / (8 * σ) * γ k * ‖F (x k) - yδ‖ ^ 2 by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hlb (show 0 ≤ c3 * γbar * δ by positivity)
      dsimp [Cres, Δ] at hlr ⊢; linarith
    have hα_mul := mul_le_mul_of_nonneg_left hlr' (le_of_lt hα_pos)
    have hcancel : α * Cres = c0 := by dsimp [α]; field_simp [ne_of_gt hCres_pos]
    have hγ_lb : c4 * Δ k ≤ 2 * α * γ k * Δ k := by
      have := mul_le_mul_of_nonneg_right hγlo_k (show 0 ≤ 2 * α * Δ k by have := hΔ_nn k; positivity)
      dsimp [c4]; linarith
    have hd : bregman R (x (k + 1)) (ξ (k + 1)) xdag - bregman R (x k) (ξ k) xdag ≤
        -c0 * γ k * ‖F (x k) - yδ‖ ^ 2 + c1 * δ ^ 2 := hdesc k hk
    have hα_c : α * (Cres * γ k * ‖F (x k) - yδ‖ ^ 2) = c0 * γ k * ‖F (x k) - yδ‖ ^ 2 := by
      calc α * (Cres * γ k * ‖F (x k) - yδ‖ ^ 2) = (α * Cres) * γ k * ‖F (x k) - yδ‖ ^ 2 := by ring
        _ = c0 * γ k * ‖F (x k) - yδ‖ ^ 2 := by rw [hcancel]
    have hα_rhs : α * (Cres * γ k * ‖F (x k) - yδ‖ ^ 2 + c3 * γbar * C4 * δ - 2 * γ k * Δ k) =
        c0 * γ k * ‖F (x k) - yδ‖ ^ 2 + D * δ - 2 * α * γ k * Δ k := by
      dsimp [D]; rw [mul_sub, mul_add, hα_c]; ring
    rw [hα_rhs] at hα_mul
    dsimp [Δ] at hd hγ_lb hα_mul ⊢
    linarith only [hd, hα_mul, hγ_lb, show (D + c1 * δ) * δ = D * δ + c1 * δ ^ 2 by ring]
  have htel : Δ khat + α * ‖lam khat - lamdag‖ ^ 2 + c4 * ∑ k ∈ Finset.range khat, Δ k ≤
      Δ 0 + α * ‖lam 0 - lamdag‖ ^ 2 + (D + c1 * δ) * δ * khat := by
    have haux : ∀ n ≤ khat,
        Δ n + α * ‖lam n - lamdag‖ ^ 2 + c4 * ∑ k ∈ Finset.range n, Δ k ≤
          Δ 0 + α * ‖lam 0 - lamdag‖ ^ 2 + (D + c1 * δ) * δ * n := by
      intro n hn
      induction n with
      | zero => simp
      | succ l ih =>
          rw [Finset.sum_range_succ]
          have hs := hstep_comb l (Nat.lt_of_succ_le hn)
          have ih' := ih (Nat.le_of_succ_le hn)
          push_cast; linarith
    exact haux khat le_rfl
  have hΔ_back : ∀ k ≤ khat, Δ khat - c1 * δ ^ 2 * ((khat - k : ℕ) : ℝ) ≤ Δ k := by
    intro k hk
    induction k with
    | zero =>
        have haux : ∀ m ≤ khat, Δ m - Δ 0 ≤ c1 * δ ^ 2 * (m : ℝ) := by
          intro m hm
          induction m with
          | zero => simp
          | succ l ih =>
              have hd : Δ (l + 1) - Δ l ≤ -c0 * γ l * ‖F (x l) - yδ‖ ^ 2 + c1 * δ ^ 2 := hdesc l (Nat.lt_of_succ_le hm)
              have hγl : 0 ≤ γ l := le_of_lt (lt_of_lt_of_le hγlo (hstep l (Nat.lt_of_succ_le hm) (hball l (Nat.le_of_succ_le hm))).1)
              have hdrop : 0 ≤ c0 * γ l * ‖F (x l) - yδ‖ ^ 2 := by positivity
              have ih' := ih (Nat.le_of_succ_le hm)
              have hcast : ((l + 1 : ℕ) : ℝ) = (l : ℝ) + 1 := by push_cast; ring
              rw [hcast]; linarith only [hd, hdrop, ih', mul_add (c1 * δ ^ 2) (l : ℝ) 1]
        have := haux khat le_rfl; simp at this ⊢; linarith
    | succ l ih =>
        have haux : ∀ m, l + 1 ≤ m → m ≤ khat → Δ m - Δ (l + 1) ≤ c1 * δ ^ 2 * ((m - (l + 1) : ℕ) : ℝ) := by
          intro m hlm hmk
          induction m with
          | zero => omega
          | succ j ihj =>
              by_cases heq : j + 1 = l + 1
              · rw [heq]; simp
              · have hlj : l + 1 ≤ j := by omega
                have hd : Δ (j + 1) - Δ j ≤ -c0 * γ j * ‖F (x j) - yδ‖ ^ 2 + c1 * δ ^ 2 := hdesc j (Nat.lt_of_succ_le hmk)
                have hγj : 0 ≤ γ j := le_of_lt (lt_of_lt_of_le hγlo (hstep j (Nat.lt_of_succ_le hmk) (hball j (Nat.le_of_succ_le hmk))).1)
                have hdrop : 0 ≤ c0 * γ j * ‖F (x j) - yδ‖ ^ 2 := by positivity
                have ihj' := ihj hlj (Nat.le_of_succ_le hmk)
                have hsub : ((j + 1 - (l + 1) : ℕ) : ℝ) = ((j - (l + 1) : ℕ) : ℝ) + 1 := by
                  have : j + 1 - (l + 1) = (j - (l + 1)) + 1 := by omega
                  rw [this]; push_cast; ring
                rw [hsub]; linarith only [hd, hdrop, ihj', mul_add (c1 * δ ^ 2) ((j - (l + 1) : ℕ) : ℝ) 1]
        have := haux khat hk le_rfl; linarith
  have hsum_Δ_lb : (khat : ℝ) * Δ khat - c1 * δ ^ 2 * ((khat : ℝ) * ((khat : ℝ) + 1) / 2) ≤
      ∑ k ∈ Finset.range khat, Δ k := by
    calc (khat : ℝ) * Δ khat - c1 * δ ^ 2 * ((khat : ℝ) * ((khat : ℝ) + 1) / 2)
        = ∑ k ∈ Finset.range khat, (Δ khat - c1 * δ ^ 2 * ((khat - k : ℕ) : ℝ)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_range_sub]; simp
      _ ≤ ∑ k ∈ Finset.range khat, Δ k :=
          Finset.sum_le_sum fun k hk => hΔ_back k (le_of_lt (mem_range.mp hk))
  have hkδ : δ * (khat : ℝ) ≤ c := by
    have := mul_le_mul_of_nonneg_left hkhat_le (le_of_lt hδ_pos)
    rwa [mul_div_cancel₀ c (ne_of_gt hδ_pos)] at this
  have hprod_bd : δ ^ 2 * ((khat : ℝ) * ((khat : ℝ) + 1)) ≤ c * (c + δbar) := by
    have heq : δ ^ 2 * ((khat : ℝ) * ((khat : ℝ) + 1)) = (δ * khat) * (δ * khat + δ) := by ring
    rw [heq]
    exact mul_le_mul hkδ (by linarith) (by positivity) (by positivity)
  have hΔ0_le : Δ 0 ≤ σ * ρ ^ 2 / 2 := by dsimp [Δ]; rw [hiter.1, hiter.2.1]; exact h1.2.2.2.2.2.2.1
  have hlam0_eq : ‖lam 0 - lamdag‖ = ‖lamdag‖ := by rw [hlam0, zero_sub, norm_neg]
  have hlin_comb : m1c4 * ((khat : ℝ) + 1) * Δ khat ≤ Bconst := by
    have h1' : m1c4 * ((khat : ℝ) + 1) * Δ khat ≤ Δ khat + c4 * (khat : ℝ) * Δ khat := by
      have hm1 : m1c4 ≤ 1 := min_le_left _ _
      have hm2 : m1c4 ≤ c4 := min_le_right _ _
      have hnn := hΔ_nn khat
      have hkn : (0 : ℝ) ≤ (khat : ℝ) := Nat.cast_nonneg khat
      have hk_mul : m1c4 * (khat : ℝ) ≤ c4 * (khat : ℝ) := mul_le_mul_of_nonneg_right hm2 hkn
      have hcoef : m1c4 * ((khat : ℝ) + 1) ≤ 1 + c4 * (khat : ℝ) := by linarith only [hm1, hk_mul]
      have := mul_le_mul_of_nonneg_right hcoef hnn
      linarith only [this, show (1 + c4 * (khat : ℝ)) * Δ khat = Δ khat + c4 * (khat : ℝ) * Δ khat by ring]
    have h2' : (D + c1 * δ) * δ * khat ≤ (D + c1 * δbar) * c := by
      rw [mul_assoc]
      exact mul_le_mul (by linarith only [mul_le_mul_of_nonneg_left hδ_le (le_of_lt hc1_pos)]) hkδ
        (by positivity) (by positivity)
    have h3' : c1 * c4 * δ ^ 2 * ((khat : ℝ) * ((khat : ℝ) + 1) / 2) ≤
        c1 * c4 * c * (c + δbar) / 2 := by
      have := mul_le_mul_of_nonneg_left hprod_bd (show 0 ≤ c1 * c4 / 2 by positivity)
      linarith
    have h4' : 0 ≤ α * ‖lam khat - lamdag‖ ^ 2 := by positivity
    have h5' := mul_le_mul_of_nonneg_left hsum_Δ_lb (le_of_lt hα_pos)
    have h6' := mul_le_mul_of_nonneg_left hsum_Δ_lb (le_of_lt hc4_pos)
    rw [hlam0_eq] at htel
    dsimp [Bconst]; linarith
  have hΔ_bd : Δ khat ≤ CΔ * δ := by
    have h1' : c * m1c4 / δ ≤ m1c4 * ((khat : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_left (le_of_lt hkhat_gt) (le_of_lt hm_pos)
      have heq : m1c4 * (c / δ) = c * m1c4 / δ := by ring
      linarith
    have h2' : c * m1c4 / δ * Δ khat ≤ Bconst :=
      le_trans (mul_le_mul_of_nonneg_right h1' (hΔ_nn khat)) hlin_comb
    have hcm_pos : 0 < c * m1c4 := mul_pos hc hm_pos
    dsimp [CΔ]
    rw [div_mul_eq_mul_div, le_div_iff₀ hcm_pos]
    have h3' := mul_le_mul_of_nonneg_right h2' (le_of_lt hδ_pos)
    have heq : c * m1c4 / δ * Δ khat * δ = Δ khat * (c * m1c4) := by field_simp [ne_of_gt hδ_pos]
    linarith
  have hΔ_C : Δ khat ≤ C * δ :=
    le_trans hΔ_bd (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hδ_pos))
  have hx_C : ‖x khat - xdag‖ ≤ C * Real.sqrt δ := by
    have hlow := bregman_ge_sq hR h1.2.2.2.2.1 (hiter.2.2.2 khat)
    rw [norm_sub_rev] at hlow
    have hsq : ‖x khat - xdag‖ ^ 2 ≤ (CΔ / σ) * δ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hσ]; linarith
    have hrt : ‖x khat - xdag‖ ≤ Real.sqrt (CΔ / σ) * Real.sqrt δ := by
      rw [← Real.sqrt_mul (by positivity)]
      calc ‖x khat - xdag‖ = Real.sqrt (‖x khat - xdag‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((CΔ / σ) * δ) := Real.sqrt_le_sqrt hsq
    exact le_trans hrt (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  exact ⟨hΔ_C, hx_C⟩

/-! ## (7) Lemma 3.11 (`Land:lem5`) -/

private lemma dp_ind {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {dom : Set X} {R : X → ℝ} {F : X → Y} {F' : X → X →L[ℝ] Y}
    {x0 : X} {ξ0 : StrongDual ℝ X} {xdag : X} {y yδ : Y}
    {σ ρ L η τ δ : ℝ} {x : ℕ → X} {ξ : ℕ → StrongDual ℝ X} {γ : ℕ → ℝ}
    {c5 : ℝ}
    (hR : IsStronglyConvexOn dom R σ)
    (h1 : HasAss1 dom R F F' x0 ξ0 xdag y σ ρ L η)
    (hiter : IsLandweberIter dom R F F' x0 ξ0 yδ x ξ γ)
    (hc5_nn : 0 ≤ c5)
    (hstep_desc : ∀ k, x k ∈ Metric.ball x0 (2 * ρ) → τ * δ < ‖F (x k) - yδ‖ →
      0 ≤ γ k ∧
      bregman R (x (k + 1)) (ξ (k + 1)) xdag - bregman R (x k) (ξ k) xdag ≤
        -c5 * γ k * ‖F (x k) - yδ‖ ^ 2)
    (n : ℕ) (hgt : ∀ k < n, τ * δ < ‖F (x k) - yδ‖) :
    (∀ k ≤ n, x k ∈ Metric.ball x0 (2 * ρ) ∧
      bregman R (x k) (ξ k) xdag ≤ bregman R x0 ξ0 xdag) ∧
    (∀ k < n,
      bregman R (x (k + 1)) (ξ (k + 1)) xdag - bregman R (x k) (ξ k) xdag ≤
        -c5 * γ k * ‖F (x k) - yδ‖ ^ 2) := by
  have hσ := hR.1
  have hρ := h1.1
  have hxdag_rho : ‖xdag - x0‖ < ρ :=
    xdag_dist_lt_rho hR h1 (hiter.1 ▸ hiter.2.1 ▸ hiter.2.2.2 0)
  have hind : ∀ k ≤ n, x k ∈ Metric.ball x0 (2 * ρ) ∧
      bregman R (x k) (ξ k) xdag ≤ bregman R x0 ξ0 xdag := by
    intro k hk
    induction k with
    | zero =>
        rw [hiter.1, hiter.2.1]
        exact ⟨Metric.mem_ball_self (by linarith), le_rfl⟩
    | succ l ih =>
        obtain ⟨hl_ball, hl_Δ⟩ := ih (Nat.le_of_succ_le hk)
        obtain ⟨hγl, hd⟩ := hstep_desc l hl_ball (hgt l (Nat.lt_of_succ_le hk))
        have hdrop : 0 ≤ c5 * γ l * ‖F (x l) - yδ‖ ^ 2 := by positivity
        have hΔ_next : bregman R (x (l + 1)) (ξ (l + 1)) xdag ≤ bregman R x0 ξ0 xdag := by linarith
        have hdist_dag : ‖x (l + 1) - xdag‖ < ρ := by
          have hlow := bregman_ge_sq hR h1.2.2.2.2.1 (hiter.2.2.2 (l + 1))
          rw [norm_sub_rev] at hlow
          have hsq : ‖x (l + 1) - xdag‖ ^ 2 < ρ ^ 2 := by
            nlinarith only [hσ, mul_pos hσ (sq_pos_of_pos hρ), hlow, hΔ_next, h1.2.2.2.2.2.2.1]
          nlinarith only [hsq, hρ, norm_nonneg (x (l + 1) - xdag)]
        have hball_next : x (l + 1) ∈ Metric.ball x0 (2 * ρ) := by
          simp only [Metric.mem_ball, dist_eq_norm]
          calc ‖x (l + 1) - x0‖ ≤ ‖x (l + 1) - xdag‖ + ‖xdag - x0‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ < ρ + ρ := add_lt_add hdist_dag hxdag_rho
            _ = 2 * ρ := by ring
        exact ⟨hball_next, hΔ_next⟩
  exact ⟨hind, fun k hk => (hstep_desc k (hind k (Nat.le_of_lt hk)).1 (hgt k hk)).2⟩

private lemma exists_dp_stop_of_desc {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {dom : Set X} {R : X → ℝ} {F : X → Y} {F' : X → X →L[ℝ] Y}
    {x0 : X} {ξ0 : StrongDual ℝ X} {xdag : X} {y yδ : Y}
    {σ ρ L η τ δ γlo c5 : ℝ} {x : ℕ → X} {ξ : ℕ → StrongDual ℝ X} {γ : ℕ → ℝ}
    (hR : IsStronglyConvexOn dom R σ)
    (h1 : HasAss1 dom R F F' x0 ξ0 xdag y σ ρ L η)
    (hiter : IsLandweberIter dom R F F' x0 ξ0 yδ x ξ γ)
    (hτ : 0 < τ) (hδ : 0 < δ) (hγlo : 0 < γlo) (hc5 : 0 < c5)
    (hstep_desc : ∀ k, x k ∈ Metric.ball x0 (2 * ρ) → τ * δ < ‖F (x k) - yδ‖ →
      γlo ≤ γ k ∧
      bregman R (x (k + 1)) (ξ (k + 1)) xdag - bregman R (x k) (ξ k) xdag ≤
        -c5 * γ k * ‖F (x k) - yδ‖ ^ 2) :
    ∃ kd : ℕ, IsDPStop F yδ τ δ x kd := by
  classical
  have hex : ∃ n : ℕ, ‖F (x n) - yδ‖ ≤ τ * δ := by
    by_contra hall
    push Not at hall
    have hrun : ∀ n : ℕ, c5 * γlo * (τ * δ) ^ 2 * (n : ℝ) ≤ bregman R x0 ξ0 xdag := by
      intro n
      have hdesc := (dp_ind hR h1 hiter (le_of_lt hc5)
        (fun k hk hr => ⟨le_of_lt (lt_of_lt_of_le hγlo (hstep_desc k hk hr).1),
          (hstep_desc k hk hr).2⟩) n (fun k _ => hall k)).2
      have hind_ball := (dp_ind hR h1 hiter (le_of_lt hc5)
        (fun k hk hr => ⟨le_of_lt (lt_of_lt_of_le hγlo (hstep_desc k hk hr).1),
          (hstep_desc k hk hr).2⟩) n (fun k _ => hall k)).1
      have htel : bregman R (x n) (ξ n) xdag - bregman R x0 ξ0 xdag ≤
          -(c5 * γlo * (τ * δ) ^ 2) * (n : ℝ) := by
        induction n with
        | zero => rw [hiter.1, hiter.2.1]; simp
        | succ l ih =>
            have hd := hdesc l (Nat.lt_succ_self l)
            have hγl := (hstep_desc l (hind_ball l (Nat.le_succ l)).1 (hall l)).1
            have hrl := hall l
            have hsq : (τ * δ) ^ 2 ≤ ‖F (x l) - yδ‖ ^ 2 :=
              pow_le_pow_left₀ (by positivity) (le_of_lt hrl) 2
            have hterm : c5 * γlo * (τ * δ) ^ 2 ≤ c5 * γ l * ‖F (x l) - yδ‖ ^ 2 := by
              have hγl_nn : 0 ≤ γ l := le_of_lt (lt_of_lt_of_le hγlo hγl)
              have h1' := mul_le_mul_of_nonneg_left hγl (le_of_lt hc5)
              exact mul_le_mul h1' hsq (by positivity) (by positivity)
            have ih' := ih (fun k hk => hdesc k (Nat.lt_succ_of_lt hk))
              (fun k hk => hind_ball k (Nat.le_succ_of_le hk))
            push_cast; linarith
      have hnn := le_trans (mul_nonneg (le_of_lt hR.1) (sq_nonneg _)) (bregman_ge_sq hR h1.2.2.2.2.1 (hiter.2.2.2 n))
      linarith
    have hpos : 0 < c5 * γlo * (τ * δ) ^ 2 := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (bregman R x0 ξ0 xdag / (c5 * γlo * (τ * δ) ^ 2))
    have := hrun N
    rw [div_lt_iff₀ hpos] at hN
    linarith
  exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => lt_of_not_ge (Nat.find_min hex hk)⟩

lemma lem5 (X Y : Type)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (dom : Set X) (R : X → ℝ) (F : X → Y) (F' : X → X →L[ℝ] Y)
    (x0 : X) (ξ0 : StrongDual ℝ X) (xdag : X) (y yδ : Y)
    (σ ρ L η γlo γc γbar τ δ : ℝ)
    (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X) (γ : ℕ → ℝ)
    (hR : IsStronglyConvexOn dom R σ)
    (h1 : HasAss1 dom R F F' x0 ξ0 xdag y σ ρ L η)
    (hδ_pos : 0 < δ) (hδ : ‖yδ - y‖ ≤ δ)
    (hγlo : 0 < γlo) (_hγc : 0 < γc) (_hγbar : 0 < γbar)
    (hτ : (1 + η) / (1 - η) < τ)
    (hγc_lt : γc < 4 * σ * (1 - η - (1 + η) / τ))
    (hiter : IsLandweberIter dom R F F' x0 ξ0 yδ x ξ γ)
    (hstep : ∀ k, x k ∈ Metric.ball x0 (2 * ρ) → StepBounds F F' yδ x γ γlo γc γbar k) :
    let c5 := 1 - η - (1 + η) / τ - γc / (4 * σ)
    ∃ kd : ℕ, IsDPStop F yδ τ δ x kd ∧
      (∀ k ≤ kd, x k ∈ Metric.ball x0 (2 * ρ)) ∧
      (∀ k < kd,
        bregman R (x (k + 1)) (ξ (k + 1)) xdag - bregman R (x k) (ξ k) xdag ≤
          -c5 * γ k * ‖F (x k) - yδ‖ ^ 2) := by
  have hσ := hR.1
  have hη0 := h1.2.2.1
  have hη1 := h1.2.2.2.1
  have hτ_pos : 0 < τ := lt_of_le_of_lt (div_nonneg (by linarith) (by linarith)) hτ
  set c5 := 1 - η - (1 + η) / τ - γc / (4 * σ)
  have hc5_pos : 0 < c5 := by
    have : γc / (4 * σ) < 1 - η - (1 + η) / τ := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    dsimp [c5]; linarith
  have hstep_desc : ∀ k, x k ∈ Metric.ball x0 (2 * ρ) → τ * δ < ‖F (x k) - yδ‖ →
      γlo ≤ γ k ∧
      bregman R (x (k + 1)) (ξ (k + 1)) xdag - bregman R (x k) (ξ k) xdag ≤
        -c5 * γ k * ‖F (x k) - yδ‖ ^ 2 := by
    intro k hxk hr
    obtain ⟨hlo, _, hbd⟩ := hstep k hxk
    have hγk0 : 0 ≤ γ k := le_of_lt (lt_of_lt_of_le hγlo hlo)
    have hraw := one_step_bregman_raw hR h1 hδ hiter hγk0 hxk
    have h1' : (1 / (4 * σ)) * (γ k) ^ 2 * ‖dualAdj (F' (x k)) (F (x k) - yδ)‖ ^ 2 ≤
        (γc / (4 * σ)) * γ k * ‖F (x k) - yδ‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hbd (show 0 ≤ (1 / (4 * σ)) * γ k by positivity)
      calc (1 / (4 * σ)) * (γ k) ^ 2 * ‖dualAdj (F' (x k)) (F (x k) - yδ)‖ ^ 2
          = (1 / (4 * σ)) * γ k * (γ k * ‖dualAdj (F' (x k)) (F (x k) - yδ)‖ ^ 2) := by ring
        _ ≤ (1 / (4 * σ)) * γ k * (γc * ‖F (x k) - yδ‖ ^ 2) := this
        _ = (γc / (4 * σ)) * γ k * ‖F (x k) - yδ‖ ^ 2 := by ring
    have hδ_lt : δ < ‖F (x k) - yδ‖ / τ := by rw [lt_div_iff₀ hτ_pos]; linarith
    have h2' : (1 + η) * γ k * δ * ‖F (x k) - yδ‖ ≤
        ((1 + η) / τ) * γ k * ‖F (x k) - yδ‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left (le_of_lt hδ_lt)
        (show 0 ≤ (1 + η) * γ k * ‖F (x k) - yδ‖ by positivity)
      calc (1 + η) * γ k * δ * ‖F (x k) - yδ‖
          = (1 + η) * γ k * ‖F (x k) - yδ‖ * δ := by ring
        _ ≤ (1 + η) * γ k * ‖F (x k) - yδ‖ * (‖F (x k) - yδ‖ / τ) := this
        _ = ((1 + η) / τ) * γ k * ‖F (x k) - yδ‖ ^ 2 := by ring
    refine ⟨hlo, ?_⟩
    dsimp [c5]; linarith
  obtain ⟨kd, hstop⟩ := exists_dp_stop_of_desc hR h1 hiter hτ_pos hδ_pos hγlo hc5_pos hstep_desc
  obtain ⟨hball_d, hdesc⟩ := dp_ind hR h1 hiter (le_of_lt hc5_pos)
    (fun k hk hr => ⟨le_of_lt (lt_of_lt_of_le hγlo (hstep_desc k hk hr).1), (hstep_desc k hk hr).2⟩)
    kd hstop.2
  exact ⟨kd, hstop, fun k hk => (hball_d k hk).1, hdesc⟩

/-! ## (8) Theorem 3.12 (`Land:thm2`) -/

private lemma thm2_of_dp_desc {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (dom : Set X) (R : X → ℝ) (F : X → Y) (F' : X → X →L[ℝ] Y)
    (x0 : X) (ξ0 : StrongDual ℝ X) (xdag : X) (y lamdag : Y)
    (Q : X → Y →L[ℝ] Y) (σ ρ L η κ0 γlo γc γbar τ : ℝ)
    (hR : IsStronglyConvexOn dom R σ)
    (h1 : HasAss1 dom R F F' x0 ξ0 xdag y σ ρ L η)
    (h15 : HasAss15 F' x0 xdag ρ κ0 Q)
    (hsc : HasSourceCond dom R F' ξ0 xdag lamdag)
    (hγlo : 0 < γlo) (hγc : 0 < γc) (hγbar : 0 < γbar)
    (hτ : (1 + η) / (1 - η) < τ)
    (hc0 : 0 < (1 - η - γc / (4 * σ)) / 2)
    (Pstep : ℝ → Y → (ℕ → X) → (ℕ → ℝ) → Prop)
    (hP_step : ∀ δ yδ x γ, 0 < δ → ‖yδ - y‖ ≤ δ → Pstep δ yδ x γ →
      ∀ k, x k ∈ Metric.ball x0 (2 * ρ) → StepBounds F F' yδ x γ γlo γc γbar k)
    (hP_mono : ∀ δ yδ x ξ γ kd, 0 < δ → ‖yδ - y‖ ≤ δ →
      IsLandweberIter dom R F F' x0 ξ0 yδ x ξ γ →
      Pstep δ yδ x γ → IsDPStop F yδ τ δ x kd →
      (∀ k ≤ kd, x k ∈ Metric.ball x0 (2 * ρ) ∧
        bregman R (x k) (ξ k) xdag ≤ bregman R x0 ξ0 xdag) ∧
      (∀ k < kd, bregman R (x (k + 1)) (ξ (k + 1)) xdag ≤ bregman R (x k) (ξ k) xdag)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (δ : ℝ) (yδ : Y) (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X) (γ : ℕ → ℝ) (kd : ℕ),
        0 < δ → ‖yδ - y‖ ≤ δ →
        IsLandweberIter dom R F F' x0 ξ0 yδ x ξ γ →
        Pstep δ yδ x γ → IsDPStop F yδ τ δ x kd →
        bregman R (x kd) (ξ kd) xdag ≤ C * δ ∧ ‖x kd - xdag‖ ≤ C * Real.sqrt δ := by
  have hσ := hR.1
  have hρ := h1.1
  have hη0 := h1.2.2.1
  have hη1 := h1.2.2.2.1
  have hτ_pos : 0 < τ := lt_of_le_of_lt (div_nonneg (by linarith) (by linarith)) hτ
  obtain ⟨C1, δbar1, hC1_pos, hδbar1_pos, hthm1⟩ :=
    thm1 X Y dom R F F' x0 ξ0 xdag y lamdag Q σ ρ L η κ0 γlo γc γbar 1
      hR h1 h15 hsc hγlo hγc hγbar zero_lt_one hc0
  obtain ⟨C4, δbar4, hC4_pos, hδbar4_pos, hlem4⟩ :=
    lem4 X Y dom R F F' x0 ξ0 xdag y lamdag Q σ ρ L η κ0 γlo γc γbar 1
      hR h1 h15 hsc hγlo hγc hγbar zero_lt_one hc0
  set δbar := min δbar1 δbar4
  have hδbar_pos : 0 < δbar := lt_min hδbar1_pos hδbar4_pos
  set CΔ := max C1 (max (C4 * (1 + η) * (1 + τ)) ((σ * ρ ^ 2 / 2) / δbar))
  have hCΔ_pos : 0 < CΔ := lt_of_lt_of_le hC1_pos (le_max_left _ _)
  set C := max CΔ (Real.sqrt (CΔ / σ))
  refine ⟨C, lt_of_lt_of_le hCΔ_pos (le_max_left _ _),
    fun δ yδ x ξ γ kd hδ_pos hδ hiter hP hstop => ?_⟩
  obtain ⟨hball_d, hmono_d⟩ := hP_mono δ yδ x ξ γ kd hδ_pos hδ hiter hP hstop
  have hΔ_bd : bregman R (x kd) (ξ kd) xdag ≤ CΔ * δ := by
    by_cases hbig : δbar < δ
    · have h0 : bregman R (x kd) (ξ kd) xdag ≤ σ * ρ ^ 2 / 2 :=
        le_trans (hball_d kd le_rfl).2 h1.2.2.2.2.2.2.1
      have h1' : σ * ρ ^ 2 / 2 ≤ ((σ * ρ ^ 2 / 2) / δbar) * δ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδbar_pos]
        nlinarith only [hbig, mul_pos hσ (sq_pos_of_pos hρ)]
      exact le_trans (le_trans h0 h1')
        (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_lt hδ_pos))
    · push Not at hbig
      set khat := Nat.floor ((1 : ℝ) / δ)
      have hstep := hP_step δ yδ x γ hδ_pos hδ hP
      by_cases hge : khat ≤ kd
      · have hdec : bregman R (x kd) (ξ kd) xdag ≤ bregman R (x khat) (ξ khat) xdag := by
          have haux : ∀ m, khat + m ≤ kd →
              bregman R (x (khat + m)) (ξ (khat + m)) xdag ≤ bregman R (x khat) (ξ khat) xdag := by
            intro m hm
            induction m with
            | zero => simp
            | succ j ih =>
                exact le_trans (hmono_d (khat + j) (by omega)) (ih (by omega))
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
          exact haux m le_rfl
        have hth := (hthm1 δ yδ x ξ γ hδ_pos (le_trans hbig (min_le_left _ _)) hδ hiter
          (fun k _ hk => hstep k hk)).1
        exact le_trans (le_trans hdec hth) (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hδ_pos))
      · have hlt : kd ≤ khat := by omega
        obtain ⟨lam, _, hξ_eq, hlam_bd⟩ := hlem4 δ yδ x ξ γ hδ_pos (le_trans hbig (min_le_right _ _))
          hδ hiter (fun k _ hk => hstep k hk)
        have hxdag_ball : xdag ∈ Metric.ball x0 (2 * ρ) := by
          have := xdag_dist_lt_rho hR h1 (hiter.1 ▸ hiter.2.1 ▸ hiter.2.2.2 0)
          simp only [Metric.mem_ball, dist_eq_norm]; linarith
        have hkd_ball : x kd ∈ Metric.ball x0 (2 * ρ) := (hball_d kd le_rfl).1
        set A := F' xdag
        have hsum : bregman R (x kd) (ξ kd) xdag + bregman R xdag (ξ0 + dualAdj A lamdag) (x kd) =
            inner ℝ (lam kd - lamdag) (A (x kd - xdag)) := by
          have hξk := hξ_eq kd hlt
          have heq : inner ℝ (lam kd - lamdag) (A (x kd - xdag)) =
              (ξ kd - (ξ0 + dualAdj A lamdag)) (x kd - xdag) := by
            rw [hξk, show ξ0 + dualAdj A (lam kd) - (ξ0 + dualAdj A lamdag) =
              dualAdj A (lam kd - lamdag) by rw [map_sub]; abel, dualAdj_apply]
          rw [heq]; simp only [bregman, sub_apply, map_sub]; ring
        have hnn2 : 0 ≤ bregman R xdag (ξ0 + dualAdj A lamdag) (x kd) :=
          le_trans (by positivity) (bregman_ge_sq hR (hiter.2.2.2 kd).1 hsc)
        have hA_bd : ‖A (x kd - xdag)‖ ≤ (1 + η) * (1 + τ) * δ := by
          have htcc := h1.2.2.2.2.2.2.2.2 (x kd) hkd_ball xdag hxdag_ball
          rw [h1.2.2.2.2.2.1] at htcc
          have htri : ‖A (x kd - xdag)‖ ≤ ‖F (x kd) - y - A (x kd - xdag)‖ + ‖F (x kd) - y‖ := by
            have := norm_sub_le (F (x kd) - y) (F (x kd) - y - A (x kd - xdag))
            have heq : F (x kd) - y - (F (x kd) - y - A (x kd - xdag)) = A (x kd - xdag) := by abel
            rw [heq] at this; linarith
          have hfy : ‖F (x kd) - y‖ ≤ (1 + τ) * δ := by
            have heq : F (x kd) - y = (F (x kd) - yδ) + (yδ - y) := by abel
            rw [heq]; exact le_trans (norm_add_le _ _) (by linarith [hstop.1])
          calc ‖A (x kd - xdag)‖ ≤ (1 + η) * ‖F (x kd) - y‖ := by linarith
            _ ≤ (1 + η) * ((1 + τ) * δ) := mul_le_mul_of_nonneg_left hfy (by linarith)
            _ = (1 + η) * (1 + τ) * δ := by ring
        have hinner : inner ℝ (lam kd - lamdag) (A (x kd - xdag)) ≤
            C4 * (1 + η) * (1 + τ) * δ := by
          calc inner ℝ (lam kd - lamdag) (A (x kd - xdag))
              ≤ ‖lam kd - lamdag‖ * ‖A (x kd - xdag)‖ := real_inner_le_norm _ _
            _ ≤ C4 * ((1 + η) * (1 + τ) * δ) :=
                mul_le_mul (hlam_bd kd hlt) hA_bd (norm_nonneg _) (le_of_lt hC4_pos)
            _ = C4 * (1 + η) * (1 + τ) * δ := by ring
        have hle_C : C4 * (1 + η) * (1 + τ) ≤ CΔ := le_trans (le_max_left _ _) (le_max_right _ _)
        nlinarith [mul_le_mul_of_nonneg_right hle_C (le_of_lt hδ_pos)]
  have hΔ_C : bregman R (x kd) (ξ kd) xdag ≤ C * δ :=
    le_trans hΔ_bd (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hδ_pos))
  have hx_C : ‖x kd - xdag‖ ≤ C * Real.sqrt δ := by
    have hlow := bregman_ge_sq hR h1.2.2.2.2.1 (hiter.2.2.2 kd)
    rw [norm_sub_rev] at hlow
    have hsq : ‖x kd - xdag‖ ^ 2 ≤ (CΔ / σ) * δ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hσ]; linarith
    have hrt : ‖x kd - xdag‖ ≤ Real.sqrt (CΔ / σ) * Real.sqrt δ := by
      rw [← Real.sqrt_mul (by positivity)]
      calc ‖x kd - xdag‖ = Real.sqrt (‖x kd - xdag‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((CΔ / σ) * δ) := Real.sqrt_le_sqrt hsq
    exact le_trans hrt (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  exact ⟨hΔ_C, hx_C⟩

lemma thm2 (X Y : Type)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (dom : Set X) (R : X → ℝ) (F : X → Y) (F' : X → X →L[ℝ] Y)
    (x0 : X) (ξ0 : StrongDual ℝ X) (xdag : X) (y lamdag : Y)
    (Q : X → Y →L[ℝ] Y) (σ ρ L η κ0 γlo γc γbar τ : ℝ)
    (hR : IsStronglyConvexOn dom R σ)
    (h1 : HasAss1 dom R F F' x0 ξ0 xdag y σ ρ L η)
    (h15 : HasAss15 F' x0 xdag ρ κ0 Q)
    (hsc : HasSourceCond dom R F' ξ0 xdag lamdag)
    (hγlo : 0 < γlo) (hγc : 0 < γc) (hγbar : 0 < γbar)
    (hτ : (1 + η) / (1 - η) < τ)
    (hγc_lt : γc < 4 * σ * (1 - η - (1 + η) / τ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (δ : ℝ) (yδ : Y) (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X) (γ : ℕ → ℝ) (kd : ℕ),
        0 < δ → ‖yδ - y‖ ≤ δ →
        IsLandweberIter dom R F F' x0 ξ0 yδ x ξ γ →
        (∀ k, x k ∈ Metric.ball x0 (2 * ρ) → StepBounds F F' yδ x γ γlo γc γbar k) →
        IsDPStop F yδ τ δ x kd →
        bregman R (x kd) (ξ kd) xdag ≤ C * δ ∧ ‖x kd - xdag‖ ≤ C * Real.sqrt δ := by
  have hσ := hR.1
  have hη0 := h1.2.2.1
  have hη1 := h1.2.2.2.1
  have hτ_pos : 0 < τ := lt_of_le_of_lt (div_nonneg (by linarith) (by linarith)) hτ
  have hc5_pos : 0 < 1 - η - (1 + η) / τ - γc / (4 * σ) := by
    have : γc / (4 * σ) < 1 - η - (1 + η) / τ := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  have hc0_pos : 0 < (1 - η - γc / (4 * σ)) / 2 := by
    have : 0 < (1 + η) / τ := by positivity
    linarith
  exact thm2_of_dp_desc dom R F F' x0 ξ0 xdag y lamdag Q σ ρ L η κ0 γlo γc γbar τ
    hR h1 h15 hsc hγlo hγc hγbar hτ hc0_pos
    (fun _ yδ x γ => ∀ k, x k ∈ Metric.ball x0 (2 * ρ) → StepBounds F F' yδ x γ γlo γc γbar k)
    (fun _ _ _ _ _ _ hP => hP)
    (fun δ yδ x ξ γ kd hδ_pos hδ hiter hP hstop => by
      have hdesc_at : ∀ k, x k ∈ Metric.ball x0 (2 * ρ) → τ * δ < ‖F (x k) - yδ‖ →
          0 ≤ γ k ∧
          bregman R (x (k + 1)) (ξ (k + 1)) xdag - bregman R (x k) (ξ k) xdag ≤
            -(1 - η - (1 + η) / τ - γc / (4 * σ)) * γ k * ‖F (x k) - yδ‖ ^ 2 := by
        intro k hxk hr
        obtain ⟨hlo, _, hbd⟩ := hP k hxk
        have hγk0 : 0 ≤ γ k := le_of_lt (lt_of_lt_of_le hγlo hlo)
        have hraw := one_step_bregman_raw hR h1 hδ hiter hγk0 hxk
        have h1' : (1 / (4 * σ)) * (γ k) ^ 2 * ‖dualAdj (F' (x k)) (F (x k) - yδ)‖ ^ 2 ≤
            (γc / (4 * σ)) * γ k * ‖F (x k) - yδ‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_left hbd (show 0 ≤ (1 / (4 * σ)) * γ k by positivity)
          calc (1 / (4 * σ)) * (γ k) ^ 2 * ‖dualAdj (F' (x k)) (F (x k) - yδ)‖ ^ 2
              = (1 / (4 * σ)) * γ k * (γ k * ‖dualAdj (F' (x k)) (F (x k) - yδ)‖ ^ 2) := by ring
            _ ≤ (1 / (4 * σ)) * γ k * (γc * ‖F (x k) - yδ‖ ^ 2) := this
            _ = (γc / (4 * σ)) * γ k * ‖F (x k) - yδ‖ ^ 2 := by ring
        have hδ_lt : δ < ‖F (x k) - yδ‖ / τ := by rw [lt_div_iff₀ hτ_pos]; linarith
        have h2' : (1 + η) * γ k * δ * ‖F (x k) - yδ‖ ≤
            ((1 + η) / τ) * γ k * ‖F (x k) - yδ‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_left (le_of_lt hδ_lt)
            (show 0 ≤ (1 + η) * γ k * ‖F (x k) - yδ‖ by positivity)
          calc (1 + η) * γ k * δ * ‖F (x k) - yδ‖
              = (1 + η) * γ k * ‖F (x k) - yδ‖ * δ := by ring
            _ ≤ (1 + η) * γ k * ‖F (x k) - yδ‖ * (‖F (x k) - yδ‖ / τ) := this
            _ = ((1 + η) / τ) * γ k * ‖F (x k) - yδ‖ ^ 2 := by ring
        exact ⟨hγk0, by linarith⟩
      obtain ⟨hb, hd⟩ := dp_ind hR h1 hiter (le_of_lt hc5_pos) hdesc_at kd hstop.2
      refine ⟨hb, fun k hk => ?_⟩
      have hγk := (hdesc_at k (hb k (Nat.le_of_lt hk)).1 (hstop.2 k hk)).1
      have hdrop : 0 ≤ (1 - η - (1 + η) / τ - γc / (4 * σ)) * γ k * ‖F (x k) - yδ‖ ^ 2 := by positivity
      linarith [hd k hk])

/-! ## (9) Corollary 3.13 (`Land:cor1`) -/

lemma cor1 (X Y : Type)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (dom : Set X) (R : X → ℝ) (F : X → Y) (F' : X → X →L[ℝ] Y)
    (x0 : X) (ξ0 : StrongDual ℝ X) (xdag : X) (y lamdag : Y)
    (Q : X → Y →L[ℝ] Y) (σ ρ L η κ0 γc γbar τ : ℝ)
    (hR : IsStronglyConvexOn dom R σ)
    (h1 : HasAss1 dom R F F' x0 ξ0 xdag y σ ρ L η)
    (h15 : HasAss15 F' x0 xdag ρ κ0 Q)
    (hsc : HasSourceCond dom R F' ξ0 xdag lamdag)
    (hL : 0 < L) (hγc : 0 < γc) (hγbar : 0 < γbar)
    (hτ : (1 + η) / (1 - η) < τ)
    (hγc_lt : γc < 4 * σ * (1 - η - (1 + η) / τ)) :
    (∃ C : ℝ, 0 < C ∧
      ∀ (δ : ℝ) (yδ : Y) (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X) (kd : ℕ),
        0 < δ → ‖yδ - y‖ ≤ δ →
        IsLandweberIter dom R F F' x0 ξ0 yδ x ξ (fun _ => γc / L ^ 2) →
        IsDPStop F yδ τ δ x kd →
        bregman R (x kd) (ξ kd) xdag ≤ C * δ ∧ ‖x kd - xdag‖ ≤ C * Real.sqrt δ) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ (δ : ℝ) (yδ : Y) (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X) (kd : ℕ),
        0 < δ → ‖yδ - y‖ ≤ δ →
        IsLandweberIter dom R F F' x0 ξ0 yδ x ξ
          (fun k => minErrStep F F' yδ γc γbar (x k)) →
        IsDPStop F yδ τ δ x kd →
        bregman R (x kd) (ξ kd) xdag ≤ C * δ ∧ ‖x kd - xdag‖ ≤ C * Real.sqrt δ) := by
  constructor
  · obtain ⟨C, hC, h⟩ := thm2 X Y dom R F F' x0 ξ0 xdag y lamdag Q σ ρ L η κ0
      (γc / L ^ 2) γc (γc / L ^ 2) τ hR h1 h15 hsc (by positivity) hγc (by positivity) hτ hγc_lt
    refine ⟨C, hC, fun δ yδ x ξ kd hp hδ hi hs => h δ yδ x ξ _ kd hp hδ hi ?_ hs⟩
    intro k hxk
    refine ⟨le_rfl, le_rfl, ?_⟩
    have hnd := norm_dualAdj_le (F' (x k)) (F (x k) - yδ)
    have hFl := (h1.2.2.2.2.2.2.2.1 (x k) hxk).2
    have hg_le : ‖dualAdj (F' (x k)) (F (x k) - yδ)‖ ≤ L * ‖F (x k) - yδ‖ :=
      le_trans hnd (mul_le_mul_of_nonneg_right hFl (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hg_le 2
    have hL2 : 0 < L ^ 2 := by positivity
    calc γc / L ^ 2 * ‖dualAdj (F' (x k)) (F (x k) - yδ)‖ ^ 2
        ≤ γc / L ^ 2 * (L * ‖F (x k) - yδ‖) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = γc * ‖F (x k) - yδ‖ ^ 2 := by field_simp [ne_of_gt hL2]
  · obtain ⟨C, hC, h⟩ := thm2 X Y dom R F F' x0 ξ0 xdag y lamdag Q σ ρ L η κ0
      (min (γc / L ^ 2) γbar) γc γbar τ hR h1 h15 hsc
      (lt_min (by positivity) hγbar) hγc hγbar hτ hγc_lt
    refine ⟨C, hC, fun δ yδ x ξ kd hp hδ hi hs => h δ yδ x ξ _ kd hp hδ hi ?_ hs⟩
    intro k hxk
    dsimp only [StepBounds, minErrStep]
    by_cases hz : dualAdj (F' (x k)) (F (x k) - yδ) = 0
    · rw [if_pos hz]
      exact ⟨min_le_right _ _, le_rfl, by rw [hz, norm_zero]; simp; positivity⟩
    · rw [if_neg hz]
      have hg_pos : 0 < ‖dualAdj (F' (x k)) (F (x k) - yδ)‖ ^ 2 := by positivity
      have hnd := norm_dualAdj_le (F' (x k)) (F (x k) - yδ)
      have hFl := (h1.2.2.2.2.2.2.2.1 (x k) hxk).2
      have hsq : ‖dualAdj (F' (x k)) (F (x k) - yδ)‖ ^ 2 ≤ L ^ 2 * ‖F (x k) - yδ‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _)
          (le_trans hnd (mul_le_mul_of_nonneg_right hFl (norm_nonneg _))) 2
        linarith [show (L * ‖F (x k) - yδ‖) ^ 2 = L ^ 2 * ‖F (x k) - yδ‖ ^ 2 by ring]
      have hlo : γc / L ^ 2 ≤ γc * ‖F (x k) - yδ‖ ^ 2 / ‖dualAdj (F' (x k)) (F (x k) - yδ)‖ ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) hg_pos]
        have := mul_le_mul_of_nonneg_left hsq (le_of_lt hγc)
        linarith
      refine ⟨min_le_min_right γbar hlo, min_le_right _ _, ?_⟩
      calc min (γc * ‖F (x k) - yδ‖ ^ 2 / ‖dualAdj (F' (x k)) (F (x k) - yδ)‖ ^ 2) γbar *
            ‖dualAdj (F' (x k)) (F (x k) - yδ)‖ ^ 2
          ≤ (γc * ‖F (x k) - yδ‖ ^ 2 / ‖dualAdj (F' (x k)) (F (x k) - yδ)‖ ^ 2) *
            ‖dualAdj (F' (x k)) (F (x k) - yδ)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hg_pos)
        _ = γc * ‖F (x k) - yδ‖ ^ 2 := div_mul_cancel₀ _ (ne_of_gt hg_pos)

/-! ## (10) Theorem 3.14 (`Land:thm3`) -/

lemma thm3 (X Y : Type)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (dom : Set X) (R : X → ℝ) (F : X → Y) (F' : X → X →L[ℝ] Y)
    (x0 : X) (ξ0 : StrongDual ℝ X) (xdag : X) (y lamdag : Y)
    (Q : X → Y →L[ℝ] Y) (σ ρ L η κ0 γ0 γbar τ : ℝ)
    (hR : IsStronglyConvexOn dom R σ)
    (h1 : HasAss1 dom R F F' x0 ξ0 xdag y σ ρ L η)
    (h15 : HasAss15 F' x0 xdag ρ κ0 Q)
    (hsc : HasSourceCond dom R F' ξ0 xdag lamdag)
    (hL : 0 < L) (hγ0 : 0 < γ0) (hγ0_lt : γ0 < 4 * σ) (hγbar : 0 < γbar)
    (hτ : (1 + η) / (1 - η) < τ) :
    (∀ (δ : ℝ) (yδ : Y) (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X),
      0 < δ → ‖yδ - y‖ ≤ δ →
      IsLandweberIter dom R F F' x0 ξ0 yδ x ξ
        (fun k => adaptiveStep F F' yδ γ0 γbar η τ L δ (x k)) →
      ∃ kd : ℕ, IsDPStop F yδ τ δ x kd) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ (δ : ℝ) (yδ : Y) (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X) (kd : ℕ),
        0 < δ → ‖yδ - y‖ ≤ δ →
        IsLandweberIter dom R F F' x0 ξ0 yδ x ξ
          (fun k => adaptiveStep F F' yδ γ0 γbar η τ L δ (x k)) →
        IsDPStop F yδ τ δ x kd →
        bregman R (x kd) (ξ kd) xdag ≤ C * δ ∧ ‖x kd - xdag‖ ≤ C * Real.sqrt δ) := by
  have hσ := hR.1
  have hη0 := h1.2.2.1
  have hη1 := h1.2.2.2.1
  have hgap : 0 < 1 - η - (1 + η) / τ := by
    have : (1 + η) / τ < 1 - η := by
      rw [div_lt_iff₀ (lt_of_le_of_lt (div_nonneg (by linarith) (by linarith)) hτ)]
      rw [div_lt_iff₀ (by linarith)] at hτ; linarith
    linarith
  have hτ_pos : 0 < τ := lt_of_le_of_lt (div_nonneg (by linarith) (by linarith)) hτ
  set γc := γ0 * (1 - η)
  have hγc_pos : 0 < γc := mul_pos hγ0 (by linarith)
  set γlo := min (γ0 * (1 - η - (1 + η) / τ) / L ^ 2) γbar
  have hγlo_pos : 0 < γlo := lt_min (by positivity) hγbar
  set c5 := (1 - γ0 / (4 * σ)) * (1 - η - (1 + η) / τ)
  have hc5_pos : 0 < c5 := by
    have : γ0 / (4 * σ) < 1 := by rw [div_lt_one (by positivity)]; exact hγ0_lt
    exact mul_pos (by linarith) hgap
  have hc0_pos : 0 < (1 - η - γc / (4 * σ)) / 2 := by
    have heq : 1 - η - γc / (4 * σ) = (1 - η) * (1 - γ0 / (4 * σ)) := by dsimp [γc]; ring
    have : γ0 / (4 * σ) < 1 := by rw [div_lt_one (by positivity)]; exact hγ0_lt
    rw [heq]; positivity
  have had_step : ∀ δ yδ x k, 0 < δ → x k ∈ Metric.ball x0 (2 * ρ) →
      StepBounds F F' yδ x (fun j => adaptiveStep F F' yδ γ0 γbar η τ L δ (x j)) γlo γc γbar k := by
    intro δ yδ x k hδ_pos hxk
    dsimp only [StepBounds, adaptiveStep]
    set r := F (x k) - yδ
    set g := dualAdj (F' (x k)) r
    have hFl := (h1.2.2.2.2.2.2.2.1 (x k) hxk).2
    have hgsq : ‖g‖ ^ 2 ≤ L ^ 2 * ‖r‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _)
        (le_trans (norm_dualAdj_le (F' (x k)) r) (mul_le_mul_of_nonneg_right hFl (norm_nonneg _))) 2
      linarith [show (L * ‖r‖) ^ 2 = L ^ 2 * ‖r‖ ^ 2 by ring]
    by_cases hr : τ * δ < ‖r‖
    · rw [if_pos hr]
      have hnum_lb : (1 - η - (1 + η) / τ) * ‖r‖ ≤ (1 - η) * ‖r‖ - (1 + η) * δ := by
        have hδ_lt : δ < ‖r‖ / τ := by rw [lt_div_iff₀ hτ_pos]; linarith
        have := mul_le_mul_of_nonneg_left (le_of_lt hδ_lt) (show 0 ≤ 1 + η by linarith)
        linarith only [this, show (1 + η) * (‖r‖ / τ) = ((1 + η) / τ) * ‖r‖ by ring]
      by_cases hz : g = 0
      · rw [if_pos hz]
        exact ⟨min_le_right _ _, le_rfl, by rw [hz, norm_zero]; simp; positivity⟩
      · rw [if_neg hz]
        have hg_pos : 0 < ‖g‖ ^ 2 := by positivity
        have hlo : γ0 * (1 - η - (1 + η) / τ) / L ^ 2 ≤
            γ0 * ((1 - η) * ‖r‖ - (1 + η) * δ) * ‖r‖ / ‖g‖ ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) hg_pos]
          have ha : γ0 * (1 - η - (1 + η) / τ) * ‖g‖ ^ 2 ≤
              γ0 * (1 - η - (1 + η) / τ) * (L ^ 2 * ‖r‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hgsq (by positivity)
          have hb : (1 - η - (1 + η) / τ) * ‖r‖ ^ 2 ≤
              ((1 - η) * ‖r‖ - (1 + η) * δ) * ‖r‖ := by
            have := mul_le_mul_of_nonneg_right hnum_lb (norm_nonneg r)
            linarith
          have hc := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ γ0 * L ^ 2)
          linarith
        refine ⟨min_le_min_right γbar hlo, min_le_right _ _, ?_⟩
        calc min (γ0 * ((1 - η) * ‖r‖ - (1 + η) * δ) * ‖r‖ / ‖g‖ ^ 2) γbar * ‖g‖ ^ 2
            ≤ (γ0 * ((1 - η) * ‖r‖ - (1 + η) * δ) * ‖r‖ / ‖g‖ ^ 2) * ‖g‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hg_pos)
          _ = γ0 * ((1 - η) * ‖r‖ - (1 + η) * δ) * ‖r‖ := div_mul_cancel₀ _ (ne_of_gt hg_pos)
          _ ≤ γ0 * ((1 - η) * ‖r‖) * ‖r‖ := by
              have hnn : 0 ≤ (1 + η) * δ := by positivity
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hγ0)) (norm_nonneg r)
          _ = γc * ‖r‖ ^ 2 := by dsimp [γc]; ring
    · rw [if_neg hr]
      have hlo : γ0 * (1 - η - (1 + η) / τ) / L ^ 2 ≤ γ0 * (1 - η) / L ^ 2 := by
        have hnn : 0 ≤ (1 + η) / τ := by positivity
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hγ0)) (sq_nonneg L)
      refine ⟨min_le_min_right γbar hlo, min_le_right _ _, ?_⟩
      calc min (γ0 * (1 - η) / L ^ 2) γbar * ‖g‖ ^ 2
          ≤ (γ0 * (1 - η) / L ^ 2) * (L ^ 2 * ‖r‖ ^ 2) :=
            mul_le_mul (min_le_left _ _) hgsq (sq_nonneg _) (by positivity)
        _ = γc * ‖r‖ ^ 2 := by dsimp [γc]; field_simp [ne_of_gt (show 0 < L ^ 2 by positivity)]
  have had_desc : ∀ δ yδ x ξ k, 0 < δ → ‖yδ - y‖ ≤ δ →
      IsLandweberIter dom R F F' x0 ξ0 yδ x ξ
        (fun j => adaptiveStep F F' yδ γ0 γbar η τ L δ (x j)) →
      x k ∈ Metric.ball x0 (2 * ρ) → τ * δ < ‖F (x k) - yδ‖ →
      γlo ≤ adaptiveStep F F' yδ γ0 γbar η τ L δ (x k) ∧
      bregman R (x (k + 1)) (ξ (k + 1)) xdag - bregman R (x k) (ξ k) xdag ≤
        -c5 * adaptiveStep F F' yδ γ0 γbar η τ L δ (x k) * ‖F (x k) - yδ‖ ^ 2 := by
    intro δ yδ x ξ k hδ_pos hδ hiter hxk hr
    set γk := adaptiveStep F F' yδ γ0 γbar η τ L δ (x k)
    have hlo := (had_step δ yδ x k hδ_pos hxk).1
    have hγk0 : 0 ≤ γk := le_of_lt (lt_of_lt_of_le hγlo_pos hlo)
    set r := F (x k) - yδ
    set g := dualAdj (F' (x k)) r
    have hnum_lb : (1 - η - (1 + η) / τ) * ‖r‖ ≤ (1 - η) * ‖r‖ - (1 + η) * δ := by
      have hδ_lt : δ < ‖r‖ / τ := by rw [lt_div_iff₀ hτ_pos]; linarith
      have := mul_le_mul_of_nonneg_left (le_of_lt hδ_lt) (show 0 ≤ 1 + η by linarith)
      linarith only [this, show (1 + η) * (‖r‖ / τ) = ((1 + η) / τ) * ‖r‖ by ring]
    have hnum_nn : 0 ≤ (1 - η) * ‖r‖ - (1 + η) * δ :=
      le_trans (by positivity) hnum_lb
    have hg_tight : γk * ‖g‖ ^ 2 ≤ γ0 * ((1 - η) * ‖r‖ - (1 + η) * δ) * ‖r‖ := by
      dsimp only [γk, adaptiveStep]
      rw [if_pos hr]
      by_cases hz : g = 0
      · rw [if_pos hz]; rw [hz, norm_zero]; simp; positivity
      · rw [if_neg hz]
        have hg_pos : 0 < ‖g‖ ^ 2 := by positivity
        calc min (γ0 * ((1 - η) * ‖r‖ - (1 + η) * δ) * ‖r‖ / ‖g‖ ^ 2) γbar * ‖g‖ ^ 2
            ≤ (γ0 * ((1 - η) * ‖r‖ - (1 + η) * δ) * ‖r‖ / ‖g‖ ^ 2) * ‖g‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hg_pos)
          _ = γ0 * ((1 - η) * ‖r‖ - (1 + η) * δ) * ‖r‖ := div_mul_cancel₀ _ (ne_of_gt hg_pos)
    have hraw := one_step_bregman_raw hR h1 hδ hiter hγk0 hxk
    have h1' : (1 / (4 * σ)) * γk ^ 2 * ‖g‖ ^ 2 ≤
        (γ0 / (4 * σ)) * ((1 - η) * ‖r‖ - (1 + η) * δ) * γk * ‖r‖ := by
      have := mul_le_mul_of_nonneg_left hg_tight (show 0 ≤ (1 / (4 * σ)) * γk by positivity)
      calc (1 / (4 * σ)) * γk ^ 2 * ‖g‖ ^ 2
          = (1 / (4 * σ)) * γk * (γk * ‖g‖ ^ 2) := by ring
        _ ≤ (1 / (4 * σ)) * γk * (γ0 * ((1 - η) * ‖r‖ - (1 + η) * δ) * ‖r‖) := this
        _ = (γ0 / (4 * σ)) * ((1 - η) * ‖r‖ - (1 + η) * δ) * γk * ‖r‖ := by ring
    have h2' : (1 - γ0 / (4 * σ)) * (1 - η - (1 + η) / τ) * γk * ‖r‖ ^ 2 ≤
        (1 - γ0 / (4 * σ)) * ((1 - η) * ‖r‖ - (1 + η) * δ) * γk * ‖r‖ := by
      have hcoef : 0 ≤ (1 - γ0 / (4 * σ)) * γk * ‖r‖ := by
        have : γ0 / (4 * σ) < 1 := by rw [div_lt_one (by positivity)]; exact hγ0_lt
        positivity
      have := mul_le_mul_of_nonneg_left hnum_lb hcoef
      linarith
    refine ⟨hlo, ?_⟩
    dsimp [c5]; linarith
  constructor
  · intro δ yδ x ξ hδ_pos hδ hiter
    exact exists_dp_stop_of_desc hR h1 hiter hτ_pos hδ_pos hγlo_pos hc5_pos
      (fun k hxk hr => had_desc δ yδ x ξ k hδ_pos hδ hiter hxk hr)
  · obtain ⟨C, hC, h⟩ := thm2_of_dp_desc dom R F F' x0 ξ0 xdag y lamdag Q σ ρ L η κ0
      γlo γc γbar τ hR h1 h15 hsc hγlo_pos hγc_pos hγbar hτ hc0_pos
      (fun δ yδ x γ => γ = fun k => adaptiveStep F F' yδ γ0 γbar η τ L δ (x k))
      (fun δ yδ x γ hδ_pos _ hP k hxk => by subst hP; exact had_step δ yδ x k hδ_pos hxk)
      (fun δ yδ x ξ γ kd hδ_pos hδ hiter hP hstop => by
        subst hP
        obtain ⟨hb, hd⟩ := dp_ind hR h1 hiter (le_of_lt hc5_pos)
          (fun k hxk hr => by
            obtain ⟨hlo, hdesc⟩ := had_desc δ yδ x ξ k hδ_pos hδ hiter hxk hr
            exact ⟨le_of_lt (lt_of_lt_of_le hγlo_pos hlo), hdesc⟩)
          kd hstop.2
        refine ⟨hb, fun k hk => ?_⟩
        have hγk := le_of_lt (lt_of_lt_of_le hγlo_pos
          (had_desc δ yδ x ξ k hδ_pos hδ hiter (hb k (Nat.le_of_lt hk)).1 (hstop.2 k hk)).1)
        have hdrop : 0 ≤ c5 * adaptiveStep F F' yδ γ0 γbar η τ L δ (x k) * ‖F (x k) - yδ‖ ^ 2 := by
          positivity
        linarith [hd k hk])
    exact ⟨C, hC, fun δ yδ x ξ kd hp hδ hi hs => h δ yδ x ξ _ kd hp hδ hi rfl hs⟩

end OMA.P_arxiv_2411_09113_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_09113_c2.main :=
  ⟨OMA.P_arxiv_2411_09113_c2.parent_lem36,
   fun _ _ _ _ R _ =>
     ⟨OMA.P_arxiv_2411_09113_c2.bregman_three_point R,
      fun hR => ⟨fun _ hxbar _ _ hsub => OMA.P_arxiv_2411_09113_c2.bregman_ge_sq hR hxbar hsub,
                 fun _ _ _ _ h1 h2 => OMA.P_arxiv_2411_09113_c2.bregman_le_dual_sq hR h1 h2⟩⟩,
   OMA.P_arxiv_2411_09113_c2.ass15_implies_tcc,
   OMA.P_arxiv_2411_09113_c2.lem1,
   OMA.P_arxiv_2411_09113_c2.lem2,
   OMA.P_arxiv_2411_09113_c2.lem4,
   OMA.P_arxiv_2411_09113_c2.thm1,
   OMA.P_arxiv_2411_09113_c2.lem5,
   OMA.P_arxiv_2411_09113_c2.thm2,
   OMA.P_arxiv_2411_09113_c2.cor1,
   OMA.P_arxiv_2411_09113_c2.thm3⟩
