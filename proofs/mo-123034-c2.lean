import OMAStatements.S_mo_123034_c2

open OMA.S_mo_123034_c2

namespace GraphMDS

variable {V : Type} [Fintype V] [MetricSpace V]

omit [MetricSpace V] in
private lemma entry_le (f : V → V → ℝ) (hf : ∀ i j, 0 ≤ f i j) (i j : V) :
    f i j ≤ ∑ u, ∑ v, f u v := by
  classical
  exact (Finset.single_le_sum (f := f i) (fun k _ => hf i k)
    (Finset.mem_univ j)).trans (Finset.single_le_sum
      (f := fun u => ∑ v, f u v) (fun u _ => Finset.sum_nonneg fun v _ => hf u v)
      (Finset.mem_univ i))

-- Translate any competitor of sufficiently low stress into a compact product of balls.
private lemma minimum (V : Type) [Fintype V] [MetricSpace V] :
    ∃ p : V → Point3, ∀ q : V → Point3, stress p ≤ stress q := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h =>
    exact ⟨0, fun q => le_of_eq (congrArg stress (Subsingleton.elim _ q))⟩
  | inr h =>
    obtain ⟨a⟩ := h
    let B := stress (0 : V → Point3)
    let K := {p : V → Point3 | ∀ i, p i ∈ Metric.closedBall 0 (Real.sqrt B + dist i a)}
    have hc : IsCompact K := isCompact_pi_infinite
      (s := fun i : V => Metric.closedBall (0 : Point3) (Real.sqrt B + dist i a))
      (fun _ => isCompact_closedBall _ _)
    have hz : (0 : V → Point3) ∈ K := by
      intro i
      rw [Metric.mem_closedBall, Pi.zero_apply, dist_self]
      positivity
    have hs : Continuous (stress (V := V)) := by
      unfold stress
      fun_prop
    obtain ⟨p, _, hp⟩ := hc.exists_isMinOn ⟨_, hz⟩ hs.continuousOn
    refine ⟨p, fun q => ?_⟩
    rcases le_total B (stress q) with hq | hq
    · exact (hp hz).trans hq
    have hmem : (fun i => q i - q a) ∈ K := by
      intro i
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
      have hb : (dist (q i) (q a) - dist i a) ^ 2 ≤ B :=
        (entry_le (fun u v => (dist (q u) (q v) - dist u v) ^ 2)
          (fun _ _ => sq_nonneg _) i a).trans hq
      have hl := Real.sqrt_le_sqrt hb
      rw [Real.sqrt_sq_eq_abs] at hl
      linarith [le_abs_self (dist (q i) (q a) - dist i a)]
    have ht : stress p ≤ stress (fun i => q i - q a) := hp hmem
    simpa only [stress, dist_sub_right] using ht

private lemma step (x y e : Point3) (d : ℝ) (hd : 0 ≤ d) :
    (dist (x + e) y - d)^2 + (dist (x - e) y - d)^2 ≤
      2 * (dist x y - d)^2 + 2 * ‖e‖^2 := by
  simp only [dist_eq_norm]
  rw [show x + e - y = x - y + e by abel, show x - e - y = x - y - e by abel]
  have h := norm_add_le (x - y + e) (x - y - e)
  rw [show x - y + e + (x - y - e) = (2 : ℝ) • (x - y) by rw [two_smul]; abel,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith [mul_le_mul_of_nonneg_left h hd, parallelogram_law_with_norm ℝ (x-y) e]

-- At a collision the gain for the coincident pair is linear in the step size.
-- The summed cost of the two opposite moves elsewhere is at most quadratic.
private lemma separates (p : V → Point3) (hp : ∀ q : V → Point3, stress p ≤ stress q) :
    Function.Injective p := by
  classical
  intro a b hab
  by_contra hne
  have hd := dist_pos.mpr hne
  let n : ℝ := Fintype.card V
  let t := dist a b / (n^2 + 1)
  have ht : 0 < t := by unfold t; positivity
  have heq : t * (n^2 + 1) = dist a b := div_mul_cancel₀ _ (by positivity)
  let e : Point3 := EuclideanSpace.single 0 t
  have he : ‖e‖ = t := by
    simp [e, abs_of_pos ht]
  let r := fun i => if i = a then p i + e else p i
  let s := fun i => if i = a then p i - e else p i
  let F := fun (q : V → Point3) i j => (dist (q i) (q j) - dist i j)^2
  let G := fun i j => 2 * F p i j + 2 * t^2 - (F r i j + F s i j)
  have hg : ∀ i j, 0 ≤ G i j := by
    intro i j
    apply sub_nonneg.mpr
    by_cases hi : i = a
    · subst i
      by_cases hj : j = a
      · subst j
        simp [F, sq_nonneg]
      · simpa [F, r, s, hj, he] using step (p a) (p j) e (dist a j) dist_nonneg
    · by_cases hj : j = a
      · subst j
        simp only [F, r, s, if_neg hi, if_true, dist_comm (p i)]
        simpa only [he] using step (p a) (p i) e (dist i a) dist_nonneg
      · simp only [F, r, s, if_neg hi, if_neg hj]
        linarith [sq_nonneg t]
  have gain : G a b = 4 * dist a b * t := by
    simp [G, F, r, s, Ne.symm hne, hab, dist_eq_norm, he]
    ring
  have total : (∑ i, ∑ j, G i j) =
      2 * stress p + n^2 * (2 * t^2) - (stress r + stress s) := by
    simp only [G, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold stress n F
    ring
  have h := entry_le G hg a b
  rw [gain, total] at h
  linarith [hp r, hp s, congrArg (fun z : ℝ => z * t) heq, mul_pos hd ht, sq_nonneg t]

end GraphMDS

theorem OMA.solution : type_of% @OMA.S_mo_123034_c2.main := by
  intro C _ V _ _
  choose p hp using fun c => GraphMDS.minimum (V c)
  exact ⟨p, fun c => ⟨GraphMDS.separates _ (hp c), hp c⟩⟩
