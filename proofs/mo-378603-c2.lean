import OMAStatements.S_mo_378603_c2

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open OMA.S_mo_378603_c2

namespace HamiltonianExample

/-!
在 (0,1) 内取一个稠密开集，其补集 C 有正测度。取非负光滑函数 f，
恰在该开集上非零。设 A' = f，取 H₁ = y - f(x)，H₂ = -y - A(y)。
两个 Hamiltonian 的 y 偏导数都处处非零，解的公式对所有实时间成立。

在 0 < x < 1 上，复合为先将 y 减去 f(x)，再将 x 减去 f(新 y)。
在 C × C 的每个点附近，有任意小的非零纯水平位移和纯竖直位移。
严格可微性迫使不变量的微分沿两个方向都为零。
-/

noncomputable section

private lemma profile :
    ∃ (U : Set ℝ) (f : ℝ → ℝ), Dense U ∧ volume (Ioo 0 1 \ U) ≠ 0 ∧
      ContDiff ℝ ∞ f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≠ 0 ↔ x ∈ Ioo 0 1 ∩ U) := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense ℝ
  obtain ⟨U, hsU, ho, hU⟩ := s.exists_isOpen_lt_of_lt 1
    (show volume s < 1 by rw [hs.measure_zero]; exact zero_lt_one)
  obtain ⟨f, hsupp, hf, hr⟩ :=
    (isOpen_Ioo (a := (0 : ℝ)) (b := 1) |>.inter ho).exists_contDiff_support_eq (n := ⊤)
  refine ⟨U, f, hd.mono hsU, ?_, hf, fun x => (hr ⟨x, rfl⟩).1, ?_⟩
  · intro h
    have hm := measure_sdiff_add_inter (μ := volume) (Ioo (0 : ℝ) 1) ho.measurableSet
    rw [h, zero_add, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at hm
    exact hU.not_ge (hm.ge.trans (measure_mono inter_subset_right))
  · intro x
    rw [← Function.mem_support, hsupp]

private lemma primitive {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ A : ℝ → ℝ, ContDiff ℝ ∞ A ∧ ∀ y, HasDerivAt A (f y) y := by
  let A := fun y => ∫ x in (0 : ℝ)..y, f x
  have hA (y : ℝ) : HasDerivAt A (f y) y :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 y)
      (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt
  refine ⟨A, contDiff_infty_iff_deriv.mpr ⟨fun y => (hA y).differentiableAt, ?_⟩, hA⟩
  rwa [show deriv A = f from funext fun y => (hA y).deriv]

private def T (f : ℝ → ℝ) (p : Plane) : Plane :=
  (p.1 + 1, p.2 + f (p.1 + 1) - f p.1)

private def S (f : ℝ → ℝ) (p : Plane) : Plane :=
  (p.1 + (-1 - f p.2), p.2)

private lemma first {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    IsTimeOne (fun p => p.2 - f p.1) (T f) ∧
    ∀ x y : ℝ, deriv (fun v => v - f x) y ≠ 0 := by
  have hy (x y : ℝ) : deriv (fun v => v - f x) y = 1 :=
    ((hasDerivAt_id' y).sub_const _).deriv
  refine ⟨?_, fun x y => (hy x y).trans_ne one_ne_zero⟩
  rintro ⟨x, y⟩
  refine ⟨fun t => x + t, fun t => y + f (x + t) - f x, by simp, rfl, ?_⟩
  intro t _
  dsimp only
  have hx := (hasDerivAt_id' t).const_add x
  have hft := (hf.differentiable (by simp) (x + t)).hasDerivAt
  constructor
  · rw [hy]
    exact hx.hasDerivWithinAt
  · rw [(hft.const_sub _).deriv, neg_neg]
    have ht := ((hft.comp t hx).const_add y).sub_const (f x)
    rw [mul_one] at ht
    exact ht.hasDerivWithinAt

private lemma second {f A : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hA : ∀ y, HasDerivAt A (f y) y) :
    IsTimeOne (fun p => -p.2 - A p.2) (S f) ∧
    ∀ y : ℝ, deriv (fun v => -v - A v) y ≠ 0 := by
  have hy (y : ℝ) : deriv (fun v => -v - A v) y = -1 - f y :=
    ((hasDerivAt_id' y).neg.sub (hA y)).deriv
  refine ⟨?_, fun y => by rw [hy]; linarith [hf y]⟩
  rintro ⟨x, y⟩
  refine ⟨fun t => x + t * (-1 - f y), fun _ => y, by simp, by simp [S], ?_⟩
  intro t _
  dsimp only
  constructor
  · rw [hy]
    have ht := ((hasDerivAt_id' t).mul_const (-1 - f y)).const_add x
    rw [one_mul] at ht
    exact ht.hasDerivWithinAt
  · rw [deriv_const, neg_zero]
    exact (hasDerivAt_const t y).hasDerivWithinAt

/-- 两个趋于同一点的等值点若沿固定方向分离，则该方向属于微分的核。 -/
private lemma secant {I : Plane → ℝ} (hI : ContDiff ℝ 1 I) {p d : Plane}
    (hd : ‖d‖ = 1) {U : Set ℝ} (hU : Dense U) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (u v : ℝ → Plane) (hu : Tendsto u (𝓝 a) (𝓝 p)) (hv : Tendsto v (𝓝 a) (𝓝 p))
    (he : ∀ t ∈ Ioo 0 1 ∩ U, I (u t) = I (v t) ∧
      ∃ r : ℝ, r ≠ 0 ∧ u t - v t = r • d) :
    fderiv ℝ I p d = 0 := by
  by_contra h
  have hpos := norm_pos_iff.mpr h
  have hbound := (hI.hasStrictFDerivAt (x := p) one_ne_zero).isLittleO.bound (half_pos hpos)
  have hb := (hu.prodMk_nhds hv).eventually hbound
  obtain ⟨t, ht, ht', hle⟩ := hU.inter_nhds_nonempty
    (inter_mem (isOpen_Ioo.mem_nhds ha) hb)
  obtain ⟨heq, r, hr, hdif⟩ := he t ⟨ht', ht⟩
  change ‖I (u t) - I (v t) - fderiv ℝ I p (u t - v t)‖ ≤
    ‖fderiv ℝ I p d‖ / 2 * ‖u t - v t‖ at hle
  rw [heq, sub_self, zero_sub, norm_neg, hdif, map_smul, norm_smul, norm_smul, hd,
    mul_one] at hle
  nlinarith [mul_pos (norm_pos_iff.mpr hr) hpos]

private lemma critical {f : ℝ → ℝ} (hf : Continuous f) {U : Set ℝ} (hd : Dense U)
    (hs : ∀ x, f x ≠ 0 ↔ x ∈ Ioo 0 1 ∩ U) {I : Plane → ℝ}
    (hI : ContDiff ℝ 1 I) (hi : ∀ p, I (S f (T f p)) = I p)
    {x y : ℝ} (hx : x ∈ Ioo 0 1 \ U) (hy : y ∈ Ioo 0 1 \ U) :
    fderiv ℝ I (x, y) = 0 := by
  have fx : f x = 0 := by_contra fun h => hx.2 ((hs x).mp h).2
  have fy : f y = 0 := by_contra fun h => hy.2 ((hs y).mp h).2
  have local_inv (s t : ℝ) (h : s ∈ Ioo (0 : ℝ) 1) :
      I (s - f (t - f s), t - f s) = I (s, t) := by
    have hz : f (s + 1) = 0 := by
      by_contra hn
      exact (not_lt.mpr (le_add_of_nonneg_left h.1.le)) ((hs _).mp hn).1.2
    simpa only [T, S, hz, add_zero, ← add_assoc, add_neg_cancel_right, sub_eq_add_neg]
      using hi (s, t)
  have ex : fderiv ℝ I (x, y) (1, 0) = 0 := by
    apply secant hI (by simp [Prod.norm_def]) hd hy.1
      (fun t => (x, t)) (fun t => (x - f t, t))
    · exact tendsto_const_nhds.prodMk_nhds tendsto_id
    · simpa only [fy, sub_zero, id_eq] using
        ((tendsto_const_nhds (x := x)).sub (hf.tendsto y)).prodMk_nhds (tendsto_id (x := 𝓝 y))
    · intro t ht
      refine ⟨?_, f t, (hs t).mpr ht, ?_⟩
      · simpa only [fx, sub_zero] using (local_inv x t hx.1).symm
      · ext <;> simp
  have ey : fderiv ℝ I (x, y) (0, 1) = 0 := by
    apply secant hI (by simp [Prod.norm_def]) hd hx.1
      (fun t => (t, y + f t)) (fun t => (t, y))
    · simpa only [fx, add_zero, id_eq] using
        (tendsto_id (x := 𝓝 x)).prodMk_nhds ((tendsto_const_nhds (x := y)).add (hf.tendsto x))
    · exact tendsto_id.prodMk_nhds tendsto_const_nhds
    · intro t ht
      refine ⟨?_, f t, (hs t).mpr ht, ?_⟩
      · simpa only [add_sub_cancel_right, fy, sub_zero] using (local_inv t (y + f t) ht.1).symm
      · ext <;> simp
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  have decomp : ((u, v) : Plane) = u • ((1, 0) : Plane) + v • ((0, 1) : Plane) := by
    ext <;> simp
  rw [decomp, map_add, map_smul, map_smul, ex, ey]
  simp

end
end HamiltonianExample

open HamiltonianExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378603_c2.main) := by
  intro hall
  obtain ⟨U, f, hd, hvol, hf, hpos, hs⟩ := profile
  obtain ⟨A, hA, hder⟩ := primitive hf
  obtain ⟨I, hI, hi, hreg⟩ := hall (fun p => p.2 - f p.1) (fun p => -p.2 - A p.2)
    (T f) (S f) (contDiff_snd.sub (hf.comp contDiff_fst))
    (contDiff_snd.neg.sub (hA.comp contDiff_snd)) (first hf).1 (second hpos hder).1
  let C := Ioo (0 : ℝ) 1 \ U
  have hzero : volume (C ×ˢ C) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hreg)
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact fun hn => hn (critical hf.continuous hd hs (hI.of_le (by simp)) hi hx hy)
  rw [Measure.volume_eq_prod, Measure.prod_prod] at hzero
  exact mul_ne_zero hvol hvol hzero
