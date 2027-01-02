import OMAStatements.S_mo_162370_c2

open Filter Topology

namespace OMA.S_mo_162370_c2

variable {n k : ℕ}

/- A dense list of directed edges determines a continuous function when
the heads obey the distance test on bounded sets of tails. Giving the
index set the induced topology allows repeated tails. -/
private theorem interpolate {ι : Type} (p q : ι → Space n) (hp : DenseRange p)
    (h : ∀ R : ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u v, dist (p u) 0 ≤ R → dist (p v) 0 ≤ R →
        dist (p u) (p v) < δ → dist (q u) (q v) < ε) :
    ∃ f : Space n → Space n, Continuous f ∧ ∀ u, f (p u) = q u := by
  let : TopologicalSpace ι := TopologicalSpace.induced p inferInstance
  have he : IsDenseInducing p := ⟨⟨rfl⟩, hp⟩
  have limits : ∀ x, ∃ y, Tendsto q (comap p (𝓝 x)) (𝓝 y) := by
    intro x
    apply CompleteSpace.complete
    refine Metric.cauchy_iff.mpr ⟨(he.comap_nhds_neBot x).map q, ?_⟩
    intro ε hε
    obtain ⟨δ, hδ, hstep⟩ := h (1 + dist x 0) ε hε
    let r := min 1 (δ / 2)
    have hr : 0 < r := lt_min zero_lt_one (half_pos hδ)
    let U := p ⁻¹' Metric.ball x r
    have hU : U ∈ comap p (𝓝 x) := preimage_mem_comap (Metric.ball_mem_nhds x hr)
    have bound (u : ι) (hu : u ∈ U) : dist (p u) 0 ≤ 1 + dist x 0 := by
      have hx : dist (p u) x < r := hu
      exact (dist_triangle _ x _).trans
        (add_le_add (hx.le.trans (min_le_left _ _)) le_rfl)
    refine ⟨q '' U, mem_map.mpr (mem_of_superset hU (Set.subset_preimage_image q U)), ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    apply hstep u v (bound u hu) (bound v hv)
    have hu' : dist (p u) x < δ / 2 := lt_of_lt_of_le (show dist (p u) x < r from hu)
      (min_le_right _ _)
    have hv' : dist (p v) x < δ / 2 := lt_of_lt_of_le (show dist (p v) x < r from hv)
      (min_le_right _ _)
    exact (dist_triangle_right _ _ x).trans_lt
      ((add_lt_add hu' hv').trans_eq (add_halves δ))
  exact ⟨he.extend q, he.continuous_extend limits, he.extend_eq' limits⟩

private theorem sample_compatible (d : ℕ → Space n) {f : Space n → Space n}
    (hf : Continuous f) (hk : f^[k] = id) : compatible d (sample k d f) := by
  constructor
  · intro i
    exact ⟨rfl, congrFun hk (d i)⟩
  intro R ε hε
  have huc := (isCompact_closedBall (0 : Space n) R).uniformContinuousOn_of_continuous
    hf.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨δ, hδ, ?_⟩
  intro i l j r hi hl hij
  change dist (f^[j.val.succ] (d i)) (f^[r.val.succ] (d l)) < ε
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  exact h _ hi _ hl hij

private theorem classification (hk : 0 < k) (d : ℕ → Space n) (hd : DenseRange d) :
    Set.BijOn (sample k d)
      {f : Space n → Space n | Continuous f ∧ f^[k] = id}
      {a : Chains n k | compatible d a} := by
  refine ⟨fun _ hf => sample_compatible d hf.1 hf.2, ?_, ?_⟩
  · intro f hf g hg he
    apply hd.equalizer hf.1 hg.1
    funext i
    exact congrFun (congrFun he i) ⟨1, Nat.succ_lt_succ hk⟩
  intro a ha
  obtain ⟨hends, hstep⟩ := (show compatible d a from ha)
  let p : ℕ × Fin k → Space n := fun u => a u.1 u.2.castSucc
  let q : ℕ × Fin k → Space n := fun u => a u.1 u.2.succ
  have hp : DenseRange p := by
    apply Dense.mono _ hd
    rintro _ ⟨i, rfl⟩
    exact ⟨(i, ⟨0, hk⟩), (hends i).1⟩
  obtain ⟨f, hf, hedge⟩ := interpolate p q hp (by
    intro R ε hε
    obtain ⟨δ, hδ, h⟩ := hstep R ε hε
    exact ⟨δ, hδ, fun u v => h u.1 v.1 u.2 v.2⟩)
  have horbit (i : ℕ) (j : Fin (k + 1)) : f^[j.val] (d i) = a i j := by
    induction j using Fin.induction with
    | zero => exact (hends i).1.symm
    | succ j ih =>
      change f^[j.val.succ] (d i) = a i j.succ
      rw [Function.iterate_succ_apply']
      exact (congrArg f ih).trans (hedge (i, j))
  refine ⟨f, ⟨hf, hd.equalizer (hf.iterate k) continuous_id ?_⟩, funext fun i => funext (horbit i)⟩
  funext i
  exact (horbit i (Fin.last k)).trans (hends i).2

/- Rotate a real two-plane, leaving the remaining coordinates fixed. -/
private theorem realize (hn : 2 ≤ n) (m : ℕ) (hm : 0 < m) :
    ∃ f : Space n → Space n, Continuous f ∧ ∀ j : ℕ, f^[j] = id ↔ m ∣ j := by
  let e : Space n ≃L[ℝ] (ℂ × Space (n - 2)) := ContinuousLinearEquiv.ofFinrankEq (by
    simp only [Space, Module.finrank_prod, Module.finrank_fin_fun, Complex.finrank_real_complex]
    omega)
  let z := Complex.exp (2 * Real.pi * Complex.I / m)
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m hm.ne'
  let f : Space n → Space n := fun x => e.symm (z * (e x).1, (e x).2)
  have hpow (j : ℕ) (x : Space n) : e (f^[j] x) = (z ^ j * (e x).1, (e x).2) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      simp only [f, ContinuousLinearEquiv.apply_symm_apply, ih, pow_succ', mul_assoc]
  refine ⟨f, by unfold f; fun_prop, ?_⟩
  intro j
  rw [← hz.pow_eq_one_iff_dvd j]
  constructor
  · intro hj
    have h := congrArg Prod.fst (hpow j (e.symm (1, 0)))
    simpa [hj] using h.symm
  · intro hj
    funext x
    apply e.injective
    simp [hpow, hj]

end OMA.S_mo_162370_c2

open OMA.S_mo_162370_c2

theorem OMA.solution : type_of% @OMA.S_mo_162370_c2.main := by
  intro n k hn hk
  refine ⟨classification hk, ?_⟩
  intro m hm
  constructor
  · rintro ⟨f, _, hfk, hord⟩
    exact (hord k).mp hfk
  · intro hmk
    obtain ⟨f, hf, hord⟩ := realize hn m hm
    exact ⟨f, hf, (hord k).mpr hmk, hord⟩
