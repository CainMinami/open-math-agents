import OMAStatements.S_mo_146864_c2
import Mathlib

namespace W5_146864
open OMA.S_mo_146864_c2 Filter Set
open scoped NNReal

theorem nonneg {X : Type} {d : X → X → ℝ} (h : IsSemimetric d) (x y : X) : 0 ≤ d x y := by
  have h1 := h.2.2 x y x
  rw [h.1, h.2.1 y x] at h1
  linarith

theorem fact (X A : Type) (d : A → X → X → ℝ) (f : X → X) (hX : Nonempty X)
    (hd : ∀ α, IsSemimetric (d α))
    (hs : ∀ x y, x ≠ y → ∃ α, d α x y ≠ 0)
    (hc : ∀ u : ℕ → X, IsCauchy d u → ∃ x, Converges d u x)
    (hf : ∀ (u : ℕ → X) (x : X), Converges d u x → Converges d (fun n => f (u n)) (f x))
    (hk : ∀ α, ∃ γ, ∃ c > 0, ∀ x y, d γ (f x) (f y) ≤ d γ x y - c * d α x y) :
    ∃! x, f x = x := by
  obtain ⟨x0⟩ := hX
  have hsum : ∀ α, Summable (fun n => d α (f^[n] x0) (f^[n+1] x0)) := by
    intro α
    obtain ⟨γ, c, hc0, h⟩ := hk α
    refine summable_of_sum_range_le (c := d γ x0 (f x0) / c) (fun n => nonneg (hd α) _ _) ?_
    intro n
    rw [le_div_iff₀ hc0]
    have key : ∀ n, (∑ i ∈ Finset.range n, d α (f^[i] x0) (f^[i+1] x0)) * c
        ≤ d γ x0 (f x0) - d γ (f^[n] x0) (f^[n+1] x0) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, add_mul]
        have := h (f^[n] x0) (f^[n+1] x0)
        rw [← Function.iterate_succ_apply' f, ← Function.iterate_succ_apply' f] at this
        linarith
    have := nonneg (hd γ) (f^[n] x0) (f^[n+1] x0)
    linarith [key n]
  have hcau : IsCauchy d (fun n => f^[n] x0) := by
    intro α ε hε
    have hle : ∀ n m, n ≤ m → d α (f^[n] x0) (f^[m] x0)
        ≤ ∑ i ∈ Finset.Ico n m, d α (f^[i] x0) (f^[i+1] x0) := by
      intro n m hnm
      induction m, hnm using Nat.le_induction with
      | base => simp [(hd α).1]
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm]
        linarith [(hd α).2.2 (f^[n] x0) (f^[m] x0) (f^[m+1] x0)]
    have hS := (hsum α).hasSum.tendsto_sum_nat.cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hS ε hε
    have aux : ∀ n m, N ≤ n → n ≤ m → d α (f^[n] x0) (f^[m] x0) < ε := by
      intro n m h1 h2
      refine (hle n m h2).trans_lt ?_
      have := hN m (h1.trans h2) n h1
      rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ h2] at this
      exact (le_abs_self _).trans_lt this
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total m n with h | h
    · exact aux m n hm h
    · show d α (f^[m] x0) (f^[n] x0) < ε
      rw [(hd α).2.1]; exact aux n m hn h
  obtain ⟨z, hz⟩ := hc _ hcau
  have hzz : f z = z := by
    by_contra hne
    obtain ⟨α, hα⟩ := hs _ _ hne
    apply hα
    have h1 := hf _ _ hz α
    have h2 := (hz α).comp (tendsto_add_atTop_nat 1)
    have h3 : Tendsto (fun _ : ℕ => d α (f z) z) atTop (nhds 0) := by
      refine squeeze_zero (fun _ => nonneg (hd α) _ _) (fun n => ?_) (by simpa using h1.add h2)
      have := (hd α).2.2 (f z) (f (f^[n] x0)) z
      rw [(hd α).2.1 (f z) (f (f^[n] x0)), ← Function.iterate_succ_apply' f] at this
      rw [← Function.iterate_succ_apply' f]
      exact this
    exact tendsto_nhds_unique tendsto_const_nhds h3
  refine ⟨z, hzz, ?_⟩
  intro y hy
  by_contra hne
  obtain ⟨α, hα⟩ := hs _ _ hne
  obtain ⟨γ, c, hc0, h⟩ := hk α
  have h1 := h y z
  rw [hy, hzz] at h1
  have h2 := lt_of_le_of_ne (nonneg (hd α) y z) (Ne.symm hα)
  nlinarith [mul_pos hc0 h2]

/-- weighted distance on `[0,n]` -/
noncomputable def W (l : ℝ) : C(ℝ≥0, ℝ) := ⟨fun t => Real.exp (-l * t), by fun_prop⟩

noncomputable def D (l : ℕ → ℝ) (n : ℕ) (x y : C(ℝ≥0, ℝ)) : ℝ :=
  dist ((W (l n) * x).restrict (Icc 0 (n : ℝ≥0))) ((W (l n) * y).restrict (Icc 0 (n : ℝ≥0)))

theorem D_le {l : ℕ → ℝ} {n : ℕ} {x y : C(ℝ≥0, ℝ)} {C : ℝ} (hC : 0 ≤ C) :
    D l n x y ≤ C ↔ ∀ t : ℝ≥0, t ≤ n → |x t - y t| ≤ C * Real.exp (l n * t) := by
  unfold D
  rw [ContinuousMap.dist_le hC]
  have e : ∀ t : ℝ≥0, dist (Real.exp (-l n * t) * x t) (Real.exp (-l n * t) * y t) ≤ C ↔
      |x t - y t| ≤ C * Real.exp (l n * t) := by
    intro t
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), neg_mul, Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]
  constructor
  · intro h t ht
    exact (e t).1 (h ⟨t, ⟨bot_le, ht⟩⟩)
  · rintro h ⟨t, ht⟩
    exact (e t).2 (h t ht.2)

theorem D_semi (l : ℕ → ℝ) (n : ℕ) : IsSemimetric (D l n) :=
  ⟨fun _ => dist_self _, fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩

theorem D_complete (l : ℕ → ℝ) (u : ℕ → C(ℝ≥0, ℝ)) (hu : IsCauchy (D l) u) :
    ∃ x, Converges (D l) u x := by
  have h1 : ∀ n : ℕ, ∃ h : C(Icc 0 (n : ℝ≥0), ℝ),
      Tendsto (fun k => (W (l n) * u k).restrict (Icc 0 (n : ℝ≥0))) atTop (nhds h) := by
    intro n
    exact cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 (hu n))
  choose h hh using h1
  have hp : ∀ (n : ℕ) (t : ℝ≥0) (ht : t ∈ Icc 0 (n : ℝ≥0)),
      Tendsto (fun k => u k t) atTop (nhds (Real.exp (l n * t) * h n ⟨t, ht⟩)) := by
    intro n t ht
    have h2 := ((continuous_eval_const (F := C(Icc 0 (n : ℝ≥0), ℝ)) (⟨t, ht⟩ : Icc 0 (n : ℝ≥0))).tendsto
      (h n)).comp (hh n)
    have h3 := h2.const_mul (Real.exp (l n * t))
    refine h3.congr fun k => ?_
    show Real.exp (l n * t) * (Real.exp (-l n * t) * u k t) = u k t
    rw [← mul_assoc, ← Real.exp_add]; simp
  let y : ℝ≥0 → ℝ := fun t => limUnder atTop (fun k => u k t)
  have hy : ∀ (n : ℕ) (t : ℝ≥0) (ht : t ∈ Icc 0 (n : ℝ≥0)),
      y t = Real.exp (l n * t) * h n ⟨t, ht⟩ := fun n t ht => (hp n t ht).limUnder_eq
  have hyc : Continuous y := by
    rw [continuous_iff_continuousAt]
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have hc : ContinuousOn y (Icc 0 (n : ℝ≥0)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : (Icc 0 (n : ℝ≥0)).domRestrict y = fun t : Icc 0 (n : ℝ≥0) => Real.exp (l n * (t : ℝ≥0)) * h n t := by
        ext t; exact hy n t.1 t.2
      rw [this]; fun_prop
    refine hc.continuousAt ?_
    filter_upwards [Iio_mem_nhds hn] with s hs
    exact ⟨bot_le, le_of_lt hs⟩
  refine ⟨⟨y, hyc⟩, fun n => ?_⟩
  have e : h n = (W (l n) * ⟨y, hyc⟩).restrict (Icc 0 (n : ℝ≥0)) := by
    ext t
    show h n t = Real.exp (-l n * (t : ℝ≥0)) * y t
    rw [hy n t.1 t.2, ← mul_assoc, ← Real.exp_add]; simp
  have := hh n
  rw [e] at this
  exact tendsto_iff_dist_tendsto_zero.1 this

noncomputable def F (g : ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (hg : Continuous g)
    (hK : Continuous (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2)) (x : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t => g t + ∫ s in (0 : ℝ)..t, K t s (x s.toNNReal), by
    refine (hg.comp NNReal.continuous_coe).add ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (t : ℝ≥0) s => K t s (x s.toNNReal)) ?_ NNReal.continuous_coe
    exact hK.comp (f := fun p : ℝ≥0 × ℝ => ((p.1 : ℝ), p.2, x p.2.toNNReal)) (by fun_prop)⟩

theorem volterra (g : ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (hg : Continuous g)
    (hK : Continuous (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2))
    (hL : ∀ T : ℝ, ∃ L : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ u v : ℝ,
        |K t s u - K t s v| ≤ L * |u - v|) :
    ∃ x, IsVolterraSolution g K x ∧
        ∀ y, IsVolterraSolution g K y → Set.EqOn y x (Set.Ici 0) := by
  choose L0 hL0 using fun n : ℕ => hL n
  let l : ℕ → ℝ := fun n => 2 * (|L0 n| + 1)
  have hl : ∀ n, 0 < l n := fun n => by positivity
  have hcon : ∀ n x y, D l n (F g K hg hK x) (F g K hg hK y) ≤ D l n x y - 1 / 2 * D l n x y := by
    intro n x y
    have h0 : 0 ≤ D l n x y := dist_nonneg
    have hxy := (D_le (l := l) (n := n) (x := x) (y := y) h0).1 le_rfl
    have : D l n x y - 1 / 2 * D l n x y = D l n x y / 2 := by ring
    rw [this, D_le (by positivity)]
    intro t ht
    have ht' : (t : ℝ) ≤ n := by exact_mod_cast ht
    have hcont : ∀ z : C(ℝ≥0, ℝ), Continuous (fun s : ℝ => K t s (z s.toNNReal)) := fun z =>
      hK.comp (f := fun s : ℝ => ((t : ℝ), s, z s.toNNReal)) (by fun_prop)
    have e : F g K hg hK x t - F g K hg hK y t
        = ∫ s in (0 : ℝ)..t, (K t s (x s.toNNReal) - K t s (y s.toNNReal)) := by
      rw [intervalIntegral.integral_sub ((hcont x).intervalIntegrable _ _)
        ((hcont y).intervalIntegrable _ _)]
      show (g t + _) - (g t + _) = _
      ring
    rw [e]
    have hb : ∀ s ∈ Ioc (0 : ℝ) t, ‖K t s (x s.toNNReal) - K t s (y s.toNNReal)‖
        ≤ D l n x y / 2 * (Real.exp (l n * s) * l n) := by
      intro s hs
      have hs' : (s.toNNReal : ℝ) = s := Real.coe_toNNReal _ hs.1.le
      have h1 := hL0 n t ⟨t.2, ht'⟩ s ⟨hs.1.le, hs.2.trans ht'⟩ (x s.toNNReal) (y s.toNNReal)
      have h2 := hxy s.toNNReal (by
        rw [← NNReal.coe_le_coe, hs']; exact_mod_cast hs.2.trans ht')
      rw [hs'] at h2
      rw [Real.norm_eq_abs]
      have h3 : L0 n ≤ l n / 2 := by
        show L0 n ≤ 2 * (|L0 n| + 1) / 2
        linarith [le_abs_self (L0 n)]
      calc _ ≤ L0 n * |x s.toNNReal - y s.toNNReal| := h1
        _ ≤ l n / 2 * |x s.toNNReal - y s.toNNReal| := by gcongr
        _ ≤ l n / 2 * (D l n x y * Real.exp (l n * s)) := by
          have := hl n
          gcongr
        _ = _ := by ring
    have hi : ∫ s in (0 : ℝ)..t, D l n x y / 2 * (Real.exp (l n * s) * l n)
        = D l n x y / 2 * (Real.exp (l n * t) - 1) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := t)
        (f := fun s => Real.exp (l n * s)) (f' := fun s => Real.exp (l n * s) * l n)
        (fun s _ => by simpa using ((hasDerivAt_id s).const_mul (l n)).exp)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
      rw [this]; simp
    have h4 := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) (NNReal.coe_nonneg t)
      (MeasureTheory.ae_of_all _ hb) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    rw [Real.norm_eq_abs] at h4
    refine h4.trans ?_
    show (∫ s in (0 : ℝ)..t, D l n x y / 2 * (Real.exp (l n * s) * l n)) ≤ _
    rw [hi]
    nlinarith
  have hfix := fact C(ℝ≥0, ℝ) ℕ (D l) (F g K hg hK) ⟨0⟩ (D_semi l) (by
      intro x y hxy
      by_contra hcon
      push Not at hcon
      apply hxy
      ext t
      obtain ⟨n, hn⟩ := exists_nat_gt t
      have := (D_le le_rfl).1 (hcon n).le t hn.le
      rw [zero_mul] at this
      exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _))))
    (D_complete l) (by
      intro u x hu n
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (hu n)
      have h0 : 0 ≤ D l n (u k) x := dist_nonneg
      linarith [hcon n (u k) x])
    (fun n => ⟨n, 1 / 2, by norm_num, hcon n⟩)
  obtain ⟨z, hz, huniq⟩ := hfix
  refine ⟨fun t => z t.toNNReal, ⟨by fun_prop, ?_⟩, ?_⟩
  · intro t ht
    have h1 := DFunLike.congr_fun hz t.toNNReal
    show z t.toNNReal = _
    rw [← h1]
    show g (t.toNNReal : ℝ) + (∫ s in (0 : ℝ)..(t.toNNReal : ℝ), K (t.toNNReal : ℝ) s _) = _
    rw [Real.coe_toNNReal t ht]
  · intro y hy t ht
    let y' : C(ℝ≥0, ℝ) := ⟨fun t => y t, by
      exact hy.1.comp_continuous NNReal.continuous_coe (fun t => t.2)⟩
    have : y' = z := by
      apply huniq
      ext t
      show g t + (∫ s in (0 : ℝ)..t, K t s (y (s.toNNReal : ℝ))) = y t
      rw [hy.2 t t.2]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs
      show K t s (y (s.toNNReal : ℝ)) = _
      rw [Real.coe_toNNReal s hs.1]
    show y t = z t.toNNReal
    rw [← this]
    show y t = y (t.toNNReal : ℝ)
    rw [Real.coe_toNNReal t ht]

end W5_146864

theorem OMA.solution : type_of% @OMA.S_mo_146864_c2.main :=
  ⟨W5_146864.fact, W5_146864.volterra⟩
