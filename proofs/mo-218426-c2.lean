import OMAStatements.S_mo_218426_c2

open OMA.S_mo_218426_c2 MeasureTheory Filter Topology

private theorem search {E : Type} [TopologicalSpace E] {n : ℕ}
    (v : E → Fin n → ℝ) (d : ℕ → E) (hd : DenseRange d)
    (A : E) (h : ∀ i, ContinuousAt (fun B => v B i) A ∧ 0 < v A i)
    (ε : ℝ) (he : 0 < ε) :
    let S := fun B => ∑ i, Real.log (v B i)
    ∃ L : ℕ, ∀ l ≥ L, ∃ r ≤ l, (∀ i, 0 < v (d r) i) ∧ S A - ε < S (d r) ∧
      ∀ s ≤ l, (∀ i, 0 < v (d s) i) → S (d s) ≤ S (d r) := by
  classical
  intro S
  have hp : ∀ᶠ B in 𝓝 A, ∀ i, 0 < v B i :=
    eventually_all.mpr fun i => (h i).1.eventually (lt_mem_nhds (h i).2)
  have hc : ContinuousAt S A :=
    tendsto_finsetSum (f := fun i B => Real.log (v B i)) _ fun i _ => (h i).1.log (h i).2.ne'
  have hs : ∀ᶠ B in 𝓝 A, S A - ε < S B :=
    hc.eventually (lt_mem_nhds (sub_lt_self _ he))
  obtain ⟨U, hU, ho, ha⟩ := mem_nhds_iff.mp (hp.and hs)
  obtain ⟨L, hL⟩ := hd.exists_mem_open ho ⟨A, ha⟩
  have h0 : (∀ i, 0 < v (d L) i) ∧ S A - ε < S (d L) := hU hL
  refine ⟨L, fun l hl => ?_⟩
  let T := (Finset.Iic l).filter fun r => ∀ i, 0 < v (d r) i
  have ht : L ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hl, h0.1⟩
  obtain ⟨r, hr, hb⟩ := T.exists_max_image (fun s => S (d s)) ⟨L, ht⟩
  obtain ⟨hrl, hpr⟩ := Finset.mem_filter.mp hr
  exact ⟨r, Finset.mem_Iic.mp hrl, hpr, h0.2.trans_le (hb L ht),
    fun s hsl hps => hb s (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hsl, hps⟩)⟩

private theorem interpolate {m N : ℕ} (q : Vec m → Vec N)
    (hq : ∀ u, q u ∈ stdSimplex ℝ (Fin N)) (s : Finset (Vec m)) :
    ∃ p : Vec m → Vec N, Continuous p ∧ (∀ u, p u ∈ stdSimplex ℝ (Fin N)) ∧
      ∀ u ∈ s, p u = q u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => q 0, continuous_const, fun _ => hq 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨p, hc, hp, he⟩ := ih
    obtain ⟨w, hw, hw', hI⟩ := exists_continuous_zero_one_of_isClosed
      s.finite_toSet.isClosed (isClosed_singleton (x := a))
      (by simpa using ha)
    refine ⟨fun u => (1 - w u) • p u + w u • q a,
      (continuous_const.sub w.continuous).smul hc |>.add (w.continuous.smul continuous_const),
      fun u => convex_stdSimplex ℝ (Fin N) (hp u) (hq a)
        (sub_nonneg.mpr (hI u).2) (hI u).1 (sub_add_cancel _ _), ?_⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | h
    · have h1 : w u = 1 := hw' (Set.mem_singleton u)
      simp [h1]
    · have h0 : w u = 0 := hw h
      simp [h0, he u h]

private theorem normalized {m N : ℕ} (f : Fin N → ℝ → ℝ) (hf : ∀ j, Density (f j))
    (p : Vec m → Vec N) (u : Vec m) (hp : p u ∈ stdSimplex ℝ (Fin N)) :
    Density (mix f p u) := by
  have hi (j) : Integrable (f j) := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans (hf j).2.2)
  unfold Density mix
  refine ⟨Finset.measurable_fun_sum _ (fun j _ => measurable_const.mul (hf j).1),
    fun z => Finset.sum_nonneg fun j _ => mul_nonneg (hp.1 j) ((hf j).2.1 z), ?_⟩
  rw [integral_finsetSum _ (fun j _ => (hi j).const_mul (p u j))]
  simpa only [integral_const_mul, fun j => (hf j).2.2, mul_one] using hp.2


theorem OMA.solution : type_of% @OMA.S_mo_218426_c2.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro m n k x y f _ d hd v S A h ε he
    exact search v d hd A h ε he
  · intro m n x y μ a b hμ ha hpos hb C
    let σ := fun t : ℝ => a + t • b
    have eq (t : ℝ) (i) : σ t ⬝ᵥ x i = a ⬝ᵥ x i + t * (b ⬝ᵥ x i) := by
      simp [σ, add_dotProduct, smul_dotProduct]
    let R := fun t => ∑ i : Fin n, loss μ (σ t) (x i.succ) (y i.succ)
    have hc : ContinuousOn R (Set.Icc 0 1) := by
      intro z hz
      refine tendsto_finsetSum (f := fun i t => loss μ (σ t) (x (Fin.succ i)) (y i.succ))
        Finset.univ (fun i _ => ?_)
      have hn (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : σ t ⬝ᵥ x i.succ ≠ 0 := by
        rw [eq]
        exact (add_pos_of_pos_of_nonneg (hpos i) (mul_nonneg ht.1 (hb _).le)).ne'
      have hd : ContinuousOn (fun t => σ t ⬝ᵥ x i.succ) (Set.Icc 0 1) := by
        simp only [eq]
        fun_prop
      have hi : ContinuousOn (fun t => loss μ (σ t) (x i.succ) (y i.succ)) (Set.Icc 0 1) :=
        (((continuousOn_const.div hd hn).pow 2).div_const 2).add (hd.log hn)
      exact hi z hz
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc
    let t := min 1 (Real.exp (C - M - 1) / (b ⬝ᵥ x 0))
    have ht : 0 < t := lt_min zero_lt_one (div_pos (Real.exp_pos _) (hb 0))
    have hr : R t ≤ M := hM ⟨t, ⟨ht.le, min_le_left _ _⟩, rfl⟩
    have hl := Real.log_le_log (mul_pos ht (hb 0))
      ((le_div_iff₀ (hb 0)).mp (show t ≤ Real.exp (C - M - 1) / (b ⬝ᵥ x 0) from
        min_le_right _ _))
    rw [Real.log_exp] at hl
    refine ⟨σ t, ?_, ?_⟩
    · intro i
      rw [eq]
      apply add_pos_of_nonneg_of_pos _ (mul_pos ht (hb i))
      cases i using Fin.cases with
      | zero => exact ha.ge
      | succ j => exact (hpos j).le
    · rw [Fin.sum_univ_succ]
      change loss μ (σ t) (x 0) (y 0) + R t < C
      simp only [loss, eq, hμ, ha, sub_self, zero_div, zero_add, zero_pow (by decide : 2 ≠ 0)]
      linarith
  · intro m n N inst x y f hf
    let K : Set (Vec m → Vec N) := Set.univ.pi fun _ => stdSimplex ℝ (Fin N)
    let P := fun q : Vec m → Vec N => ∏ i, mix f q (x i) (y i)
    have hk : IsCompact K := isCompact_univ_pi fun _ => isCompact_stdSimplex ℝ (Fin N)
    have hn : K.Nonempty :=
      ⟨fun _ => Pi.single (0 : Fin N) 1, fun _ _ => single_mem_stdSimplex ℝ 0⟩
    have hc : Continuous P := by
      unfold P mix
      fun_prop
    obtain ⟨q, hq, hmax⟩ := hk.exists_isMaxOn hn hc.continuousOn
    obtain ⟨p, hp, hmem, he⟩ := interpolate q (fun u => hq u trivial) (Finset.univ.image x)
    refine ⟨p, hp, hmem, fun u => normalized f hf p u (hmem u), ?_⟩
    intro r hr
    have heq : P p = P q := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [mix, he (x i) (Finset.mem_image_of_mem x hi)]
    change P r ≤ P p
    rw [heq]
    exact hmax (show r ∈ K from fun u _ => hr u)
