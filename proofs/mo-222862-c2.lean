import OMAStatements.S_mo_222862_c2
open MeasureTheory Set Filter
open scoped Topology
open OMA.S_mo_222862_c2

private lemma flatLeft {X : ℝ → ℝ} {a s : ℝ}
    (flat : ∀ t ∈ Ico a s, X t = X a) {t : ℝ} (ht : t ∈ Ioc a s) :
    Tendsto X (𝓝[<] t) (𝓝 (X a)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT ht.1] with u hu
  exact (flat u ⟨hu.1.le, hu.2.trans_le ht.2⟩).symm

private lemma pathLeft {X : ℝ → ℝ} {a b : ℝ} (h : StepPath X a b) :
    ∀ t ∈ Ioc a b, Tendsto X (𝓝[<] t) (𝓝 (Function.leftLim X t)) := by
  induction h with
  | refl a => simp
  | @cons a s b lt le flat tail ih =>
    intro t ht
    by_cases ts : t ≤ s
    · exact tendsto_leftLim_of_tendsto ⟨_, flatLeft flat ⟨ht.1, ts⟩⟩
    exact ih t ⟨lt_of_not_ge ts, ht.2⟩

private lemma density {X f : ℝ → ℝ} {a b : ℝ} (h : StepPath X a b)
    (hp : ∀ t, 0 < f t) (hm : Monotone f) :
    ∀ᵐ t : ℝ, t ∈ Ioo a b →
      HasDerivAt (fun u => f u ^ X u) (deriv f t * X t * f t ^ (X t - 1)) t := by
  induction h with
  | refl a => simp
  | @cons a s b lt le flat tail ih =>
    have hn : ∀ᵐ t : ℝ, t ≠ s := by
      rw [ae_iff]
      simp
    filter_upwards [ih, hn, hm.ae_differentiableAt] with t ht ne hd
    intro hab
    rcases ne.lt_or_gt with ts | st
    · apply (hd.hasDerivAt.rpow_const (p := X t) (Or.inl (hp t).ne')).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hab.1 ts] with u hu
      exact congrArg (fun m : ℝ => f u ^ m)
        ((flat u ⟨hu.1.le, hu.2⟩).trans (flat t ⟨hab.1.le, ts⟩).symm)
    exact ht ⟨st, hab.2⟩

private lemma integrated {X f : ℝ → ℝ} {a b : ℝ} (h : StepPath X a b)
    (D : ℝ → StieltjesFunction ℝ)
    (hd : ∀ (m u v : ℝ), u ≤ v → inc D m u v = f v ^ m - f u ^ m) :
    ∃ J : Finset ℝ, (∀ s, s ∈ J ↔ s ∈ Ioc a b ∧ X s ≠ Function.leftLim X s) ∧
      f b ^ X b - f a ^ X a = inc D (X a) a b + ∑ s ∈ J,
        (f s ^ X s - f s ^ Function.leftLim X s +
          inc D (X s) s b - inc D (Function.leftLim X s) s b) := by
  classical
  induction h with
  | refl a => exact ⟨∅, by simp, by simp [hd _ a a le_rfl]⟩
  | @cons a s b lt le flat tail ih =>
    obtain ⟨J, hJ, eq⟩ := ih
    have hs : Function.leftLim X s = X a :=
      leftLim_eq_of_tendsto (flatLeft flat ⟨lt, le_rfl⟩)
    have after (t : ℝ) (ht : t ∈ Ioc a b) (hne : X t ≠ Function.leftLim X t) :
        s ≤ t := by
      by_contra! ts
      exact hne ((flat t ⟨ht.1.le, ts⟩).trans
        (leftLim_eq_of_tendsto (flatLeft flat ⟨ht.1, ts.le⟩)).symm)
    rw [hd _ _ _ le] at eq
    by_cases jump : X s = Function.leftLim X s
    · refine ⟨J, ?_, ?_⟩
      · intro t
        rw [hJ]
        exact ⟨fun h => ⟨⟨lt.trans h.1.1, h.1.2⟩, h.2⟩, fun h =>
          ⟨⟨(after t h.1 h.2).lt_of_ne (by rintro rfl; exact h.2 jump), h.1.2⟩, h.2⟩⟩
      · rw [hd _ _ _ (lt.le.trans le)]
        rw [jump.trans hs] at eq
        linarith only [eq]
    · refine ⟨insert s J, ?_, ?_⟩
      · intro t
        rw [Finset.mem_insert, hJ]
        constructor
        · rintro (rfl | h)
          · exact ⟨⟨lt, le⟩, jump⟩
          exact ⟨⟨lt.trans h.1.1, h.1.2⟩, h.2⟩
        · intro h
          rcases (after t h.1 h.2).eq_or_lt with e | e
          · exact Or.inl e.symm
          exact Or.inr ⟨⟨e, h.1.2⟩, h.2⟩
      · have ns : s ∉ J := fun h => lt_irrefl s ((hJ s).mp h).1.1
        rw [Finset.sum_insert ns, hs, hd _ _ _ (lt.le.trans le), hd _ _ _ le, hd _ _ _ le]
        linarith only [eq]

theorem OMA.solution : type_of% @OMA.S_mo_222862_c2.main := by
  intro Ω _ P _ M f hM hpath hp hm _ hc
  let D : ℝ → StieltjesFunction ℝ := fun m => {
    toFun := fun t => orientation m * f t ^ m
    mono' := by
      intro x y hxy
      by_cases h : 0 ≤ m
      · simpa [orientation, h] using Real.rpow_le_rpow (hp x).le (hm hxy) h
      · simpa [orientation, h] using Real.rpow_le_rpow_of_nonpos (hp x) (hm hxy)
          (le_of_not_ge h)
    right_continuous' := fun x => continuousWithinAt_const.mul
      ((hc x).rpow_const (Or.inl (hp x).ne')) }
  have hd (m u v : ℝ) (h : u ≤ v) : inc D m u v = f v ^ m - f u ^ m := by
    rw [inc, StieltjesFunction.measure_Ioc, ENNReal.toReal_ofReal
      (sub_nonneg.mpr ((D m).mono h))]
    change orientation m * (orientation m * f v ^ m - orientation m * f u ^ m) = _
    unfold orientation
    split <;> ring
  refine ⟨fun t => measurable_const.pow (hM t), D, fun _ _ => rfl, ?_⟩
  filter_upwards [hpath] with ω hω
  intro X g a b ha hab
  have h := hω a b ha hab
  refine ⟨?_, density h hp hm, integrated h D hd⟩
  intro t ht
  have pos := (hp a).trans_le (hm.le_leftLim ht.1)
  exact congrArg (fun z => f t ^ M t ω - z)
    (leftLim_eq_of_tendsto ((hm.tendsto_leftLim t).rpow (pathLeft h t ht) (Or.inl pos.ne')))
