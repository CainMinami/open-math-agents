import OMAStatements.S_mo_236813_c2

open Filter OMA.S_mo_236813_c2
open scoped Topology

private noncomputable def D (f : ℝ → ℝ) (a x : ℝ) :=
  deriv (fun y => Real.log (f y)) x - deriv f a / f a

private lemma recurrenceAt (f : ℝ → ℝ) (a : ℝ) (n : ℕ)
    (ha : f a ≠ 0) (hf : ContDiffAt ℝ (↑(n + 1 : ℕ)) f a) :
    iteratedDeriv (n+1) (tilt f a) a =
      (∑ i ∈ Finset.range n, (n.choose i : ℝ) * iteratedDeriv i (D f a) a *
        iteratedDeriv (n - i - 1 + 1) (tilt f a) a) + iteratedDeriv n (D f a) a := by
  have eq : deriv (tilt f a) =ᶠ[𝓝 a] D f a * tilt f a := by
    filter_upwards [hf.eventually (by simp), hf.continuousAt.eventually_ne ha] with x hx hne
    have dx := (hx.differentiableAt (by simp)).hasDerivAt
    have de := (((hasDerivAt_id' x).sub_const a).const_mul (-(deriv f a / f a))).exp
    have dt := ((dx.div_const (f a)).mul de).deriv
    change deriv (tilt f a) x = _ at dt
    rw [dt]
    simp only [Pi.mul_apply, D, tilt,
      (dx.log hne).deriv]
    field_simp
    ring
  have hd : ContDiffAt ℝ n (D f a) a :=
    ((hf.log ha).derivWithin (m := ↑n) (by simp)).sub contDiffAt_const
  have ht : ContDiffAt ℝ n (tilt f a) a := by
    have h : ContDiffAt ℝ n f a := hf.of_le (by exact_mod_cast Nat.le_succ n)
    unfold tilt
    exact (h.div_const _).mul ((contDiffAt_const.mul
      (contDiffAt_id.sub contDiffAt_const)).exp)
  rw [iteratedDeriv_succ', eq.iteratedDeriv_eq n, iteratedDeriv_mul hd ht,
    Finset.sum_range_succ]
  have h1 : tilt f a a = 1 := by simp [tilt, ha]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero,
    h1, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [show n - i - 1 + 1 = n - i by omega]

private theorem transfer (A B : ℕ → ℕ → ℝ)
    (recurrence : ∀ n, ∀ᶠ N in atTop,
      B n N = (∑ i ∈ Finset.range n,
        (n.choose i : ℝ) * A i N * B (n - i - 1) N) + A n N) :
    (∀ n, Tendsto (A n) atTop (𝓝 0)) ↔ (∀ n, Tendsto (B n) atTop (𝓝 0)) := by
  have both (h : ∀ n, Tendsto (A n) atTop (𝓝 0) ∨ Tendsto (B n) atTop (𝓝 0))
      (n : ℕ) : Tendsto (A n) atTop (𝓝 0) ∧ Tendsto (B n) atTop (𝓝 0) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hs : Tendsto (fun N => ∑ i ∈ Finset.range n,
          (n.choose i : ℝ) * A i N * B (n - i - 1) N) atTop (𝓝 0) := by
        rw [← Finset.sum_const_zero (s := Finset.range n) (M := ℝ)]
        refine tendsto_finsetSum _ fun i hi => ?_
        have lt := Finset.mem_range.mp hi
        simpa using (((ih i lt).1.const_mul (n.choose i : ℝ)).mul
          (ih (n - i - 1) (by omega)).2)
      rcases h n with ha | hb
      · refine ⟨ha, ?_⟩
        have ht := hs.add ha
        rw [zero_add] at ht
        exact ht.congr'
          ((recurrence n).mono fun _ e => e.symm)
      · refine ⟨?_, hb⟩
        have ht := (hb.sub hs).congr' (show _ =ᶠ[atTop] A n from
          (recurrence n).mono fun N e => by simp only [e, add_sub_cancel_left])
        simpa using ht
  exact ⟨fun h n => (both (fun i => Or.inl (h i)) n).2,
    fun h n => (both (fun i => Or.inr (h i)) n).1⟩

theorem OMA.solution : type_of% @OMA.S_mo_236813_c2.main := by
  intro Ω ε _ _ _ _ hp hc
  let f := density Ω
  let a := fun N : ℕ => (N : ℝ) * ε
  let A := fun i N => iteratedDeriv i (D (f N) (a N)) (a N)
  let B := fun i N => iteratedDeriv (i+1) (tilt (f N) (a N)) (a N)
  have ab : (∀ i, Tendsto (A i) atTop (𝓝 0)) ↔
      (∀ i, Tendsto (B i) atTop (𝓝 0)) := by
    apply transfer
    intro n
    filter_upwards [hp, hc (n+1)] with N hn hd
    exact recurrenceAt (f N) (a N) n hn.ne' hd
  have az : Tendsto (A 0) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hp, hc 1] with N hn hd
    have dx := (hd.differentiableAt (by simp)).hasDerivAt
    simp only [A, iteratedDeriv_zero, D, f, a, (dx.log hn.ne').deriv, sub_self]
  have apos (i : ℕ) (hi : 0 < i) : A i =
      fun N => iteratedDeriv (i+1) (fun x => Real.log (f N x)) (a N) := by
    funext N
    unfold A D
    simp only [iteratedDeriv_succ', sub_eq_neg_add,
      iteratedDeriv_const_add hi]
  constructor
  · intro h k hk
    have allA : ∀ i, Tendsto (A i) atTop (𝓝 0) := by
      intro i
      by_cases hi : i = 0
      · exact hi.symm ▸ az
      rw [apos i (by omega)]
      exact h (i+1) (by omega)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    exact ab.mp allA i
  · intro h k hk
    have allA := ab.mpr (fun i => h (i+1) (by omega))
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have ht := allA i
    rw [apos i (by omega)] at ht
    exact ht

