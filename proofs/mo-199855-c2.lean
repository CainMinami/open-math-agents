import OMAStatements.S_mo_199855_c2

open OMA.S_mo_199855_c2 Set in
theorem OMA.solution : type_of% @OMA.S_mo_199855_c2.main := by
  intro D n a ha
  refine ⟨fun m k N t p _ => ?_, fun p => ?_⟩
  · have h (z : Circle) : AnalyticAt ℝ (fun q : Coeff D => curve q z) p :=
      (Finset.analyticAt_fun_sum _ fun i _ =>
        ((ContinuousLinearMap.proj (R := ℝ) i).analyticAt p).mul analyticAt_const).div_const
    have nq (z) : AnalyticAt ℝ Complex.normSq z :=
      have r := Complex.reCLM.analyticAt z
      have s := Complex.imCLM.analyticAt z
      (r.mul r).add (s.mul s)
    unfold score energy
    fun_prop
  have key (x : Config n) : 0 < separation x ↔ (∀ i, (x i).1 ≠ (x i).2) ∧
      Function.Injective fun i => ({(x i).1, (x i).2} : Set Circle) := by
    rw [(show 0 ≤ separation x by unfold separation; positivity).lt_iff_ne']
    simp [separation, Finset.prod_eq_zero_iff, Function.Injective, pair_eq_pair_iff]
    refine fun _ => forall₂_congr fun i j => ?_
    by_cases h : i = j <;> simp [h, Prod.ext_iff]
  let b (m k : ℕ) (x : Config n) := (m : ℝ) * separation x - k * energy p x - 1
  have cont (m k) : Continuous (b m k) := by
    have := @Continuous.if_const
    fun_prop (disch := simp) [separation, energy, curve]
  have test (m k) : (∃ N t : ℕ, (N : ℝ) < score a m k N t p) ↔ ∃ x, 0 < b m k x := by
    constructor
    · rintro ⟨N, t, h⟩
      obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := .range N) (f := fun _ => (1 : ℝ))
        (by simp; exact h)
      exact ⟨_, pos_of_mul_pos_right (Real.one_lt_exp_iff.mp hi) t.cast_nonneg⟩
    · intro hx
      obtain ⟨i, hi⟩ := ha.exists_mem_open (isOpen_lt continuous_const (cont m k)) hx
      obtain ⟨t, ht⟩ := exists_lt_nsmul hi (i + 1 : ℝ)
      refine ⟨i + 1, t, lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le)
        (Finset.self_mem_range_succ i))⟩
      simp at ht ⊢
      exact (ht.trans (lt_add_one _)).trans_le (Real.add_one_le_exp _)
  simp_rw [test]
  constructor
  · intro h
    obtain ⟨f, hf, hinj⟩ := (finite_univ (α := Fin n)).exists_injOn_of_encard_le
      (t := crossings p) (by simpa)
    choose z w hne hc heq using fun i => hf (mem_univ i)
    let x i := (z i, w i)
    obtain ⟨m, hm⟩ := exists_lt_nsmul ((key x).mpr
      ⟨hne, fun i j e => hinj (mem_univ i) (mem_univ j) (by simp_all [x])⟩) 1
    exact ⟨m, fun k => ⟨x, by simp_all [b, energy, x]⟩⟩
  · rintro ⟨m, hm⟩
    have en (x : Config n) : 0 ≤ energy p x :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k => {x | 0 ≤ b m k x}) (fun k x h => by simp [b] at h ⊢; linarith [en x])
      (fun k => (hm k).imp fun _ => le_of_lt)
      (isClosed_le continuous_const (cont m 0)).isCompact
      fun k => isClosed_le continuous_const (cont m k)
    simp [b] at hx
    obtain ⟨hne, hinj⟩ := (key x).mp
      (pos_of_mul_pos_right (one_pos.trans_le (by simpa using hx 0)) m.cast_nonneg)
    have he : energy p x = 0 := by
      by_contra hn
      obtain ⟨k, hk⟩ := exists_lt_nsmul ((en x).lt_of_ne' hn) (m * separation x)
      simp at hk
      linarith [hx k]
    simp [energy, Finset.sum_eq_zero_iff_of_nonneg, Complex.normSq_nonneg, sub_eq_zero] at he
    simpa using hinj.encard_range.trans
      (encard_le_encard (t := crossings p)
        (range_subset_iff.mpr fun i => ⟨_, _, hne i, he i, rfl⟩))
