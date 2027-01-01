import OMAStatements.S_mo_199855_c2

open OMA.S_mo_199855_c2
open Set

namespace CrossingProof

variable {D n : ℕ}

private theorem energy_nonneg (p : Coeff D) (x : Config n) : 0 ≤ energy p x :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem energy_zero (p : Coeff D) (x : Config n) :
    energy p x = 0 ↔ ∀ i, curve p (x i).1 = curve p (x i).2 := by
  unfold energy
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)]
  simp [sub_eq_zero]

private theorem sep_cont : Continuous (separation (n := n)) := by
  unfold separation
  apply Continuous.mul
  · fun_prop
  · apply continuous_finsetProd
    intro i _
    apply continuous_finsetProd
    intro j _
    split <;> fun_prop

private theorem energy_cont (p : Coeff D) : Continuous (energy (n := n) p) := by
  have hc : Continuous (curve p) := by
    unfold curve
    apply Continuous.div
    · fun_prop
    · fun_prop
    · exact fun z => pow_ne_zero _ (Circle.coe_ne_zero z)
  unfold energy
  fun_prop

private theorem analytic_curve (p : Coeff D) (z : Circle) :
    AnalyticAt ℝ (fun q : Coeff D => curve q z) p := by
  simp only [curve, div_eq_mul_inv]
  refine AnalyticAt.mul ?_ analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro i _
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * D + 1) => ℂ) i).analyticAt p).mul
    analyticAt_const

private theorem analytic_energy (p : Coeff D) (x : Config n) :
    AnalyticAt ℝ (fun q : Coeff D => energy q x) p := by
  unfold energy
  apply Finset.analyticAt_fun_sum
  intro i _
  have h := (analytic_curve p (x i).1).sub (analytic_curve p (x i).2)
  have hr := (Complex.reCLM.analyticAt _).comp h
  have hi := (Complex.imCLM.analyticAt _).comp h
  exact (hr.mul hr).add (hi.mul hi)

private theorem analytic_score (a : ℕ → Config n) (m k N t : ℕ) :
    AnalyticOnNhd ℝ (score (D := D) a m k N t) univ := by
  intro p _
  unfold score
  apply Finset.analyticAt_fun_sum
  intro i _
  exact (analyticAt_const.mul ((analyticAt_const.sub
    (analyticAt_const.mul (analytic_energy p (a i)))).sub analyticAt_const)).rexp

private theorem positive_sep (x : Config n) :
    0 < separation x ↔ (∀ i, (x i).1 ≠ (x i).2) ∧
      Function.Injective (fun i => ({(x i).1, (x i).2} : Set Circle)) := by
  have nn : 0 ≤ separation x := by
    unfold separation
    refine mul_nonneg (Finset.prod_nonneg fun _ _ => dist_nonneg) ?_
    refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => ?_
    split <;> positivity
  rw [lt_iff_le_and_ne, and_iff_right nn, ne_comm]
  simp only [separation, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
    forall_const, dist_ne_zero]
  apply and_congr_right
  intro _
  constructor
  · intro h i j he
    by_contra hij
    have hh := h i j
    rw [if_neg hij, mul_ne_zero_iff, dist_ne_zero, dist_ne_zero] at hh
    rcases pair_eq_pair_iff.mp he with e | e
    · exact hh.1 (Prod.ext e.1 e.2)
    · exact hh.2 (Prod.ext e.1 e.2)
  · intro h i j
    split
    · exact one_ne_zero
    · rename_i hij
      rw [mul_ne_zero_iff, dist_ne_zero, dist_ne_zero]
      constructor
      · intro e
        exact hij (h (by simp only [e]))
      · intro e
        exact hij (h (pair_eq_pair_iff.mpr (Or.inr
          ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)))

private theorem counting (p : Coeff D) :
    (n : ℕ∞) ≤ (crossings p).encard ↔
      ∃ x : Config n, 0 < separation x ∧ energy p x = 0 := by
  constructor
  · intro h
    have h' : (univ : Set (Fin n)).encard ≤ (crossings p).encard := by simpa [ENat.card_eq_coe_fintype_card] using h
    obtain ⟨f, hf, hinj⟩ := finite_univ.exists_injOn_of_encard_le h'
    have he : ∀ i, ∃ z w : Circle, z ≠ w ∧ curve p z = curve p w ∧ f i = {z, w} :=
      fun i => hf (mem_univ i)
    choose z w hne hc heq using he
    refine ⟨fun i => (z i, w i), (positive_sep _).mpr ⟨hne, ?_⟩, (energy_zero _ _).mpr hc⟩
    intro i j e
    exact hinj (mem_univ i) (mem_univ j) ((heq i).trans (e.trans (heq j).symm))
  · rintro ⟨x, hs, he⟩
    obtain ⟨hne, hinj⟩ := (positive_sep x).mp hs
    have sub : range (fun i => ({(x i).1, (x i).2} : Set Circle)) ⊆ crossings p := by
      rintro _ ⟨i, rfl⟩
      exact ⟨_, _, hne i, (energy_zero p x).mp he i, rfl⟩
    simpa [ENat.card_eq_coe_fintype_card] using hinj.encard_range.trans (encard_le_encard sub)

private theorem amplify (b : ℕ → ℝ) :
    (∃ N t : ℕ, (N : ℝ) < ∑ i ∈ Finset.range N, Real.exp ((t : ℝ) * b i)) ↔
    ∃ i, 0 < b i := by
  constructor
  · rintro ⟨N, t, h⟩
    by_contra! hn
    apply h.not_ge
    calc
      _ ≤ ∑ _i ∈ Finset.range N, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hn i))
      _ = N := by simp
  · rintro ⟨i, hi⟩
    obtain ⟨t, ht⟩ := exists_nat_gt (((i + 1 : ℕ) : ℝ) / b i)
    refine ⟨i + 1, t, ?_⟩
    have hh := (div_lt_iff₀ hi).mp ht
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (f := fun j => Real.exp ((t : ℝ) * b j)) (fun _ _ => (Real.exp_pos _).le)
      (Finset.mem_range.mpr (Nat.lt_succ_self i)))
    exact (hh.trans (lt_add_one _)).trans_le (Real.add_one_le_exp _)

private theorem recover (a : ℕ → Config n) (ha : DenseRange a) (p : Coeff D) :
    (∃ x : Config n, 0 < separation x ∧ energy p x = 0) ↔
      ∃ m : ℕ, ∀ k : ℕ, ∃ N t : ℕ, (N : ℝ) < score a m k N t p := by
  let b (m k : ℕ) (x : Config n) :=
    (m : ℝ) * separation x - (k : ℝ) * energy p x - 1
  have cont (m k : ℕ) : Continuous (b m k) :=
    ((continuous_const.mul sep_cont).sub
      (continuous_const.mul (energy_cont p))).sub continuous_const
  have test (m k : ℕ) : (∃ N t : ℕ, (N : ℝ) < score a m k N t p) ↔
      ∃ i, 0 < b m k (a i) := amplify (fun i => b m k (a i))
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / separation x)
    refine ⟨m, fun k => (test m k).mpr ?_⟩
    apply ha.exists_mem_open (s := {y | 0 < b m k y})
      (isOpen_lt continuous_const (cont m k))
    refine ⟨x, ?_⟩
    change 0 < b m k x
    simpa [b, he, sub_pos] using (div_lt_iff₀ hx).mp hm
  · rintro ⟨m, hm⟩
    let F (k : ℕ) := {x : Config n | 0 ≤ b m k x}
    have closed (k : ℕ) : IsClosed (F k) := isClosed_le continuous_const (cont m k)
    have mono (k : ℕ) : F (k + 1) ⊆ F k := by
      intro x hx
      change 0 ≤ b m (k+1) x at hx
      change 0 ≤ b m k x
      unfold b at hx ⊢
      push_cast at hx
      linarith [energy_nonneg p x]
    have inhabitedF (k : ℕ) : (F k).Nonempty := by
      obtain ⟨i, hi⟩ := (test m k).mp (hm k)
      exact ⟨a i, hi.le⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      F mono inhabitedF (closed 0).isCompact closed
    have h (k : ℕ) : 0 ≤ (m : ℝ) * separation x - (k : ℝ) * energy p x - 1 :=
      mem_iInter.mp hx k
    refine ⟨x, ?_, ?_⟩
    · by_contra! hn
      have hz := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) m) hn
      have h0 := h 0
      rw [Nat.cast_zero] at h0
      linarith
    · by_contra hn
      have hp := lt_of_le_of_ne (energy_nonneg p x) (Ne.symm hn)
      obtain ⟨k, hk⟩ := exists_nat_gt ((m : ℝ) * separation x / energy p x)
      linarith [(div_lt_iff₀ hp).mp hk, h k]

end CrossingProof

open CrossingProof in
theorem OMA.solution : type_of% @OMA.S_mo_199855_c2.main := by
  intro D n a ha
  refine ⟨analytic_score a, fun p => ?_⟩
  exact (counting p).trans (recover a ha p)
