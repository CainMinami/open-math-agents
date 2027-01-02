import OMAStatements.S_mo_97152_c2

open OMA.S_mo_97152_c2
open FormalMultilinearSeries (ofScalars ofScalars_sum_eq ofScalars_norm radius_eq_top_of_summable_norm)

namespace SymbolicPositivity

private lemma radius_top (a : Recurrence) (k : ℕ) :
    (ofScalars ℝ (coeff a k)).radius = ⊤ := by
  apply radius_eq_top_of_summable_norm
  intro r
  apply Summable.of_nonneg_of_le _ _ (Real.summable_pow_div_factorial (r : ℝ))
  · intro n
    positivity
  · intro n
    rw [ofScalars_norm]
    unfold coeff
    split
    · rw [norm_zero, zero_mul]
      positivity
    · rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv, mul_comm]

private lemma sum_eq (a : Recurrence) (k : ℕ) :
    (ofScalars ℝ (coeff a k)).sum = egf a k := by
  funext x
  exact ofScalars_sum_eq (coeff a k) x

private lemma egf_analytic (a : Recurrence) (k : ℕ) (x : ℝ) :
    AnalyticAt ℝ (egf a k) x := by
  rw [← sum_eq]
  exact ((ofScalars ℝ (coeff a k)).hasFPowerSeriesOnBall
    (by rw [radius_top]; exact ENNReal.zero_lt_top)).analyticAt_of_mem
      (by rw [radius_top]; simp)

private lemma coeff_shift (a : Recurrence) (k n : ℕ) :
    (n + 1) • coeff a k (n + 1) = coeff a (k + 1) n := by
  unfold coeff
  rw [show n + 1 + k = n + (k + 1) by omega]
  split
  · simp
  · rw [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
    have h : (n + 1 : ℕ) ≠ 0 := by omega
    have h' : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ h', one_mul]

private lemma egf_deriv (a : Recurrence) (k : ℕ) (x : ℝ) :
    HasDerivAt (egf a k) (egf a (k+1) x) x := by
  let p := ofScalars ℝ (coeff a k)
  have hp : p.radius = ⊤ := radius_top a k
  have h := (p.hasFPowerSeriesOnBall (by rw [hp]; exact ENNReal.zero_lt_top)).fderiv.hasSum
    (y := x) (by rw [hp]; simp)
  rw [zero_add] at h
  have hs := h.mapL (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
  have he : deriv p.sum x = egf a (k+1) x := by
    change (fderiv ℝ p.sum x) 1 = _
    refine hs.tsum_eq.symm.trans (tsum_congr fun n => ?_)
    simp only [ContinuousLinearMap.apply_apply, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      smul_apply, FormalMultilinearSeries.derivSeries_coeff_one,
      p, FormalMultilinearSeries.coeff_ofScalars, coeff_shift, smul_eq_mul]
    exact mul_comm _ _
  dsimp only [p] at he
  rw [sum_eq] at he
  rw [← he]
  exact (egf_analytic a k x).differentiableAt.hasDerivAt

private lemma analytic (e : Formula) (x : ℝ) : AnalyticAt ℝ e.val x := by
  induction e with
  | X => exact analyticAt_id
  | rat q => exact analyticAt_const
  | add u v hu hv => exact hu.add hv
  | mul u v hu hv => exact hu.mul hv
  | neg u hu => exact hu.neg
  | sin u hu => exact Real.analyticAt_sin.comp hu
  | cos u hu => exact Real.analyticAt_cos.comp hu
  | exp u hu => exact hu.rexp'
  | series a k => exact egf_analytic a k x

private lemma diff_correct (e : Formula) (x : ℝ) :
    HasDerivAt e.val (e.diff.val x) x := by
  induction e with
  | X => simpa [Formula.diff, Formula.val] using hasDerivAt_id' x
  | rat q => simpa [Formula.diff, Formula.val] using hasDerivAt_const x (q : ℝ)
  | add u v hu hv => exact hu.add hv
  | mul u v hu hv => exact hu.mul hv
  | neg u hu => exact hu.neg
  | sin u hu => exact hu.sin
  | cos u hu => exact hu.cos
  | exp u hu => exact hu.exp
  | series a k => exact egf_deriv a k x

private lemma all_diff (e : Formula) (k : ℕ) :
    iteratedDeriv k e.val = (Formula.diff^[k] e).val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext fun x => (diff_correct _ x).deriv

private lemma express {f : ℕ → ℕ} (h : Nat.Primrec f) :
    ∃ a : Recurrence, a.term = f := by
  induction h with
  | zero => exact ⟨.lit 0, rfl⟩
  | succ => exact ⟨.succ, rfl⟩
  | left => exact ⟨.left, rfl⟩
  | right => exact ⟨.right, rfl⟩
  | pair _ _ ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨.pair a b, rfl⟩
  | comp _ _ ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨.comp a b, rfl⟩
  | prec _ _ ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨.fold a b, rfl⟩

open Nat.Partrec (Code)
open Encodable Denumerable

/- 有界求值是原始递归的，故有一个固定的有限递推式。
   这里的程序只用于证明不可判定性，公式语言自身没有通用求值运算。 -/
private lemma fixed_recurrence :
    ∃ a : Recurrence, ∀ (c : Code) (n : ℕ),
      a.term (Nat.pair (encode c) n) = encode (Code.evaln n c 0) := by
  have h : Primrec (fun m : ℕ =>
      encode (Code.evaln m.unpair.2 (ofNat Code m.unpair.1) 0)) :=
    Primrec.encode.comp (Code.primrec_evaln.comp
      (((Primrec.snd.comp Primrec.unpair).pair
        ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair))).pair (Primrec.const 0)))
  obtain ⟨a, ha⟩ := express (Primrec.nat_iff.mp h)
  exact ⟨a, fun c n => by simp [ha]⟩

/- 只改变有限递推式中的一个整数常量。没有任何实参数需要由测试器估计。 -/
private def specialize (a : Recurrence) (m : ℕ) : Recurrence :=
  .comp a (.pair (.lit m) .index)

private def wave : Formula := .sin (.add .X (.rat (-1)))

private def curve (b : Recurrence) : Formula :=
  .add (.mul wave wave) (.series b 0)

/- 在正半轴上，任意一个非零系数都使级数严格为正。
   若所有系数为零，正弦平方项在区间内部的 1 处有零点。 -/
private lemma positive_iff (b : Recurrence) :
    (∀ x ∈ Set.Icc (↑(1 / 2 : ℚ) : ℝ) (↑(3 / 2 : ℚ) : ℝ),
      0 < (curve b).val x) ↔ ∃ n, b.term n ≠ 0 := by
  constructor
  · intro h
    by_contra! hz
    have h1 := h 1 (by norm_num [Set.mem_Icc])
    simp [curve, wave, Formula.val, egf, coeff, hz] at h1
  · rintro ⟨n, hn⟩ x hx
    have hx' : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    have hs : Summable (fun i => coeff b 0 i * x ^ i) := by
      have h := (ofScalars ℝ (coeff b 0)).summable
        (x := x) (by rw [radius_top]; simp)
      simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using h
    change 0 < wave.val x * wave.val x + egf b 0 x
    refine add_pos_of_nonneg_of_pos (mul_self_nonneg _) (hs.tsum_pos ?_ n ?_)
    · intro i
      unfold coeff
      split <;> positivity
    · simp only [coeff, Nat.add_zero, if_neg hn]
      positivity

private lemma hits (a : Recurrence)
    (ha : ∀ (c : Code) (n : ℕ),
      a.term (Nat.pair (encode c) n) = encode (Code.evaln n c 0)) (c : Code) :
    (∃ n, (specialize a (encode c)).term n ≠ 0) ↔ (c.eval 0).Dom := by
  simp only [specialize, Recurrence.term, id_eq, ha]
  constructor
  · rintro ⟨n, hn⟩
    cases h : Code.evaln n c 0 with
    | none => simp [h] at hn
    | some v =>
      exact (Part.dom_iff_mem.mpr ⟨v, Code.evaln_sound (Option.mem_def.mpr h)⟩)
  · intro h
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp h
    obtain ⟨n, hn⟩ := Code.evaln_complete.mp hv
    exact ⟨n, by rw [Option.mem_def.mp hn, encode_some]; exact Nat.succ_ne_zero _⟩

private lemma computable_input (a : Recurrence) :
    Computable (fun c : Code => input (1/2) (3/2) (curve (specialize a (encode c)))) := by
  have ht : Primrec (fun c : Code => (specialize a (encode c)).tree) := by
    simp only [specialize, Recurrence.tree]
    exact Primrec₂.natPair.comp (.const _) (Primrec₂.natPair.comp (.const _)
      (Primrec₂.natPair.comp (.const _) (Primrec₂.natPair.comp
        (Primrec₂.natPair.comp (.const _) Primrec.encode) (.const _))))
  have he (u : Formula) (k : ℕ) : Primrec (fun c : Code =>
      (Formula.add u (.series (specialize a (encode c)) k)).tree) := by
    simp only [Formula.tree]
    exact Primrec₂.natPair.comp (.const _) (Primrec₂.natPair.comp (.const _)
      (Primrec₂.natPair.comp (.const _) (Primrec₂.natPair.comp ht (.const _))))
  exact (Primrec₂.natPair.comp (Primrec.const (encode ((1/2 : ℚ), (3/2 : ℚ))))
    (Primrec₂.natPair.comp (he (.mul wave wave) 0) (he (Formula.mul wave wave).diff 1))).to_comp

end SymbolicPositivity

open SymbolicPositivity

theorem OMA.solution : type_of% @OMA.S_mo_97152_c2.main := by
  rintro ⟨test, ht, spec⟩
  obtain ⟨a, ha⟩ := fixed_recurrence
  apply ComputablePred.halting_problem 0
  classical
  apply Computable.computablePred
  apply (ht.comp (computable_input a)).of_eq_tot
  intro c
  let b := specialize a (Encodable.encode c)
  obtain ⟨ans, hmem, hans⟩ := spec (1/2) (3/2) (curve b) (by norm_num)
    (fun x _ => analytic _ x) (fun k x _ => congrFun (all_diff _ k) x)
  have hiff : ans = true ↔ (c.eval 0).Dom :=
    hans.trans ((positive_iff b).trans (hits a ha c))
  have heq : decide (c.eval 0).Dom = ans := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact hiff.symm
  rw [heq]
  exact hmem
