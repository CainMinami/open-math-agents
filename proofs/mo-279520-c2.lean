import OMAStatements.S_mo_279520_c2
open Filter Polynomial Real OMA.S_mo_279520_c2
open scoped Topology

noncomputable section
namespace Transfer

def arg (L x : ℝ) := log x + L - x

lemma arg_le {L x : ℝ} (h : 2 ≤ L) (hx : L ≤ x) :
    arg L x ≤ log L - (x - L) / 2 := by
  have hL : 0 < L := by linarith
  have hX : 0 < x := by linarith
  have hl := log_le_sub_one_of_pos (div_pos hX hL)
  rw [log_div hX.ne' hL.ne'] at hl
  have hq : x / L ≤ 1 + (x - L) / 2 := by
    rw [div_le_iff₀ hL]
    nlinarith
  unfold arg
  linarith

lemma root (L : ℝ) (h : 2 ≤ L) (hl : 1 < log L) :
    ∃ w, L < w ∧ w ≤ L + 2 * log L ∧ arg L w = 1 := by
  have hab : L ≤ L + 2 * log L := by linarith
  have ha : 1 < arg L L := by simpa [arg] using hl
  have hb : arg L (L + 2 * log L) ≤ 1 := by linarith [arg_le h hab]
  have hc : ContinuousOn (arg L) (Set.Icc L (L + 2 * log L)) := by
    unfold arg
    exact ((continuousOn_id.log (fun x hx => ne_of_gt (by
      change 0 < x
      linarith [hx.1]))).add continuousOn_const).sub continuousOn_id
  obtain ⟨w, hw, he⟩ := intermediate_value_Icc' hab hc (show (1 : ℝ) ∈
    Set.Icc (arg L (L + 2 * log L)) (arg L L) from ⟨hb, ha.le⟩)
  exact ⟨w, hw.1.lt_of_ne (by intro e; subst w; linarith), hw.2, he⟩

def F (A : ℕ → ℚ[X]) (m : ℕ) (L x : ℝ) :=
  x + ∑ j ∈ Finset.range (m + 1), aeval (arg L x) (A j) / x ^ j

lemma diff (A : ℕ → ℚ[X]) (h₀ : A 0 = X - 1)
    (hr : ∀ j : ℕ, derivative (A (j+1)) = derivative (A j) - C (j : ℚ) * A j)
    (L x : ℝ) (hx : 0 < x) (m : ℕ) :
    HasDerivAt (F A m L)
      (aeval (arg L x) (derivative (A (m+1))) / x^(m+1)) x := by
  have ha : HasDerivAt (arg L) (x⁻¹ - 1) x :=
    ((hasDerivAt_log hx.ne').add_const L).sub (hasDerivAt_id' x)
  induction m with
  | zero =>
    rw [hr, h₀]
    unfold F
    simpa [h₀, div_eq_mul_inv, Pi.add_def] using (hasDerivAt_id' x).add (ha.sub_const 1)
  | succ m ih =>
    have hp := ((A (m+1)).hasDerivAt_aeval (arg L x)).comp x ha
    have hd := ih.add (hp.div ((hasDerivAt_id' x).pow (m+1)) (pow_ne_zero _ hx.ne'))
    rw [hr (m+1)]
    convert hd using 1 <;> try rfl
    · ext t
      simp [F, Finset.sum_range_succ, add_assoc]
    · simp only [map_sub, map_mul, Function.comp_apply, Pi.pow_apply,
        Nat.cast_succ, map_add, map_one, map_natCast, Nat.add_sub_cancel]
      field_simp
      ring

lemma majorant (p : ℚ[X]) :
    ∃ g : ℝ → ℝ, Tendsto g atTop (𝓝 0) ∧ ∀ L y : ℝ, 0 < L → 0 ≤ y → y ≤ log L →
      |aeval y p| * (2 * log L) / L ≤ g L := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨g,hg,bg⟩ := hp
    obtain ⟨f,hf,bf⟩ := hq
    refine ⟨fun L => g L + f L, by simpa using hg.add hf, ?_⟩
    intro L y hL hy hyL
    have hl := hy.trans hyL
    rw [map_add]
    apply le_trans _ (add_le_add (bg L y hL hy hyL) (bf L y hL hy hyL))
    rw [← add_div, ← add_mul]
    gcongr
    exact abs_add_le _ _
  | monomial n a =>
    refine ⟨fun L => (|(a : ℝ)| * 2) * (log L ^ (n+1) / L), ?_, ?_⟩
    · simpa using (tendsto_pow_log_div_mul_add_atTop 1 0 (n+1) one_ne_zero).const_mul
        (|(a : ℝ)| * 2)
    intro L y hL hy hyL
    have hl := hy.trans hyL
    rw [aeval_monomial,
      abs_mul, abs_pow, abs_of_nonneg hy]
    change |(a : ℝ)| * y ^ n * _ / L ≤ _
    calc
      _ ≤ |(a : ℝ)| * log L ^ n * (2 * log L) / L := by gcongr
      _ = _ := by ring

lemma estimate (A : ℕ → ℚ[X]) (h₀ : A 0 = X - 1)
    (hr : ∀ j : ℕ, derivative (A (j+1)) = derivative (A j) - C (j : ℚ) * A j)
    (m : ℕ) {L w : ℝ} (h : 2 ≤ L) (hw : L < w)
    (hu : w ≤ L + 2 * log L) (he : arg L w = 1) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ log L ∧
      |(F A m L w - cipolla A m L) * L^m| ≤
        |aeval y (derivative (A (m+1)))| * (2 * log L) / L := by
  have hL : 0 < L := by linarith
  have hd := diff A h₀ hr L
  obtain ⟨c, hc, eq⟩ := exists_hasDerivAt_eq_slope (F A m L)
    (fun x => aeval (arg L x) (derivative (A (m+1))) / x^(m+1)) hw
    (fun x hx => (hd x (hL.trans_le hx.1) m).continuousAt.continuousWithinAt)
    (fun x hx => hd x (hL.trans hx.1) m)
  obtain ⟨lc,cw⟩ := hc
  have cp := hL.trans lc
  have hb := arg_le (show 2 ≤ c by linarith) cw.le
  have hy : 0 ≤ arg L c := by unfold arg at *; linarith
  refine ⟨arg L c, hy, by linarith [arg_le h lc.le], ?_⟩
  have base : cipolla A m L = F A m L L := by simp [F, cipolla, arg]
  rw [base, ← (eq_div_iff (sub_pos.mpr hw).ne').mp eq, abs_mul, abs_mul, abs_div,
    abs_of_pos (pow_pos cp _), abs_of_pos (sub_pos.mpr hw), abs_of_pos (pow_pos hL _)]
  calc
    _ ≤ |aeval (arg L c) (derivative (A (m+1)))| / L^(m+1) * (2 * log L) * L^m := by
      have : w - L ≤ 2 * log L := by linarith
      gcongr
    _ = _ := by rw [pow_succ]; field_simp

lemma at_one (p : ℚ[X]) : aeval (1 : ℝ) p = ((p.eval 1 : ℚ) : ℝ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [aeval_monomial, eval_monomial]

lemma endpoint (A : ℕ → ℚ[X]) (h₀ : A 0 = X - 1) (m : ℕ) {L w : ℝ}
    (he : arg L w = 1) :
    F A m L w = -(-w) - ∑ j ∈ Finset.range m,
      (((-1 : ℚ)^(j+2) * (A (j+1)).eval 1 : ℚ) : ℝ) / (-w)^(j+1) := by
  unfold F
  rw [Finset.sum_range_succ', he, h₀, map_sub, aeval_X, map_one, sub_self,
    zero_div, add_zero, neg_neg, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [at_one]
  push_cast
  rw [pow_succ (-1 : ℝ) (j+1),
    neg_eq_neg_one_mul w, mul_pow]
  rw [mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))]
  ring

end Transfer
open Transfer

theorem OMA.solution : type_of% @OMA.S_mo_279520_c2.main := by
  intro A h₀ hr hc
  let L : ℕ → ℝ := fun n => log n
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hex : ∀ n, ∃ w : ℝ, 2 ≤ L n → 1 < log (L n) →
      L n < w ∧ w ≤ L n + 2 * log (L n) ∧ arg (L n) w = 1 := by
    intro n
    by_cases h : 2 ≤ L n ∧ 1 < log (L n)
    · obtain ⟨w, hw⟩ := root (L n) h.1 h.2
      exact ⟨w, fun _ _ => hw⟩
    exact ⟨0, fun a b => (h ⟨a,b⟩).elim⟩
  choose w hw using hex
  have ev : ∀ᶠ n in atTop, 2 ≤ L n ∧ L n < w n ∧
      w n ≤ L n + 2 * log (L n) ∧ arg (L n) (w n) = 1 := by
    filter_upwards [hL.eventually (eventually_ge_atTop 2),
      (tendsto_log_atTop.comp hL).eventually (eventually_gt_atTop 1)] with n a b
    exact ⟨a, hw n a b⟩
  refine ⟨fun n => -w n, ?_, ?_⟩
  · filter_upwards [ev, eventually_gt_atTop (0 : ℕ)] with n hn hn'
    obtain ⟨a,b,_,e⟩ := hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn'
    have wp : 0 < w n := by linarith
    refine ⟨by linarith, ?_⟩
    change log (w n) + log n - w n = 1 at e
    rw [← e, sub_eq_add_neg, exp_add, exp_add, exp_log wp, exp_log hp]
    field_simp <;> ring
  intro m
  obtain ⟨g,hg,bg⟩ := majorant (derivative (A (m+1)))
  have err : Tendsto (fun n => (F A m (L n) (w n) - cipolla A m (L n)) *
      (L n)^m) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ (hg.comp hL)
    filter_upwards [ev] with n hn
    obtain ⟨a,b,c,e⟩ := hn
    obtain ⟨y,hy,hyl,bd⟩ := estimate A h₀ hr m a b c e
    exact bd.trans (bg _ _ (by linarith) hy hyl)
  have ht := (hc m).sub err
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [ev] with n hn
  rw [endpoint A h₀ m hn.2.2.2]
  unfold L
  ring
