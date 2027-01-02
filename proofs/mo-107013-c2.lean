import OMAStatements.S_mo_107013_c2

open OMA.S_mo_107013_c2 MeasureTheory Filter
open scoped Topology
noncomputable section
namespace BirthDeath

lemma bp (i : ℕ) : 0 < birth i := by unfold birth; positivity
lemma dn (i : ℕ) : 0 ≤ death i := by unfold death; positivity
lemma dp (i : ℕ) : 0 < death (i+1) := by unfold death; positivity
lemma dz : death 0 = 0 := by norm_num [death]
lemma total (i : ℕ) : birth i + death i = 1 := by
  unfold birth death
  field_simp
  ring

lemma recL (i : ℕ) (y : ℝ) :
    (i + 1 : ℝ) * leg (i+1) y =
    (2*i+1 : ℝ) * y * leg i y - i * leg (i-1) y := by
  cases i with
  | zero => simp [leg]
  | succ i =>
    rw [leg]
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    field_simp
    ring

lemma stepL (i : ℕ) (y : ℝ) :
    y * leg i y = birth i * leg (i+1) y + death i * leg (i-1) y := by
  unfold birth death
  field_simp
  linear_combination -(recL i y)

lemma rates : KM (fun i x => leg i (1-x)) birth death := by
  refine ⟨by funext; simp [leg], dz, bp, dp, ?_⟩
  intro i x
  linear_combination -(stepL i (1-x)) - leg i (1-x) * total i

/-- 同时递推相邻两项的导数。 -/
lemma derivPair (n : ℕ) (x : ℝ) :
    ∃ u v : ℝ, HasDerivAt (leg n) u x ∧ HasDerivAt (leg (n+1)) v x ∧
      v = (n+1 : ℝ) * leg n x + x*u ∧ x*v - u = (n+1 : ℝ) * leg (n+1) x := by
  induction n with
  | zero =>
    refine ⟨0, 1, ?_, ?_, ?_, ?_⟩
    · simpa only [show leg 0 = fun _ => 1 by funext; simp [leg]] using
        (hasDerivAt_const x (1 : ℝ))
    · simpa only [show leg 1 = fun t => t by funext; simp [leg]] using hasDerivAt_id' x
    · simp [leg]
    · simp [leg]
  | succ n ih =>
    obtain ⟨u, v, hu, hv, h, e⟩ := ih
    let w := (n + 2 : ℝ) * leg (n+1) x + x*v
    refine ⟨v, w, hv, ?_, by dsimp [w]; push_cast; ring, ?_⟩
    · have hd := ((((hasDerivAt_id' x).mul hv).const_mul (2*(n+1 : ℝ)+1)).sub
        (hu.const_mul (n+1 : ℝ))).div_const (n+2 : ℝ)
      rw [show leg (n+2) = fun t =>
          ((2*(n+1 : ℝ)+1) * t * leg (n+1) t - (n+1 : ℝ) * leg n t) / (n+2 : ℝ)
          by funext; rw [leg]]
      convert! hd using 1
      · funext t; simp only [Pi.sub_apply, Pi.mul_apply, mul_assoc]
      · dsimp [w]
        field_simp
        linear_combination -(n+1 : ℝ) * e
    · have r := recL (n+1) x
      rw [Nat.add_sub_cancel] at r
      dsimp [w]
      push_cast at r ⊢
      linear_combination x * e - h - r

lemma cont (i : ℕ) : Continuous (leg i) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨_, _, h, _⟩ := derivPair i x
  exact h.continuousAt

lemma endpoint (n : ℕ) (x : ℝ) (hx : x*x = 1) : x * leg (n+1) x = leg n x := by
  induction n with
  | zero => simpa [leg] using hx
  | succ n ih =>
    have r := recL (n+1) x
    rw [Nat.add_sub_cancel] at r
    push_cast at r
    apply mul_left_cancel₀ (show (n+1 : ℝ)+1 ≠ 0 by positivity)
    linear_combination x * r + (n+1 : ℝ) * x * ih + ((n : ℝ)+2) * leg (n+1) x * hx

lemma meanZero (n : ℕ) : (∫ x in (-1 : ℝ)..1, leg (n+1) x) = 0 := by
  have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt
      (fun y => y * leg (n+1) y - leg n y) (((n:ℝ)+2) * leg (n+1) x) x := by
    intro x _
    obtain ⟨u,v,hu,hv,_,e⟩ := derivPair n x
    convert! ((hasDerivAt_id' x).mul hv).sub hu using 1
    linear_combination -e
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun x => ((n:ℝ)+2) * leg (n+1) x) hd
    ((continuous_const.mul (cont _)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, endpoint n 1 (by norm_num),
    endpoint n (-1) (by norm_num), sub_self, sub_self, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

def moment (k m n : ℕ) : ℝ := ∫ y in (-1 : ℝ)..1, y^k * (leg m y * leg n y)

lemma next (k m n : ℕ) : moment (k+1) m n =
    birth m * moment k (m+1) n + death m * moment k (m-1) n := by
  have hn := cont n
  have hp := cont (m+1)
  have hm := cont (m-1)
  unfold moment
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_congr
    intro y _
    simp only [pow_succ]
    linear_combination y^k * leg n y * stepL m y
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma symmM (k m n : ℕ) : moment k m n = moment k n m := by
  unfold moment
  simp only [mul_comm (leg m _) (leg n _)]

lemma balance (m n : ℕ) :
    birth m * moment 0 (m+1) n + death m * moment 0 (m-1) n =
    birth n * moment 0 (n+1) m + death n * moment 0 (n-1) m := by
  rw [← next, ← next, symmM]

lemma ortho (m n : ℕ) (h : m < n) : moment 0 m n = 0 := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    cases m with
    | zero =>
      cases n with
      | zero => omega
      | succ n => simpa [moment, leg] using meanZero n
    | succ m =>
      have e := balance m n
      rw [ih (m-1) (by omega) n (by omega), symmM 0 (n+1), symmM 0 (n-1),
          ih m (by omega) (n+1) (by omega), ih m (by omega) (n-1) (by omega)] at e
      apply (mul_eq_zero.mp (show birth m * moment 0 (m+1) n = 0 by linarith)).resolve_left
      exact (bp m).ne'

lemma square (n : ℕ) : moment 0 n n = 2 / (2*n+1 : ℝ) := by
  induction n with
  | zero => norm_num [moment, leg]
  | succ n ih =>
    have e := balance n (n+1)
    rw [ortho (n-1) (n+1) (by omega), symmM 0 (n+1+1), ortho n (n+1+1) (by omega),
      Nat.add_sub_cancel, ih, mul_zero, mul_zero, add_zero, zero_add] at e
    apply mul_left_cancel₀ (bp n).ne'
    rw [e]
    unfold birth death
    push_cast
    field_simp

lemma spectral (k m n : ℕ) : walk k m n = ((2*n+1 : ℝ)/2) * moment k m n := by
  induction k generalizing m with
  | zero =>
    rw [walk]
    rcases lt_trichotomy m n with h|h|h
    · rw [if_neg h.ne, ortho m n h, mul_zero]
    · subst m
      rw [if_pos rfl, square]
      field_simp
    · rw [if_neg h.ne', symmM, ortho n m h, mul_zero]
  | succ k ih => rw [walk, ih, ih, next]; ring

lemma mass (k m : ℕ) : HasSum (walk k m) 1 := by
  induction k generalizing m with
  | zero =>
    rw [show walk 0 m = (fun n => if n = m then (1:ℝ) else 0) by
      funext n; simp only [walk, eq_comm (a := m) (b := n)]]
    exact hasSum_ite_eq m (1:ℝ)
  | succ k ih =>
    have h := ((ih (m+1)).mul_left (birth m)).add ((ih (m-1)).mul_left (death m))
    rw [mul_one, mul_one, total] at h
    exact h

lemma nonneg (k m n : ℕ) : 0 ≤ walk k m n := by
  induction k generalizing m with
  | zero => rw [walk]; split <;> norm_num
  | succ k ih =>
    rw [walk]
    exact add_nonneg (mul_nonneg (bp _).le (ih _)) (mul_nonneg (dn _) (ih _))

def pois (t : ℝ) (k : ℕ) := Real.exp (-t) * (t^k / k.factorial)

lemma expSum (x : ℝ) : HasSum (fun k : ℕ => x^k / k.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

lemma poisSum (t : ℝ) : HasSum (pois t) 1 := by
  have h := (expSum t).mul_left (Real.exp (-t))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h

lemma poisNonneg {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : 0 ≤ pois t k := by
  unfold pois
  positivity

lemma stochastic {t : ℝ} (ht : 0 ≤ t) (m : ℕ) : HasSum (transition t m) 1 := by
  let f := fun k n => pois t k * walk k m n
  have hs (k : ℕ) : HasSum (f k) (pois t k) := by
    simpa only [mul_one] using (mass k m).mul_left (pois t k)
  have h : Summable (Function.uncurry f) := by
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (poisNonneg ht p.1)
      (nonneg p.1 m p.2))).mpr ⟨fun k => (hs k).summable, ?_⟩
    change Summable (fun k => ∑' n, f k n)
    simp_rw [fun k => (hs k).tsum_eq]
    exact (poisSum t).summable
  have hx : (∑' n, ∑' k, f k n) = 1 := by
    rw [Summable.tsum_comm h]
    simp_rw [fun k => (hs k).tsum_eq]
    exact (poisSum t).tsum_eq
  rw [← hx]
  exact h.prod_symm.prod.hasSum

lemma poissonIntegral {t : ℝ} (ht : 0 ≤ t) (g : ℝ → ℝ) (hg : Continuous g) :
    HasSum (fun k => pois t k * ∫ y in (-1 : ℝ)..1, y^k * g y)
      (∫ y in (-1 : ℝ)..1, Real.exp (-t * (1-y)) * g y) := by
  let F := fun k (y : ℝ) => pois t k * (y^k * g y)
  have hid : (fun k => pois t k * ∫ y in (-1 : ℝ)..1, y^k * g y) =
      fun k => ∫ y in (-1 : ℝ)..1, F k y := by
    funext k
    unfold F
    rw [intervalIntegral.integral_const_mul]
  rw [hid]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (F := F)
    (fun k y => pois t k * ‖g y‖) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
  · exact (show Continuous (F k) from continuous_const.mul
      ((continuous_id.pow k).mul hg)).aestronglyMeasurable
  · filter_upwards with y hy
    have hy' := Set.uIoc_subset_uIcc hy
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hy'
    have hy1 : ‖y‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; exact hy'
    unfold F
    rw [norm_mul, Real.norm_of_nonneg (poisNonneg ht k), norm_mul, norm_pow]
    apply mul_le_mul_of_nonneg_left _ (poisNonneg ht k)
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy1)
  · exact ae_of_all _ fun y _ => ((poisSum t).mul_right ‖g y‖).summable
  · simp_rw [fun y => ((poisSum t).mul_right ‖g y‖).tsum_eq, one_mul]
    exact hg.norm.intervalIntegrable _ _
  · filter_upwards with y
    intro _
    have h := ((expSum (t*y)).mul_left (Real.exp (-t))).mul_right (g y)
    rw [← Real.exp_add, show -t + t*y = -t*(1-y) by ring] at h
    convert! h using 1
    funext k
    dsimp [F, pois]
    rw [mul_pow]
    ring

lemma kernel {t : ℝ} (ht : 0 ≤ t) (m n : ℕ) :
    0 ≤ transition t m n ∧ transition t m n = ((2*n+1 : ℝ)/2) *
      ∫ y in (-1 : ℝ)..1, Real.exp (-t*(1-y)) * (leg m y * leg n y) := by
  refine ⟨tsum_nonneg (fun k => mul_nonneg (poisNonneg ht k) (nonneg k m n)), ?_⟩
  rw [← ((poissonIntegral ht (fun y => leg m y * leg n y) ((cont m).mul (cont n))).mul_left ((2*n+1 : ℝ)/2)).tsum_eq]
  apply tsum_congr
  intro k
  change pois t k * walk k m n = _
  rw [spectral, moment]
  ring

/- 首次到达 N 即被吸收，统计未被吸收且终点为 0 的格路。 -/
def cut (N : ℕ) : ℕ → ℕ → ℝ
  | 0, i => if i < N then walk 0 i 0 else 0
  | k+1, i => if i < N then
      birth i * cut N k (i+1) + death i * cut N k (i-1) else 0

lemma cutBound (N k i : ℕ) : 0 ≤ cut N k i ∧ cut N k i ≤ 1 := by
  induction k generalizing i with
  | zero => simp only [cut, walk]; split_ifs <;> norm_num
  | succ k ih =>
    rw [cut]
    split
    · exact ⟨add_nonneg (mul_nonneg (bp i).le (ih _).1) (mul_nonneg (dn i) (ih _).1),
        (add_le_add (mul_le_of_le_one_right (bp i).le (ih _).2)
          (mul_le_of_le_one_right (dn i) (ih _).2)).trans_eq (total i)⟩
    · norm_num

lemma cutStable (N k i : ℕ) (h : i + k < N) : cut N k i = walk k i 0 := by
  induction k generalizing i with
  | zero => rw [cut, if_pos (by omega)]
  | succ k ih =>
    rw [cut, if_pos (by omega), ih (i+1) (by omega), ih (i-1) (by omega), walk]

def green (z : ℝ) (N i : ℕ) := ∑' k : ℕ, z^k * cut N k i

section Fraction
variable {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1)
include hz hz'

lemma greenSum (N i : ℕ) : HasSum (fun k : ℕ => z^k * cut N k i) (green z N i) := by
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg hz _) (cutBound N k i).1)
    (fun k => mul_le_of_le_one_right (pow_nonneg hz _) (cutBound N k i).2)
    (summable_geometric_of_lt_one hz hz')

lemma greenStep (N i : ℕ) (hi : i < N) :
    green z N i = walk 0 i 0 +
      z * (birth i * green z N (i+1) + death i * green z N (i-1)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (greenSum hz hz' N i)
  simp only [Finset.sum_range_one, pow_zero, one_mul, cut, if_pos hi, pow_succ] at h
  have h' := (((greenSum hz hz' N (i+1)).mul_left (birth i)).add
    ((greenSum hz hz' N (i-1)).mul_left (death i))).mul_left z
  have e : green z N i - walk 0 i 0 =
      z * (birth i * green z N (i+1) + death i * green z N (i-1)) := by
    apply h.unique
    convert! h' using 1
    funext k
    ring
  linarith

lemma denom (h i : ℕ) :
    death i < 1 - z^2 * birth i * death (i+1) * frac z h (i+1) := by
  induction h generalizing i with
  | zero =>
    rw [frac]
    linarith [total i, bp i]
  | succ h ih =>
    have he : death (i+1) * frac z (h+1) (i+1) < 1 := by
      rw [frac, ← mul_div_assoc, mul_one, div_lt_one ((dp i).trans (ih (i+1)))]
      exact ih (i+1)
    have hz2 : z^2 < 1 := by nlinarith
    have ha := mul_le_of_le_one_right (mul_nonneg (sq_nonneg z) (bp i).le) he.le
    have hb := mul_lt_of_lt_one_left (bp i) hz2
    linarith [total i]

lemma greenFrac (N h i : ℕ) (hi : i + h = N) :
    green z N i = (walk 0 i 0 + z * death i * green z N (i-1)) * frac z h i := by
  induction h generalizing i with
  | zero =>
    rw [frac, mul_zero]
    unfold green
    rw [show (fun k : ℕ => z^k * cut N k i) = (fun _ => (0:ℝ)) by
      funext k; cases k <;> rw [cut, if_neg (by omega), mul_zero]]
    simp
  | succ h ih =>
    have e := greenStep hz hz' N i (by omega)
    rw [ih (i+1) (by omega), Nat.add_sub_cancel, show walk 0 (i+1) 0 = 0 by simp [walk]] at e
    rw [frac, ← mul_div_assoc, mul_one]
    apply (eq_div_iff ((dn i).trans_lt (denom hz hz' h i)).ne').mpr
    linear_combination e

lemma continued :
    Tendsto (fun h => frac z h 0) atTop (𝓝 (∑' k : ℕ, z^k * walk k 0 0)) := by
  have e : (fun h => frac z h 0) = fun h => green z h 0 := by
    funext h
    rw [greenFrac hz hz' h h 0 (by omega), dz, walk]
    simp
  rw [e]
  unfold green
  refine tendsto_tsum_of_dominated_convergence (summable_geometric_of_lt_one hz hz') ?_ ?_
  · intro k
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop k] with N hN
    rw [cutStable N k 0 (by omega)]
  · filter_upwards with N k
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hz _) (cutBound N k 0).1)]
    exact mul_le_of_le_one_right (pow_nonneg hz k) (cutBound N k 0).2
end Fraction

/- 对非正的谱参数，反射边界与递推强制 Q_i 正且关于 i 单调。 -/
lemma kmPositive {Q : ℕ → ℝ → ℝ} {b d : ℕ → ℝ} (h : KM Q b d)
    (i : ℕ) (x : ℝ) (hx : x ≤ 0) : 0 < Q i x ∧ Q (i-1) x ≤ Q i x := by
  obtain ⟨h0, hd, hb, hp, hr⟩ := h
  induction i with
  | zero => simp [h0]
  | succ i ih =>
    have hi : 0 ≤ d i := by
      cases i with
      | zero => exact hd.ge
      | succ j => exact (hp j).le
    have e : Q i x ≤ Q (i+1) x := by
      apply le_of_mul_le_mul_left _ (hb i)
      linarith [hr i x, mul_le_mul_of_nonneg_left ih.2 hi,
        mul_nonpos_of_nonpos_of_nonneg hx ih.1.le]
    exact ⟨ih.1.trans_le e, by simpa using e⟩

lemma hermLarge (i : ℕ) (y : ℝ) (h : (i:ℝ)+1 ≤ y) :
    0 < herm i y ∧ herm i y ≤ herm (i+1) y := by
  induction i with
  | zero => simpa [herm] using h
  | succ i ih =>
    push_cast at h
    obtain ⟨hp, he⟩ := ih (by linarith)
    refine ⟨hp.trans_le he, ?_⟩
    rw [herm]
    nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ (i:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_right h (hp.trans_le he).le]

lemma hermObstruction (a : ℝ) (ha : ∀ i, 0 < herm i a) : False := by
  have h : 0 < a := by simpa [herm] using ha 1
  obtain ⟨n, hn⟩ := exists_nat_gt (a^2)
  have e : herm (n+1) a ≤ a * herm n a := by
    cases n with
    | zero => simp [herm]
    | succ n =>
      rw [herm]
      exact sub_le_self _ (mul_nonneg (by positivity) (ha _).le)
  have he := ha (n+2)
  rw [herm] at he
  nlinarith [mul_le_mul_of_nonneg_left e h.le,
    mul_lt_mul_of_pos_right hn (ha n), ha n]

lemma hermImpossible (a s : ℝ) (c b d : ℕ → ℝ) (hs : 0 < s)
    (h : KM (fun i x => c i * herm i (a - s*x)) b d) : False := by
  apply hermObstruction a
  intro i
  let y := max a ((i:ℝ)+1)
  have hy : 0 < herm i y := (hermLarge i y (le_max_right _ _)).1
  have hx : (a-y)/s ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (le_max_left _ _)) hs.le
  have he := (kmPositive h i _ hx).1
  change 0 < c i * herm i (a - s * ((a-y)/s)) at he
  rw [show a - s * ((a-y)/s) = y by field_simp; ring] at he
  have hc := pos_of_mul_pos_left he hy.le
  have h0 := (kmPositive h i 0 le_rfl).1
  simp only [mul_zero, sub_zero] at h0
  exact pos_of_mul_pos_right h0 hc.le

lemma parity (i : ℕ) (y : ℝ) : herm i (-y) = (-1:ℝ)^i * herm i y := by
  induction i using Nat.twoStepInduction with
  | zero => simp [herm]
  | one => simp [herm]
  | more i h k =>
    rw [herm, h, k, show herm (i+2) y = y * herm (i+1) y -
        ((i:ℝ)+1) * herm i y by rw [herm], pow_succ, pow_succ]
    ring

lemma noHerm : ¬ ∃ (a s : ℝ) (c b d : ℕ → ℝ), s ≠ 0 ∧
    KM (fun i x => c i * herm i (a - s*x)) b d := by
  rintro ⟨a,s,c,b,d,hs,h⟩
  rcases hs.lt_or_gt with hn|hp
  · apply hermImpossible (-a) (-s) (fun i => c i * (-1:ℝ)^i) b d (by linarith)
    have e : (fun i x => c i * (-1:ℝ)^i * herm i (-a - -s*x)) =
        (fun i x => c i * herm i (a - s*x)) := by
      funext i x
      rw [mul_assoc, ← parity, show -(-a - -s*x) = a - s*x by ring]
    rw [e]
    exact h
  · exact hermImpossible a s c b d hp h

/- 将 t 时刻的谱密度再乘以 y^k，对应先走 k 步，再运行 t 个时间单位。 -/
def shifted (t : ℝ) (k m n : ℕ) : ℝ :=
  ((2*n+1 : ℝ)/2) * ∫ y in (-1 : ℝ)..1,
    y^k * (Real.exp (-t*(1-y)) * (leg m y * leg n y))

lemma shiftedZero {t : ℝ} (ht : 0 ≤ t) (m n : ℕ) :
    shifted t 0 m n = transition t m n := by
  rw [(kernel ht m n).2]
  simp [shifted]

lemma initial (m n : ℕ) : transition 0 m n = if m = n then 1 else 0 := by
  have e := spectral 0 m n
  rw [walk] at e
  rw [e, (kernel le_rfl m n).2]
  simp [moment]

lemma shiftStep (t : ℝ) (k m n : ℕ) : shifted t (k+1) m n =
    birth m * shifted t k (m+1) n + death m * shifted t k (m-1) n := by
  have hn := cont n
  have hp := cont (m+1)
  have hm := cont (m-1)
  unfold shifted
  rw [mul_left_comm (birth m), mul_left_comm (death m), ← mul_add]
  congr 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_congr
    intro y _
    simp only [pow_succ]
    linear_combination y^k * Real.exp (-t*(1-y)) * leg n y * stepL m y
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma walkThen {t : ℝ} (ht : 0 ≤ t) (k m n : ℕ) :
    HasSum (fun i => walk k m i * transition t i n) (shifted t k m n) := by
  induction k generalizing m with
  | zero =>
    rw [shiftedZero ht]
    convert! hasSum_ite_eq m (transition t m n) using 1
    funext i
    by_cases h : i = m
    · subst i; simp [walk]
    · simp [walk, h, Ne.symm h]
  | succ k ih =>
    rw [shiftStep]
    convert! ((ih (m+1)).mul_left (birth m)).add ((ih (m-1)).mul_left (death m)) using 1
    funext i
    rw [walk]
    ring

lemma shiftSum {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (m n : ℕ) :
    HasSum (fun k => pois s k * shifted t k m n) (transition (s+t) m n) := by
  have hn := cont n
  have hm := cont m
  rw [(kernel (add_nonneg hs ht) m n).2]
  have h := (poissonIntegral hs (fun y => Real.exp (-t*(1-y)) * (leg m y * leg n y))
    (by fun_prop)).mul_left ((2*n+1 : ℝ)/2)
  convert! h using 1
  · funext k
    unfold shifted
    ring
  · congr 1
    apply intervalIntegral.integral_congr
    intro y _
    simp only [← mul_assoc, ← Real.exp_add]
    ring_nf

lemma compose {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (m n : ℕ) :
    HasSum (fun i => transition s m i * transition t i n) (transition (s+t) m n) := by
  let f := fun k i => pois s k * (walk k m i * transition t i n)
  have hf (k : ℕ) : HasSum (f k) (pois s k * shifted t k m n) :=
    (walkThen ht k m n).mul_left (pois s k)
  have h : Summable (Function.uncurry f) := by
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (poisNonneg hs p.1)
      (mul_nonneg (nonneg p.1 m p.2) (kernel ht p.2 n).1))).mpr ⟨fun k => (hf k).summable, ?_⟩
    change Summable (fun k => ∑' i, f k i)
    simp_rw [fun k => (hf k).tsum_eq]
    exact (shiftSum hs ht m n).summable
  have hx : (∑' i, ∑' k, f k i) = transition (s+t) m n := by
    rw [Summable.tsum_comm h]
    simp_rw [fun k => (hf k).tsum_eq]
    exact (shiftSum hs ht m n).tsum_eq
  rw [← hx]
  have e : (fun i => transition s m i * transition t i n) = fun i => ∑' k, f k i := by
    funext i
    unfold transition
    rw [← tsum_mul_right]
    apply tsum_congr
    intro k
    exact mul_assoc _ _ _
  rw [e]
  exact h.prod_symm.prod.hasSum

lemma expDeriv {t : ℝ} (ht : 0 ≤ t) (g : ℝ → ℝ) (hg : Continuous g) :
    HasDerivAt (fun u => ∫ y in (-1 : ℝ)..1, Real.exp (-u*(1-y)) * g y)
      (∫ y in (-1 : ℝ)..1, (y-1) * (Real.exp (-t*(1-y)) * g y)) t := by
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u y => Real.exp (-u*(1-y)) * g y)
    (F' := fun u y => (y-1) * (Real.exp (-u*(1-y)) * g y))
    (bound := fun y => ‖y-1‖ * (Real.exp (1-y) * ‖g y‖))
    (Ioi_mem_nhds (show -1 < t by linarith)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards with u
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards with y hy u hu
    have he := Set.uIoc_subset_uIcc hy
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at he
    have hu' : -u ≤ 1 := by change -1 < u at hu; linarith
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_of_le_one_left (sub_nonneg.mpr he.2) hu'))
      (norm_nonneg _)) (norm_nonneg _)
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · filter_upwards with y _ u _
    convert! (((hasDerivAt_id' u).neg.mul_const (1-y)).exp.mul_const (g y)) using 1
    simp only [Pi.neg_apply]
    ring

lemma backward {t : ℝ} (ht : 0 ≤ t) (m n : ℕ) :
    HasDerivWithinAt (fun u => transition u m n)
      (birth m * (transition t (m+1) n - transition t m n) +
        death m * (transition t (m-1) n - transition t m n)) (Set.Ici 0) t := by
  have hn := cont n
  have hm := cont m
  have h := (expDeriv ht (fun y => leg m y * leg n y)
    ((cont m).mul (cont n))).const_mul ((2*n+1 : ℝ)/2)
  have e : birth m * (transition t (m+1) n - transition t m n) +
      death m * (transition t (m-1) n - transition t m n) =
      shifted t 1 m n - shifted t 0 m n := by
    rw [shiftStep, shiftedZero ht, shiftedZero ht, shiftedZero ht]
    linear_combination -transition t m n * total m
  rw [e]
  apply HasDerivWithinAt.congr_deriv
    (h.hasDerivWithinAt.congr_of_mem (fun u hu => (kernel hu m n).2) ht)
  unfold shifted
  rw [← mul_sub, ← intervalIntegral.integral_sub]
  · congr 1
    apply intervalIntegral.integral_congr
    intro y _
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

end BirthDeath
open BirthDeath

theorem OMA.solution : type_of% @OMA.S_mo_107013_c2.main :=
  ⟨rates, total, mass, spectral, fun _ ht m => ⟨stochastic ht m, kernel ht m⟩,
    initial, fun _ _ hs ht => compose hs ht, fun _ ht => backward ht,
    fun _ hz hz' => continued hz hz', noHerm⟩
