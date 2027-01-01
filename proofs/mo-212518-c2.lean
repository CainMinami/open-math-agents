import OMAStatements.S_mo_212518_c2

open Filter Finset Polynomial Real
open scoped Topology
open OMA.S_mo_212518_c2
noncomputable section
namespace MO212518

private theorem bn (m : ℤ) (j : ℕ) : 0 ≤ binom m j := by
  unfold binom
  split <;> positivity

private theorem bp (m : ℤ) (j : ℕ) : 0 < binom m j ↔ (j : ℤ) ≤ m := by
  unfold binom
  split
  · rw [Nat.cast_pos, Nat.pos_iff_ne_zero, Nat.choose_ne_zero_iff]
    omega
  · simp only [lt_self_iff_false, false_iff]
    omega

private theorem bz {m : ℤ} {j : ℕ} (h : m < j) : binom m j = 0 :=
  le_antisymm (le_of_not_gt (fun hp => (not_le.mpr h) ((bp _ _).mp hp))) (bn _ _)

private theorem pascal (m : ℤ) (j : ℕ) :
    binom m (j+1) = binom (m-1) j + binom (m-1) (j+1) := by
  by_cases h : 0 < m
  · unfold binom
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
      show m.toNat = (m-1).toNat+1 by omega, Nat.choose_succ_succ', Nat.cast_add]
  · rw [bz (by omega), bz (by omega), bz (by omega), add_zero]

private theorem b0 (m : ℤ) : binom m 0 = if 0 ≤ m then 1 else 0 := by
  simp [binom]

/- 初始状态为 0。四条边 00, 01, 10, 11 的权重依次是 1, X², X, X。
   两个分量按末状态分类。消去末状态恰好恢复原递推。 -/
private def states : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, 0)
  | n+1 => ((states n).1 + (states n).2 * X,
      (states n).1 * X^2 + (states n).2 * X)

private theorem state_sum (P : ℕ → ℝ[X]) (h0 : P 0 = 1) (h1 : P 1 = 1 + X^2)
    (hr : ∀ n, P (n+2) = (1+X) * P (n+1) + (X^3-X) * P n) (n : ℕ) :
    P n = (states n).1 + (states n).2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h0, states]
  | one => simp [h1, states]
  | more n ih ih' =>
    rw [hr, ih', ih]
    simp only [states]
    ring

private def getC (p : ℝ[X]) (k : ℤ) : ℝ := if 0 ≤ k then p.coeff k.toNat else 0

private theorem get_add (p q : ℝ[X]) (k : ℤ) :
    getC (p+q) k = getC p k + getC q k := by
  simp only [getC, coeff_add]
  split <;> simp

private theorem get_X (p : ℝ[X]) (m : ℕ) (k : ℤ) :
    getC (p * X^m) k = getC p (k-m) := by
  simp only [getC, coeff_mul_X_pow']
  split_ifs <;> first | rfl | omega | congr 1; omega

/- d = n - k。若有 2j+1 次切换，切换共贡献 3j+2 次幂，
   其余 k-3j-2 次幂由边 11 贡献。将 00 和 11 分配到各段
   产生两个二项式因子。偶数次切换同理，零次切换在 A 中单列。 -/
private def oddTerm (d k : ℤ) (j : ℕ) : ℝ :=
  binom (d + 2*j + 1) j * binom (k - 2*j - 2) j

private def evenTerm (d k : ℤ) (j : ℕ) : ℝ :=
  binom (d + 2*j + 2) (j+1) * binom (k - 2*j - 3) j

private def A (L : ℕ) (d k : ℤ) : ℝ :=
  (if k = 0 then 1 else 0) + ∑ j ∈ range (L+1), evenTerm d k j

private def B (L : ℕ) (d k : ℤ) : ℝ := ∑ j ∈ range (L+1), oddTerm d k j

private theorem stepA (L : ℕ) (d k : ℤ) :
    A L d k = A L (d-1) k + B L d (k-1) := by
  unfold A B
  rw [add_assoc, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  unfold evenTerm oddTerm
  rw [pascal, show d + 2*j + 2 - 1 = d + 2*j + 1 by omega,
    show d-1+2*j+2 = d+2*j+1 by omega, show k-1-2*j-2 = k-2*j-3 by omega]
  ring

private theorem stepB (L : ℕ) (d k : ℤ) (hd : 1 ≤ d+k) (hk : k ≤ L) :
    B L d k = A L (d+1) (k-2) + B L d (k-1) := by
  have hz : evenTerm (d+1) (k-2) L = 0 := by
    unfold evenTerm
    rw [bz (m := k-2-2*L-3) (j := L) (by omega), mul_zero]
  have ht : oddTerm d k 0 = (if k-2 = 0 then 1 else 0) + oddTerm d (k-1) 0 := by
    simp only [oddTerm, b0, Nat.cast_zero, mul_zero, add_zero, sub_zero]
    split_ifs <;> first | omega | norm_num
  unfold A B
  rw [sum_range_succ' (oddTerm d k), sum_range_succ' (oddTerm d (k-1)),
    sum_range_succ (evenTerm _ _), hz, add_zero, ht]
  have hs : ∑ j ∈ range L, oddTerm d k (j+1) =
      (∑ j ∈ range L, evenTerm (d+1) (k-2) j) +
      ∑ j ∈ range L, oddTerm d (k-1) (j+1) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold oddTerm evenTerm
    rw [pascal (k-2*↑(j+1 : ℕ)-2) j,
      show d+1+2*j+2 = d+2*↑(j+1 : ℕ)+1 by omega,
      show k-2-2*j-3 = k-2*↑(j+1 : ℕ)-2-1 by omega,
      show k-1-2*↑(j+1 : ℕ)-2 = k-2*↑(j+1 : ℕ)-2-1 by omega]
    ring
  rw [hs]
  ring

private theorem extract (n L : ℕ) (k : ℤ) (hk : k ≤ L) :
    getC (states n).1 k = A L (n-k) k ∧ getC (states n).2 k = B L (n-k) k := by
  induction n generalizing k with
  | zero =>
    have he : ∀ j : ℕ, evenTerm (↑(0:ℕ)-k) k j = 0 := by
      intro j
      unfold evenTerm
      by_cases h : (↑(0:ℕ)-k+2*j+2 : ℤ) < ↑(j+1 : ℕ)
      · rw [bz h, zero_mul]
      · rw [bz (m := k-2*j-3) (j := j) (by omega), mul_zero]
    have ho : ∀ j : ℕ, oddTerm (↑(0:ℕ)-k) k j = 0 := by
      intro j
      unfold oddTerm
      by_cases h : (↑(0:ℕ)-k+2*j+1 : ℤ) < j
      · rw [bz h, zero_mul]
      · rw [bz (m := k-2*j-2) (j := j) (by omega), mul_zero]
    unfold A B
    simp only [he, ho, sum_const_zero, add_zero, states, getC, coeff_one, coeff_zero,
      ite_self, and_true]
    split_ifs <;> first | rfl | omega
  | succ n ih =>
    have hx (p : ℝ[X]) : getC (p*X) k = getC p (k-1) := by
      simpa using get_X p 1 k
    simp only [states, get_add, hx, get_X, Nat.cast_ofNat]
    rw [(ih k hk).1, (ih (k-1) (by omega)).2, (ih (k-2) (by omega)).1,
      stepA L (↑(n+1 : ℕ)-k) k, stepB L (↑(n+1 : ℕ)-k) k (by omega) hk,
      show (↑(n+1 : ℕ)-k-1 : ℤ) = n-k by omega,
      show (↑(n+1 : ℕ)-k : ℤ) = n-(k-1) by omega,
      show (↑n-(k-1)+1 : ℤ) = n-(k-2) by omega]
    exact ⟨rfl, rfl⟩

private theorem exact_sum (P : ℕ → ℝ[X])
    (hs : ∀ n, P n = (states n).1 + (states n).2) (n k : ℕ) (hk : 2 ≤ k) :
    (P n).coeff k = expansion binom n k := by
  have he := extract n k k le_rfl
  have h : getC (P n) k = A k (↑n-k) k + B k (↑n-k) k := by
    rw [hs, get_add, he.1, he.2]
  rw [show (P n).coeff k = getC (P n) k by simp [getC], h]
  unfold A B expansion
  rw [if_neg (by omega), zero_add, add_comm, ← sum_add_distrib]
  rfl

private theorem support (n k : ℕ) (hk : 2 ≤ k) :
    0 < expansion binom n k ↔ 2*k ≤ 3*n+1 := by
  unfold expansion
  constructor
  · contrapose!
    intro h
    apply sum_nonpos
    intro j _
    have ho : oddTerm (↑n-k) k j = 0 := by
      unfold oddTerm
      by_cases he : (↑n-k+2*j+1 : ℤ) < j
      · rw [bz he, zero_mul]
      · rw [bz (m := k-2*(j:ℤ)-2) (j := j) (by omega), mul_zero]
    have he : evenTerm (↑n-k) k j = 0 := by
      unfold evenTerm
      by_cases he : (↑n-k+2*j+2 : ℤ) < ↑(j+1 : ℕ)
      · rw [bz he, zero_mul]
      · rw [bz (m := k-2*(j:ℤ)-3) (j := j) (by omega), mul_zero]
    change oddTerm (↑n-k) k j + evenTerm (↑n-k) k j ≤ 0
    rw [ho, he, add_zero]
  · intro h
    refine sum_pos' (fun j _ => add_nonneg (mul_nonneg (bn _ _) (bn _ _))
      (mul_nonneg (bn _ _) (bn _ _))) ?_
    refine ⟨(k-2)/3, mem_range.mpr (by omega), add_pos_of_pos_of_nonneg
      (mul_pos ((bp _ _).mpr (by omega)) ((bp _ _).mpr (by omega)))
      (mul_nonneg (bn _ _) (bn _ _))⟩

/- 对任意阶乘参数同时控制相对误差。 -/
private def err (k : ℕ) : ℝ := Stirling.stirlingSeq (k.sqrt+1) / √π

private theorem err_ge (k : ℕ) : 1 ≤ err k := by
  unfold err
  rw [le_div_iff₀ (by positivity), one_mul]
  exact Stirling.sqrt_pi_le_stirlingSeq (by omega)

private theorem err_lim : Tendsto err atTop (𝓝 1) := by
  have ht : Tendsto (fun k : ℕ => k.sqrt+1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b*b)] with k hk
    exact le_trans (Nat.le_sqrt.mpr hk) (Nat.le_succ _)
  have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp ht).div_const (√π)
  rw [div_self (by positivity : √π ≠ 0)] at h
  exact h

private theorem cf_pos (k m : ℕ) : 0 < cutFact k m := by
  unfold cutFact
  split
  · positivity
  · have : 0 < m := by omega
    positivity

private theorem cf_bounds (k m : ℕ) :
    cutFact k m ≤ (m.factorial : ℝ) ∧ (m.factorial : ℝ) ≤ err k * cutFact k m := by
  unfold cutFact
  split
  · exact ⟨le_rfl, le_mul_of_one_le_left (by positivity) (err_ge _)⟩
  next h =>
    have hm : 0 < m := by omega
    have hp : 0 < √(2 * (m:ℝ)) * (m / exp 1) ^ m := by positivity
    have he : (m.factorial : ℝ) = Stirling.stirlingSeq m * (√(2 * (m:ℝ)) * (m / exp 1) ^ m) :=
      (div_mul_cancel₀ _ hp.ne').symm
    have hu : Stirling.stirlingSeq m ≤ Stirling.stirlingSeq (k.sqrt+1) := by
      have ha := Stirling.stirlingSeq'_antitone (show k.sqrt ≤ m-1 by omega)
      simpa only [Function.comp_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hm] using ha
    rw [he]
    constructor
    · rw [mul_comm _ (√π)]
      exact mul_le_mul_of_nonneg_right (Stirling.sqrt_pi_le_stirlingSeq hm.ne') hp.le
    · refine (mul_le_mul_of_nonneg_right hu hp.le).trans_eq ?_
      unfold err
      field_simp

private theorem approx_nonneg (k : ℕ) (m : ℤ) (j : ℕ) : 0 ≤ approxBinom k m j := by
  unfold approxBinom
  split
  · exact div_nonneg (cf_pos _ _).le (mul_pos (cf_pos _ _) (cf_pos _ _)).le
  · exact le_rfl

private theorem bin_bounds (k : ℕ) (m : ℤ) (j : ℕ) :
    approxBinom k m j ≤ err k ^ 2 * binom m j ∧ binom m j ≤ err k * approxBinom k m j := by
  unfold approxBinom
  split
  next h =>
    have hm : j ≤ m.toNat := by omega
    have hfac : binom m j * ((j.factorial:ℝ) * ((m.toNat-j).factorial:ℝ)) =
        (m.toNat.factorial:ℝ) := by
      rw [binom, if_pos (by omega), ← mul_assoc]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
    have hden := mul_pos (cf_pos k j) (cf_pos k (m.toNat-j))
    constructor
    · rw [div_le_iff₀ hden]
      calc
        _ ≤ (m.toNat.factorial:ℝ) := (cf_bounds k _).1
        _ = _ := hfac.symm
        _ ≤ binom m j * ((err k * cutFact k j) * (err k * cutFact k (m.toNat-j))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (cf_bounds k _).2 (cf_bounds k _).2
            (by positivity) (by have := err_ge k; have := cf_pos k j; positivity)) (bn _ _)
        _ = _ := by ring
    · rw [← mul_div_assoc, le_div_iff₀ hden]
      refine le_trans (b := binom m j * ((j.factorial:ℝ) * ((m.toNat-j).factorial:ℝ))) ?_ ?_
      · exact mul_le_mul_of_nonneg_left (mul_le_mul (cf_bounds k _).1 (cf_bounds k _).1
          (cf_pos _ _).le (by positivity)) (bn _ _)
      · rw [hfac]
        exact (cf_bounds k _).2
  next h => simp [bz (lt_of_not_ge h)]

private theorem prod_bounds (k : ℕ) (m l : ℤ) (j r : ℕ) :
    approxBinom k m j * approxBinom k l r ≤ err k ^ 4 * (binom m j * binom l r) ∧
    binom m j * binom l r ≤ err k ^ 2 * (approxBinom k m j * approxBinom k l r) := by
  have hp : 0 ≤ err k := le_trans zero_le_one (err_ge k)
  constructor
  · refine (mul_le_mul (bin_bounds k m j).1 (bin_bounds k l r).1 (approx_nonneg _ _ _)
      (mul_nonneg (sq_nonneg _) (bn _ _))).trans_eq ?_
    ring
  · refine (mul_le_mul (bin_bounds k m j).2 (bin_bounds k l r).2 (bn _ _)
      (mul_nonneg hp (approx_nonneg _ _ _))).trans_eq ?_
    ring

private theorem compare_sum (n k : ℕ) :
    leading n k ≤ err k ^ 4 * expansion binom n k ∧
    expansion binom n k ≤ err k ^ 2 * leading n k := by
  unfold leading expansion
  constructor
  · rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [mul_add]
    exact add_le_add (prod_bounds _ _ _ _ _).1 (prod_bounds _ _ _ _ _).1
  · rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [mul_add]
    exact add_le_add (prod_bounds _ _ _ _ _).2 (prod_bounds _ _ _ _ _).2

private theorem uniform_limit (P : ℕ → ℝ[X])
    (he : ∀ n k, 2 ≤ k → (P n).coeff k = expansion binom n k) :
    Tendsto (fun p : ℕ × ℕ => (P p.1).coeff p.2 / leading p.1 p.2)
      ((atTop ×ˢ atTop) ⊓ 𝓟 {p : ℕ × ℕ | 2 ≤ p.2 ∧ 2*p.2 ≤ 3*p.1 + 1}) (𝓝 1) := by
  let L := (atTop ×ˢ atTop) ⊓ 𝓟 {p : ℕ × ℕ | 2 ≤ p.2 ∧ 2*p.2 ≤ 3*p.1+1}
  have ht : Tendsto (fun p : ℕ × ℕ => err p.2) L (𝓝 1) :=
    err_lim.comp (tendsto_snd.mono_left inf_le_left)
  have hl := (ht.pow 4).inv₀ (by norm_num)
  have hu := ht.pow 2
  norm_num only [one_pow, inv_one] at hl hu
  have hL : ∀ᶠ p in L, 2 ≤ p.2 ∧ 2*p.2 ≤ 3*p.1+1 :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  have hpos (n k : ℕ) (h : 2 ≤ k ∧ 2*k ≤ 3*n+1) : 0 < leading n k := by
    have ha := (support n k h.1).mpr h.2
    exact pos_of_mul_pos_right (lt_of_lt_of_le ha (compare_sum n k).2) (sq_nonneg _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hL] with p hp
    rw [he _ _ hp.1, inv_eq_one_div, div_le_div_iff₀
      (by have : 0 < err p.2 := zero_lt_one.trans_le (err_ge _); positivity)
      (hpos _ _ hp), one_mul, mul_comm]
    exact (compare_sum _ _).1
  · filter_upwards [hL] with p hp
    rw [he _ _ hp.1, div_le_iff₀ (hpos _ _ hp)]
    exact (compare_sum _ _).2

/- 对角线上的权重。用长度为 1 或 3 的步长，按长步数 j 分组。 -/
private def w (n j : ℕ) : ℝ := binom ((n:ℤ)-2*j) j * 4^j / 2^n

private theorem w_nonneg (n j : ℕ) : 0 ≤ w n j :=
  div_nonneg (mul_nonneg (bn _ _) (by positivity)) (by positivity)

private theorem w_zero {n j : ℕ} (h : n < 3*j) : w n j = 0 := by
  unfold w
  rw [bz (by omega), zero_mul, zero_div]

private theorem w_step (n j : ℕ) :
    w (n+3) (j+1) = (w (n+2) (j+1) + w n j) / 2 := by
  unfold w
  rw [pascal, show (↑(n+3 : ℕ)-2*↑(j+1 : ℕ)-1 : ℤ) = ↑n-2*j by omega,
    show (↑(n+2 : ℕ)-2*↑(j+1 : ℕ) : ℤ) = ↑n-2*j by omega]
  simp only [pow_add, pow_one]
  field_simp
  ring

private theorem w0 (n : ℕ) : w n 0 = 1 / 2^n := by simp [w, b0]

private def avg (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), w n j * f j

private theorem avg_extend (f : ℕ → ℝ) (n L : ℕ) (h : n < L) :
    avg f n = ∑ j ∈ range L, w n j * f j := by
  apply sum_subset (range_mono (show n+1 ≤ L by omega))
  intro j _ hj
  rw [mem_range] at hj
  rw [w_zero (by omega), zero_mul]

private theorem avg_shift (f : ℕ → ℝ) (n L : ℕ) (h : n ≤ L) :
    avg f n = (∑ j ∈ range L, w n (j+1) * f (j+1)) + w n 0 * f 0 := by
  rw [avg_extend f n (L+1) (by omega), sum_range_succ']

private theorem avg_rec (f : ℕ → ℝ) (n : ℕ) :
    avg f (n+3) = (avg f (n+2) + avg (fun j => f (j+1)) n) / 2 := by
  rw [avg_shift f _ (n+3) le_rfl, avg_shift f _ (n+3) (by omega),
    avg_extend _ n (n+3) (by omega)]
  have h : (∑ j ∈ range (n+3), w (n+3) (j+1) * f (j+1)) =
      ((∑ j ∈ range (n+3), w (n+2) (j+1) * f (j+1)) +
       ∑ j ∈ range (n+3), w n j * f (j+1)) / 2 := by
    rw [← sum_add_distrib, sum_div]
    apply sum_congr rfl
    intro j _
    rw [w_step]
    ring
  rw [h, w0, w0, pow_add, pow_add]
  ring

private def mass := avg (fun _ => 1)
private def moment := avg (fun j => (j:ℝ))

private theorem mass_rec (n : ℕ) : mass (n+3) = (mass (n+2) + mass n) / 2 :=
  avg_rec _ _

private theorem moment_rec (n : ℕ) :
    moment (n+3) = (moment (n+2) + moment n + mass n) / 2 := by
  unfold moment mass
  rw [avg_rec, add_assoc]
  simp only [avg, Nat.cast_add, Nat.cast_one, mul_add, sum_add_distrib]

private theorem mass_rel (n : ℕ) : 2*mass (n+2) + mass (n+1) + mass n = 2 := by
  induction n with
  | zero => norm_num [mass, avg, sum_range_succ, w, binom, Nat.choose]
  | succ n ih =>
    rw [show n.succ+2 = n+3 by rfl, mass_rec]
    linarith

private theorem mass_error (n : ℕ) :
    |mass n - 1/2| ≤ (9/10:ℝ)^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => norm_num [mass, avg, sum_range_succ, w, binom, Nat.choose]
    | n+3 =>
      have h0 := abs_le.mp (ih n (by omega))
      have h1 := abs_le.mp (ih (n+1) (by omega))
      rw [pow_succ] at h1
      rw [pow_add, abs_le]
      have h2 := mass_rel n
      have h3 := mass_rel (n+1)
      have hp : 0 ≤ (9/10:ℝ)^n := by positivity
      constructor <;> linarith

private theorem mass_lim : Tendsto mass atTop (𝓝 (1/2)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [Real.dist_eq]; exact mass_error n)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

/- 权重的一阶矩满足同一递推的非齐次形式。 -/
private theorem moment_eq (n : ℕ) :
    56 * moment n = (19*(n:ℝ)+1)*mass n + (n+4:ℝ)*mass (n+1) -
      (6*(n:ℝ)+12)*mass (n+2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => norm_num [moment, mass, avg, sum_range_succ, w, binom, Nat.choose, show (2 : ℤ).toNat = 2 by rfl]
    | n+3 =>
      have h0 := ih n (by omega)
      have h2 := ih (n+2) (by omega)
      rw [moment_rec, mass_rec (n+2), mass_rec (n+1), mass_rec n]
      rw [mass_rec (n+1), mass_rec n] at h2
      push_cast at h2 ⊢
      linarith

private theorem mass_shift (c : ℕ) :
    Tendsto (fun n => mass (n+c)) atTop (𝓝 (1/2)) :=
  mass_lim.comp (tendsto_add_atTop_nat c)

private theorem shifted_top (b : ℝ) (hb : 0 < b) :
    Tendsto (fun n : ℕ => (n:ℝ)+b) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hb.le) tendsto_natCast_atTop_atTop

private theorem affine_lim (a c b : ℝ) (hb : 0 < b) :
    Tendsto (fun n : ℕ => (a*n+c)/((n:ℝ)+b)) atTop (𝓝 a) := by
  have h := (tendsto_const_nhds (x := c-a*b)).div_atTop (shifted_top b hb)
  have ht := h.const_add a
  rw [add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have hp : (0:ℝ) < n+b := by positivity
  field_simp
  ring

private theorem moment_lim (b : ℝ) (hb : 0 < b) :
    Tendsto (fun n : ℕ => moment n / ((n:ℝ)+b)) atTop (𝓝 (1/8)) := by
  have ht := ((((affine_lim 19 1 b hb).mul mass_lim).add
    ((affine_lim 1 4 b hb).mul (mass_shift 1))).sub
    ((affine_lim 6 12 b hb).mul (mass_shift 2))).div_const 56
  rw [show ((19:ℝ)*(1/2)+1*(1/2)-6*(1/2))/56 = 1/8 by norm_num] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have hp : (0:ℝ) < n+b := by positivity
  field_simp
  linarith [moment_eq n]

private theorem bin_shift (z : ℤ) (j : ℕ) :
    ((z : ℝ)+1)*binom z j = binom (z+1) (j+1) * ((j:ℝ)+1) := by
  by_cases hz : 0 ≤ z
  · unfold binom
    rw [if_pos hz, if_pos (by omega), show (z+1).toNat = z.toNat+1 by omega]
    have h : ((z.toNat:ℝ)+1) * (z.toNat.choose j:ℝ) =
        ((z.toNat+1).choose (j+1):ℝ) * ((j:ℝ)+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq z.toNat j
    rwa [← Int.cast_natCast, Int.toNat_of_nonneg hz] at h
  · rw [bz (by omega), bz (by omega), mul_zero, zero_mul]

private theorem w_link (n j : ℕ) :
    w n j * ((n:ℝ)+3) = 2*((j:ℝ)+1)*(w (n+3) (j+1)+w n j) := by
  have h := bin_shift ((n:ℤ)-2*j) j
  push_cast at h
  unfold w
  rw [show (↑(n+3 : ℕ)-2*↑(j+1 : ℕ) : ℤ) = ↑n-2*j+1 by omega, pow_add, pow_succ]
  simp only [pow_add]
  field_simp
  linear_combination 4 * h

/- Wallis 给出每项所需的两侧界。 -/
private def central (i : ℕ) : ℝ := ((2*i).choose i : ℝ) / 4^i

private theorem central_pos (i : ℕ) : 0 < central i := by
  have hp := Nat.choose_pos (show i ≤ 2*i by omega)
  unfold central
  positivity

private theorem wallis_id (i : ℕ) :
    Wallis.W i * (central i)^2 * (2*(i:ℝ)+1) = 1 := by
  have hf : ((2*i).factorial:ℝ) = ((2*i).choose i:ℝ) * i.factorial * i.factorial := by
    have h := Nat.add_choose_mul_factorial_mul_factorial i i
    rw [← two_mul] at h
    exact_mod_cast h.symm
  have hp := Nat.choose_pos (show i ≤ 2*i by omega)
  rw [Wallis.W_eq_factorial_ratio, central, hf,
    show (2:ℝ)^(4*i) = (4^i:ℝ)^2 by rw [pow_mul, ← pow_mul (4:ℝ) i 2, mul_comm i, pow_mul (4:ℝ)]; norm_num]
  field_simp

private theorem wallis_bounds (i : ℕ) :
    π * central i ^ 2 * i ≤ 1 ∧ 1 ≤ π * central i ^ 2 * ((i:ℝ)+1) := by
  have he := wallis_id i
  have hp : 0 < π * central i ^ 2 := by have := central_pos i; positivity
  have hq : 0 ≤ central i ^ 2 * (2*(i:ℝ)+1) := by positivity
  constructor
  · have h := Wallis.le_W i
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
    have h' := mul_le_mul_of_nonneg_right h hq
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (i:ℝ)+1 by positivity)
    linarith [congrArg (fun x : ℝ => x * (2*(i:ℝ)+2)) he]
  · have h := mul_le_mul_of_nonneg_right (Wallis.W_le i) hq
    linarith

private def scale (n : ℕ) (b : ℝ) := √(π * ((n:ℝ)+b))

/- 令 t = √(π(n+b)) C(2j+2,j+1)/4^(j+1)。由 (t-2)² ≥ 0 及
   (t-2)²(t+1) ≥ 0 可得在 t=2 处取等的两侧界。上界中的 1/(j+1)
   由 w_link 移位处理，下界只涉及 j 的一次式。 -/
private theorem weight_bounds (n j : ℕ) (b : ℝ) (hb : 0 < b) (hb' : b ≤ 3) :
    3 - 4*((j:ℝ)+2)/((n:ℝ)+b) ≤ scale n b * central (j+1) ∧
    scale n b * central (j+1) ≤ 1 + ((n:ℝ)+3)/(4*((j:ℝ)+1)) := by
  let t := scale n b * central (j+1)
  have ht : 0 ≤ t := mul_nonneg (sqrt_nonneg _) (central_pos _).le
  have ht2 : t^2 = π * central (j+1)^2 * ((n:ℝ)+b) := by
    unfold t scale
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hn : (0:ℝ) < n+b := by positivity
  have hj : (0:ℝ) < (j:ℝ)+1 := by positivity
  obtain ⟨h1,h2⟩ := wallis_bounds (j+1)
  push_cast at h1 h2
  change 3 - _ ≤ t ∧ t ≤ 1 + _
  constructor
  · have hx : (n:ℝ)+b ≤ t^2 * ((j:ℝ)+2) := by
      rw [ht2]
      linarith [mul_le_mul_of_nonneg_right h2 hn.le]
    have hts : 0 < t^2 := pos_of_mul_pos_left (hn.trans_le hx) (by positivity)
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add, le_div_iff₀ hn]
    apply le_of_mul_le_mul_left _ hts
    have hp := mul_nonneg (sq_nonneg (t-2)) (show 0 ≤ t+1 by positivity)
    linarith [mul_nonneg hp hn.le]
  · have hx : t^2 * ((j:ℝ)+1) ≤ (n:ℝ)+3 := by
      rw [ht2]
      linarith [mul_le_mul_of_nonneg_right h1 hn.le]
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith [mul_nonneg (sq_nonneg (t-2)) hj.le]

private def diag (n : ℕ) := avg (fun j => central (j+1)) n

private theorem diag_lower (n : ℕ) (b : ℝ) (hb : 0 < b) (hb' : b ≤ 3) :
    3*mass n - 4*(moment n/((n:ℝ)+b) + 2*(mass n/((n:ℝ)+b))) ≤ scale n b * diag n := by
  unfold mass moment diag avg
  simp only [sum_div, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_left (weight_bounds n j b hb hb').1 (w_nonneg n j)
  convert h using 1 <;> ring

private theorem upper_term (n j : ℕ) (b : ℝ) (hb : 0 < b) (hb' : b ≤ 3) :
    scale n b * (w n j * central (j+1)) ≤ w n j + (w (n+3) (j+1) + w n j) / 2 := by
  have h := mul_le_mul_of_nonneg_left (weight_bounds n j b hb hb').2 (w_nonneg n j)
  rw [mul_add, mul_one, ← mul_div_assoc, w_link] at h
  have hj : (0:ℝ) < (j:ℝ)+1 := by positivity
  rw [show 2*((j:ℝ)+1)*(w (n+3) (j+1)+w n j)/(4*((j:ℝ)+1)) =
      (w (n+3) (j+1) + w n j)/2 by field_simp; ring] at h
  linarith

private theorem diag_upper (n : ℕ) (b : ℝ) (hb : 0 < b) (hb' : b ≤ 3) :
    scale n b * diag n ≤ mass n + (mass (n+3) + mass n)/2 := by
  unfold mass diag
  rw [avg_shift _ (n+3) (n+3) le_rfl, avg_extend _ n (n+3) (by omega),
    avg_extend _ n (n+3) (by omega)]
  simp only [mul_one]
  have ht : scale n b * (∑ j ∈ range (n+3), w n j * central (j+1)) ≤
      (∑ j ∈ range (n+3), w n j) +
      ((∑ j ∈ range (n+3), w (n+3) (j+1)) + (∑ j ∈ range (n+3), w n j))/2 := by
    rw [mul_sum, ← sum_add_distrib, sum_div, ← sum_add_distrib]
    exact sum_le_sum fun j _ => upper_term n j b hb hb'
  linarith [w_nonneg (n+3) 0]

private theorem diag_lim (b : ℝ) (hb : 0 < b) (hb' : b ≤ 3) :
    Tendsto (fun n => scale n b * diag n) atTop (𝓝 1) := by
  have hl := (mass_lim.const_mul 3).sub (((moment_lim b hb).add
    ((mass_lim.div_atTop (shifted_top b hb)).const_mul 2)).const_mul 4)
  have hu := mass_lim.add (((mass_shift 3).add mass_lim).div_const 2)
  norm_num at hl hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun n => diag_lower n b hb hb') (fun n => diag_upper n b hb hb')

private theorem even_central (j : ℕ) :
    binom (2*(j:ℤ)+2) (j+1) = 4^(j+1) * central (j+1) := by
  rw [binom, if_pos (by omega), show (2*(j:ℤ)+2).toNat = 2*(j+1) by omega, central]
  field_simp

private theorem odd_central (j : ℕ) :
    binom (2*(j:ℤ)+1) j = 2*4^j * central (j+1) := by
  have h : binom (2*(j:ℤ)+1) (j+1) = binom (2*(j:ℤ)+1) j := by
    simp only [binom, if_pos (show 0 ≤ 2*(j:ℤ)+1 by omega),
      show (2*(j:ℤ)+1).toNat = 2*j+1 by omega, Nat.choose_symm_half]
  have he := even_central j
  rw [pascal, show 2*(j:ℤ)+2-1 = 2*(j:ℤ)+1 by omega, h, pow_succ] at he
  linarith

private theorem diag_sum (n : ℕ) :
    expansion binom (n+3) (n+3) =
      2^(n+2) * (diag (n+1) + diag n) := by
  unfold expansion diag
  rw [avg_extend _ _ (n+3+1) (by omega), avg_extend _ _ (n+3+1) (by omega),
      ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sub_self, zero_add, odd_central, even_central,
    show (↑(n+3 : ℕ)-2*j-2 : ℤ) = ↑(n+1 : ℕ)-2*j by omega,
    show (↑(n+3 : ℕ)-2*j-3 : ℤ) = ↑n-2*j by omega]
  unfold w
  simp only [pow_add, pow_one]
  field_simp
  ring

private theorem center_limit (P : ℕ → ℝ[X])
    (he : ∀ n k, 2 ≤ k → (P n).coeff k = expansion binom n k) :
    Tendsto (fun n : ℕ => (P n).coeff n / (2^n / Real.sqrt (Real.pi * n)))
        atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat 3]
  have ht := (((diag_lim 2 (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)).add (diag_lim 3 (by norm_num) le_rfl)).div_const 2
  rw [show ((1:ℝ)+1)/2 = 1 by norm_num] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, he _ (n+3) (by omega), diag_sum, scale,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, show (n:ℝ)+1+2 = n+3 by ring,
    div_div_eq_mul_div, pow_add]
  field_simp

end MO212518
open MO212518

theorem OMA.solution : type_of% @OMA.S_mo_212518_c2.main := by
  intro P h0 h1 hr
  have he := exact_sum P (state_sum P h0 h1 hr)
  refine ⟨?_, uniform_limit P he, center_limit P he⟩
  intro n k hk
  exact ⟨he n k hk, by rw [he n k hk]; exact support n k hk⟩

end
