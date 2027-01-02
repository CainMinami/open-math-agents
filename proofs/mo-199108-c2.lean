import OMAStatements.S_mo_199108_c2

open Finset OMA.S_mo_199108_c2

namespace Hypergeom199108

/- 取整数均值，在其两侧分别按离均值的距离排列概率。
   a、b 是样本中两色的期望数，c、d 是袋中剩余两色的期望数。
   两列共享 A = ad = bc 和 S = a + b + c + d。 -/

noncomputable def ray (a b c d : ℕ) (D : ℝ) (j : ℕ) : ℝ :=
  (↑((a + c).choose (a + j)) * ↑((d + b).choose (d + j)) : ℝ) / D

structure Bounds (P : ℕ → ℝ) (A S : ℝ) : Prop where
  nn : ∀ j, 0 ≤ P j
  step : ∀ j : ℕ, S * j * P (j+1) ≤ A * (P j - P (j+1)) ∧
      A * (P j - P (j+1)) ≤ S * (j * P j + 2 * P (j+1))

private lemma step_bounds {a b c d j p q : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hs : 1 ≤ a+b+c+d)
    (hj : 0 ≤ j) (hb : j ≤ b) (hc : j ≤ c)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hbal : a*d = b*c)
    (h : (a+j+1)*(d+j+1)*q = (b-j)*(c-j)*p) :
    (a+b+c+d)*j*q ≤ a*d*(p-q) ∧
    a*d*(p-q) ≤ (a+b+c+d)*(j*p+2*q) := by
  have e : a*d*(p-q) = j*(b+c-j)*p + (j+1)*(a+d+j+1)*q := by
    linear_combination p * hbal - h
  have hpq : 0 ≤ p-q := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos ha hd)
    rw [e]
    have hbc : 0 ≤ b+c-j := by linarith
    positivity
  constructor
  · have hbc : 0 ≤ b+c-j := by linarith
    have v := mul_nonneg (mul_nonneg hj hbc) hpq
    have w : 0 ≤ (a+d+2*j+1)*q := by positivity
    linarith only [e, v, w]
  · have v : 0 ≤ (j*(a+d)+j^2)*(p-q) := by positivity
    have w := mul_nonneg (show 0 ≤ 2*(a+b+c+d)-(a+d+2*j+1) by linarith) hq
    linarith only [e, v, w]

private lemma ray_bounds (a b c d : ℕ) {D : ℝ} (hD : 0 < D)
    (ha : 0 < a) (hd : 0 < d) (hbal : a*d = b*c) :
    Bounds (ray a b c d D) (↑a*↑d) (↑a+↑b+↑c+↑d) := by
  have nn : ∀ j, 0 ≤ ray a b c d D j := by
    intro j
    unfold ray
    positivity
  refine ⟨nn, fun j => ?_⟩
  by_cases hj : j ≤ b ∧ j ≤ c
  · obtain ⟨hb, hc⟩ := hj
    apply step_bounds (by exact_mod_cast ha) (by exact_mod_cast hd)
      (by exact_mod_cast (show 1 ≤ a+b+c+d by omega)) (by positivity)
      (by exact_mod_cast hb) (by exact_mod_cast hc) (nn j) (nn (j+1))
      (by exact_mod_cast hbal)
    have h₁ := Nat.choose_succ_right_eq (a+c) (a+j)
    have h₂ := Nat.choose_succ_right_eq (d+b) (d+j)
    rw [show a+c-(a+j) = c-j by omega] at h₁
    rw [show d+b-(d+j) = b-j by omega] at h₂
    have eq := congrArg (Nat.cast : ℕ → ℝ) (congrArg₂ (· * ·) h₁ h₂)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hc, Nat.cast_sub hb] at eq
    unfold ray
    rw [← Nat.add_assoc a j 1, ← Nat.add_assoc d j 1]
    simp only [← mul_div_assoc]
    congr 1
    linear_combination eq
  · have z : ∀ i, j ≤ i → ray a b c d D i = 0 := by
      intro i hi
      unfold ray
      rcases lt_or_ge b j with h | h
      · simp [Nat.choose_eq_zero_of_lt (show d+b < d+i by omega)]
      · simp [Nat.choose_eq_zero_of_lt (show a+c < a+i by omega)]
    simp [z j le_rfl, z (j+1) (by omega)]

variable {P Q : ℕ → ℝ} {A S : ℝ}

private lemma at_most_center (hp : Bounds P A S) (hA : 0 < A) (hS : 0 < S)
    (j : ℕ) : P j ≤ P 0 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have h := (hp.step j).1
    have h' := mul_nonneg (mul_nonneg hS.le (Nat.cast_nonneg (α := ℝ) j)) (hp.nn (j+1))
    exact (sub_nonneg.mp (nonneg_of_mul_nonneg_right (h'.trans h) hA)).trans ih

/- 在前 H 个格点内概率下降不超过中心概率的一半。 -/
private lemma center_bound (hp : Bounds P A S) (hA : 0 < A) (hS : 0 < S)
    {H T : ℕ} (ht : H ≤ T) (hsize : 4*S*H^2 ≤ A)
    (hprob : ∑ j ∈ range T, P (j+1) ≤ 1) :
    (H : ℝ) * P 0 ≤ 2 := by
  have decay (j : ℕ) : A*(P 0-P j) ≤ 2*S*j^2*P 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := (hp.step j).2
      have u := mul_le_mul_of_nonneg_left
        (at_most_center hp hA hS j) (mul_nonneg hS.le (Nat.cast_nonneg (α := ℝ) j))
      have v := mul_le_mul_of_nonneg_left (at_most_center hp hA hS (j+1)) hS.le
      have w := mul_nonneg (mul_nonneg hS.le (Nat.cast_nonneg (α := ℝ) j)) (hp.nn 0)
      rw [Nat.cast_succ]
      linarith only [ih, h, u, v, w]
  have near (j : ℕ) (hj : j ∈ range H) : P 0 ≤ 2*P (j+1) := by
    have hle : ((j+1 : ℕ) : ℝ) ≤ H := by exact_mod_cast (mem_range.mp hj : j+1 ≤ H)
    have hsq := pow_le_pow_left₀ (by positivity) hle 2
    have hmul := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4*S by positivity)).trans hsize) (hp.nn 0)
    apply le_of_mul_le_mul_left _ hA
    linarith only [decay (j+1), hmul]
  have hsum := sum_le_sum near
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hsum
  have hsmall : ∑ j ∈ range H, P (j+1) ≤ ∑ j ∈ range T, P (j+1) :=
    sum_le_sum_of_subset_of_nonneg (range_mono ht) (fun j _ _ => hp.nn (j+1))
  linarith only [hsum, hsmall, hprob]

noncomputable def potential (P Q : ℕ → ℝ) (A S : ℝ) (j : ℕ) : ℝ :=
  A * |P j - Q j| + S * j * (P j + Q j)

/- 递推式的两边相减，将不对称误差写成相邻两项之差加上受总概率控制的项。 -/
private lemma compare_step (hp : Bounds P A S) (hq : Bounds Q A S)
    (hA : 0 < A) (j : ℕ) :
    S * (j * |P (j+1) - Q (j+1)|) ≤
      (potential P Q A S j - potential P Q A S (j+1)) +
      3*S*(P (j+1) + Q (j+1)) := by
  obtain ⟨p₁, p₂⟩ := hp.step j
  obtain ⟨q₁, q₂⟩ := hq.step j
  have hl := mul_le_mul_of_nonneg_left (le_abs_self (P j - Q j)) hA.le
  have hr := mul_le_mul_of_nonneg_left (neg_le_abs (P j - Q j)) hA.le
  unfold potential
  rw [Nat.cast_succ]
  rcases le_total (Q (j+1)) (P (j+1)) with e | e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)]
    linarith only [p₁, p₂, q₁, q₂, hl]
  · rw [abs_of_nonpos (sub_nonpos.mpr e)]
    linarith only [p₁, p₂, q₁, q₂, hr]

noncomputable def side (P : ℕ → ℝ) (T : ℕ) : ℝ := ∑ j ∈ range T, P (j+1)

private lemma distance_bound (hp : Bounds P A S) (hq : Bounds Q A S)
    (hA : 0 < A) (hS : 0 < S) (he : P 0 = Q 0)
    {T : ℕ} (ht : P 0 + side P T + side Q T = 1) :
    ∑ j ∈ range T, (j : ℝ) * |P (j+1) - Q (j+1)| ≤ 3 := by
  have h := sum_le_sum (s := range T) (fun j _ => compare_step hp hq hA j)
  rw [← mul_sum, sum_add_distrib, sum_range_sub', ← mul_sum, sum_add_distrib] at h
  have hz : potential P Q A S 0 = 0 := by simp [potential, he]
  have hn : 0 ≤ potential P Q A S T := by
    unfold potential
    have := hp.nn T
    have := hq.nn T
    positivity
  rw [hz] at h
  unfold side at ht
  apply le_of_mul_le_mul_left _ hS
  linarith only [h, hn, mul_nonneg hS.le (hp.nn 0), congrArg (fun x => S*x) ht]

private lemma compare_sums (hp : Bounds P A S) (hq : Bounds Q A S)
    (hA : 0 < A) (hS : 0 < S) (he : P 0 = Q 0)
    {T : ℕ} (ht : P 0 + side P T + side Q T = 1)
    {m : ℕ} (hm : m ≤ T) :
    (m : ℝ) * |side P T - side Q T| ≤ 3 + m^2 * P 0 := by
  let δ (j : ℕ) := |P (j+1) - Q (j+1)|
  have close (j : ℕ) : δ j ≤ P 0 := by
    unfold δ
    rw [abs_le]
    constructor <;> linarith only [hp.nn (j+1), hq.nn (j+1),
      at_most_center hp hA hS (j+1), at_most_center hq hA hS (j+1), he]
  have point (j : ℕ) : (m : ℝ) * δ j ≤
      j * δ j + (if j ∈ range m then m * P 0 else 0) := by
    by_cases h : j ∈ range m
    · rw [if_pos h]
      exact le_add_of_nonneg_of_le (by unfold δ; positivity)
        (mul_le_mul_of_nonneg_left (close j) (by positivity))
    · rw [if_neg h, add_zero]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact_mod_cast (le_of_not_gt (mt mem_range.mpr h))
  have trunc : (range T).filter (fun j => j ∈ range m) = range m := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  have e : (∑ j ∈ range T, if j ∈ range m then (m : ℝ)*P 0 else 0) =
      (m : ℝ)^2 * P 0 := by
    rw [← sum_filter, trunc, sum_const, card_range, nsmul_eq_mul]
    ring
  calc
    (m : ℝ) * |side P T - side Q T| ≤ (m : ℝ) * ∑ j ∈ range T, δ j := by
      unfold side
      rw [← sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ∑ j ∈ range T, ((j : ℝ)*δ j + (if j ∈ range m then m*P 0 else 0)) := by
      rw [mul_sum]
      exact sum_le_sum (fun j _ => point j)
    _ ≤ _ := by
      rw [sum_add_distrib, e]
      exact add_le_add (distance_bound hp hq hA hS he ht) le_rfl

private lemma balanced_sides (hp : Bounds P A S) (hq : Bounds Q A S)
    (hA : 0 < A) (hS : 0 < S) (he : P 0 = Q 0)
    {T : ℕ} (ht : P 0 + side P T + side Q T = 1)
    {ε : ℝ} {m : ℕ} (hm : 0 < m) (heps : 4 < m * ε)
    (hT : m^2 ≤ T) (hsize : 4*S*(↑(m^2 : ℕ) : ℝ)^2 ≤ A) :
    1/2 - ε < side P T ∧ 1/2 - ε < side Q T := by
  have hp1 : side P T ≤ 1 := by
    have hn : 0 ≤ side Q T := sum_nonneg (fun j _ => hq.nn (j+1))
    linarith only [ht, hn, hp.nn 0]
  have hcenter := center_bound hp hA hS hT hsize hp1
  have hm2 : m ≤ m^2 := by rw [sq]; exact Nat.le_mul_of_pos_right m hm
  have hc := (mul_le_mul_of_nonneg_right
    (show (m : ℝ) ≤ ↑(m^2 : ℕ) by exact_mod_cast hm2) (hp.nn 0)).trans hcenter
  rw [Nat.cast_pow] at hcenter
  have hdiff := compare_sums hp hq hA hS he ht (hm2.trans hT)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hl := mul_le_mul_of_nonneg_left (le_abs_self (side P T - side Q T)) hmr.le
  have hr := mul_le_mul_of_nonneg_left (neg_le_abs (side P T - side Q T)) hmr.le
  have htotal := congrArg (fun x : ℝ => (m : ℝ) * x) ht
  constructor <;> apply lt_of_mul_lt_mul_left _ hmr.le <;>
    linarith only [heps, hcenter, hc, hdiff, hl, hr, htotal]

private lemma split_sum (f : ℕ → ℝ) (a b : ℕ) :
    ∑ i ∈ range (a+b+1), f i =
      f a + (∑ j ∈ range b, f (a+(j+1))) + ∑ j ∈ range a, f (a-1-j) := by
  rw [Nat.add_assoc a b 1, sum_range_add, ← sum_range_reflect f a,
    sum_range_succ' (fun i => f (a+i)) b, Nat.add_zero]
  ring

private lemma extend_ray (a b c d T : ℕ) (D : ℝ) (ht : b ≤ T) :
    (∑ j ∈ range b, ray a b c d D (j+1)) = side (ray a b c d D) T := by
  apply sum_subset (range_mono ht)
  intro j _ hj
  have h : b ≤ j := le_of_not_gt (mt mem_range.mpr hj)
  simp [ray, Nat.choose_eq_zero_of_lt (show d+b < d+(j+1) by omega)]

private lemma total_mass {n N M : ℕ} (hn : n ≤ N) (hM : M ≤ N) :
    ∑ i ∈ range (n+1), mass n N M i = 1 := by
  have h := Nat.add_choose_eq M (N-M) n
  rw [Nat.add_sub_of_le hM, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have hpos : (0 : ℝ) < N.choose n := by exact_mod_cast Nat.choose_pos hn
  unfold mass
  rw [← sum_div, div_eq_iff hpos.ne', one_mul]
  exact_mod_cast h.symm

/- 偏差选为样本量的倒数，恰好排除均值这一点。 -/
private lemma identify {a b c d n N M : ℕ} {D : ℝ}
    (hn : n = a+b) (hw : M = a+c) (hb : N-M = d+b)
    (hn0 : 0 < n) (hnN : n ≤ N) (hM : M ≤ N)
    (hmean : (M : ℝ)/N = (a : ℝ)/n) (hD : D = ↑(N.choose n)) :
    let P := ray a b c d D
    let Q := ray b a d c D
    P 0 = Q 0 ∧ P 0 + side P n + side Q n = 1 ∧
    upper n N M (1 / (n : ℝ)) = side P n ∧
    lower n N M (1 / (n : ℝ)) = side Q n := by
  let P := ray a b c d D
  let Q := ray b a d c D
  have right (j : ℕ) (hj : j ≤ b) : mass n N M (a+j) = P j := by
    have h := Nat.choose_symm (show d+j ≤ d+b by omega)
    rw [show d+b-(d+j) = n-(a+j) by omega] at h
    unfold mass P ray
    rw [hb, hw, h, hD]
  have left (j : ℕ) (hj : j ≤ a) : mass n N M (a-j) = Q j := by
    have h := Nat.choose_symm (show c+j ≤ a+c by omega)
    rw [show a+c-(c+j) = a-j by omega] at h
    unfold mass Q ray
    rw [hb, hw, h, hD, show n-(a-j) = b+j by omega, Nat.add_comm d b, Nat.add_comm c a,
      mul_comm]
  have he : P 0 = Q 0 := by
    rw [← right 0 (Nat.zero_le b), ← left 0 (Nat.zero_le a), Nat.sub_zero, Nat.add_zero]
  have rsum : ∑ j ∈ range b, mass n N M (a+(j+1)) = side P n := by
    rw [← extend_ray a b c d n D (by omega)]
    exact sum_congr rfl fun j hj => right (j+1) (mem_range.mp hj)
  have lsum : ∑ j ∈ range a, mass n N M (a-1-j) = side Q n := by
    rw [← extend_ray b a d c n D (by omega)]
    refine sum_congr rfl fun j hj => ?_
    rw [show a-1-j = a-(j+1) by omega]
    exact left (j+1) (mem_range.mp hj)
  have split (f : ℕ → ℝ) : ∑ i ∈ range (n+1), f i =
      f a + (∑ j ∈ range b, f (a+(j+1))) + ∑ j ∈ range a, f (a-1-j) := by
    rw [hn]
    exact split_sum f a b
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have up (i : ℕ) : (i : ℝ)/n ≥ (M : ℝ)/N + 1/n ↔ a < i := by
    rw [hmean, ← add_div, ge_iff_le, div_le_div_iff_of_pos_right hn']
    exact_mod_cast (show a+1 ≤ i ↔ a < i from Iff.rfl)
  have lo (i : ℕ) : (i : ℝ)/n ≤ (M : ℝ)/N - 1/n ↔ i < a := by
    rw [hmean, ← sub_div, div_le_div_iff_of_pos_right hn', le_sub_iff_add_le]
    exact_mod_cast (show i+1 ≤ a ↔ i < a from Iff.rfl)
  refine ⟨he, ?_, ?_, ?_⟩
  · have h := total_mass hnN hM
    rw [split, rsum, lsum] at h
    rw [show mass n N M a = P 0 from right 0 (Nat.zero_le b)] at h
    exact h
  · unfold upper
    rw [split]
    simp only [up, lt_self_iff_false, if_false, zero_add]
    have e : (∑ j ∈ range a, if a < a-1-j then mass n N M (a-1-j) else 0) = 0 := by
      exact sum_eq_zero fun j _ => if_neg (by omega)
    rw [e, add_zero, ← rsum]
    exact sum_congr rfl fun j _ => if_pos (by omega)
  · unfold lower
    rw [split]
    simp only [lo, lt_self_iff_false, if_false, zero_add]
    have e : (∑ j ∈ range b, if a+(j+1) < a then mass n N M (a+(j+1)) else 0) = 0 := by
      exact sum_eq_zero fun j _ => if_neg (by omega)
    rw [e, zero_add, ← lsum]
    exact sum_congr rfl fun j hj => if_pos (by have := mem_range.mp hj; omega)

private lemma table_bound {a b c d n N M m : ℕ} {ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hbal : a*d = b*c) (hn : n = a+b) (hw : M = a+c) (hblack : N-M = d+b)
    (hnN : n ≤ N) (hM : M ≤ N) (hmean : (M : ℝ)/N = (a : ℝ)/n)
    (hm : 0 < m) (heps : 4 < m * ε) (hT : m^2 ≤ n)
    (hsize : 4*N*(m^2)^2 ≤ a*d) :
    1/2 - ε < min (upper n N M (1 / (n : ℝ))) (lower n N M (1 / (n : ℝ))) := by
  let D : ℝ := ↑(N.choose n)
  have hD : 0 < D := by unfold D; exact_mod_cast Nat.choose_pos hnN
  obtain ⟨he, ht, hu, hl⟩ := identify hn hw hblack (by omega) hnN hM hmean
    (show D = ↑(N.choose n) from rfl)
  have hp := ray_bounds a b c d hD ha hd hbal
  have hq := ray_bounds b a d c hD hb hc hbal.symm
  have hA : (b : ℝ)*c = (a : ℝ)*d := by exact_mod_cast hbal.symm
  have hs₁ : (a : ℝ)+b+c+d = N := by exact_mod_cast (show a+b+c+d = N by omega)
  have hs₂ : (b : ℝ)+a+d+c = N := by exact_mod_cast (show b+a+d+c = N by omega)
  rw [hs₁] at hp
  rw [hA, hs₂] at hq
  have hN : 0 < N := by omega
  rw [hu, hl, lt_min_iff]
  exact balanced_sides hp hq (by positivity) (by positivity) he ht hm heps hT
    (by exact_mod_cast hsize)

/- 选 k 为 N 的倍数，使四个期望数都是整数。再放大它们，
   使 ad 相对于总体数量足够大，从而可应用中心概率估计。 -/
lemma scaling (n N M : ℕ) (hn : 0 < n) (hnN : n < N)
    (hw : 0 < M) (hM : M < N) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∃ t : ℝ, 0 < t ∧
      1/2 - ε < min (upper (k*n) (k*N) (k*M) t) (lower (k*n) (k*N) (k*M) t) := by
  obtain ⟨m, hm'⟩ := exists_nat_gt (4/ε)
  have hm : 0 < m := by exact_mod_cast (lt_trans (show (0 : ℝ) < 4/ε by positivity) hm')
  have heps := (div_lt_iff₀ hε).mp hm'
  have hN := hn.trans hnN
  have hn' : 0 < N-n := Nat.sub_pos_of_lt hnN
  have hw' : 0 < N-M := Nat.sub_pos_of_lt hM
  let r := 4*N*N*(m^2)^2
  let k := r*N
  let a := r*(n*M)
  let b := r*(n*(N-M))
  let c := r*((N-n)*M)
  let d := r*((N-n)*(N-M))
  have hr : 0 < r := by unfold r; positivity
  have hk : 0 < k := Nat.mul_pos hr hN
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := by unfold d; positivity
  refine ⟨k, hk, 1 / (↑(k*n) : ℝ), by positivity, ?_⟩
  have hbal : a*d = b*c := by unfold a b c d; ring
  have hrow : k*n = a+b := by
    unfold k a b
    rw [← Nat.mul_add, ← Nat.mul_add, Nat.add_sub_of_le hM.le]
    ring
  have hcol : k*M = a+c := by
    unfold k a c
    rw [← Nat.mul_add, ← Nat.add_mul, Nat.add_sub_of_le hnN.le, Nat.mul_assoc]
  have hblack : k*N-k*M = d+b := by
    unfold k d b
    rw [← Nat.mul_sub, ← Nat.mul_add, ← Nat.add_mul, Nat.sub_add_cancel hnN.le,
      Nat.mul_assoc]
  have hmean : (↑(k*M) : ℝ)/↑(k*N) = (a : ℝ)/↑(k*n) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    unfold a k
    push_cast
    ring
  have ht : m^2 ≤ k*n := by
    calc
      m^2 ≤ (m^2)^2 := by
        rw [sq (m^2)]
        exact Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ r := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ k := Nat.le_mul_of_pos_right _ hN
      _ ≤ k*n := Nat.le_mul_of_pos_right _ hn
  have hsize : 4*(k*N)*(m^2)^2 ≤ a*d := by
    calc
      4*(k*N)*(m^2)^2 = r*r := by unfold k r; ring
      _ ≤ a*d := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by positivity))
        (Nat.le_mul_of_pos_right _ (by positivity))
  exact table_bound ha hb hc hd hbal hrow hcol hblack (Nat.mul_le_mul_left k hnN.le)
    (Nat.mul_le_mul_left k hM.le) hmean hm heps ht hsize

end Hypergeom199108

theorem OMA.solution : type_of% @OMA.S_mo_199108_c2.main := by
  refine ⟨fun n N M t => min (upper n N M t) (lower n N M t), ?_, ?_⟩
  · intro n N M _ _ _ t _
    exact ⟨min_le_left _ _, min_le_right _ _⟩
  · exact Hypergeom199108.scaling
