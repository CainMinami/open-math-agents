import OMAStatements.S_oeis_a218543_c2

open OMA.S_oeis_a218543_c2

namespace Beanstalk

theorem enter_eq (f : ℕ → ℕ × ℕ × ℕ) (i : ℕ) : enter f i = f i := by
  cases i <;> rfl

theorem split_block (m k i : ℕ) :
    block (m+1) k i =
      let a := block m (k+1) i
      let b := block m k a.1
      (b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) := by
  simp only [block, enter_eq]

theorem exit_lt (m k i : ℕ) (hk : 0 < k) (hi : i ≤ k + m + 1) :
    (block m k i).1 < k := by
  induction m generalizing k i with
  | zero =>
    match i with
    | 0 | 1 | _ + 2 =>
      simp only [block, pairStep]
      omega
  | succ m ih =>
    rw [split_block]
    have h := ih (k+1) i (by omega) (by omega)
    exact ih k _ hk (by omega)

/-- p 是块内各整数的公共二进制前缀。 -/
def weight (p : ℕ) := (Nat.digits 2 p).sum

theorem weight_bit (p b : ℕ) (hp : 0 < p) (hb : b < 2) :
    weight (2*p+b) = weight p + b := by
  unfold weight
  rw [Nat.add_comm (2*p), Nat.digits_add 2 (by decide) b p hb (Or.inr hp.ne')]
  simp [Nat.add_comm]

theorem weight_pos (p : ℕ) (hp : 0 < p) : 0 < weight p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases he : p = 1
    · subst p; decide
    have h := ih (p/2) (by omega) (by omega)
    have t := weight_bit (p/2) (p%2) (by omega) (by omega)
    rw [show 2*(p/2)+p%2 = p by omega] at t
    omega

/-- 按出发点计数，相邻的半开区间可直接拼接。 -/
def Segment (x y low a b : ℕ) : Prop :=
  step^[a+b] x = y ∧
  (∀ j < a+b, low ≤ step^[j] x) ∧
  (∑ j ∈ Finset.range (a+b), step^[j] x % 2) = a

theorem concat {x y z low mid a b c d : ℕ} (h : low ≤ mid)
    (h₁ : Segment x y mid a b) (h₂ : Segment y z low c d) :
    Segment x z low (a+c) (b+d) := by
  obtain ⟨hx, hx', hx''⟩ := h₁
  obtain ⟨hy, hy', hy''⟩ := h₂
  unfold Segment
  rw [show a+c+(b+d) = a+b+(c+d) by omega]
  refine ⟨?_, ?_, ?_⟩
  · rw [add_comm (a+b), Function.iterate_add_apply, hx, hy]
  · intro j hj
    by_cases hj' : j < a+b
    · exact h.trans (hx' j hj')
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj')
    rw [add_comm (a+b) i, Function.iterate_add_apply, hx]
    exact hy' i (by omega)
  · rw [Finset.sum_range_add, hx'']
    congr 1
    refine Eq.trans ?_ hy''
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm (a+b) i, Function.iterate_add_apply, hx]

theorem pair_segment (p i : ℕ) (hp : 0 < p) :
    let u := pairStep (weight p) i
    Segment (2*p+1-i) (2*p-1-u.1) (2*p) u.2.1 u.2.2 := by
  have h := weight_pos p hp
  match i with
  | 0 =>
    have hs : step (2*p+1) = 2*p-1-(weight p-1) := by
      change 2*p+1 - weight (2*p+1) = _
      rw [weight_bit p 1 hp (by decide)]
      omega
    simp [pairStep, Segment, hs]
  | 1 =>
    have hs : step (2*p) = 2*p-1-(weight p-1) := by
      change 2*p - weight (2*p) = _
      have hw := weight_bit p 0 hp (by decide)
      rw [add_zero, add_zero] at hw
      omega
    simp [pairStep, Segment, hs]
  | i+2 =>
    have hsub : 2*p+1-(i+2) = 2*p-1-i := by omega
    simp [Segment, pairStep, hsub]

theorem block_segment (m p i : ℕ) (hp : 0 < p) :
    let u := block m (weight p) i
    Segment ((p+1)*2^(m+1)-1-i) (p*2^(m+1)-1-u.1)
      (p*2^(m+1)) u.2.1 u.2.2 := by
  induction m generalizing p i with
  | zero =>
    simp only [zero_add, pow_one, block, show (p+1)*2-1 = 2*p+1 by omega,
      Nat.mul_comm p 2]
    exact pair_segment p i hp
  | succ m ih =>
    have hi := ih (2*p+1) i (by omega)
    have lo := ih (2*p) (block m (weight p+1) i).1 (by omega)
    have hw := weight_bit p 0 hp (by decide)
    rw [add_zero, add_zero] at hw
    rw [weight_bit p 1 hp (by decide)] at hi
    rw [hw] at lo
    rw [split_block, show (p+1)*2^(m+1+1) = (2*p+1+1)*2^(m+1) by ring,
      show p*2^(m+1+1) = 2*p*2^(m+1) by ring]
    exact concat (Nat.mul_le_mul_right _ (Nat.le_succ (2*p))) hi lo

theorem odd_top (n : ℕ) : top (n+1) % 2 = 1 := by
  unfold top
  rw [pow_succ]
  have : 0 < 2^n := by positivity
  omega

/-- n 为正时起点和终点都是奇数，所以改用落点计数不改变奇数次数。 -/
theorem counts (n : ℕ) : walkCounts n := by
  cases n with
  | zero =>
    unfold walkCounts
    dsimp only
    decide
  | succ m =>
    have h := block_segment m 1 0 (by decide)
    have hw : weight 1 = 1 := by decide
    have h0 : (block m 1 0).1 = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (exit_lt m 1 0 (by decide) (by omega)))
    simp only [hw, h0, Nat.sub_zero, one_mul, show (1+1)*2^(m+1) = 2^(m+1+1) by ring] at h
    change Segment (top (m+1+1)) (top (m+1)) (2^(m+1))
      (odds (m+1)) (evens (m+1)) at h
    obtain ⟨he, hl, ho⟩ := h
    refine ⟨he, hl, ?_⟩
    let f := fun i : ℕ => step^[i] (top (m+1+1)) % 2
    have hs := Finset.sum_range_succ' f (total (m+1))
    rw [Finset.sum_range_succ] at hs
    have hf : f (total (m+1)) = 1 := by
      unfold f total
      rw [he, odd_top]
    have hstart : f 0 = 1 := odd_top _
    have hs' : (∑ i ∈ Finset.range (total (m+1)), f i) = odds (m+1) := ho
    rw [hs', hf, hstart] at hs
    exact (Nat.add_right_cancel hs).symm

theorem bottom_even (m i : ℕ) (hi : i ≤ 1) :
    0 < (block (m+1) 1 i).2.2 := by
  induction m generalizing i with
  | zero => interval_cases i <;> decide
  | succ m ih =>
    rw [split_block]
    have h := exit_lt (m+1) 2 i (by decide) (by omega)
    exact Nat.add_pos_right _ (ih _ (Nat.le_of_lt_succ h))

theorem even_pos (n : ℕ) (hn : 2 ≤ n) : 0 < evens n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact bottom_even m 0 (by decide)

theorem total_pos (n : ℕ) (hn : 2 ≤ n) : 0 < total n :=
  Nat.add_pos_right _ (even_pos n hn)

theorem differences (n : ℕ) (hn : 2 ≤ n) :
    share (n+1) - share n = (change n : ℚ) / (total (n+1) * (total n : ℚ)) ∧
    ratio (n+1) - ratio n = (change n : ℚ) / (evens (n+1) * (evens n : ℚ)) := by
  have ha : (evens n : ℚ) ≠ 0 := by exact_mod_cast (even_pos n hn).ne'
  have hb : (evens (n+1) : ℚ) ≠ 0 := by exact_mod_cast (even_pos (n+1) (by omega)).ne'
  have hc : (total n : ℚ) ≠ 0 := by exact_mod_cast (total_pos n hn).ne'
  have hd : (total (n+1) : ℚ) ≠ 0 := by exact_mod_cast (total_pos (n+1) (by omega)).ne'
  unfold share ratio change
  push_cast
  constructor
  · field_simp
    simp only [total, Nat.cast_add]
    ring
  · field_simp

/-- 每个高位对权重贡献 0 或 1。上半块的出口决定下半块的入口。 -/
theorem split_score (n m k i : ℕ) :
    score n (m+1) k i =
    score n m k (block m (k+1) i).1 + score n m (k+1) i := by
  unfold score
  rw [split_block]
  dsimp only
  push_cast
  ring

theorem block_error (n m r k i : ℕ) (hk : 0 < k) (hi : i ≤ k + (m+r) + 1) :
    |score n (m+r) k i - mix r (profile n m) k| ≤ mix r (spread n m) k := by
  induction r generalizing k i with
  | zero =>
    simp only [Nat.add_zero, mix, spread]
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (Finset.le_sup (f := fun j =>
      (score n m k j - profile n m k).natAbs) (Finset.mem_range.mpr (by omega)))
  | succ r ih =>
    have he := exit_lt (m+r) (k+1) i (by omega) (by omega)
    have hl := ih k (block (m+r) (k+1) i).1 hk (by omega)
    have hu := ih (k+1) i (by omega) (by omega)
    rw [← Nat.add_assoc, split_score]
    simp only [mix]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add hl hu)

/-- 对相邻的两个前缀权重做二项式平均。下式控制两个平均值之差，
归纳时只需用到相邻差分之差的平方非负。 -/
theorem gradient (r : ℕ) (f : ℕ → ℤ) (k : ℕ) :
    ((r : ℤ)+1) * (mix r f (k+1) - mix r f k)^2 + (mix (r+1) f k)^2 ≤
      2^(r+1) * mix (r+1) (fun j => f j ^ 2) k := by
  induction r generalizing k with
  | zero =>
    simp only [mix, Nat.cast_zero]
    exact le_of_eq (by ring)
  | succ r ih =>
    have h := mul_le_mul_of_nonneg_left (add_le_add (ih k) (ih (k+1)))
      (show (0 : ℤ) ≤ 2 by decide)
    have hsq := mul_nonneg (show (0 : ℤ) ≤ (r : ℤ)+1 by positivity)
      (sq_nonneg ((mix r f (k+1) - mix r f k) - (mix r f (k+1+1) - mix r f (k+1))))
    simp only [mix, Nat.cast_succ, pow_succ] at h ⊢
    linarith only [h, hsq]

theorem compare_gradient (a b x y u v : ℤ) (ha : |0-x| ≤ u) (hb : |a-(x+y)| ≤ v)
    (he : b = v+2*u) : max 0 (|a| - b) ≤ |y-x| := by
  have hl := (abs_le.mp ha)
  have hr := (abs_le.mp hb)
  have hp := le_abs_self (y-x)
  have hm := neg_le_abs (y-x)
  apply max_le (abs_nonneg _)
  rw [sub_le_iff_le_add]
  apply abs_le.mpr
  constructor <;> omega

/-- 本层总偏差为零，下一层总偏差为 change。用两次分块误差估计，
就能把 change 的绝对值控制在二项式差分与入块误差之和以内。 -/
theorem smoothing (m r : ℕ) :
    ((r : ℤ)+1) * (max 0 (|change (m+r+1)| - errorBound m r))^2 ≤ variance m r := by
  let f := profile (m+r+1) m
  have h₁ := block_error (m+r+1) m r 1 0 (by decide) (by omega)
  have h₂ := block_error (m+r+1) m (r+1) 1 0 (by decide) (by omega)
  have he : score (m+r+1) (m+r) 1 0 = 0 := by
    simp [score, evens, odds]
  have he' : score (m+r+1) (m+(r+1)) 1 0 = change (m+r+1) := by
    simp [score, change, evens, odds, Nat.add_assoc]
  rw [he] at h₁
  rw [he', mix] at h₂
  have h := compare_gradient _ (errorBound m r) (mix r f 1) (mix r f (1+1)) _ _ h₁ h₂ rfl
  have hsq := pow_le_pow_left₀ (le_max_left _ _) h 2
  rw [sq_abs] at hsq
  exact (mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℤ) ≤ (r : ℤ)+1)).trans
    (le_sub_iff_add_le.mpr (gradient r f 1))

def limitAt (n : ℕ) : ℤ :=
  ↑(min (total (n+1) * total n / (4 * precisionAt n))
         (evens (n+1) * evens n / precisionAt n))

/-- 取 m = 18。若共同分子的绝对值至少为 limitAt + 1，
则 smoothing 给出与此证书矛盾的方差下界。 -/
def cert (r : ℕ) : Prop :=
  let d := limitAt (18+r+1) + 1 - errorBound 18 r
  0 < d ∧ variance 18 r < (r+1 : ℤ) * d^2

instance (r : ℕ) : Decidable (cert r) := by unfold cert; dsimp only; infer_instance

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem checked : (List.range 27).all (fun i => decide (cert (i+1))) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem initial : (List.range 18).all (fun i => decide (|change (i+2)| ≤ limitAt (i+2))) = true := by
  decide +kernel

theorem from_cert (r : ℕ) (hc : cert r) :
    |change (18+r+1)| ≤ limitAt (18+r+1) := by
  obtain ⟨hd, hv⟩ := hc
  by_contra! h
  have hh : limitAt (18+r+1) + 1 - errorBound 18 r ≤
      max 0 (|change (18+r+1)| - errorBound 18 r) :=
    le_max_of_le_right (by omega)
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hh 2)
    (by positivity : (0 : ℤ) ≤ (r : ℤ)+1)
  exact (not_lt_of_ge (hs.trans (smoothing 18 r))) hv

theorem empirical (n : ℕ) (hn : 2 ≤ n) (hu : n < 47) :
    |change n| ≤ limitAt n := by
  by_cases hlo : n < 20
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact of_decide_eq_true (List.all_eq_true.mp initial i (List.mem_range.mpr (by omega)))
  · let i := n - 20
    have hc : cert (i+1) := of_decide_eq_true
      (List.all_eq_true.mp checked i (List.mem_range.mpr (by unfold i; omega)))
    rw [show n = 18+(i+1)+1 by unfold i; omega]
    exact from_cert _ hc

theorem divide_bound (z : ℤ) (p q k : ℕ) (hp : 0 < p) (hq : 0 < q) (hk : 0 < k)
    (h : z.natAbs ≤ p*q/k) : |(z : ℚ) / ((p : ℚ)*q)| ≤ 1 / (k : ℚ) := by
  have he := (Nat.le_div_iff_mul_le hk).mp h
  rw [abs_div, abs_of_pos (by positivity : 0 < (p : ℚ)*q),
    div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast he

theorem plot_bounds (n : ℕ) (hn : 2 ≤ n) (hu : n < 47) :
    |share (n+1) - share n| ≤ 1 / (4 * (precisionAt n : ℚ)) ∧
    |ratio (n+1) - ratio n| ≤ 1 / (precisionAt n : ℚ) := by
  have h := empirical n hn hu
  unfold limitAt at h
  rw [← Int.natCast_natAbs, Int.ofNat_le] at h
  have hp : 0 < precisionAt n := by
    unfold precisionAt
    split_ifs <;> decide
  obtain ⟨ha, hb⟩ := le_min_iff.mp h
  rw [(differences n hn).1, (differences n hn).2]
  constructor
  · have h₁ := divide_bound (change n) _ _ (4 * precisionAt n)
      (total_pos (n+1) (by omega)) (total_pos n hn) (by positivity) ha
    push_cast at h₁
    exact h₁
  · exact divide_bound _ _ _ _ (even_pos (n+1) (by omega)) (even_pos n hn) hp hb

end Beanstalk

theorem OMA.solution : type_of% @OMA.S_oeis_a218543_c2.main := by
  exact ⟨Beanstalk.counts, fun n hn => ⟨Beanstalk.even_pos n hn, Beanstalk.differences n hn⟩,
    Beanstalk.smoothing, Beanstalk.plot_bounds⟩
