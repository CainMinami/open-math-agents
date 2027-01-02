import OMAStatements.S_mo_381308_c2

/-!
先用二次方程控制二进制连续零的长度。然后验证两次掩码运算，
第一次从错位的副本中取出各位，第二次从前缀计数中取出达到阈值的标记。
最终在每个非零位处，级数部分和恰为对应的二进制截断。
-/

open OMA.S_mo_381308_c2 Finset Filter Topology

namespace BinaryPositions

private def pack (b : ℕ) (f : ℕ → ℕ) (m : ℕ) := ∑ i ∈ range m, f i * b ^ i

private lemma step (b : ℕ) (f : ℕ → ℕ) (m : ℕ) :
    pack b f (m + 1) = pack b f m + b ^ m * f m := by
  simp only [pack, sum_range_succ, mul_comm (f m)]

private lemma bound {b : ℕ} {f : ℕ → ℕ} {m : ℕ}
    (h : ∀ i < m, f i < b) : pack b f m < b ^ m := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    rw [step, pow_succ]
    have hm := h m (by omega)
    have hi := ih (fun i hi => h i (by omega))
    nlinarith [Nat.mul_le_mul_left (b^m) (show f m + 1 ≤ b by omega)]

private lemma and_div (x y k : ℕ) :
    (x &&& y) / 2^k = x / 2^k &&& y / 2^k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.testBit_and]

private lemma pack_and {b : ℕ} (hb : ∃ w : ℕ, b = 2^w)
    {f g : ℕ → ℕ} {m : ℕ} (hf : ∀ i < m, f i < b) (hg : ∀ i < m, g i < b) :
    (pack b f m &&& pack b g m) = pack b (fun i => f i &&& g i) m := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    have h := fun (i : ℕ) (hi : i < m) => hf i (by omega)
    have j := fun (i : ℕ) (hi : i < m) => hg i (by omega)
    have bp : 0 < b ^ m := by have := bound h; omega
    have he : b ^ m = 2 ^ (hb.choose * m) := by rw [pow_mul, ← hb.choose_spec]
    have hmod (x y : ℕ) : (x &&& y) % b^m = x % b^m &&& y % b^m := by
      rw [he, Nat.and_mod_two_pow]
    have hdiv (x y : ℕ) : (x &&& y) / b^m = x / b^m &&& y / b^m := by
      rw [he, and_div]
    rw [step, step, step, ← Nat.mod_add_div
      ((pack b f m + b^m * f m) &&& (pack b g m + b^m * g m)) (b^m)]
    simp only [hmod, hdiv, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ bp,
      Nat.mod_eq_of_lt (bound h), Nat.mod_eq_of_lt (bound j),
      Nat.div_eq_of_lt (bound h), Nat.div_eq_of_lt (bound j), zero_add, ih h j]

private lemma one_mask (x k : ℕ) : (x &&& 2^k) = 2^k * (x / 2^k % 2) := by
  rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_lt (x / 2^k) (by decide : 0 < 2)
  rcases show x / 2^k % 2 = 0 ∨ x / 2^k % 2 = 1 by omega with h | h <;> simp [h]

private lemma const_pack {b : ℕ} (hb : 2 ≤ b) (x m : ℕ) :
    x * rep b m = pack b (fun _ => x) m := by
  simp only [rep, ← Nat.geomSum_eq hb, pack, mul_sum]

private lemma scale_pack (b x m : ℕ) (f : ℕ → ℕ) :
    pack b (fun i => x * f i) m = x * pack b f m := by
  simp only [pack, mul_sum, mul_assoc]

private lemma add_pack (b m : ℕ) (f g : ℕ → ℕ) :
    pack b f m + pack b g m = pack b (fun i => f i + g i) m := by
  simp only [pack, add_mul, sum_add_distrib]

private lemma rep_succ {b : ℕ} (hb : 2 ≤ b) (m : ℕ) :
    rep b (m+1) = 1 + b * rep b m := by
  simp only [rep, ← Nat.geomSum_eq hb]
  simp only [sum_range_succ', pow_zero, pow_succ', mul_sum,
    add_comm]

private lemma totals {b : ℕ} (hb : 2 ≤ b) (d c : ℕ → ℕ)
    (h0 : c 0 = d 0) (hs : ∀ i, c (i+1) = c i + d (i+1)) (m : ℕ) :
    ∃ q, pack b d m * rep b m = pack b c m + b^m * q := by
  have aux (k : ℕ) : pack b d (k+1) + b * pack b c k = pack b c (k+1) := by
    induction k with
    | zero => simp [pack, h0]
    | succ k ih =>
      rw [step b d (k+1), step b c (k+1), step b c k, hs, pow_succ]
      rw [step b c k] at ih
      linear_combination ih
  induction m with
  | zero => exact ⟨0, by simp [pack]⟩
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q + d m * rep b m, ?_⟩
    rw [rep_succ hb, ← aux, step b d m, pow_succ]
    linear_combination b * hq

private lemma interval : α ∈ Set.Ico (0 : ℝ) 1 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg 2
  unfold α
  constructor <;> nlinarith

private lemma irr : Irrational α := by
  simpa [α] using irrational_sqrt_two.sub_intCast 1

private lemma alg : IsAlgebraic ℚ α := by
  have h : IsAlgebraic ℚ (Real.sqrt 2) := by
    apply IsAlgebraic.of_pow (by decide : 0 < (2 : ℕ))
    rw [Real.sq_sqrt (by norm_num)]
    simpa only [one_add_one_eq_two] using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℝ)).add isAlgebraic_one
  exact h.sub isAlgebraic_one

noncomputable section

private def X (k : ℕ) := ⌊α * (2:ℝ)^k⌋₊
private def d (k : ℕ) := X k % 2
private def c (k : ℕ) := ∑ i ∈ range k, d (i+1)

private lemma small (k : ℕ) : X k < 2^k := by
  unfold X
  rw [Nat.floor_lt' (by positivity)]
  push_cast
  exact mul_lt_of_lt_one_left (by positivity) interval.2

private lemma dz : d 0 = 0 := by
  have h := small 0
  simp only [pow_zero] at h
  unfold d
  omega

private lemma cb (k : ℕ) : c k ≤ k := by
  induction k with
  | zero => simp [c]
  | succ k ih =>
    unfold c at *
    rw [sum_range_succ]
    unfold d at *
    omega

private lemma cs (k : ℕ) : c (k+1) = c k + d (k+1) := sum_range_succ _ _

private lemma cm : Monotone c := monotone_nat_of_le_succ (fun k => by rw [cs]; omega)

private lemma divX (k l : ℕ) : X (k+l) / 2^l = X k := by
  unfold X
  rw [← Nat.floor_div_natCast, pow_add]
  push_cast
  rw [← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]

private lemma xs (k : ℕ) : X (k+1) = 2 * X k + d (k+1) := by
  have h := divX k 1
  rw [pow_one] at h
  unfold d
  omega

private lemma flat (k l : ℕ) (h : c (k+l) = c k) : X (k+l) = X k * 2^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc, cs] at h
    have hh := cm (show k ≤ k+l by omega)
    rw [← Nat.add_assoc, xs, ih (by omega), show d (k+l+1) = 0 by omega, pow_succ]
    ring

private lemma separation (k : ℕ) :
    1 ≤ (α * (2:ℝ)^k - X k) * (4 * 2^k) := by
  let t : ℝ := 2^k
  let x : ℝ := X k
  have ht : 0 < t := by unfold t; positivity
  have hx : 0 ≤ x := by unfold x; positivity
  have hlt : x < α * t := by
    have he : x ≤ α * t := Nat.floor_le (mul_nonneg interval.1 ht.le)
    refine lt_of_le_of_ne he ?_
    intro e
    apply irr.ne_rat ((X k : ℚ) / 2^k)
    push_cast
    exact (eq_div_iff ht.ne').mpr e.symm
  have hs : (α+1)^2 = 2 := by
    simp only [α, sub_add_cancel]
    exact Real.sq_sqrt (by norm_num)
  have hl : (x + t)^2 < 2 * t^2 := by
    calc
      _ < ((α+1)*t)^2 := by nlinarith
      _ = _ := by rw [mul_pow, hs]
  have hn : (X k + 2^k)^2 < 2 * (2^k)^2 := by
    unfold x t at hl
    exact_mod_cast hl
  have hi : (x+t)^2 + 1 ≤ 2 * t^2 := by
    unfold x t
    exact_mod_cast Nat.succ_le_of_lt hn
  have hau : α * t < t := mul_lt_of_lt_one_left ht interval.2
  change 1 ≤ (α * t - x) * (4 * t)
  calc
    1 ≤ 2*t^2 - (x+t)^2 := by linarith
    _ = (α*t-x) * (α*t+x+2*t) := by linear_combination -t^2 * hs
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)

private lemma gap (k : ℕ) (hk : 1 ≤ k) : c k < c (k*4) := by
  have h := cm (show k ≤ k*4 by omega)
  by_contra! bad
  have he : c (k+3*k) = c k := by rw [show k+3*k = k*4 by omega]; omega
  have e := flat k (3*k) he
  have hlt := Nat.lt_floor_add_one (α * (2:ℝ)^(k+3*k))
  change α * (2:ℝ)^(k+3*k) < (X (k+3*k) : ℝ) + 1 at hlt
  rw [e, pow_add] at hlt
  push_cast at hlt
  have hu : (4:ℝ) * 2^k ≤ 2^(3*k) := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hd : 0 ≤ α * (2:ℝ)^k - X k :=
    sub_nonneg.mpr (Nat.floor_le (mul_nonneg interval.1 (by positivity)))
  have := (separation k).trans (mul_le_mul_of_nonneg_left hu hd)
  nlinarith

private lemma enough (n : ℕ) : n ≤ c (4^n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pow_succ]
    exact ih.trans_lt (gap _ (by exact Nat.one_le_pow _ _ (by decide)))

private lemma exists_pos (n : ℕ) : ∃ k, n ≤ c k := ⟨_, enough n⟩
private def pos (n : ℕ) := Nat.find (exists_pos n)

private lemma at_pos (n : ℕ) : c (pos n) = n := by
  have h : n ≤ c (pos n) := Nat.find_spec (exists_pos n)
  generalize he : pos n = k at *
  cases k with
  | zero => simp [c] at h ⊢; exact h.symm
  | succ k =>
    have hh : k < pos n := by omega
    have hi : ¬ n ≤ c k := Nat.find_min (exists_pos n) hh
    rw [cs] at *
    unfold d at *
    omega

private lemma increasing : StrictMono pos := by
  intro i j hij
  by_contra! h
  have := cm h
  rw [at_pos, at_pos] at this
  omega

private lemma rank_iff (n i : ℕ) : pos n ≤ i ↔ n ≤ c i := by
  constructor
  · intro h
    simpa only [at_pos] using cm h
  · exact fun h => Nat.find_min' (exists_pos n) h

private lemma pack_ext {b m : ℕ} {f g : ℕ → ℕ}
    (h : ∀ i < m, f i = g i) : pack b f m = pack b g m := by
  exact sum_congr rfl (fun i hi => by rw [h i (mem_range.mp hi)])

private lemma get_digits (N b : ℕ) (hb : b = 2 ^ (N + N + 1)) :
    ((X N * rep (2 * b) (N+1)) &&& (2^N * rep b (N+1))) / 2^N =
      pack b d (N+1) := by
  have ht : 2^N < b := hb.symm ▸ Nat.pow_lt_pow_right (by decide) (by omega)
  have hp : 0 < (2:ℕ)^N := by positivity
  have hb2 : 2 ≤ b := by omega
  have hX : X N * rep (2 * b) (N+1) = pack b (fun i => X N * 2^i) (N+1) := by
    rw [const_pack (by omega)]
    simp only [pack, mul_pow, mul_assoc]
  have hl : ∀ i < N + 1, X N * 2^i < b := by
    intro i hi
    have h := Nat.mul_le_mul_right (2^i) (small N).le
    rw [← pow_add] at h
    exact h.trans_lt (by rw [hb]; exact Nat.pow_lt_pow_right (by decide) (by omega))
  rw [hX, const_pack hb2, pack_and ⟨_, hb⟩ hl (fun _ _ => ht)]
  suffices he : pack b (fun i => X N * 2^i &&& 2^N) (N+1) =
      pack b (fun i => 2^N * d i) (N+1) by
    rw [he, scale_pack, Nat.mul_div_cancel_left _ hp]
  apply pack_ext
  intro i hi
  rw [one_mask]
  have e : X N / 2^(N-i) = X i := by
    simpa only [Nat.add_sub_of_le (show i ≤ N by omega)] using divX i (N-i)
  have eq : X N * 2^i / 2^N = X i := by
    have hh : (2:ℕ)^N = 2^i * 2^(N-i) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hh, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity), e]
  rw [eq, d]

private lemma get_counts (N b : ℕ) (hb : b = 2 ^ (N + N + 1)) :
    pack b d (N+1) * rep b (N+1) % b^(N+1) = pack b c (N+1) := by
  have h : N < b := by
    rw [hb]
    exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hb2 : 2 ≤ b := by rw [hb]; exact Nat.le_self_pow (by omega) _
  obtain ⟨q, hq⟩ := totals hb2 d c (by simp [c, dz]) cs (N+1)
  rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  exact bound (fun i hi => (cb i).trans_lt (by omega))

private lemma flag (N n x : ℕ) (hn : n ≤ 2^N) (hx : x < 2^N) :
    ((x + (2^N-n)) &&& 2^N) = 2^N * (if n ≤ x then 1 else 0) := by
  rw [one_mask]
  split
  · rename_i h
    rw [show x + (2^N-n) = x-n + 2^N * 1 by omega,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by omega : x-n < 2^N)]
  · rename_i h
    rw [Nat.div_eq_of_lt (by omega : x+(2^N-n) < 2^N)]

private lemma get_flags (N n b : ℕ) (hn : n ≤ N) (hb : b = 2 ^ (N + N + 1)) :
    ((pack b c (N+1) + (2^N-n) * rep b (N+1)) &&& (2^N * rep b (N+1))) / 2^N =
      pack b (fun i => if pos n ≤ i then 1 else 0) (N+1) := by
  have ht : 2^N * 2 ≤ b := by
    rw [hb, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp : N < 2^N := Nat.lt_two_pow_self
  have hb2 : 2 ≤ b := by omega
  have hl : ∀ i < N+1, c i + (2^N-n) < b := by
    intro i hi
    have := cb i
    omega
  rw [const_pack hb2, const_pack hb2, add_pack, pack_and ⟨_, hb⟩ hl (fun _ _ => by omega)]
  have he : pack b (fun i => (c i + (2^N-n)) &&& 2^N) (N+1) =
      pack b (fun i => 2^N * (if pos n ≤ i then 1 else 0)) (N+1) := by
    apply pack_ext
    intro i hi
    simp only [rank_iff]
    exact flag N n _ (by omega) ((cb i).trans_lt (by omega))
  rw [he, scale_pack, Nat.mul_div_cancel_left _ (by positivity)]

private lemma discard {k b m : ℕ} (hb : 2 ≤ b) (hk : k ≤ m) :
    rep b m - pack b (fun i => if k ≤ i then 1 else 0) m = rep b k := by
  have h : ∀ l, rep b (l+1) = rep b l + b^l := by
    intro l
    simp only [rep, ← Nat.geomSum_eq hb, sum_range_succ]
  induction m, hk using Nat.le_induction with
  | base =>
    have he : pack b (fun i => if k ≤ i then 1 else 0) k = pack b (fun _ => 0) k := by
      exact pack_ext (fun i hi => if_neg (by omega))
    rw [he]
    simp [pack]
  | succ m hm ih =>
    rw [h, step, if_pos hm, mul_one, Nat.add_sub_add_right, ih]

private lemma unpack {k b : ℕ} (hb : 2 ≤ b) (hk : k < b-1) : rep b k % (b-1) = k := by
  have he : 1 ≡ b [MOD b-1] := (Nat.modEq_iff_dvd' (by omega)).mpr (dvd_refl _)
  have hm : (∑ i ∈ range k, b^i) ≡ (∑ _i ∈ range k, 1) [MOD b-1] := by
    apply Nat.ModEq.sum
    intro i _
    simpa using he.symm.pow i
  simp only [sum_const, card_range, smul_eq_mul, mul_one, Nat.geomSum_eq hb] at hm
  exact Eq.trans hm (Nat.mod_eq_of_lt hk)

private lemma int_prefix (N : ℕ) : Nat.sqrt (2 * (2^N)^2) - 2^N = X N := by
  have he : Nat.sqrt (2 * (2^N)^2) = X N + 2^N := by
    have hl : (X N : ℝ) ≤ α * 2^N := Nat.floor_le (mul_nonneg interval.1 (by positivity))
    have hu : α * (2:ℝ)^N < (X N : ℝ) + 1 := Nat.lt_floor_add_one _
    have hq : ((α+1)*2^N)^2 = 2*((2:ℝ)^N)^2 := by
      rw [mul_pow, show (α+1)^2 = 2 by simp [α]]
    have h1 : ((X N : ℝ) + 2^N)^2 ≤ 2*((2:ℝ)^N)^2 := by
      rw [← hq]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 2*((2:ℝ)^N)^2 < ((X N : ℝ) + 2^N + 1)^2 := by
      rw [← hq]
      have ha := interval.1
      exact pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.sqrt_lt, Nat.succ_eq_add_one, ← sq]
      exact_mod_cast h2
    · rw [Nat.le_sqrt, ← sq]
      exact_mod_cast h1
  omega

private lemma formula (n : ℕ) : φ n = pos n := by
  let N : ℕ := 4^n
  let b : ℕ := 2^(N+N+1)
  have hb : b = 2^(N+N+1) := rfl
  have hn : n ≤ N := (enough n).trans (cb N)
  have hp : pos n ≤ N := (rank_iff n N).mpr (enough n)
  have hu : N+N+1 < b := Nat.lt_two_pow_self
  have hb2 : 2 ≤ b := by omega
  have hpk : pos n < b - 1 := by omega
  unfold φ
  dsimp only
  rw [int_prefix N, get_digits N b hb, get_counts N b hb, get_flags N n b hn hb,
    discard hb2 (Nat.le_succ_of_le hp), unpack hb2 hpk]

private lemma partial_sum (k : ℕ) :
    ∑ i ∈ range (c k), 1 / (2:ℝ)^φ (i+1) = (X k : ℝ) / 2^k := by
  induction k with
  | zero =>
    have h := small 0
    rw [pow_zero] at h
    simp [c, show X 0 = 0 by omega]
  | succ k ih =>
    rw [cs, xs]
    have hd : d (k+1) < 2 := Nat.mod_lt _ (by decide)
    rcases show d (k+1) = 0 ∨ d (k+1) = 1 by omega with h | h
    · rw [h, add_zero, add_zero, ih, pow_succ]
      push_cast
      field_simp
    · have hpos : pos (c k+1) = k+1 := by
        have hl : ¬ pos (c k+1) ≤ k := by rw [rank_iff]; omega
        have hu : pos (c k+1) ≤ k+1 := by rw [rank_iff, cs, h]
        omega
      rw [h, sum_range_succ, ih, formula, hpos, pow_succ]
      push_cast
      field_simp

private lemma trunc_limit : Tendsto (fun k : ℕ => (X k : ℝ) / 2^k) atTop (𝓝 α) := by
  have hz : Tendsto (fun k : ℕ => 1 / (2:ℝ)^k) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hl : Tendsto (fun k : ℕ => α - 1/(2:ℝ)^k) atTop (𝓝 α) := by
    simpa using (tendsto_const_nhds (x := α)).sub hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
  · intro k
    change α - 1/(2:ℝ)^k ≤ (X k : ℝ) / 2^k
    rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    have h : α * (2:ℝ)^k < (X k : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  · intro k
    change (X k : ℝ) / 2^k ≤ α
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le (mul_nonneg interval.1 (by positivity))

private lemma series : HasSum (fun i : ℕ => 1 / (2:ℝ)^φ (i+1)) α := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity)]
  apply (trunc_limit.comp increasing.tendsto_atTop).congr'
  exact Eventually.of_forall (fun i => by
    simpa only [at_pos, Function.comp_apply] using (partial_sum (pos i)).symm)

end

theorem solved : StrictMono φ ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧ Irrational α ∧
    IsAlgebraic ℚ α ∧ HasSum (fun i : ℕ => 1 / (2 : ℝ) ^ φ (i + 1)) α := by
  exact ⟨by rw [funext formula]; exact increasing, interval, irr, alg, series⟩

end BinaryPositions

theorem OMA.solution : type_of% @OMA.S_mo_381308_c2.main := BinaryPositions.solved
