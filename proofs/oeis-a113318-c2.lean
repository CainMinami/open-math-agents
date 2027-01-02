import OMAStatements.S_oeis_a113318_c2
import Mathlib

open OMA.S_oeis_a113318_c2

namespace ExclusionaryPowers

/-! 一般情形。数位和满足次可加性和次可乘性。
把加法中的进位总数写成各位截断商之和的差，可以直接控制进位造成的损失。 -/

open Finset

lemma carrySum {b : ℕ} (hb : 1 < b) (x k : ℕ) (hk : Nat.log b x + 1 ≤ k) :
    (b - 1) * ∑ i ∈ range k, x / b ^ (i + 1) = x - (Nat.digits b x).sum := by
  rw [← Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits (p := b)]
  congr 1
  symm
  apply Finset.sum_subset (Finset.range_mono hk)
  intro i _ hi
  have hi' : Nat.log b x + 1 ≤ i := Nat.le_of_not_lt (fun h => hi (mem_range.mpr h))
  exact Nat.div_eq_of_lt ((Nat.lt_pow_succ_log_self hb x).trans_le
    (Nat.pow_le_pow_right (by omega) (by omega)))

lemma sumAdd {b : ℕ} (hb : 1 < b) (x y : ℕ) :
    (Nat.digits b (x + y)).sum ≤ (Nat.digits b x).sum + (Nat.digits b y).sum := by
  let k := Nat.log b (x + y) + 1
  have hx := carrySum hb x k (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_add_right x y)))
  have hy := carrySum hb y k (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_add_left y x)))
  have hz := carrySum hb (x + y) k le_rfl
  have h : x - (Nat.digits b x).sum + (y - (Nat.digits b y).sum) ≤
      x + y - (Nat.digits b (x + y)).sum := by
    rw [← hx, ← hy, ← hz, ← mul_add, ← Finset.sum_add_distrib]
    apply Nat.mul_le_mul_left
    apply Finset.sum_le_sum
    intro i _
    exact Nat.div_add_div_le_add_div
  have := Nat.digit_sum_le b (x + y)
  omega

lemma sumScale {b : ℕ} (hb : 1 < b) (d y : ℕ) :
    (Nat.digits b (d * y)).sum ≤ d * (Nat.digits b y).sum := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (sumAdd hb _ _).trans (Nat.add_le_add_right ih _)

lemma sumMul {b : ℕ} (hb : 1 < b) (x y : ℕ) :
    (Nat.digits b (x * y)).sum ≤ (Nat.digits b x).sum * (Nat.digits b y).sum := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · simp [hx]
    have shift (z : ℕ) : (Nat.digits b (b * z)).sum = (Nat.digits b z).sum := by
      by_cases hz : z = 0
      · simp [hz]
      rw [Nat.digits_base_mul hb (Nat.pos_of_ne_zero hz)]
      simp
    have eq : x * y = x % b * y + b * (x / b * y) := by
      rw [← mul_assoc, ← add_mul, Nat.mod_add_div]
    rw [eq, Nat.digits_def' hb (Nat.pos_of_ne_zero hx), List.sum_cons, add_mul]
    refine (sumAdd hb _ _).trans (Nat.add_le_add (sumScale hb _ _) ?_)
    rw [shift]
    exact ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hx) hb)

lemma sumPow {b : ℕ} (hb : 1 < b) (m e : ℕ) :
    (Nat.digits b (m ^ e)).sum ≤ (Nat.digits b m).sum ^ e := by
  induction e with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Nat.digit_sum_le b 1
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (sumMul hb _ _).trans (Nat.mul_le_mul_right _ ih)

lemma length_le_sum (xs : List ℕ) (h : 0 ∉ xs) : xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at h
    have := ih h.2
    simp only [List.length_cons, List.sum_cons]
    omega

lemma growth (k e : ℕ) : e * k + 1 ≤ (k + 1) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
    nlinarith [Nat.zero_le (e * k * k)]

/-- 根无 0 时直接估计根的位数。根含 0 时，幂的每个数位都至少为 1。 -/
theorem digitBound (b e m : ℕ) (hb : 1 < b) (_he : 0 < e) (hm : 0 < m)
    (hex : ∀ d ∈ Nat.digits b (m ^ e), d ∉ Nat.digits b m) :
    e * Nat.log b m < (Nat.digits b m).sum ^ e := by
  by_cases hz : 0 ∈ Nat.digits b m
  · have hp : 0 ∉ Nat.digits b (m ^ e) := fun h => hex 0 h hz
    have hlen : e * Nat.log b m < (Nat.digits b (m ^ e)).length := by
      rw [Nat.lt_digits_length_iff hb, mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (Nat.pow_log_le_self b hm.ne') e
    exact hlen.trans_le ((length_le_sum _ hp).trans (sumPow hb m e))
  · have hlen := length_le_sum _ hz
    rw [Nat.length_digits b m hb hm.ne'] at hlen
    exact lt_of_lt_of_le (Nat.lt_succ_self _) ((growth _ _).trans (Nat.pow_le_pow_left hlen e))

lemma eraseZeros (xs : List ℕ) : (xs.filter (· != 0)).sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = 0 <;> simp [hx, ih]

lemma sumBound {b m : ℕ} (hb : 1 < b)
    (hn : ((Nat.digits b m).filter (· != 0)).Nodup) :
    (Nat.digits b m).sum ≤ ∑ d ∈ range b, d := by
  let xs := (Nat.digits b m).filter (· != 0)
  have hs : xs.toFinset ⊆ range b := by
    intro x hx
    exact mem_range.mpr (Nat.digits_lt_base hb (List.mem_filter.mp (List.mem_toFinset.mp hx)).1)
  have h := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hs
  rw [List.sum_toFinset _ hn] at h
  simpa [eraseZeros] using h

/-! 十进制部分沿用父版 oeis-a113318 的低位同余思路。每次只比较新增的
两个数字与已经读入的两列数字。0 在根中可以无限重复，故不能按十个位置截断。 -/

/-- 非零数字互异时数位和至多为 45。计入个位及初始空串后所需的层数。 -/
def upper : ℕ := 45 ^ 4 / 4 + 2

def shortDigits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: shortDigits f (n / 10)

/-- 只有最高位非零时才检查整个四次方，避免把前导 0 当作根的数字。 -/
def terminal (k s : ℕ) (xs : List ℕ) : Bool :=
  if 10 ^ k ≤ 10 * s then
    if (shortDigits (4 * k) (s ^ 4)).all (fun d => !xs.contains d)
    then (8009 :: terms).contains s else true
  else true

/-- s 是根的低 k 位，xs 和 ys 分别记录根与四次方的低 k 位。
每次由模 10^(k+1) 的同余性确定幂的新一位。到达层数上限时不再检查，
引理 enough 和 follow 保证任何解都在此前被检查。 -/
def check : ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _ => true
  | f + 1, k, s, xs, ys =>
    terminal k s xs && (List.range 10).all fun d =>
      if (d == 0 || !xs.contains d) && !ys.contains d then
        let t := s + 10 ^ k * d
        let p := t ^ 4 / 10 ^ k % 10
        if !(d :: xs).contains p then check f (k + 1) t (d :: xs) (p :: ys)
        else true
      else true

lemma enough (m : ℕ) (hm : 0 < m) (hn : ((Nat.digits 10 m).filter (· != 0)).Nodup)
    (hex : ∀ d ∈ Nat.digits 10 (m ^ 4), d ∉ Nat.digits 10 m) :
    (Nat.digits 10 m).length < upper := by
  have hsum : (Nat.digits 10 m).sum ≤ 45 :=
    (sumBound (by decide) hn).trans (by decide)
  have h := (digitBound 10 4 m (by decide) (by decide) hm hex).trans_le
    (Nat.pow_le_pow_left hsum 4)
  rw [Nat.length_digits 10 m (by decide) hm.ne']
  unfold upper
  omega

/-- 从高到低存储最低的 k 个位置，因此每轮可在表头加一个数字。 -/
def low : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => n / 10 ^ k % 10 :: low k n

lemma low_shift (k n : ℕ) : low (k + 1) n = low k (n / 10) ++ [n % 10] := by
  induction k with
  | zero => simp [low]
  | succ k ih =>
    rw [low, ih, low, Nat.div_div_eq_div_mul, pow_succ']
    rfl

lemma low_full (k n : ℕ) (hk : (Nat.digits 10 n).length = k) :
    low k n = (Nat.digits 10 n).reverse := by
  induction k generalizing n with
  | zero => simp [low, List.length_eq_zero_iff.mp hk]
  | succ k ih =>
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
    rw [Nat.digits_def' (by decide) hn] at hk ⊢
    rw [low_shift, ih _ (Nat.succ.inj hk), List.reverse_cons]

lemma low_sub (n k j : ℕ) (hk : k ≤ j) : (low k n).Sublist (low j n) := by
  induction j with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact List.Sublist.refl _
  | succ j ih =>
    by_cases h : k = j + 1
    · subst k; exact List.Sublist.refl _
    rw [low]
    exact (ih (by omega)).cons _

lemma low_digits (n k : ℕ) (hk : k ≤ (Nat.digits 10 n).length) :
    (low k n).Sublist (Nat.digits 10 n).reverse := by
  rw [← low_full _ n rfl]
  exact low_sub _ _ _ hk

lemma shortDigits_eq (f n : ℕ) (hn : n < 10 ^ f) :
    shortDigits f n = Nat.digits 10 n := by
  induction f generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, shortDigits]
  | succ f ih =>
    by_cases hz : n = 0
    · simp [hz, shortDigits]
    rw [shortDigits, if_neg hz, Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hz), ih]
    rwa [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]

lemma nextPower (m k : ℕ) :
    (m % 10 ^ (k + 1)) ^ 4 / 10 ^ k % 10 = m ^ 4 / 10 ^ k % 10 := by
  rw [← Nat.mod_mul_right_div_self, ← pow_succ, ← Nat.pow_mod, pow_succ 10 k,
    Nat.mod_mul_right_div_self]

lemma absent {d : ℕ} {xs : List ℕ} (h : d ∉ xs) : (!xs.contains d) = true := by
  cases he : xs.contains d with
  | false => rfl
  | true => exact (h (List.contains_iff_mem.mp he)).elim

/-- 每条真实的解路径都会通过两个新增数字的检查。 -/
lemma advance (m k f : ℕ)
    (hn : ((low (k + 1) m).filter (· != 0)).Nodup)
    (he : ∀ a ∈ low (k + 1) (m ^ 4), a ∉ low (k + 1) m)
    (hc : check (f + 1) k (m % 10 ^ k) (low k m) (low k (m ^ 4)) = true) :
    check f (k + 1) (m % 10 ^ (k + 1)) (low (k + 1) m) (low (k + 1) (m ^ 4)) = true := by
  let d := m / 10 ^ k % 10
  let p := m ^ 4 / 10 ^ k % 10
  change ((d :: low k m).filter (· != 0)).Nodup at hn
  change ∀ a ∈ p :: low k (m ^ 4), a ∉ d :: low k m at he
  have hd : (d == 0 || !(low k m).contains d) = true := by
    by_cases hz : d = 0
    · simp [hz]
    have hne : (d != 0) = true := by simp [hz]
    simp only [List.filter_cons, hne, if_true, List.nodup_cons] at hn
    have : d ∉ low k m := fun h => hn.1 (List.mem_filter.mpr ⟨h, hne⟩)
    rw [absent this, Bool.or_true]
  have hdy : d ∉ low k (m ^ 4) := fun h =>
    he d (List.mem_cons_of_mem _ h) (List.mem_cons_self ..)
  have hp : p ∉ d :: low k m := he p (List.mem_cons_self ..)
  rw [check, Bool.and_eq_true, List.all_eq_true] at hc
  have child := hc.2 d (mem_range.mpr (Nat.mod_lt _ (by decide)))
  have ht : m % 10 ^ k + 10 ^ k * d = m % 10 ^ (k + 1) := Nat.mod_pow_succ.symm
  have hpow : (m % 10 ^ (k + 1)) ^ 4 / 10 ^ k % 10 = p := nextPower m k
  simp only [hd, absent hdy, Bool.and_self, if_true, ht, hpow, absent hp] at child
  exact child

lemma finish (m k : ℕ) (hm : 0 < m) (hk : (Nat.digits 10 m).length = k)
    (he : ∀ d ∈ Nat.digits 10 (m ^ 4), d ∉ Nat.digits 10 m)
    (ht : terminal k m (low k m) = true) : m ∈ 8009 :: terms := by
  subst k
  have hs := Nat.base_pow_length_digits_le 10 m (by decide) hm.ne'
  have hpow : m ^ 4 < 10 ^ (4 * (Nat.digits 10 m).length) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_base_pow_length_digits (by decide)) (by decide)
  have hall : (Nat.digits 10 (m ^ 4)).all (fun d => !(Nat.digits 10 m).reverse.contains d) = true :=
    List.all_eq_true.mpr fun d hd => absent (fun h => he d hd (List.mem_reverse.mp h))
  rw [terminal, if_pos hs, shortDigits_eq _ _ hpow, low_full _ m rfl, if_pos hall] at ht
  exact List.contains_iff_mem.mp ht

lemma follow (N : ℕ) (cert : check N 0 0 [] [] = true) (m : ℕ) (hm : 0 < m)
    (hn : ((Nat.digits 10 m).filter (· != 0)).Nodup)
    (he : ∀ d ∈ Nat.digits 10 (m ^ 4), d ∉ Nat.digits 10 m) :
    (Nat.digits 10 m).length < N → m ∈ 8009 :: terms := by
  intro hlen
  have hle := Nat.le_length_digits_le 10 m (m ^ 4) (Nat.le_self_pow (by decide) m)
  have live (k : ℕ) (hk : k ≤ (Nat.digits 10 m).length) :
      check (N - k) k (m % 10 ^ k) (low k m) (low k (m ^ 4)) = true := by
    induction k with
    | zero => simpa only [Nat.sub_zero, pow_zero, Nat.mod_one, low] using cert
    | succ k ih =>
      have hpre := ih (by omega)
      rw [show N - k = N - (k + 1) + 1 by omega] at hpre
      apply advance m k _ _ _ hpre
      · apply ((low_digits m _ hk).filter _).nodup
        rwa [List.filter_reverse, List.nodup_reverse]
      · intro a ha ha'
        exact he a (List.mem_reverse.mp ((low_digits _ _ (hk.trans hle)).subset ha))
          (List.mem_reverse.mp ((low_digits _ _ hk).subset ha'))
  have hf := live _ le_rfl
  rw [Nat.mod_eq_of_lt (Nat.lt_base_pow_length_digits (by decide)),
    show N - (Nat.digits 10 m).length = N - (Nat.digits 10 m).length - 1 + 1 by omega,
    check, Bool.and_eq_true] at hf
  exact finish m _ hm rfl he hf.1

set_option maxHeartbeats 2000000 in
theorem certified : check upper 0 0 [] [] = true := by decide +kernel

lemma complete (m : ℕ) (hm : 0 < m)
    (hn : ((Nat.digits 10 m).filter (· != 0)).Nodup)
    (he : ∀ d ∈ Nat.digits 10 (m ^ 4), d ∉ Nat.digits 10 m) :
    m ∈ 8009 :: terms :=
  follow upper certified m hm hn he (enough m hm hn he)

lemma listed (m : ℕ) (h : m ∈ terms) :
    0 < m ∧ (Nat.digits 10 m).Nodup ∧
      ∀ d ∈ Nat.digits 10 (m ^ 4), d ∉ Nat.digits 10 m := by
  simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    refine ⟨by norm_num, by norm_num, by norm_num⟩

lemma exceptional :
    0 < (8009 : ℕ) ∧ ((Nat.digits 10 8009).filter (· != 0)).Nodup ∧
      ∀ d ∈ Nat.digits 10 (8009 ^ 4), d ∉ Nat.digits 10 8009 := by
  refine ⟨by decide, ?_, by norm_num⟩
  norm_num

end ExclusionaryPowers

open ExclusionaryPowers

theorem OMA.solution : type_of% @OMA.S_oeis_a113318_c2.main := by
  refine ⟨?_, ?_, digitBound⟩
  · ext m
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hm, hn, he⟩
      rcases List.mem_cons.mp (complete m hm (hn.filter _) he) with h | h
      · subst m
        norm_num at hn
      · exact h
    · exact listed m
  · ext m
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hm, hn, he⟩
      exact complete m hm hn he
    · intro h
      rcases List.mem_cons.mp h with rfl | h
      · exact exceptional
      · obtain ⟨hm, hn, he⟩ := listed m h
        exact ⟨hm, hn.filter _, he⟩
