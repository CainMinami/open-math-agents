import OMAStatements.S_oeis_a289075_c2

/-!
分块思路取自 @ceejcake 对 OEIS A289077 的证明
https://github.com/lefttosolve2/open-math-agents/pull/86479 。
这里将起始段也作为一块，研究每块迭代后的零数、长度和任意前缀的误差。
-/
open OMA.S_oeis_a289075_c2 Filter Topology

namespace A289075

inductive B where
  | a | b | c | d | e | f | g | r

def word : ℕ → B → List Bool
  | 0, .a => [true]
  | 0, .b => [false, true, true]
  | 0, .c => [false, false, true, true]
  | 0, .d => [false, false, false, true, true]
  | 0, .e => [false, false, true, false, true, true]
  | 0, .f => [false, false, false, false, true, false, true, true]
  | 0, .g => [false, false, false, false, true, false, false, true, true]
  | 0, .r => [false, false, true, false, true, false, false, true, false, false, false, true, true, false, false, true, false, false, true, true]
  | k+1, .a => word k .a
  | k+1, .b => word k .c
  | k+1, .c => word k .d ++ word k .a
  | k+1, .d => word k .f
  | k+1, .e => word k .d ++ word k .b ++ word k .a
  | k+1, .f => word k .g ++ word k .b ++ word k .a
  | k+1, .g => word k .g ++ word k .e
  | k+1, .r => word k .r ++ word k .a ++ word k .d ++ word k .e

/- 除起始块 r 外，每个切口前都有一个 1。读到这个 1 时输出的首位
仍为 1，剩余的输出由 rest 给出。shift 对任意后缀证明切口处的兼容性。 -/
def rest : List Bool → List Bool
  | [] => []
  | true :: w => true :: rest w
  | false :: w => false :: false :: step w

lemma lead (w) : step (true :: w) = true :: rest w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [step, rest, ih]

def scan : B → List Bool → List Bool
  | .r => step
  | _ => rest

lemma shift (k : ℕ) (i : B) (w : List Bool) :
    scan i (word k i ++ w) = word (k+1) i ++ rest w := by
  induction k generalizing i w with
  | zero =>
    cases i <;> simp only [scan, word, List.cons_append, List.nil_append, rest, step, lead]
  | succ k ih =>
    have ha := ih .a
    have hb := ih .b
    have hc := ih .c
    have hd := ih .d
    have he := ih .e
    have hf := ih .f
    have hg := ih .g
    have hr := ih .r
    simp only [scan] at ha hb hc hd he hf hg hr
    cases i <;> simp only [scan, word, List.append_assoc, ha, hb, hc, hd, he, hf, hg, hr]

lemma stable (k : ℕ) : word k .r <+: iter (k+5) := by
  induction k with
  | zero => exact ⟨[true,false,false,false,true,true,false,false,true,false], rfl⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    change ∃ t, word (k+1) .r ++ t = step (iter (k+5))
    rw [← hw]
    exact ⟨_, (shift k .r w).symm⟩

lemma persists (k : ℕ) : ∀ᶠ i in atTop, word k .r <+: iter i := by
  filter_upwards [eventually_ge_atTop (k+5)] with i hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show k + 5 + j = k + j + 5 by omega]
  apply List.IsPrefix.trans _ (stable _)
  clear hi
  induction j with
  | zero => exact List.prefix_refl _
  | succ j ih =>
    apply ih.trans
    rw [Nat.add_succ, word, List.append_assoc, List.append_assoc]
    exact List.prefix_append _ _

lemma splitPref {u v w : List Bool} (h : u <+: v ++ w) :
    u <+: v ∨ ∃ q, q <+: w ∧ u = v ++ q := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append v w) with h' | ⟨q, rfl⟩
  · exact .inl h'
  · obtain ⟨s, hs⟩ := h
    rw [List.append_assoc] at hs
    exact .inr ⟨q, ⟨s, List.append_cancel_left hs⟩, rfl⟩

/- score 可加。Safe 同时保存整块及块内任意前缀的下界。
起始块的前缀下界为零，故任意零位置 p 都满足 2p ≤ 5n。 -/
def score (u : List Bool) : ℤ := 5 * (u.count false : ℤ) - 2 * u.length

lemma score_add (u v) : score (u ++ v) = score u + score v := by
  simp [score, List.count_append]
  ring

def credit : B → ℤ
  | .a => -2
  | .b => -1
  | .c => 2
  | .d => 5
  | .e => 2
  | .f => 9
  | .g => 12
  | .r => 20

def Safe (w : List Bool) (x y : ℤ) : Prop :=
  x ≤ score w ∧ ∀ u, u <+: w → y ≤ score u

lemma joinSafe {w v x y x' y'} (h : Safe w x y) (g : Safe v x' y') :
    Safe (w ++ v) (x+x') (min y (x+y')) := by
  constructor
  · rw [score_add]
    exact add_le_add h.1 g.1
  · intro u hu
    rcases splitPref hu with h' | ⟨q,hq,rfl⟩
    · exact le_trans (min_le_left _ _) (h.2 u h')
    · rw [score_add]
      exact le_trans (min_le_right _ _) (add_le_add h.1 (g.2 q hq))

lemma weaken {w x y x' y'} (h : Safe w x y) (hx : x' ≤ x) (hy : y' ≤ y) :
    Safe w x' y' := ⟨hx.trans h.1, fun u hu => hy.trans (h.2 u hu)⟩

lemma safe (k : ℕ) (i : B) : Safe (word k i) (credit i) (if i matches .r then 0 else -2) := by
  induction k generalizing i with
  | zero =>
    constructor
    · cases i <;> decide
    · intro u hu
      have hl := hu.length_le
      rw [List.prefix_iff_eq_take.mp hu]
      generalize u.length = n at hl ⊢
      cases i <;> simp only [word, List.length_cons, List.length_nil] at hl <;>
        interval_cases n <;> decide
  | succ k ih =>
    cases i with
    | a => exact weaken (ih .a) (by decide) (by decide)
    | b => exact weaken (ih .c) (by decide) (by decide)
    | c => exact weaken (joinSafe (ih .d) (ih .a)) (by decide) (by decide)
    | d => exact weaken (ih .f) (by decide) (by decide)
    | e => exact weaken (joinSafe (joinSafe (ih .d) (ih .b)) (ih .a)) (by decide) (by decide)
    | f => exact weaken (joinSafe (joinSafe (ih .g) (ih .b)) (ih .a)) (by decide) (by decide)
    | g => exact weaken (joinSafe (ih .g) (ih .e)) (by decide) (by decide)
    | r => exact weaken (joinSafe (joinSafe (joinSafe (ih .r) (ih .a)) (ih .d)) (ih .e)) (by decide) (by decide)

def Z (k : ℕ) (i : B) : ℕ := (word k i).count false
def L (k : ℕ) (i : B) : ℕ := (word k i).length

lemma zrec (k : ℕ) (i : B) : Z (k+5) i = 2 * Z (k+3) i + Z k i := by
  induction k generalizing i with
  | zero => cases i <;> decide +kernel
  | succ k ih =>
    rw [show k+1+5 = k+5+1 by omega, show k+1+3 = k+3+1 by omega]
    generalize k+5 = p at ih ⊢
    generalize k+3 = q at ih ⊢
    unfold Z at *
    cases i <;> simp only [word, List.count_append, ih] <;> ring

lemma lrec (k : ℕ) (i : B) : L (k+1) i = L k i + Z k i := by
  induction k generalizing i with
  | zero => cases i <;> decide +kernel
  | succ k ih =>
    have h (p q) (H : ∀ j, L p j = L q j + Z q j) :
        L (p+1) i = L (q+1) i + Z (q+1) i := by
      unfold L Z at *
      cases i <;> simp only [word, List.count_append, List.length_append, H] <;> ring
    exact h _ _ ih

lemma growth (k : ℕ) : (1.5 : ℝ)^k ≤ Z k .r := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 5
    · have hz : 10 ≤ Z k .r := by interval_cases k <;> decide +kernel
      apply le_trans _ (show (10 : ℝ) ≤ Z k .r by exact_mod_cast hz)
      interval_cases k <;> norm_num
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ k by omega)
    rw [zrec, pow_add]
    push_cast
    have h₁ := ih j (by omega)
    have h₂ := ih (j+3) (by omega)
    rw [pow_add] at h₂
    linarith [show 0 ≤ (1.5 : ℝ)^j by positivity]

def err (t : ℝ) (w : List Bool) : ℝ := (t-1) * w.length - w.count false

lemma err_add (t : ℝ) (u v) : err t (u ++ v) = err t u + err t v := by
  simp [err, List.count_append]
  ring

def D (t : ℝ) (k : ℕ) (i : B) : ℝ := err t (word k i)

def poly (t : ℝ) : ℝ := t^5 - 2*t^3 - 1

lemma root_exists : ∃ t : ℝ, (1.51287 ≤ t ∧ t ≤ 1.51288) ∧ poly t = 0 := by
  apply intermediate_value_Icc (by norm_num : (1.51287 : ℝ) ≤ 1.51288)
    (show ContinuousOn poly _ by unfold poly; fun_prop)
  norm_num [Set.mem_Icc, poly]

/- 由 lrec 可知 D(k) = t L(k) - L(k+1)，消去了主根 t 对应的指数项。
用 zrec 展开八步后，下式两边之差正好是 3 Z(k) poly(t)。
取八步是为了使各系数绝对值乘以相应的 1.48^j 后，和小于 1.48^8。 -/
set_option maxHeartbeats 1000000 in
lemma drec (t : ℝ) (ht : poly t = 0) (k : ℕ) (i : B) :
    D t (k+8) i =
      (3*t^4-6*t^2-3)*D t k i +
      (-3*t^4+3*t^3+6*t^2-6*t+2)*D t (k+1) i +
      (-3*t^3+3*t^2+6*t-6)*D t (k+2) i +
      (-3*t^2+3*t+1)*D t (k+3) i +
      (7-3*t)*D t (k+4) i := by
  have de (j) : D t j i = (t-1) * L j i - Z j i := rfl
  have z5 := zrec k i
  have z6 := zrec (k+1) i
  have z7 := zrec (k+2) i
  have z8 := zrec (k+3) i
  simp only [Nat.add_assoc, Nat.reduceAdd] at z6 z7 z8
  simp only [de, lrec, z8, z7, z6, z5]
  push_cast
  unfold poly at ht
  linear_combination 3 * (Z k i : ℝ) * ht

lemma short (k : ℕ) (i : B) : L k i ≤ 20 * 2^k := by
  induction k with
  | zero => cases i <;> decide
  | succ k ih =>
    rw [lrec, pow_succ]
    have h : Z k i ≤ L k i := List.count_le_length
    omega

lemma basic {t : ℝ} (ht : 1.51287 ≤ t ∧ t ≤ 1.51288) (w : List Bool) :
    |err t w| ≤ w.length := by
  have h : (w.count false : ℝ) ≤ w.length := by exact_mod_cast List.count_le_length
  have h₀ : 0 ≤ (w.count false : ℝ) := by positivity
  have h₁ : 0 ≤ (w.length : ℝ) := by positivity
  unfold err
  rw [abs_le]
  constructor <;> nlinarith [ht.1, ht.2]

lemma plusAbs {a b x y : ℝ} (ha : |a| ≤ x) (hb : |b| ≤ y) :
    |a+b| ≤ x+y := (abs_add_le _ _).trans (add_le_add ha hb)

lemma prodAbs {a b x y : ℝ} (ha : |a| ≤ x) (hb : |b| ≤ y) :
    |a*b| ≤ x*y := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

set_option maxHeartbeats 1200000 in
lemma blockBound {t : ℝ} (ht : 1.51287 ≤ t ∧ t ≤ 1.51288) (hp : poly t = 0)
    (k : ℕ) (i : B) : |D t k i| ≤ 3000 * 1.48^k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 8
    · have hs := (short k i).trans (show 20 * 2^k ≤ 3000 by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 7 by omega)
        omega)
      apply (basic ht (word k i)).trans
      have hl : ((word k i).length : ℝ) ≤ 3000 := by exact_mod_cast hs
      exact hl.trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num)))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 8 ≤ k by omega)
    have h₂ := pow_le_pow_left₀ (by norm_num) ht.1 2
    have h₃ := pow_le_pow_left₀ (by norm_num) ht.1 3
    have h₄ := pow_le_pow_left₀ (by norm_num) ht.1 4
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have g₂ := pow_le_pow_left₀ ht0 ht.2 2
    have g₃ := pow_le_pow_left₀ ht0 ht.2 3
    have g₄ := pow_le_pow_left₀ ht0 ht.2 4
    have c0 : |3*t^4-6*t^2-3| ≤ 1.1 := by rw [abs_le]; constructor <;> linarith
    have c1 : |-3*t^4+3*t^3+6*t^2-6*t+2| ≤ 1.4 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have c2 : |-3*t^3+3*t^2+6*t-6| ≤ 0.5 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have c3 : |-3*t^2+3*t+1| ≤ 1.4 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have c4 : |7-3*t| ≤ 2.5 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [drec t hp]
    apply (plusAbs (plusAbs (plusAbs (plusAbs
      (prodAbs c0 (ih j (by omega))) (prodAbs c1 (ih (j+1) (by omega))))
      (prodAbs c2 (ih (j+2) (by omega)))) (prodAbs c3 (ih (j+3) (by omega))))
      (prodAbs c4 (ih (j+4) (by omega)))).trans
    simp only [pow_add]
    linarith only [show 0 ≤ (1.48 : ℝ)^j by positivity]

def Close (t : ℝ) (w : List Bool) (x : ℝ) := ∀ u, u <+: w → |err t u| ≤ x

lemma joinClose {t w v x y} (h : |err t w| ≤ x) (g : Close t w y)
    {z : ℝ} (s : Close t v z) (h₀ : y ≤ z) : Close t (w ++ v) (x+z) := by
  intro u hu
  rcases splitPref hu with h' | ⟨q,hq,rfl⟩
  · exact (g u h').trans (h₀.trans (le_add_of_nonneg_left ((abs_nonneg _).trans h)))
  · rw [err_add]
    exact plusAbs h (s q hq)

lemma relax {t w x y} (h : Close t w x) (h' : x ≤ y) : Close t w y :=
  fun u hu => (h u hu).trans h'

/- 截断一个展开块，至多保留三个完整子块和一个截断的子块。 -/
lemma prefixBound {t : ℝ} (ht : 1.51287 ≤ t ∧ t ≤ 1.51288) (hp : poly t = 0)
    (k : ℕ) (i : B) : Close t (word k i) (20000 * 1.48^k) := by
  induction k generalizing i with
  | zero =>
    intro u hu
    apply (basic ht u).trans
    have h := hu.length_le.trans (show (word 0 i).length ≤ 20000 by cases i <;> decide)
    rw [pow_zero, mul_one]
    exact_mod_cast h
  | succ k ih =>
    have h₀ : 0 ≤ (1.48 : ℝ)^k := by positivity
    have h (j : B) {v z} (hv : Close t v z) (hz : 20000 * 1.48^k ≤ z) :=
      joinClose (show |err t (word k j)| ≤ 3000 * 1.48^k from blockBound ht hp k j)
        (ih j) hv hz
    rw [pow_succ]
    cases i <;> simp only [word, List.append_assoc]
    · exact relax (ih .a) (by linarith)
    · exact relax (ih .c) (by linarith)
    · exact relax (h .d (ih .a) le_rfl) (by linarith)
    · exact relax (ih .f) (by linarith)
    · exact relax (h .d (h .b (ih .a) le_rfl) (by linarith)) (by linarith)
    · exact relax (h .g (h .b (ih .a) le_rfl) (by linarith)) (by linarith)
    · exact relax (h .g (ih .e) le_rfl) (by linarith)
    · exact relax (h .r (h .a (h .d (ih .e) le_rfl) (by linarith)) (by linarith)) (by linarith)

lemma locate (w : List Bool) (n : ℕ) (hn : 1 ≤ n) (hw : n ≤ w.count false) :
    ∃ u : List Bool, u.count false + 1 = n ∧ (u ++ [false]) <+: w := by
  induction w generalizing n with
  | nil => simp at hw; omega
  | cons x w ih =>
    cases x
    · simp only [List.count_cons_self] at hw
      by_cases he : n = 1
      · exact ⟨[], he.symm, List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩⟩
      obtain ⟨u, hu, h⟩ := ih (n-1) (by omega) (by omega)
      exact ⟨false :: u, by simp only [List.count_cons_self]; omega,
        List.cons_prefix_cons.mpr ⟨rfl, h⟩⟩
    · simp at hw
      obtain ⟨u, hu, h⟩ := ih n hn hw
      exact ⟨true :: u, by simpa using hu, List.cons_prefix_cons.mpr ⟨rfl, h⟩⟩

lemma starts (k : ℕ) : [false, false, true] <+: word k .r := by
  induction k with
  | zero => exact ⟨(word 0 .r).drop 3, rfl⟩
  | succ k ih =>
    apply ih.trans
    rw [word, List.append_assoc, List.append_assoc]
    exact List.prefix_append _ _

lemma bounds (k : ℕ) (u : List Bool) (hu : (u ++ [false]) <+: word k .r) :
    2 * (u.length+1) ≤ 5 * (u.count false + 1) ∧
    (u.count false + 1 ≤ 2 → u.length + 1 = u.count false + 1) ∧
    (3 ≤ u.count false + 1 → u.count false + 1 < u.length + 1) := by
  have hs : 0 ≤ score (u ++ [false]) := (safe k .r).2 _ hu
  simp [score, List.count_append] at hs
  refine ⟨by omega, ?_, ?_⟩
  · intro h
    have hx : [false, false] <+: word k .r :=
      List.IsPrefix.trans (show [false,false] <+: [false,false,true] from ⟨[true],rfl⟩) (starts k)
    rcases List.prefix_or_prefix_of_prefix ((List.prefix_append u [false]).trans hu) hx with he | he
    · have hl := he.length_le
      simp only [List.length_cons, List.length_nil] at hl
      rw [List.prefix_iff_eq_take.mp he]
      generalize u.length = n at hl ⊢
      interval_cases n <;> decide
    · have hl : 2 ≤ u.count false := he.count_le false
      omega
  · intro h
    rcases List.prefix_or_prefix_of_prefix hu (starts k) with he | he
    · have hl := he.count_le false
      simp [List.count_append] at hl
      omega
    · have hl : 1 ≤ (u ++ [false]).count true := he.count_le true
      rw [List.count_append, show [false].count true = 0 by rfl] at hl
      have hh := List.count_false_add_count_true u
      omega


lemma wide (n : ℕ) : ∃ k, n ≤ Z k .r := by
  have ev : ∀ᶠ k : ℕ in atTop, (n : ℝ) ≤ (1.5 : ℝ)^k :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 1.5)).eventually
      (eventually_ge_atTop (n : ℝ))
  obtain ⟨k, hk⟩ := ev.exists
  exact ⟨k, by exact_mod_cast le_trans hk (growth k)⟩

/- 取首次包含第 n 个零的层。上一层零数小于 n，
结合 growth 可把归一化误差控制在几何数列的常数倍以内。 -/
def level (n : ℕ) := Nat.find (wide n)

lemma enough (n : ℕ) : n ≤ Z (level n) .r := Nat.find_spec (wide n)

lemma level_top : Tendsto level atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_gt_atTop (20 * 2^b)] with n hn
  by_contra! he
  have h₁ : Z (level n) .r ≤ L (level n) .r := List.count_le_length
  have h₂ := (enough n).trans (h₁.trans (short _ _))
  exact hn.not_ge (h₂.trans (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_right (by decide) he.le)))

lemma level_le (n : ℕ) (hn : 1 ≤ n) : (1.5 : ℝ)^(level n) ≤ 1.5 * n := by
  cases h : level n with
  | zero =>
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_zero]
    linarith
  | succ j =>
    have hj : j < Nat.find (wide n) := by change j < level n; omega
    have hh : Z j .r < n := lt_of_not_ge (Nat.find_min (wide n) hj)
    have hn' : (Z j .r : ℝ) ≤ n := by exact_mod_cast hh.le
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left ((growth j).trans hn') (by norm_num)

lemma positions {t : ℝ} (ht : 1.51287 ≤ t ∧ t ≤ 1.51288) (hp : poly t = 0)
    (n : ℕ) : ∃ p : ℕ, 1 ≤ n → ZeroPosition n p ∧
      (2*p ≤ 5*n ∧ (n ≤ 2 → p = n) ∧ (3 ≤ n → n < p)) ∧
      |(t-1)*p - n| ≤ 20000 * 1.48^(level n) := by
  by_cases hn : 1 ≤ n
  · obtain ⟨u, h, hu⟩ := locate _ n hn (enough n)
    refine ⟨u.length + 1, fun _ => ⟨⟨u, h, rfl, ?_⟩, ?_, ?_⟩⟩
    · filter_upwards [persists (level n)] with i hi using hu.trans hi
    · exact h ▸ bounds _ u hu
    · have he := prefixBound ht hp (level n) .r _ hu
      simp only [err, List.length_append, List.length_cons, List.length_nil, List.count_append,
        List.count_cons_self, List.count_nil, h] at he
      exact he
  · exact ⟨0, fun h => (hn h).elim⟩

lemma converge {t : ℝ} (ht : 1.51287 ≤ t ∧ t ≤ 1.51288)
    (a : ℕ → ℕ) (ha : ∀ n : ℕ, 1 ≤ n →
      |(t-1)*a n - n| ≤ 20000 * 1.48^(level n)) :
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (1/(t-1))) := by
  have hq : Tendsto (fun n => (1.48 / 1.5 : ℝ) ^ (level n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1.48 / 1.5)
      (by norm_num)).comp level_top
  have hq' : Tendsto (fun n => 30000 * (1.48 / 1.5 : ℝ) ^ (level n)) atTop (𝓝 0) := by
    simpa using hq.const_mul 30000
  have hlim : Tendsto (fun n : ℕ => (t-1) * ((a n : ℝ)/n)) atTop (𝓝 1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq'
      (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.dist_eq, ← mul_div_assoc, div_sub_one hn'.ne', abs_div, abs_of_pos hn',
      div_le_iff₀ hn', div_pow, ← mul_div_assoc, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity : (0 : ℝ) < 1.5^(level n))]
    apply (mul_le_mul (ha n hn) (level_le n hn) (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  have ht' : t-1 ≠ 0 := by linarith [ht.1]
  simpa only [mul_div_cancel_left₀ _ ht'] using hlim.div_const (t-1)

end A289075

open A289075

theorem OMA.solution : type_of% @OMA.S_oeis_a289075_c2.main := by
  obtain ⟨t, ht, hp⟩ := root_exists
  choose a ha using positions ht hp
  have ht' : 0 < t-1 := by linarith [ht.1]
  have hm : 1.94 ≤ 1/(t-1) := (le_div_iff₀ ht').2 (by linarith [ht.2])
  have hm' : 1/(t-1) < 1.95 := (div_lt_iff₀ ht').2 (by linarith [ht.1])
  refine ⟨a, 1/(t-1), fun n hn => (ha n hn).1, ⟨hm, hm'⟩,
    converge ht a (fun n hn => (ha n hn).2.2), ?_⟩
  intro n hn
  obtain ⟨h₁, h₂, h₃⟩ := (ha n hn).2.1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hupper : (a n : ℝ) / n ≤ 2.5 := by
    rw [div_le_iff₀ hn']
    have hh : 2 * (a n : ℝ) ≤ 5 * n := by exact_mod_cast h₁
    linarith
  refine ⟨by linarith, ?_, ?_⟩
  · intro h
    rw [h₂ h, div_self hn'.ne']
    ring
  · intro h
    have hl : 1 < (a n : ℝ) / n := by
      rw [lt_div_iff₀ hn', one_mul]
      exact_mod_cast h₃ h
    linarith
