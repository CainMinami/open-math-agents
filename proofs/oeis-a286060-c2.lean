import OMAStatements.S_oeis_a286060_c2

open OMA.S_oeis_a286060_c2 Filter Topology

namespace A286060

/- 每个块都以 1 结束，因而替换 00 时不会跨越块边界。 -/
inductive Block where
  | A | B | C

open Block

def bits : Block → List ℕ
  | A => [0,0,1]
  | B => [0,1,1]
  | C => [0,0,1,1]

def substBlock : Block → List Block
  | A => [A,B]
  | B => [C,B]
  | C => [A,B,B]

abbrev Word := List Block
def decode (w : Word) := w.flatMap bits
def expand (w : Word) := w.flatMap substBlock
def L (w : Word) := (decode w).length
def Z (w : Word) := (decode w).count 0

@[simp] lemma decode_add (p q : Word) : decode (p ++ q) = decode p ++ decode q := by
  simp [decode]

@[simp] lemma expand_add (p q : Word) : expand (p ++ q) = expand p ++ expand q := by
  simp [expand]

@[simp] lemma L_add (p q : Word) : L (p ++ q) = L p + L q := by
  simp [L]

@[simp] lemma Z_add (p q : Word) : Z (p ++ q) = Z p + Z q := by
  simp [Z]

lemma compat (w : Word) : step (decode w) = decode (expand w) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change step (bits b ++ decode w) = decode (substBlock b ++ expand w)
    rw [decode_add]
    cases b <;> simp [bits, substBlock, step, ih] <;> rfl

def blocks : ℕ → Word
  | 0 => [A]
  | k+1 => expand (blocks k)

lemma iter_blocks (k : ℕ) : iter (k+1) = decode (blocks k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter, ih, compat, blocks]

lemma growing (k : ℕ) : List.IsPrefix (blocks k) (blocks (k+1)) := by
  induction k with
  | zero => exact ⟨[B], rfl⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨expand s, ?_⟩
    change expand (blocks k) ++ expand s = expand (blocks (k+1))
    rw [← expand_add, hs]

lemma nested {k j : ℕ} (h : k ≤ j) : List.IsPrefix (blocks k) (blocks j) := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨[], List.append_nil _⟩
  | succ j _ ih => exact ih.trans (growing j)

lemma sizes (w : Word) :
    w.length ≤ Z w ∧ Z w ≤ 2 * w.length ∧
    3 * w.length ≤ L w ∧ L w ≤ 4 * w.length ∧
    2 * w.length ≤ (expand w).length ∧ (expand w).length ≤ 3 * w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have hb : 1 ≤ Z [b] ∧ Z [b] ≤ 2 ∧ 3 ≤ L [b] ∧ L [b] ≤ 4 ∧
        2 ≤ (expand [b]).length ∧ (expand [b]).length ≤ 3 := by cases b <;> decide
    rw [show b :: w = [b] ++ w from rfl, Z_add, L_add, expand_add,
      List.length_append, List.length_append, List.length_singleton]
    omega

lemma enough (k : ℕ) : k+1 ≤ (blocks k).length := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [blocks]
    have h := sizes (blocks k)
    omega

lemma locate (w : Word) (n : ℕ) (hn : 1 ≤ n) (hw : n ≤ Z w) :
    ∃ (p : Word) (b : Block) (s : Word) (i : ℕ),
      w = p ++ b :: s ∧ n = Z p + i ∧ 1 ≤ i ∧ i ≤ Z [b] := by
  induction w generalizing n with
  | nil => have : Z [] = 0 := rfl; omega
  | cons b w ih =>
    by_cases h : n ≤ Z [b]
    · exact ⟨[], b, w, n, rfl, Nat.zero_add n |>.symm, hn, h⟩
    rw [show b :: w = [b] ++ w from rfl, Z_add] at hw
    obtain ⟨p,c,s,i,rfl,he,hi,hc⟩ := ih (n - Z [b]) (by omega) (by omega)
    exact ⟨b :: p, c, s, i, rfl, by
      rw [show b :: p = [b] ++ p from rfl, Z_add]; omega, hi, hc⟩

lemma skip_word (u v : List ℕ) (i : ℕ) (hi : 1 ≤ i) :
    zeroPos (u ++ v) (u.count 0 + i) = u.length + zeroPos v i := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [List.cons_append, List.count_cons, List.length_cons, zeroPos]
    by_cases hx : x = 0
    · subst x
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [if_neg (by omega), show u.count 0 + 1 + i - 1 = u.count 0 + i by omega, ih]
      omega
    · simp [hx, ih, Nat.add_right_comm]

lemma inside (b : Block) (v : List ℕ) (i : ℕ) (hi : 1 ≤ i) (hb : i ≤ Z [b]) :
    zeroPos (bits b ++ v) i = i := by
  cases b <;> norm_num [Z, decode, bits, List.count_cons] at hb <;>
    interval_cases i <;> rfl

/- 任意正位次都落在某个有限前缀中，此后对应的字符位置固定。 -/
lemma position (n : ℕ) (hn : 1 ≤ n) :
    ∃ (p : Word) (i : ℕ), List.IsPrefix p (blocks n) ∧
      n = Z p + i ∧ a n = L p + i ∧ 1 ≤ i ∧ i ≤ 2 := by
  have hz : n ≤ Z (blocks n) := by
    have := enough n
    have := (sizes (blocks n)).1
    omega
  obtain ⟨p,b,s,i,hw,he,hi,hb⟩ := locate (blocks n) n hn hz
  refine ⟨p,i,⟨b :: s,hw.symm⟩,he,?_,hi,hb.trans ?_⟩
  · unfold a
    apply Filter.Tendsto.limUnder_eq
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ge_atTop (n+1)] with k hk
    cases k with
    | zero => omega
    | succ j =>
      obtain ⟨t, ht⟩ := nested (show n ≤ j by omega)
      rw [iter_blocks, ← ht, hw, List.append_assoc, decode_add, he]
      change zeroPos (decode p ++ (bits b ++ decode (s ++ t))) ((decode p).count 0 + i) = _
      rw [skip_word _ _ _ hi, inside b _ i hi hb]
      rfl
  · cases b <;> decide

/- 把替换词的任意前缀拆成若干完整的像和至多三个块。 -/
lemma cut (w : Word) (k : ℕ) :
    ∃ q r : Word, List.IsPrefix q w ∧ r.length ≤ 3 ∧
      (expand w).take k = expand q ++ r := by
  induction w generalizing k with
  | nil => exact ⟨[], [], ⟨[],rfl⟩, by decide, by simp [expand]⟩
  | cons b w ih =>
    change ∃ q r : Word, List.IsPrefix q (b :: w) ∧ r.length ≤ 3 ∧
      (substBlock b ++ expand w).take k = expand q ++ r
    rw [List.take_append]
    by_cases h : k ≤ (substBlock b).length
    · refine ⟨[], (substBlock b).take k, ⟨b :: w,rfl⟩, ?_, ?_⟩
      · have hb : (substBlock b).length ≤ 3 := by cases b <;> decide
        rw [List.length_take]
        omega
      · simp [Nat.sub_eq_zero_of_le h, expand]
    · obtain ⟨q,r,⟨s,hs⟩,hr,he⟩ := ih (k - (substBlock b).length)
      refine ⟨b :: q, r, ⟨s, by simp [hs]⟩, hr, ?_⟩
      rw [List.take_of_length_le (by omega), he]
      change _ = (substBlock b ++ expand q) ++ r
      rw [List.append_assoc]

lemma counts (w : Word) :
    Z (expand w) = L w ∧
    L (expand (expand w)) + Z w = 2 * L (expand w) + L w := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have hb : Z (expand [b]) = L [b] ∧
        L (expand (expand [b])) + Z [b] = 2 * L (expand [b]) + L [b] := by
      cases b <;> decide
    rw [show b :: w = [b] ++ w from rfl]
    simp only [expand_add, L_add, Z_add]
    omega

def D (m : ℝ) (w : Word) : ℝ := L w - m * Z w

lemma D_add (m : ℝ) (p q : Word) : D m (p ++ q) = D m p + D m q := by
  simp [D]
  ring

lemma recurrence {m : ℝ} (hm : m^3 - 2*m^2 - m + 1 = 0) (w : Word) :
    D m (expand (expand w)) =
      (2-m) * D m (expand w) + (1+2*m-m^2) * D m w := by
  have h : (L (expand (expand w)) : ℝ) + Z w = 2 * L (expand w) + L w := by
    exact_mod_cast (counts w).2
  unfold D
  rw [(counts (expand w)).1, (counts w).1]
  linear_combination h - (Z w : ℝ) * hm

lemma short_bound {m : ℝ} (lo : 2.24 ≤ m) (hi : m < 2.25) (r : Word)
    (hr : r.length ≤ 3) : |D m r| ≤ 20 ∧ |D m (expand r)| ≤ 36 := by
  have hs := sizes r
  have ht := sizes (expand r)
  have hz : (Z r : ℝ) ≤ 6 := by exact_mod_cast (show Z r ≤ 6 by omega)
  have hl : (L r : ℝ) ≤ 12 := by exact_mod_cast (show L r ≤ 12 by omega)
  have he : (L (expand r) : ℝ) ≤ 36 := by
    exact_mod_cast (show L (expand r) ≤ 36 by omega)
  unfold D
  rw [(counts r).1]
  have hm : 0 ≤ m := by linarith
  have hp : 0 ≤ m * (Z r : ℝ) := by positivity
  have hq : 0 ≤ m * (L r : ℝ) := by positivity
  have hu := mul_le_mul hi.le hz (Nat.cast_nonneg _) (by norm_num)
  have hv := mul_le_mul hi.le hl (Nat.cast_nonneg _) (by norm_num)
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith [Nat.cast_nonneg (α := ℝ) (L r), Nat.cast_nonneg (α := ℝ) (L (expand r))]

/- 消去三次方程的大根后，误差递推的两个系数绝对值之和小于 1。
同时控制前缀及其像的误差，就能吸收每次切割余下的短词。 -/
lemma bounded {m : ℝ} (lo : 2.24 ≤ m) (hi : m < 2.25)
    (hm : m^3 - 2*m^2 - m + 1 = 0) (k : ℕ) (p : Word)
    (hp : List.IsPrefix p (blocks k)) : |D m p| ≤ 240 ∧ |D m (expand p)| ≤ 220 := by
  induction k generalizing p with
  | zero =>
    have hl : p.length ≤ 1 := hp.length_le
    obtain ⟨h,h'⟩ := short_bound lo hi p (by omega)
    exact ⟨by linarith, by linarith⟩
  | succ k ih =>
    obtain ⟨s,hs⟩ := hp
    obtain ⟨q,r,hq,hr,he⟩ := cut (blocks k) p.length
    change p ++ s = expand (blocks k) at hs
    rw [← hs, List.take_append_of_le_length (le_refl _), List.take_length] at he
    obtain ⟨hu,hv⟩ := ih q hq
    obtain ⟨ha,hb⟩ := short_bound lo hi r hr
    have h₁ : |2-m| ≤ 1/4 := by rw [abs_le]; constructor <;> linarith
    have h₂ : |1+2*m-m^2| ≤ 1/2 := by
      rw [abs_le]
      constructor <;> nlinarith
    have hx := mul_le_mul h₁ hv (abs_nonneg _) (by norm_num)
    have hy := mul_le_mul h₂ hu (abs_nonneg _) (by norm_num)
    rw [he, expand_add, D_add, D_add, recurrence hm]
    constructor
    · exact (abs_add_le _ _).trans (by linarith)
    · apply (abs_add_le _ _).trans
      apply le_trans (add_le_add (abs_add_le _ _) hb)
      rw [abs_mul, abs_mul]
      linarith

lemma discrepancy {m : ℝ} (lo : 2.24 ≤ m) (hi : m < 2.25)
    (hm : m^3 - 2*m^2 - m + 1 = 0) (n : ℕ) (hn : 1 ≤ n) :
    |(a n : ℝ) - m * n| ≤ 243 := by
  obtain ⟨p,i,hp,he,ha,hi₁,hi₂⟩ := position n hn
  have h := (bounded lo hi hm n p hp).1
  have h' : |(1-m) * i| ≤ 3 := by
    rw [abs_mul, Nat.abs_cast]
    have hm' : |1-m| ≤ 1.5 := by rw [abs_le]; constructor <;> linarith
    have hi' : (i : ℝ) ≤ 2 := by exact_mod_cast hi₂
    exact (mul_le_mul hm' hi' (Nat.cast_nonneg _) (by norm_num)).trans (by norm_num)
  have eq : (a n : ℝ) - m * n = D m p + (1-m) * i := by
    rw [ha, he, Nat.cast_add, Nat.cast_add]
    unfold D
    ring
  rw [eq]
  exact (abs_add_le _ _).trans (by linarith)

lemma slope {m : ℝ} (lo : 2.24 ≤ m) (hi : m < 2.25)
    (hm : m^3 - 2*m^2 - m + 1 = 0) :
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) := by
  have h : Tendsto (fun n : ℕ => (243 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => m - 243 / (n : ℝ)) atTop (𝓝 m) := by
    simpa using (tendsto_const_nhds (x := m)).sub h
  have hu : Tendsto (fun n : ℕ => m + 243 / (n : ℝ)) atTop (𝓝 m) := by
    simpa using (tendsto_const_nhds (x := m)).add h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have he := (abs_le.mp (discrepancy lo hi hm n hn)).1
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have he := (abs_le.mp (discrepancy lo hi hm n hn)).2
    rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    linarith

lemma first_two (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 2) : a n = n := by
  unfold a
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop 1] with k hk
  cases k with
  | zero => omega
  | succ j =>
    obtain ⟨s,hs⟩ := nested (Nat.zero_le j)
    rw [iter_blocks, ← hs]
    change zeroPos (bits A ++ decode s) n = n
    exact inside A _ n hn hn'

lemma exact_range {m : ℝ} (lo : 2.24 ≤ m) (hi : m < 2.25)
    (n : ℕ) (hn : 1 ≤ n) :
    (-1 < (a n : ℝ) / n - m ∧ (a n : ℝ) / n - m < 2) ↔ 3 ≤ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  constructor
  · intro h
    by_contra! hsmall
    rw [first_two n hn (by omega), div_self hn'.ne'] at h
    linarith [h.1]
  · intro h3
    obtain ⟨p,i,_,he,ha,hi₁,hi₂⟩ := position n hn
    have hs := sizes p
    have hl : (5 : ℝ) * n ≤ 4 * a n := by
      exact_mod_cast (show 5 * n ≤ 4 * a n by omega)
    have hu : (a n : ℝ) ≤ 4 * n := by
      exact_mod_cast (show a n ≤ 4 * n by omega)
    have h₁ : (1.25 : ℝ) ≤ (a n : ℝ) / n := (le_div_iff₀ hn').mpr (by linarith)
    have h₂ : (a n : ℝ) / n ≤ 4 := (div_le_iff₀ hn').mpr hu
    constructor <;> linarith

lemma root : ∃ m : ℝ, 2.24 ≤ m ∧ m < 2.25 ∧ m^3 - 2*m^2 - m + 1 = 0 := by
  let f : ℝ → ℝ := fun x => x^3 - 2*x^2 - x + 1
  have h : (0 : ℝ) ∈ Set.Icc (f 2.24) (f 2.249) := by
    constructor <;> norm_num [f]
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨m,⟨hl,hu⟩,he⟩ :=
    intermediate_value_Icc (show (2.24 : ℝ) ≤ 2.249 by norm_num) hc.continuousOn h
  exact ⟨m,hl,by linarith,he⟩

end A286060

theorem OMA.solution : type_of% @OMA.S_oeis_a286060_c2.main := by
  obtain ⟨m,lo,hi,hm⟩ := A286060.root
  exact ⟨m, ⟨lo,hi⟩, A286060.slope lo hi hm, A286060.exact_range lo hi⟩
