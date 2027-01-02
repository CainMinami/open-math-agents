import OMAStatements.S_mo_70586_c2

namespace OMA.S_mo_70586_c2

open Finset Filter Real
open scoped Topology
noncomputable section
open Classical

private def valid (x : Shape) : Prop := ∀ i, x (i + 1) ≤ x i

private lemma shape_ok {n : ℕ} {x : Shape} (hx : x ∈ parts n) :
    valid x ∧ ∀ j ≥ n, x j = 0 := by
  induction n generalizing x with
  | zero =>
    simp [parts] at hx
    simp [hx, valid]
  | succ n ih =>
    simp only [parts, mem_biUnion, mem_image, mem_filter, mem_range] at hx
    obtain ⟨z, hz, i, ⟨hi, ha⟩, rfl⟩ := hx
    obtain ⟨hv, hs⟩ := ih hz
    constructor
    · intro j
      have := hv j
      by_cases h : j + 1 = i
      · subst i
        simp [addable] at ha
        simp [box]
        omega
      · simp [box, h]
        split <;> omega
    · intro j hj
      simp [hs j (by omega), box, show j ≠ i by omega]

/- 每条边恰好增加总大小 1。反过来，从非空的分拆任取一个可删格，
   删去后仍是分拆，并且非零行数不超过剩余的格数。 -/
private lemma rank_add {i n : ℕ} (hi : i < n) (x : Shape) :
    ∑ j ∈ range n, (x + box i) j = (∑ j ∈ range n, x j) + 1 := by
  simp [box, sum_add_distrib, hi]

private lemma parts_spec (n : ℕ) (x : Shape) :
    x ∈ parts n ↔ valid x ∧ (∀ j ≥ n, x j = 0) ∧ (∑ i ∈ range n, x i) = (n : ℤ) := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro hx
      exact ⟨(shape_ok hx).1, (shape_ok hx).2, by simp⟩
    · rintro ⟨_, hz, _⟩
      have : x = 0 := funext fun i => hz i (Nat.zero_le i)
      simp [parts, this]
  | succ n ih =>
    constructor
    · intro hx
      obtain ⟨hv, hs⟩ := shape_ok hx
      refine ⟨hv, hs, ?_⟩
      rw [parts] at hx
      obtain ⟨z, hz, h⟩ := mem_biUnion.mp hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      have hlt := mem_range.mp (mem_filter.mp hi).1
      obtain ⟨_, ht, hw⟩ := (ih z).mp hz
      rw [rank_add hlt, sum_range_succ, ht n le_rfl, hw]
      simp
    · rintro ⟨hv, hs, hw⟩
      have hd : ∃ i < n+1, x (i+1) < x i := by
        by_contra! h
        have eq (i : ℕ) (hi : i ≤ n+1) : x i = x 0 := by
          induction i with
          | zero => rfl
          | succ j hj => exact (le_antisymm (hv j) (h j hi)).trans (hj (by omega))
        have hz := (eq (n+1) le_rfl).symm.trans (hs _ le_rfl)
        have hsum : ∑ j ∈ range (n+1), x j = 0 :=
          sum_eq_zero fun j hj => (eq j (mem_range.mp hj).le).trans hz
        omega
      obtain ⟨i, hi, hd⟩ := hd
      let y := x - box i
      have hy : valid y := by
        intro j
        have := hv j
        by_cases he : j = i
        · subst j
          simp [y, box]
          omega
        · simp [y, box, he]
          split <;> omega
      have he : y + box i = x := sub_add_cancel _ _
      have ha : addable y i := by
        cases i with
        | zero => trivial
        | succ j =>
          have := hv j
          simp [addable, y, box]
          omega
      have ht (j : ℕ) (hj : n+1 ≤ j) : y j = 0 := by
        simp [y, box, hs j hj, show j ≠ i by omega]
      have hw' : ∑ j ∈ range (n+1), y j = (n : ℤ) := by
        rw [← he, rank_add hi] at hw
        omega
      have hn : y n = 0 := by
        have hnn := hy n
        rw [ht _ le_rfl] at hnn
        by_contra hne
        have hm : Antitone y := antitone_nat_of_succ_le hy
        have hb : ∑ _j ∈ range (n+1), (1 : ℤ) ≤ ∑ j ∈ range (n+1), y j := by
          refine sum_le_sum fun j hj => ?_
          exact le_trans (show 1 ≤ y n by omega) (hm (Nat.le_of_lt_succ (mem_range.mp hj)))
        simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at hb
        omega
      rw [parts]
      refine mem_biUnion.mpr ⟨y, (ih y).mpr ⟨hy, ?_, ?_⟩,
        mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, ha⟩, he⟩⟩
      · intro j hj
        rcases hj.eq_or_lt with rfl | h
        · exact hn
        · exact ht j h
      · rwa [sum_range_succ, hn, add_zero] at hw'

private def down (k : ℕ) (f : Shape → ℝ) (x : Shape) : ℝ :=
  ∑ j ∈ range k, if x (j + 1) < x j then f (x - box j) else 0

private def walk (n : ℕ) (f : Shape → ℝ) : ℝ :=
  ∑ x ∈ parts n, dim n x * f x

private lemma up_extend {n k : ℕ} (hk : n < k) {x : Shape} (hx : x ∈ parts n)
    (f : Shape → ℝ) : up (n+1) f x = up k f x := by
  unfold up
  refine sum_subset (range_mono hk) ?_
  intro i hi h
  simp only [mem_range, not_lt] at h
  obtain _ | i := i
  · omega
  have hs := (shape_ok hx).2
  simp [addable, hs i (by omega), hs (i+1) (by omega)]

private lemma walk_up {n k : ℕ} (hk : n < k) (f : Shape → ℝ) :
    walk (n+1) f = walk n (up k f) := by
  simp only [walk, dim, up, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  have he := up_extend hk hx f
  unfold up at he
  rw [← mul_sum, ← he, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  by_cases ha : addable x i
  · have hm : x + box i ∈ parts (n+1) := by
      rw [parts]
      exact mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, ha⟩, rfl⟩⟩
    simp [ha, delta, hm]
  · simp [ha]

private lemma reverse_step {x y : Shape} (hx : valid x) (hy : valid y) (i : ℕ) :
    (if addable x i then delta y (x + box i) else 0) =
      (if y (i+1) < y i then delta x (y - box i) else 0) := by
  by_cases h : x + box i = y
  · subst y
    have hlt := hx i
    have hd : (x + box i) (i+1) < (x + box i) i := by
      simp [box]
      omega
    have ha : addable x i := by
      cases i with
      | zero => trivial
      | succ i =>
        have := hy i
        simp [box] at this
        simp [addable]
        omega
    rw [if_pos hd, if_pos ha, add_sub_cancel_right]
    simp [delta]
  · have h' : y - box i ≠ x := fun e => h (sub_eq_iff_eq_add.mp e).symm
    simp [delta, h, h']

private lemma dim_support (n : ℕ) (y : Shape) (hy : y ∉ parts n) : dim n y = 0 := by
  cases n with
  | zero => simp [parts] at hy; simp [dim, delta, hy]
  | succ n =>
    rw [dim]
    refine sum_eq_zero fun x hx => ?_
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun i hi => ?_
    by_cases ha : addable x i
    · have hne : x + box i ≠ y := by
        intro e
        apply hy
        rw [parts]
        exact mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, ha⟩, e⟩⟩
      simp [ha, delta, hne]
    · simp [ha]

private lemma dim_down (n : ℕ) {y : Shape} (hy : y ∈ parts (n+1)) :
    dim (n+1) y = down (n+1) (dim n) y := by
  simp only [dim, up, down, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  trans ∑ x ∈ parts n, dim n x *
    (if y (i+1) < y i then delta x (y - box i) else 0)
  · refine sum_congr rfl fun x hx => ?_
    rw [reverse_step (shape_ok hx).1 (shape_ok hy).1]
  · by_cases h : y (i+1) < y i
    · by_cases hm : y - box i ∈ parts n
      · simp [h, delta, hm]
      · simp [h, delta, hm, dim_support n _ hm]
    · simp [h]

/- 在不同的行加格和删格，两种顺序的合法性相同。相邻行共用同一道边界时，
   需要两行的长度相差至少 2。 -/
private lemma off_diag (x : Shape) (f : Shape → ℝ) {i j : ℕ} (hne : i ≠ j) :
    (if addable x i then
      (if (x + box i) (j+1) < (x + box i) j then f (x + box i - box j) else 0)
    else 0) =
    (if x (j+1) < x j then
      (if addable (x - box j) i then f (x - box j + box i) else 0)
    else 0) := by
  rw [add_sub_right_comm]
  cases i with
  | zero => simp [addable, box, Ne.symm hne]
  | succ i =>
    by_cases h : j = i
    · subst j
      simp [addable, box]
      split_ifs <;> first | rfl | omega
    · simp [addable, box, hne, Ne.symm hne, h, Ne.symm h]
      split_ifs <;> rfl

private lemma diag (x : Shape) (hx : valid x) (f : Shape → ℝ) (i : ℕ) :
    (if addable x i then
      (if (x + box i) (i+1) < (x + box i) i then f (x + box i - box i) else 0)
    else 0) -
    (if x (i+1) < x i then
      (if addable (x - box i) i then f (x - box i + box i) else 0)
    else 0) =
    (if addable x i then f x else 0) - (if addable x (i+1) then f x else 0) := by
  have ha : addable (x - box i) i := by
    cases i with
    | zero => trivial
    | succ i =>
      have := hx i
      simp [addable, box]
      omega
  have hd : (x + box i) (i+1) < (x + box i) i := by
    have := hx i
    simp [box]
    omega
  rw [if_pos ha, if_pos hd, add_sub_cancel_right, sub_add_cancel]
  simp [addable]
  by_cases h : x (i+1) < x i <;> simp [h]

/- 对角差是相邻两行可加格指示函数之差。首行总能加格，第 k 行还不能加格，
   所以求和后仅剩 f x。这给出 Young 格的算子交换关系。 -/
private lemma commute {n k : ℕ} (hk : n < k) {x : Shape} (hx : x ∈ parts n)
    (f : Shape → ℝ) :
    up k (down k f) x - down k (up k f) x = f x := by
  let g (i : ℕ) := if addable x i then f x else 0
  have hg : g k = 0 := by
    have hs := (shape_ok hx).2
    cases k with
    | zero => omega
    | succ k => simp [g, addable, hs k (by omega), hs (k+1) (by omega)]
  trans ∑ i ∈ range k, (g i - g (i+1))
  · simp only [up, down, ite_sum_zero]
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_sub_distrib, sum_eq_single_of_mem i hi]
    · exact diag x (shape_ok hx).1 f i
    · intro j _ hji
      exact sub_eq_zero.mpr (off_diag x f hji.symm)
  · rw [sum_range_sub', hg]
    simp [g, addable]

/- 将一次删格依次移过 n+1 次加格，每次交换都产生同一个 n 步路径和。
   对空图没有合法的删格操作，故最终恰有 n+1 项。 -/
private lemma walk_down {n k : ℕ} (hk : n < k) (f : Shape → ℝ) :
    walk (n+1) (down k f) = (n+1 : ℝ) * walk n f := by
  have step (m : ℕ) (hm : m < k) (g : Shape → ℝ) :
      walk (m+1) (down k g) = walk m (down k (up k g)) + walk m g := by
    rw [walk_up hm]
    unfold walk
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [← mul_add, add_comm, sub_eq_iff_eq_add.mp (commute hm hx g)]
  induction n generalizing f with
  | zero =>
    rw [step 0 hk]
    simp [walk, parts, down]
  | succ m ih =>
    have hmk : m < k := by omega
    rw [step _ hk, ih hmk (up k f), ← walk_up hmk f]
    push_cast
    ring

private lemma mass_zero : mass 0 = 1 := by simp [mass, parts, dim, delta]

private lemma mass_step (n : ℕ) : mass (n+1) = (n+1 : ℝ) * mass n := by
  calc
    mass (n+1) = walk (n+1) (down (n+1) (dim n)) := by
      refine sum_congr rfl fun y hy => ?_
      rw [sq, ← dim_down n hy]
    _ = (n+1 : ℝ) * walk n (dim n) := walk_down (Nat.lt_succ_self n) _
    _ = _ := by simp only [mass, walk, sq]

/- 以下分析沿用 Mathlib 的对数级数和 Wallis 乘积思路
   (Mathlib.Analysis.SpecialFunctions.Stirling 与 Mathlib.Analysis.Real.Pi.Wallis，
   Apache 2.0，Moritz Firsching、Fabian Kruse、Nikolas Kuhn 和 Hanting Zhang)。
   在求出极限之前，唯一用到的计数信息是上面证明的初值和递推。 -/
private def ratio (n : ℕ) := mass n / scale n

private lemma mass_pos (n : ℕ) : 0 < mass n := by
  induction n with
  | zero => rw [mass_zero]; norm_num
  | succ n ih => rw [mass_step]; positivity

private lemma ratio_pos (n : ℕ) : 0 < ratio (n+1) := by
  have := mass_pos (n+1)
  unfold ratio scale
  positivity

private lemma log_ratio (n : ℕ) (hn : 0 < n) :
    log (ratio n) = log (mass n) - 1/2 * log (2 * n) - n * log (n / exp 1) := by
  have := mass_pos n
  rw [ratio, scale, log_div, log_mul, sqrt_eq_rpow, log_rpow, Real.log_pow, tsub_tsub]
    <;> positivity

private lemma log_step (m : ℕ) :
    HasSum (fun j : ℕ => (1 : ℝ) / (2 * ↑(j+1) + 1) *
      ((1 / (2 * ↑(m+1) + 1)) ^ 2) ^ (j+1))
      (log (ratio (m+1)) - log (ratio (m+2))) := by
  let f (j : ℕ) := (1 : ℝ) / (2 * j + 1) * ((1 / (2 * ↑(m+1) + 1)) ^ 2) ^ j
  change HasSum (fun j => f (j+1)) _
  rw [hasSum_nat_add_iff]
  convert! (hasSum_log_one_add_inv m.cast_add_one_pos).mul_left ((↑(m+1) : ℝ) + 1/2) using 1
  · ext j
    dsimp only [f]
    rw [← pow_mul, pow_add]
    push_cast
    field
  · have h (x : ℝ) (hx : x ≠ 0) : 1 + x⁻¹ = (x+1)/x := by field
    have hm := mass_pos (m+1)
    rw [log_ratio _ (by omega), log_ratio _ (by omega), mass_step (m+1)]
    simp (disch := positivity) only [log_div, log_mul, log_exp, Nat.cast_succ,
      range_one, sum_singleton, h]
    ring

private lemma log_bound (n : ℕ) :
    log (ratio (n+1)) - log (ratio (n+2)) ≤
      1 / (12 * ((n : ℝ) + 1) * (n + 2)) := by
  set r := ((1 : ℝ) / (2 * (n + 1) + 1)) ^ 2 with hr
  have hr1 : r < 1 := by grw [hr, ← n.zero_le]; norm_num
  have hs : HasSum (fun j : ℕ => r ^ (j+1) / 3)
      (1 / (12 * ((n : ℝ) + 1) * (n + 2))) := by
    have h := ((hasSum_geometric_of_lt_one (by positivity) hr1).mul_right r).div_const 3
    simp_rw [← pow_succ] at h
    have he : (1-r)⁻¹ * r / 3 = 1 / (12 * ((n : ℝ) + 1) * (n + 2)) := by
      have hne : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
      field_simp
      rw [hr]
      field_simp
      ring
    rwa [he] at h
  refine hasSum_le (fun j => ?_) (log_step n) hs
  simp [hr, field]
  linarith [Nat.cast_nonneg (α := ℝ) j]

private lemma ratio_limit : ∃ a : ℝ, 0 < a ∧ Tendsto ratio atTop (𝓝 a) := by
  have hmono : Antitone (ratio ∘ Nat.succ) := by
    refine antitone_nat_of_succ_le fun n =>
      (log_le_log_iff (ratio_pos (n+1)) (ratio_pos n)).mp ?_
    exact sub_nonneg.mp ((log_step n).nonneg fun _ => by positivity)
  let c := log (ratio 1) - 1/12
  have hl : exp c ∈ lowerBounds (Set.range (ratio ∘ Nat.succ)) := by
    rintro _ ⟨n, rfl⟩
    change exp c ≤ ratio (n+1)
    rw [← le_log_iff_exp_le (ratio_pos n)]
    let g (j : ℕ) := 1 / (12 * ((j : ℝ) + 1))
    have ht (j : ℕ) (_ : j ∈ range n) :
        log (ratio (j+1)) - log (ratio (j+2)) ≤ g j - g (j+1) := by
      apply (log_bound j).trans
      simp [g, field]
      linarith
    have hu := sum_le_sum ht
    rw [sum_range_sub' (fun j => log (ratio (j+1))), sum_range_sub'] at hu
    have hg : 0 ≤ g n := by unfold g; positivity
    have hg0 : g 0 = 1/12 := by norm_num [g]
    rw [Nat.zero_add, hg0] at hu
    unfold c
    linarith only [hu, hg]
  refine ⟨_, (exp_pos c).trans_le (le_csInf (Set.range_nonempty _) hl), ?_⟩
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  exact tendsto_atTop_ciInf hmono ⟨_, hl⟩

/- 用平方和递推逐项匹配 Wallis 乘积。比较 n 和 2n 的归一化平方和，
   消去指数因子，再由同一乘积的两个极限确定常数。 -/
private lemma wallis_mass (n : ℕ) :
    Wallis.W n = 2 ^ (4*n) * mass n ^ 4 / (mass (2*n) ^ 2 * (2*n+1)) := by
  induction n with
  | zero => simp [Wallis.W, mass_zero]
  | succ n ih =>
    rw [Wallis.W_succ, ih, div_mul_div_comm, div_mul_div_comm]
    have := mass_pos (2*n)
    have := mass_pos (2*(n+1))
    refine (div_eq_div_iff (by positivity) (by positivity)).mpr ?_
    rw [Nat.mul_succ 2 n, mass_step (2*n+1), mass_step (2*n), mass_step n,
      Nat.mul_succ 4 n, pow_add]
    push_cast
    ring

private lemma wallis_ratio (n : ℕ) (hn : n ≠ 0) :
    ratio n ^ 4 / ratio (2*n) ^ 2 * (n / (2*n+1) : ℝ) = Wallis.W n := by
  rw [ratio, scale, show 4 = 2*2 from rfl, pow_mul, ratio, scale, wallis_mass]
  simp_rw [div_pow, mul_pow]
  rw [sq_sqrt, sq_sqrt]
  any_goals positivity
  have hm := mass_pos (2*n)
  simp [field, ← exp_nsmul]
  ring_nf

private lemma fraction_limit :
    Tendsto (fun n : ℕ => (n : ℝ) / (2*n+1)) atTop (𝓝 (1/2)) := by
  have h := ((tendsto_const_div_atTop_nhds_zero_nat 1).const_add (2 : ℝ)).inv₀
    (by norm_num)
  simp only [add_zero, ← one_div] at h
  refine h.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp

private lemma mass_limit : Tendsto ratio atTop (𝓝 (√π)) := by
  obtain ⟨a, ha, ht⟩ := ratio_limit
  have hw : Tendsto Wallis.W atTop (𝓝 (a^2 / 2)) := by
    refine Tendsto.congr' (eventually_atTop.mpr
      ⟨1, fun n hn => wallis_ratio n (by omega)⟩) ?_
    rw [show a^2 / 2 = a^4 / a^2 * (1/2) by field_simp]
    exact ((ht.pow 4).div ((ht.comp (tendsto_id.const_mul_atTop' two_pos)).pow 2)
      (pow_ne_zero 2 ha.ne')).mul fraction_limit
  have hp : π / 2 = a^2 / 2 := tendsto_nhds_unique Wallis.tendsto_W_nhds_pi_div_two hw
  rwa [(div_left_inj' (two_ne_zero' ℝ)).mp hp, sqrt_sq ha.le]

/- 此时平方和的极限已确定。最后才用初值和递推识别阶乘。 -/
private lemma mass_factorial (n : ℕ) : mass n = (n.factorial : ℝ) := by
  induction n with
  | zero => simp [mass_zero]
  | succ n ih =>
    rw [mass_step, ih, Nat.factorial_succ]
    push_cast
    rfl

end
end OMA.S_mo_70586_c2

open OMA.S_mo_70586_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_70586_c2.main := by
  refine ⟨parts_spec, mass_step, mass_limit, mass_factorial, ?_⟩
  simp_rw [← mass_factorial]
  exact mass_limit
