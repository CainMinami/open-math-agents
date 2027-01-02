import OMAStatements.S_mo_366715_c2

/-!
令 S 为首个成功下标前的区间。对 i, j ∈ S，差值的平方只依赖于
自然数距离，故 (i-j)²-a 是平方。通过两种方法计算三元组
(i, j, t) 满足 t + a/t = 2(i-j) 且 t 非零的个数。

* 除 i-j = ±√a 外，每对 (i,j) 贡献两个不同的根。
* 加性特征正交性把计数化为 Kloosterman 和的加权和。
  权重是 S 的 Fourier 系数的模平方，因而可以直接用二阶矩求和。
  为控制非零频率，把 Kloosterman 和的平方按两个求和变量的比值
  分组，再用 Cauchy-Schwarz 和二阶矩估计。
-/

open Finset ZMod AddChar
open scoped ComplexConjugate
noncomputable section
namespace Cipolla

variable {p : ℕ} [Fact p.Prime]

private lemma orth (t : ZMod p) :
    ∑ k, stdAddChar (t * k) = if t = 0 then (p : ℂ) else 0 := by
  split_ifs with h
  · simp [h, map_zero_eq_one, ZMod.card]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar p h)

private lemma energy {ι : Type} (s : Finset ι) (b d : ι → ZMod p)
    (hd : Function.Injective d) :
    ∑ k : ZMod p, ‖∑ i ∈ s, stdAddChar (b i + d i * k)‖ ^ 2 = (p : ℝ) * s.card := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
    ← AddChar.map_neg_eq_conj, sum_mul_sum, ← map_add_eq_mul]
  have h (i j : ι) (k : ZMod p) :
      b i + d i * k + -(b j + d j * k) = (b i - b j) + (d i - d j) * k := by ring
  rw [sum_comm]
  simp_rw [h]
  have e (i : ι) (hi : i ∈ s) :
      ∑ k : ZMod p, ∑ j ∈ s, stdAddChar ((b i - b j) + (d i - d j) * k) = (p : ℂ) := by
    rw [sum_comm]
    simp only [map_add_eq_mul, ← mul_sum, orth, sub_eq_zero, hd.eq_iff,
      mul_ite, mul_zero, sum_ite_eq, hi, if_true, sub_self, map_zero_eq_one, one_mul]
  rw [sum_congr rfl e]
  simp [mul_comm]

private def K (b c : ZMod p) : ℂ :=
  ∑ t : (ZMod p)ˣ, stdAddChar (b * (t : ZMod p) + c / (t : ZMod p))

private lemma moment (b : ZMod p) :
    ∑ c : ZMod p, ‖K b c‖ ^ 2 ≤ (p : ℝ) ^ 2 := by
  have h := energy (univ : Finset (ZMod p)ˣ) (fun t => b * (t : ZMod p))
    (fun t => (t : ZMod p)⁻¹) (fun _ _ h => Units.ext (inv_injective h))
  simp only [card_univ, ZMod.card_units] at h
  simp only [K, div_eq_mul_inv, mul_comm _ (Inv.inv _)]
  rw [h, sq]
  gcongr
  exact Nat.sub_le _ _

/- 比值 v 与 v⁻¹ 给出同一个参数。每个非空纤维都包含在这样一对元素中。 -/
private def q (c : ZMod p) (v : (ZMod p)ˣ) : ZMod p :=
  c * ((v : ZMod p) + 1) * (1 + 1 / (v : ZMod p))

private lemma q_card {c : ZMod p} (hc : c ≠ 0) (y : ZMod p) :
    #{v : (ZMod p)ˣ | q c v = y} ≤ 2 := by
  let s := univ.filter (fun v : (ZMod p)ˣ => q c v = y)
  change s.card ≤ 2
  by_cases h : s.Nonempty
  · obtain ⟨u, hu⟩ := h
    refine (card_le_card (t := {u, u⁻¹}) ?_).trans card_le_two
    intro v hv
    have e : q c v = q c u := (mem_filter.mp hv).2.trans (mem_filter.mp hu).2.symm
    have h₁ := v.ne_zero
    have h₂ := u.ne_zero
    unfold q at e
    field_simp at e
    have h₃ : ((v : ZMod p) - ↑u) * ((v : ZMod p) * ↑u - 1) = 0 := by
      linear_combination e
    simp only [mem_insert, mem_singleton]
    rcases mul_eq_zero.mp h₃ with h₄ | h₄
    · exact Or.inl (Units.ext (sub_eq_zero.mp h₄))
    · right
      apply Units.ext
      rw [Units.val_inv_eq_inv_val]
      apply mul_right_cancel₀ h₂
      rw [inv_mul_cancel₀ h₂]
      exact sub_eq_zero.mp h₄
  · simp [not_nonempty_iff_eq_empty.mp h]

private def innerSum (b c : ZMod p) (v : (ZMod p)ˣ) : ℂ :=
  ∑ t : (ZMod p)ˣ, stdAddChar (b * (t : ZMod p) + c / (t : ZMod p) +
    (b * ((t * v : (ZMod p)ˣ) : ZMod p) + c / ((t * v : (ZMod p)ˣ) : ZMod p)))

private lemma expandK (b c : ZMod p) :
    K b c ^ 2 = ∑ v : (ZMod p)ˣ, innerSum b c v := by
  unfold K innerSum
  rw [sq, sum_mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [← map_add_eq_mul]
  exact (Equiv.sum_comp (Equiv.mulLeft t) (fun u : (ZMod p)ˣ =>
    stdAddChar (b * (t : ZMod p) + c / (t : ZMod p) + (b * (u : ZMod p) + c / (u : ZMod p))))).symm

private lemma scaleK (b c : ZMod p) (v : (ZMod p)ˣ) (hv : v ≠ -1) :
    innerSum b c v = K b (q c v) := by
  have h : (v : ZMod p) + 1 ≠ 0 :=
    fun e => hv (Units.ext (eq_neg_of_add_eq_zero_left e))
  let u := Units.mk0 _ h
  unfold K innerSum
  rw [← Equiv.sum_comp (Equiv.mulRight u) (fun t : (ZMod p)ˣ =>
    stdAddChar (b * (t : ZMod p) + q c v / (t : ZMod p)))]
  refine sum_congr rfl fun t _ => congrArg stdAddChar ?_
  simp only [Equiv.coe_mulRight, Units.val_mul, u, Units.val_mk0, q]
  have ht := t.ne_zero
  have hv' := v.ne_zero
  field_simp
  ring

private lemma trivialK {ι : Type} (s : Finset ι) (f : ι → ZMod p) :
    ‖∑ i ∈ s, stdAddChar (f i)‖ ≤ (s.card : ℝ) := by
  apply (norm_sum_le _ _).trans
  simp [AddChar.norm_apply]

/- v = -1 时缩放因子消失，单独对这一项使用三角不等式。 -/
private lemma innerBound (b c : ZMod p) (hc : c ≠ 0) :
    ∑ v : (ZMod p)ˣ, ‖innerSum b c v‖ ^ 2 ≤ 3 * (p : ℝ) ^ 2 := by
  have hq : ∑ v, ‖K b (q c v)‖ ^ 2 ≤ 2 * (p : ℝ) ^ 2 := by
    rw [← sum_fiberwise' univ (q c) (fun y => ‖K b y‖ ^ 2)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (moment b) (by norm_num : (0 : ℝ) ≤ 2))
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast q_card hc y) (sq_nonneg _)
  have h₀ : ‖innerSum b c (-1)‖ ≤ (p : ℝ) := by
    unfold innerSum
    refine (trivialK (p := p) (univ : Finset (ZMod p)ˣ) _).trans ?_
    rw [card_univ, ZMod.card_units]
    exact_mod_cast Nat.sub_le p 1
  calc
    _ ≤ ∑ v : (ZMod p)ˣ, (‖K b (q c v)‖ ^ 2 + if v = -1 then (p : ℝ) ^ 2 else 0) := by
      refine sum_le_sum fun v _ => ?_
      by_cases hv : v = -1
      · subst v
        rw [if_pos rfl]
        exact le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) h₀ 2)
      · rw [if_neg hv, add_zero, scaleK b c v hv]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)]
      linarith

private lemma K_bound (b c : ZMod p) (hc : c ≠ 0) :
    ‖K b c‖ ^ 4 ≤ 3 * (p : ℝ) ^ 3 := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, ← norm_pow, expandK]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [card_univ, ZMod.card_units]
  calc
    _ ≤ (p : ℝ) * (3 * (p : ℝ) ^ 2) :=
      mul_le_mul (by exact_mod_cast Nat.sub_le p 1) (innerBound b c hc)
        (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

private def roots (a x : ZMod p) : Finset (ZMod p)ˣ :=
  univ.filter (fun t => (t : ZMod p) + a / (t : ZMod p) = 2 * x)

private lemma rootPair {a x y : ZMod p} (ha : a ≠ 0) (hy : x ^ 2 - a = y * y) :
    ∃ t ∈ roots a x, (t : ZMod p) = x + y := by
  have h : (x + y) * (x - y) = a := by linear_combination hy
  have ht : x + y ≠ 0 := left_ne_zero_of_mul (h.trans_ne ha)
  refine ⟨Units.mk0 _ ht, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
  simp only [Units.val_mk0]
  rw [div_eq_iff ht |>.mpr (show a = (x - y) * (x + y) by rw [mul_comm, h])]
  ring

private lemma rootLower {a z x : ZMod p} (ha : a ≠ 0) (hz : a = z * z)
    (h2 : (2 : ZMod p) ≠ 0) (hx : IsSquare (x ^ 2 - a)) :
    (2 : ℝ) ≤ ((roots a x).card : ℝ) + (if x = z then 1 else 0) +
      (if x = -z then 1 else 0) := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨t, ht, et⟩ := rootPair ha hy
  by_cases h : y = 0
  · have hn : (1 : ℝ) ≤ (roots a x).card := by
      exact_mod_cast (card_pos.mpr ⟨t, ht⟩ : 0 < (roots a x).card)
    have e : x ^ 2 = z ^ 2 := by rw [h, zero_mul] at hy; rw [sub_eq_zero.mp hy, hz, sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e | e
    · rw [if_pos e]
      split <;> linarith
    · rw [if_pos e]
      split <;> linarith
  · obtain ⟨u, hu, eu⟩ := rootPair (y := -y) ha (by rw [hy, neg_mul_neg])
    have ne : t ≠ u := by
      intro eq
      rw [eq, eu] at et
      exact mul_ne_zero h2 h (by linear_combination -et)
    have hn : (2 : ℝ) ≤ (roots a x).card := by
      exact_mod_cast (show 2 ≤ (roots a x).card from one_lt_card.mpr ⟨t, ht, u, hu, ne⟩)
    split_ifs <;> linarith

private lemma someFailure {a : ZMod p} (ha : a ≠ 0) (h2 : (2 : ZMod p) ≠ 0) :
    ∃ n : ℕ, n < p ∧ ¬ IsSquare ((n : ZMod p) ^ 2 - a) := by
  by_contra! h
  have hs (x : ZMod p) : ∃ t, t ∈ roots a x := by
    have hx := h x.val x.val_lt
    rw [natCast_zmod_val] at hx
    obtain ⟨y, hy⟩ := hx
    obtain ⟨t, ht, _⟩ := rootPair ha hy
    exact ⟨t, ht⟩
  choose f hf using hs
  have hi : Function.Injective f := by
    intro x y e
    have hx := (mem_filter.mp (hf x)).2
    rw [e] at hx
    exact mul_left_cancel₀ h2 (hx.symm.trans (mem_filter.mp (hf y)).2)
  have hh := Fintype.card_le_of_injective f hi
  rw [ZMod.card, ZMod.card_units] at hh
  have := (Fact.out : p.Prime).pos
  omega

private def wave (s : Finset (ZMod p)) (k : ZMod p) : ℂ :=
  ∑ i ∈ s, stdAddChar ((-2 * i) * k)

private lemma wave_energy (s : Finset (ZMod p)) (h2 : (2 : ZMod p) ≠ 0) :
    ∑ k, ‖wave s k‖ ^ 2 = (p : ℝ) * s.card := by
  simpa only [wave, zero_add] using
    (energy s (fun _ => 0) (fun i => -2 * i)
      (fun _ _ h => mul_left_cancel₀ (neg_ne_zero.mpr h2) h))

private lemma orthRoots (a i j : ZMod p) :
    ∑ k : ZMod p, K k (a * k) * (stdAddChar ((-2 * i) * k) *
      conj (stdAddChar ((-2 * j) * k))) = (p : ℂ) * (roots a (i - j)).card := by
  simp only [K, sum_mul, ← AddChar.map_neg_eq_conj, ← map_add_eq_mul]
  rw [sum_comm]
  have h (t : (ZMod p)ˣ) (k : ZMod p) :
      k * (t : ZMod p) + a * k / (t : ZMod p) + (-2 * i * k + -(-2 * j * k)) =
        ((t : ZMod p) + a / (t : ZMod p) - 2 * (i - j)) * k := by ring
  simp only [h, orth, sub_eq_zero, roots, ← sum_boole, mul_sum, mul_ite, mul_one, mul_zero]

private def count (a : ZMod p) (s : Finset (ZMod p)) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, ((roots a (i - j)).card : ℝ)

private lemma count_eq (a : ZMod p) (s : Finset (ZMod p)) :
    (p : ℂ) * (count a s : ℂ) =
    ∑ k, K k (a * k) * (wave s k * conj (wave s k)) := by
  simp only [count, Complex.ofReal_sum, Complex.ofReal_natCast, wave, map_sum,
    sum_mul_sum]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => (orthRoots a i j).symm

/- 零频率的贡献至多为 |S|²，其余频率合计至多为 M|S|。 -/
private lemma count_upper (a : ZMod p) (s : Finset (ZMod p)) (h2 : (2 : ZMod p) ≠ 0)
    (M : ℝ) (hM : 0 ≤ M) (hK : ∀ k : ZMod p, k ≠ 0 → ‖K k (a * k)‖ ≤ M) :
    count a s ≤ (s.card : ℝ) ^ 2 + M * s.card := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc : 0 ≤ count a s := by unfold count; positivity
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ‖(p : ℂ) * (count a s : ℂ)‖ := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hc]
    _ ≤ ∑ k : ZMod p, ‖K k (a * k) * (wave s k * conj (wave s k))‖ := by
      rw [count_eq]
      exact norm_sum_le _ _
    _ ≤ ∑ k : ZMod p, ((if k = 0 then (p : ℝ) * s.card ^ 2 else 0) + M * ‖wave s k‖ ^ 2) := by
      refine sum_le_sum fun k _ => ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, ← sq]
      by_cases hk : k = 0
      · rw [if_pos hk]
        apply le_add_of_le_of_nonneg _ (by positivity)
        have h₀ : ‖K k (a * k)‖ ≤ (p : ℝ) := by
          unfold K
          refine (trivialK (p := p) (univ : Finset (ZMod p)ˣ) _).trans ?_
          rw [card_univ, ZMod.card_units]
          exact_mod_cast Nat.sub_le p 1
        have h₁ : ‖wave s k‖ ≤ (s.card : ℝ) := trivialK (p := p) s (fun i => (-2 * i) * k)
        gcongr
      · rw [if_neg hk, zero_add]
        exact mul_le_mul_of_nonneg_right (hK k hk) (sq_nonneg _)
    _ = _ := by
      rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), ← mul_sum, wave_energy s h2]
      ring

private lemma count_lower {a z : ZMod p} (ha : a ≠ 0) (hz : a = z * z)
    (h2 : (2 : ZMod p) ≠ 0) (s : Finset (ZMod p))
    (hs : ∀ i ∈ s, ∀ j ∈ s, IsSquare ((i - j) ^ 2 - a)) :
    (s.card : ℝ) * (2 * s.card - 2) ≤ count a s := by
  have hδ (i w : ZMod p) : (∑ j ∈ s, if i - j = w then (1 : ℝ) else 0) ≤ 1 := by
    rw [sum_boole]
    suffices #{j ∈ s | i - j = w} ≤ 1 by exact_mod_cast this
    apply card_le_one.mpr
    intro j hj k hk
    exact sub_right_injective ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm)
  have hrow (i : ZMod p) (hi : i ∈ s) :
      2 * (s.card : ℝ) - 2 ≤ ∑ j ∈ s, ((roots a (i - j)).card : ℝ) := by
    have h := sum_le_sum (s := s) fun j hj => rootLower ha hz h2 (hs i hi j hj)
    rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_add_distrib] at h
    linarith [hδ i z, hδ i (-z)]
  simpa only [count, sum_const, nsmul_eq_mul] using sum_le_sum hrow

/- 两个计数界给出 |S| - 2 ≤ M，其中 M 是非零频率上最大的模。 -/
private lemma diff_bound {a : ZMod p} (ha : a ≠ 0) (ha' : IsSquare a)
    (h2 : (2 : ZMod p) ≠ 0) (s : Finset (ZMod p))
    (hs : ∀ i ∈ s, ∀ j ∈ s, IsSquare ((i - j) ^ 2 - a)) :
    (s.card - 2) ^ 4 ≤ 3 * p ^ 3 := by
  obtain ⟨z, hz⟩ := ha'
  by_cases h : s.card ≤ 2
  · rw [Nat.sub_eq_zero_of_le h]
    simp
  have h₂ : 2 ≤ s.card := by omega
  have hp : (0 : ℝ) < s.card := by exact_mod_cast (show 0 < s.card by omega)
  let T := (univ : Finset (ZMod p)).erase 0
  have ht : T.Nonempty := ⟨1, mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩⟩
  obtain ⟨k, hk, hmax⟩ := exists_max_image T (fun u => ‖K u (a * u)‖) ht
  have hu := count_upper a s h2 _ (norm_nonneg (K k (a * k)))
    (fun u hu => hmax u (mem_erase.mpr ⟨hu, mem_univ _⟩))
  have hl := count_lower ha hz h2 s hs
  have hsub : ((s.card - 2 : ℕ) : ℝ) ≤ ‖K k (a * k)‖ := by
    rw [Nat.cast_sub h₂, Nat.cast_ofNat]
    apply le_of_mul_le_mul_left _ hp
    linarith
  have he := (pow_le_pow_left₀ (by positivity) hsub 4).trans
    (K_bound k _ (mul_ne_zero ha (mem_erase.mp hk).1))
  exact_mod_cast he

private lemma initial_bound {a : ZMod p} (ha : a ≠ 0) (ha' : IsSquare a)
    (h2 : (2 : ZMod p) ≠ 0) {m : ℕ} (hm : m ≤ p)
    (hs : ∀ n : ℕ, n < m → IsSquare ((n : ZMod p) ^ 2 - a)) :
    (m - 2) ^ 4 ≤ 3 * p ^ 3 := by
  let s := (range m).image (fun n : ℕ => (n : ZMod p))
  have hcard : s.card = m := by
    refine (card_image_of_injOn ?_).trans (card_range m)
    intro i hi j hj he
    have h : (i : ZMod p).val = (j : ZMod p).val := congrArg ZMod.val he
    rw [val_natCast_of_lt ((mem_range.mp hi).trans_le hm),
        val_natCast_of_lt ((mem_range.mp hj).trans_le hm)] at h
    exact h
  rw [← hcard]
  apply diff_bound ha ha' h2
  intro i hi j hj
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
  rw [mem_range] at hu hv
  rcases le_total v u with h | h
  · simpa only [Nat.cast_sub h] using hs (u - v) (by omega)
  · rw [show ((u : ZMod p) - v) ^ 2 = ((v : ZMod p) - u) ^ 2 by ring]
    simpa only [Nat.cast_sub h] using hs (v - u) (by omega)

end Cipolla

open Cipolla

theorem OMA.solution : type_of% @OMA.S_mo_366715_c2.main := by
  classical
  intro p hp hp2 a ha ha'
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : 2 < p := lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)
    have hv := ZMod.val_natCast_of_lt h
    rw [Nat.cast_ofNat] at hv
    intro e
    simp [e] at hv
  obtain ⟨n, hn, hfail⟩ := someFailure ha h2
  have ex : ∃ x : ℕ, ¬ IsSquare ((x : ZMod p) ^ 2 - a) := ⟨n, hfail⟩
  have hmin (y : ℕ) (hy : y < Nat.find ex) : IsSquare ((y : ZMod p) ^ 2 - a) :=
    not_not.mp (Nat.find_min ex hy)
  exact ⟨Nat.find ex, Nat.find_spec ex, hmin,
    initial_bound ha ha' h2 ((Nat.find_min' ex hfail).trans hn.le) hmin⟩
