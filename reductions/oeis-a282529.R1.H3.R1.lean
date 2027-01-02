import OMAReductions.R_oeis_a282529_R1

-- Credit: @djinyus
-- Source: https://oeis.org/A282529
-- A finite collision test for decimal normality of the factorial product.

namespace OMA.R_oeis_a282529_R1_H3_R1

open OMA.S_oeis_a282529 Finset Filter Topology

/-- Truncating at 4N factors gives any fixed number of guard digits beyond N. -/
def H1 : Prop :=
  ∀ k : ℕ, ∀ᶠ N : ℕ in atTop,
    let P := ∏ i ∈ range (4 * N), (1 - (1 : ℝ) / (i + 2).factorial)
    0 ≤ value ∧ value ≤ P ∧ (10 : ℝ) ^ (N + k) * (P - value) < 1

/-- One-sided collision bound for finite rational products. The summands count
ordered pairs of equal blocks, including the diagonal, normalized by N². -/
def H2 : Prop :=
  ∀ w : ℕ, 0 < w → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    let P := ∏ i ∈ range (4 * N), (1 - (1 : ℝ) / (i + 2).factorial)
    ∑ d ∈ range (10 ^ w), ((occurrences P w d N : ℝ) / N) ^ 2 <
      1 / (10 : ℝ) ^ w + ε

theorem guard_digits : H1 := by
  let a := fun i : ℕ => (1 : ℝ) / (i + 2).factorial
  let P := fun n : ℕ => ∏ i ∈ range n, (1 - a i)
  have apos (i : ℕ) : 0 ≤ a i := by unfold a; positivity
  have bound (i : ℕ) : a i ≤ (1 / 2 : ℝ) ^ (i + 1) := by
    have h : 2 ^ (i + 1) ≤ (i + 2).factorial := by
      induction i with
      | zero => decide
      | succ i ih =>
        rw [pow_succ, Nat.factorial_succ (i + 2), mul_comm]
        exact Nat.mul_le_mul (by omega) ih
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
  have step (i : ℕ) : P (i + 1) = P i * (1 - a i) := prod_range_succ _ _
  have unit (i : ℕ) : 0 ≤ P i ∧ P i ≤ 1 := by
    induction i with
    | zero => simp [P]
    | succ i ih =>
      have h := (bound i).trans (pow_le_one₀ (by norm_num) (by norm_num))
      rw [step]
      exact ⟨mul_nonneg ih.1 (by linarith),
        (mul_le_of_le_one_right ih.1 (by linarith [apos i])).trans ih.2⟩
  have hs : Summable a :=
    Summable.of_nonneg_of_le apos bound (by
      simp only [pow_succ]
      exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_right _)
  have hm : Multipliable (fun i => 1 - a i) := by
    simpa only [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hs.neg
  have lim : Tendsto P atTop (𝓝 value) := hm.hasProd.tendsto_prod_nat
  have tail (m n : ℕ) (h : m ≤ n) :
      P n ≤ P m ∧ P m - P n ≤ (1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ n := by
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n _ ih =>
      rw [step, pow_succ]
      have hp := mul_nonneg (unit n).1 (apos n)
      have hu := (mul_le_of_le_one_left (apos n) (unit n).2).trans (bound n)
      rw [pow_succ] at hu
      constructor <;> linarith [ih.1, ih.2]
  intro k
  have decay : Tendsto (fun n : ℕ => (10 / 16 : ℝ) ^ n * 10 ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 10 / 16) (by norm_num)).mul_const ((10 : ℝ) ^ k)
  filter_upwards [decay.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with N hN
  change 0 ≤ value ∧ value ≤ P (4 * N) ∧ _ * (P (4 * N) - value) < 1
  refine ⟨ge_of_tendsto lim (.of_forall fun i => (unit i).1),
    le_of_tendsto lim ((eventually_ge_atTop _).mono fun n hn => (tail _ n hn).1), ?_⟩
  have ht : P (4 * N) - value ≤ (1 / 2 : ℝ) ^ (4 * N) := by
    apply le_of_tendsto (tendsto_const_nhds.sub lim)
    filter_upwards [eventually_ge_atTop (4 * N)] with n hn
    exact (tail _ n hn).2.trans (sub_le_self _ (by positivity))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [pow_add, pow_mul, mul_right_comm, ← mul_pow]
  norm_num at hN ⊢
  exact hN

theorem mass (x : ℝ) (w N : ℕ) (hN : 0 < N) :
    ∑ d ∈ range (10 ^ w), (occurrences x w d N : ℝ) / N = 1 := by
  classical
  have count : ∑ d ∈ range (10 ^ w), (occurrences x w d N : ℝ) = N := by
    unfold occurrences
    simp only [← sum_boole]
    rw [sum_comm]
    have hb (j : ℕ) : block x j w < 10 ^ w := Nat.mod_lt _ (by positivity)
    simp [mem_range, hb]
  rw [← sum_div, count, div_self (by positivity)]

theorem individual (h : H2) (w d : ℕ) (hw : 0 < w) (hd : d < 10 ^ w)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      let P := ∏ i ∈ range (4 * N), (1 - (1 : ℝ) / (i + 2).factorial)
      |(occurrences P w d N : ℝ) / N - 1 / (10 : ℝ) ^ w| < ε := by
  filter_upwards [h w hw (ε ^ 2) (by positivity), eventually_gt_atTop 0] with N hN hn
  let P := ∏ i ∈ range (4 * N), (1 - (1 : ℝ) / (i + 2).factorial)
  let f := fun a => (occurrences P w a N : ℝ) / N
  let c := 1 / (10 : ℝ) ^ w
  have hs : ∑ a ∈ range (10 ^ w), f a = 1 := mass P w N hn
  have iden : ∑ a ∈ range (10 ^ w), (f a - c) ^ 2 =
      (∑ a ∈ range (10 ^ w), (f a) ^ 2) - c := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      hs, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    unfold c
    field_simp
    ring
  change (∑ a ∈ range (10 ^ w), (f a) ^ 2) < c + ε ^ 2 at hN
  change |f d - c| < ε
  have hi : (f d - c) ^ 2 ≤ ∑ a ∈ range (10 ^ w), (f a - c) ^ 2 :=
    single_le_sum (f := fun a => (f a - c) ^ 2) (fun _ _ => sq_nonneg _) (mem_range.mpr hd)
  rw [iden] at hi
  nlinarith [sq_abs (f d - c)]

theorem zero_run {x y : ℝ} (j w L : ℕ) (hx : 0 ≤ x) (hxy : x ≤ y)
    (ht : (10 : ℝ) ^ (j + w + L) * (y - x) < 1)
    (hne : block x j w ≠ block y j w) : block y (j + w) L = 0 := by
  let a := (10 : ℝ) ^ (j + w) * x
  let b := (10 : ℝ) ^ (j + w) * y
  have hab : a ≤ b := mul_le_mul_of_nonneg_left hxy (by positivity)
  have hlt : ⌊a⌋₊ < ⌊b⌋₊ := lt_of_le_of_ne (Nat.floor_mono hab)
    (fun h => hne (congrArg (fun t => t % 10 ^ w) h))
  have ha : a < (⌊b⌋₊ : ℝ) := (Nat.floor_lt (by unfold a; positivity)).mp hlt
  have hb : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith [show 0 ≤ a by unfold a; positivity])
  have ht' : (10 : ℝ) ^ L * (b - a) < 1 := by
    unfold b a
    rw [pow_add] at ht
    convert ht using 1
    ring
  have eq : ⌊(10 : ℝ) ^ (j + w + L) * y⌋₊ = 10 ^ L * ⌊b⌋₊ := by
    rw [pow_add, mul_comm ((10 : ℝ) ^ (j + w)), mul_assoc]
    change ⌊(10 : ℝ) ^ L * b⌋₊ = _
    apply Nat.floor_eq_iff (by have : 0 ≤ b := (Nat.cast_nonneg _).trans hb; positivity) |>.mpr
    push_cast
    constructor
    · exact mul_le_mul_of_nonneg_left hb (by positivity)
    · linarith [mul_lt_mul_of_pos_left ha (by positivity : 0 < (10 : ℝ) ^ L)]
  unfold block
  rw [eq]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _)

theorem transfer {x y : ℝ} (N w d L : ℕ) (hx : 0 ≤ x) (hxy : x ≤ y)
    (ht : (10 : ℝ) ^ (N + (w + L)) * (y - x) < 1) :
    |(occurrences x w d N : ℝ) / N - (occurrences y w d N : ℝ) / N| ≤
      (occurrences y L 0 N : ℝ) / N + (w : ℝ) / N := by
  classical
  let S := fun z : ℝ => (range N).filter fun j => block z j w = d
  let B := (range N).filter fun j => block x j w ≠ block y j w
  let T := (range N).filter fun j => block y j L = 0
  have hc : B.card ≤ T.card + w := by
    have hi : B.card ≤ (T ∪ Ico N (N + w)).card := by
      apply card_le_card_of_injOn (fun j => j + w)
      · intro j hj
        obtain ⟨hj, ne⟩ := mem_filter.mp hj
        have hj' := mem_range.mp hj
        apply mem_union.mpr
        by_cases h : j + w < N
        · left
          refine mem_filter.mpr ⟨mem_range.mpr h, zero_run j w L hx hxy ?_ ne⟩
          apply lt_of_le_of_lt _ ht
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (by omega)) (sub_nonneg.mpr hxy)
        · exact Or.inr (mem_Ico.mpr ⟨Nat.le_of_not_gt h, Nat.add_lt_add_right hj' w⟩)
      · intro i _ j _ he
        exact Nat.add_right_cancel he
    simpa [Nat.card_Ico] using hi.trans (card_union_le _ _)
  have h₁ : (S x).card ≤ (S y).card + B.card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro j hj
    obtain ⟨h, e⟩ := mem_filter.mp hj
    by_cases q : block x j w = block y j w
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h, q.symm.trans e⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨h, q⟩))
  have h₂ : (S y).card ≤ (S x).card + B.card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro j hj
    obtain ⟨h, e⟩ := mem_filter.mp hj
    by_cases q : block x j w = block y j w
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h, q.trans e⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨h, q⟩))
  change |((S x).card : ℝ) / N - ((S y).card : ℝ) / N| ≤ (T.card : ℝ) / N + (w : ℝ) / N
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N), ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h₃ : ((S x).card : ℝ) ≤ (S y).card + (T.card + (w : ℝ)) := by
    exact_mod_cast h₁.trans (Nat.add_le_add_left hc _)
  have h₄ : ((S y).card : ℝ) ≤ (S x).card + (T.card + (w : ℝ)) := by
    exact_mod_cast h₂.trans (Nat.add_le_add_left hc _)
  rw [abs_le]
  constructor <;> linarith

theorem main : H1 → H2 → OMA.R_oeis_a282529_R1.H3 := by
  intro tail collision w d hw hd
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' : 0 < ε / 4 := by positivity
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one he' (by norm_num : (1 / 10 : ℝ) < 1)
  let L := l + 1
  have small : 1 / (10 : ℝ) ^ L < ε / 4 := by
    rw [← one_pow (M := ℝ) L, ← div_pow]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by unfold L; omega : l ≤ L)) hl
  have edge : Tendsto (fun n : ℕ => (w : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [tail (w + L), individual collision w d hw hd _ he',
    individual collision L 0 (by unfold L; omega) (by positivity) _ he',
    edge.eventually (gt_mem_nhds he')] with N ht hd' h0 hN
  let P := ∏ i ∈ range (4 * N), (1 - (1 : ℝ) / (i + 2).factorial)
  have diff := transfer (x := value) (y := P) N w d L ht.1 ht.2.1 ht.2.2
  change |(occurrences P w d N : ℝ) / N - 1 / (10 : ℝ) ^ w| < ε / 4 at hd'
  change |(occurrences P L 0 N : ℝ) / N - 1 / (10 : ℝ) ^ L| < ε / 4 at h0
  change (w : ℝ) / N < ε / 4 at hN
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (abs_sub_le _ ((occurrences P w d N : ℝ) / N) _)
  linarith [(abs_lt.mp h0).2]

end OMA.R_oeis_a282529_R1_H3_R1
