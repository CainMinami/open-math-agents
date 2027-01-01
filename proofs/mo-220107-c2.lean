import OMAStatements.S_mo_220107_c2

/-!
先在所有采样相位组成的紧空间中选取收敛子列。两项指数之差可以任意大，
而对应的相位比对每个固定的 m 都趋于 1。

第 k 步在旧多项式后追加一份平移 d 个位置、乘以 -2/(k+4) 的副本。
对每个固定采样点，整段的和为 O(1/k)，所有前缀的和一致有界。
因此新增段内的任意部分和也为 O(1/k)。最后把第 i 项放在分母 2^i 处。
-/

open Filter Finset Topology
noncomputable section
namespace SparseSeries

def z (m : ℤ) : ℂ := ((2 : ℂ) ^ (Complex.I * m))⁻¹

lemma unit_z (m : ℤ) : ‖z m‖ = 1 := by
  have h : Complex.log 2 = (Real.log 2 : ℂ) := by
    simp
  rw [z, norm_inv, Complex.cpow_def_of_ne_zero (by norm_num), Complex.norm_exp, h]
  simp [-Complex.ofNat_log]

lemma shifts : ∃ q : ℕ → ℕ → ℕ, (∀ k l, l ≤ q k l) ∧
    ∀ (L : ℕ → ℕ) (m : ℤ), Tendsto (fun k => z m ^ q k (L k)) atTop (𝓝 1) := by
  let x : ℕ → ℤ → Circle := fun n m => ⟨z m ^ n, by
    change z m ^ n ∈ Metric.sphere (0 : ℂ) 1; rw [Metric.mem_sphere, dist_zero_right, norm_pow, unit_z, one_pow]⟩
  obtain ⟨a, -, φ, hφ, ht⟩ := isCompact_univ.tendsto_subseq
    (x := x) (fun _ => Set.mem_univ _)
  refine ⟨fun k l => φ (φ k + l) - φ k, fun k l => ?_, ?_⟩
  · have := hφ.id_le (φ k + l)
    exact Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact this)
  intro L m
  have h : Tendsto (fun k => z m ^ φ k) atTop (𝓝 (a m : ℂ)) :=
    (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.mp ht m)
  have hu : Tendsto (fun k => φ k + L k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right _ _) hφ.tendsto_atTop
  have hn : (a m : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hz : z m ≠ 0 := norm_pos_iff.mp (by rw [unit_z]; norm_num)
  have hd := (h.comp hu).div h hn
  rw [div_self hn] at hd
  exact hd.congr' (Eventually.of_forall fun k =>
     (pow_sub₀ _ hz (hφ.id_le (φ k + L k) |>.trans' (Nat.le_add_right _ _))).symm)

variable (q : ℕ → ℕ → ℕ)

def len : ℕ → ℕ
  | 0 => 1
  | k+1 => q k (len k) + len k

def d (k : ℕ) := q k (len q k)
def c (k : ℕ) : ℝ := 2 / (k + 4 : ℝ)

def f : ℕ → ℕ → ℂ
  | 0, n => if n = 0 then 1 else 0
  | k+1, n => if n < d q k then f k n else -(c k : ℂ) * f k (n - d q k)

def S (m : ℤ) (k N : ℕ) := ∑ n ∈ range N, f q k n * z m ^ n
def E (m : ℤ) (k : ℕ) := S q m k (len q k)

variable (hq : ∀ k l, l ≤ q k l)
include hq

lemma growth : StrictMono (len q) := by
  have aux (k : ℕ) : 0 < len q k := by
    induction k with
    | zero => simp [len]
    | succ k ih => rw [len]; omega
  apply strictMono_nat_of_lt_succ
  intro k
  rw [len]
  have := hq k (len q k)
  have := aux k
  omega

omit hq in
lemma support (k n : ℕ) (hn : len q k ≤ n) : f q k n = 0 := by
  induction k generalizing n with
  | zero => simp [len] at hn; simp [f, Nat.ne_of_gt hn]
  | succ k ih =>
    change d q k + len q k ≤ n at hn
    rw [f, if_neg (by omega), ih _ (by omega), mul_zero]

omit hq in
lemma flat (m : ℤ) (k N : ℕ) (hN : len q k ≤ N) : S q m k N = E q m k := by
  symm
  apply sum_subset (range_mono hN)
  intro n _ hn
  rw [support q k n (by simpa using hn), zero_mul]

omit hq in
lemma old (m : ℤ) (k N : ℕ) (hN : N ≤ d q k) :
    S q m (k+1) N = S q m k N := by
  apply sum_congr rfl
  intro i hi
  rw [f, if_pos ((mem_range.mp hi).trans_le hN)]

lemma block (m : ℤ) (k r : ℕ) :
    S q m (k+1) (d q k + r) = E q m k - (c k : ℂ) * z m ^ d q k * S q m k r := by
  unfold S
  rw [sum_range_add]
  change S q m (k+1) (d q k) + _ = _
  rw [old q m k _ le_rfl, flat q m k (d q k) (hq k _), mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro n _
  rw [f, if_neg (by omega), Nat.add_sub_cancel_left, pow_add]
  ring

omit hq in
lemma weight (k : ℕ) : 0 ≤ c k ∧ c k ≤ 1 := by
  unfold c
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]

omit hq in
lemma contract (w : ℂ) (hw : ‖1 - w‖ ≤ 1/2) (k : ℕ) :
    ‖1 - (c k : ℂ) * w‖ ≤ 1 - c k / 2 := by
  obtain ⟨hc, hc'⟩ := weight k
  rw [show 1 - (c k : ℂ) * w = ((1 - c k : ℝ) : ℂ) + (c k : ℂ) * (1 - w) by
    push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hc'), abs_of_nonneg hc]
  nlinarith

lemma tailBound (m : ℤ) (k r : ℕ) :
    ‖S q m (k+1) (d q k + r)‖ ≤ ‖E q m k‖ + c k * ‖S q m k r‖ := by
  rw [block q hq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pow, unit_z, one_pow, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (weight k).1]

lemma estimates (m : ℤ) (ht : Tendsto (fun k => z m ^ d q k) atTop (𝓝 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ k ≥ K,
      (k + 3 : ℝ) * ‖E q m k‖ ≤ C ∧ ∀ N, ‖S q m k N‖ ≤ C := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ht (1/2) (by norm_num))
  let C := (K + 3 : ℝ) * ‖E q m K‖ + ∑ n ∈ range (len q K + 1), ‖S q m K n‖
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C, hc, K, ?_⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    constructor
    · unfold C; exact le_add_of_nonneg_right (by positivity)
    intro N
    have he : S q m K N = S q m K (min N (len q K)) := by
      rcases le_total N (len q K) with h|h
      · rw [min_eq_left h]
      · rw [min_eq_right h]; exact flat q m K N h
    rw [he]
    unfold C
    refine le_add_of_nonneg_of_le (by positivity) (single_le_sum (f := fun n => ‖S q m K n‖)
      (fun _ _ => norm_nonneg _) (mem_range.mpr ?_))
    omega
  | succ k hk ih =>
    have hw : ‖1 - z m ^ d q k‖ ≤ 1/2 := by
      simpa [dist_eq_norm, norm_sub_rev] using (hK k hk).le
    have hk0 : (0:ℝ) ≤ k := by positivity
    constructor
    · change (↑(k+1 : ℕ) + 3 : ℝ) * ‖S q m (k+1) (d q k + len q k)‖ ≤ C
      rw [block q hq]
      change _ * ‖E q m k - _ * E q m k‖ ≤ C
      rw [← one_sub_mul, norm_mul, Nat.cast_succ]
      refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (contract _ hw k) (norm_nonneg _)) (by positivity)) ?_
      rw [← mul_assoc, show ((k:ℝ) + 1 + 3) * (1 - c k / 2) = k + 3 by
        unfold c; field_simp; ring]
      exact ih.1
    intro N
    by_cases hn : N ≤ d q k
    · rw [old q m k N hn]; exact ih.2 N
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (lt_of_not_ge hn).le
    refine (tailBound q hq m k r).trans ?_
    have h1 : 3 * ‖E q m k‖ ≤ C := by nlinarith [ih.1, norm_nonneg (E q m k)]
    have h2 : c k ≤ 1/2 := by unfold c; rw [div_le_iff₀ (by positivity)]; linarith
    linarith [mul_le_mul h2 (ih.2 r) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)]

def g (n : ℕ) := f q n n

lemma stable (k j n : ℕ) (h : k ≤ j) (hn : n < len q k) :
    f q j n = f q k n := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have hd : n < d q j := (hn.trans_le ((growth q hq).monotone hj)).trans_le (hq j _)
    rw [f, if_pos hd, ih]

lemma agree (k n : ℕ) (hn : n < len q k) : g q n = f q k n := by
  unfold g
  rcases le_total k n with h|h
  · exact stable q hq _ _ _ h hn
  · have hh : n < len q n := by
      suffices ∀ i, i < len q i from this n
      intro i
      induction i with
      | zero => simp [len]
      | succ i ih =>
        have hi := growth q hq (Nat.lt_succ_self i)
        exact lt_of_le_of_lt ih hi
    exact (stable q hq _ _ _ h hh).symm

lemma vanishes (m : ℤ) (ht : Tendsto (fun k => z m ^ d q k) atTop (𝓝 1)) :
    Tendsto (fun N => ∑ n ∈ range N, g q n * z m ^ n) atTop (𝓝 0) := by
  obtain ⟨C, hC, K, hK⟩ := estimates q hq m ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨J, hJ⟩ := exists_nat_gt (3*C / ε)
  refine eventually_atTop.2 ⟨len q (max J K), fun N hN => ?_⟩
  have hex : ∃ i, N < len q i := ((growth q hq).tendsto_atTop.eventually
    (eventually_gt_atTop N)).exists
  have hmin := Nat.find_spec hex
  have hbig : max J K < Nat.find hex := (growth q hq).lt_iff_lt.mp (hN.trans_lt hmin)
  obtain ⟨k, he⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by omega)
  have hk : len q k ≤ N := le_of_not_gt (Nat.find_min hex (show k < Nat.find hex by omega))
  rw [he] at hmin
  rw [dist_zero_right, show (∑ n ∈ range N, g q n * z m ^ n) = S q m (k+1) N by
    apply sum_congr rfl
    intro n hn
    rw [agree q hq (k+1) n ((mem_range.mp hn).trans hmin)]]
  obtain ⟨hE, hS⟩ := hK k (by omega)
  have hb : ‖S q m (k+1) N‖ ≤ ‖E q m k‖ + c k * C := by
    by_cases h : N ≤ d q k
    · rw [old q m k N h, flat q m k N hk]
      exact le_add_of_nonneg_right (mul_nonneg (weight k).1 hC)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (lt_of_not_ge h).le
    rw [hr]
    exact (tailBound q hq m k r).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hS r) (weight k).1))
  refine hb.trans_lt ?_
  have hj : (J:ℝ) ≤ k := by exact_mod_cast (show J ≤ k by omega)
  have hu : 3*C < (k + 3 : ℝ) * ε :=
    (div_lt_iff₀ hε).mp (hJ.trans (by linarith))
  have hv : (k + 3 : ℝ) * c k ≤ 2 := by
    unfold c
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ k + 3)
  rw [mul_add, ← mul_assoc]
  linarith [mul_le_mul_of_nonneg_right hv hC]

omit hq

def pos (i : ℕ) : ℕ := 2^i - 1

lemma pos_spec (i : ℕ) : pos i + 1 = 2 ^ i :=
  Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by decide))

def a (n : ℕ) : ℂ :=
  if n + 1 = 2 ^ Nat.log 2 (n+1) then
    g q (Nat.log 2 (n+1)) * ((n : ℂ) + 1) ^ ((1:ℂ)/2)
  else 0

lemma term (i : ℕ) (m : ℤ) :
    a q (pos i) / ((pos i : ℂ) + 1) ^ ((1:ℂ)/2 + Complex.I * m) =
      g q i * z m ^ i := by
  have hp : (pos i : ℂ) + 1 = 2 ^ i := by exact_mod_cast pos_spec i
  have h2 : (2:ℂ) ^ i ≠ 0 := pow_ne_zero _ (by norm_num)
  have hh : ((2:ℂ) ^ i) ^ (Complex.I * m) = ((2:ℂ) ^ (Complex.I * m)) ^ i := by
    have h := Complex.cpow_mul_ofReal_nonneg (by norm_num : (0:ℝ) ≤ 2) (i:ℝ) (Complex.I * m)
    rw [Real.rpow_natCast, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.cpow_nat_mul] at h
    norm_num at h
    exact h.symm
  unfold a
  rw [pos_spec, Nat.log_pow (by decide : 1 < 2), if_pos rfl, hp,
    Complex.cpow_add _ _ h2, hh, z, inv_pow]
  have hu : ((2:ℂ) ^ i) ^ ((1:ℂ)/2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h2)
  rw [mul_comm (g q i), mul_div_mul_left _ _ hu, div_eq_mul_inv]

lemma transfer (m : ℤ) (N : ℕ) (hN : N ≠ 0) :
    (∑ n ∈ range N, a q n / ((n : ℂ) + 1) ^ ((1:ℂ)/2 + Complex.I * m)) =
      ∑ i ∈ range (Nat.log 2 N + 1), g q i * z m ^ i := by
  have hi : Function.Injective pos := by
    intro i j h
    have hx : (2:ℕ)^i = 2^j := by rw [← pos_spec, ← pos_spec, h]
    exact (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective hx
  have hs : (range (Nat.log 2 N + 1)).image pos ⊆ range N := by
    intro n hn
    obtain ⟨i, hi', rfl⟩ := mem_image.mp hn
    have hb := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hN).mp
      (Nat.le_of_lt_succ (mem_range.mp hi'))
    rw [← pos_spec] at hb
    exact mem_range.mpr hb
  rw [← sum_subset hs, sum_image hi.injOn]
  · exact sum_congr rfl (fun i _ => term q i m)
  intro n hn hn'
  have hne : n + 1 ≠ 2 ^ Nat.log 2 (n+1) := by
    intro h
    apply hn'
    refine mem_image.mpr ⟨Nat.log 2 (n+1), mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
    · apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) hN).mpr
      rw [← h]
      exact mem_range.mp hn
    · exact Nat.add_right_cancel ((pos_spec _).trans h.symm)
  rw [a, if_neg hne, zero_div]

end SparseSeries

open SparseSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220107_c2.main) := by
  intro unique
  obtain ⟨q, hq, ht⟩ := shifts
  have ha : OMA.S_mo_220107_c2.Samples (a q) (fun _ => 0) := by
    intro m
    have hl : Tendsto (fun N => Nat.log 2 N + 1) atTop atTop := by
      refine tendsto_atTop.2 (fun b => eventually_atTop.2 ⟨2^b, fun N hN => ?_⟩)
      have hn : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hN)
      exact Nat.le_succ_of_le ((Nat.le_log_iff_pow_le (by decide : 1 < 2) hn).mpr hN)
    exact ((vanishes q hq m (ht (len q) m)).comp hl).congr'
      ((eventually_gt_atTop 0).mono fun N hN => (transfer q m N hN.ne').symm)
  have he := unique (a q) (fun _ => 0) (fun _ => 0) ha (by
    intro m
    simp)
  have hz := congrFun he 0
  simp [a, g, f] at hz
