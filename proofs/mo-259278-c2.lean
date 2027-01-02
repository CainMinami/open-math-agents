import OMAStatements.S_mo_259278_c2
import Mathlib

namespace W2Tet
open OMA.S_mo_259278_c2 Filter Topology

lemma fac_ne {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (n : ℕ) : (1 - (q : ℂ) ^ (n + 1)) ≠ 0 := by
  have h : q ^ (n + 1) < 1 := pow_lt_one₀ h0.le h1 (by omega)
  have : (1 - q ^ (n + 1) : ℝ) ≠ 0 := by linarith
  exact_mod_cast this

lemma qfac_ne {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (n : ℕ) : qfac q n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => fac_ne h0 h1 i

lemma qfac_succ (q : ℝ) (n : ℕ) : qfac q (n + 1) = qfac q n * (1 - (q : ℂ) ^ (n + 1)) :=
  Finset.prod_range_succ _ _

/-- The alternating q-binomial sum vanishes. -/
lemma gauss {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (M : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (M + 1),
      (-1 : ℂ) ^ p.1 * (q : ℂ) ^ (p.1.choose 2) / qfac q p.1 * (1 / qfac q p.2) = 0 := by
  have key : (1 - (q : ℂ) ^ (M + 1)) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (M + 1),
      (-1 : ℂ) ^ p.1 * (q : ℂ) ^ (p.1.choose 2) / qfac q p.1 * (1 / qfac q p.2)
      = (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (M + 1), (1 - (q : ℂ) ^ p.1) *
          ((-1 : ℂ) ^ p.1 * (q : ℂ) ^ (p.1.choose 2) / qfac q p.1 * (1 / qfac q p.2)))
        + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (M + 1), (q : ℂ) ^ p.1 * (1 - (q : ℂ) ^ p.2) *
          ((-1 : ℂ) ^ p.1 * (q : ℂ) ^ (p.1.choose 2) / qfac q p.1 * (1 / qfac q p.2)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]; ring
  rw [Finset.Nat.sum_antidiagonal_succ
    (f := fun p => (1 - (q : ℂ) ^ p.1) *
          ((-1 : ℂ) ^ p.1 * (q : ℂ) ^ (p.1.choose 2) / qfac q p.1 * (1 / qfac q p.2))), Finset.Nat.sum_antidiagonal_succ'
    (f := fun p => (q : ℂ) ^ p.1 * (1 - (q : ℂ) ^ p.2) *
          ((-1 : ℂ) ^ p.1 * (q : ℂ) ^ (p.1.choose 2) / qfac q p.1 * (1 / qfac q p.2)))] at key
  simp only [pow_zero, sub_self, zero_mul, mul_zero, zero_add, add_zero] at key
  rw [← Finset.sum_add_distrib] at key
  refine (mul_eq_zero.1 (key.trans (Finset.sum_eq_zero ?_))).resolve_left (fac_ne h0 h1 M)
  · rintro ⟨i, j⟩ -
    have a1 := qfac_ne h0 h1 i
    have a2 := qfac_ne h0 h1 j
    have a3 := fac_ne h0 h1 i
    have a4 := fac_ne h0 h1 j
    have e : (i + 1).choose 2 = i + i.choose 2 := by
      rw [Nat.choose_succ_succ' i 1, Nat.choose_one_right]
    simp only [qfac_succ, e, pow_add _ i (i.choose 2), pow_succ (-1 : ℂ) i]
    field_simp
    ring

lemma qbinW_nat {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (m n : ℕ) (h : n ≤ m) :
    qbinW q ((q : ℂ) ^ m) n = qfac q m / (qfac q n * qfac q (m - n)) := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have key : ∀ n ≤ m, (∏ i ∈ Finset.range n, (1 - (q : ℂ) ^ m / (q : ℂ) ^ i)) * qfac q (m - n)
      = qfac q m := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [← ih (by omega), Finset.prod_range_succ, show m - n = (m - (n + 1)) + 1 by omega,
        qfac_succ, show m - (n + 1) + 1 = m - n by omega, pow_sub₀ _ hq (by omega)]
      ring
  have a1 := qfac_ne h0 h1 n
  have a2 := qfac_ne h0 h1 (m - n)
  rw [qbinW, ← key n h]; field_simp

lemma qbinW_zero {q : ℝ} (h0 : 0 < q) (m n : ℕ) (h : m < n) :
    qbinW q ((q : ℂ) ^ m) n = 0 := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  rw [qbinW, Finset.prod_eq_zero (Finset.mem_range.2 h), zero_div]
  rw [div_self (pow_ne_zero _ hq), sub_self]

lemma interp {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (N m : ℕ) (h : m < N) :
    partialSum q N ((q : ℂ) ^ m) = (tower q m : ℂ) := by
  have s1 : partialSum q N ((q : ℂ) ^ m) = partialSum q (m + 1) ((q : ℂ) ^ m) := by
    symm
    refine Finset.sum_subset (Finset.range_subset_range.2 h) fun n _ hn => ?_
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [qbinW_zero h0 m n (by simpa using hn)]; ring
  rw [s1, partialSum, Finset.sum_comm' (t' := Finset.range (m + 1))
    (s' := fun k => Finset.Ico k (m + 1))
    (by intro x y; simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  have inner : ∀ k ∈ Finset.range (m + 1), (∑ n ∈ Finset.Ico k (m + 1),
      (-1) ^ (n - k) * (q : ℂ) ^ ((n - k).choose 2) * qbinW q ((q : ℂ) ^ m) n * qbin q n k *
        (tower q k : ℂ)) = qfac q m / qfac q k * (tower q k : ℂ) *
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m - k),
      (-1 : ℂ) ^ p.1 * (q : ℂ) ^ (p.1.choose 2) / qfac q p.1 * (1 / qfac q p.2) := by
    intro k hk
    have hk' : k ≤ m := by simpa [Nat.lt_succ_iff] using hk
    rw [Finset.sum_Ico_eq_sum_range, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.mul_sum, show m + 1 - k = (m - k).succ by omega]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ m - k := by simpa [Nat.lt_succ_iff] using hj
    rw [qbinW_nat h0 h1 m (k + j) (by omega), qbin, show k + j - k = j by omega,
      show m - (k + j) = m - k - j by omega]
    have a1 := qfac_ne h0 h1 (k + j)
    have a2 := qfac_ne h0 h1 k
    have a3 := qfac_ne h0 h1 j
    have a4 := qfac_ne h0 h1 (m - k - j)
    field_simp
  rw [Finset.sum_congr rfl inner, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · have e0 : qfac q 0 = 1 := by simp [qfac]
    simp [e0, div_self (qfac_ne h0 h1 m)]
  · intro k hk
    have : k < m := by simpa using hk
    rw [show m - k = (m - k - 1) + 1 by omega, gauss h0 h1, mul_zero]

/-- Identity theorem for the nodes `q^m`. -/
lemma ident {q : ℝ} (h0 : 0 < q) (h1 : q < 1) {R : ℝ} (hR : 0 < R) {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 R)) (hG : DifferentiableOn ℂ G (Metric.ball 0 R))
    (h : ∀ᶠ m : ℕ in atTop, F ((q : ℂ) ^ m) = G ((q : ℂ) ^ m)) :
    Set.EqOn F G (Metric.ball 0 R) := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hlim : Tendsto (fun m : ℕ => (q : ℂ) ^ m) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_,
      Eventually.of_forall fun m => pow_ne_zero _ hq⟩
    simpa [abs_of_pos h0] using h1
  exact (hF.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hG.analyticOnNhd Metric.isOpen_ball) (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self hR) (hlim.frequently h.frequently)

end W2Tet

open OMA.S_mo_259278_c2 Filter Topology W2Tet in
theorem OMA.solution : type_of% @OMA.S_mo_259278_c2.main := by
  intro q h0 h1
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  refine ⟨fun N m h => by rw [Complex.cpow_natCast]; exact interp h0 h1 N m h, ?_⟩
  intro s G hG
  have hR : 0 < q ^ s := Real.rpow_pos_of_pos h0 s
  have hmem : ∀ z : ℂ, s < z.re → (q : ℂ) ^ z ∈ Metric.ball (0 : ℂ) (q ^ s) := by
    intro z hz
    rw [mem_ball_zero_iff, Complex.norm_cpow_eq_rpow_re_of_pos h0]
    exact Real.rpow_lt_rpow_of_exponent_gt h0 h1 hz
  have hGd : DifferentiableOn ℂ G (Metric.ball 0 (q ^ s)) := by
    refine hG.differentiableOn (Eventually.of_forall fun N => ?_) Metric.isOpen_ball
    unfold partialSum qbinW
    fun_prop
  have hval : ∀ m : ℕ, (q : ℂ) ^ m ∈ Metric.ball (0 : ℂ) (q ^ s) →
      G ((q : ℂ) ^ m) = (tower q m : ℂ) := by
    intro m hm
    refine tendsto_nhds_unique (hG.tendsto_at hm) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop m] with N hN
    exact (interp h0 h1 N m hN).symm
  have hev : ∀ᶠ m : ℕ in atTop, (q : ℂ) ^ m ∈ Metric.ball (0 : ℂ) (q ^ s) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by simpa [abs_of_pos h0] using h1)).eventually
      (Metric.ball_mem_nhds _ hR)
  have hb : 0 < base q := Real.exp_pos _
  have hbc : (base q : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hshift : ∀ w ∈ Metric.ball (0 : ℂ) (q ^ s), (q : ℂ) * w ∈ Metric.ball (0 : ℂ) (q ^ s) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
    nlinarith [norm_nonneg w]
  have hfe : Set.EqOn (fun w => G (q * w)) (fun w => (base q : ℂ) ^ G w)
      (Metric.ball 0 (q ^ s)) := by
    refine ident h0 h1 hR (hGd.comp (by fun_prop) hshift) (hGd.const_cpow (Or.inl hbc)) ?_
    filter_upwards [hev] with m hm
    have h2 := hval (m + 1) (by rw [pow_succ']; exact hshift _ hm)
    rw [← pow_succ', h2, hval m hm, tower, Complex.ofReal_cpow hb.le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hGd.comp (fun z _ => ?_) hmem
    exact ((differentiableAt_id).const_cpow (Or.inl hq)).differentiableWithinAt
  · intro z hz
    rw [Complex.cpow_add _ _ hq, Complex.cpow_one, mul_comm]
    exact hfe (hmem z hz)
  · intro m hm
    have := hmem (m : ℂ) (by simpa using hm)
    rw [Complex.cpow_natCast] at this ⊢
    exact hval m this
  · intro F hF hFv z hz
    refine ident h0 h1 hR hF hGd ?_ (hmem z hz)
    filter_upwards [hev, hFv] with m hm hv
    rw [hval m hm, ← hv, Complex.cpow_natCast]
