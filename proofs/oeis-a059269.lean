import OMAStatements.S_oeis_a059269
import Mathlib

namespace OMA.P_oeis_a059269

open Finset Filter Topology ArithmeticFunction Asymptotics
open scoped ArithmeticFunction.Moebius Classical

lemma key {a b : ℕ} (ha : Squarefree a) (hb : b ≠ 0) (p : ℕ) :
    (a * b ^ 3).factorization p % 3 ≤ 1 ∧
      (a * b ^ 3).factorization p / 3 = b.factorization p := by
  have h1 := (Nat.squarefree_iff_factorization_le_one ha.ne_zero).1 ha p
  rw [Nat.factorization_mul ha.ne_zero (pow_ne_zero 3 hb), Nat.factorization_pow]
  simp
  omega

lemma exists_dec {m : ℕ} (hm : m ≠ 0) (h : ∀ p, m.factorization p % 3 ≤ 1) :
    ∃ a b, Squarefree a ∧ b ≠ 0 ∧ m = a * b ^ 3 := by
  let f := m.factorization.mapRange (· / 3) (Nat.zero_div _)
  have hf : ∀ p ∈ f.support, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)
  let b := f.prod (· ^ ·)
  have hfb : b.factorization = f := Nat.prod_pow_factorization_eq_self hf
  have hb0 : b ≠ 0 := prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hf p hp).ne_zero
  have hdvd : b ^ 3 ∣ m := by
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hb0) hm, Nat.factorization_pow, hfb]
    exact fun p => Nat.mul_div_le _ _
  refine ⟨_, _, ?_, hb0, (Nat.div_mul_cancel hdvd).symm⟩
  rw [Nat.squarefree_iff_factorization_le_one
    ((Nat.div_ne_zero_iff_of_dvd hdvd).2 ⟨hm, pow_ne_zero _ hb0⟩),
    Nat.factorization_div hdvd, Nat.factorization_pow, hfb]
  intro p
  have := h p
  simp [f]
  omega

lemma ind_sum {m N : ℕ} (hm : m ≠ 0) (hmN : m ≤ N) :
    ∑ d ∈ (Icc 1 N).filter (fun d => d ^ 3 ∣ m),
        (if Squarefree (m / d ^ 3) then (1 : ℝ) else 0) =
      if ∀ p, m.factorization p % 3 ≤ 1 then 1 else 0 := by
  rw [sum_boole]
  split_ifs with hc
  · obtain ⟨a, b, ha, hb0, hab⟩ := exists_dec hm hc
    rw [Nat.cast_eq_one, card_eq_one]
    refine ⟨b, Finset.ext fun d => ?_⟩
    simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨⟨h1, _⟩, h3⟩, h4⟩
      have hd : d ≠ 0 := by omega
      exact Nat.eq_of_factorization_eq hd hb0 fun p => by
        rw [← (key h4 hd p).2, ← (key ha hb0 p).2, Nat.div_mul_cancel h3, hab]
    · rintro rfl
      have hbk : d ^ 3 ∣ m := hab ▸ dvd_mul_left _ _
      refine ⟨⟨⟨Nat.pos_of_ne_zero hb0, (Nat.le_self_pow three_ne_zero d).trans
        ((Nat.le_of_dvd (by omega) hbk).trans hmN)⟩, hbk⟩, ?_⟩
      rwa [hab, Nat.mul_div_cancel _ (by positivity)]
  · rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    intro d hd hsq
    simp only [mem_filter, mem_Icc] at hd
    exact hc fun p => Nat.div_mul_cancel hd.2 ▸ (key hsq (by omega) p).1

lemma mu_sum {m N : ℕ} (hm : m ≠ 0) (hmN : m ≤ N) :
    ∑ d ∈ (Icc 1 N).filter (fun d => d ^ 2 ∣ m), (μ d : ℝ) = if Squarefree m then 1 else 0 := by
  obtain ⟨a, c, ha0, hc0, hca, ha⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero hm)
  have hdiv : ∀ d, d ^ 2 ∣ m ↔ d ∣ c := by
    intro d
    rw [← hca]
    refine ⟨fun h => ?_, fun h => (pow_dvd_pow_of_dvd h 2).mul_right _⟩
    obtain ⟨g, x, y, hg, hco, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right d hc0)
    rw [mul_pow, mul_pow, mul_right_comm, Nat.mul_dvd_mul_iff_right (pow_pos hg 2)] at h
    have := ha x (sq x ▸ (hco.pow 2 2).dvd_of_dvd_mul_left h)
    simp [Nat.isUnit_iff.1 this]
  have hset : (Icc 1 N).filter (fun d => d ^ 2 ∣ m) = c.divisors := by
    ext d
    rw [mem_filter, mem_Icc, hdiv, Nat.mem_divisors]
    refine ⟨fun h => ⟨h.2, hc0.ne'⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hc0,
      (Nat.le_of_dvd hc0 h.1).trans (le_trans ?_ hmN)⟩, h.1⟩⟩
    rw [← hca]; exact (Nat.le_self_pow two_ne_zero c).trans (Nat.le_mul_of_pos_right _ ha0)
  have : Squarefree m ↔ c = 1 :=
    ⟨fun hs => Nat.isUnit_iff.1 (hs c ⟨a, by rw [← hca]; ring⟩), fun h => by simpa [← hca, h]⟩
  rw [hset, ← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  simp [this]

lemma swap (k : ℕ) (w v : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Icc 1 N, ∑ d ∈ (Icc 1 N).filter (fun d => d ^ k ∣ m), w d * v (m / d ^ k) =
      ∑ d ∈ Icc 1 N, w d * ∑ j ∈ Icc 1 (N / d ^ k), v j := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hq : 0 < d ^ k := pow_pos (mem_Icc.1 hd).1 k
  rw [← sum_filter, mul_sum]
  refine sum_nbij' (· / d ^ k) (· * d ^ k) (fun m hm => ?_) (fun j hj => ?_)
    (fun m hm => Nat.div_mul_cancel (mem_filter.1 hm).2) (fun j _ => Nat.mul_div_cancel j hq)
    fun _ _ => rfl
  · rw [mem_filter, mem_Icc] at hm
    exact mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd hm.1.1 hm.2) hq, Nat.div_le_div_right hm.1.2⟩
  · rw [mem_Icc] at hj
    exact mem_filter.2 ⟨mem_Icc.2 ⟨Nat.mul_pos hj.1 hq, (Nat.le_div_iff_mul_le hq).1 hj.2⟩,
      dvd_mul_left _ _⟩

lemma lim_div {A : ℕ → ℝ} {α : ℝ} (hlim : Tendsto (fun x : ℕ => A x / x) atTop (𝓝 α))
    {q : ℕ} (hq : 0 < q) : Tendsto (fun N : ℕ => A (N / q) / N) atTop (𝓝 (α / q)) := by
  have h2 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (q : ℝ)⁻¹) (by positivity)).comp
    tendsto_natCast_atTop_atTop
  simp only [Function.comp_def, inv_mul_eq_div, Nat.floor_div_eq_div] at h2
  rw [div_eq_mul_inv]
  refine ((hlim.comp (Nat.tendsto_div_const_atTop hq.ne')).mul h2).congr' ?_
  filter_upwards [eventually_ge_atTop q] with N hN
  exact div_mul_div_cancel₀ (Nat.cast_ne_zero.2 (Nat.div_pos hN hq).ne')

lemma tann {A : ℕ → ℝ} {α : ℝ} (hAC : ∀ x, |A x| ≤ x)
    (hlim : Tendsto (fun x : ℕ => A x / x) atTop (𝓝 α)) {w : ℕ → ℝ} (hw : ∀ d, |w d| ≤ 1)
    {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun N : ℕ => (∑ d ∈ Icc 1 N, w d * A (N / d ^ k)) / N) atTop
      (𝓝 (∑' d : ℕ, α * (w d / (d : ℝ) ^ k))) := by
  have hk0 : k ≠ 0 := by omega
  have hA0 : A 0 = 0 := by simpa using hAC 0
  have heq : ∀ N : ℕ,
      ∑' d, w d * A (N / d ^ k) / N = (∑ d ∈ Icc 1 N, w d * A (N / d ^ k)) / N := by
    intro N
    rw [sum_div]
    refine tsum_eq_sum fun d hd => ?_
    have : N / d ^ k = 0 := by
      rw [Nat.div_eq_zero_iff]
      rw [mem_Icc] at hd
      rcases eq_or_ne d 0 with rfl | h
      · exact .inl (zero_pow hk0)
      · have := Nat.le_self_pow hk0 d; exact .inr (by omega)
    simp [this, hA0]
  refine (tendsto_tsum_of_dominated_convergence (bound := fun d : ℕ => 1 / (d : ℝ) ^ k)
    (Real.summable_one_div_nat_pow.2 (by omega)) (fun d => ?_) ?_).congr heq
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [zero_pow hk0, hA0]
    · simpa only [Nat.cast_pow, mul_div_assoc, mul_div_left_comm α] using
        (lim_div hlim (q := d ^ k) (by positivity)).const_mul (w d)
  · filter_upwards [eventually_ge_atTop 1] with N hN d
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hNpos, div_le_iff₀ hNpos]
    refine (mul_le_mul (hw d) (hAC _) (abs_nonneg _) zero_le_one).trans ?_
    rw [one_mul, one_div_mul_eq_div]
    exact_mod_cast Nat.cast_div_le (α := ℝ) (m := N) (n := d ^ k)

noncomputable def Q (n : ℕ) : ℝ := ∑ j ∈ Icc 1 n, if Squarefree j then 1 else 0

lemma Q_bound (x : ℕ) : |Q x| ≤ x := by
  rw [Q, sum_boole, Nat.abs_cast]
  exact_mod_cast (card_filter_le _ _).trans (Nat.card_Icc 1 x).le

lemma tendsto_self_div : Tendsto (fun N : ℕ => (N : ℝ) / N) atTop (𝓝 1) := by
  simpa using tendsto_natCast_div_add_atTop (0 : ℝ)

lemma lim1 : Tendsto (fun N : ℕ => Q N / N) atTop (𝓝 (6 / Real.pi ^ 2)) := by
  have c2_eq : (∑' d : ℕ, 1 * ((μ d : ℝ) / d ^ 2)) = 6 / Real.pi ^ 2 := by
    have h := LSeries_zeta_mul_Lseries_moebius (s := 2) (by norm_num)
    rw [LSeries_zeta_eq_riemannZeta (by norm_num), riemannZeta_two,
      show LSeries (fun n : ℕ ↦ (μ n : ℂ)) 2 = (∑' d : ℕ, 1 * ((μ d : ℝ) / d ^ 2) : ℝ) by
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun n => ?_
        rcases eq_or_ne n 0 with rfl | hn <;> simp [LSeries.term_of_ne_zero, *]] at h
    generalize (∑' d : ℕ, 1 * ((μ d : ℝ) / d ^ 2) : ℝ) = S at h ⊢
    norm_cast at h
    rw [eq_div_iff (by positivity)]; linear_combination 6 * h
  rw [← c2_eq]
  refine (tann (A := fun x => x) (fun x => (Nat.abs_cast x).le) tendsto_self_div
    (w := fun d => (μ d : ℝ)) (fun d => mod_cast abs_moebius_le_one) le_rfl).congr fun N => ?_
  congr 1
  have h := swap 2 (fun d => (μ d : ℝ)) 1 N
  simp at h
  rw [← h, Q]
  refine sum_congr rfl fun m hm => ?_
  rw [mem_Icc] at hm
  exact mu_sum (by omega) hm.2

noncomputable def cT (N : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 N, if ∀ p, m.factorization p % 3 ≤ 1 then 1 else 0

lemma zeta3_eq : OMA.S_oeis_a059269.zeta3 = ∑' d : ℕ, 1 / (d : ℝ) ^ 3 := by
  rw [(Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3)).tsum_eq_zero_add]
  simp [OMA.S_oeis_a059269.zeta3]

lemma lim3 : Tendsto (fun N : ℕ => cT N / N) atTop
    (𝓝 (6 / Real.pi ^ 2 * OMA.S_oeis_a059269.zeta3)) := by
  rw [zeta3_eq, ← tsum_mul_left]
  refine (tann Q_bound lim1 (w := 1) (fun d => by simp) (k := 3) (by norm_num)).congr fun N => ?_
  congr 1
  simp only [Q, cT]
  rw [← swap 3 1 _ N]
  refine sum_congr rfl fun m hm => ?_
  rw [mem_Icc] at hm
  simpa using ind_sum (m := m) (by omega) hm.2

lemma tau_iff {m : ℕ} (hm : m ≠ 0) :
    3 ∣ (Nat.divisors m).card ↔ ¬ ∀ p, m.factorization p % 3 ≤ 1 := by
  rw [Nat.card_divisors hm, Prime.dvd_finsetProd_iff Nat.prime_three.prime, not_forall]
  constructor
  · rintro ⟨p, _, hp⟩; exact ⟨p, by omega⟩
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_, by omega⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega

lemma count_eq (N : ℕ) :
    (Nat.count (fun m => 3 ∣ (Nat.divisors m).card) (N + 1) : ℝ) = N + 1 - cT N := by
  induction N with
  | zero => simp [Nat.count_succ, cT]
  | succ n ih =>
    rw [Nat.count_succ, Nat.cast_add, ih, cT, cT, sum_Icc_succ_top (by omega)]
    simp only [tau_iff n.succ_ne_zero]; split_ifs <;> push_cast <;> ring

lemma dens : Tendsto (fun N : ℕ =>
    (Nat.count (fun m => 3 ∣ (Nat.divisors m).card) (N + 1) : ℝ) / N) atTop
    (𝓝 OMA.S_oeis_a059269.k⁻¹) := by
  rw [show OMA.S_oeis_a059269.k⁻¹ = 1 + 0 - 6 / Real.pi ^ 2 * OMA.S_oeis_a059269.zeta3 by
    rw [OMA.S_oeis_a059269.k, one_div, inv_inv]; ring]
  refine ((tendsto_self_div.add tendsto_one_div_atTop_nhds_zero_nat).sub lim3).congr fun N => ?_
  rw [count_eq]; ring

lemma k_pos : 0 < OMA.S_oeis_a059269.k := by
  have hz : OMA.S_oeis_a059269.zeta3 < Real.pi ^ 2 / 6 := by
    rw [zeta3_eq, ← hasSum_zeta_two.tsum_eq]
    refine Summable.tsum_lt_tsum_of_nonneg (i := 2) (fun b => by positivity) (fun b => ?_)
      (by norm_num) (Real.summable_one_div_nat_pow.2 (by norm_num))
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (Nat.one_le_cast.2 hb) (by norm_num))
  refine one_div_pos.2 (sub_pos.2 ((div_lt_one (by positivity)).2 ?_))
  linarith

lemma P_inf : (Set.ofPred (fun m => 3 ∣ (Nat.divisors m).card)).Infinite := by
  refine (Nat.infinite_setOfPred_prime.image (Nat.pow_left_injective two_ne_zero).injOn).mono ?_
  rintro _ ⟨p, hp, rfl⟩
  show 3 ∣ _
  simp [Nat.divisors_prime_pow hp]

theorem final : IsEquivalent atTop (fun n : ℕ => (OMA.S_oeis_a059269.a n : ℝ))
    (fun n : ℕ => OMA.S_oeis_a059269.k * n) := by
  refine isEquivalent_of_tendsto_one ((tendsto_add_atTop_iff_nat 1).1 ?_)
  have h := ((dens.comp (Nat.nth_strictMono P_inf).tendsto_atTop).inv₀
    (inv_ne_zero k_pos.ne')).div_const OMA.S_oeis_a059269.k
  rw [inv_inv, div_self k_pos.ne'] at h
  refine h.congr fun n => ?_
  simp only [Function.comp, Pi.div_apply, Nat.count_nth_succ_of_infinite P_inf, inv_div,
    OMA.S_oeis_a059269.a, Nat.add_sub_cancel]
  rw [div_div, mul_comm]

end OMA.P_oeis_a059269

theorem OMA.solution : type_of% @OMA.S_oeis_a059269.main := OMA.P_oeis_a059269.final
