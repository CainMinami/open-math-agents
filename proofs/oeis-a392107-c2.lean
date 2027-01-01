import OMAStatements.S_oeis_a392107_c2
import Mathlib

open Complex Filter Topology

namespace A392107c2

noncomputable def P (j : ℕ) : ℕ := Nat.nth Nat.Prime j

lemma P_prime (j : ℕ) : (P j).Prime := Nat.prime_nth_prime j
lemma P_strictMono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
lemma P_zero : P 0 = 2 := Nat.nth_prime_zero_eq_two
lemma P_one : P 1 = 3 := Nat.nth_prime_one_eq_three
lemma P_two_le (j : ℕ) : 2 ≤ P j := (P_prime j).two_le

lemma P_mod_ne (j : ℕ) (hj : j ≠ 1) : P j % 3 = 1 ∨ P j % 3 = 2 := by
  rcases Nat.lt_or_gt_of_ne hj with h | h
  · have : j = 0 := by omega
    subst this; rw [P_zero]; omega
  · have h3 : 3 < P j := P_one ▸ P_strictMono h
    have : P j % 3 ≠ 0 := by
      intro h0
      have := (P_prime j).eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)
      omega
    omega

/-- The equivalence between ℕ and the primes. -/
noncomputable def eP : ℕ ≃ Nat.Primes :=
  Equiv.ofBijective (fun j => ⟨P j, P_prime j⟩)
    ⟨fun _ _ h => P_strictMono.injective (congrArg Subtype.val h), fun p =>
      ⟨Nat.count Nat.Prime p, Subtype.ext (Nat.nth_count p.2)⟩⟩

lemma eP_apply (j : ℕ) : ((eP j : Nat.Primes) : ℕ) = P j := rfl

lemma summable_P {r : ℝ} (hr : r < -1) : Summable (fun j => ((P j : ℕ) : ℝ) ^ r) :=
  (eP.summable_iff (f := fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ r)).mpr
    (Nat.Primes.summable_rpow.mpr hr)

lemma not_summable_P : ¬ Summable (fun j => ((P j : ℕ) : ℝ) ^ (-1 : ℝ)) := by
  intro h
  have := (eP.summable_iff (f := fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-1 : ℝ))).mp h
  exact absurd (Nat.Primes.summable_rpow.mp this) (by norm_num)

lemma key_div (a : ℝ) (ha : 0 < a) (B : ℝ) :
    ¬ ∀ᶠ σ in 𝓝[>] a, ∀ N, ∑ j ∈ Finset.range N, ((P j : ℕ) : ℝ) ^ (-(σ / a)) ≤ B := by
  intro h
  apply not_summable_P
  refine summable_of_sum_range_le (fun j => by positivity) (c := B) fun N => ?_
  have hc : ContinuousAt (fun σ : ℝ => ∑ j ∈ Finset.range N, ((P j : ℕ) : ℝ) ^ (-(σ / a))) a := by
    apply continuous_finsetSum _ (fun j _ => ?_) |>.continuousAt
    exact Real.continuous_const_rpow (by have := P_two_le j; positivity) |>.comp (by fun_prop)
  have ht := (hc.tendsto).mono_left (nhdsWithin_le_nhds (s := Set.Ioi a))
  have : (-(a / a)) = (-1 : ℝ) := by rw [div_self ha.ne']
  rw [this] at ht
  exact le_of_tendsto ht (h.mono fun σ hσ => hσ N)

/-- Regrouping a series into an initial segment and blocks of length d. -/
lemma regroup {α : Type*} [NormedAddCommGroup α] {f : ℕ → α} {a : α} (hf : HasSum f a)
    (t d : ℕ) (hd : 0 < d) :
    HasSum (fun k => ∑ i ∈ Finset.range d, f (t + k * d + i))
      (a - ∑ j ∈ Finset.range t, f j) := by
  have : NeZero d := ⟨hd.ne'⟩
  have h1 := (hasSum_nat_add_iff' t).mpr hf
  have h2 := (Nat.divModEquiv d).symm.hasSum_iff.mpr h1
  have h3 := h2.prod_fiberwise fun k => hasSum_fintype _
  convert h3 using 2 with k
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, Nat.divModEquiv_symm_apply]
  congr 1; ring

/-- A bound for differences of complex powers. -/
lemma cpow_diff {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) {σ0 : ℝ} (hσ0 : 0 < σ0) {s : ℂ}
    (hs : σ0 ≤ s.re) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤
      ‖s‖ / σ0 * ((x : ℝ) ^ (-σ0) - (y : ℝ) ^ (-σ0)) := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (hx.trans hxy)
  set a := Real.log x
  set b := Real.log y
  have hab : a ≤ b := Real.log_le_log hx0 (by exact_mod_cast hxy)
  have ha0 : 0 ≤ a := Real.log_nonneg (by exact_mod_cast hx)
  let f : ℝ → ℂ := fun u => exp (-s * a) - exp (-s * (u : ℂ))
  let B : ℝ → ℝ := fun u => ‖s‖ / σ0 * (Real.exp (-σ0 * a) - Real.exp (-σ0 * u))
  have hf : ∀ u : ℝ, HasDerivAt f (s * exp (-s * (u : ℂ))) u := by
    intro u
    have := (((hasDerivAt_id (u : ℂ)).const_mul (-s)).cexp).comp_ofReal
    exact (this.const_sub (exp (-s * a))).congr_deriv (by simp; ring)
  have hB : ∀ u, HasDerivAt B (‖s‖ * Real.exp (-σ0 * u)) u := by
    intro u
    have := (((hasDerivAt_id u).const_mul (-σ0)).exp.const_sub (Real.exp (-σ0 * a))).const_mul
      (‖s‖ / σ0)
    exact this.congr_deriv (by simp only [id, mul_one]; field_simp)
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := a) (b := b) (f := f)
    (fun u _ => (hf u).continuousAt.continuousWithinAt) (fun u _ => (hf u).hasDerivWithinAt)
    (B := B) (by simp [f, B]) hB (fun u hu => by
      rw [norm_mul, Complex.norm_exp]
      gcongr
      have : (-s * (u : ℂ)).re = -s.re * u := by simp
      rw [this]
      have hu0 : 0 ≤ u := ha0.trans hu.1
      nlinarith) (Set.right_mem_Icc.mpr hab)
  have ex : ∀ z : ℕ, 0 < z → (z : ℂ) ^ (-s) = exp (-s * (Real.log z : ℝ)) := by
    intro z hz
    rw [cpow_def_of_ne_zero (by exact_mod_cast hz.ne'), ← ofReal_natCast, ← ofReal_log (by positivity),
      mul_comm]
  have er : ∀ z : ℕ, 0 < z → (z : ℝ) ^ (-σ0) = Real.exp (-σ0 * Real.log z) := by
    intro z hz
    rw [Real.rpow_def_of_pos (by exact_mod_cast hz), mul_comm]
  rw [ex x (by omega), ex y (by omega), er x (by omega), er y (by omega)]
  exact key

/-- The values of the nontrivial character modulo 3, as real numbers. -/
noncomputable def crn (n : ℕ) : ℝ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

lemma chi_exists : ∃ χ : DirichletCharacter ℂ 3, χ ≠ 1 ∧ ∀ n : ℕ, χ (n : ZMod 3) = (crn n : ℂ) := by
  obtain ⟨χ, hχ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity (R := ℂ)
    (n := 3) (a := 2) (by decide)
  have h2 : χ 2 = -1 := by
    have h4 : χ 2 * χ 2 = 1 := by
      rw [← map_mul]
      have : (2 : ZMod 3) * 2 = 1 := by decide
      rw [this, map_one]
    have : (χ 2 - 1) * (χ 2 + 1) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hχ
    · exact eq_neg_of_add_eq_zero_left h
  refine ⟨χ, fun h => hχ (by rw [h]; exact MulChar.one_apply (by decide)), fun n => ?_⟩
  rw [← ZMod.natCast_mod n 3]
  have : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  unfold crn
  interval_cases h : n % 3
  · simpa using MulChar.map_nonunit χ not_isUnit_zero
  · simp
  · simpa using h2

noncomputable def cr (j : ℕ) : ℝ := crn (P j)

lemma cr_abs (j : ℕ) : |cr j| ≤ 1 := by
  unfold cr crn; split_ifs <;> norm_num

lemma norm_cr (j : ℕ) : ‖(cr j : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]; exact cr_abs j

lemma cr_sq (j : ℕ) (hj : j ≠ 1) : cr j ^ 2 = 1 := by
  unfold cr crn; rcases P_mod_ne j hj with h | h <;> simp [h]

lemma cr_sq_le (j : ℕ) : cr j ^ 2 ≤ 1 := by
  have := cr_abs j
  nlinarith [abs_nonneg (cr j), sq_abs (cr j)]

lemma natcpow_real (n : ℕ) (σ : ℝ) : (n : ℂ) ^ (-(σ : ℂ)) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rw [ofReal_cpow (Nat.cast_nonneg n)]; simp

lemma diff_npow (n : ℕ) (hn : n ≠ 0) : Differentiable ℂ (fun s : ℂ => (n : ℂ) ^ (-s)) :=
  fun _ => (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast hn))

lemma P_ne (j : ℕ) : P j ≠ 0 := (P_prime j).ne_zero

lemma P_real_ge (j : ℕ) : (2 : ℝ) ≤ (P j : ℝ) := by exact_mod_cast P_two_le j

lemma P_rpow_le (j : ℕ) {a b : ℝ} (h : a ≤ b) : (P j : ℝ) ^ a ≤ (P j : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [P_real_ge j]) h

lemma P_rpow_le_one (j : ℕ) {a : ℝ} (h : a ≤ 0) : (P j : ℝ) ^ a ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [P_real_ge j]) h

/-- the terms `χ(p_j) p_j^{-s}` -/
noncomputable def z (j : ℕ) (s : ℂ) : ℂ := (cr j : ℂ) * (P j : ℂ) ^ (-s)

lemma norm_z (j : ℕ) (s : ℂ) : ‖z j s‖ ≤ (P j : ℝ) ^ (-s.re) := by
  unfold z
  rw [norm_mul, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (P_ne j)), neg_re]
  have := norm_cr j
  have : 0 ≤ (P j : ℝ) ^ (-s.re) := by positivity
  nlinarith [norm_nonneg ((cr j : ℂ))]

lemma z_diff (j : ℕ) : Differentiable ℂ (z j) := by
  unfold z
  exact (differentiable_const _).mul (diff_npow _ (P_ne j))

lemma z_real (j : ℕ) (σ : ℝ) : z j σ = ((cr j * (P j : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  unfold z; rw [natcpow_real]; push_cast; rfl

lemma norm_z_small (j : ℕ) {σ0 : ℝ} (hσ0 : 1 / 2 < σ0) {s : ℂ} (hs : σ0 ≤ s.re) :
    ‖z j s‖ ≤ (P j : ℝ) ^ (-σ0) ∧ ‖z j s‖ ^ 2 ≤ (P j : ℝ) ^ (-(2 * σ0)) ∧ ‖z j s‖ ≤ 3 / 4 := by
  have h1 : ‖z j s‖ ≤ (P j : ℝ) ^ (-σ0) := (norm_z j s).trans (P_rpow_le j (by linarith))
  have hsq : ((P j : ℝ) ^ (-σ0)) ^ 2 = (P j : ℝ) ^ (-(2 * σ0)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
  have h2 : ‖z j s‖ ^ 2 ≤ (P j : ℝ) ^ (-(2 * σ0)) := by
    rw [← hsq]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine ⟨h1, h2, ?_⟩
  have h3 : (P j : ℝ) ^ (-(2 * σ0)) ≤ (P j : ℝ) ^ (-1 : ℝ) := P_rpow_le j (by linarith)
  have h4 : (P j : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg_one]; rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (P_real_ge j)
  nlinarith [norm_nonneg (z j s)]

/-- the remainder terms of the logarithm -/
noncomputable def eterm (j : ℕ) (s : ℂ) : ℂ := -log (1 - z j s) - z j s

lemma norm_eterm (j : ℕ) {σ0 : ℝ} (hσ0 : 1 / 2 < σ0) {s : ℂ} (hs : σ0 ≤ s.re) :
    ‖eterm j s‖ ≤ 2 * (P j : ℝ) ^ (-(2 * σ0)) := by
  obtain ⟨-, h2, h3⟩ := norm_z_small j hσ0 hs
  have hz : ‖-z j s‖ < 1 := by rw [norm_neg]; linarith
  have key := Complex.norm_log_one_add_sub_self_le hz
  have : eterm j s = -(log (1 + -z j s) - -z j s) := by unfold eterm; rw [← sub_eq_add_neg]; ring
  rw [this, norm_neg]
  refine key.trans ?_
  rw [norm_neg]
  have hinv : (1 - ‖z j s‖)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have : ‖z j s‖ ^ 2 * (1 - ‖z j s‖)⁻¹ ≤ ‖z j s‖ ^ 2 * 4 :=
    mul_le_mul_of_nonneg_left hinv (by positivity)
  linarith

lemma eterm_diffAt (j : ℕ) {s : ℂ} (hs : ‖z j s‖ < 1) : DifferentiableAt ℂ (eterm j) s := by
  unfold eterm
  have hd := z_diff j s
  have hmem : 1 - z j s ∈ slitPlane := by
    rw [sub_eq_add_neg]; exact mem_slitPlane_of_norm_lt_one (by rwa [norm_neg])
  exact (((differentiableAt_const _).sub hd).clog hmem).neg.sub hd

lemma summable_bound_E {σ0 : ℝ} (hσ0 : 1 / 2 < σ0) :
    Summable (fun j => 2 * (P j : ℝ) ^ (-(2 * σ0))) :=
  (summable_P (by linarith)).mul_left 2

lemma summable_eterm {σ0 : ℝ} (hσ0 : 1 / 2 < σ0) {s : ℂ} (hs : σ0 ≤ s.re) :
    Summable (fun j => eterm j s) :=
  (summable_bound_E hσ0).of_norm_bounded fun j => norm_eterm j hσ0 hs

noncomputable def E (s : ℂ) : ℂ := ∑' j, eterm j s

lemma E_diff : DifferentiableOn ℂ E {s | 1 / 2 < s.re} := by
  intro s0 hs0
  simp only [Set.mem_ofPred_eq] at hs0
  set σ0 := (s0.re + 1 / 2) / 2
  have hσ0 : 1 / 2 < σ0 := by simp only [σ0]; linarith
  have hV : IsOpen {s : ℂ | σ0 < s.re} := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ E {s : ℂ | σ0 < s.re} := by
    apply differentiableOn_tsum_of_summable_norm (summable_bound_E hσ0) _ hV
    · intro j w hw; exact norm_eterm j hσ0 (le_of_lt hw)
    · intro j w hw
      apply (eterm_diffAt j _).differentiableWithinAt
      have := (norm_z_small j hσ0 (le_of_lt hw)).2.2
      linarith
  exact (hd.differentiableAt (hV.mem_nhds (by simp only [Set.mem_ofPred_eq, σ0]; linarith))).differentiableWithinAt

lemma norm_E_le {σ0 : ℝ} (hσ0 : 1 / 2 < σ0) {s : ℂ} (hs : σ0 ≤ s.re) :
    ‖E s‖ ≤ ∑' j, 2 * (P j : ℝ) ^ (-(2 * σ0)) := by
  have hs' : Summable (fun j => ‖eterm j s‖) :=
    (summable_bound_E hσ0).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => norm_eterm j hσ0 hs
  exact (norm_tsum_le_tsum_norm hs').trans
    (hs'.tsum_le_tsum (fun j => norm_eterm j hσ0 hs) (summable_bound_E hσ0))

/-- the first prime of block k -/
noncomputable def q (t d k : ℕ) : ℕ := P (t + k * d)

lemma P_block (t d k i : ℕ) (hi : i < d) :
    q t d k ≤ P (t + k * d + i) ∧ P (t + k * d + i) ≤ q t d (k + 1) := by
  unfold q
  constructor
  · exact P_strictMono.monotone (by omega)
  · exact P_strictMono.monotone (by rw [add_mul, one_mul]; omega)

/-- the block terms -/
noncomputable def Bk (t d k : ℕ) (s : ℂ) : ℂ :=
  ∑ i ∈ Finset.range d, (cr (t + i) : ℂ) * ((P (t + k * d + i) : ℂ) ^ (-s) - (q t d k : ℂ) ^ (-s))

/-- telescoping weights -/
noncomputable def tel (t d k : ℕ) (σ0 : ℝ) : ℝ :=
  (q t d k : ℝ) ^ (-σ0) - (q t d (k + 1) : ℝ) ^ (-σ0)

lemma q_pos (t d k : ℕ) : 0 < q t d k := Nat.pos_of_ne_zero (P_ne _)

lemma tel_nonneg (t d k : ℕ) {σ0 : ℝ} (h : 0 < σ0) : 0 ≤ tel t d k σ0 := by
  unfold tel
  have h1 : (q t d k : ℝ) ≤ q t d (k + 1) := by
    unfold q; exact_mod_cast P_strictMono.monotone (by rw [add_mul, one_mul]; omega)
  have := Real.rpow_le_rpow_of_nonpos (by exact_mod_cast q_pos t d k) h1 (by linarith : -σ0 ≤ 0)
  linarith

lemma tel_sum (t d : ℕ) {σ0 : ℝ} (h : 0 < σ0) (N : ℕ) :
    ∑ k ∈ Finset.range N, tel t d k σ0 ≤ 1 := by
  unfold tel
  rw [Finset.sum_range_sub' (fun k => (q t d k : ℝ) ^ (-σ0))]
  have : (q t d 0 : ℝ) ^ (-σ0) ≤ 1 := P_rpow_le_one _ (by linarith)
  have : 0 ≤ (q t d N : ℝ) ^ (-σ0) := by positivity
  linarith

lemma tel_summable (t d : ℕ) {σ0 : ℝ} (h : 0 < σ0) : Summable (fun k => tel t d k σ0) :=
  summable_of_sum_range_le (fun k => tel_nonneg t d k h) (tel_sum t d h)

lemma tel_tsum (t d : ℕ) {σ0 : ℝ} (h : 0 < σ0) : ∑' k, tel t d k σ0 ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun k => tel_nonneg t d k h) (tel_sum t d h)

lemma norm_Bk (t d k : ℕ) {σ0 : ℝ} (hσ0 : 0 < σ0) {s : ℂ} (hs : σ0 ≤ s.re) :
    ‖Bk t d k s‖ ≤ d * (‖s‖ / σ0 * tel t d k σ0) := by
  unfold Bk
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i ∈ Finset.range d, ‖(cr (t + i) : ℂ) * ((P (t + k * d + i) : ℂ) ^ (-s) -
      (q t d k : ℂ) ^ (-s))‖ ≤ ‖s‖ / σ0 * tel t d k σ0 := by
    intro i hi
    obtain ⟨h1, h2⟩ := P_block t d k i (Finset.mem_range.mp hi)
    rw [norm_mul, norm_sub_rev]
    have hc := norm_cr (t + i)
    have hd := cpow_diff (q_pos t d k) h1 hσ0 hs
    have h3 : ((q t d (k + 1) : ℕ) : ℝ) ^ (-σ0) ≤ ((P (t + k * d + i) : ℕ) : ℝ) ^ (-σ0) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast Nat.pos_of_ne_zero (P_ne _))
        (by exact_mod_cast h2) (by linarith)
    have h4 : ‖s‖ / σ0 * ((q t d k : ℝ) ^ (-σ0) - (P (t + k * d + i) : ℝ) ^ (-σ0)) ≤
        ‖s‖ / σ0 * tel t d k σ0 := by
      unfold tel; gcongr
    have h5 : 0 ≤ ‖(q t d k : ℂ) ^ (-s) - (P (t + k * d + i) : ℂ) ^ (-s)‖ := norm_nonneg _
    nlinarith [norm_nonneg ((cr (t + i) : ℂ))]
  refine (Finset.sum_le_sum this).trans ?_
  simp

lemma Bk_diff (t d k : ℕ) : Differentiable ℂ (Bk t d k) := by
  unfold Bk
  apply Differentiable.fun_sum
  intro i _
  exact (differentiable_const _).mul ((diff_npow _ (P_ne _)).sub (diff_npow _ (P_ne _)))

lemma summable_Bk (t d : ℕ) {σ0 : ℝ} (hσ0 : 0 < σ0) {s : ℂ} (hs : σ0 ≤ s.re) :
    Summable (fun k => ‖Bk t d k s‖) :=
  (((tel_summable t d hσ0).mul_left (‖s‖ / σ0)).mul_left (d : ℝ)).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun k => norm_Bk t d k hσ0 hs

lemma norm_tsum_Bk (t d : ℕ) {σ0 : ℝ} (hσ0 : 0 < σ0) {s : ℂ} (hs : σ0 ≤ s.re) :
    ‖∑' k, Bk t d k s‖ ≤ d * (‖s‖ / σ0) := by
  refine (norm_tsum_le_tsum_norm (summable_Bk t d hσ0 hs)).trans ?_
  refine ((summable_Bk t d hσ0 hs).tsum_le_tsum (fun k => norm_Bk t d k hσ0 hs)
    (((tel_summable t d hσ0).mul_left (‖s‖ / σ0)).mul_left (d : ℝ))).trans ?_
  rw [tsum_mul_left, tsum_mul_left]
  have := tel_tsum t d hσ0
  have : 0 ≤ ‖s‖ / σ0 := by positivity
  have : (0 : ℝ) ≤ d := by positivity
  have : ‖s‖ / σ0 * ∑' k, tel t d k σ0 ≤ ‖s‖ / σ0 := by nlinarith
  nlinarith

lemma sumB_diff (t d : ℕ) : DifferentiableOn ℂ (fun s => ∑' k, Bk t d k s) {s | 0 < s.re} := by
  intro s0 hs0
  simp only [Set.mem_ofPred_eq] at hs0
  set σ0 := s0.re / 2
  have hσ0 : 0 < σ0 := by simp only [σ0]; linarith
  set R := ‖s0‖ + 1
  have hV : IsOpen {s : ℂ | σ0 < s.re ∧ ‖s‖ < R} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hd : DifferentiableOn ℂ (fun s => ∑' k, Bk t d k s) {s : ℂ | σ0 < s.re ∧ ‖s‖ < R} := by
    apply differentiableOn_tsum_of_summable_norm
      (((tel_summable t d hσ0).mul_left (R / σ0)).mul_left (d : ℝ)) _ hV
    · intro k w hw
      refine (norm_Bk t d k hσ0 (le_of_lt hw.1)).trans ?_
      have := tel_nonneg t d k hσ0
      have : ‖w‖ / σ0 ≤ R / σ0 := div_le_div_of_nonneg_right (le_of_lt hw.2) hσ0.le
      gcongr
    · intro k; exact (Bk_diff t d k).differentiableOn
  refine (hd.differentiableAt (hV.mem_nhds ?_)).differentiableWithinAt
  simp only [Set.mem_ofPred_eq, σ0, R]
  constructor <;> linarith

/-- the analytic part of the prime sum -/
noncomputable def P1 (t d : ℕ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range t, z j s + ∑' k, Bk t d k s

lemma P1_diff (t d : ℕ) : DifferentiableOn ℂ (P1 t d) {s | 0 < s.re} := by
  unfold P1
  refine DifferentiableOn.add ?_ (sumB_diff t d)
  exact (Differentiable.fun_sum fun j _ => z_diff j).differentiableOn

lemma norm_P1 (t d : ℕ) {σ0 : ℝ} (hσ0 : 0 < σ0) {s : ℂ} (hs : σ0 ≤ s.re) :
    ‖P1 t d s‖ ≤ t + d * (‖s‖ / σ0) := by
  unfold P1
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_tsum_Bk t d hσ0 hs))
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j ∈ Finset.range t, ‖z j s‖ ≤ 1 := fun j _ =>
    (norm_z j s).trans (P_rpow_le_one j (by linarith))
  refine (Finset.sum_le_sum this).trans ?_
  simp

lemma cr_per {t d : ℕ} (hper : ∀ j, t ≤ j → P (j + d) % 3 = P j % 3) (k i : ℕ) :
    cr (t + k * d + i) = cr (t + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : t + (k + 1) * d + i = (t + k * d + i) + d := by ring
    rw [this, ← ih]
    unfold cr crn
    rw [hper _ (by omega)]

/-- the block sum of the leading terms -/
noncomputable def Ssum (t d : ℕ) (s : ℂ) : ℂ := ∑' k, (q t d k : ℂ) ^ (-s)

lemma summable_q (t d : ℕ) (hd : 0 < d) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun k => (q t d k : ℝ) ^ (-σ)) := by
  have hi : Function.Injective (fun k : ℕ => t + k * d) := by
    intro a b h; simp only at h
    exact Nat.eq_of_mul_eq_mul_right hd (by omega)
  exact (summable_P (r := -σ) (by linarith)).comp_injective hi

lemma summable_qc (t d : ℕ) (hd : 0 < d) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun k => (q t d k : ℂ) ^ (-s)) := by
  refine (summable_q t d hd hs).of_norm_bounded fun k => ?_
  rw [norm_natCast_cpow_of_pos (q_pos t d k), neg_re]

lemma decomp {t d : ℕ} (hd : 0 < d) (hper : ∀ j, t ≤ j → P (j + d) % 3 = P j % 3) {s : ℂ}
    (hs : 1 < s.re) :
    ∑' j, -log (1 - z j s) =
      P1 t d s + E s + ((∑ i ∈ Finset.range d, cr (t + i) : ℝ) : ℂ) * Ssum t d s := by
  have hz : Summable (fun j => z j s) :=
    (summable_P (r := -s.re) (by linarith)).of_norm_bounded fun j => norm_z j s
  have he := summable_eterm (σ0 := s.re) (by linarith) le_rfl
  have hB : Summable (fun k => Bk t d k s) :=
    (summable_Bk t d one_pos (by linarith : (1 : ℝ) ≤ s.re)).of_norm
  have hq := summable_qc t d hd hs
  have hreg := regroup hz.hasSum t d hd
  have hblock : ∀ k, ∑ i ∈ Finset.range d, z (t + k * d + i) s =
      Bk t d k s + ((∑ i ∈ Finset.range d, cr (t + i) : ℝ) : ℂ) * (q t d k : ℂ) ^ (-s) := by
    intro k
    unfold Bk z
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cr_per hper k i]; ring
  simp_rw [hblock] at hreg
  have h2 := hB.hasSum.add (hq.hasSum.mul_left ((∑ i ∈ Finset.range d, cr (t + i) : ℝ) : ℂ))
  have heq := hreg.unique h2
  have h3 : (fun j => -log (1 - z j s)) = fun j => z j s + eterm j s := by
    funext j; unfold eterm; ring
  rw [h3, hz.tsum_add he]
  unfold P1 E Ssum
  rw [sub_eq_iff_eq_add] at heq
  rw [heq]; ring

lemma euler {χ : DirichletCharacter ℂ 3} (hχ : ∀ n : ℕ, χ (n : ZMod 3) = (crn n : ℂ)) {s : ℂ}
    (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ s = exp (∑' j, -log (1 - z j s)) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← DirichletCharacter.LSeries_eulerProduct_exp_log χ hs, ← eP.tsum_eq]
  congr 2
  funext j
  simp only [eP_apply, hχ, z, cr]

lemma eterm_re_lower (j : ℕ) {σ : ℝ} (hσ : 1 / 2 < σ) :
    cr j ^ 2 * (P j : ℝ) ^ (-(2 * σ)) / 2 - 4 * (P j : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (eterm j σ).re := by
  set x := cr j * (P j : ℝ) ^ (-σ) with hx
  have hzx : z j σ = x := z_real j σ
  obtain ⟨h1, -, h3⟩ := norm_z_small j hσ (s := σ) (by simp)
  rw [hzx, Complex.norm_real, Real.norm_eq_abs] at h1 h3
  have hx1 : |x| < 1 := by linarith
  have hpos : 0 < 1 - x := by linarith [le_abs_self x]
  have he : eterm j σ = ((-Real.log (1 - x) - x : ℝ) : ℂ) := by
    unfold eterm
    rw [hzx, ← ofReal_one, ← ofReal_sub, ← ofReal_log hpos.le]
    push_cast; ring
  rw [he, ofReal_re]
  have hlog := Real.abs_log_sub_add_sum_range_le hx1 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlog
  norm_num at hlog
  have hl := (le_abs_self _).trans hlog
  have hd : |x| ^ 3 / (1 - |x|) ≤ 4 * |x| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ |x| ^ 3 := by positivity
    nlinarith
  have hP : (P j : ℝ) ^ (-σ) ≤ (P j : ℝ) ^ (-(1 / 2 : ℝ)) := P_rpow_le j (by linarith)
  have hcube : |x| ^ 3 ≤ (P j : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have : ((P j : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 = (P j : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [← this]
    exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans hP) 3
  have hsq : x ^ 2 = cr j ^ 2 * (P j : ℝ) ^ (-(2 * σ)) := by
    rw [hx, mul_pow]; congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
  nlinarith

theorem nonper (t d : ℕ) (hd : 0 < d) (hper : ∀ j, t ≤ j → P (j + d) % 3 = P j % 3) : False := by
  obtain ⟨χ, hχ1, hχ⟩ := chi_exists
  set L := DirichletCharacter.LFunction χ
  have Ld : Differentiable ℂ L := DirichletCharacter.differentiable_LFunction hχ1
  have L1 : L 1 ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hχ1
  set Cr : ℝ := ∑ i ∈ Finset.range d, cr (t + i) with hCr
  have hLc : Continuous (fun σ : ℝ => L σ) := Ld.continuous.comp continuous_ofReal
  have hform : ∀ σ : ℝ, 1 < σ → Real.log ‖L σ‖ =
      (P1 t d σ).re + (E σ).re + Cr * ∑' k, (q t d k : ℝ) ^ (-σ) := by
    intro σ hσ
    have hs : 1 < (σ : ℂ).re := by simpa using hσ
    rw [show L σ = _ from euler hχ hs, decomp hd hper hs, Complex.norm_exp, Real.log_exp]
    simp only [add_re, re_ofReal_mul]
    congr 2
    unfold Ssum
    rw [re_tsum (summable_qc t d hd hs)]
    congr 1; funext k; rw [natcpow_real, ofReal_re]
  -- Step 1: the block sum vanishes
  have hC : Cr = 0 := by
    by_contra hC
    have hCp : 0 < |Cr| := abs_pos.mpr hC
    have hlog : ContinuousAt (fun σ : ℝ => Real.log ‖L σ‖) 1 :=
      ((continuous_norm.comp hLc).continuousAt).log (by simpa using L1)
    have hev1 : ∀ᶠ σ : ℝ in 𝓝 (1 : ℝ), |Real.log ‖L (σ : ℂ)‖| ≤ |Real.log ‖L ((1 : ℝ) : ℂ)‖| + 1 := by
      filter_upwards [Metric.tendsto_nhds.mp hlog 1 one_pos] with σ hσ
      rw [Real.dist_eq] at hσ
      have := abs_sub_abs_le_abs_sub (Real.log ‖L σ‖) (Real.log ‖L ((1 : ℝ) : ℂ)‖)
      linarith
    set K1 : ℝ := ∑' j, 2 * (P j : ℝ) ^ (-(2 * (1 : ℝ)))
    set M : ℝ := |Real.log ‖L ((1 : ℝ) : ℂ)‖| + 1 + (t + d * 2) + K1
    apply key_div 1 one_pos (t + d * (M / |Cr|))
    filter_upwards [nhdsWithin_le_nhds hev1, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with σ h1 h2 h3 N
    simp only [Set.mem_Ioi] at h2
    simp only [Set.mem_Iio] at h3
    rw [div_one]
    have hs : (1 : ℝ) ≤ (σ : ℂ).re := by simp; linarith
    have hP1 := norm_P1 t d one_pos hs
    have hnorm : ‖(σ : ℂ)‖ = σ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [hnorm, div_one] at hP1
    have hE := norm_E_le (σ0 := 1) (by norm_num) hs
    have hf := hform σ h2
    set T := ∑' k, (q t d k : ℝ) ^ (-σ)
    have hT0 : 0 ≤ T := tsum_nonneg fun k => by positivity
    have hCT : |Cr| * T ≤ M := by
      have e1 : Cr * T = Real.log ‖L σ‖ - (P1 t d σ).re - (E σ).re := by linarith
      have : |Cr| * T = |Cr * T| := by rw [abs_mul, abs_of_nonneg hT0]
      rw [this, e1]
      have a1 := abs_re_le_norm (P1 t d σ)
      have a2 := abs_re_le_norm (E σ)
      have : (d : ℝ) * σ ≤ d * 2 := by gcongr
      calc |Real.log ‖L σ‖ - (P1 t d σ).re - (E σ).re|
          ≤ |Real.log ‖L σ‖| + |(P1 t d σ).re| + |(E σ).re| := by
            have := abs_sub (Real.log ‖L σ‖ - (P1 t d σ).re) (E σ).re
            have := abs_sub (Real.log ‖L σ‖) (P1 t d σ).re
            linarith
        _ ≤ M := by simp only [M]; linarith
    have hTle : T ≤ M / |Cr| := by rw [le_div_iff₀ hCp]; linarith
    -- the partial sums
    have hsum := summable_P (r := -σ) (by linarith)
    have hreg := (regroup hsum.hasSum t d hd).tsum_eq
    have h4 : ∑ j ∈ Finset.range N, ((P j : ℕ) : ℝ) ^ (-σ) ≤ ∑' j, ((P j : ℕ) : ℝ) ^ (-σ) :=
      hsum.sum_le_tsum _ fun j _ => by positivity
    have h5 : ∑ j ∈ Finset.range t, ((P j : ℕ) : ℝ) ^ (-σ) ≤ t := by
      have : ∀ j ∈ Finset.range t, ((P j : ℕ) : ℝ) ^ (-σ) ≤ 1 :=
        fun j _ => P_rpow_le_one j (by linarith)
      refine (Finset.sum_le_sum this).trans ?_
      simp
    have h6 : ∑' k, ∑ i ∈ Finset.range d, ((P (t + k * d + i) : ℕ) : ℝ) ^ (-σ) ≤ d * T := by
      rw [← tsum_mul_left]
      refine (regroup hsum.hasSum t d hd).summable.tsum_le_tsum (fun k => ?_)
        ((summable_q t d hd h2).mul_left _)
      have : ∀ i ∈ Finset.range d, ((P (t + k * d + i) : ℕ) : ℝ) ^ (-σ) ≤ (q t d k : ℝ) ^ (-σ) := by
        intro i hi
        exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast q_pos t d k)
          (by exact_mod_cast (P_block t d k i (Finset.mem_range.mp hi)).1) (by linarith)
      refine (Finset.sum_le_sum this).trans ?_
      simp
    have : (d : ℝ) * T ≤ d * (M / |Cr|) := by gcongr
    linarith
  -- Step 2: continuation to the half plane and blow-up at 1/2
  set F : ℂ → ℂ := fun s => exp (P1 t d s + E s)
  have hLF : ∀ s : ℂ, 1 < s.re → L s = F s := by
    intro s hs
    rw [show L s = _ from euler hχ hs, decomp hd hper hs, ← hCr, hC]
    simp [F]
  set U : Set ℂ := {s : ℂ | 1 / 2 < s.re}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hFd : DifferentiableOn ℂ F U :=
    (((P1_diff t d).mono fun s hs => by
      simp only [U, Set.mem_ofPred_eq] at hs ⊢; linarith).add E_diff).cexp
  have hEq : Set.EqOn L F U := by
    refine (Ld.differentiableOn.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
      (hFd.analyticOnNhd hUo) (convex_halfSpace_re_gt _).isPreconnected (z₀ := 2)
      (by simp only [U, Set.mem_ofPred_eq]; norm_num) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re : IsOpen {s : ℂ | 1 < s.re}).mem_nhds
      (by simp only [Set.mem_ofPred_eq]; norm_num)] with s hs using hLF s hs
  have hP1c : ContinuousAt (fun σ : ℝ => P1 t d σ) (1 / 2) := by
    have : ContinuousAt (P1 t d) ((1 / 2 : ℝ) : ℂ) :=
      ((P1_diff t d).differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
        (by simp only [Set.mem_ofPred_eq]; norm_num))).continuousAt
    exact this.comp continuous_ofReal.continuousAt
  have hevL : ∀ᶠ σ : ℝ in 𝓝 (1 / 2 : ℝ), ‖L (σ : ℂ)‖ ≤ ‖L ((1 / 2 : ℝ) : ℂ)‖ + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp (hLc.tendsto (1 / 2)) 1 one_pos] with σ hσ
    rw [dist_eq_norm] at hσ
    have := norm_sub_norm_le (L σ) (L ((1 / 2 : ℝ) : ℂ))
    linarith
  have hevP : ∀ᶠ σ : ℝ in 𝓝 (1 / 2 : ℝ), ‖P1 t d (σ : ℂ)‖ ≤ ‖P1 t d ((1 / 2 : ℝ) : ℂ)‖ + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hP1c 1 one_pos] with σ hσ
    rw [dist_eq_norm] at hσ
    have := norm_sub_norm_le (P1 t d σ) (P1 t d ((1 / 2 : ℝ) : ℂ))
    linarith
  set K2 : ℝ := ∑' j, (P j : ℝ) ^ (-(3 / 2 : ℝ))
  have hK2 : Summable (fun j => (P j : ℝ) ^ (-(3 / 2 : ℝ))) := summable_P (by norm_num)
  apply key_div (1 / 2) (by norm_num)
    (1 + 2 * ((‖L ((1 / 2 : ℝ) : ℂ)‖ + 1) + (‖P1 t d ((1 / 2 : ℝ) : ℂ)‖ + 1) + 4 * K2))
  filter_upwards [nhdsWithin_le_nhds hevL, nhdsWithin_le_nhds hevP, self_mem_nhdsWithin] with
    σ h1 h2 h3 N
  simp only [Set.mem_Ioi] at h3
  have h2σ : σ / (1 / 2) = 2 * σ := by field_simp
  rw [h2σ]
  have hσU : (σ : ℂ) ∈ U := by simp only [Set.mem_ofPred_eq, ofReal_re, U]; exact h3
  have hLσ : ‖L σ‖ = Real.exp ((P1 t d σ).re + (E σ).re) := by
    rw [hEq hσU]; simp only [F, Complex.norm_exp, add_re]
  have hlogσ : Real.log ‖L σ‖ = (P1 t d σ).re + (E σ).re := by rw [hLσ, Real.log_exp]
  have hlogle : Real.log ‖L σ‖ ≤ ‖L σ‖ := Real.log_le_self (norm_nonneg _)
  have he := summable_eterm (σ0 := σ) (s := (σ : ℂ)) h3 (by simp)
  have hA : Summable (fun j => cr j ^ 2 * (P j : ℝ) ^ (-(2 * σ))) :=
    (summable_P (r := -(2 * σ)) (by linarith)).of_nonneg_of_le (fun j => by positivity)
      fun j => by
        have := cr_sq_le j
        have : 0 ≤ (P j : ℝ) ^ (-(2 * σ)) := by positivity
        nlinarith
  have hlow : ∑' j, (cr j ^ 2 * (P j : ℝ) ^ (-(2 * σ)) / 2 - 4 * (P j : ℝ) ^ (-(3 / 2 : ℝ))) ≤
      (E σ).re := by
    unfold E
    rw [re_tsum he]
    exact ((hA.div_const 2).sub (hK2.mul_left 4)).tsum_le_tsum (fun j => eterm_re_lower j h3)
      (Complex.reCLM.summable he)
  rw [(hA.div_const 2).tsum_sub (hK2.mul_left 4), tsum_div_const, tsum_mul_left] at hlow
  have a1 := abs_re_le_norm (P1 t d σ)
  have hA' : ∑' j, cr j ^ 2 * (P j : ℝ) ^ (-(2 * σ)) ≤
      2 * ((‖L ((1 / 2 : ℝ) : ℂ)‖ + 1) + (‖P1 t d ((1 / 2 : ℝ) : ℂ)‖ + 1) + 4 * K2) := by
    have := neg_abs_le (P1 t d σ).re
    linarith
  have h7 : ∑ j ∈ Finset.range N, cr j ^ 2 * (P j : ℝ) ^ (-(2 * σ)) ≤
      ∑' j, cr j ^ 2 * (P j : ℝ) ^ (-(2 * σ)) :=
    hA.sum_le_tsum _ fun j _ => by positivity
  have h8 : ∑ j ∈ Finset.range N, ((P j : ℕ) : ℝ) ^ (-(2 * σ)) ≤
      ∑ j ∈ Finset.range N, cr j ^ 2 * (P j : ℝ) ^ (-(2 * σ)) + 1 := by
    have : ∀ j ∈ Finset.range N, ((P j : ℕ) : ℝ) ^ (-(2 * σ)) ≤
        cr j ^ 2 * (P j : ℝ) ^ (-(2 * σ)) + (if j = 1 then 1 else 0) := by
      intro j _
      by_cases hj : j = 1
      · subst hj
        simp only [if_true]
        have := P_rpow_le_one 1 (a := -(2 * σ)) (by linarith)
        have : 0 ≤ cr 1 ^ 2 * (P 1 : ℝ) ^ (-(2 * σ)) := by positivity
        linarith
      · rw [cr_sq j hj]; simp [hj]
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_add_distrib]
    gcongr
    rw [Finset.sum_ite_eq']
    split_ifs <;> norm_num
  linarith

open OMA.S_oeis_a392107_c2

lemma word_mem {n x : ℕ} (hx : x ∈ word n) : x = 1 ∨ x = 2 := by
  unfold word at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have := Nat.digits_lt_base (b := 2) (m := n + 1) (by norm_num)
    (List.mem_reverse.mp (List.mem_of_mem_drop hy))
  omega

lemma word_zero : word 0 = [] := by simp [word]

lemma word_two : word 2 = [2] := by simp [word]

lemma pos_of_word {n : ℕ} (h : word n ≠ []) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · exact absurd word_zero h
  · exact h0

lemma rev_digits (n : ℕ) :
    (Nat.digits 2 (n + 1)).reverse = 1 :: (Nat.digits 2 (n + 1)).reverse.drop 1 := by
  have hne : (Nat.digits 2 (n + 1)).reverse ≠ [] := by
    simp [Nat.digits_ne_nil_iff_ne_zero]
  have h1 := List.cons_head_tail hne
  rw [List.head_reverse] at h1
  have hl := Nat.getLast_digit_ne_zero 2 (m := n + 1) (by omega)
  have hlt := Nat.digits_lt_base (b := 2) (m := n + 1) (by norm_num)
    (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)))
  have h11 : (Nat.digits 2 (n + 1)).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)) = 1 := by
    omega
  rw [h11] at h1
  rw [List.drop_one, ← h1]
  simp

lemma word_inj {n m : ℕ} (h : word n = word m) : n = m := by
  unfold word at h
  have h2 := List.map_injective_iff.mpr (add_left_injective 1) h
  have h3 : (Nat.digits 2 (n + 1)).reverse = (Nat.digits 2 (m + 1)).reverse := by
    rw [rev_digits n, rev_digits m, h2]
  have h4 := List.reverse_inj.mp h3
  have := congrArg (Nat.ofDigits 2) h4
  rw [Nat.ofDigits_digits, Nat.ofDigits_digits] at this
  omega

lemma word_length_pos {n : ℕ} (h : word n ≠ []) : 0 < (word n).length :=
  List.length_pos_iff.mpr h

lemma word_surj (w : List ℕ) (h : ∀ x ∈ w, x = 1 ∨ x = 2) :
    ∃ n, word n = w := by
  set ds := (w.map (· - 1)).reverse ++ [1]
  have hds : Nat.digits 2 (Nat.ofDigits 2 ds) = ds := by
    apply Nat.digits_ofDigits 2 (by norm_num)
    · intro l hl
      simp only [ds, List.mem_append, List.mem_reverse, List.mem_map, List.mem_singleton] at hl
      rcases hl with ⟨x, hx, rfl⟩ | rfl
      · rcases h x hx with rfl | rfl <;> norm_num
      · norm_num
    · intro _; simp [ds]
  have hm : Nat.ofDigits 2 ds ≠ 0 := by
    intro h0; rw [h0] at hds; simp [ds] at hds
  refine ⟨Nat.ofDigits 2 ds - 1, ?_⟩
  unfold word
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm), hds]
  simp only [ds, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.reverse_reverse, List.singleton_append, List.drop_succ_cons, List.drop_zero, List.map_map]
  conv_rhs => rw [← List.map_id w]
  apply List.map_congr_left
  intro x hx
  rcases h x hx with rfl | rfl <;> rfl

lemma occ_iff (n s : ℕ) : occursAt n s ↔ 0 < s ∧ word n ≠ [] ∧
    ∀ i (hi : i < (word n).length), (word n)[i] = P (s - 1 + i) % 3 := by
  unfold occursAt
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i hi => h3 ⟨i, hi⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i => h3 i.1 i.2⟩

lemma infinite_of_three_le (k : ℕ) (hk : 3 ≤ k) :
    Set.Infinite {n : ℕ | 0 < n ∧ firstAt n k} := by
  have hbad : ∀ t, ∃ i, 3 ≤ t → t < k → P (t - 1 + i) % 3 ≠ P (k - 1 + i) % 3 := by
    intro t
    by_cases ht : 3 ≤ t ∧ t < k
    · by_contra hne
      simp only [not_exists, not_forall, not_not] at hne
      apply nonper (t - 1) (k - t) (by omega)
      intro j hj
      obtain ⟨_, _, h⟩ := hne (j - (t - 1))
      have e1 : t - 1 + (j - (t - 1)) = j := by omega
      have e2 : k - 1 + (j - (t - 1)) = j + (k - t) := by omega
      rw [e1, e2] at h
      exact h.symm
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ ht⟩
  choose f hf using hbad
  set L0 := (Finset.range k).sup f + 2
  let W : ℕ → List ℕ := fun L => List.ofFn (fun i : Fin (L + L0) => P (k - 1 + i) % 3)
  have hW : ∀ L, ∃ n, word n = W L := by
    intro L
    apply word_surj
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact P_mod_ne _ (by omega)
  choose g hg using hW
  refine Set.infinite_of_injective_forall_mem (f := g) ?_ ?_
  · intro a b hab
    have := congrArg List.length ((hg a).symm.trans ((congrArg word hab).trans (hg b)))
    simp only [W, List.length_ofFn] at this
    omega
  · intro L
    have hne : word (g L) ≠ [] := by
      rw [hg L]; simp only [W, ne_eq, List.ofFn_eq_nil_iff]; omega
    refine ⟨pos_of_word hne, ?_, ?_⟩
    · rw [occ_iff]
      refine ⟨by omega, hne, ?_⟩
      intro i hi
      simp only [hg L, W, List.getElem_ofFn]
    · intro t ht hocc
      rw [occ_iff] at hocc
      obtain ⟨ht0, -, hall⟩ := hocc
      rw [hg L] at hall
      have hlen : (W L).length = L + L0 := by simp only [W, List.length_ofFn]
      by_cases t1 : t = 1
      · subst t1
        have := hall 1 (by rw [hlen]; omega)
        simp only [W, List.getElem_ofFn] at this
        rw [show 1 - 1 + 1 = 1 by rfl, P_one] at this
        rcases P_mod_ne (k - 1 + 1) (by omega) with h | h <;> omega
      by_cases t2 : t = 2
      · subst t2
        have := hall 0 (by rw [hlen]; omega)
        simp only [W, List.getElem_ofFn] at this
        rw [show 2 - 1 + 0 = 1 by rfl, P_one] at this
        rcases P_mod_ne (k - 1 + 0) (by omega) with h | h <;> omega
      have hft : f t ≤ (Finset.range k).sup f := Finset.le_sup (Finset.mem_range.mpr ht)
      have := hall (f t) (by rw [hlen]; omega)
      simp only [W, List.getElem_ofFn] at this
      exact hf t (by omega) ht this.symm

lemma set_one : {n : ℕ | 0 < n ∧ firstAt n 1} = {2} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, hocc, -⟩
    rw [occ_iff] at hocc
    obtain ⟨-, hne, hall⟩ := hocc
    have hlen : (word n).length = 1 := by
      by_contra hl
      have hl2 : 1 < (word n).length := by have := word_length_pos hne; omega
      have h1 := hall 1 hl2
      rw [show 1 - 1 + 1 = 1 by rfl, P_one] at h1
      rcases word_mem (List.getElem_mem hl2) with h | h <;> omega
    have h0 := hall 0 (by omega)
    rw [show 1 - 1 + 0 = 0 by rfl, P_zero] at h0
    have : word n = [2] := by
      apply List.ext_getElem (by rw [hlen]; rfl)
      intro i h1 h2
      have : i = 0 := by omega
      subst this
      simpa using h0
    exact word_inj (this.trans word_two.symm)
  · rintro rfl
    refine ⟨by norm_num, ?_, ?_⟩
    · rw [occ_iff, word_two]
      refine ⟨by norm_num, by simp, ?_⟩
      intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      have : i = 0 := by omega
      subst this
      simp [P_zero]
    · intro t ht hocc
      rw [occ_iff] at hocc
      omega

lemma set_two : {n : ℕ | 0 < n ∧ firstAt n 2} = ∅ := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hfirst
  obtain ⟨hocc, -⟩ := hfirst
  rw [occ_iff] at hocc
  obtain ⟨-, hne, hall⟩ := hocc
  have hl := word_length_pos hne
  have h0 := hall 0 hl
  rw [show 2 - 1 + 0 = 1 by rfl, P_one] at h0
  rcases word_mem (List.getElem_mem hl) with h | h <;> omega

end A392107c2

theorem OMA.solution : type_of% @OMA.S_oeis_a392107_c2.main := by
  refine ⟨fun k hk => ⟨fun hinf => ?_, fun h3 => A392107c2.infinite_of_three_le k h3⟩,
    A392107c2.set_one, A392107c2.set_two⟩
  by_contra h
  have : k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl
  · rw [A392107c2.set_one] at hinf; exact hinf (Set.finite_singleton 2)
  · rw [A392107c2.set_two] at hinf; exact hinf Set.finite_empty
