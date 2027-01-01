import OMAStatements.S_mo_460424_c2

open Filter Topology OMA.S_mo_460424_c2

namespace WeberComputation

def a (k : ℕ) : ℕ := pentagonal (-(k : ℤ))
def b (k : ℕ) : ℕ := pentagonal ((k : ℤ) + 1)

lemma a_step (k : ℕ) : a (k + 1) = a k + (3 * k + 2) := by
  unfold a
  have h := two_mul_natCast_pentagonal_neg (k + 1 : ℤ)
  have h' := two_mul_natCast_pentagonal_neg (k : ℤ)
  zify
  linarith only [h, h']

lemma b_step (k : ℕ) : b (k + 1) = b k + (3 * k + 4) := by
  unfold b
  have h := two_mul_natCast_pentagonal ((k : ℤ) + 1 + 1)
  have h' := two_mul_natCast_pentagonal ((k : ℤ) + 1)
  zify
  linarith only [h, h']

lemma a_mono : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [a_step]
  omega

lemma a_le_b (k : ℕ) : a k ≤ b k :=
  (pentagonal_neg_lt_pentagonal_add_one (Int.natCast_nonneg k)).le

noncomputable def term (x : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ)^k * (x ^ a k - x ^ b k)

noncomputable def route (m : ℕ) (w : ℂ) : ℂ × ℂ :=
  if Even m then (w, 0) else (0, w)

lemma accumulate_eq (p : ℂ × ℂ) (m : ℕ) (w : ℂ) :
    accumulate p m w = p + route m w := by
  unfold accumulate route
  split <;> ext <;> simp

lemma route_neg (m : ℕ) (w : ℂ) : route m (-w) = -route m w := by
  unfold route
  split <;> simp

noncomputable def bins (x : ℂ) (k : ℕ) : ℂ × ℂ :=
  route (a k) ((-1 : ℂ)^k * x ^ a k) - route (b k) ((-1 : ℂ)^k * x ^ b k)

lemma loop_eq (x : ℂ) (n : ℕ) :
    loop x (x^3) n = ⟨∑ k ∈ Finset.range n, bins x k,
      (-1)^n * x ^ a n, (-1)^n * x ^ b n, -(x^(3*n+2)), -(x^(3*n+4))⟩ := by
  induction n with
  | zero =>
    simp [loop, show a 0 = 0 by decide, show b 0 = 1 by decide]
  | succ k ih =>
    rw [loop, ih, Finset.sum_range_succ, a_step, b_step]
    simp only [State.mk.injEq, accumulate_eq, route_neg, add_sub_assoc, ← sub_eq_add_neg]
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> ring

lemma route_sum (m : ℕ) (w : ℂ) : total (route m w) = w := by
  unfold route total
  split <;> simp

lemma route_diff (m : ℕ) (u x : ℂ) :
    (route m (u * x^m)).1 - (route m (u * x^m)).2 = u * (-x)^m := by
  unfold route
  split
  · rename_i h
    simp [h.neg_pow]
  · rename_i h
    simp [(Nat.not_even_iff_odd.mp h).neg_pow]

lemma scalar (z : ℂ) (n : ℕ) :
    total (etaRun z n) = phase z * ∑ k ∈ Finset.range n, term (nome z) k := by
  simp only [etaRun, loop_eq, total, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    ← mul_add, Prod.fst_sum, Prod.snd_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [bins, Prod.fst_sub, Prod.snd_sub, term, mul_sub]
  rw [sub_add_sub_comm, show ∀ m w, (route m w).1 + (route m w).2 = w from route_sum,
    show ∀ m w, (route m w).1 + (route m w).2 = w from route_sum]

lemma twisted (z : ℂ) (n : ℕ) :
    (etaRun z n).1 - (etaRun z n).2 =
      phase z * ∑ k ∈ Finset.range n, term (-nome z) k := by
  simp only [etaRun, loop_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    ← mul_sub, Prod.fst_sum, Prod.snd_sum, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [bins, Prod.fst_sub, Prod.snd_sub, term]
  rw [sub_sub_sub_comm, route_diff, route_diff, mul_sub]

lemma mono_pow {x : ℂ} (hx : ‖x‖ < 1) {i j : ℕ} (h : i ≤ j) :
    ‖x‖ ^ j ≤ ‖x‖ ^ i := pow_le_pow_of_le_one (norm_nonneg x) hx.le h

lemma route_norm (m : ℕ) (w : ℂ) : ‖route m w‖ = ‖w‖ := by
  unfold route
  split <;> simp [Prod.norm_def]

lemma bins_bound {x : ℂ} (hx : ‖x‖ < 1) (k : ℕ) :
    ‖bins x k‖ ≤ 2 * ‖x‖ ^ a k := by
  unfold bins
  apply (norm_sub_le _ _).trans
  simp only [route_norm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [two_mul]
  exact add_le_add le_rfl (mono_pow hx (a_le_b k))

lemma bins_summable {x : ℂ} (hx : ‖x‖ < 1) : Summable (bins x) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left 2)
    (fun k => (bins_bound hx k).trans ?_)
  exact mul_le_mul_of_nonneg_left (mono_pow hx a_mono.le_apply) (by norm_num)

lemma term_summable {x : ℂ} (hx : ‖x‖ < 1) : Summable (term x) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left 2)
    (fun k => ?_)
  simp only [term, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_pow, norm_pow, two_mul]
  exact add_le_add (mono_pow hx a_mono.le_apply) (mono_pow hx (a_mono.le_apply.trans (a_le_b k)))

/-- A geometric majorant valid uniformly in the starting index of the product. -/
lemma aux_bound {x : ℂ} (hx : ‖x‖ < 1) (k n : ℕ) :
    ‖x ^ ((k + 1) * n) * ∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1))‖ ≤
      Real.exp (1 - ‖x‖)⁻¹ * ‖x‖ ^ n := by
  rw [norm_mul, norm_pow, norm_prod, mul_comm]
  apply mul_le_mul _ (mono_pow hx (by nlinarith)) (by positivity) (by positivity)
  calc
    _ ≤ ∏ i ∈ Finset.range (n + 1), (1 + ‖x‖ ^ i) := by
      refine Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => ?_)
      apply (norm_sub_le _ _).trans
      rw [norm_one, norm_pow]
      exact add_le_add le_rfl (mono_pow hx (by omega))
    _ ≤ Real.exp (∑ i ∈ Finset.range (n + 1), ‖x‖ ^ i) :=
      Real.prod_one_add_le_exp_sum _ (fun i => by positivity)
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [← tsum_geometric_of_lt_one (norm_nonneg _) hx]
      exact (summable_geometric_of_lt_one (norm_nonneg x) hx).sum_le_tsum _
        (fun i _ => by positivity)

lemma multipliable_sub {x : ℂ} (hx : ‖x‖ < 1) (g : ℕ → ℕ) (hg : ∀ k, k ≤ g k) :
    Multipliable (fun k => 1 - x ^ (g k)) := by
  simp only [sub_eq_add_neg]
  apply multipliable_one_add_of_summable
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (summable_geometric_of_lt_one (norm_nonneg x) hx)
  rw [norm_neg, norm_pow]
  exact mono_pow hx (hg k)

noncomputable def euler (x : ℂ) : ℂ := ∏' n : ℕ, (1 - x^(n+1))

lemma euler_sum {x : ℂ} (hx : ‖x‖ < 1) : HasSum (term x) (euler x) := by
  let C := Real.exp (1 - ‖x‖)⁻¹
  have hgeo := summable_geometric_of_lt_one (norm_nonneg x) hx
  have haux (k : ℕ) := Summable.of_norm_bounded (hgeo.mul_left C) (aux_bound hx k)
  have hterm := term_summable hx
  have he : euler x = ∑' k, term x k := by
    refine Pentagonal.tprod_one_sub_pow (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx)
      haux (fun k => multipliable_sub hx (fun n => n+k+1) (by intro n; omega)) hterm ?_
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun k => norm_nonneg _)
      (g := fun k : ℕ => ‖x‖ ^ k * (C * (1 - ‖x‖)⁻¹)) (fun k => ?_) ?_
    · simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine mul_le_mul (mono_pow hx ?_) ?_ (norm_nonneg _) (by positivity)
      · rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
        nlinarith
      · apply (norm_tsum_le_tsum_norm (haux k).norm).trans
        rw [← tsum_geometric_of_lt_one (norm_nonneg _) hx, ← tsum_mul_left]
        exact (haux k).norm.tsum_le_tsum (aux_bound hx k) (hgeo.mul_left C)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg x) hx).mul_const
        (C * (1 - ‖x‖)⁻¹)
  rw [he]
  exact hterm.hasSum

noncomputable def result (z : ℂ) : ℂ × ℂ := phase z • ∑' k, bins (nome z) k

lemma nome_lt {z : ℂ} (hz : 0 < z.im) : ‖nome z‖ < 1 := by
  rw [nome, Complex.norm_exp, Real.exp_lt_one_iff]
  simp
  exact mul_pos (by positivity) hz

lemma run_limit {z : ℂ} (hz : 0 < z.im) :
    Tendsto (etaRun z) atTop (𝓝 (result z)) := by
  unfold etaRun result
  simp only [loop_eq]
  exact tendsto_const_nhds.smul (bins_summable (nome_lt hz)).hasSum.tendsto_sum_nat

lemma run_error {z : ℂ} (hz : 0 < z.im) (n : ℕ) :
    ‖etaRun z n - result z‖ ≤ errorBound z n := by
  have hx := nome_lt hz
  have hs := bins_summable hx
  let x := nome z
  have hgeo := summable_geometric_of_lt_one (norm_nonneg x) hx
  have h (i : ℕ) : ‖bins x (i+n)‖ ≤ 2 * ‖x‖ ^ a n * ‖x‖ ^ i := by
    apply (bins_bound hx _).trans
    rw [mul_assoc, mul_comm (‖x‖ ^ a n), ← pow_add]
    exact mul_le_mul_of_nonneg_left (mono_pow hx (a_mono.add_le_nat i n)) (by norm_num)
  have ht := Summable.of_norm_bounded (hgeo.mul_left (2 * ‖x‖ ^ a n)) h
  simp only [etaRun, loop_eq, result, ← smul_sub]
  rw [← hs.sum_add_tsum_nat_add n, sub_add_cancel_left, norm_smul, norm_neg]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm ht.norm) (norm_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_left
    (ht.norm.tsum_le_tsum h (hgeo.mul_left _)) (norm_nonneg _))
  rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg x) hx]
  unfold errorBound a
  dsimp [x]
  exact le_of_eq (by ring)

lemma eta_euler (z : ℂ) : ModularForm.eta z = phase z * euler (nome z) := by
  simp [ModularForm.eta, ModularForm.eta_q, Function.Periodic.qParam, phase, euler, nome]

lemma run_total {z : ℂ} (hz : 0 < z.im) : total (result z) = ModularForm.eta z := by
  have hl := run_limit hz
  apply tendsto_nhds_unique (show Tendsto (fun n => total (etaRun z n)) atTop
    (𝓝 (total (result z))) from hl.fst_nhds.add hl.snd_nhds)
  simp only [scalar, eta_euler]
  exact tendsto_const_nhds.mul (euler_sum (nome_lt hz)).tendsto_sum_nat

lemma run_diff {z : ℂ} (hz : 0 < z.im) :
    (result z).1 - (result z).2 = phase z * euler (-nome z) := by
  have hl := run_limit hz
  apply tendsto_nhds_unique (hl.fst_nhds.sub hl.snd_nhds)
  simp only [twisted]
  exact tendsto_const_nhds.mul (euler_sum (by rw [norm_neg]; exact nome_lt hz)).tendsto_sum_nat

lemma half_nome (τ : ℂ) : nome ((τ+1)/2) = -nome (τ/2) := by
  unfold nome
  rw [show 2 * Real.pi * Complex.I * ((τ+1)/2) =
    2 * Real.pi * Complex.I * (τ/2) + Real.pi * Complex.I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

lemma half_phase (τ : ℂ) :
    Complex.exp (-(Real.pi * Complex.I) / 24) * phase ((τ + 1) / 2) = phase (τ/2) := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  ring

lemma half_im_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (τ/2).im := by
  simpa using half_pos hτ

lemma f_eq (τ : ℂ) : weberF τ =
    phase (τ/2) * euler (-nome (τ/2)) / ModularForm.eta τ := by
  rw [weberF, eta_euler ((τ + 1) / 2), ← mul_assoc, half_phase, half_nome]

/- The product argument adapts the odd/even factorization from
proofs/mo-460424.lean. Here it supplies the third output of the algorithm. -/
noncomputable def odds (x : ℂ) : ℂ := ∏' k : ℕ, (1 - x^(2*k+1))

lemma split_euler {x : ℂ} (hx : ‖x‖ < 1) :
    euler x = odds x * euler (x^2) := by
  unfold euler odds
  rw [← tprod_even_mul_odd (f := fun n => 1 - x^(n+1))]
  · congr 1
    apply tprod_congr
    intro k
    rw [← pow_mul]
    ring_nf
  · exact multipliable_sub hx (fun k => 2*k+1) (by intro k; omega)
  · exact multipliable_sub hx (fun k => 2*k+1+1) (by intro k; omega)

lemma odd_product {x : ℂ} (hx : ‖x‖ < 1) : odds x * odds (-x) = odds (x^2) := by
  have hh : ‖-x‖ < 1 := by rwa [norm_neg]
  unfold odds
  rw [← (multipliable_sub hx (fun k => 2*k+1) (by intro k; omega)).tprod_mul
    (multipliable_sub hh (fun k => 2*k+1) (by intro k; omega))]
  apply tprod_congr
  intro k
  rw [show (-x)^(2*k+1) = -x^(2*k+1) from (show Odd (2*k+1) from ⟨k, rfl⟩).neg_pow x,
    ← pow_mul, mul_comm 2 (2*k+1), pow_mul]
  ring

lemma euler_product {x : ℂ} (hx : ‖x‖ < 1) :
    euler (-x) * euler x * euler (x^4) = euler (x^2)^3 := by
  have hh : ‖-x‖ < 1 := by rwa [norm_neg]
  have hs : ‖x^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx (by decide)
  have h := split_euler hs
  rw [← pow_mul] at h
  rw [split_euler hh, split_euler hx, neg_sq]
  linear_combination euler (x^2)^2 * euler (x^4) * odd_product hx - euler (x^2)^2 * h

lemma weber_product {τ : ℂ} (hτ : 0 < τ.im) :
    weberF τ * weberF1 τ * weberF2 τ = (Real.sqrt 2 : ℂ) := by
  have hn : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  have h2 : nome τ = nome (τ/2)^2 := by
    unfold nome
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h4 : nome (2*τ) = nome (τ/2)^4 := by
    unfold nome
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hp : phase (τ/2) * phase (τ/2) * phase (2*τ) = phase τ ^ 3 := by
    unfold phase
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [f_eq τ, weberF1, weberF2, div_mul_div_comm, div_mul_div_comm,
    div_eq_iff (by simp [hn]), eta_euler τ, eta_euler (τ/2), eta_euler (2*τ), h2, h4]
  have he := euler_product (nome_lt (half_im_pos hτ))
  linear_combination (Real.sqrt 2 : ℂ) * (euler (-nome (τ/2)) * euler (nome (τ/2)) *
    euler (nome (τ/2)^4)) * hp + (Real.sqrt 2 : ℂ) * phase τ ^ 3 * he

lemma nonzero_pair {τ : ℂ} (hτ : 0 < τ.im) : weberF τ * weberF1 τ ≠ 0 := by
  apply left_ne_zero_of_mul (b := weberF2 τ)
  rw [weber_product hτ]
  norm_num

lemma recover_eq {τ : ℂ} (hτ : 0 < τ.im) :
    recover (result τ) (result (τ/2)) = (weberF τ, weberF1 τ, weberF2 τ) := by
  have hf : ((result (τ/2)).1 - (result (τ/2)).2) / total (result τ) = weberF τ := by
    rw [run_total hτ, run_diff (half_im_pos hτ), f_eq τ]
  have hg : total (result (τ/2)) / total (result τ) = weberF1 τ := by
    rw [run_total hτ, run_total (half_im_pos hτ), weberF1]
  simp only [recover, hf, hg, Prod.mk.injEq, true_and]
  rw [div_eq_iff (nonzero_pair hτ), mul_comm (weberF2 τ), weber_product hτ]

/- Error propagation for the finite algorithm. -/
lemma quotient_accuracy {x y X Y : ℂ} {r s ε : ℝ}
    (hx : ‖x - X‖ ≤ r) (hy : ‖y - Y‖ ≤ s) (hε : 0 < ε)
    (ht : quotientOK x y r s ε) : ‖x/y - X/Y‖ < ε := by
  have hs := (norm_nonneg _).trans hy
  have hy' : 0 < ‖y‖ := hs.trans_lt ht.1
  have hY : ‖y‖ - s ≤ ‖Y‖ := by linarith [norm_sub_norm_le y Y]
  have hY' := (sub_pos.mpr ht.1).trans_le hY
  have h0 := norm_pos_iff.mp hy'
  have H0 := norm_pos_iff.mp hY'
  apply lt_of_mul_lt_mul_right _ (mul_pos hy' hY').le
  calc
    ‖x/y - X/Y‖ * (‖y‖ * ‖Y‖) = ‖(x-X)*y + x*(Y-y)‖ := by
      rw [← norm_mul, ← norm_mul]
      congr 1
      field_simp
      ring
    _ ≤ ‖(x-X)*y‖ + ‖x*(Y-y)‖ := norm_add_le _ _
    _ ≤ r * ‖y‖ + ‖x‖ * s := by
      rw [norm_mul, norm_mul, norm_sub_rev Y y]
      exact add_le_add (mul_le_mul_of_nonneg_right hx hy'.le)
        (mul_le_mul_of_nonneg_left hy (norm_nonneg x))
    _ < ε * (‖y‖ * (‖y‖ - s)) := ht.2
    _ ≤ ε * (‖y‖ * ‖Y‖) := by gcongr

lemma product_error {x y X Y : ℂ} {s : ℝ} (hx : ‖x-X‖ ≤ s) (hy : ‖y-Y‖ ≤ s) :
    ‖x*y-X*Y‖ ≤ s * (‖x‖ + ‖y‖ + s) := by
  have hs : 0 ≤ s := (norm_nonneg _).trans hx
  have hX : ‖X‖ ≤ ‖x‖ + s := by
    have h := norm_sub_norm_le X x
    rw [norm_sub_rev X x] at h
    linarith
  calc
    _ = ‖(x-X)*y + X*(y-Y)‖ := by congr 1; ring
    _ ≤ ‖(x-X)*y‖ + ‖X*(y-Y)‖ := norm_add_le _ _
    _ ≤ s * ‖y‖ + (‖x‖ + s) * s := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hx (norm_nonneg y))
        (mul_le_mul hX hy (norm_nonneg _) (by positivity))
    _ = _ := by ring

lemma input_errors {p P : ℂ × ℂ} {r : ℝ} (h : ‖p-P‖ ≤ r) :
    ‖total p - total P‖ ≤ 2*r ∧ ‖(p.1-p.2) - (P.1-P.2)‖ ≤ 2*r := by
  rw [Prod.norm_def, max_le_iff, Prod.fst_sub, Prod.snd_sub] at h
  rw [total, total, add_sub_add_comm, sub_sub_sub_comm, two_mul]
  exact ⟨(norm_add_le _ _).trans (add_le_add h.1 h.2),
    (norm_sub_le _ _).trans (add_le_add h.1 h.2)⟩

lemma ready_accuracy {p q P Q : ℂ × ℂ} {r s ε : ℝ}
    (hp : ‖p-P‖ ≤ r) (hq : ‖q-Q‖ ≤ s) (hε : 0 < ε) (h : ready p q r s ε) :
    ‖recover p q - recover P Q‖ < ε := by
  have hd := (input_errors hp).1
  obtain ⟨hv, hu⟩ := input_errors hq
  have hc : ‖(Real.sqrt 2 : ℂ) * (total p * total p) -
      (Real.sqrt 2 : ℂ) * (total P * total P)‖ ≤
      ‖(Real.sqrt 2 : ℂ)‖ * (2*r * (‖total p‖ + ‖total p‖ + 2*r)) := by
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (product_error hd hd) (norm_nonneg _)
  simp only [recover, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_lt_iff]
  refine ⟨quotient_accuracy hu hd hε h.1, quotient_accuracy hv hd hε h.2.1, ?_⟩
  rw [div_mul_div_comm, div_mul_div_comm, div_div_eq_mul_div, div_div_eq_mul_div]
  exact quotient_accuracy hc (product_error hu hv) hε h.2.2

lemma quotient_eventually {x y : ℕ → ℂ} {r s : ℕ → ℝ} {X Y : ℂ} {ε : ℝ}
    (hx : Tendsto x atTop (𝓝 X)) (hy : Tendsto y atTop (𝓝 Y))
    (hr : Tendsto r atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 0))
    (hY : Y ≠ 0) (hε : 0 < ε) :
    ∀ᶠ n in atTop, quotientOK (x n) (y n) (r n) (s n) ε := by
  have hp := norm_pos_iff.mpr hY
  have h1 := (hr.mul hy.norm).add (hx.norm.mul hs)
  have h2 := (hy.norm.mul (hy.norm.sub hs)).const_mul ε
  exact (hs.eventually_lt hy.norm hp).and
    (h1.eventually_lt h2 (by simp only [zero_mul, mul_zero, add_zero, sub_zero]; positivity))

lemma bound_limit {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun n => 2 * errorBound z n) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (nome_lt hz)).comp
    a_mono.tendsto_atTop
  simpa only [errorBound, Function.comp_def, a, mul_zero, zero_div] using
    ((ht.const_mul (2 * ‖phase z‖)).div_const (1 - ‖nome z‖)).const_mul 2

def canStop (τ : ℂ) (n : ℕ) (ε : ℝ) : Prop :=
  ready (etaRun τ n) (etaRun (τ/2) n) (errorBound τ n) (errorBound (τ/2) n) ε

lemma eventually_stop {τ : ℂ} (hτ : 0 < τ.im) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, canStop τ n ε := by
  have hh := half_im_pos hτ
  have hp := run_limit hτ
  have hq := run_limit hh
  have hd := hp.fst_nhds.add hp.snd_nhds
  have hu := hq.fst_nhds.sub hq.snd_nhds
  have hv := hq.fst_nhds.add hq.snd_nhds
  have hr := bound_limit hτ
  have hs := bound_limit hh
  have hd0 : total (result τ) ≠ 0 := by
    rw [run_total hτ]
    exact ModularForm.eta_ne_zero hτ
  have huv : ((result (τ/2)).1 - (result (τ/2)).2) * total (result (τ/2)) ≠ 0 := by
    intro h
    have he := congrArg (fun t : ℂ × ℂ × ℂ => t.1 * t.2.1) (recover_eq hτ)
    simp only [recover, div_mul_div_comm, h, zero_div] at he
    exact nonzero_pair hτ he.symm
  let c : ℂ := Real.sqrt 2
  have hx := (hd.mul hd).const_mul c
  have hy := hu.mul hv
  have hr' := (hr.mul ((hd.norm.add hd.norm).add hr)).const_mul ‖c‖
  have hs' := hs.mul ((hu.norm.add hv.norm).add hs)
  simp only [zero_mul, mul_zero] at hr' hs'
  exact (quotient_eventually hu hd hs hr hd0 hε).and
    ((quotient_eventually hv hd hs hr hd0 hε).and
      (quotient_eventually hx hy hr' hs' huv hε))

lemma stop_accuracy {τ : ℂ} (hτ : 0 < τ.im) {ε : ℝ} (hε : 0 < ε)
    (n : ℕ) (hn : canStop τ n ε) :
    ‖recover (etaRun τ n) (etaRun (τ/2) n) -
      (weberF τ, weberF1 τ, weberF2 τ)‖ < ε := by
  rw [← recover_eq hτ]
  exact ready_accuracy (run_error hτ n) (run_error (half_im_pos hτ) n) hε hn

lemma recover_limit {τ : ℂ} (hτ : 0 < τ.im) :
    Tendsto (fun n => recover (etaRun τ n) (etaRun (τ/2) n)) atTop
      (𝓝 (weberF τ, weberF1 τ, weberF2 τ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_stop hτ hε] with n hn
  rw [dist_eq_norm]
  exact stop_accuracy hτ hε n hn

lemma evaluation_spec {τ : ℂ} (hτ : 0 < τ.im) (ε : ℝ) (hε : 0 < ε) :
    (∀ᶠ n in atTop, (evaluate τ n ε).isSome) ∧
    ∀ (n : ℕ) (v : ℂ × ℂ × ℂ), evaluate τ n ε = some v →
      ‖v - (weberF τ, weberF1 τ, weberF2 τ)‖ < ε := by
  constructor
  · filter_upwards [eventually_stop hτ hε] with n hn
    unfold canStop at hn
    simp only [evaluate, if_pos hn, Option.isSome_some]
  · intro n v hv
    unfold evaluate at hv
    dsimp only at hv
    split at hv
    · rename_i ht
      rw [← Option.some.inj hv]
      exact stop_accuracy hτ hε n ht
    · contradiction

end WeberComputation

open WeberComputation in
theorem OMA.solution : type_of% @OMA.S_mo_460424_c2.main := by
  constructor
  · intro z hz
    exact ⟨scalar z, result z, run_limit hz, run_total hz, run_error hz⟩
  · intro τ hτ
    have hh := half_im_pos hτ
    exact ⟨result τ, result (τ/2), run_limit hτ, run_limit hh,
      run_total hτ, run_total hh, recover_eq hτ, recover_limit hτ,
      evaluation_spec hτ⟩
