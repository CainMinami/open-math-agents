import OMAStatements.S_mo_482736_c2

open Filter Topology MeasureTheory
open OMA.S_mo_482736_c2

namespace W482736

/-- The value at `z` of the real polynomial with the coefficient vector `u`. -/
noncomputable def g (m : ℕ) (u : Fin (m + 1) → ℝ) (z : ℂ) : ℂ :=
  ∑ k : Fin (m + 1), (u k : ℂ) * z ^ (k : ℕ)

/-- The coefficient vectors whose polynomial has a root on the unit circle. -/
def Circ (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  {u | ∃ z : ℂ, ‖z‖ = 1 ∧ g m u z = 0}

/-- The half of the set in `diskProb` with a negative leading coefficient. -/
def Neg (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  {u | (∀ k, u k ∈ Set.Icc (-1 : ℝ) 1) ∧ u (Fin.last m) < 0 ∧ RootsInDisk m u}

/-- The unit cubes (scaled by `1 / M`) of the Pisot vectors in the box. -/
def Cells (m M : ℕ) : Set (Fin (m + 1) → ℝ) :=
  {u | (∀ k, |⌊(M : ℝ) * u k⌋| < (M : ℤ)) ∧ IsPisot m (fun k => ⌊(M : ℝ) * u k⌋)}

theorem disk_one_iff (u : Fin 2 → ℝ) : RootsInDisk 1 u ↔ |u 0| < |u 1| := by
  constructor
  · rintro ⟨hn, x, hx, hf⟩
    have h : (u 0 : ℂ) = -(u 1 : ℂ) * x 0 := by
      simpa [Fin.sum_univ_two, Fin.prod_univ_one, neg_mul, mul_neg] using hf 0
    have h' := congrArg norm h
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs] at h'
    rw [h']
    exact mul_lt_of_lt_one_right (abs_pos.mpr hn) (hx 0)
  · intro h
    have hn : u 1 ≠ 0 := abs_pos.mp ((abs_nonneg _).trans_lt h)
    refine ⟨hn, fun _ => - (u 0 : ℂ) / u 1, fun i => ?_, fun z => ?_⟩
    · simpa [norm_div, div_lt_one (abs_pos.mpr hn)] using (div_lt_one (abs_pos.mpr hn)).mpr h
    · have hn₁ : (u 1 : ℂ) ≠ 0 := by exact_mod_cast hn
      simp [Fin.sum_univ_two]
      field_simp
      ring

theorem c_real_pair (a b : ℝ) :
    |a| < 1 ∧ |b| < 1 ↔ |a * b| < 1 ∧ |a + b| < |1 + a * b| := by
  constructor
  · rintro ⟨ha, hb⟩
    have hp : |a * b| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hb.le).trans_lt ha
    refine ⟨hp, ?_⟩
    rw [abs_of_pos (show 0 < 1 + a * b by linarith [(abs_lt.mp hp).1]), abs_lt]
    rw [abs_lt] at ha hb
    constructor
    · nlinarith [mul_pos (show 0 < 1 + a by linarith) (show 0 < 1 + b by linarith)]
    · nlinarith [mul_pos (show 0 < 1 - a by linarith) (show 0 < 1 - b by linarith)]
  · rintro ⟨hp, hs⟩
    rw [abs_of_pos (show 0 < 1 + a * b by linarith [(abs_lt.mp hp).1]), abs_lt] at hs
    rw [abs_lt] at hp
    have h1 : 0 < (1 - a) * (1 - b) := by nlinarith
    have h2 : 0 < (1 + a) * (1 + b) := by nlinarith
    rw [abs_lt, abs_lt]
    rcases (mul_pos_iff.mp h1) with h | h <;> rcases (mul_pos_iff.mp h2) with k | k <;>
      constructor <;> constructor <;> nlinarith

theorem c_pair (x y : ℂ) (hs : (x + y).im = 0) (hp : (x * y).im = 0) :
    ‖x‖ < 1 ∧ ‖y‖ < 1 ↔ |(x * y).re| < 1 ∧ |(x + y).re| < |1 + (x * y).re| := by
  simp only [Complex.add_im, Complex.mul_im] at hs hp
  by_cases h : x.im = 0
  · have hy : y.im = 0 := by linarith
    have ex : x = (x.re : ℂ) := by apply Complex.ext <;> simp [h]
    have ey : y = (y.re : ℂ) := by apply Complex.ext <;> simp [hy]
    rw [ex, ey]
    simpa using c_real_pair x.re y.re
  have hy : y = starRingEnd ℂ x := by
    apply Complex.ext
    · simp only [Complex.conj_re]
      apply mul_left_cancel₀ h
      rw [show y.im = -x.im by linarith] at hp
      linarith
    · simp only [Complex.conj_im]
      linarith
  rw [hy, Complex.norm_conj, Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm]
  simp only [Complex.add_re, Complex.conj_re, abs_of_nonneg (sq_nonneg ‖x‖),
    abs_of_pos (show 0 < 1 + ‖x‖ ^ 2 by positivity)]
  have hr := Complex.abs_re_le_norm x
  have hn := norm_nonneg x
  rw [abs_le] at hr
  rw [abs_lt]
  constructor
  · rintro ⟨ha, _⟩
    refine ⟨by nlinarith, ?_, ?_⟩ <;> nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ha.ne)]
  · rintro ⟨ha, _⟩
    exact ⟨by nlinarith, by nlinarith⟩

theorem c_quad (u : Fin 3 → ℝ) (h : u 2 ≠ 0) (x y : ℂ) :
    (∀ z : ℂ, (u 0 : ℂ) + u 1 * z + u 2 * z ^ 2 = u 2 * ((z - x) * (z - y))) ↔
    x * y = (u 0 : ℂ) / u 2 ∧ x + y = -(u 1 : ℂ) / u 2 := by
  have hn : (u 2 : ℂ) ≠ 0 := by exact_mod_cast h
  constructor
  · intro hf
    have h0 := hf 0
    have h1 := hf 1
    constructor
    · rw [eq_div_iff hn]; linear_combination -h0
    · rw [eq_div_iff hn]; linear_combination h1 - h0
  · rintro ⟨hp, hs⟩ z
    rw [eq_div_iff hn] at hp hs
    linear_combination -hp + z * hs

theorem disk_two_iff (u : Fin 3 → ℝ) :
    RootsInDisk 2 u ↔ |u 0| < |u 2| ∧ |u 1| < |u 0 + u 2| := by
  have step (h : u 2 ≠ 0) (x y : ℂ) (hp : x * y = (u 0 : ℂ) / u 2)
      (hs : x + y = -(u 1 : ℂ) / u 2) :
      ‖x‖ < 1 ∧ ‖y‖ < 1 ↔ |u 0| < |u 2| ∧ |u 1| < |u 0 + u 2| := by
    rw [c_pair x y (by rw [hs]; simp) (by rw [hp]; simp), hp, hs]
    have he : 1 + u 0 / u 2 = (u 0 + u 2) / u 2 := by field_simp; ring
    simp only [← Complex.ofReal_div, ← Complex.ofReal_neg, Complex.ofReal_re, he, abs_div, abs_neg]
    rw [div_lt_one (abs_pos.mpr h), div_lt_div_iff_of_pos_right (abs_pos.mpr h)]
  constructor
  · rintro ⟨h, x, hx, hf⟩
    have e := (c_quad u h (x 0) (x 1)).mp (by simpa [Fin.sum_univ_succ, Fin.prod_univ_two, add_assoc] using hf)
    exact (step h _ _ e.1 e.2).mp ⟨hx 0, hx 1⟩
  · intro hu
    have h : u 2 ≠ 0 := abs_pos.mp ((abs_nonneg _).trans_lt hu.1)
    let s : ℂ := -(u 1 : ℂ) / u 2
    let p : ℂ := (u 0 : ℂ) / u 2
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ 2 - 4 * p) zero_lt_two
    let x := (s + r) / 2
    let y := (s - r) / 2
    have hp : x * y = p := by dsimp [x, y]; linear_combination -hr / 4
    have hs : x + y = s := by dsimp [x, y]; ring
    have hx := (step h x y hp hs).mpr hu
    refine ⟨h, ![x, y], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [hx]
    · simpa [Fin.sum_univ_succ, Fin.prod_univ_two, add_assoc] using (c_quad u h x y).mpr ⟨hp, hs⟩
section
open Polynomial

noncomputable def c_poly {m : ℕ} (u : Fin (m + 1) → ℝ) : ℂ[X] :=
  ∑ k : Fin (m + 1), C (u k : ℂ) * X ^ k.val

theorem c_coeff {m : ℕ} (u : Fin (m + 1) → ℝ) :
    (c_poly u).coeff m = (u (Fin.last m) : ℂ) := by
  rw [c_poly, finsetSum_coeff, Finset.sum_eq_single (Fin.last m)]
  · simp
  · intro k _ hk
    have h : k.val ≠ m := fun e => hk (Fin.ext e)
    simp [Ne.symm h]
  · simp

theorem c_degree {m : ℕ} (u : Fin (m + 1) → ℝ) (hn : u (Fin.last m) ≠ 0) :
    (c_poly u).natDegree = m := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [c_coeff]; exact_mod_cast hn))
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem c_lead {m : ℕ} (u : Fin (m + 1) → ℝ) (y : Fin m → ℂ) (c : ℂ)
    (h : ∀ z, g m u z = c * ∏ i, (z - y i)) : c = (u (Fin.last m) : ℂ) := by
  have e : c_poly u = C c * ∏ i, (X - C (y i)) := by
    apply Polynomial.funext
    intro z
    simpa [c_poly, g, eval_finsetSum, eval_prod] using h z
  let p := ∏ i, (X - C (y i))
  have hd : p.natDegree = m := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have hm : p.Monic := monic_prod_X_sub_C _ _
  rw [← c_coeff, e, coeff_C_mul]
  change c = c * p.coeff m
  rw [← hd, ← leadingCoeff, hm.leadingCoeff, mul_one]

noncomputable def c_val {m : ℕ} (a : Fin (m + 1) → ℤ) (z : ℂ) : ℂ :=
  z ^ (m + 1) + ∑ k : Fin (m + 1), (a k : ℂ) * z ^ k.val

theorem c_scale {m : ℕ} {u : Fin (m + 1) → ℝ} {a : ℕ → Fin (m + 1) → ℤ}
    (ha : Tendsto (fun (M : ℕ) (k : Fin (m + 1)) => (a M k : ℝ) / (M : ℝ)) atTop (𝓝 u))
    {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) {r : ℕ → ℂ} {z : ℂ} (hr : Tendsto r atTop (𝓝 z)) :
    Tendsto (fun n => c_val (a (f n)) (r n) / (f n : ℂ)) atTop (𝓝 (g m u z)) := by
  have h0 : Tendsto (fun n => (1 : ℂ) / f n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hf))
  have hs : Tendsto (fun n => ∑ k : Fin (m + 1), ((a (f n) k : ℂ) / f n) * r n ^ k.val)
      atTop (𝓝 (g m u z)) := by
    apply tendsto_finsetSum
    intro k _
    have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (((tendsto_pi_nhds.mp ha) k).comp hf)
    simpa using ht.mul (hr.pow k.val)
  have h := ((hr.pow (m + 1)).mul h0).add hs
  rw [mul_zero, zero_add] at h
  refine h.congr fun n => ?_
  simp [c_val, add_div, Finset.sum_div, div_mul_eq_mul_div]
  ring

theorem c_prod {m : ℕ} {x : ℕ → Fin m → ℂ} {y : Fin m → ℂ}
    (hx : Tendsto x atTop (𝓝 y)) (z : ℂ) :
    Tendsto (fun n => ∏ i, (z - x n i)) atTop (𝓝 (∏ i, (z - y i))) :=
  tendsto_finsetProd _ fun i _ => tendsto_const_nhds.sub ((tendsto_pi_nhds.mp hx) i)

theorem disk_of_pisot (m : ℕ) (u : Fin (m + 1) → ℝ) (a : ℕ → Fin (m + 1) → ℤ)
    (ha : Tendsto (fun (M : ℕ) (k : Fin (m + 1)) => (a M k : ℝ) / (M : ℝ)) atTop (𝓝 u))
    (hne : u (Fin.last m) ≠ 0) (hc : u ∉ Circ m)
    (hP : ∃ᶠ M in atTop, IsPisot m (a M)) :
    u (Fin.last m) < 0 ∧ RootsInDisk m u := by
  obtain ⟨f, hf, h⟩ := extraction_of_frequently_atTop hP
  choose t x ht hx hfac using h
  have hb : ∀ n, x n ∈ Metric.closedBall (0 : Fin m → ℂ) 1 := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (hx n i).le
  obtain ⟨y, hy, q, hq, hxy⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hy
  let F := f ∘ q
  have hF : Tendsto F atTop atTop := hf.tendsto_atTop.comp hq.tendsto_atTop
  have hp : ∏ i, ((2 : ℂ) - y i) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply sub_ne_zero.mpr
    intro e
    have hi := hy i
    rw [← e] at hi
    norm_num at hi
  let c := g m u 2 / ∏ i, (2 - y i)
  have h2 : Tendsto (fun n => (2 - (t (q n) : ℂ)) / (F n : ℂ)) atTop (𝓝 c) := by
    have hl := (c_scale ha hF (tendsto_const_nhds (x := (2 : ℂ)))).div (c_prod hxy 2) hp
    refine hl.congr' ?_
    filter_upwards [(c_prod hxy 2).eventually_ne hp] with n hn
    change c_val (a (f (q n))) 2 / (F n : ℂ) / (∏ i, (2 - x (q n) i)) = _
    change ∏ i, (2 - x (q n) i) ≠ 0 at hn
    rw [c_val, hfac (q n), div_right_comm, mul_div_cancel_right₀ _ hn]
  have hlim (z : ℂ) : Tendsto (fun n => (z - (t (q n) : ℂ)) / (F n : ℂ)) atTop (𝓝 c) := by
    have h0 : Tendsto (fun n => (1 : ℂ) / F n) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hF))
    have hl := h2.add (h0.const_mul (z - 2))
    rw [mul_zero, add_zero] at hl
    refine hl.congr fun n => ?_
    ring
  have hg (z : ℂ) : g m u z = c * ∏ i, (z - y i) := by
    apply tendsto_nhds_unique (c_scale ha hF (tendsto_const_nhds (x := z)))
    refine ((hlim z).mul (c_prod hxy z)).congr fun n => ?_
    change _ = c_val (a (f (q n))) z / (F n : ℂ)
    rw [c_val, hfac (q n), div_mul_eq_mul_div]
    rfl
  have he := c_lead u y c hg
  have hn : u (Fin.last m) ≤ 0 := by
    have hl := Complex.continuous_re.continuousAt.tendsto.comp h2
    rw [he, Complex.ofReal_re] at hl
    have h0 : Tendsto (fun n => (2 : ℝ) / F n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hF).const_mul 2
    apply le_of_tendsto_of_tendsto hl h0
    filter_upwards with n
    change ((2 - (t (q n) : ℂ)) / (F n : ℂ)).re ≤ _
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_sub,
      ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_le_div_of_nonneg_right (by linarith [ht (q n)]) (by positivity)
  refine ⟨lt_of_le_of_ne hn hne, hne, y, fun i => lt_of_le_of_ne (hy i) ?_, ?_⟩
  · intro hi
    apply hc
    refine ⟨y i, hi, ?_⟩
    rw [hg, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero]
  · simpa only [he, g] using hg

theorem c_fact {m : ℕ} (a : Fin (m + 1) → ℤ) (t : ℂ) (ht : c_val a t = 0) :
    ∃ x : Fin m → ℂ, ∀ z, c_val a z = (z - t) * ∏ i, (z - x i) := by
  let b : ℂ[X] := ∑ k : Fin (m + 1), C (a k : ℂ) * X ^ k.val
  let p := X ^ (m + 1) + b
  have he (z : ℂ) : p.eval z = c_val a z := by simp [p, b, c_val, eval_finsetSum]
  have hb : b.natDegree ≤ m := by
    apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hm : p.Monic := monic_X_pow_add ((degree_le_of_natDegree_le hb).trans_lt (by exact_mod_cast Nat.lt_succ_self m))
  have hd : p.natDegree = m + 1 := by
    unfold p
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega), natDegree_X_pow]
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot t by rw [IsRoot.def, he, ht])
  have hq0 : q ≠ 0 := by
    intro h
    exact hm.ne_zero (by rw [hq, h, mul_zero])
  have hqm : q.Monic := by
    rw [hq, Monic, leadingCoeff_mul, (monic_X_sub_C t).leadingCoeff, one_mul] at hm
    exact hm
  have hqd : q.natDegree = m := by
    rw [hq, natDegree_mul (X_sub_C_ne_zero t) hq0, natDegree_X_sub_C] at hd
    omega
  have hs : q.Splits := IsAlgClosed.splits _
  let L := q.roots.toList
  have hl : L.length = m := by simp [L, ← hs.natDegree_eq_card_roots, hqd]
  have ex : ∃ x : Fin m → ℂ, List.ofFn x = L := by
    rw [← hl]
    exact ⟨L.get, List.ofFn_get L⟩
  obtain ⟨x, hx⟩ := ex
  refine ⟨x, fun z => ?_⟩
  rw [← he, hq, eval_mul, eval_sub, eval_X, eval_C, hs.eval_eq_prod_roots_of_monic hqm]
  congr 1
  have hl' : (List.ofFn x : Multiset ℂ) = q.roots := by simp [hx, L]
  rw [← hl']
  simp [List.map_ofFn, List.prod_ofFn]

theorem c_escape {m : ℕ} {u : Fin (m + 1) → ℝ} {a : ℕ → Fin (m + 1) → ℤ}
    (ha : Tendsto (fun (M : ℕ) (k : Fin (m + 1)) => (a M k : ℝ) / (M : ℝ)) atTop (𝓝 u))
    (hu : RootsInDisk m u) {f : ℕ → ℕ} (hf : Tendsto f atTop atTop)
    (r : ℕ → ℂ) (hr : ∀ n, 1 ≤ ‖r n‖) (hz : ∀ n, c_val (a (f n)) (r n) = 0) :
    Tendsto (fun n => ‖r n‖) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  by_contra h
  have h' : ∃ᶠ n in atTop, r n ∈ Metric.closedBall (0 : ℂ) B := by
    have hb : ∃ᶠ n in atTop, ¬ B ≤ ‖r n‖ := by simpa [Filter.Frequently] using h
    apply hb.mono
    intro n hn
    simpa [Metric.mem_closedBall] using (lt_of_not_ge hn).le
  obtain ⟨z, _, q, hq, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq' h'
  have hz' : g m u z = 0 := by
    apply tendsto_nhds_unique (c_scale ha (hf.comp hq.tendsto_atTop) hlim)
    refine tendsto_const_nhds.congr fun n => ?_
    simp [hz]
  have h1 : 1 ≤ ‖z‖ := le_of_tendsto_of_tendsto tendsto_const_nhds hlim.norm (Eventually.of_forall fun n => hr (q n))
  obtain ⟨hn, x, hx, he⟩ := hu
  rw [g, he, mul_eq_zero] at hz'
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp (hz'.resolve_left (by exact_mod_cast hn))
  exact (hx i).not_ge ((sub_eq_zero.mp hi) ▸ h1)

theorem c_inv {r : ℕ → ℂ} (hr : Tendsto (fun n => ‖r n‖) atTop atTop) (z : ℂ) :
    Tendsto (fun n => z / r n - 1) atTop (𝓝 (-1)) := by
  have h := (tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp hr)).const_mul z
  simpa [Function.comp_def, div_eq_mul_inv] using h.sub_const 1

noncomputable def c_diff (m : ℕ) (p : ℂ → ℂ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1), ((-1 : ℤ) ^ (m - k) * m.choose k) • p k

theorem c_diff_poly (m : ℕ) (p : ℂ[X]) :
    c_diff m p.eval = ((fwdDiff 1)^[m] p.eval) 0 := by
  simp [c_diff, fwdDiff_iter_eq_sum_shift]

theorem c_diff_lim (m : ℕ) (v : ℕ → ℂ → ℂ) (g₀ : ℂ → ℂ)
    (hv : ∀ z, Tendsto (fun n => v n z) atTop (𝓝 (g₀ z))) :
    Tendsto (fun n => c_diff m (v n)) atTop (𝓝 (c_diff m g₀)) := by
  unfold c_diff
  apply tendsto_finsetSum
  intro k _
  exact (hv k).const_smul _

theorem c_diff_nonzero {m : ℕ} (u : Fin (m + 1) → ℝ) (hn : u (Fin.last m) ≠ 0) :
    c_diff m (g m u) ≠ 0 := by
  have h : g m u = (c_poly u).eval := by
    funext z
    simp [g, c_poly, eval_finsetSum]
  have hf := (c_poly u).fwdDiff_iter_degree_eq_factorial
  rw [c_degree u hn] at hf
  rw [h, c_diff_poly, hf]
  simp [Pi.smul_def, leadingCoeff, c_degree u hn, c_coeff, hn, Nat.factorial_ne_zero]

theorem c_diff_zero {m : ℕ} (x : Fin m → ℂ) (i : Fin m) (a : ℂ) :
    c_diff m (fun z => a * ∏ j ∈ Finset.univ.erase i, (z - x j)) = 0 := by
  let p : ℂ[X] := C a * ∏ j ∈ Finset.univ.erase i, (X - C (x j))
  have he : (fun z => a * ∏ j ∈ Finset.univ.erase i, (z - x j)) = p.eval := by
    funext z
    simp [p, eval_prod]
  have hd : p.natDegree < m := by
    refine (natDegree_C_mul_le _ _).trans_lt ?_
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
    have := i.isLt
    omega
  rw [he, c_diff_poly, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hd]
  rfl

theorem c_reverse {m : ℕ} (b : Fin (m + 1) → ℝ) (d : ℕ) (hd : m ≤ d)
    (s : ℝ) (hs : s ≠ 0) :
    ∑ k, b k * s ^ (d - k.val) = s ^ d * ∑ k, b k * (1 / s) ^ k.val := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [one_div, inv_pow, pow_sub₀ s hs (by omega : k.val ≤ d)]
  ring

theorem c_sign {m : ℕ} (u : Fin (m + 1) → ℝ) (hneg : u (Fin.last m) < 0)
    (hu : RootsInDisk m u) : ∑ k, u k < 0 := by
  let H := fun s : ℝ => ∑ k : Fin (m + 1), u k * s ^ (m - k.val)
  have h0 : H 0 = u (Fin.last m) := by
    unfold H
    rw [Finset.sum_eq_single (Fin.last m)]
    · simp
    · intro k _ hk
      have h : 0 < m - k.val := by
        have : k.val ≠ m := fun e => hk (Fin.ext e)
        omega
      rw [zero_pow h.ne', mul_zero]
    · simp
  have h1 : H 1 = ∑ k, u k := by simp [H]
  by_contra! hn
  obtain ⟨s, ⟨hs, hs'⟩, he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    (show ContinuousOn H _ from (by fun_prop)) (show 0 ∈ Set.Icc (H 0) (H 1) by
      rw [h0, h1]; exact ⟨hneg.le, hn⟩)
  have hs0 : s ≠ 0 := by
    intro e
    rw [e, h0] at he
    exact hneg.ne he
  have hp : 0 < s := lt_of_le_of_ne hs hs0.symm
  have hg : g m u (↑(1 / s : ℝ)) = 0 := by
    unfold H at he
    rw [c_reverse u m le_rfl s hs0, mul_eq_zero] at he
    have h := he.resolve_left (pow_ne_zero _ hs0)
    simpa [g] using congrArg Complex.ofReal h
  obtain ⟨hn', x, hx, hf⟩ := hu
  rw [g, hf, mul_eq_zero] at hg
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp (hg.resolve_left (by exact_mod_cast hn'))
  have h := hx i
  rw [← sub_eq_zero.mp hi, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  exact (one_le_div hp |>.mpr hs').not_gt h

theorem c_root {m : ℕ} (a : Fin (m + 1) → ℤ) (h : 1 + ∑ k, (a k : ℝ) < 0) :
    ∃ (t : ℝ) (x : Fin m → ℂ), 1 < t ∧ ∀ z, c_val a z = (z - (t : ℂ)) * ∏ i, (z - x i) := by
  let H := fun s : ℝ => 1 + ∑ k : Fin (m + 1), (a k : ℝ) * s ^ (m + 1 - k.val)
  have h0 : H 0 = 1 := by
    unfold H
    rw [Finset.sum_eq_zero, add_zero]
    intro k _
    rw [zero_pow (by omega : m + 1 - k.val ≠ 0), mul_zero]
  have h1 : H 1 = 1 + ∑ k, (a k : ℝ) := by simp [H]
  obtain ⟨s, ⟨hs, hs'⟩, he⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    (show ContinuousOn H _ from (by fun_prop)) (show 0 ∈ Set.Icc (H 1) (H 0) by
      rw [h0, h1]; exact ⟨h.le, zero_le_one⟩)
  have hs0 : s ≠ 0 := by
    intro e
    rw [e, h0] at he
    exact one_ne_zero he
  have hp : 0 < s := lt_of_le_of_ne hs hs0.symm
  have hs1 : s < 1 := lt_of_le_of_ne hs' (by intro e; rw [e, h1] at he; exact h.ne he)
  let t := 1 / s
  have hz : c_val a (t : ℂ) = 0 := by
    unfold H at he
    rw [c_reverse (fun k => (a k : ℝ)) (m + 1) (by omega) s hs0] at he
    have h' : t ^ (m + 1) + ∑ k, (a k : ℝ) * t ^ k.val = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero (m + 1) hs0)
      rw [mul_zero, mul_add, show s ^ (m + 1) * t ^ (m + 1) = 1 by
        rw [← mul_pow, show s * t = 1 by dsimp [t]; field_simp, one_pow]]
      exact he
    simpa [c_val] using congrArg Complex.ofReal h'
  obtain ⟨x, hx⟩ := c_fact a _ hz
  exact ⟨t, x, (one_lt_div hp).mpr hs1, hx⟩

theorem pisot_of_disk (m : ℕ) (u : Fin (m + 1) → ℝ) (a : ℕ → Fin (m + 1) → ℤ)
    (ha : Tendsto (fun (M : ℕ) (k : Fin (m + 1)) => (a M k : ℝ) / (M : ℝ)) atTop (𝓝 u))
    (hneg : u (Fin.last m) < 0) (hu : RootsInDisk m u) :
    ∀ᶠ M in atTop, IsPisot m (a M) := by
  have h1 : ∀ᶠ M in atTop, 1 + ∑ k, (a M k : ℝ) < 0 := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add
      (tendsto_finsetSum Finset.univ (fun k _ => (tendsto_pi_nhds.mp ha) k))
    rw [zero_add] at h
    filter_upwards [h.eventually (gt_mem_nhds (c_sign u hneg hu)), eventually_ge_atTop 1] with M hM hM'
    have hp : (0 : ℝ) < M := by exact_mod_cast hM'
    rw [← Finset.sum_div, ← add_div, div_lt_iff₀ hp, zero_mul] at hM
    exact hM
  by_contra h
  have hf : ∃ᶠ M in atTop, ¬ IsPisot m (a M) := by simpa [Filter.Frequently] using h
  obtain ⟨f, hf', h⟩ := extraction_of_frequently_atTop (hf.and_eventually h1)
  choose t x ht he using fun n => c_root (a (f n)) (h n).2
  have hi (n : ℕ) : ∃ i, 1 ≤ ‖x n i‖ := by
    by_contra! hn
    exact (h n).1 ⟨t n, x n, ht n, hn, he n⟩
  choose i hi using hi
  let r := fun n => x n (i n)
  let w := fun n => (t n : ℂ)
  have hw := c_escape ha hu hf'.tendsto_atTop w
    (fun n => by simpa [w, abs_of_pos (zero_lt_one.trans (ht n))] using (ht n).le)
    (fun n => by rw [he]; simp [w])
  have hr := c_escape ha hu hf'.tendsto_atTop r hi (fun n => by
    rw [he, Finset.prod_eq_zero (Finset.mem_univ (i n)) (show r n - x n (i n) = 0 by simp [r]), mul_zero])
  let v := fun (n : ℕ) (z : ℂ) => (w n * r n / (f n : ℂ)) *
    ∏ j ∈ Finset.univ.erase (i n), (z - x n j)
  have hv (z : ℂ) : Tendsto (fun n => v n z) atTop (𝓝 (g m u z)) := by
    have hl := (c_scale ha hf'.tendsto_atTop (tendsto_const_nhds (x := z))).div
      ((c_inv hw z).mul (c_inv hr z)) (by norm_num)
    rw [neg_one_mul, neg_neg, div_one] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_ne_of_tendsto_norm_atTop hw 0, eventually_ne_of_tendsto_norm_atTop hr 0,
      (c_inv hw z).eventually_ne (show (-1 : ℂ) ≠ 0 by norm_num), (c_inv hr z).eventually_ne (show (-1 : ℂ) ≠ 0 by norm_num)] with n hw' hr' h1 h2
    change c_val (a (f n)) z / (f n : ℂ) / ((z / w n - 1) * (z / r n - 1)) = _
    rw [he, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (i n))]
    change (z - w n) * ((z - r n) * _) / _ / _ = _
    rw [div_eq_iff (mul_ne_zero h1 h2)]
    have ew : z - w n = w n * (z / w n - 1) := by field_simp
    have er : z - r n = r n * (z / r n - 1) := by field_simp
    rw [ew, er]
    unfold v
    ring
  have hd := c_diff_lim m v (g m u) hv
  have hz : c_diff m (g m u) = 0 := by
    apply tendsto_nhds_unique hd
    refine tendsto_const_nhds.congr fun n => ?_
    exact (c_diff_zero (x n) (i n) _).symm
  exact c_diff_nonzero u hneg.ne hz

end

theorem isClosed_circ (m : ℕ) : IsClosed (Circ m) := by
  let S := Metric.sphere (0 : ℂ) 1
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let T := {p : S × (Fin (m + 1) → ℝ) | g m p.2 p.1.val = 0}
  have hT : IsClosed T := by
    apply isClosed_eq
    · unfold g
      fun_prop
    · exact continuous_const
  have e : Circ m = Prod.snd '' T := by
    ext u
    constructor
    · rintro ⟨z, hz, h⟩
      exact ⟨(⟨z, by simpa [S, Metric.mem_sphere, dist_zero_right] using hz⟩, u), h, rfl⟩
    · rintro ⟨⟨z, v⟩, h, rfl⟩
      exact ⟨z.val, by simpa only [S, Metric.mem_sphere, dist_zero_right] using z.property, h⟩
  rw [e]
  exact isClosedMap_snd_of_compactSpace T hT

open Polynomial in
theorem d_finite_values (m : ℕ) (hm : 1 ≤ m) (y : Fin (m + 1) → ℝ)
    (hy : y (Fin.last m) ≠ 0) :
    Set.Finite {t : ℝ | ∃ z : ℂ, ‖z‖ = 1 ∧ g m y z + t = 0} := by
  let Q : ℂ[X] := ∑ k : Fin (m + 1),
    (C (y k : ℂ) * X ^ (m + k.val) - C (y k : ℂ) * X ^ (m - k.val))
  have hQ : Q ≠ 0 := by
    have hc : Q.coeff (2 * m) = (y (Fin.last m) : ℂ) := by
      unfold Q
      rw [finsetSum_coeff, Finset.sum_eq_single (Fin.last m)]
      · rw [coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
        simp [Fin.val_last, show m ≠ 0 by omega, two_mul]
      · intro k _ hk
        have hlt : k.val < m := by
          have : k.val ≠ m := fun e => hk (Fin.ext e)
          omega
        rw [coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
        simp [show 2 * m ≠ m + k.val by omega, show 2 * m ≠ m - k.val by omega]
      · simp
    intro he
    rw [he, coeff_zero] at hc
    exact hy (by exact_mod_cast hc.symm)
  refine (Q.roots.toFinset.finite_toSet.image (fun z => -(g m y z).re)).subset ?_
  rintro t ⟨z, hz, he⟩
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hi : g m y z⁻¹ = g m y z := by
    have hh := congrArg (starRingEnd ℂ) he
    simp only [g, map_add, map_sum, map_mul, map_pow, Complex.conj_ofReal, map_zero] at hh
    rw [Complex.inv_eq_conj hz]
    exact add_right_cancel (hh.trans he.symm)
  refine ⟨z, ?_, ?_⟩
  · rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQ, IsRoot.def]
    calc
      Q.eval z = z ^ m * g m y z - z ^ m * g m y z⁻¹ := by
        simp only [Q, g, eval_finsetSum, eval_sub, eval_mul, eval_C, eval_pow, eval_X,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        have hk : k.val ≤ m := by omega
        rw [pow_add, inv_pow, pow_sub₀ z hz0 hk]
        ring
      _ = 0 := by rw [hi, sub_self]
  · have hr := congrArg Complex.re he
    simp at hr
    linarith

theorem ae_not_circ (m : ℕ) (hm : 1 ≤ m) : ∀ᵐ u : Fin (m + 1) → ℝ, u ∉ Circ m := by
  let L := LinearMap.toSpanSingleton ℝ (Fin (m + 1) → ℝ) (fun k : Fin (m + 1) => if k = 0 then (1 : ℝ) else 0)
  apply (ae_ae_add_linearMap_mem_iff L volume volume (isClosed_circ m).measurableSet.compl).mp
  filter_upwards [Measure.ae_eval_ne (μ := fun _ : Fin (m + 1) => (volume : Measure ℝ))
    (Fin.last m) 0] with y hy
  filter_upwards [(d_finite_values m hm y hy).countable.ae_notMem volume] with t ht
  rintro ⟨z, hz, h⟩
  apply ht
  refine ⟨z, hz, ?_⟩
  have e : g m (y + L t) z = g m y z + t := by
    simp [g, L, Pi.add_apply, Pi.smul_apply, add_mul, Finset.sum_add_distrib,
      mul_ite, apply_ite Complex.ofReal, ite_mul]
  exact e.symm.trans h

theorem measurableSet_disk (m : ℕ) : MeasurableSet {u : Fin (m + 1) → ℝ | RootsInDisk m u} := by
  let B := Metric.closedBall (0 : ℂ) 1
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let T := {p : (Fin m → B) × (Fin (m + 1) → ℝ) | ∀ z : ℂ,
    g m p.2 z = (p.2 (Fin.last m) : ℂ) * ∏ i, (z - (p.1 i).val)}
  have hT : IsClosed T := by
    rw [show T = ⋂ z : ℂ, {p : (Fin m → B) × (Fin (m + 1) → ℝ) |
      g m p.2 z = (p.2 (Fin.last m) : ℂ) * ∏ i, (z - (p.1 i).val)} by ext; simp [T]]
    apply isClosed_iInter
    intro z
    apply isClosed_eq
    · unfold g
      fun_prop
    · fun_prop
  have e : {u : Fin (m + 1) → ℝ | RootsInDisk m u} =
      {u | u (Fin.last m) ≠ 0} ∩ (Prod.snd '' T ∩ (Circ m)ᶜ) := by
    ext u
    constructor
    · rintro ⟨hu, x, hx, he⟩
      refine ⟨hu, ⟨⟨(fun i => ⟨x i, ?_⟩, u), he, rfl⟩, ?_⟩⟩
      · simpa [B, Metric.mem_closedBall, dist_zero_right] using (hx i).le
      · rintro ⟨z, hz, h⟩
        rw [g, he] at h
        have hn : (u (Fin.last m) : ℂ) ≠ 0 := by exact_mod_cast hu
        obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hn)
        rw [sub_eq_zero.mp hi] at hz
        exact (hx i).ne hz
    · rintro ⟨hu, ⟨⟨x, v⟩, he, rfl⟩, hc⟩
      refine ⟨hu, fun i => (x i).val, fun i => ?_, he⟩
      have hi : ‖(x i).val‖ ≤ 1 := by
        simpa only [B, Metric.mem_closedBall, dist_zero_right] using (x i).property
      refine lt_of_le_of_ne hi fun hz => hc ⟨_, hz, ?_⟩
      rw [he, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero]
  rw [e]
  exact ((measurable_pi_apply (Fin.last m)) (measurableSet_singleton (0 : ℝ)).compl).inter
    ((isClosedMap_snd_of_compactSpace T hT).measurableSet.inter (isClosed_circ m).measurableSet.compl)


theorem d_cell (m M : ℕ) (hM : 1 ≤ M) (a : Fin (m + 1) → ℤ) :
    (volume {u : Fin (m + 1) → ℝ | (fun k => ⌊(M : ℝ) * u k⌋) = a}).toReal =
      (1 / (M : ℝ)) ^ (m + 1) := by
  have hp : (0 : ℝ) < M := by exact_mod_cast hM
  let l := fun k => (a k : ℝ) / M
  let r := fun k => ((a k : ℝ) + 1) / M
  have e : {u : Fin (m + 1) → ℝ | (fun k => ⌊(M : ℝ) * u k⌋) = a} =
      Set.pi Set.univ fun k => Set.Ico (l k) (r k) := by
    ext u
    simp only [Set.mem_ofPred_eq, funext_iff, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Ico, l, r, div_le_iff₀ hp, lt_div_iff₀ hp, Int.floor_eq_iff, mul_comm (M : ℝ)]
  have h : l ≤ r := fun k => div_le_div_of_nonneg_right (by linarith) hp.le
  rw [e, Real.volume_pi_Ico_toReal h]
  simp [l, r, ← sub_div]

theorem count_eq (m M : ℕ) (hM : 1 ≤ M) :
    (Set.ncard {a : Fin (m + 1) → ℤ | (∀ k, |a k| < (M : ℤ)) ∧ IsPisot m a} : ℝ) =
      (volume (Cells m M)).toReal * (M : ℝ) ^ (m + 1) := by
  let S := {a : Fin (m + 1) → ℤ | (∀ k, |a k| < (M : ℤ)) ∧ IsPisot m a}
  have hS : S.Finite := by
    refine (Set.Finite.pi' (fun _ : Fin (m + 1) => Set.finite_Icc (-(M : ℤ)) (M : ℤ))).subset ?_
    intro a ha k
    exact ⟨(abs_lt.mp (ha.1 k)).1.le, (abs_lt.mp (ha.1 k)).2.le⟩
  let f := fun (u : Fin (m + 1) → ℝ) (k : Fin (m + 1)) => ⌊(M : ℝ) * u k⌋
  let A := fun a => f ⁻¹' {a}
  have hA : ∀ a, MeasurableSet (A a) := by
    have hf : Measurable f := measurable_pi_lambda _ fun k =>
      Int.measurable_floor.comp ((measurable_pi_apply k).const_mul _)
    exact fun a => hf (measurableSet_singleton a)
  have hd : Set.PairwiseDisjoint (↑hS.toFinset) A := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun u (hu : f u = a) (hv : f u = b) => hab (hu.symm.trans hv)
  have e : Cells m M = ⋃ a ∈ hS.toFinset, A a := by
    ext u
    simp [A, S, f, Cells]
  have hfin : ∀ a, volume (A a) ≠ ⊤ := by
    intro a
    have h := d_cell m M hM a
    change (volume (A a)).toReal = _ at h
    have hp : (0 : ℝ) < M := by exact_mod_cast hM
    intro he
    rw [he, ENNReal.toReal_top] at h
    exact (by positivity : 0 < (1 / (M : ℝ)) ^ (m + 1)).ne h
  change (S.ncard : ℝ) = _
  rw [e, measure_biUnion_finset hd (fun a _ => hA a),
    ENNReal.toReal_sum (fun a _ => hfin a), Set.ncard_eq_toFinset_card S hS]
  have hp : (0 : ℝ) < M := by exact_mod_cast hM
  have hv : ∀ a, (volume (A a)).toReal = (1 / (M : ℝ)) ^ (m + 1) := d_cell m M hM
  simp only [hv, Finset.sum_const, nsmul_eq_mul]
  rw [mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ hp.ne', one_pow, mul_one]


theorem d_neg_disk (m : ℕ) (u : Fin (m + 1) → ℝ) (hu : RootsInDisk m u) :
    RootsInDisk m (-u) := by
  obtain ⟨hn, x, hx, he⟩ := hu
  refine ⟨neg_ne_zero.mpr hn, x, hx, fun z => ?_⟩
  simp only [Pi.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib, he z]

theorem d_measurable_neg (m : ℕ) : MeasurableSet (Neg m) := by
  have h : MeasurableSet {u : Fin (m + 1) → ℝ | ∀ k, u k ∈ Set.Icc (-1 : ℝ) 1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurable_pi_apply k measurableSet_Icc
  exact h.inter ((measurableSet_lt (measurable_pi_apply _) measurable_const).inter
    (measurableSet_disk m))

theorem half (m : ℕ) :
    (volume {u : Fin (m + 1) → ℝ | (∀ k, u k ∈ Set.Icc (-1 : ℝ) 1) ∧ RootsInDisk m u}).toReal =
      2 * (volume (Neg m)).toReal := by
  have e : {u : Fin (m + 1) → ℝ | (∀ k, u k ∈ Set.Icc (-1 : ℝ) 1) ∧ RootsInDisk m u} =
      Neg m ∪ -(Neg m) := by
    ext u
    have hbox : ∀ v : Fin (m + 1) → ℝ, (∀ k, v k ∈ Set.Icc (-1 : ℝ) 1) →
        ∀ k, (-v) k ∈ Set.Icc (-1 : ℝ) 1 := by
      intro v hv k
      specialize hv k
      simp only [Set.mem_Icc, Pi.neg_apply] at hv ⊢
      constructor <;> linarith
    constructor
    · rintro ⟨hb, hd⟩
      rcases lt_or_gt_of_ne hd.1 with hl | hl
      · exact Or.inl ⟨hb, hl, hd⟩
      · exact Or.inr ⟨hbox u hb, neg_neg_of_pos hl, d_neg_disk m u hd⟩
    · rintro (⟨hb, _, hd⟩ | hu)
      · exact ⟨hb, hd⟩
      · have hv : -u ∈ Neg m := hu
        simpa only [Set.mem_ofPred_eq, neg_neg] using And.intro (hbox _ hv.1) (d_neg_disk m _ hv.2.2)
  have hd : Disjoint (Neg m) (-(Neg m)) := by
    apply Set.disjoint_left.mpr
    intro u hu hv
    have h : -u ∈ Neg m := hv
    exact (neg_lt_zero.mp h.2.1).not_gt hu.2.1
  rw [e, measure_union hd (d_measurable_neg m).neg, Measure.measure_neg, ← two_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat]

theorem d_slice (b : ℝ) (hb : |b| ≤ 1) :
    volume {p : ℝ × ℝ | -1 ≤ p.2 ∧ p.2 < 0 ∧ |p.1| < -p.2 ∧ |b| < |p.1 + p.2|} =
      ENNReal.ofReal ((1 - |b| / 2) ^ 2) := by
  let S := Set.Icc (-1 : ℝ) (-|b| / 2)
  let R := regionBetween (fun t : ℝ => t) (fun t => -t - |b|) S
  have hR : MeasurableSet R := measurableSet_regionBetween measurable_id
    (measurable_id.neg.sub measurable_const) measurableSet_Icc
  have e : {p : ℝ × ℝ | -1 ≤ p.2 ∧ p.2 < 0 ∧ |p.1| < -p.2 ∧ |b| < |p.1 + p.2|} =
      Prod.swap ⁻¹' R := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, R, S, regionBetween, Prod.fst_swap,
      Prod.snd_swap, Set.mem_Icc, Set.mem_Ioo]
    rw [abs_lt (a := p.1)]
    have h := abs_nonneg b
    constructor
    · rintro ⟨ha, _, ⟨hl, hu⟩, hval⟩
      rw [abs_of_neg (by linarith : p.1 + p.2 < 0)] at hval
      exact ⟨⟨ha, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨ha, _⟩, hl, hu⟩
      rw [abs_of_neg (by linarith : p.1 + p.2 < 0)]
      exact ⟨ha, by linarith, ⟨by linarith, by linarith⟩, by linarith⟩
  rw [e]
  change (volume.prod volume) (Prod.swap ⁻¹' R) = _
  rw [Measure.measurePreserving_swap.measure_preimage hR.nullMeasurableSet]
  have ih : IntegrableOn (fun t : ℝ => t) S volume :=
    continuous_id.continuousOn.integrableOn_compact isCompact_Icc
  have ih' : IntegrableOn (fun t : ℝ => -t - |b|) S volume :=
    (continuous_id.neg.sub continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  have hl : -1 ≤ -|b| / 2 := by linarith
  unfold R
  rw [volume_regionBetween_eq_integral ih ih' measurableSet_Icc
    (fun t ht => by change t ≤ -t - |b|; have := ht.2; linarith)]
  congr 1
  unfold S
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hl]
  simp only [Pi.sub_apply]
  calc
    _ = ∫ t in (-1 : ℝ)..(-|b| / 2), -2 * t - |b| := by
      apply intervalIntegral.integral_congr
      intro t _
      ring
    _ = _ := by
      have hmul : IntervalIntegrable (fun t : ℝ => -2 * t) volume (-1) (-|b| / 2) :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      have hconst : IntervalIntegrable (fun _ : ℝ => |b|) volume (-1) (-|b| / 2) :=
        continuous_const.intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hmul hconst,
        intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring

theorem vol_neg_one : (volume (Neg 1)).toReal = 1 := by
  let E := @MeasurableEquiv.finTwoArrow ℝ _
  have e : Neg 1 = E ⁻¹' {p : ℝ × ℝ | -1 ≤ p.2 ∧ p.2 < 0 ∧ |p.1| < -p.2 ∧ |(0 : ℝ)| < |p.1 + p.2|} := by
    ext u
    change ((∀ k, u k ∈ Set.Icc (-1 : ℝ) 1) ∧ u 1 < 0 ∧ RootsInDisk 1 u) ↔
      -1 ≤ u 1 ∧ u 1 < 0 ∧ |u 0| < -u 1 ∧ |(0 : ℝ)| < |u 0 + u 1|
    rw [disk_one_iff, Fin.forall_fin_two]
    simp only [Set.mem_Icc, abs_zero]
    constructor
    · rintro ⟨⟨_, hb⟩, h, h'⟩
      rw [abs_of_neg h] at h'
      exact ⟨hb.1, h, h', abs_pos.mpr (by linarith [(abs_lt.mp h').2])⟩
    · rintro ⟨hb, h, h', _⟩
      rw [abs_of_neg h]
      obtain ⟨hl, hu⟩ := abs_lt.mp h'
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨hb, by linarith⟩⟩, h, h'⟩
  rw [e, (volume_preserving_finTwoArrow ℝ).measure_preimage_emb E.measurableEmbedding,
    d_slice 0 (by norm_num)]
  norm_num


theorem d_integral : (∫ b in Set.Icc (-1 : ℝ) 1, (1 - |b| / 2) ^ 2) = 7 / 6 := by
  let f := fun b : ℝ => (1 - |b| / 2) ^ 2
  have hf : Continuous f := by unfold f; fun_prop
  have h : (∫ b in (0 : ℝ)..1, f b) = 7 / 12 := by
    calc
      _ = ∫ b in (0 : ℝ)..1, (1 - b / 2) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro b hb
        rw [Set.uIcc_of_le zero_le_one] at hb
        simp [f, abs_of_nonneg hb.1]
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_div (fun t : ℝ => t ^ 2) (by norm_num : (2 : ℝ) ≠ 0),
          integral_pow]
        norm_num
  have h' : (∫ b in (-1 : ℝ)..0, f b) = 7 / 12 := by
    have he := intervalIntegral.integral_comp_neg (a := 0) (b := 1) f
    simp only [neg_zero, f, abs_neg] at he
    exact he.symm.trans h
  change (∫ b in Set.Icc (-1 : ℝ) 1, f b) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-1) 0)
      (hf.intervalIntegrable 0 1), h', h]
  norm_num

theorem vol_neg_two : (volume (Neg 2)).toReal = 7 / 6 := by
  let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).trans
    (MeasurableEquiv.refl ℝ |>.prodCongr MeasurableEquiv.finTwoArrow)
  have hp : MeasurePreserving E volume volume :=
    (MeasurePreserving.id volume |>.prod (volume_preserving_finTwoArrow ℝ)).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 1)
  let T := {p : ℝ × ℝ × ℝ | p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ -1 ≤ p.2.2 ∧ p.2.2 < 0 ∧
    |p.2.1| < -p.2.2 ∧ |p.1| < |p.2.1 + p.2.2|}
  have hT : MeasurableSet T := by
    unfold T
    simp only [Set.ofPred_and]
    exact (measurable_fst measurableSet_Icc).inter
      ((measurableSet_le measurable_const (by fun_prop)).inter
        ((measurableSet_lt (by fun_prop) measurable_const).inter
          ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
            (measurableSet_lt (by fun_prop) (by fun_prop)))))
  have e : Neg 2 = E ⁻¹' T := by
    ext u
    change ((∀ k, u k ∈ Set.Icc (-1 : ℝ) 1) ∧ u 2 < 0 ∧ RootsInDisk 2 u) ↔
      u 1 ∈ Set.Icc (-1 : ℝ) 1 ∧ -1 ≤ u 2 ∧ u 2 < 0 ∧
        |u 0| < -u 2 ∧ |u 1| < |u 0 + u 2|
    rw [disk_two_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
    constructor
    · rintro ⟨⟨_, hb, hc⟩, h, h', h''⟩
      rw [abs_of_neg h] at h'
      exact ⟨hb, hc.1, h, h', h''⟩
    · rintro ⟨hb, hc, h, h', h''⟩
      rw [abs_of_neg h]
      obtain ⟨hl, hu⟩ := abs_lt.mp h'
      exact ⟨⟨⟨by linarith, by linarith⟩, hb, ⟨hc, h.le.trans zero_le_one⟩⟩, h, h', h''⟩
  rw [e, hp.measure_preimage hT.nullMeasurableSet]
  change ((volume : Measure ℝ).prod volume T).toReal = _
  rw [Measure.prod_apply hT]
  let f := fun b : ℝ => (1 - |b| / 2) ^ 2
  have he : (fun b => volume (Prod.mk b ⁻¹' T)) =
      (Set.Icc (-1 : ℝ) 1).indicator (fun b => ENNReal.ofReal (f b)) := by
    funext b
    by_cases hb : b ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hb]
      change volume {p : ℝ × ℝ | b ∈ Set.Icc (-1 : ℝ) 1 ∧ -1 ≤ p.2 ∧ p.2 < 0 ∧
        |p.1| < -p.2 ∧ |b| < |p.1 + p.2|} = _
      simp only [hb, true_and]
      exact d_slice b (abs_le.mpr hb)
    · rw [Set.indicator_of_notMem hb]
      have hs : Prod.mk b ⁻¹' T = ∅ := by
        ext p
        exact iff_of_false (fun h => hb h.1) (Set.notMem_empty p)
      rw [hs, measure_empty]
  rw [he, lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal
      (show IntegrableOn f (Set.Icc (-1 : ℝ) 1) volume from
        (show Continuous f by unfold f; fun_prop).continuousOn.integrableOn_compact isCompact_Icc)
      (Eventually.of_forall fun b => sq_nonneg _)]
  unfold f
  rw [d_integral, ENNReal.toReal_ofReal (by norm_num)]

theorem tendsto_floor_div (m : ℕ) (u : Fin (m + 1) → ℝ) :
    Tendsto (fun (M : ℕ) (k : Fin (m + 1)) => ((⌊(M : ℝ) * u k⌋ : ℤ) : ℝ) / (M : ℝ)) atTop (𝓝 u) := by
  rw [tendsto_pi_nhds]
  intro k
  have h1 : Tendsto (fun M : ℕ => u k - 1 / (M : ℝ)) atTop (𝓝 (u k)) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    rw [le_div_iff₀ hM', sub_mul, one_div, inv_mul_cancel₀ hM'.ne']
    have := Int.sub_one_lt_floor ((M : ℝ) * u k)
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    rw [div_le_iff₀ hM']
    have := Int.floor_le ((M : ℝ) * u k)
    nlinarith

theorem measurableSet_cells (m M : ℕ) : MeasurableSet (Cells m M) := by
  have hf : Measurable (fun (u : Fin (m + 1) → ℝ) (k : Fin (m + 1)) => ⌊(M : ℝ) * u k⌋) :=
    measurable_pi_lambda _ fun k => Int.measurable_floor.comp ((measurable_pi_apply k).const_mul _)
  exact hf (Set.to_countable {a : Fin (m + 1) → ℤ | (∀ k, |a k| < (M : ℤ)) ∧ IsPisot m a}).measurableSet

theorem measurableSet_neg (m : ℕ) : MeasurableSet (Neg m) := by
  have h1 : MeasurableSet {u : Fin (m + 1) → ℝ | ∀ k, u k ∈ Set.Icc (-1 : ℝ) 1} := by
    have : {u : Fin (m + 1) → ℝ | ∀ k, u k ∈ Set.Icc (-1 : ℝ) 1} =
        ⋂ k, (fun u : Fin (m + 1) → ℝ => u k) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
      ext u; simp
    rw [this]
    exact MeasurableSet.iInter fun k => measurable_pi_apply k measurableSet_Icc
  have h2 : MeasurableSet {u : Fin (m + 1) → ℝ | u (Fin.last m) < 0} :=
    measurableSet_lt (measurable_pi_apply _) measurable_const
  exact h1.inter (h2.inter (measurableSet_disk m))

theorem cells_subset (m M : ℕ) (hM : 1 ≤ M) :
    Cells m M ⊆ Set.pi Set.univ fun _ : Fin (m + 1) => Set.Icc (-1 : ℝ) 1 := by
  intro u hu k _
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h := abs_lt.mp (hu.1 k)
  have h1 : (-(M : ℝ)) < (⌊(M : ℝ) * u k⌋ : ℤ) := by exact_mod_cast h.1
  have h2 : ((⌊(M : ℝ) * u k⌋ : ℤ) : ℝ) + 1 ≤ M := by exact_mod_cast h.2
  have h3 := Int.floor_le ((M : ℝ) * u k)
  have h4 := Int.lt_floor_add_one ((M : ℝ) * u k)
  constructor <;> nlinarith

theorem ae_iff (m : ℕ) (hm : 1 ≤ m) :
    ∀ᵐ u : Fin (m + 1) → ℝ, ∀ᶠ M : ℕ in atTop, u ∈ Cells m M ↔ u ∈ Neg m := by
  have h1 : ∀ᵐ u : Fin (m + 1) → ℝ, ∀ k, u k ≠ 1 ∧ u k ≠ -1 := by
    rw [ae_all_iff]
    intro k
    have e1 := Measure.ae_eval_ne (μ := fun _ : Fin (m + 1) => (volume : Measure ℝ)) k 1
    have e2 := Measure.ae_eval_ne (μ := fun _ : Fin (m + 1) => (volume : Measure ℝ)) k (-1)
    filter_upwards [e1, e2] with u h h' using ⟨h, h'⟩
  have h2 : ∀ᵐ u : Fin (m + 1) → ℝ, u (Fin.last m) ≠ 0 :=
    Measure.ae_eval_ne (μ := fun _ : Fin (m + 1) => (volume : Measure ℝ)) (Fin.last m) 0
  filter_upwards [h1, h2, ae_not_circ m hm] with u h1 h2 h3
  have ht := tendsto_floor_div m u
  by_cases hu : u ∈ Neg m
  · have hP := pisot_of_disk m u _ ht hu.2.1 hu.2.2
    have hb : ∀ᶠ M : ℕ in atTop, ∀ k, |⌊(M : ℝ) * u k⌋| < (M : ℤ) := by
      rw [eventually_all]
      intro k
      have hk := (tendsto_pi_nhds.mp ht) k
      have hlt : u k < 1 := lt_of_le_of_ne (hu.1 k).2 (h1 k).1
      have hgt : -1 < u k := lt_of_le_of_ne (hu.1 k).1 (Ne.symm (h1 k).2)
      filter_upwards [hk.eventually (gt_mem_nhds hlt), hk.eventually (lt_mem_nhds hgt),
        eventually_ge_atTop 1] with M a1 a2 hM
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM
      rw [div_lt_one hM'] at a1
      rw [lt_div_iff₀ hM'] at a2
      rw [abs_lt]
      constructor
      · have : (-(M : ℝ)) < (⌊(M : ℝ) * u k⌋ : ℤ) := by linarith
        exact_mod_cast this
      · exact_mod_cast a1
    filter_upwards [hP, hb] with M a1 a2
    exact iff_of_true ⟨a2, a1⟩ hu
  · suffices h : ∀ᶠ M : ℕ in atTop, u ∉ Cells m M by
      filter_upwards [h] with M hM using iff_of_false hM hu
    by_contra hcon
    have hf : ∃ᶠ M : ℕ in atTop, u ∈ Cells m M := by
      simpa [Filter.Frequently] using hcon
    apply hu
    refine ⟨fun k => ?_, disk_of_pisot m u _ ht h2 h3 (hf.mono fun M hM => hM.2)⟩
    have hk := (tendsto_pi_nhds.mp ht) k
    refine isClosed_Icc.mem_of_frequently_of_tendsto ?_ hk
    refine (hf.and_eventually (eventually_ge_atTop 1)).mono ?_
    rintro M ⟨hM, h1M⟩
    have hM' : (0 : ℝ) < M := by exact_mod_cast h1M
    have h := abs_lt.mp (hM.1 k)
    have a1 : (-(M : ℝ)) < (⌊(M : ℝ) * u k⌋ : ℤ) := by exact_mod_cast h.1
    have a2 : ((⌊(M : ℝ) * u k⌋ : ℤ) : ℝ) < M := by exact_mod_cast h.2
    constructor
    · rw [le_div_iff₀ hM']; linarith
    · rw [div_le_one hM']; exact a2.le

theorem clause_one (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (pisotRatio m) atTop (𝓝 (diskProb m / 2)) := by
  have hB : volume (Set.pi Set.univ fun _ : Fin (m + 1) => Set.Icc (-1 : ℝ) 1) ≠ ⊤ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne
  have hv : Tendsto (fun M => volume (Cells m M)) atTop (𝓝 (volume (Neg m))) :=
    tendsto_measure_of_ae_tendsto_indicator atTop (measurableSet_neg m) (measurableSet_cells m)
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc) hB
      ((eventually_ge_atTop 1).mono fun M hM => cells_subset m M hM) (ae_iff m hm)
  have hN : volume (Neg m) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hB (measure_mono ?_)
    intro u hu k _
    exact hu.1 k
  have hv' := (ENNReal.tendsto_toReal hN).comp hv
  have hq : Tendsto (fun M : ℕ => ((M : ℝ) / (2 * (M : ℝ) - 1)) ^ (m + 1)) atTop
      (𝓝 ((1 / 2 : ℝ) ^ (m + 1))) := by
    refine Tendsto.pow ?_ _
    have h0 : Tendsto (fun M : ℕ => 1 / (2 - 1 / (M : ℝ))) atTop (𝓝 (1 / (2 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))) (by norm_num)
    rw [sub_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h2 : (2 * (M : ℝ) - 1) ≠ 0 := by linarith
    have h3 : (2 - 1 / (M : ℝ)) ≠ 0 := by
      have : 1 / (M : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hM'
      linarith
    have h4 : (M : ℝ) ≠ 0 := by linarith
    field_simp
  have key := hv'.mul hq
  have e : (volume (Neg m)).toReal * (1 / 2 : ℝ) ^ (m + 1) = diskProb m / 2 := by
    rw [diskProb, half m, one_div, inv_pow]
    field_simp
  rw [e] at key
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  simp only [Function.comp_apply, pisotRatio]
  rw [count_eq m M hM, div_pow]
  ring

theorem diskProb_one : diskProb 1 = 1 / 2 := by
  rw [diskProb, half 1, vol_neg_one]; norm_num

theorem diskProb_two : diskProb 2 = 7 / 24 := by
  rw [diskProb, half 2, vol_neg_two]; norm_num

end W482736

theorem OMA.solution : type_of% @OMA.S_mo_482736_c2.main := by
  refine ⟨W482736.clause_one, W482736.diskProb_one, W482736.diskProb_two, ?_⟩
  have h := W482736.clause_one 2 (by norm_num)
  rw [W482736.diskProb_two] at h
  norm_num at h
  exact h
