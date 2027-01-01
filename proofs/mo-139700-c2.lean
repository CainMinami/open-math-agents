import OMAStatements.S_mo_139700_c2
/-
# Proof sketch

Write `f(t) = (1 + cos t)^2 = 3/2 + 2 cos t + (1/2) cos 2t`, so `0 ≤ f ≤ 4`, `f` is even and
`2π`-periodic, and `f(t) < 4` for `0 < |t| < 2π`.

(⇐) At a constant point every term of `P` equals `f(0) = 4 ≥` the corresponding term at any
other point, so a constant point is a global, hence local, maximum.

(⇒) Lift to `ℝ^n`: the map `ℝ^n → T^n` is continuous, so a local maximum `θ` of `P` gives a
local maximum `y` (with `y_i` lifting `θ_i`) of `Q(y) = ∑_{i<j} f(y_i - y_j)`; it suffices to
show that all `y_i - y_j` lie in `2πℤ`.
1. Fourier form. Summing over all ordered pairs,
   `Q(y) = 3n²/4 - 2n + C₁² + S₁² + (C₂² + S₂²)/4` with `C₁ = ∑ cos y_i`, `S₁ = ∑ sin y_i`,
   `C₂ = ∑ cos 2y_i`, `S₂ = ∑ sin 2y_i`.
2. One coordinate at a time. With `Φ(x) = 2(C₁ cos x + S₁ sin x) + (C₂ cos 2x + S₂ sin 2x)/2`,
   replacing `y_k` by `x` changes `Q` by `Φ(x) - Φ(y_k) + 4 - f(x - y_k)`. Since this is `≤ 0`
   near `y_k` and `f(x - y_k) < 4` for `x ≠ y_k` near `y_k`, every `y_k` is a strict local
   maximum of the single `2π`-periodic function `Φ`.
3. A trigonometric polynomial of degree two has at most two strict local maxima per period.
   If `x₁ < x₂ < x₃ < x₁ + 2π` were strict local maxima of `Φ`, the minima of `Φ` on `[x₁, x₂]`
   and `[x₂, x₃]` would be interior local minima, so `Φ'` would vanish at five points of one
   period (Fermat). With `u = e^{ix}`, `2i u² Φ'(x)` is the value at `u` of a complex polynomial
   of degree at most four, which then has five distinct roots, so it is zero; hence all four
   coefficients vanish, `Φ` is constant, and it has no strict local maximum.
   Reducing the coordinates mod `2π` into `[y_i, y_i + 2π)`, this shows that the `y_k` fall
   into at most two classes mod `2π`.
4. Two classes are impossible. If the classes `A ∋ i` and `B ∋ j` are both present, move
   every coordinate of `B` by `t`. Pairs inside a class keep their difference, and each of the
   `N ≥ 1` mixed pairs changes from `f(δ)` to `f(δ - t)`, `δ = y_i - y_j`. So `f(δ - t) ≤ f(δ)`,
   hence `cos(δ - t) ≤ cos δ`, for small `t`. By Fermat `sin δ = 0`; `cos δ = 1` would put
   `δ` in `2πℤ`, and `cos δ = -1` fails because `cos(δ - t) = -cos t > -1` for small `t ≠ 0`.
   (At the anti-phase points the change is exactly `N (1 - cos t)^2 > 0`.)
So all coordinates are congruent mod `2π`, i.e. `θ_1 = ⋯ = θ_n` on the torus.

Prior work: the MO answer by Mahdi Khosravi gives the gradient and the critical points
`θ_i - θ_j ∈ πℤ`; the comment of Dima Pasechnik notes that every constant point is a global
maximum. The argument above (steps 2-4) is our own; no published treatment was found.
Proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA_mo_139700_c2_aux

open Real Filter Topology



noncomputable def f (t : ℝ) : ℝ := (1 + Real.cos t) ^ 2

noncomputable def Q {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), f (y i - y j)

lemma pair_sum {n : ℕ} (g : Fin n → Fin n → ℝ) (hg : ∀ i j, g i j = g j i) :
    ∑ i, ∑ j, g i j
      = 2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), g i j + ∑ i, g i i := by
  have h1 : ∀ i j, g i j = (if i < j then g i j else 0) + (if j < i then g i j else 0)
      + (if i = j then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.mpr h.le]
  have h2 : ∑ i, ∑ j, (if j < i then g i j else 0)
      = ∑ i, ∑ j, (if i < j then g i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hg]
  simp_rw [Finset.sum_filter]
  rw [show (∑ i, ∑ j, g i j) = ∑ i, ∑ j, ((if i < j then g i j else 0)
      + (if j < i then g i j else 0) + (if i = j then g i j else 0)) from
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j]
  simp only [Finset.sum_add_distrib, h2, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

lemma f_sub (a b : ℝ) : f (a - b) = 3 / 2 + 2 * (cos a * cos b + sin a * sin b)
    + (cos (2 * a) * cos (2 * b) + sin (2 * a) * sin (2 * b)) / 2 := by
  have h1 : cos (a - b) = cos a * cos b + sin a * sin b := Real.cos_sub a b
  have h2 : cos (2 * a - 2 * b) = cos (2 * a) * cos (2 * b) + sin (2 * a) * sin (2 * b) :=
    Real.cos_sub _ _
  have h3 : cos (2 * a - 2 * b) = 2 * cos (a - b) ^ 2 - 1 := by
    rw [show 2 * a - 2 * b = 2 * (a - b) by ring, Real.cos_two_mul]
  unfold f
  rw [← h1, ← h2, h3]; ring

lemma f_neg (t : ℝ) : f (-t) = f t := by simp [f]

lemma f_le (t : ℝ) : f t ≤ 4 := by
  unfold f
  have := Real.cos_le_one t; have := Real.neg_one_le_cos t
  nlinarith

lemma Q_eq {n : ℕ} (y : Fin n → ℝ) :
    Q y = 3 / 4 * (n : ℝ) ^ 2 - 2 * n + ((∑ i, cos (y i)) ^ 2 + (∑ i, sin (y i)) ^ 2)
      + ((∑ i, cos (2 * y i)) ^ 2 + (∑ i, sin (2 * y i)) ^ 2) / 4 := by
  have hps := pair_sum (fun i j => f (y i - y j)) (fun i j => by
    rw [← f_neg]; congr 1; ring)
  have hdiag : ∑ i : Fin n, f (y i - y i) = 4 * n := by simp [f]; ring
  have hfull : ∑ i : Fin n, ∑ j : Fin n, f (y i - y j)
      = 3 / 2 * (n : ℝ) ^ 2 + 2 * ((∑ i, cos (y i)) ^ 2 + (∑ i, sin (y i)) ^ 2)
        + ((∑ i, cos (2 * y i)) ^ 2 + (∑ i, sin (2 * y i)) ^ 2) / 2 := by
    have hn : (n : ℝ) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (1 : ℝ) := by simp [sq]
    rw [hn]
    simp only [sq]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [f_sub]; ring
  unfold Q
  linarith

lemma sum_update {n : ℕ} (h : ℝ → ℝ) (y : Fin n → ℝ) (k : Fin n) (x : ℝ) :
    ∑ i, h (Function.update y k x i) = ∑ i, h (y i) - h (y k) + h x := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp only [Function.update_self]
  rw [Finset.sum_congr rfl (fun i hi => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])]
  ring

/-- the one-variable function -/
noncomputable def Φ (a b c d : ℝ) (x : ℝ) : ℝ :=
  2 * (a * cos x + b * sin x) + (c * cos (2 * x) + d * sin (2 * x)) / 2

lemma Q_update {n : ℕ} (y : Fin n → ℝ) (k : Fin n) (x : ℝ) :
    Q (Function.update y k x) - Q y
      = Φ (∑ i, cos (y i)) (∑ i, sin (y i)) (∑ i, cos (2 * y i)) (∑ i, sin (2 * y i)) x
        - Φ (∑ i, cos (y i)) (∑ i, sin (y i)) (∑ i, cos (2 * y i)) (∑ i, sin (2 * y i)) (y k)
        + 4 - f (x - y k) := by
  rw [Q_eq, Q_eq, sum_update (fun t => cos t), sum_update (fun t => sin t),
    sum_update (fun t => cos (2 * t)), sum_update (fun t => sin (2 * t)), f_sub]
  unfold Φ
  have hA := Real.sin_sq_add_cos_sq x
  have hB := Real.sin_sq_add_cos_sq (y k)
  have hC := Real.sin_sq_add_cos_sq (2 * x)
  have hD := Real.sin_sq_add_cos_sq (2 * y k)
  linear_combination hA + hB + hC / 4 + hD / 4




def SMax (g : ℝ → ℝ) (a : ℝ) : Prop := ∃ ε > 0, ∀ x, x ≠ a → |x - a| < ε → g x < g a

lemma SMax.isLocalMax {g : ℝ → ℝ} {a : ℝ} (h : SMax g a) : IsLocalMax g a := by
  obtain ⟨ε, hε, h⟩ := h
  refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun x hx => ?_⟩
  by_cases hxa : x = a
  · rw [hxa]
  · exact (h x hxa (by rwa [Real.dist_eq] at hx)).le

lemma SMax.exists_right {g : ℝ → ℝ} {a b : ℝ} (h : SMax g a) (hab : a < b) :
    ∃ z, a < z ∧ z < b ∧ g z < g a := by
  obtain ⟨ε, hε, h⟩ := h
  have hm : 0 < min ε (b - a) := lt_min hε (by linarith)
  have h1 := min_le_left ε (b - a)
  have h2 := min_le_right ε (b - a)
  refine ⟨a + min ε (b - a) / 2, by linarith, by linarith, h _ (by intro h'; linarith) ?_⟩
  rw [abs_lt]; constructor <;> linarith

lemma SMax.exists_left {g : ℝ → ℝ} {a b : ℝ} (h : SMax g b) (hab : a < b) :
    ∃ z, a < z ∧ z < b ∧ g z < g b := by
  obtain ⟨ε, hε, h⟩ := h
  have hm : 0 < min ε (b - a) := lt_min hε (by linarith)
  have h1 := min_le_left ε (b - a)
  have h2 := min_le_right ε (b - a)
  refine ⟨b - min ε (b - a) / 2, by linarith, by linarith, h _ (by intro h'; linarith) ?_⟩
  rw [abs_lt]; constructor <;> linarith

lemma SMax.add_period {g : ℝ → ℝ} {a p : ℝ} (h : SMax g a) (hp : ∀ x, g (x + p) = g x) :
    SMax g (a + p) := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun x hx hxe => ?_⟩
  have e1 : g x = g (x - p) := by rw [← hp (x - p), sub_add_cancel]
  rw [e1, hp]
  exact h _ (by intro h'; apply hx; linarith) (by rw [show x - p - a = x - (a + p) by ring]; exact hxe)

lemma exists_min_between {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a < b)
    (ha : SMax g a) (hb : SMax g b) : ∃ m, a < m ∧ m < b ∧ IsLocalMin g m := by
  obtain ⟨z1, h1a, h1b, h1⟩ := ha.exists_right hab
  obtain ⟨z2, h2a, h2b, h2⟩ := hb.exists_left hab
  obtain ⟨m, hm, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hab.le) hg.continuousOn
  have hm1 : g m ≤ g z1 := hmin ⟨h1a.le, h1b.le⟩
  have hm2 : g m ≤ g z2 := hmin ⟨h2a.le, h2b.le⟩
  have hma : m ≠ a := by rintro rfl; linarith
  have hmb : m ≠ b := by rintro rfl; linarith
  have e1 : a < m := lt_of_le_of_ne hm.1 (Ne.symm hma)
  have e2 : m < b := lt_of_le_of_ne hm.2 hmb
  exact ⟨m, e1, e2, hmin.isLocalMin (Icc_mem_nhds e1 e2)⟩

noncomputable def dΦ (a b c d x : ℝ) : ℝ :=
  -2 * a * sin x + 2 * b * cos x - c * sin (2 * x) + d * cos (2 * x)

lemma hasDerivAt_Φ (a b c d x : ℝ) : HasDerivAt (Φ a b c d) (dΦ a b c d x) x := by
  have h1 := Real.hasDerivAt_cos x
  have h2 := Real.hasDerivAt_sin x
  have h3 := ((hasDerivAt_id' x).const_mul 2).cos
  have h4 := ((hasDerivAt_id' x).const_mul 2).sin
  have h := (((h1.const_mul a).add (h2.const_mul b)).const_mul 2).add
    (((h3.const_mul c).add (h4.const_mul d)).div_const 2)
  have e : dΦ a b c d x = 2 * (a * -sin x + b * cos x)
      + (c * (-sin (2 * x) * (2 * 1)) + d * (cos (2 * x) * (2 * 1))) / 2 := by
    unfold dΦ; ring
  rw [e]; exact h

lemma Φ_periodic (a b c d : ℝ) (k : ℤ) (x : ℝ) :
    Φ a b c d (x + k * (2 * π)) = Φ a b c d x := by
  unfold Φ
  have e : 2 * (x + k * (2 * π)) = 2 * x + ((2 * k : ℤ) : ℝ) * (2 * π) := by push_cast; ring
  rw [e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

lemma exp_ne {s t : ℝ} (h1 : s < t) (h2 : t < s + 2 * π) :
    Complex.exp (s * Complex.I) ≠ Complex.exp (t * Complex.I) := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hk' : s = t + k * (2 * π) := by
    have := congrArg Complex.im hk
    simpa using this
  have hpi := Real.pi_pos
  have hk1 : (k : ℝ) < 0 := by
    by_contra hc; push Not at hc; nlinarith
  have hk2 : (-1 : ℝ) < k := by
    by_contra hc; push Not at hc; nlinarith
  have e1 : k < 0 := by exact_mod_cast hk1
  have e2 : -1 < k := by exact_mod_cast hk2
  omega

lemma poly_id (α β γ δ c s : ℂ) (hcs : c ^ 2 + s ^ 2 = 1) :
    (γ + δ * Complex.I) * (c + s * Complex.I) ^ 4 + (α + β * Complex.I) * (c + s * Complex.I) ^ 3
      + (-α + β * Complex.I) * (c + s * Complex.I) + (-γ + δ * Complex.I)
    = 2 * Complex.I * (c + s * Complex.I) ^ 2
        * (α * s + β * c + γ * (2 * s * c) + δ * (c ^ 2 - s ^ 2)) := by
  linear_combination (Complex.I^3*δ*s^4 + Complex.I^2*β*s^3 + 4*Complex.I^2*c*δ*s^3 + Complex.I^2*γ*s^4 - Complex.I*α*s^3 + Complex.I*β*c*s^2
    + 4*Complex.I*c^2*δ*s^2 + Complex.I*δ*s^4 - α*c*s^2 - β*c^2*s - β*s^3 + β*s - 2*c^2*γ*s^2 - γ*s^4)
      * Complex.I_sq
    + (Complex.I*α*s - Complex.I*β*c - Complex.I*c^2*δ - Complex.I*δ*s^2 - Complex.I*δ + α*c + β*s + c^2*γ + γ*s^2 + γ) * hcs

open Polynomial in
lemma five_zeros (α β γ δ : ℝ) {x0 x1 x2 x3 x4 : ℝ} (h01 : x0 < x1) (h12 : x1 < x2)
    (h23 : x2 < x3) (h34 : x3 < x4) (h40 : x4 < x0 + 2 * π)
    (hz : ∀ t, (t = x0 ∨ t = x1 ∨ t = x2 ∨ t = x3 ∨ t = x4) →
      α * sin t + β * cos t + γ * sin (2 * t) + δ * cos (2 * t) = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0 := by
  set q : ℂ[X] := C ((γ : ℂ) + δ * Complex.I) * X ^ 4 + C ((α : ℂ) + β * Complex.I) * X ^ 3
      + C (-(α : ℂ) + β * Complex.I) * X + C (-(γ : ℂ) + δ * Complex.I) with hq
  let v : Fin 5 → ℝ := ![x0, x1, x2, x3, x4]
  have hv : StrictMono v := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> simp [v] <;> linarith
  have hv0 : ∀ i, x0 ≤ v i := fun i => by
    have := hv.monotone (Fin.zero_le i); simpa [v] using this
  have hv4 : ∀ i, v i ≤ x4 := fun i => by
    have := hv.monotone (Fin.le_last i); simpa [v] using this
  have hinj : Function.Injective (fun i => Complex.exp (v i * Complex.I)) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact exp_ne (hv h) (by linarith [hv0 i, hv4 j]) hij
    · exact exp_ne (hv h) (by linarith [hv0 j, hv4 i]) hij.symm
  have hq0 : q = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero q hinj
    · intro i
      have hzi := hz (v i) (by fin_cases i <;> simp [v])
      simp only [hq, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [poly_id]
      · rw [Real.sin_two_mul, Real.cos_two_mul'] at hzi
        have e : ((α : ℂ) * ↑(sin (v i)) + ↑β * ↑(cos (v i)) + ↑γ * (2 * ↑(sin (v i)) * ↑(cos (v i)))
            + ↑δ * (↑(cos (v i)) ^ 2 - ↑(sin (v i)) ^ 2))
            = ((α * sin (v i) + β * cos (v i) + γ * (2 * sin (v i) * cos (v i))
              + δ * (cos (v i) ^ 2 - sin (v i) ^ 2) : ℝ) : ℂ) := by push_cast; ring
        rw [e, hzi]; simp
      · exact_mod_cast Real.cos_sq_add_sin_sq (v i)
    · simp only [Fintype.card_fin]
      have : q.natDegree ≤ 4 := by rw [hq]; compute_degree
      omega
  have h4 := congrArg (Polynomial.coeff · 4) hq0
  have h3 := congrArg (Polynomial.coeff · 3) hq0
  simp only [hq, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h4 h3
  norm_num at h4 h3
  have a1 := congrArg Complex.re h4
  have a2 := congrArg Complex.im h4
  have a3 := congrArg Complex.re h3
  have a4 := congrArg Complex.im h3
  simp at a1 a2 a3 a4
  exact ⟨a3, a4, a1, a2⟩

lemma no_three (a b c d : ℝ) {x1 x2 x3 : ℝ} (h12 : x1 < x2) (h23 : x2 < x3)
    (h31 : x3 < x1 + 2 * π) (h1 : SMax (Φ a b c d) x1) (h2 : SMax (Φ a b c d) x2)
    (h3 : SMax (Φ a b c d) x3) : False := by
  have hc : Continuous (Φ a b c d) := by unfold Φ; fun_prop
  obtain ⟨m1, hm1a, hm1b, hm1⟩ := exists_min_between hc h12 h1 h2
  obtain ⟨m2, hm2a, hm2b, hm2⟩ := exists_min_between hc h23 h2 h3
  have z1 := h1.isLocalMax.hasDerivAt_eq_zero (hasDerivAt_Φ a b c d x1)
  have z2 := hm1.hasDerivAt_eq_zero (hasDerivAt_Φ a b c d m1)
  have z3 := h2.isLocalMax.hasDerivAt_eq_zero (hasDerivAt_Φ a b c d x2)
  have z4 := hm2.hasDerivAt_eq_zero (hasDerivAt_Φ a b c d m2)
  have z5 := h3.isLocalMax.hasDerivAt_eq_zero (hasDerivAt_Φ a b c d x3)
  obtain ⟨e1, e2, e3, e4⟩ := five_zeros (-2 * a) (2 * b) (-c) d hm1a hm1b hm2a hm2b
    (by linarith) (by
      rintro t (rfl | rfl | rfl | rfl | rfl) <;>
      · unfold dΦ at *; linarith)
  have ha : a = 0 := by linarith
  have hb : b = 0 := by linarith
  have hc' : c = 0 := by linarith
  obtain ⟨z, -, -, hz⟩ := h1.exists_right h12
  simp [Φ, ha, hb, hc', e4] at hz

def Cong (s t : ℝ) : Prop := ∃ k : ℤ, s - t = 2 * π * k

lemma cong_refl (s : ℝ) : Cong s s := ⟨0, by simp⟩

lemma cong_symm {s t : ℝ} (h : Cong s t) : Cong t s := by
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by push_cast; linarith⟩

lemma cong_sub {a b c d : ℝ} (h1 : Cong a b) (h2 : Cong c d) : Cong (a - c) (b - d) := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨k - m, by push_cast; linarith⟩

lemma f_add_cong {s s' : ℝ} (h : Cong s s') (u : ℝ) : f (s + u) = f (s' + u) := by
  obtain ⟨k, hk⟩ := h
  have e : s + u = (s' + u) + k * (2 * π) := by linarith
  rw [e]; unfold f; rw [Real.cos_add_int_mul_two_pi]

lemma f_lt_four {t : ℝ} (h0 : t ≠ 0) (h1 : |t| < 2 * π) : f t < 4 := by
  have hc : cos t ≠ 1 := by
    intro h; rw [abs_lt] at h1
    exact h0 ((Real.cos_eq_one_iff_of_lt_of_lt h1.1 h1.2).1 h)
  have h2 := Real.neg_one_le_cos t
  have hlt : cos t < 1 := lt_of_le_of_ne (Real.cos_le_one t) hc
  unfold f; nlinarith

lemma smax_of_localmax {n : ℕ} {y : Fin n → ℝ} (hy : IsLocalMax Q y) (k : Fin n) :
    SMax (Φ (∑ i, cos (y i)) (∑ i, sin (y i)) (∑ i, cos (2 * y i)) (∑ i, sin (2 * y i)))
      (y k) := by
  have h1 : IsLocalMax (Q ∘ Function.update y k) (y k) := by
    apply IsLocalMax.comp_continuous
    · rw [Function.update_eq_self]; exact hy
    · exact (continuous_const.update k continuous_id).continuousAt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min ε (2 * π), lt_min hε (by positivity), fun x hx hxe => ?_⟩
  have hxε : dist x (y k) < ε := by
    rw [Real.dist_eq]; exact lt_of_lt_of_le hxe (min_le_left _ _)
  have hle := hball hxε
  simp only [Function.comp, Function.update_eq_self] at hle
  have hu := Q_update y k x
  have hf := f_lt_four (sub_ne_zero.2 hx) (lt_of_lt_of_le hxe (min_le_right _ _))
  linarith

lemma reduce (a s : ℝ) : ∃ r, a ≤ r ∧ r < a + 2 * π ∧ ∃ m : ℤ, r = s + m * (2 * π) := by
  refine ⟨toIcoMod Real.two_pi_pos a s, (toIcoMod_mem_Ico _ a s).1,
    (toIcoMod_mem_Ico _ a s).2, -toIcoDiv Real.two_pi_pos a s, ?_⟩
  rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]; push_cast; ring

lemma no_three_classes {n : ℕ} {y : Fin n → ℝ} (hy : IsLocalMax Q y) (i j l : Fin n)
    (hij : ¬Cong (y i) (y j)) (hil : ¬Cong (y i) (y l)) (hjl : ¬Cong (y j) (y l)) : False := by
  have hS := smax_of_localmax hy
  set Ψ := Φ (∑ i, cos (y i)) (∑ i, sin (y i)) (∑ i, cos (2 * y i)) (∑ i, sin (2 * y i))
    with hΨ
  have hper : ∀ (k : Fin n) (m : ℤ), SMax Ψ (y k + m * (2 * π)) := fun k m =>
    (hS k).add_period (fun x => Φ_periodic _ _ _ _ m x)
  obtain ⟨b, hb1, hb2, mb, hb⟩ := reduce (y i) (y j)
  obtain ⟨c, hc1, hc2, mc, hc⟩ := reduce (y i) (y l)
  have hbS : SMax Ψ b := hb ▸ hper j mb
  have hcS : SMax Ψ c := hc ▸ hper l mc
  have hbi : b ≠ y i := by
    intro h; apply hij; exact ⟨mb, by linarith⟩
  have hci : c ≠ y i := by
    intro h; apply hil; exact ⟨mc, by linarith⟩
  have hbc : b ≠ c := by
    intro h; apply hjl; exact ⟨mc - mb, by push_cast; linarith⟩
  have hbi' : y i < b := lt_of_le_of_ne hb1 (Ne.symm hbi)
  have hci' : y i < c := lt_of_le_of_ne hc1 (Ne.symm hci)
  rcases lt_or_gt_of_ne hbc with h | h
  · exact no_three _ _ _ _ hbi' h hc2 (hS i) hbS hcS
  · exact no_three _ _ _ _ hci' h hb2 (hS i) hcS hbS

lemma cos_not_localmax {δ : ℝ} (hδ : ¬Cong δ 0) (h : ∀ᶠ t in 𝓝 (0 : ℝ), f (δ - t) ≤ f δ) :
    False := by
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), cos (δ - t) ≤ cos δ := by
    filter_upwards [h] with t ht
    unfold f at ht
    have := Real.neg_one_le_cos (δ - t)
    have := Real.neg_one_le_cos δ
    by_contra hcon; push Not at hcon
    nlinarith
  have hd : HasDerivAt (fun t => cos (δ - t)) (-sin (δ - 0) * -1) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_sub δ).cos
  have hz := IsLocalMax.hasDerivAt_eq_zero (f := fun t => cos (δ - t)) (by
    simpa [IsLocalMax, IsMaxFilter] using hc) hd
  have hs : sin δ = 0 := by simpa using hz
  have hcs := Real.sin_sq_add_cos_sq δ
  rw [hs] at hcs
  have hc1 : cos δ = 1 ∨ cos δ = -1 := by
    have : (cos δ - 1) * (cos δ + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases hc1 with h1 | h1
  · obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff δ).1 h1
    exact hδ ⟨m, by linarith⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hc
    set t := min ε 1 / 2 with ht
    have ht0 : 0 < t := by have := lt_min hε one_pos; positivity
    have ht1 : t < ε := by have := min_le_left ε 1; linarith
    have ht2 : t < 2 * π := by
      have := min_le_right ε 1; have := Real.pi_gt_three; linarith
    have hle := hball (show dist t 0 < ε by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact ht1)
    rw [Real.cos_sub, hs, h1] at hle
    have hct : cos t ≠ 1 := by
      intro hct
      have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) ht2).1 hct
      linarith
    have := Real.cos_le_one t
    have : cos t < 1 := lt_of_le_of_ne this hct
    linarith

lemma no_two_classes {n : ℕ} {y : Fin n → ℝ} (hy : IsLocalMax Q y) (i j : Fin n)
    (hij : ¬Cong (y i) (y j)) (hall : ∀ l, Cong (y l) (y i) ∨ Cong (y l) (y j)) : False := by
  classical
  set δ := y i - y j with hδ
  let e : Fin n → ℝ := fun l => if Cong (y l) (y j) then 1 else 0
  let w : ℝ → Fin n → ℝ := fun t l => y l + e l * t
  let ind : Fin n → Fin n → ℝ := fun p q =>
    if (Cong (y p) (y j) ↔ Cong (y q) (y j)) then 0 else 1
  have hpt : ∀ t p q, f (w t p - w t q) = f (y p - y q) + ind p q * (f (δ - t) - f δ) := by
    intro t p q
    by_cases hp : Cong (y p) (y j) <;> by_cases hq : Cong (y q) (y j)
    · simp [w, e, ind, hp, hq]
    · have hq' : Cong (y q) (y i) := (hall q).resolve_right hq
      have hc : Cong (y p - y q) (-δ) := by
        have := cong_sub hp hq'; rw [hδ]; convert this using 1; ring
      have e1 : w t p - w t q = (y p - y q) + t := by simp [w, e, hp, hq]; ring
      have e2 := f_add_cong hc t
      have e3 := f_add_cong hc 0
      simp only [add_zero] at e3
      rw [e1, e2, e3, show -δ + t = -(δ - t) by ring, f_neg, f_neg]
      simp [ind, hp, hq]
    · have hp' : Cong (y p) (y i) := (hall p).resolve_right hp
      have hc : Cong (y p - y q) δ := by
        have := cong_sub hp' hq; rw [hδ]; exact this
      have e1 : w t p - w t q = (y p - y q) + -t := by simp [w, e, hp, hq]; ring
      have e2 := f_add_cong hc (-t)
      have e3 := f_add_cong hc 0
      simp only [add_zero] at e3
      rw [e1, e2, e3, ← sub_eq_add_neg]
      simp [ind, hp, hq]
    · simp [w, e, ind, hp, hq]
  have hQ : ∀ t, Q (w t) = Q y + (∑ p : Fin n, ∑ q ∈ Finset.univ.filter (fun q => p < q),
      ind p q) * (f (δ - t) - f δ) := by
    intro t
    unfold Q
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_mul]
  have hind0 : ∀ p q, 0 ≤ ind p q := by
    intro p q; simp only [ind]; split_ifs <;> norm_num
  have hind1 : ind i j = 1 := by simp [ind, hij, cong_refl]
  have hind1' : ind j i = 1 := by simp [ind, hij, cong_refl]
  have hne : i ≠ j := by rintro rfl; exact hij (cong_refl _)
  have hN : 1 ≤ ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (fun q => p < q), ind p q := by
    have key : ∀ a b : Fin n, a < b → ind a b = 1 →
        1 ≤ ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (fun q => p < q), ind p q := by
      intro a b hab h1
      calc (1 : ℝ) = ind a b := h1.symm
        _ ≤ ∑ q ∈ Finset.univ.filter (fun q => a < q), ind a q :=
          Finset.single_le_sum (fun q _ => hind0 a q) (by simp [hab])
        _ ≤ _ := Finset.single_le_sum (f := fun p => ∑ q ∈ Finset.univ.filter (fun q => p < q),
            ind p q) (fun p _ => Finset.sum_nonneg fun q _ => hind0 p q) (Finset.mem_univ a)
    rcases lt_or_gt_of_ne hne with h | h
    · exact key i j h hind1
    · exact key j i h hind1'
  have hw0 : w 0 = y := by funext l; simp [w]
  have hloc : IsLocalMax (Q ∘ w) 0 := by
    apply IsLocalMax.comp_continuous
    · rw [hw0]; exact hy
    · apply Continuous.continuousAt
      exact continuous_pi fun l => continuous_const.add (continuous_const.mul continuous_id)
  have hfin : ∀ᶠ t in 𝓝 (0 : ℝ), f (δ - t) ≤ f δ := by
    filter_upwards [hloc] with t ht
    simp only [Function.comp, hQ, sub_zero] at ht
    by_contra hcon; push Not at hcon
    have : 0 < (∑ p : Fin n, ∑ q ∈ Finset.univ.filter (fun q => p < q), ind p q)
        * (f (δ - t) - f δ) := mul_pos (by linarith) (by linarith)
    linarith
  exact cos_not_localmax (δ := δ) (fun ⟨k, hk⟩ => hij ⟨k, by rw [hδ] at hk; linarith⟩) hfin

theorem real_main {n : ℕ} {y : Fin n → ℝ} (hy : IsLocalMax Q y) (i j : Fin n) :
    Cong (y i) (y j) := by
  by_contra hij
  by_cases h3 : ∃ l, ¬Cong (y l) (y i) ∧ ¬Cong (y l) (y j)
  · obtain ⟨l, hli, hlj⟩ := h3
    exact no_three_classes hy i j l hij (fun h => hli (cong_symm h)) (fun h => hlj (cong_symm h))
  · push Not at h3
    exact no_two_classes hy i j hij (fun l => by
      by_cases h : Cong (y l) (y i)
      · exact Or.inl h
      · exact Or.inr (h3 l h))

end OMA_mo_139700_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_139700_c2.main := by
  intro n θ
  open OMA_mo_139700_c2_aux in
  constructor
  · intro hθ i j
    set x : Fin n → ℝ := fun i => (θ i).toReal with hxdef
    have hx : (fun i => ((x i : ℝ) : Real.Angle)) = θ :=
      funext fun i => Real.Angle.coe_toReal (θ i)
    have hQ : (OMA.S_mo_139700_c2.P n ∘ fun (y : Fin n → ℝ) i => (y i : Real.Angle)) = Q := by
      funext y
      simp [OMA.S_mo_139700_c2.P, Q, f, ← Real.Angle.coe_sub, Real.Angle.cos_coe]
    have hloc : IsLocalMax Q x := by
      rw [← hQ]
      apply IsLocalMax.comp_continuous
      · rw [hx]; exact hθ
      · exact (continuous_pi fun i =>
          Real.Angle.continuous_coe.comp (continuous_apply i)).continuousAt
    obtain ⟨k, hk⟩ := real_main hloc i j
    rw [← Real.Angle.coe_toReal (θ i), ← Real.Angle.coe_toReal (θ j)]
    exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨k, hk⟩
  · intro hθ
    refine Filter.Eventually.of_forall fun θ' => ?_
    unfold OMA.S_mo_139700_c2.P
    apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
    rw [hθ i j, sub_self, ← Real.Angle.coe_zero, Real.Angle.cos_coe, Real.cos_zero,
      ← Real.Angle.coe_toReal (θ' i - θ' j), Real.Angle.cos_coe]
    nlinarith [Real.cos_le_one (θ' i - θ' j).toReal, Real.neg_one_le_cos (θ' i - θ' j).toReal]
