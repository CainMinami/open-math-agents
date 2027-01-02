import OMAStatements.S_mo_280797
import Mathlib

-- Credit: @MonMothma1ABY
-- Source: https://mathoverflow.net/a/391606 (Anton Petrunin, the published proof of the theorem)
-- Source: https://arxiv.org/abs/1304.0292 (Petrunin, Semiconcave functions in Alexandrov geometry, for H1 and the definitions)
-- Source: https://arxiv.org/abs/2607.12842 (Kapovitch, Lebedeva, Petrunin, for the doubling theorem H2 and for H3)

/-!
The theorem is reduced to three statements about a single Alexandrov space. No convergence is left in them.

* `H1`: a semiconcave function on a space without boundary is flat to first order at a minimum point.
* `H2`: Perelman's doubling theorem, as a comparison inequality.
* `H3`: the doubling has no boundary.

What is proved here. Let `c` be a geodesic of `X`, or the projection of a geodesic of its doubling, and let
`z = c t`. On `Y i` minimise `f i + K log cosh dist z_i`. This function is semiconcave in the sense of the
problem, because `log cosh dist` is `1`-concave on `Y i` and on its doubling. `H1`, used on the doubling if
there is boundary, gives a first-order condition at the minimum. That condition passes to the limit,
collapsing or not. Comparison along `c` makes all terms of size `K` cancel, and `K → ∞` gives
`f (c (t - s)) + f (c (t + s)) ≤ 2 f (c t) + lam s ^ 2`. Boundary and interior are treated alike, and no
uniqueness of geodesics is used. The file also proves that the doubling is a proper geodesic metric space of
the same dimension, and that the hypotheses may be stated in `Type`.
-/

namespace OMA.R_mo_280797_R1

open Filter Topology OMA.S_mo_280797

/-- **Minimum principle, without boundary.** On an Alexandrov space without boundary, a Lipschitz
function that is `μ`-concave along geodesics is flat to first order at a minimum point, so it grows at
most quadratically from there. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Type) [MetricSpace A] (μ : ℝ) (F : A → ℝ) (v : A),
    IsAlexandrov n A → (∀ x : A, ¬ IsBoundaryPoint n A dist x) →
    (∃ K : NNReal, LipschitzWith K F) → ConcaveAlongGeodesics (dist : A → A → ℝ) μ F →
    (∀ u : A, F v ≤ F u) → ∀ u : A, F u ≤ F v + μ * dist v u ^ 2 / 2

/-- **Perelman's doubling theorem.** The doubling of an Alexandrov space along its boundary satisfies
the same triangle comparison. -/
def H2 : Prop :=
  ∀ (n : ℕ) (A : Type) [MetricSpace A], IsAlexandrov n A →
    {x : A | IsBoundaryPoint n A dist x}.Nonempty →
    ∀ (P : A × Bool) (L : ℝ) (Γ : ℝ → A × Bool), 0 ≤ L →
      IsGeod (doubleDist {x : A | IsBoundaryPoint n A dist x}) L Γ → ∀ t ∈ Set.Icc (0 : ℝ) L,
        Real.cosh (doubleDist {x : A | IsBoundaryPoint n A dist x} P (Γ 0)) * Real.sinh (L - t) +
            Real.cosh (doubleDist {x : A | IsBoundaryPoint n A dist x} P (Γ L)) * Real.sinh t ≤
          Real.cosh (doubleDist {x : A | IsBoundaryPoint n A dist x} P (Γ t)) * Real.sinh L

/-- **The doubling has no boundary.** If the metric space `W` obtained by doubling `A` along its
boundary is an Alexandrov space, then `W` has no boundary points. -/
def H3 : Prop :=
  ∀ (n : ℕ) (A W : Type) [MetricSpace A] [MetricSpace W] (π : A × Bool → W),
    IsAlexandrov n A → IsAlexandrov n W → {x : A | IsBoundaryPoint n A dist x}.Nonempty →
    Function.Surjective π →
    (∀ a b, dist (π a) (π b) = doubleDist {x : A | IsBoundaryPoint n A dist x} a b) →
    ∀ w : W, ¬ IsBoundaryPoint n W dist w

universe u v

/-! ### Real analysis -/

/-- A continuous function that satisfies the midpoint inequality at every interior point for all
sufficiently small steps is concave. -/
lemma concaveOn_of_local_midpoint {g : ℝ → ℝ} {L : ℝ} (hc : ContinuousOn g (Set.Icc 0 L))
    (hloc : ∀ t ∈ Set.Ioo 0 L, ∃ s0 > 0, ∀ s ∈ Set.Ioo 0 s0, g (t - s) + g (t + s) ≤ 2 * g t) :
    ConcaveOn ℝ (Set.Icc 0 L) g := by
  refine LinearOrder.concaveOn_of_lt (convex_Icc 0 L) ?_
  intro x hx y hy hxy a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  simp only [smul_eq_mul]
  by_contra hlt
  push Not at hlt
  have hyx : 0 < y - x := sub_pos.2 hxy
  set w : ℝ := (1 - b) * x + b * y with hw
  have hwx : w - x = b * (y - x) := by rw [hw]; ring
  have hyw : y - w = (1 - b) * (y - x) := by rw [hw]; ring
  have hP : 0 < (w - x) * (y - w) := by rw [hwx, hyw]; positivity
  set D : ℝ := (1 - b) * g x + b * g y - g w with hD
  have hD0 : 0 < D := by linarith
  set η : ℝ := D / (2 * ((w - x) * (y - w))) with hη
  have hη0 : 0 < η := by positivity
  set m : ℝ := (g y - g x) / (y - x) with hm
  set k : ℝ → ℝ := fun t => g t - g x - m * (t - x) + η * ((t - x) * (y - t)) with hk
  have hkx : k x = 0 := by simp [hk]
  have hky : k y = 0 := by
    have : m * (y - x) = g y - g x := by rw [hm]; field_simp
    simp only [hk, this]; ring
  have hkw : k w < 0 := by
    have h1 : m * (w - x) = b * (g y - g x) := by rw [hwx, hm]; field_simp
    have aux : ∀ P : ℝ, 0 < P → D / (2 * P) * P = D / 2 := by
      intro P hP'
      field_simp
    have h2 : η * ((w - x) * (y - w)) = D / 2 := by rw [hη]; exact aux _ hP
    simp only [hk, h1, h2]
    linarith
  have hsub : Set.Icc x y ⊆ Set.Icc 0 L := Set.Icc_subset_Icc hx.1 hy.2
  have hkc : ContinuousOn k (Set.Icc x y) :=
    (((hc.mono hsub).sub continuousOn_const).sub (Continuous.continuousOn (by fun_prop))).add
      (Continuous.continuousOn (by fun_prop))
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hxy.le) hkc
  have hmin' : ∀ r ∈ Set.Icc x y, k t ≤ k r := fun r hr => hmin hr
  have hwI : w ∈ Set.Icc x y := by
    constructor
    · have : 0 ≤ b * (y - x) := by positivity
      linarith
    · have : 0 ≤ (1 - b) * (y - x) := by positivity
      linarith
  have hkt : k t < 0 := (hmin' w hwI).trans_lt hkw
  have htx : x < t := lt_of_le_of_ne ht.1 (by rintro rfl; linarith)
  have hty : t < y := lt_of_le_of_ne ht.2 (by rintro rfl; linarith)
  obtain ⟨s0, hs0, hs⟩ := hloc t ⟨hx.1.trans_lt htx, hty.trans_le hy.2⟩
  set s : ℝ := min (s0 / 2) (min (t - x) (y - t)) with hsdef
  have hspos : 0 < s := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hs1 : s ≤ s0 / 2 := min_le_left _ _
  have hs2 : s ≤ t - x := (min_le_right _ _).trans (min_le_left _ _)
  have hs3 : s ≤ y - t := (min_le_right _ _).trans (min_le_right _ _)
  have h1 := hs s ⟨hspos, by linarith⟩
  have h2 := hmin' (t - s) ⟨by linarith, by linarith⟩
  have h3 := hmin' (t + s) ⟨by linarith, by linarith⟩
  have h4 : 0 < η * s ^ 2 := by positivity
  simp only [hk] at h2 h3
  nlinarith [h1, h2, h3, h4]

lemma mul_sinh_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    b * Real.sinh a ≤ a * Real.sinh b := by
  have hconv : ConvexOn ℝ (Set.Ici 0) Real.sinh := by
    refine convexOn_of_deriv2_nonneg (convex_Ici 0) Real.continuous_sinh.continuousOn
      Real.differentiable_sinh.differentiableOn ?_ ?_
    · rw [Real.deriv_sinh]; exact Real.differentiable_cosh.differentiableOn
    · intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
        Real.deriv_sinh, Real.deriv_cosh]
      exact Real.sinh_nonneg_iff.2 hx.le
  have hb : 0 < b := ha.trans_le hab
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.self_mem_Ici
  have hbm : b ∈ Set.Ici (0 : ℝ) := hb.le
  have h := hconv.2 h0 hbm (sub_nonneg.2 ((div_le_one hb).2 hab)) (div_nonneg ha.le hb.le)
    (sub_add_cancel 1 (a / b))
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sinh_zero] at h
  rw [div_mul_cancel₀ _ hb.ne', div_mul_eq_mul_div, le_div_iff₀ hb] at h
  linarith

/-- The quantitative heart of the argument: all terms of size `K` cancel. -/
lemma penalty_cancels {K lam C q l₁ l₂ ρ a₁ a₂ b : ℝ} (hK : 0 ≤ K) (hq : 1 ≤ q)
    (hqρ : K * Real.log q ≤ ρ) (hC : 0 ≤ C) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hy : Real.cosh l₁ + Real.cosh l₂ ≤ 2 * C * q)
    (e₁ : (a₁ - b - lam * l₁ ^ 2 / 2) * Real.sinh l₁ * q ≤ K * l₁ * (Real.cosh l₁ * q - C))
    (e₂ : (a₂ - b - lam * l₂ ^ 2 / 2) * Real.sinh l₂ * q ≤ K * l₂ * (Real.cosh l₂ * q - C)) :
    a₁ + a₂ ≤ 2 * b + lam * (l₁ ^ 2 + l₂ ^ 2) / 2 + 2 * C * (q + 1) * ρ := by
  have hq0 : 0 < q := by linarith
  have key : ∀ {l a : ℝ}, 0 < l →
      (a - b - lam * l ^ 2 / 2) * Real.sinh l * q ≤ K * l * (Real.cosh l * q - C) →
      a - b - lam * l ^ 2 / 2 ≤
        K * (l / Real.sinh l * (Real.cosh l - C * q) + l / Real.sinh l * (C * (q - 1 / q))) := by
    intro l a hl e
    have hS : 0 < Real.sinh l := Real.sinh_pos_iff.2 hl
    have h1 : K * (l / Real.sinh l * (Real.cosh l - C * q) +
        l / Real.sinh l * (C * (q - 1 / q))) =
        K * l * (Real.cosh l * q - C) / (Real.sinh l * q) := by
      field_simp
      ring
    rw [h1, le_div_iff₀ (by positivity), ← mul_assoc]
    exact e
  have k₁ := key hl₁ e₁
  have k₂ := key hl₂ e₂
  have hS₁ : 0 < Real.sinh l₁ := Real.sinh_pos_iff.2 hl₁
  have hS₂ : 0 < Real.sinh l₂ := Real.sinh_pos_iff.2 hl₂
  have hR₁ : l₁ / Real.sinh l₁ ≤ 1 := (div_le_one hS₁).2 (Real.self_le_sinh_iff.2 hl₁.le)
  have hR₂ : l₂ / Real.sinh l₂ ≤ 1 := (div_le_one hS₂).2 (Real.self_le_sinh_iff.2 hl₂.le)
  have hR₁0 : 0 ≤ l₁ / Real.sinh l₁ := by positivity
  have hR₂0 : 0 ≤ l₂ / Real.sinh l₂ := by positivity
  -- opposite monotonicity
  have hcheb : l₁ / Real.sinh l₁ * (Real.cosh l₁ - C * q) +
      l₂ / Real.sinh l₂ * (Real.cosh l₂ - C * q) ≤ 0 := by
    have aux : ∀ {l l' : ℝ}, 0 < l → l ≤ l' → Real.cosh l + Real.cosh l' ≤ 2 * C * q →
        l / Real.sinh l * (Real.cosh l - C * q) +
          l' / Real.sinh l' * (Real.cosh l' - C * q) ≤ 0 := by
      intro l l' hl hll hsum
      have hl' : 0 < l' := hl.trans_le hll
      have hS : 0 < Real.sinh l := Real.sinh_pos_iff.2 hl
      have hS' : 0 < Real.sinh l' := Real.sinh_pos_iff.2 hl'
      have hR : l' / Real.sinh l' ≤ l / Real.sinh l := by
        rw [div_le_div_iff₀ hS' hS]
        exact mul_sinh_le hl hll
      have hR0 : 0 ≤ l' / Real.sinh l' := by positivity
      have hch : Real.cosh l ≤ Real.cosh l' := by
        rw [Real.cosh_le_cosh, abs_of_pos hl, abs_of_pos hl']; exact hll
      have hneg : Real.cosh l - C * q ≤ 0 := by linarith
      have h1 : l / Real.sinh l * (Real.cosh l - C * q) ≤
          l' / Real.sinh l' * (Real.cosh l - C * q) := mul_le_mul_of_nonpos_right hR hneg
      have h2 : l' / Real.sinh l' * ((Real.cosh l - C * q) + (Real.cosh l' - C * q)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hR0 (by linarith)
      linarith
    rcases le_total l₁ l₂ with h | h
    · exact aux hl₁ h hy
    · have := aux hl₂ h (by linarith)
      linarith
  have hD0 : 0 ≤ C * (q - 1 / q) := by
    have : 1 / q ≤ 1 := (div_le_one hq0).2 hq
    exact mul_nonneg hC (by linarith)
  have hlog : q - 1 / q ≤ (q + 1) * Real.log q := by
    have h1 := Real.one_sub_inv_le_log_of_pos hq0
    have h2 : q - 1 / q = (q + 1) * (1 - q⁻¹) := by field_simp; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  have hKD : K * (C * (q - 1 / q)) ≤ C * (q + 1) * ρ := by
    have h1 : C * (q - 1 / q) ≤ C * ((q + 1) * Real.log q) := mul_le_mul_of_nonneg_left hlog hC
    have h2 := mul_le_mul_of_nonneg_left h1 hK
    have h3 := mul_le_mul_of_nonneg_left hqρ (mul_nonneg hC (by linarith : (0 : ℝ) ≤ q + 1))
    calc K * (C * (q - 1 / q)) ≤ K * (C * ((q + 1) * Real.log q)) := h2
      _ = C * (q + 1) * (K * Real.log q) := by ring
      _ ≤ C * (q + 1) * ρ := h3
  have hRD₁ := mul_le_mul_of_nonneg_right hR₁ hD0
  have hRD₂ := mul_le_mul_of_nonneg_right hR₂ hD0
  have hfin := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hRD₁ hRD₂) hcheb) hK
  nlinarith [k₁, k₂, hfin, hKD]

lemma sq_le_log_cosh {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) : x ^ 2 / 6 ≤ Real.log (Real.cosh x) := by
  have h1 : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
    have e1 : Real.cosh x = Real.cosh (2 * (x / 2)) := by ring_nf
    have e2 : x / 2 ≤ Real.sinh (x / 2) := Real.self_le_sinh_iff.2 (by linarith)
    have e3 := Real.cosh_sq (x / 2)
    rw [e1, Real.cosh_two_mul, e3]
    nlinarith
  have hpos : (0 : ℝ) < 1 + x ^ 2 / 2 := by positivity
  have h3 := Real.one_sub_inv_le_log_of_pos hpos
  have h4 := Real.log_le_log hpos h1
  have h5 : x ^ 2 / 6 ≤ 1 - (1 + x ^ 2 / 2)⁻¹ := by
    have : 1 - (1 + x ^ 2 / 2)⁻¹ = (x ^ 2 / 2) / (1 + x ^ 2 / 2) := by field_simp; ring
    rw [this, le_div_iff₀ hpos]
    nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (by nlinarith : (0 : ℝ) ≤ 4 - x ^ 2)]
  linarith

lemma log_cosh_ge (x : ℝ) : x - Real.log 2 ≤ Real.log (Real.cosh x) := by
  have h1 : Real.exp x / 2 ≤ Real.cosh x := by
    rw [Real.cosh_eq]
    have := Real.exp_pos (-x)
    linarith
  have h2 := Real.log_le_log (by positivity) h1
  rwa [Real.log_div (Real.exp_pos x).ne' two_ne_zero, Real.log_exp] at h2

lemma log_cosh_nonneg (x : ℝ) : 0 ≤ Real.log (Real.cosh x) := Real.log_nonneg (Real.one_le_cosh x)

lemma log_cosh_lipschitz (x y : ℝ) :
    Real.log (Real.cosh x) ≤ Real.log (Real.cosh y) + |x - y| := by
  have h1 : Real.cosh x ≤ Real.cosh y * Real.exp |x - y| := by
    have e1 : Real.cosh x = Real.cosh y * Real.cosh (x - y) + Real.sinh y * Real.sinh (x - y) := by
      rw [← Real.cosh_add]; ring_nf
    have e2 : Real.sinh y * Real.sinh (x - y) ≤ Real.cosh y * Real.sinh |x - y| := by
      calc Real.sinh y * Real.sinh (x - y) ≤ |Real.sinh y * Real.sinh (x - y)| := le_abs_self _
        _ = Real.sinh |y| * Real.sinh |x - y| := by rw [abs_mul, Real.abs_sinh, Real.abs_sinh]
        _ ≤ Real.cosh y * Real.sinh |x - y| := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sinh_nonneg_iff.2 (abs_nonneg _))
          rw [← Real.cosh_abs y]
          exact (Real.sinh_lt_cosh _).le
    rw [← Real.cosh_add_sinh, mul_add, Real.cosh_abs]
    linarith
  have h2 := Real.log_le_log (Real.cosh_pos x) h1
  rwa [Real.log_mul (Real.cosh_pos y).ne' (Real.exp_pos _).ne', Real.log_exp] at h2

/-! ### Curves that are locally geodesic -/

section Curves

variable {A : Type u} [MetricSpace A]

/-- Comparison at the midpoint of a geodesic piece. -/
lemma midpoint_of_isometric {n : ℕ} (hA : IsAlexandrov n A) {c : ℝ → A} {t s : ℝ} (hs : 0 < s)
    (hiso : ∀ r ∈ Set.Icc (t - s) (t + s), ∀ r' ∈ Set.Icc (t - s) (t + s),
      dist (c r) (c r') = |r - r'|) (p : A) :
    Real.cosh (dist p (c (t - s))) + Real.cosh (dist p (c (t + s))) ≤
      2 * Real.cosh s * Real.cosh (dist p (c t)) := by
  have hg : IsGeod dist (2 * s) (fun τ => c (t - s + τ)) := by
    intro r hr r' hr'
    have := hiso (t - s + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩ (t - s + r')
      ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
    rw [this]; ring_nf
  have h := hA.2.2.2 p (2 * s) _ (by linarith) hg s ⟨hs.le, by linarith⟩
  have e1 : t - s + 0 = t - s := by ring
  have e2 : t - s + 2 * s = t + s := by ring
  have e3 : t - s + s = t := by ring
  have e4 : 2 * s - s = s := by ring
  simp only [e1, e2, e3, e4, Real.sinh_two_mul] at h
  have hS : 0 < Real.sinh s := Real.sinh_pos_iff.2 hs
  refine le_of_mul_le_mul_right ?_ hS
  linarith

/-- A geodesic of the space is locally geodesic with comparison. -/
lemma good_of_isGeod {n : ℕ} (hA : IsAlexandrov n A) {c : ℝ → A} {L : ℝ} (hc : IsGeod dist L c) :
    ∀ t ∈ Set.Ioo 0 L, ∃ s0 > 0, ∀ s ∈ Set.Ioo 0 s0,
      dist (c t) (c (t - s)) = s ∧ dist (c t) (c (t + s)) = s ∧
      ∀ p, Real.cosh (dist p (c (t - s))) + Real.cosh (dist p (c (t + s))) ≤
        2 * Real.cosh s * Real.cosh (dist p (c t)) := by
  intro t ht
  refine ⟨min t (L - t), lt_min ht.1 (sub_pos.2 ht.2), fun s hs => ?_⟩
  have hs1 : s < t := hs.2.trans_le (min_le_left _ _)
  have hs2 : s < L - t := hs.2.trans_le (min_le_right _ _)
  have htI : t ∈ Set.Icc 0 L := ⟨ht.1.le, ht.2.le⟩
  refine ⟨?_, ?_, midpoint_of_isometric hA hs.1 fun r hr r' hr' =>
    hc r ⟨by linarith [hr.1], by linarith [hr.2]⟩ r' ⟨by linarith [hr'.1], by linarith [hr'.2]⟩⟩
  · rw [hc t htI (t - s) ⟨by linarith, by linarith [hs.1]⟩, sub_sub_cancel, abs_of_pos hs.1]
  · rw [hc t htI (t + s) ⟨by linarith [hs.1, ht.1], by linarith⟩, sub_add_cancel_left, abs_neg,
      abs_of_pos hs.1]

lemma dist_le_doubleDist {B : Set A} (hB : B.Nonempty) (a b : A × Bool) :
    dist a.1 b.1 ≤ doubleDist B a b := by
  unfold doubleDist
  split_ifs with h
  · exact le_rfl
  · refine le_csInf (hB.image _) ?_
    rintro _ ⟨z, _, rfl⟩
    exact dist_triangle _ _ _

/-- The distance in the doubling is at most the length of a path through a limit of points of `B`. -/
lemma doubleDist_le {B : Set A} (a b : A × Bool) {z : A} (hz : z ∈ closure B) :
    doubleDist B a b ≤ dist a.1 z + dist z b.1 := by
  by_cases h : a.2 = b.2
  · rw [doubleDist, if_pos h]
    exact dist_triangle _ _ _
  · have hcl : IsClosed {z : A | doubleDist B a b ≤ dist a.1 z + dist z b.1} :=
      isClosed_le continuous_const (by fun_prop)
    refine closure_minimal (fun w hw => ?_) hcl hz
    change doubleDist B a b ≤ dist a.1 w + dist w b.1
    rw [doubleDist, if_neg h]
    refine csInf_le ⟨0, ?_⟩ ⟨w, hw, rfl⟩
    rintro _ ⟨w, _, rfl⟩
    positivity

/-- The projection of a geodesic of the doubling is locally geodesic with comparison. -/
lemma good_of_doubling {B : Set A} (hBn : B.Nonempty)
    (hcomp : ∀ (P : A × Bool) (L : ℝ) (Γ : ℝ → A × Bool), 0 ≤ L → IsGeod (doubleDist B) L Γ →
      ∀ t ∈ Set.Icc (0 : ℝ) L,
        Real.cosh (doubleDist B P (Γ 0)) * Real.sinh (L - t) +
            Real.cosh (doubleDist B P (Γ L)) * Real.sinh t ≤
          Real.cosh (doubleDist B P (Γ t)) * Real.sinh L)
    {Γ : ℝ → A × Bool} {L : ℝ} (hΓ : IsGeod (doubleDist B) L Γ) :
    ∀ t ∈ Set.Ioo 0 L, ∃ s0 > 0, ∀ s ∈ Set.Ioo 0 s0,
      dist (Γ t).1 (Γ (t - s)).1 = s ∧ dist (Γ t).1 (Γ (t + s)).1 = s ∧
      ∀ p, Real.cosh (dist p (Γ (t - s)).1) + Real.cosh (dist p (Γ (t + s)).1) ≤
        2 * Real.cosh s * Real.cosh (dist p (Γ t).1) := by
  intro t ht
  have hlip : ∀ r ∈ Set.Icc 0 L, ∀ r' ∈ Set.Icc 0 L, dist (Γ r).1 (Γ r').1 ≤ |r - r'| :=
    fun r hr r' hr' => (dist_le_doubleDist hBn _ _).trans (hΓ r hr r' hr').le
  have hsame : ∀ r ∈ Set.Icc 0 L, ∀ r' ∈ Set.Icc 0 L, (Γ r).2 = (Γ r').2 →
      dist (Γ r).1 (Γ r').1 = |r - r'| := by
    intro r hr r' hr' h
    rw [← hΓ r hr r' hr', doubleDist, if_pos h]
  have htI : t ∈ Set.Icc 0 L := ⟨ht.1.le, ht.2.le⟩
  have hm : 0 < min t (L - t) := lt_min ht.1 (sub_pos.2 ht.2)
  -- comparison, from the doubling
  have hcmp : ∀ s, 0 < s → s < t → s < L - t → ∀ p : A,
      Real.cosh (dist p (Γ (t - s)).1) + Real.cosh (dist p (Γ (t + s)).1) ≤
        2 * Real.cosh s * Real.cosh (dist p (Γ t).1) := by
    intro s hs0 hs1 hs2 p
    have hg : IsGeod (doubleDist B) (2 * s) (fun τ => Γ (t - s + τ)) := by
      intro r hr r' hr'
      rw [hΓ (t - s + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩ (t - s + r')
        ⟨by linarith [hr'.1], by linarith [hr'.2]⟩]
      ring_nf
    have h := hcomp (p, (Γ t).2) (2 * s) _ (by linarith) hg s ⟨hs0.le, by linarith⟩
    have e1 : t - s + 0 = t - s := by ring
    have e2 : t - s + 2 * s = t + s := by ring
    have e3 : t - s + s = t := by ring
    have e4 : 2 * s - s = s := by ring
    have e5 : doubleDist B (p, (Γ t).2) (Γ t) = dist p (Γ t).1 := by rw [doubleDist, if_pos rfl]
    simp only [e1, e2, e3, e4, e5, Real.sinh_two_mul] at h
    have hS : 0 < Real.sinh s := Real.sinh_pos_iff.2 hs0
    have hmono : ∀ b : A × Bool, Real.cosh (dist p b.1) ≤
        Real.cosh (doubleDist B (p, (Γ t).2) b) := by
      intro b
      have := dist_le_doubleDist hBn (p, (Γ t).2) b
      rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg (dist_nonneg.trans this)]
      exact this
    have h1 := mul_le_mul_of_nonneg_right (hmono (Γ (t - s))) hS.le
    have h2 := mul_le_mul_of_nonneg_right (hmono (Γ (t + s))) hS.le
    refine le_of_mul_le_mul_right ?_ hS
    linarith
  by_cases hz : (Γ t).1 ∈ closure B
  · -- the curve passes through the boundary at time `t`
    refine ⟨min t (L - t), hm, fun s hs => ?_⟩
    have hs0 := hs.1
    have hs1 : s < t := hs.2.trans_le (min_le_left _ _)
    have hs2 : s < L - t := hs.2.trans_le (min_le_right _ _)
    have hmI : t - s ∈ Set.Icc 0 L := ⟨by linarith, by linarith⟩
    have hpI : t + s ∈ Set.Icc 0 L := ⟨by linarith, by linarith⟩
    have d1 : dist (Γ (t - s)).1 (Γ t).1 ≤ s := by
      have := hlip _ hmI t htI
      rwa [sub_sub_cancel_left, abs_neg, abs_of_pos hs0] at this
    have d2 : dist (Γ t).1 (Γ (t + s)).1 ≤ s := by
      have := hlip t htI _ hpI
      rwa [sub_add_cancel_left, abs_neg, abs_of_pos hs0] at this
    have hD := hΓ _ hmI _ hpI
    rw [show t - s - (t + s) = -(2 * s) by ring, abs_neg, abs_of_pos (by linarith)] at hD
    have h2 := doubleDist_le (Γ (t - s)) (Γ (t + s)) hz
    exact ⟨by rw [dist_comm]; linarith, by linarith, hcmp s hs0 hs1 hs2⟩
  · -- away from the boundary the curve stays on one side
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hz
    have hfar : ∀ b ∈ B, ρ ≤ dist (Γ t).1 b := by
      intro b hb
      by_contra hlt
      push Not at hlt
      exact hball (by rw [Metric.mem_ball, dist_comm]; exact hlt) (subset_closure hb)
    have hside : ∀ r ∈ Set.Icc 0 L, |t - r| < ρ → (Γ t).2 = (Γ r).2 := by
      intro r hr hlt
      by_contra hne
      have h1 := hΓ t htI r hr
      rw [doubleDist, if_neg hne] at h1
      have h2 : ρ ≤ sInf ((fun z => dist (Γ t).1 z + dist z (Γ r).1) '' B) := by
        refine le_csInf (hBn.image _) ?_
        rintro _ ⟨b, hb, rfl⟩
        have := hfar b hb
        have := dist_nonneg (x := b) (y := (Γ r).1)
        simp only
        linarith
      linarith
    refine ⟨min ρ (min t (L - t)), lt_min hρ hm, fun s hs => ?_⟩
    have hs0 := hs.1
    have hsρ : s < ρ := hs.2.trans_le (min_le_left _ _)
    have hs1 : s < t := hs.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hs2 : s < L - t := hs.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hmI : t - s ∈ Set.Icc 0 L := ⟨by linarith, by linarith⟩
    have hpI : t + s ∈ Set.Icc 0 L := ⟨by linarith, by linarith⟩
    have a1 : |t - (t - s)| = s := by rw [sub_sub_cancel, abs_of_pos hs0]
    have a2 : |t - (t + s)| = s := by rw [sub_add_cancel_left, abs_neg, abs_of_pos hs0]
    refine ⟨?_, ?_, hcmp s hs0 hs1 hs2⟩
    · rw [hsame t htI _ hmI (hside _ hmI (by rw [a1]; exact hsρ)), a1]
    · rw [hsame t htI _ hpI (hside _ hpI (by rw [a2]; exact hsρ)), a2]

/-- Along such a curve `log cosh dist p` is `1`-concave. -/
lemma logCosh_concave {c : ℝ → A} {L : ℝ}
    (hlip : ∀ r ∈ Set.Icc 0 L, ∀ r' ∈ Set.Icc 0 L, dist (c r) (c r') ≤ |r - r'|)
    (hgood : ∀ t ∈ Set.Ioo 0 L, ∃ s0 > 0, ∀ s ∈ Set.Ioo 0 s0,
      dist (c t) (c (t - s)) = s ∧ dist (c t) (c (t + s)) = s ∧
      ∀ p, Real.cosh (dist p (c (t - s))) + Real.cosh (dist p (c (t + s))) ≤
        2 * Real.cosh s * Real.cosh (dist p (c t))) (p : A) :
    ConcaveOn ℝ (Set.Icc 0 L) fun t => Real.log (Real.cosh (dist p (c t))) - t ^ 2 / 2 := by
  have hcc : ContinuousOn c (Set.Icc 0 L) :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) fun x hx y hy => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]; exact hlip x hx y hy).continuousOn
  refine concaveOn_of_local_midpoint ?_ ?_
  · refine ContinuousOn.sub (ContinuousOn.log ?_ fun t _ => (Real.cosh_pos _).ne')
      (Continuous.continuousOn (by fun_prop))
    exact (Real.continuous_cosh.comp (continuous_const.dist continuous_id)).comp_continuousOn
      (f := c) (g := fun u : A => Real.cosh (dist p u)) hcc
  · intro t ht
    obtain ⟨s0, hs0, h⟩ := hgood t ht
    refine ⟨s0, hs0, fun s hs => ?_⟩
    have h3 := (h s hs).2.2 p
    set x := Real.cosh (dist p (c (t - s)))
    set y := Real.cosh (dist p (c (t + s)))
    set w := Real.cosh (dist p (c t))
    have hx : 0 < x := Real.cosh_pos _
    have hy : 0 < y := Real.cosh_pos _
    have hw : 0 < w := Real.cosh_pos _
    have hE := Real.exp_pos (s ^ 2 / 2)
    have hch := Real.cosh_le_exp_half_sq s
    have h4 : x * y ≤ (w * Real.exp (s ^ 2 / 2)) ^ 2 := by
      have h5 : x + y ≤ 2 * (w * Real.exp (s ^ 2 / 2)) := by nlinarith
      nlinarith [sq_nonneg (x - y), mul_pos hw hE]
    have h6 := Real.log_le_log (mul_pos hx hy) h4
    rw [Real.log_mul hx.ne' hy.ne', Real.log_pow, Real.log_mul hw.ne' hE.ne', Real.log_exp] at h6
    push_cast at h6
    nlinarith

end Curves

/-! ### Passing to the limit -/

section Limit

variable {Y : ℕ → Type u} [∀ i, MetricSpace (Y i)] {X : Type u} [MetricSpace X]
  {q : ∀ i, Y i} {p : X} {h : ∀ i, Y i → X}

/-- Every point of `X` is a limit of points of the `Y i` at bounded distance from `q i`. -/
lemma exists_lift (hGH : PointedGHApprox q p h) (x : X) :
    ∃ a : ∀ i, Y i, (∀ i, dist (a i) (q i) ≤ dist x p + 2) ∧
      Tendsto (fun i => h i (a i)) atTop (𝓝 x) := by
  have hR : 0 < dist x p + 1 := by positivity
  have key : ∀ i : ℕ, ∃ a : Y i, dist a (q i) ≤ dist x p + 2 ∧
      ∀ b : Y i, dist b (q i) ≤ dist x p + 2 →
        dist (h i a) x < dist (h i b) x + 1 / ((i : ℝ) + 1) := by
    intro i
    have hne : ((fun a : Y i => dist (h i a) x) ''
        {a | dist a (q i) ≤ dist x p + 2}).Nonempty := by
      refine ⟨_, q i, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, dist_self]
      positivity
    have hbdd : BddBelow ((fun a : Y i => dist (h i a) x) ''
        {a | dist a (q i) ≤ dist x p + 2}) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨a, _, rfl⟩
      exact dist_nonneg
    have hpos : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hpos)
    refine ⟨a, ha, fun b hb => ?_⟩
    have hle := csInf_le hbdd ⟨b, hb, rfl⟩
    simp only at hlt hle
    linarith
  choose a ha hmin using key
  refine ⟨a, ha, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  filter_upwards [hGH.2 _ hR _ hη,
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (half_pos hε)]
    with i hi hi2
  obtain ⟨b, hb1, hb2⟩ := hi.2 x (by linarith)
  have hm1 := min_le_left (ε / 2) (1 : ℝ)
  have hm2 := min_le_right (ε / 2) (1 : ℝ)
  have := hmin i b (by linarith)
  linarith

lemma tendsto_dist_of_lift (hGH : PointedGHApprox q p h) {l : Filter ℕ} (hl : l ≤ atTop)
    {a b : ∀ i, Y i} {x y : X} {R : ℝ}
    (ha : ∀ i, dist (a i) (q i) ≤ R) (hb : ∀ i, dist (b i) (q i) ≤ R)
    (hax : Tendsto (fun i => h i (a i)) l (𝓝 x))
    (hby : Tendsto (fun i => h i (b i)) l (𝓝 y)) :
    Tendsto (fun i => dist (a i) (b i)) l (𝓝 (dist x y)) := by
  have h1 := hax.dist hby
  have h2 : Tendsto (fun i => dist (h i (a i)) (h i (b i)) - dist (a i) (b i)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hl (hGH.2 (max R 1) (lt_max_of_lt_right one_pos) ε hε)] with i hi
    rw [Real.dist_eq, sub_zero]
    exact hi.1 (a i) (b i) ((ha i).trans (le_max_left _ _)) ((hb i).trans (le_max_left _ _))
  have h3 := h1.sub h2
  simpa using h3

/-- Bounded sequences converge along an ultrafilter, because `X` is proper. -/
lemma exists_limit [ProperSpace X] (hGH : PointedGHApprox q p h) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ atTop) {y : ∀ i, Y i} {R : ℝ} (hy : ∀ i, dist (y i) (q i) ≤ R) :
    ∃ w : X, Tendsto (fun i => h i (y i)) U (𝓝 w) := by
  have hmem : ∀ᶠ i in (U : Filter ℕ), h i (y i) ∈ Metric.closedBall p (R + 2) := by
    filter_upwards [hU (hGH.2 (max R 1) (lt_max_of_lt_right one_pos) 1 one_pos),
      hU ((Metric.tendsto_nhds.1 hGH.1) 1 one_pos)] with i hi hi2
    have h1 := hi.1 (y i) (q i) ((hy i).trans (le_max_left _ _))
      (by rw [dist_self]; exact (lt_max_of_lt_right one_pos).le)
    have h2 := (abs_lt.1 h1).2
    have h3 := dist_triangle (h i (y i)) (h i (q i)) p
    have h4 := hy i
    rw [Metric.mem_closedBall]
    linarith
  obtain ⟨w, -, hw⟩ := (isCompact_closedBall p (R + 2)).ultrafilter_le_nhds'
    (U.map fun i => h i (y i)) hmem
  exact ⟨w, hw⟩

variable {fi : ∀ i, Y i → ℝ} {f : X → ℝ}

/-- The convergence hypothesis, for bounded sequences converging along any filter below `atTop`. -/
lemma tendsto_fi (hGH : PointedGHApprox q p h) (hLip : ∀ i, LipschitzWith 1 (fi i))
    (hconv : ∀ (a : ∀ i, Y i) (x : X), (∃ R : ℝ, ∀ i, dist (a i) (q i) ≤ R) →
      Tendsto (fun i => h i (a i)) atTop (𝓝 x) → Tendsto (fun i => fi i (a i)) atTop (𝓝 (f x)))
    {l : Filter ℕ} (hl : l ≤ atTop) {y : ∀ i, Y i} {w : X} {R : ℝ}
    (hy : ∀ i, dist (y i) (q i) ≤ R) (hyw : Tendsto (fun i => h i (y i)) l (𝓝 w)) :
    Tendsto (fun i => fi i (y i)) l (𝓝 (f w)) := by
  obtain ⟨c, hcb, hc⟩ := exists_lift hGH w
  have h1 : Tendsto (fun i => dist (y i) (c i)) l (𝓝 0) := by
    have := tendsto_dist_of_lift hGH hl (R := max R (dist w p + 2))
      (fun i => (hy i).trans (le_max_left _ _)) (fun i => (hcb i).trans (le_max_right _ _))
      hyw (hc.mono_left hl)
    simpa using this
  have h2 : Tendsto (fun i => fi i (y i) - fi i (c i)) l (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) h1
    have := (hLip i).dist_le_mul (y i) (c i)
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    simpa using this
  have h3 := h2.add ((hconv c w ⟨_, hcb⟩ hc).mono_left hl)
  simpa using h3

lemma lipschitz_limit (hGH : PointedGHApprox q p h) (hLip : ∀ i, LipschitzWith 1 (fi i))
    (hconv : ∀ (a : ∀ i, Y i) (x : X), (∃ R : ℝ, ∀ i, dist (a i) (q i) ≤ R) →
      Tendsto (fun i => h i (a i)) atTop (𝓝 x) → Tendsto (fun i => fi i (a i)) atTop (𝓝 (f x))) :
    LipschitzWith 1 f := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  obtain ⟨a, hab, ha⟩ := exists_lift hGH x
  obtain ⟨b, hbb, hb⟩ := exists_lift hGH y
  have hd := tendsto_dist_of_lift hGH le_rfl (R := max (dist x p + 2) (dist y p + 2))
      (fun i => (hab i).trans (le_max_left _ _)) (fun i => (hbb i).trans (le_max_right _ _)) ha hb
  have hf := (hconv a x ⟨_, hab⟩ ha).dist (hconv b y ⟨_, hbb⟩ hb)
  rw [NNReal.coe_one, one_mul]
  refine le_of_tendsto_of_tendsto' hf hd fun i => ?_
  simpa using (hLip i).dist_le_mul (a i) (b i)

end Limit

/-! ### The penalised minimum -/

/-- In either case of the definition, a `lam`-concave function is concave along the geodesics of
the space itself. -/
lemma concave_of_isLambdaConcave {n : ℕ} {A : Type u} [MetricSpace A] {lam : ℝ} {F : A → ℝ}
    (hF : IsLambdaConcave n lam F) : ConcaveAlongGeodesics (dist : A → A → ℝ) lam F := by
  rcases Set.eq_empty_or_nonempty {x : A | IsBoundaryPoint n A dist x} with hB | hB
  · exact hF.1 hB
  · intro L γ hγ
    refine hF.2 hB L (fun t => (γ t, false)) ?_
    intro s hs t ht
    simp only [doubleDist, if_true]
    exact hγ s hs t ht

/-- Minimise `f + K log cosh dist z` and read off the first-order condition at the minimum. -/
lemma exists_penalised_min {n : ℕ} {A : Type u} [MetricSpace A] (hA : IsAlexandrov n A)
    (h1 : ∀ (μ : ℝ) (F : A → ℝ) (v : A), (∃ K : NNReal, LipschitzWith K F) →
      IsLambdaConcave n μ F → (∀ u : A, F v ≤ F u) →
      ∀ u : A, F u ≤ F v + μ * dist v u ^ 2 / 2)
    (h2 : {x : A | IsBoundaryPoint n A dist x}.Nonempty →
      ∀ (P : A × Bool) (L : ℝ) (Γ : ℝ → A × Bool), 0 ≤ L →
        IsGeod (doubleDist {x : A | IsBoundaryPoint n A dist x}) L Γ → ∀ t ∈ Set.Icc (0 : ℝ) L,
          Real.cosh (doubleDist {x : A | IsBoundaryPoint n A dist x} P (Γ 0)) * Real.sinh (L - t) +
              Real.cosh (doubleDist {x : A | IsBoundaryPoint n A dist x} P (Γ L)) * Real.sinh t ≤
            Real.cosh (doubleDist {x : A | IsBoundaryPoint n A dist x} P (Γ t)) * Real.sinh L)
    {lam : ℝ} {f : A → ℝ} (hf : LipschitzWith 1 f) (hfc : IsLambdaConcave n lam f) (z : A)
    {K : ℝ} (hK : 2 ≤ K) :
    ∃ v : A, dist v z ≤ 2 ∧ K * Real.log (Real.cosh (dist z v)) ≤ dist z v ∧ f v ≤ f z ∧
      ∀ u : A, (f u - f v - lam * dist v u ^ 2 / 2) * Real.sinh (dist v u) *
          Real.cosh (dist z v) ≤
        K * dist v u * (Real.cosh (dist v u) * Real.cosh (dist z v) - Real.cosh (dist z u)) := by
  have hK0 : 0 ≤ K := by linarith
  have : ProperSpace A := hA.1
  have hf' : ∀ x y : A, f x ≤ f y + dist x y := by
    intro x y
    have := hf.dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
    linarith [le_abs_self (f x - f y)]
  set F : A → ℝ := fun u => f u + K * Real.log (Real.cosh (dist z u)) with hFdef
  have hFz : F z = f z := by simp [hFdef]
  -- `F` is Lipschitz
  have hFL : LipschitzWith (1 + K.toNNReal) F := by
    refine LipschitzWith.of_le_add_mul _ fun x y => ?_
    have e1 := hf' x y
    have e2 := log_cosh_lipschitz (dist z x) (dist z y)
    have e3 : |dist z x - dist z y| ≤ dist x y := by
      rw [dist_comm z x, dist_comm z y]; exact abs_dist_sub_le x y z
    have e4 := mul_le_mul_of_nonneg_left (e2.trans (add_le_add_right e3 _)) hK0
    simp only [hFdef, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal K hK0]
    linarith
  -- the minimum exists
  obtain ⟨v, hvb, hvmin⟩ := (isCompact_closedBall z 2).exists_isMinOn
    ⟨z, Metric.mem_closedBall_self (by norm_num)⟩ hFL.continuous.continuousOn
  have hvmin' : ∀ u ∈ Metric.closedBall z 2, F v ≤ F u := fun u hu => hvmin hu
  have hvz : F v ≤ f z := hFz ▸ hvmin' z (Metric.mem_closedBall_self (by norm_num))
  have hglob : ∀ u, F v ≤ F u := by
    intro u
    by_cases hu : u ∈ Metric.closedBall z 2
    · exact hvmin' u hu
    · rw [Metric.mem_closedBall, not_le, dist_comm] at hu
      refine hvz.trans ?_
      have e1 := hf' z u
      have e2 := log_cosh_ge (dist z u)
      have e3 := Real.log_two_lt_d9
      have e4 := mul_le_mul_of_nonneg_right hK (log_cosh_nonneg (dist z u))
      simp only [hFdef]
      linarith
  -- `F` is semiconcave, on the doubling if there is boundary
  have hFc : IsLambdaConcave n (lam + K) F := by
    have hsum : ∀ (c : ℝ → A) (L : ℝ),
        ConcaveOn ℝ (Set.Icc 0 L) (fun t => f (c t) - lam * t ^ 2 / 2) →
        ConcaveOn ℝ (Set.Icc 0 L) (fun t => Real.log (Real.cosh (dist z (c t))) - t ^ 2 / 2) →
        ConcaveOn ℝ (Set.Icc 0 L) (fun t => F (c t) - (lam + K) * t ^ 2 / 2) := by
      intro c L e1 e2
      have e3 := e1.add (e2.smul hK0)
      refine e3.congr fun t _ => ?_
      simp only [hFdef, Pi.add_apply, smul_eq_mul]
      ring
    refine ⟨fun hB L γ hγ => ?_, fun hB L Γ hΓ => ?_⟩
    · exact hsum γ L (hfc.1 hB L γ hγ)
        (logCosh_concave (fun r hr r' hr' => (hγ r hr r' hr').le) (good_of_isGeod hA hγ) z)
    · exact hsum (fun t => (Γ t).1) L (hfc.2 hB L Γ hΓ)
        (logCosh_concave
          (fun r hr r' hr' => (dist_le_doubleDist hB _ _).trans (hΓ r hr r' hr').le)
          (good_of_doubling hB (h2 hB) hΓ) z)
  have hflat := h1 (lam + K) F v ⟨_, hFL⟩ hFc hglob
  have hvz' : f v + K * Real.log (Real.cosh (dist z v)) ≤ f z := hvz
  have hpos := mul_nonneg hK0 (log_cosh_nonneg (dist z v))
  refine ⟨v, hvb, ?_, by linarith, fun u => ?_⟩
  · have := hf' z v
    linarith
  -- the first-order condition along a geodesic from `v` to `u`
  rcases eq_or_ne v u with rfl | hvu
  · simp
  have hl : 0 < dist v u := dist_pos.2 hvu
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := hA.2.2.1 v u
  have hconc := concave_of_isLambdaConcave hfc _ γ hγ
  set l : ℝ := dist v u with hldef
  set a : ℝ := Real.cosh (dist z v) with hadef
  set b : ℝ := Real.cosh (dist z u) with hbdef
  have ha : 0 < a := Real.cosh_pos _
  have hb : 0 < b := Real.cosh_pos _
  have hS : 0 < Real.sinh l := Real.sinh_pos_iff.2 hl
  set Δ : ℝ := f u - f v - lam * l ^ 2 / 2 with hΔ
  have h0I : (0 : ℝ) ∈ Set.Icc 0 l := ⟨le_rfl, hl.le⟩
  have hlI : l ∈ Set.Icc 0 l := ⟨hl.le, le_rfl⟩
  set w : ℝ → ℝ := fun δ => (a * Real.sinh (l - δ) + b * Real.sinh δ) / Real.sinh l with hwdef
  set G : ℝ → ℝ := fun δ => δ * (Δ / l) + K * Real.log (w δ) - K * δ ^ 2 / 2 with hGdef
  have hw0 : w 0 = a := by
    simp only [hwdef, sub_zero, Real.sinh_zero, mul_zero, add_zero]
    field_simp
  have hG0 : G 0 = K * Real.log a := by simp [hGdef, hw0]
  have hGle : ∀ δ ∈ Set.Ioo 0 l, G δ ≤ G 0 := by
    intro δ hδ
    have hδI : δ ∈ Set.Icc 0 l := ⟨hδ.1.le, hδ.2.le⟩
    have i1 := hconc.2 h0I hlI (sub_nonneg.2 ((div_le_one hl).2 hδ.2.le))
      (div_nonneg hδ.1.le hl.le) (sub_add_cancel 1 (δ / l))
    have e0 : δ / l * l = δ := by field_simp
    simp only [smul_eq_mul, mul_zero, zero_add, hγ0, hγ1, e0] at i1
    have i2 := hA.2.2.2 z l γ hl.le hγ δ hδI
    rw [hγ0, hγ1] at i2
    have i3 := hflat (γ δ)
    have hd : dist v (γ δ) = δ := by
      have := hγ 0 h0I δ hδI
      rwa [hγ0, zero_sub, abs_neg, abs_of_pos hδ.1] at this
    have hwpos : 0 < w δ := by
      have e1 : 0 < Real.sinh (l - δ) := Real.sinh_pos_iff.2 (sub_pos.2 hδ.2)
      have e2 : 0 < Real.sinh δ := Real.sinh_pos_iff.2 hδ.1
      simp only [hwdef]
      positivity
    have hwle : w δ ≤ Real.cosh (dist z (γ δ)) := (div_le_iff₀ hS).2 i2
    have i4 := mul_le_mul_of_nonneg_left (Real.log_le_log hwpos hwle) hK0
    rw [hd] at i3
    simp only [hFdef] at i3
    have e5 : δ * (Δ / l) = δ / l * (f u - lam * l ^ 2 / 2) - δ / l * f v := by
      rw [hΔ]; ring
    rw [hG0]
    simp only [hGdef]
    rw [e5]
    linarith
  have hderw : HasDerivAt w ((a * (Real.cosh (l - 0) * (-1)) + b * Real.cosh 0) / Real.sinh l) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_sub l).sinh.const_mul a).add
      ((Real.hasDerivAt_sinh 0).const_mul b)).div_const _
  have hderG : HasDerivAt G (1 * (Δ / l) + K * ((a * (Real.cosh (l - 0) * (-1)) + b * Real.cosh 0) /
      Real.sinh l / w 0) - K * (2 * 0) / 2) 0 := by
    have e1 := (hasDerivAt_id (0 : ℝ)).mul_const (Δ / l)
    have e2 := (hderw.log (by rw [hw0]; exact ha.ne')).const_mul K
    have e3 : HasDerivAt (fun δ : ℝ => K * δ ^ 2 / 2) (K * (2 * 0) / 2) 0 := by
      have := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul K).div_const 2
      simpa using this
    exact (e1.add e2).sub e3
  have hle := le_of_tendsto hderG.tendsto_slope_zero_right (b := 0) (by
    filter_upwards [Ioo_mem_nhdsGT hl] with δ hδ
    rw [zero_add, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hδ.1.le) (sub_nonpos.2 (hGle δ hδ)))
  rw [hw0, sub_zero, Real.cosh_zero] at hle
  have e6 : 1 * (Δ / l) + K * ((a * (Real.cosh l * (-1)) + b * 1) / Real.sinh l / a) -
      K * (2 * 0) / 2 =
      (Δ * Real.sinh l * a - K * l * (Real.cosh l * a - b)) / (l * Real.sinh l * a) := by
    field_simp
    ring
  rw [e6, div_le_iff₀ (by positivity), zero_mul] at hle
  linarith

/-! ### Passing to the limit, and letting the penalty grow -/

section Limit2

variable {Y : ℕ → Type u} [∀ i, MetricSpace (Y i)] {X : Type u} [MetricSpace X]
  {q : ∀ i, Y i} {p : X} {h : ∀ i, Y i → X} {fi : ∀ i, Y i → ℝ} {f : X → ℝ}

/-- The first-order condition at the penalised minimum survives Gromov-Hausdorff convergence. -/
lemma penalised_limit [ProperSpace X] (hGH : PointedGHApprox q p h) {lam K : ℝ}
    (hLip : ∀ i, LipschitzWith 1 (fi i))
    (hconv : ∀ (a : ∀ i, Y i) (x : X), (∃ R : ℝ, ∀ i, dist (a i) (q i) ≤ R) →
      Tendsto (fun i => h i (a i)) atTop (𝓝 x) → Tendsto (fun i => fi i (a i)) atTop (𝓝 (f x)))
    (hY : ∀ i, ∀ z : Y i, ∃ v : Y i, dist v z ≤ 2 ∧
      K * Real.log (Real.cosh (dist z v)) ≤ dist z v ∧ fi i v ≤ fi i z ∧
      ∀ u : Y i, (fi i u - fi i v - lam * dist v u ^ 2 / 2) * Real.sinh (dist v u) *
          Real.cosh (dist z v) ≤
        K * dist v u * (Real.cosh (dist v u) * Real.cosh (dist z v) - Real.cosh (dist z u)))
    (z : X) :
    ∃ v : X, dist v z ≤ 2 ∧ K * Real.log (Real.cosh (dist z v)) ≤ dist z v ∧ f v ≤ f z ∧
      ∀ u : X, (f u - f v - lam * dist v u ^ 2 / 2) * Real.sinh (dist v u) *
          Real.cosh (dist z v) ≤
        K * dist v u * (Real.cosh (dist v u) * Real.cosh (dist z v) - Real.cosh (dist z u)) := by
  obtain ⟨a, hab, ha⟩ := exists_lift hGH z
  choose v hv1 hv2 hv3 hv4 using fun i => hY i (a i)
  have hvb : ∀ i, dist (v i) (q i) ≤ 2 + (dist z p + 2) := fun i =>
    (dist_triangle _ (a i) _).trans (add_le_add (hv1 i) (hab i))
  set U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨v0, hv0⟩ := exists_limit hGH U hU hvb
  have hdist : ∀ {c d : ∀ i, Y i} {u w : X} {R S : ℝ}, (∀ i, dist (c i) (q i) ≤ R) →
      (∀ i, dist (d i) (q i) ≤ S) → Tendsto (fun i => h i (c i)) U (𝓝 u) →
      Tendsto (fun i => h i (d i)) U (𝓝 w) →
      Tendsto (fun i => dist (c i) (d i)) U (𝓝 (dist u w)) :=
    fun {c d u w R S} hc hd hcu hdw => tendsto_dist_of_lift hGH hU (R := max R S)
      (fun i => (hc i).trans (le_max_left _ _)) (fun i => (hd i).trans (le_max_right _ _)) hcu hdw
  have hcosh : ∀ {g : ℕ → ℝ} {r : ℝ}, Tendsto g U (𝓝 r) →
      Tendsto (fun i => Real.cosh (g i)) U (𝓝 (Real.cosh r)) :=
    fun hg => (Real.continuous_cosh.tendsto _).comp hg
  have hsinh : ∀ {g : ℕ → ℝ} {r : ℝ}, Tendsto g U (𝓝 r) →
      Tendsto (fun i => Real.sinh (g i)) U (𝓝 (Real.sinh r)) :=
    fun hg => (Real.continuous_sinh.tendsto _).comp hg
  have dzv := hdist hab hvb (ha.mono_left hU) hv0
  have hfv := tendsto_fi hGH hLip hconv hU hvb hv0
  have hfz := tendsto_fi hGH hLip hconv hU hab (ha.mono_left hU)
  refine ⟨v0, le_of_tendsto' (hdist hvb hab hv0 (ha.mono_left hU)) hv1,
    le_of_tendsto_of_tendsto' (((hcosh dzv).log (Real.cosh_pos _).ne').const_mul K) dzv hv2,
    le_of_tendsto_of_tendsto' hfv hfz hv3, fun u => ?_⟩
  obtain ⟨c, hcb, hc⟩ := exists_lift hGH u
  have hc' := hc.mono_left hU
  have dvu := hdist hvb hcb hv0 hc'
  have dzu := hdist hab hcb (ha.mono_left hU) hc'
  have hfu := tendsto_fi hGH hLip hconv hU hcb hc'
  exact le_of_tendsto_of_tendsto'
    ((((hfu.sub hfv).sub (((dvu.pow 2).const_mul lam).div_const 2)).mul (hsinh dvu)).mul
      (hcosh dzv))
    ((dvu.const_mul K).mul (((hcosh dvu).mul (hcosh dzv)).sub (hcosh dzu))) fun i => hv4 i (c i)

end Limit2

/-- Letting the penalty tend to infinity gives the midpoint inequality with the sharp constant. -/
lemma midpoint_of_penalised {X : Type u} [MetricSpace X] {f : X → ℝ} {lam : ℝ}
    (hpen : ∀ K : ℝ, 2 ≤ K → ∀ z : X, ∃ v : X, dist v z ≤ 2 ∧
      K * Real.log (Real.cosh (dist z v)) ≤ dist z v ∧ f v ≤ f z ∧
      ∀ u : X, (f u - f v - lam * dist v u ^ 2 / 2) * Real.sinh (dist v u) *
          Real.cosh (dist z v) ≤
        K * dist v u * (Real.cosh (dist v u) * Real.cosh (dist z v) - Real.cosh (dist z u)))
    {z u₁ u₂ : X} {s : ℝ} (hs : 0 < s) (h₁ : dist z u₁ = s) (h₂ : dist z u₂ = s)
    (hm : ∀ p, Real.cosh (dist p u₁) + Real.cosh (dist p u₂) ≤
      2 * Real.cosh s * Real.cosh (dist p z)) :
    f u₁ + f u₂ ≤ 2 * f z + lam * s ^ 2 := by
  have hk2 : ∀ k : ℕ, (2 : ℝ) ≤ (k : ℝ) + 2 := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  choose v hv1 hv2 hv3 hv4 using fun k : ℕ => hpen ((k : ℝ) + 2) (hk2 k) z
  have hρ : ∀ k : ℕ, dist z (v k) ≤ 6 * (1 / ((k : ℝ) + 1)) := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have e1 := sq_le_log_cosh (x := dist z (v k)) dist_nonneg (by rw [dist_comm]; exact hv1 k)
    have e2 := mul_le_mul_of_nonneg_left e1 (by linarith [hk2 k] : (0 : ℝ) ≤ (k : ℝ) + 2)
    have e3 := e2.trans (hv2 k)
    rw [mul_one_div, le_div_iff₀ hk]
    rcases (dist_nonneg (x := z) (y := v k)).eq_or_lt with h0 | h0
    · rw [← h0]; norm_num
    · have e4 : dist z (v k) * (((k : ℝ) + 2) * dist z (v k)) ≤ dist z (v k) * 6 := by nlinarith
      have e5 := le_of_mul_le_mul_left e4 h0
      nlinarith
  have hρ0 : Tendsto (fun k => dist z (v k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => dist_nonneg) hρ ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 6
  have hvz : Tendsto v atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_comm] using hρ0
  have hl₁ : Tendsto (fun k => dist (v k) u₁) atTop (𝓝 s) := h₁ ▸ hvz.dist tendsto_const_nhds
  have hl₂ : Tendsto (fun k => dist (v k) u₂) atTop (𝓝 s) := h₂ ▸ hvz.dist tendsto_const_nhds
  have hq : Tendsto (fun k => Real.cosh (dist z (v k))) atTop (𝓝 1) := by
    have := (Real.continuous_cosh.tendsto 0).comp hρ0
    rw [Real.cosh_zero] at this
    exact this
  have hR : Tendsto (fun k => 2 * f z + lam * (dist (v k) u₁ ^ 2 + dist (v k) u₂ ^ 2) / 2 +
      2 * Real.cosh s * (Real.cosh (dist z (v k)) + 1) * dist z (v k)) atTop
      (𝓝 (2 * f z + lam * (s ^ 2 + s ^ 2) / 2 + 2 * Real.cosh s * (1 + 1) * 0)) :=
    ((((hl₁.pow 2).add (hl₂.pow 2)).const_mul lam).div_const 2 |>.const_add _).add
      (((hq.add_const 1).const_mul _).mul hρ0)
  have hfin : f u₁ + f u₂ ≤
      2 * f z + lam * (s ^ 2 + s ^ 2) / 2 + 2 * Real.cosh s * (1 + 1) * 0 := by
    refine ge_of_tendsto hR ?_
    filter_upwards [hl₁.eventually_const_lt hs, hl₂.eventually_const_lt hs] with k p₁ p₂
    have e₁ := hv4 k u₁
    have e₂ := hv4 k u₂
    rw [h₁] at e₁
    rw [h₂] at e₂
    have hy := hm (v k)
    rw [dist_comm (v k) z] at hy
    have := penalty_cancels (by linarith [hk2 k]) (Real.one_le_cosh _) (hv2 k)
      (Real.cosh_pos s).le p₁ p₂ hy e₁ e₂
    linarith [hv3 k]
  linarith

/-- The midpoint inequality along a locally geodesic curve gives concavity. -/
lemma concave_along_good {X : Type u} [MetricSpace X] {f : X → ℝ} (hf : LipschitzWith 1 f) {lam : ℝ}
    (hpen : ∀ K : ℝ, 2 ≤ K → ∀ z : X, ∃ v : X, dist v z ≤ 2 ∧
      K * Real.log (Real.cosh (dist z v)) ≤ dist z v ∧ f v ≤ f z ∧
      ∀ u : X, (f u - f v - lam * dist v u ^ 2 / 2) * Real.sinh (dist v u) *
          Real.cosh (dist z v) ≤
        K * dist v u * (Real.cosh (dist v u) * Real.cosh (dist z v) - Real.cosh (dist z u)))
    {c : ℝ → X} {L : ℝ}
    (hlip : ∀ r ∈ Set.Icc 0 L, ∀ r' ∈ Set.Icc 0 L, dist (c r) (c r') ≤ |r - r'|)
    (hgood : ∀ t ∈ Set.Ioo 0 L, ∃ s0 > 0, ∀ s ∈ Set.Ioo 0 s0,
      dist (c t) (c (t - s)) = s ∧ dist (c t) (c (t + s)) = s ∧
      ∀ p, Real.cosh (dist p (c (t - s))) + Real.cosh (dist p (c (t + s))) ≤
        2 * Real.cosh s * Real.cosh (dist p (c t))) :
    ConcaveOn ℝ (Set.Icc 0 L) fun t => f (c t) - lam * t ^ 2 / 2 := by
  have hcc : ContinuousOn c (Set.Icc 0 L) :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) fun x hx y hy => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]; exact hlip x hx y hy).continuousOn
  refine concaveOn_of_local_midpoint
    ((hf.continuous.comp_continuousOn hcc).sub (Continuous.continuousOn (by fun_prop))) ?_
  intro t ht
  obtain ⟨s0, hs0, h⟩ := hgood t ht
  refine ⟨s0, hs0, fun s hs => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := h s hs
  have := midpoint_of_penalised hpen hs.1 h₁ h₂ h₃
  linarith

/-! ### The doubling as a metric space -/

/-- A pseudo-distance is the distance of a metric space after a surjection. -/
lemma exists_metric_quotient {α : Type u} {d : α → α → ℝ} (h0 : ∀ a, d a a = 0)
    (hs : ∀ a b, d a b = d b a) (ht : ∀ a b c, d a c ≤ d a b + d b c) :
    ∃ (W : Type u) (_ : MetricSpace W) (π : α → W),
      Function.Surjective π ∧ ∀ a b, dist (π a) (π b) = d a b := by
  let P : PseudoMetricSpace α :=
    { dist := d, dist_self := h0, dist_comm := hs, dist_triangle := ht }
  exact ⟨SeparationQuotient α, inferInstance, SeparationQuotient.mk,
    SeparationQuotient.surjective_mk, fun a b => SeparationQuotient.dist_mk a b⟩

/-- A `1`-Lipschitz path whose endpoints are as far apart as its length is a geodesic. -/
lemma isGeod_of_le {W : Type u} [MetricSpace W] {L : ℝ} {γ : ℝ → W}
    (hle : ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, s ≤ t → dist (γ s) (γ t) ≤ t - s)
    (hL : L ≤ dist (γ 0) (γ L)) : IsGeod dist L γ := by
  have key : ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, s ≤ t → dist (γ s) (γ t) = |s - t| := by
    intro s hs t ht hst
    have h0 : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hs.1.trans hs.2⟩
    have h1 : L ∈ Set.Icc 0 L := ⟨hs.1.trans hs.2, le_rfl⟩
    have e1 := hle 0 h0 s hs hs.1
    have e2 := hle t ht L h1 ht.2
    have e3 := hle s hs t ht hst
    have e4 := dist_triangle4 (γ 0) (γ s) (γ t) (γ L)
    rw [abs_of_nonpos (by linarith)]
    linarith
  intro s hs t ht
  rcases le_total s t with h | h
  · exact key s hs t ht h
  · rw [dist_comm, abs_sub_comm]; exact key t ht s hs h

lemma doubleDist_triangle {A : Type u} [MetricSpace A] {B : Set A} (hB : B.Nonempty)
    (a b c : A × Bool) : doubleDist B a c ≤ doubleDist B a b + doubleDist B b c := by
  by_cases hac : a.2 = c.2
  · have h1 := dist_le_doubleDist hB a b
    have h2 := dist_le_doubleDist hB b c
    rw [doubleDist, if_pos hac]
    linarith [dist_triangle a.1 b.1 c.1]
  · by_cases hab : a.2 = b.2
    · have hbc : b.2 ≠ c.2 := fun h => hac (hab.trans h)
      have e1 : doubleDist B a b = dist a.1 b.1 := by rw [doubleDist, if_pos hab]
      have h : doubleDist B a c - dist a.1 b.1 ≤ doubleDist B b c := by
        conv_rhs => rw [doubleDist, if_neg hbc]
        refine le_csInf (hB.image _) ?_
        rintro _ ⟨z, hz, rfl⟩
        have h1 := doubleDist_le a c (subset_closure hz)
        have h2 := dist_triangle a.1 b.1 z
        simp only
        linarith
      linarith
    · have hbc : b.2 = c.2 := by
        revert hac hab
        cases a.2 <;> cases b.2 <;> cases c.2 <;> simp
      have e1 : doubleDist B b c = dist b.1 c.1 := by rw [doubleDist, if_pos hbc]
      have h : doubleDist B a c - dist b.1 c.1 ≤ doubleDist B a b := by
        conv_rhs => rw [doubleDist, if_neg hab]
        refine le_csInf (hB.image _) ?_
        rintro _ ⟨z, hz, rfl⟩
        have h1 := doubleDist_le a c (subset_closure hz)
        have h2 := dist_triangle z b.1 c.1
        simp only
        linarith
      linarith

lemma doubleDist_comm {A : Type u} [MetricSpace A] (B : Set A) (a b : A × Bool) :
    doubleDist B a b = doubleDist B b a := by
  by_cases h : a.2 = b.2
  · rw [doubleDist, if_pos h, doubleDist, if_pos h.symm, dist_comm]
  · rw [doubleDist, if_neg h, doubleDist, if_neg (Ne.symm h)]
    have : (fun z => dist a.1 z + dist z b.1) = fun z => dist b.1 z + dist z a.1 := by
      funext z
      rw [dist_comm a.1 z, dist_comm z b.1, add_comm]
    rw [this]

/-- Given the comparison inequality, the doubling is an Alexandrov space of the same dimension. -/
theorem exists_doubling {n : ℕ} {A : Type u} [MetricSpace A] (hA : IsAlexandrov n A) {B : Set A}
    (hB : B.Nonempty)
    (hcomp : ∀ (P : A × Bool) (L : ℝ) (Γ : ℝ → A × Bool), 0 ≤ L → IsGeod (doubleDist B) L Γ →
      ∀ t ∈ Set.Icc (0 : ℝ) L,
        Real.cosh (doubleDist B P (Γ 0)) * Real.sinh (L - t) +
            Real.cosh (doubleDist B P (Γ L)) * Real.sinh t ≤
          Real.cosh (doubleDist B P (Γ t)) * Real.sinh L) :
    ∃ (W : Type u) (_ : MetricSpace W) (π : A × Bool → W), Function.Surjective π ∧
      (∀ a b, dist (π a) (π b) = doubleDist B a b) ∧ IsAlexandrov n W := by
  have : ProperSpace A := hA.1
  obtain ⟨W, _, π, hπ, hd⟩ := exists_metric_quotient (d := doubleDist B)
    (fun a => by rw [doubleDist, if_pos rfl, dist_self]) (doubleDist_comm B)
    (doubleDist_triangle hB)
  refine ⟨W, _, π, hπ, hd, ?_⟩
  have hι : ∀ σ : Bool, Isometry fun a : A => π (a, σ) := fun σ =>
    Isometry.of_dist_eq fun a b => by rw [hd, doubleDist, if_pos rfl]
  have huniv : (Set.univ : Set W) =
      (fun a : A => π (a, false)) '' Set.univ ∪ (fun a : A => π (a, true)) '' Set.univ := by
    ext w
    obtain ⟨⟨a, σ⟩, rfl⟩ := hπ w
    cases σ
    · simp only [Set.mem_univ, true_iff]
      exact Or.inl ⟨a, Set.mem_univ _, rfl⟩
    · simp only [Set.mem_univ, true_iff]
      exact Or.inr ⟨a, Set.mem_univ _, rfl⟩
  refine ⟨⟨fun w r => ?_⟩, ?_, fun x y => ?_, fun P L Γ hL hΓ t ht => ?_⟩
  · -- closed balls are compact
    have hc : ∀ σ : Bool, IsCompact
        ((fun a : A => π (a, σ)) '' ((fun a : A => π (a, σ)) ⁻¹' Metric.closedBall w r)) := by
      intro σ
      refine IsCompact.image ?_ (hι σ).continuous
      exact Metric.isCompact_of_isClosed_isBounded
        (Metric.isClosed_closedBall.preimage (hι σ).continuous)
        ((hι σ).antilipschitz.isBounded_preimage Metric.isBounded_closedBall)
    convert (hc false).union (hc true) using 1
    ext x
    constructor
    · intro hx
      obtain ⟨⟨a, σ⟩, rfl⟩ := hπ x
      cases σ
      · exact Or.inl ⟨a, hx, rfl⟩
      · exact Or.inr ⟨a, hx, rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) <;> exact ha
  · rw [huniv, dimH_union, (hι false).dimH_image, (hι true).dimH_image, hA.2.1, max_self]
  · -- geodesics
    obtain ⟨⟨a, σ⟩, rfl⟩ := hπ x
    obtain ⟨⟨b, τ⟩, rfl⟩ := hπ y
    by_cases hστ : σ = τ
    · subst hστ
      obtain ⟨γ, hγ, h0, h1⟩ := hA.2.2.1 a b
      have e : dist (π (a, σ)) (π (b, σ)) = dist a b := (hι σ).dist_eq a b
      rw [e]
      exact ⟨fun t => π (γ t, σ), fun s hs t ht => ((hι σ).dist_eq _ _).trans (hγ s hs t ht),
        by simp only [h0], by simp only [h1]⟩
    · -- the shortest way through the boundary
      obtain ⟨z0, hz0⟩ := hB
      have hcpt : IsCompact (closure B ∩ Metric.closedBall a (dist a z0 + dist z0 b)) :=
        (isCompact_closedBall _ _).inter_left isClosed_closure
      have hz0m : z0 ∈ closure B ∩ Metric.closedBall a (dist a z0 + dist z0 b) := by
        refine ⟨subset_closure hz0, ?_⟩
        rw [Metric.mem_closedBall, dist_comm]
        linarith [dist_nonneg (x := z0) (y := b)]
      obtain ⟨z, hz, hmin⟩ := hcpt.exists_isMinOn ⟨z0, hz0m⟩
        (f := fun z => dist a z + dist z b) (Continuous.continuousOn (by fun_prop))
      have hmin0 : dist a z + dist z b ≤ dist a z0 + dist z0 b := hmin hz0m
      have hminB : ∀ w ∈ B, dist a z + dist z b ≤ dist a w + dist w b := by
        intro w hw
        by_cases hwb : w ∈ Metric.closedBall a (dist a z0 + dist z0 b)
        · exact hmin (⟨subset_closure hw, hwb⟩ : w ∈ closure B ∩ _)
        · rw [Metric.mem_closedBall, not_le, dist_comm w a] at hwb
          linarith [dist_nonneg (x := w) (y := b)]
      have hD : dist (π (a, σ)) (π (b, τ)) = dist a z + dist z b := by
        rw [hd]
        refine le_antisymm (doubleDist_le _ _ hz.1) ?_
        rw [doubleDist, if_neg hστ]
        refine le_csInf ⟨_, z0, hz0, rfl⟩ ?_
        rintro _ ⟨w, hw, rfl⟩
        exact hminB w hw
      obtain ⟨γ₁, hγ₁, h10, h11⟩ := hA.2.2.1 a z
      obtain ⟨γ₂, hγ₂, h20, h21⟩ := hA.2.2.1 z b
      set l₁ := dist a z with hl₁
      set l₂ := dist z b with hl₂
      have hl₁0 : 0 ≤ l₁ := dist_nonneg
      have hl₂0 : 0 ≤ l₂ := dist_nonneg
      set Γ : ℝ → W := fun t => if t ≤ l₁ then π (γ₁ t, σ) else π (γ₂ (t - l₁), τ) with hΓdef
      have hΓ0 : Γ 0 = π (a, σ) := by simp only [hΓdef, if_pos hl₁0, h10]
      have hΓ1 : Γ (l₁ + l₂) = π (b, τ) := by
        by_cases h : l₁ + l₂ ≤ l₁
        · have hl : l₂ = 0 := by linarith
          have hzb : z = b := dist_eq_zero.1 (hl₂ ▸ hl)
          simp only [hΓdef, hl, add_zero, h11, le_refl, if_true]
          rw [← dist_eq_zero, hd, ← hzb]
          refine le_antisymm ((doubleDist_le _ _ hz.1).trans (by simp)) ?_
          exact dist_nonneg.trans (dist_le_doubleDist ⟨z0, hz0⟩ _ _)
        · simp only [hΓdef, if_neg h, add_sub_cancel_left, h21]
      rw [hD]
      refine ⟨Γ, isGeod_of_le ?_ ?_, hΓ0, hΓ1⟩
      · intro s hs t ht hst
        by_cases h1 : t ≤ l₁
        · have h2 : s ≤ l₁ := hst.trans h1
          simp only [hΓdef, if_pos h1, if_pos h2]
          rw [(hι σ).dist_eq, hγ₁ s ⟨hs.1, h2⟩ t ⟨ht.1, h1⟩, abs_of_nonpos (by linarith)]
          linarith
        · have h1' : l₁ < t := not_le.1 h1
          by_cases h2 : s ≤ l₁
          · simp only [hΓdef, if_neg h1, if_pos h2]
            rw [hd]
            refine (doubleDist_le _ _ hz.1).trans ?_
            have e1 := hγ₁ s ⟨hs.1, h2⟩ l₁ ⟨hl₁0, le_rfl⟩
            have e2 := hγ₂ 0 ⟨le_rfl, hl₂0⟩ (t - l₁) ⟨by linarith, by linarith [ht.2]⟩
            rw [h11, abs_of_nonpos (by linarith)] at e1
            rw [h20, abs_of_nonpos (by linarith)] at e2
            simp only [e1, e2]
            linarith
          · simp only [hΓdef, if_neg h1, if_neg h2]
            have h2' : l₁ < s := not_le.1 h2
            rw [(hι τ).dist_eq, hγ₂ (s - l₁) ⟨by linarith, by linarith [hs.2]⟩ (t - l₁)
              ⟨by linarith, by linarith [ht.2]⟩, abs_of_nonpos (by linarith)]
            linarith
      · rw [hΓ0, hΓ1, hD]
  · -- comparison
    obtain ⟨P, rfl⟩ := hπ P
    choose ψ hψ using fun s : ℝ => hπ (Γ s)
    have hg : IsGeod (doubleDist B) L ψ := fun s hs t ht => by
      rw [← hd, hψ, hψ]; exact hΓ s hs t ht
    have := hcomp P L ψ hL hg t ht
    simpa only [← hd, hψ] using this

/-- The minimum principle on any Alexandrov space, from the one without boundary on the doubling. -/
theorem flat_at_min {n : ℕ} {A : Type u} [MetricSpace A] (hA : IsAlexandrov n A)
    (h1 : ∀ (W : Type u) [MetricSpace W] (μ : ℝ) (F : W → ℝ) (v : W), IsAlexandrov n W →
      (∀ x : W, ¬ IsBoundaryPoint n W dist x) → (∃ K : NNReal, LipschitzWith K F) →
      ConcaveAlongGeodesics (dist : W → W → ℝ) μ F → (∀ u : W, F v ≤ F u) →
      ∀ u : W, F u ≤ F v + μ * dist v u ^ 2 / 2)
    (h2 : {x : A | IsBoundaryPoint n A dist x}.Nonempty →
      ∀ (P : A × Bool) (L : ℝ) (Γ : ℝ → A × Bool), 0 ≤ L →
        IsGeod (doubleDist {x : A | IsBoundaryPoint n A dist x}) L Γ → ∀ t ∈ Set.Icc (0 : ℝ) L,
          Real.cosh (doubleDist {x : A | IsBoundaryPoint n A dist x} P (Γ 0)) * Real.sinh (L - t) +
              Real.cosh (doubleDist {x : A | IsBoundaryPoint n A dist x} P (Γ L)) * Real.sinh t ≤
            Real.cosh (doubleDist {x : A | IsBoundaryPoint n A dist x} P (Γ t)) * Real.sinh L)
    (h3 : ∀ (W : Type u) [MetricSpace W] (π : A × Bool → W), IsAlexandrov n W →
      {x : A | IsBoundaryPoint n A dist x}.Nonempty → Function.Surjective π →
      (∀ a b, dist (π a) (π b) = doubleDist {x : A | IsBoundaryPoint n A dist x} a b) →
      ∀ w : W, ¬ IsBoundaryPoint n W dist w)
    (μ : ℝ) (F : A → ℝ) (v : A) (hL : ∃ K : NNReal, LipschitzWith K F)
    (hF : IsLambdaConcave n μ F) (hv : ∀ u : A, F v ≤ F u) (u : A) :
    F u ≤ F v + μ * dist v u ^ 2 / 2 := by
  rcases Set.eq_empty_or_nonempty {x : A | IsBoundaryPoint n A dist x} with hB | hB
  · exact h1 A μ F v hA (fun x hx => Set.eq_empty_iff_forall_notMem.1 hB x hx) hL (hF.1 hB) hv u
  · obtain ⟨W, _, π, hπ, hd, hW⟩ := exists_doubling hA hB (h2 hB)
    choose ψ hψ using hπ
    have hle : ∀ w w' : W, dist (ψ w).1 (ψ w').1 ≤ dist w w' := fun w w' => by
      conv_rhs => rw [← hψ w, ← hψ w', hd]
      exact dist_le_doubleDist hB _ _
    have hval : ∀ a : A, (ψ (π (a, false))).1 = a := fun a => by
      have h := dist_le_doubleDist hB (ψ (π (a, false))) (a, false)
      rw [← hd, hψ, dist_self] at h
      exact dist_le_zero.1 h
    obtain ⟨K, hK⟩ := hL
    have hconc : ConcaveAlongGeodesics (dist : W → W → ℝ) μ (fun w => F (ψ w).1) := by
      intro L γ hγ
      refine hF.2 hB L (fun t => ψ (γ t)) fun s hs t ht => ?_
      rw [← hd, hψ, hψ]
      exact hγ s hs t ht
    have h := h1 W μ (fun w => F (ψ w).1) (π (v, false)) hW
      (h3 W π hW hB (fun w => ⟨ψ w, hψ w⟩) hd)
      ⟨K, LipschitzWith.of_dist_le_mul fun w w' =>
        (hK.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hle w w') K.2)⟩
      hconc (fun w => by simp only [hval]; exact hv _) (π (u, false))
    simp only [hval] at h
    rwa [hd, doubleDist, if_pos rfl] at h

/-! ### Size transfer: every proper space has an isometric copy in `Type` -/

lemma exists_geodFrom_equiv {α : Type u} {β : Type v} {d : α → α → ℝ} {d' : β → β → ℝ} (e : α ≃ β)
    (he : ∀ x y, d' (e x) (e y) = d x y) (x : α) :
    ∃ E : GeodFrom d x ≃ GeodFrom d' (e x), ∀ g h, angle d' (e x) (E g) (E h) = angle d x g h := by
  have he' : ∀ x y, d (e.symm x) (e.symm y) = d' x y := fun x y => by
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]
  refine ⟨
    { toFun := fun g => Subtype.mk (g.1.1, fun t => e (g.1.2 t))
        ⟨g.2.1, fun s hs t ht => (he _ _).trans (g.2.2.1 s hs t ht), congrArg e g.2.2.2⟩
      invFun := fun g => Subtype.mk (g.1.1, fun t => e.symm (g.1.2 t))
        ⟨g.2.1, fun s hs t ht => (he' _ _).trans (g.2.2.1 s hs t ht),
          (congrArg e.symm g.2.2.2).trans (e.symm_apply_apply x)⟩
      left_inv := fun g => Subtype.ext (Prod.ext rfl (funext fun t => e.symm_apply_apply _))
      right_inv := fun g => Subtype.ext (Prod.ext rfl (funext fun t => e.apply_symm_apply _)) },
    fun g h => ?_⟩
  change limsup (fun t : ℝ => Real.arccos (1 - d' (e (g.1.2 t)) (e (h.1.2 t)) ^ 2 / (2 * t ^ 2)))
      (𝓝[>] (0 : ℝ)) =
    limsup (fun t : ℝ => Real.arccos (1 - d (g.1.2 t) (h.1.2 t) ^ 2 / (2 * t ^ 2))) (𝓝[>] (0 : ℝ))
  simp only [he]

lemma exists_directions_equiv {α : Type u} {β : Type v} {d : α → α → ℝ} {d' : β → β → ℝ} (e : α ≃ β)
    (he : ∀ x y, d' (e x) (e y) = d x y) (x : α) :
    ∃ E : Directions d x ≃ Directions d' (e x),
      ∀ a b, dirDist d' (e x) (E a) (E b) = dirDist d x a b := by
  obtain ⟨E, hE⟩ := exists_geodFrom_equiv e he x
  have hE' : ∀ g h, angle d x (E.symm g) (E.symm h) = angle d' (e x) g h := fun g h => by
    rw [← hE, E.apply_symm_apply, E.apply_symm_apply]
  refine ⟨
    { toFun := fun a => Subtype.mk (fun k => E (a.1 k)) (by simpa only [hE] using a.2)
      invFun := fun a => Subtype.mk (fun k => E.symm (a.1 k)) (by simpa only [hE'] using a.2)
      left_inv := fun a => Subtype.ext (funext fun k => E.symm_apply_apply _)
      right_inv := fun a => Subtype.ext (funext fun k => E.apply_symm_apply _) },
    fun a b => ?_⟩
  change limsup (fun k : ℕ => angle d' (e x) (E (a.1 k)) (E (b.1 k))) atTop =
    limsup (fun k : ℕ => angle d x (a.1 k) (b.1 k)) atTop
  simp only [hE]

/-- Being a boundary point is invariant under distance-preserving bijections. -/
theorem isBoundaryPoint_congr : ∀ (n : ℕ) {α : Type u} {β : Type v} {d : α → α → ℝ}
    {d' : β → β → ℝ} (e : α ≃ β) (_ : ∀ x y, d' (e x) (e y) = d x y) (x : α),
    IsBoundaryPoint n β d' (e x) ↔ IsBoundaryPoint n α d x
  | 0, _, _, _, _, _, _, _ => by simp only [IsBoundaryPoint]
  | 1, _, _, _, _, e, he, x => by
      obtain ⟨E, hE⟩ := exists_directions_equiv e he x
      simp only [IsBoundaryPoint]
      rw [E.surjective.forall]
      refine forall_congr' fun a => ?_
      rw [E.surjective.forall]
      exact forall_congr' fun b => by rw [hE]
  | n + 2, _, _, _, _, e, he, x => by
      obtain ⟨E, hE⟩ := exists_directions_equiv e he x
      simp only [IsBoundaryPoint]
      rw [E.surjective.exists]
      exact exists_congr fun a => isBoundaryPoint_congr (n + 1) E hE a

lemma isAlexandrov_congr {n : ℕ} {A : Type u} {A' : Type v} [MetricSpace A] [MetricSpace A']
    (e : A ≃ᵢ A') (hA : IsAlexandrov n A) : IsAlexandrov n A' := by
  have hsymm : ∀ x y, dist (e.symm x) (e.symm y) = dist x y := e.symm.dist_eq
  obtain ⟨h1, h2, h3, h4⟩ := hA
  refine ⟨⟨fun x r => ?_⟩, ?_, fun x y => ?_, fun p L γ hL hγ t ht => ?_⟩
  · rw [← e.apply_symm_apply x, ← e.image_closedBall]
    exact (isCompact_closedBall _ _).image e.continuous
  · rw [← h2]
    exact e.symm.dimH_univ
  · obtain ⟨γ, hγ, h0, h1⟩ := h3 (e.symm x) (e.symm y)
    rw [hsymm] at hγ h1
    refine ⟨fun t => e (γ t), fun s hs t ht => ?_, by simp [h0], by simp [h1]⟩
    rw [e.dist_eq]; exact hγ s hs t ht
  · have := h4 (e.symm p) L (fun t => e.symm (γ t)) hL
      (fun s hs t ht => by rw [hsymm]; exact hγ s hs t ht) t ht
    simpa only [hsymm] using this

lemma exists_small_copy (A : Type u) [MetricSpace A] [ProperSpace A] :
    ∃ (A' : Type) (_ : MetricSpace A'), Nonempty (A ≃ᵢ A') :=
  ⟨Set.range (kuratowskiEmbedding A), inferInstance,
    ⟨(kuratowskiEmbedding.isometry A).isometryEquivOnRange⟩⟩

lemma doubleDist_congr {A : Type u} {A' : Type v} [MetricSpace A] [MetricSpace A'] (e : A ≃ᵢ A')
    {B : Set A} {B' : Set A'} (hB : ∀ w, e w ∈ B' ↔ w ∈ B) (a b : A × Bool) :
    doubleDist B' (e a.1, a.2) (e b.1, b.2) = doubleDist B a b := by
  unfold doubleDist
  simp only [e.dist_eq]
  congr 2
  ext r
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨z, rfl⟩ := e.surjective z
    exact ⟨z, (hB z).1 hz, by simp only [e.dist_eq]⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨e z, (hB z).2 hz, by simp only [e.dist_eq]⟩

lemma h1_lift (H : H1) {n : ℕ} (W : Type u) [MetricSpace W] (μ : ℝ) (F : W → ℝ) (v : W)
    (hW : IsAlexandrov n W) (hnb : ∀ x : W, ¬ IsBoundaryPoint n W dist x)
    (hL : ∃ K : NNReal, LipschitzWith K F)
    (hF : ConcaveAlongGeodesics (dist : W → W → ℝ) μ F) (hv : ∀ u : W, F v ≤ F u) (u : W) :
    F u ≤ F v + μ * dist v u ^ 2 / 2 := by
  have : ProperSpace W := hW.1
  obtain ⟨W', _, ⟨e⟩⟩ := exists_small_copy W
  have hsymm : ∀ x y, dist (e.symm x) (e.symm y) = dist x y := e.symm.dist_eq
  obtain ⟨K, hK⟩ := hL
  have := H n W' μ (fun x => F (e.symm x)) (e v) (isAlexandrov_congr e hW)
    (fun x hx => hnb (e.symm x) ((isBoundaryPoint_congr n e.symm.toEquiv hsymm x).2 hx))
    ⟨K * 1, hK.comp e.symm.isometry.lipschitz⟩
    (fun L γ hγ => hF L (fun t => e.symm (γ t)) fun s hs t ht =>
      (hsymm _ _).trans (hγ s hs t ht))
    (fun x => by rw [e.symm_apply_apply]; exact hv _) (e u)
  simpa only [e.symm_apply_apply, e.dist_eq] using this

lemma h2_lift (H : H2) {n : ℕ} {A : Type u} [MetricSpace A] (hA : IsAlexandrov n A)
    (hB : {x : A | IsBoundaryPoint n A dist x}.Nonempty) (P : A × Bool) (L : ℝ) (Γ : ℝ → A × Bool)
    (hL : 0 ≤ L) (hΓ : IsGeod (doubleDist {x : A | IsBoundaryPoint n A dist x}) L Γ) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) L) :
    Real.cosh (doubleDist {x : A | IsBoundaryPoint n A dist x} P (Γ 0)) * Real.sinh (L - t) +
        Real.cosh (doubleDist {x : A | IsBoundaryPoint n A dist x} P (Γ L)) * Real.sinh t ≤
      Real.cosh (doubleDist {x : A | IsBoundaryPoint n A dist x} P (Γ t)) * Real.sinh L := by
  have : ProperSpace A := hA.1
  obtain ⟨A', _, ⟨e⟩⟩ := exists_small_copy A
  have hbd : ∀ w : A, e w ∈ {x : A' | IsBoundaryPoint n A' dist x} ↔
      w ∈ {x : A | IsBoundaryPoint n A dist x} :=
    fun w => isBoundaryPoint_congr n e.toEquiv e.dist_eq w
  have hd := doubleDist_congr e hbd
  obtain ⟨b, hb⟩ := hB
  have := H n A' (isAlexandrov_congr e hA) ⟨e b, (hbd b).2 hb⟩ (e P.1, P.2) L
    (fun s => (e (Γ s).1, (Γ s).2)) hL (fun s hs t ht => (hd _ _).trans (hΓ s hs t ht)) t ht
  simpa only [hd] using this

lemma h3_lift (H : H3) {n : ℕ} {A : Type u} [MetricSpace A] (hA : IsAlexandrov n A)
    (W : Type u) [MetricSpace W] (π : A × Bool → W) (hW : IsAlexandrov n W)
    (hB : {x : A | IsBoundaryPoint n A dist x}.Nonempty) (hπ : Function.Surjective π)
    (hdist : ∀ a b, dist (π a) (π b) = doubleDist {x : A | IsBoundaryPoint n A dist x} a b) (w : W) :
    ¬ IsBoundaryPoint n W dist w := by
  have : ProperSpace A := hA.1
  have : ProperSpace W := hW.1
  obtain ⟨A', _, ⟨e⟩⟩ := exists_small_copy A
  obtain ⟨W', _, ⟨e'⟩⟩ := exists_small_copy W
  have hbd : ∀ w : A, e w ∈ {x : A' | IsBoundaryPoint n A' dist x} ↔
      w ∈ {x : A | IsBoundaryPoint n A dist x} :=
    fun w => isBoundaryPoint_congr n e.toEquiv e.dist_eq w
  have hd := doubleDist_congr e hbd
  obtain ⟨b, hb⟩ := hB
  have := H n A' W' (fun a => e' (π (e.symm a.1, a.2))) (isAlexandrov_congr e hA)
    (isAlexandrov_congr e' hW) ⟨e b, (hbd b).2 hb⟩
    (fun x => by
      obtain ⟨y, rfl⟩ := e'.surjective x
      obtain ⟨a, rfl⟩ := hπ y
      exact ⟨(e a.1, a.2), by simp only [e.symm_apply_apply]⟩)
    (fun a b => by
      rw [e'.dist_eq, hdist, ← hd]
      simp only [e.apply_symm_apply]) (e' w)
  exact fun hw => this ((isBoundaryPoint_congr n e'.toEquiv e'.dist_eq w).2 hw)

/-! ### The reduction -/

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_280797.main := by
  intro h1 h2 h3 n m lam Y _ X _ q p h fi f hY hX hGH hLip hconc hconv
  have : ProperSpace X := hX.1
  have hf : LipschitzWith 1 f := lipschitz_limit hGH hLip hconv
  have hpen := fun (K : ℝ) (hK : 2 ≤ K) => penalised_limit (lam := lam) (K := K) hGH hLip hconv
    fun i z => exists_penalised_min (hY i)
      (flat_at_min (hY i) (fun W _ => h1_lift h1 W) (h2_lift h2 (hY i)) (h3_lift h3 (hY i)))
      (h2_lift h2 (hY i)) (hLip i) (hconc i) z hK
  refine ⟨fun _ L γ hγ => ?_, fun hB L Γ hΓ => ?_⟩
  · exact concave_along_good hf hpen (fun r hr r' hr' => (hγ r hr r' hr').le)
      (good_of_isGeod hX hγ)
  · exact concave_along_good hf hpen (c := fun t => (Γ t).1)
      (fun r hr r' hr' => (dist_le_doubleDist hB _ _).trans (hΓ r hr r' hr').le)
      (good_of_doubling hB (h2_lift h2 hX hB) hΓ)

end OMA.R_mo_280797_R1
